"""SHA-256 metadata for controller-owned Lean artifacts and immutable proof bases."""

import argparse
import hashlib
import json
import os
import re
import tempfile
from pathlib import Path


DEFAULT_CACHE = Path("/var/cache/goldbach-lean-deps")
MANIFEST_REF = ".modules-manifest.json"
HEX = re.compile(r"[0-9a-f]{64}")
STAMP = "user.goldbach_artifact"


def sha256_file(stream):
    return hashlib.file_digest(stream, "sha256").digest()


def file_digest(path):
    with path.open("rb") as stream:
        return sha256_file(stream)


def canonical_json(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def file_identity(st):
    return [st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns]


def atomic_write(path, data, stamp=None):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(data)
            tmp.flush()
            if stamp is not None:
                os.setxattr(tmp.fileno(), STAMP, stamp)
            os.fchmod(tmp.fileno(), 0o444)
            os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def stored_digest(stored, stream, *, known=None):
    """Read/backfill a digest for this open controller file, never for sandbox output."""
    sidecar = stored.parent / "sha256" / (stored.name + ".sha256")
    st = os.fstat(stream.fileno())
    identity = canonical_json([*file_identity(st), st.st_ctime_ns]) + b":"
    if known is None:
        try:
            with sidecar.open("rb") as meta:
                data = meta.read(65)
                if (re.fullmatch(b"[0-9a-f]{64}", data)
                        and os.getxattr(meta.fileno(), STAMP) == identity + data):
                    return bytes.fromhex(data.decode("ascii"))
        except OSError:
            pass
        known = sha256_file(stream)
        stream.seek(0)
    data = known.hex().encode("ascii")
    try:
        atomic_write(sidecar, data, identity + data)
    except OSError:
        # Read-only caches and filesystems without user xattrs still verify from bytes.
        pass
    return known


def read_manifest(project, cache):
    if cache is None:
        return {}, {}
    try:
        ref = json.loads((project / MANIFEST_REF).read_bytes())
        key = ref["modules_manifest_sha256"]
        if not isinstance(key, str) or not HEX.fullmatch(key):
            return {}, {}
        data = (cache / "sha256/manifests" / (key + ".json")).read_bytes()
        if hashlib.sha256(data).hexdigest() == key:
            modules, files = json.loads(data), ref["local_files"]
            if isinstance(modules, dict) and isinstance(files, dict):
                return modules, files
    except (OSError, ValueError, KeyError, TypeError):
        pass
    return {}, {}


def module_digests(project, names, cache=None):
    names = tuple(names)
    if not names:
        return {}
    modules, files = read_manifest(project, cache)
    lib = project / ".lake/build/lib/lean"
    result = {}
    for name in names:
        path = lib.joinpath(*name.split(".")).with_suffix(".olean")
        digest = modules.get(name)
        if isinstance(digest, str) and HEX.fullmatch(digest) and files.get(name) == file_identity(path.stat()):
            result[name] = bytes.fromhex(digest)
        else:
            result[name] = file_digest(path)
    return result


def publish_manifest(project, cache, *, reuse_hardlinks=False):
    """Run after building a trusted base, before making the snapshot selectable."""
    lib = project / ".lake/build/lib/lean"
    if not lib.is_dir():
        raise FileNotFoundError(lib)
    paths = [lib / name for name in ("Main.olean", "Statements.olean", "ResearchSupport.olean")]
    for prefix in ("Lib", "New", "Numerics", "ResearchSupport"):
        paths.extend((lib / prefix).rglob("*.olean"))
    files = {".".join(p.relative_to(lib).with_suffix("").parts): file_identity(p.stat())
             for p in paths if p.is_file()}
    # A rebuilt/restored base is measured from bytes even if its build preserved mtimes.
    # Only checker staging knows it just hard-linked the parent's immutable .olean files.
    modules = module_digests(project, files, cache if reuse_hardlinks else None)
    data = canonical_json({n: digest.hex() for n, digest in modules.items()})
    key = hashlib.sha256(data).hexdigest()
    manifest = cache / "sha256/manifests" / (key + ".json")
    try:
        present = manifest.read_bytes() == data
    except FileNotFoundError:
        present = False
    if not present:
        atomic_write(manifest, data)
    # Hard-linked catalogue snapshots inherit this reference. Atomic replacement keeps
    # the parent intact. Local identities never enter the manifest ID or proof keys.
    atomic_write(project / MANIFEST_REF, canonical_json({"modules_manifest_sha256": key, "local_files": files}))
    return key


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Index the .olean files of an unpublished, built proof base.")
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("GOLDBACH_LEAN_DEP_CACHE", DEFAULT_CACHE)))
    args = parser.parse_args()
    print(publish_manifest(args.snapshot / "lean", args.cache))
