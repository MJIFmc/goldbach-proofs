"""The Numerics modules of the trusted explicit-numerics package (RFC: research/notes,
discussion #7470, PR #7469) on the Jenkins side of the gate chain.

`outside-guard.mjs` decides which imports a proof may name and which base modules the base step
builds; the Jenkins side then has to accept the same names.  The two places that did not:

* `verdict_manifest.MODULE`, which `verify_proof.check_cache` applies to every line of
  `base-imports.txt` and `build_manifest` applies to the kernel's `MODULES` / `DEFS` lists;
* `artifact_digests.publish_manifest`, which indexes the trusted base's `.olean` files.

`event_routes.unsupported_lean_path` decides whether a pull request that touches a Lean file is
routed to the advisory job, which refuses anything that is not a registered community proof.
"""

import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import artifact_digests as ad
from event_routes import route, unsupported_lean_path
from verdict_manifest import GRH_MODULE, MODULE, PROOF_MODULE, trusted_source


class NumericsWiringTest(unittest.TestCase):
    def test_trusted_modules_accept_the_numerics_package(self):
        for name in ("Numerics.Smoke", "Numerics.ButheTable1", "Numerics.PsiBetheReduction"):
            self.assertTrue(MODULE.fullmatch(name), name)
            # Not a GRH module (no long kernel replay, no GRH sandbox limits) and not a
            # community proof (nothing to verify against verified-imports.json).
            self.assertFalse(GRH_MODULE.fullmatch(name), name)
            self.assertFalse(PROOF_MODULE.fullmatch(name), name)

    def test_the_bare_root_and_a_digit_segment_stay_out(self):
        for name in ("Numerics", "Numerics.Smoke.2x", "numerics.Smoke"):
            self.assertFalse(MODULE.fullmatch(name), name)

    def test_the_source_of_a_numerics_module_lives_under_lean(self):
        self.assertEqual(str(trusted_source("lean", "Numerics.Smoke")), "lean/Numerics/Smoke.lean")

    def test_a_numerics_file_is_a_supported_lean_path(self):
        self.assertFalse(unsupported_lean_path("lean/Numerics/Smoke.lean"))
        self.assertEqual(route("pull_request", {"action": "opened"}, ["lean/Numerics/Smoke.lean"]), [])
        # A legacy path is still refused explicitly.
        self.assertTrue(unsupported_lean_path("lean/legacy/Example.lean"))

    def test_publish_manifest_indexes_the_numerics_oleans(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        cache = root / "cache"
        cache.mkdir()
        project = root / "base/lean"
        lib = project / ".lake/build/lib/lean"
        (lib / "Numerics").mkdir(parents=True)
        (lib / "Numerics/Smoke.olean").write_bytes(b"smoke")
        (lib / "Main.olean").write_bytes(b"hello")
        key = ad.publish_manifest(project, cache)
        data = json.loads((cache / "sha256/manifests" / (key + ".json")).read_bytes())
        self.assertEqual(sorted(data), ["Main", "Numerics.Smoke"])


if __name__ == "__main__":
    unittest.main()
