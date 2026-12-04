"""Translate validated GitHub deliveries to Jenkins job candidates."""

import re

CATALOGUE_PR = {
    "deploy/publish_catalogue.py", "deploy/test_publish_catalogue.py",
    "research/check-statement-scope.lean", "research/strong-goldbach.lean",
    "research/ROADMAP.md", "research/build_catalogue.py",
    "research/test_route_sources.py", "research/gaps.json",
    "research/problems.json", ".github/workflows/catalogue.yml",
}
GRH_PATHS = {
    "lean/ResearchSupport/Defs/LiLiu.lean", "lean/ResearchSupport/LiLiuGRH.lean",
    "lean/ResearchSupport/GRH.lean", "lean/CheckLemma.lean", "lean/lean-toolchain",
    "deploy/jenkins/check-grh.sh", ".github/workflows/grh.yml",
}
PROOF_PATH = re.compile(
    r"lean/Conjectures/[A-Z][A-Za-z0-9]*/[A-Z][A-Za-z0-9]*\.lean"
)


def unsupported_lean_path(path):
    """Catch legacy or otherwise un-routable Lean files for an explicit refusal."""
    if not path.startswith("lean/") or not path.endswith(".lean"):
        return False
    allowed = (
        path.startswith("lean/Conjectures/"),
        path.startswith("lean/ResearchSupport/"),
        path.startswith("lean/CheckerSuite/"),
        # The trusted explicit-numerics package (RFC, discussion #7470) is ordinary source of the
        # pinned package, reviewed by the maintainers like CheckerSuite, not a community proof.
        path.startswith("lean/Numerics/"),
        path == "lean/CheckLemma.lean",
    )
    return not any(allowed)


def route(event, body, paths=(), *, grh_enabled=True):
    """Route the exact revision. An unknown diff runs all applicable path checks."""
    if event == "issue_comment":
        issue = body["issue"]
        comment = body["comment"]
        if (body.get("action") == "created" and issue.get("pull_request")
                and comment["user"]["type"] == "User"
                and comment["user"]["login"] == issue["user"]["login"]
                and re.fullmatch(r"/goldbach-check L-[a-z0-9]+(?:-[a-z0-9]+)*", comment["body"].strip())):
            return ["authoritative"]
        return []

    if event == "pull_request":
        if body.get("action") not in ("opened", "synchronize", "reopened"):
            return []
        jobs = []
        if paths is None or any(
            (path.startswith("lean/Conjectures/") and path.endswith(".lean"))
            or unsupported_lean_path(path) for path in paths
        ):
            jobs.append("advisory")
        if grh_enabled and (paths is None or any(path in GRH_PATHS or path.startswith((
            "lean/ResearchSupport/GRHSource/", "lean/CheckerSuite/GRHConsumer", "lean/lake",
        )) for path in paths)):
            jobs.append("grh")
    elif event == "push":
        if body.get("deleted"):
            return []
        ref = body.get("ref")
        if ref == "refs/heads/ci/grh-compact":
            return ["grh"] if grh_enabled else []
        if ref != "refs/heads/main":
            return []
        # Proof-only updates cannot change the catalogue or its frozen declarations.
        # Keep checking empty or unavailable comparisons as well as mixed updates.
        if paths and all(PROOF_PATH.fullmatch(path) for path in paths):
            return []
        jobs = ["catalogue"]
    else:
        return []

    if event == "pull_request" and (paths is None or any(
            path in CATALOGUE_PR or path.startswith("research/problems/") for path in paths)):
        jobs.append("catalogue")
    if paths is None or any(path.startswith("deploy/") or path == ".github/workflows/site-release.yml"
           for path in paths):
        jobs.append("site")
    return jobs
