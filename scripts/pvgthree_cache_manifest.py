"""Package the unchanged, successfully built PVGThree project import closure.
Run at the repository root after the workflow's successful build and axiom checks.
The Mathlib cache and installed compiler are deliberately excluded.
"""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile

BASE_SOURCE = "3a34ec5ffb735492dc0c47428c9759c16c8b16e0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ROOT = Path.cwd()
OUT = ROOT / "pvg-cache"
OUT.mkdir(exist_ok=True)

def command(*args):
    return subprocess.check_output(args, text=True).strip()

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0"
assert command("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD") == MATHLIB
subprocess.run(["git", "diff", "--exit-code", BASE_SOURCE, "--", "LeanCheck", "LeanCheck.lean",
                "lean-toolchain", "lakefile.toml", "lake-manifest.json"], check=True)

axiom_counts = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for path in sorted((OUT / "axiom_logs").glob("*.log")):
    log = path.read_text()
    lines = [line for line in log.splitlines() if "depends on axioms:" in line or
             "does not depend on any axioms" in line]
    assert lines, f"Vacuous axiom report: {path}"
    assert "sorryAx" not in log, path
    for line in lines:
        if "depends on axioms:" in line:
            match = re.search(r"depends on axioms:\s*\[(.*?)\]", line)
            assert match, line
            assert {name.strip() for name in match[1].split(",") if name.strip()} <= allowed, line
    axiom_counts[path.name] = len(lines)
assert len(axiom_counts) > 0

targets = sorted("LeanCheck." + path.stem for path in (ROOT / "LeanCheck").glob("PVGThree*.lean"))
assert len(targets) == 23
seen = set()
def visit(module):
    if module in seen:
        return
    seen.add(module)
    path = ROOT / (module.replace(".", "/") + ".lean")
    for imported in re.findall(r"^import\s+(LeanCheck\.\w+)", path.read_text(), re.M):
        visit(imported)
for target in targets:
    visit(target)

sources = sorted([module.replace(".", "/") + ".lean" for module in seen] +
                 ["lean-toolchain", "lakefile.toml", "lake-manifest.json"])
(OUT / "source-manifest.sha256").write_text("".join(f"{digest(ROOT / name)}  {name}\n" for name in sources))

cache_paths = []
for module in sorted(seen):
    prefix = ROOT / ".lake/build/lib/lean" / module.replace(".", "/")
    for suffix in (".olean", ".olean.private", ".olean.server", ".ilean"):
        path = prefix.with_name(prefix.name + suffix)
        if path.is_file():
            cache_paths.append(path)
    assert prefix.with_name(prefix.name + ".olean").is_file(), module
(OUT / "cache-manifest.sha256").write_text("".join(
    f"{digest(path)}  {path.relative_to(ROOT).as_posix()}\n" for path in cache_paths))
with tarfile.open(OUT / "project-build.tar.gz", "w:gz") as archive:
    for path in cache_paths:
        archive.add(path, arcname=path.relative_to(ROOT).as_posix(), recursive=False)

provenance = {
    "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "repository": "irinayar/MyPseudotopology-Lean",
    "workflow_commit": command("git", "rev-parse", "HEAD"),
    "verified_mathematical_source_commit": BASE_SOURCE,
    "unchanged_mathematical_sources": True,
    "mathlib_commit": MATHLIB,
    "lean_version": command("lean", "--version"),
    "lake_version": command("lake", "--version"),
    "targets": targets,
    "project_module_count": len(seen),
    "project_modules": sorted(seen),
    "cache_file_count": len(cache_paths),
    "axiom_counts": axiom_counts,
    "allowed_axioms": sorted(allowed),
    "purpose": "Regenerable dependency cache for local compilation of new PVGThree modules; no new theorem sources included.",
    "excluded": ["Mathlib cache", "installed toolchain", "native object files", "Lake traces with runner-specific paths"],
}
(OUT / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
files = sorted(path for path in OUT.rglob("*") if path.is_file() and path.name != "package-manifest.sha256")
(OUT / "package-manifest.sha256").write_text("".join(
    f"{digest(path)}  {path.relative_to(OUT).as_posix()}\n" for path in files))
print(json.dumps({"project_modules": len(seen), "cache_files": len(cache_paths),
                  "actual_axiom_reports": sum(axiom_counts.values()),
                  "tar_sha256": digest(OUT / "project-build.tar.gz")}, indent=2))
