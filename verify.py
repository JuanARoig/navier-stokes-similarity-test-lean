#!/usr/bin/env python3
"""Build and replay the proof over the pinned Mathlib environment."""
from pathlib import Path
import json
import os
import re
import subprocess
import tempfile

PACKAGE = "SimilarityObstruction"
AB = "ad53419de079eb8f95f60313473374624a348546"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
KEY = {"raw_period_floor", "no_exact_zone", "cell_correction_floor", "reject_small_correction",
       "cross_zonal6", "cross_zonal10", "zonal_range", "zonal_projection",
       "orbit_momentum", "pair_necessary_cost", "companion_floor"}


def capture(*args):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        print(result.stdout, end="")
        result.check_returncode()
    return result.stdout.strip()


def check_dependencies():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    pins = {item["name"]: item["rev"] for item in manifest["packages"]}
    if pins.get("breakdown") != AB or pins.get("mathlib") != MATHLIB:
        raise SystemExit("Unexpected dependency revisions")
    for name, revision in pins.items():
        repo = Path(manifest["packagesDir"]) / name
        if capture("git", "-C", repo, "rev-parse", "HEAD") != revision:
            raise SystemExit(f"Revision mismatch for {name}")
        if capture("git", "-C", repo, "status", "--porcelain", "--untracked-files=all"):
            raise SystemExit(f"Dirty checkout for {name}")
    print(f"Checked {len(pins)} Git dependencies. Breakdown {AB}, Mathlib {MATHLIB}.")


def import_order():
    ordered = {}
    names = []
    upstream = Path(".lake/packages/breakdown/lean")

    def visit(module):
        if module in ordered or module == "Mathlib" or module.startswith("Mathlib."):
            return
        path = Path(*module.split(".")).with_suffix(".lean")
        if module.startswith("Breakdown."):
            path = upstream / path
        elif module == PACKAGE or module.startswith(PACKAGE + "."):
            names.extend(re.findall(r"^theorem (\w+)", path.read_text(), re.M))
        else:
            raise SystemExit(f"Unexpected dependency {module}")
        source = path.read_text()
        if re.search(r"\b(sorry|admit|native_decide|axiom|implemented_by|run_tac)\b", source):
            raise SystemExit(f"Review trust-sensitive declaration in {path}")
        for dep in re.findall(r"^import\s+([\w.]+)", source, re.M):
            visit(dep)
        ordered[module] = path

    visit(PACKAGE)
    return list(ordered), names


def check_reports(names):
    expected = set(re.findall(r"^#print axioms ([\w.]+)$", Path("Axioms.lean").read_text(), re.M))
    if sorted(n.rsplit(".", 1)[-1] for n in expected) != sorted(names):
        raise SystemExit("The list of theorem checks does not match the library")
    if any("IndependentAudit.Tail.Mode." + n not in expected for n in KEY):
        raise SystemExit("A public theorem is missing")
    reports = capture("lake", "env", "lean", "-DwarningAsError=true", "Axioms.lean")
    used = set()
    seen = set(re.findall(r"'([^']+)' does not depend on any axioms", reports))
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", reports):
        seen.add(name)
        used.update(map(str.strip, axioms.split(",")))
    if seen != expected or not used <= PERMITTED:
        raise SystemExit(f"Report mismatch {seen ^ expected}, unexpected axioms {used - PERMITTED}")
    print(f"Checked {len(seen)} local theorem reports. Axioms used: {', '.join(sorted(used))}.")


def main():
    os.chdir(Path(__file__).resolve().parent)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    print(capture("lean", "--version"))
    capture("lake", "--no-ansi", "build", PACKAGE)
    check_dependencies()
    modules, names = import_order()
    capture("lake", "env", "lean", "-DwarningAsError=true", "Tests.lean")
    print("Examples passed for both region tests, the zonal obstruction and the orbit formula.")
    check_reports(names)
    with tempfile.TemporaryDirectory() as tmp:
        order = Path(tmp) / "imports.txt"
        order.write_text("\n".join(modules) + "\n")
        print(capture("lake", "env", "lean", "--run", "Replay.lean", order))
    print("Verification passed. No numerical certificate was checked.")


if __name__ == "__main__":
    main()
