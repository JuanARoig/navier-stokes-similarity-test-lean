"""Compile the two independent proof suites against the pinned upstream tree."""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import tempfile

REV = "ad53419de079eb8f95f60313473374624a348546"
MATH = "0df444a360eaa60ab8c11dca51a86af692955474"
HERE = Path(__file__).resolve().parent
PERMITTED = {"Classical.choice","propext","Quot.sound"}
SUITES = {
    "steady": (["Breakdown.Torus.Cutoff"],
               "Plane Patch Tail TailField Angular Exterior CorePressure RadialPlane "
               "RadialRigidity SteadyBackground"),
    "moving": (["Breakdown.CellReduction.CellLayerBreakdownClosed",
                "Breakdown.Cert.SigmaProfileOfHeld","Breakdown.Torus.StatementsCutoff"],
               "Plane Tail TailField Angular CurlJoin Strain Interior OuterJoin "
               "ProbeField ProbeCurl ProbeDecay ProbeRegular Bounds HeldPoint "
               "WeakCorrection ForceLimit ProbePair CellProbe ProbeLimit CellTest "
               "ShellTest MovingProbe MovingPacket MovingScreen")
}

def run(*args, env=None):
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, text=True)
    if p.returncode:
        print(p.stdout[-6000:], flush=True)
        p.check_returncode()
    return p.stdout

def pinned():
    assert run("git","rev-parse","HEAD").strip() == REV
    assert not run("git","status","--porcelain","--untracked-files=all","--",".").strip()
    assert Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    print("Upstream", REV, flush=True)
    print(run("lean","--version").strip(), flush=True)
    for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        d = Path(".lake/packages") / p["name"]
        assert run("git","-C",d,"rev-parse","HEAD").strip() == p["rev"]
        assert not run("git","-C",d,"status","--porcelain","--untracked-files=all").strip()
        if p["name"] == "mathlib":
            assert p["rev"] == MATH
            print("Mathlib", MATH, flush=True)
    # Avoid importing theorem placeholders from either challenge.
    x = Path("Challenge.lean").read_text().split("theorem breakdown_on_space ")[0].strip()
    y = Path("Breakdown/Defs.lean").read_text().split("end Breakdown")[0].strip()
    assert x == y
    print("Definitions preceding the three profile challenges agree.",flush=True)

def closure(target):
    modules = {}
    def visit(name):
        if name in modules:
            return
        f = Path(*name.split(".")).with_suffix(".lean")
        text = f.read_text()
        for mod in re.findall(r"^import\s+([\w.]+)", text, re.M):
            if mod.startswith("Breakdown."):
                visit(mod)
            elif not (mod == "Mathlib" or mod.startswith("Mathlib.")):
                raise ValueError(mod)
        if re.search(r"\b(sorry|admit|native_decide|axiom|implemented_by|run_tac)\b",text):
            raise ValueError(f"review {f} for trust-sensitive tokens")
        modules[name] = len(text.splitlines())
    visit(target)
    return modules

def reports(data, expected):
    print(data.strip(),flush=True)
    seen = set()
    for n, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data):
        if not {s.strip() for s in ax.split(",")} <= PERMITTED:
            raise ValueError(f"{n}: {ax}")
        seen.add(n)
    seen.update(re.findall(r"'([^']+)' does not depend on any axioms",data))
    if seen != set(expected):
        raise ValueError(f"missing or extra reports: {seen ^ set(expected)}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to retain integrity checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout",type=Path,help="pinned checkout containing lean/")
    parser.add_argument("suite",choices=SUITES)
    parser.add_argument("--built",action="store_true",help="use already built upstream modules")
    parser.add_argument("--compile-only",action="store_true",help="skip the second kernel replay")
    args = parser.parse_args()
    root = args.checkout.resolve()/"lean"
    os.chdir(root)
    os.environ.setdefault("LEAN_NUM_THREADS","2")
    targets,names = SUITES[args.suite]
    if not args.built:
        subprocess.run(["lake","--no-ansi","build",*targets],check=True)
    pinned()
    modules = {}
    for name in targets:
        modules.update(closure(name))
    print(" + ".join(targets),len(modules),"modules,",sum(modules.values()),"lines.",flush=True)
    for name in modules:
        if not (Path(".lake/build/lib/lean")/Path(*name.split("."))).with_suffix(".olean").is_file():
            raise ValueError("build the upstream module "+name)
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        env = dict(os.environ, LEAN_PATH=str(work)+os.pathsep+run("lake","env","printenv","LEAN_PATH").strip())
        seen = set()
        for name in names.split():
            f = HERE/(name+".lean")
            src = f.read_text()
            if re.search(r"\b(sorry|admit|native_decide|axiom|implemented_by|run_tac)\b",src):
                raise ValueError(f"Review trust-sensitive declaration in {f}")
            expected = ["IndependentAudit."+n for n in re.findall(r"^#print axioms ([\w.]+)",src,re.M)]
            decls = re.findall(r"^theorem (\w+)",src,re.M)
            if sorted(decls) != sorted(n.split(".")[-1] for n in expected):
                raise ValueError(f"missing local reports for {name}")
            if seen.intersection(expected) or len(set(expected)) != len(expected):
                raise ValueError(f"duplicate theorem checks in {name}")
            seen.update(expected)
            out = run("lean","--root="+str(HERE),"-DwarningAsError=true","-o",work/(name+".olean"),f,env=env)
            reports(out,expected)
            modules[name] = 0
        if args.compile_only:
            print(f"Compiled {len(seen)} theorem reports. Second kernel replay skipped.")
            return
        path = work/"modules.txt"
        path.write_text("\n".join(modules)+"\n")
        print(run("lean","--run",HERE.parent/"Replay.lean",path,env=env).strip(),flush=True)
        print("Passed",args.suite,"checks. No numerical cell-system witness was verified.",flush=True)


if __name__ == "__main__":
    main()
