"""Check a release, optionally recompute examples or rebuild and replay the proof."""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGETS = ["GateLean." + n for n in (
    "universality", "quantitative", "universal_positive_powers",
    "shifted_positive_powers", "explicit_gap", "full_gate")]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, why):
    if not ok:
        raise SystemExit("FAIL " + why)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def digest(name):
    return hashlib.sha3_256((ROOT / name).read_bytes()).hexdigest()


def reports(build, replay):
    for name in TARGETS:
        pats = [(build, "'" + re.escape(name) + r"' depends on axioms:\s*"),
                (replay, "CLOSURE " + re.escape(name) + r" [^\n]*?axioms=")]
        for log, pattern in pats:
            matches = re.findall(pattern + r"\[([^\]]*)\]", log)
            need(len(matches) == 1 and set(matches[0].replace(",", " ").split()) == AXIOMS,
                 "absent or unexpected axiom report for " + name)
    need("OK joint kernel replay and raw expression audit" in replay, "replay incomplete")
    need("REPLAY accepted modules=16 declarations=266 theorems=242" in replay,
         "unexpected replay count")


def records():
    files = set()
    for line in read("SHA3-256SUMS.txt").splitlines():
        h, name = line.split("  ", 1)
        path = Path(name)
        need(not path.is_absolute() and ".." not in path.parts and name not in files, name)
        need(digest(name) == h, "release digest " + name)
        files.add(name)
    need({"paper.pdf", "paper.tex", "verification/build.txt", "verification/replay.txt",
          "verification/examples.txt", "Replay.lean", "verify.py"} <= files, "manifest")
    build, replay = read("verification/build.txt"), read("verification/replay.txt")
    version = read("lean-toolchain").strip().split(":v")[-1]
    need(build.startswith("Lean (version " + version + ","), "Lean pin")
    deps = json.loads(read("lake-manifest.json"))["packages"]
    need(len(deps) == 9, "package count")
    for p in deps:
        need(p["name"] + " " + p["rev"] in build.splitlines(), "package " + p["name"])
    mods = read("order.txt").split()
    sources = ["GateLean.lean" if m == "GateLean" else "GateLean/" + m + ".lean"
               for m in mods]
    old = re.findall(r"^Lean (\S+\.lean) ([a-f0-9]{64})$", build, flags=re.M)
    need(len(set(sources)) == 16 and set(sources) <= files and
         old == [(p, digest(p)) for p in sources], "archived module hashes or order")
    names = ["GateLean" if m == "GateLean" else "GateLean." + m for m in mods]
    need(re.findall(r"^MODULE (\S+)", replay, flags=re.M) == names, "replay module list")
    reports(build, replay)
    print(f"PASS {len(files)} release files, 9 dependencies, 16 sources, 6 archived axiom reports")


def capture(cmd):
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", errors="replace")
    print(result.stdout, end="")
    result.check_returncode()
    return result.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--examples", action="store_true", help="rerun the integer tests")
    ap.add_argument("--lean", action="store_true", help="use Lake to build and replay")
    args = ap.parse_args()
    records()
    if args.examples:
        got = capture([sys.executable, "-B", "examples/check.py"])
        need(got.splitlines() == read("verification/examples.txt").splitlines(),
             "example transcript mismatch")
        print("PASS examples reproduced")
    if args.lean:
        need(shutil.which("lake"), "Lake not found on PATH")
        subprocess.run(["lake", "build", "GateLean"], cwd=ROOT, check=True)
        lean = ["lake", "env", "lean", "-j1", "-DwarningAsError=true"]
        build = capture(lean + ["GateLean.lean"])
        replay = capture(lean + ["--run", "Replay.lean", "order.txt", *TARGETS])
        reports(build, replay)
        print("PASS fresh Lean check and kernel replay")


if __name__ == "__main__":
    main()
