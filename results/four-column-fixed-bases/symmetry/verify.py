"""Replay the symmetric 14 × 4 theorem with Lean and two native closure implementations."""
import argparse
import os
import re
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path


HERE = Path(__file__).resolve().parent
EXPECTED = HERE / "expected"
ROWS, COLUMNS = 14, 4


def check_output(title, actual, receipt):
    expected = (EXPECTED / receipt).read_text().splitlines()
    if actual.splitlines() != expected:
        raise RuntimeError(f"{title} disagrees with {receipt}\n{actual}")
    print(f"{title} matched {receipt}", flush=True)


def check_witness(lean):
    mates = list(map(int, (HERE / "symmetric37.txt").read_text().split()))
    if len(mates) != 56 or mates.count(-1) != 20 or mates.count(-2) != 2:
        raise ValueError("Invalid singleton or hole count")
    for p, q in enumerate(mates):
        if q < -2 or q >= 56 or q == p or (q >= 0 and mates[q] != p):
            raise ValueError(f"Invalid partner at cell {p}")
    base = [{c for c in range(COLUMNS) if mates[4 * r + c] == -1} for r in range(ROWS)]
    if any(len(x & y) >= 2 for x, y in combinations(base, 2)):
        raise ValueError("The singleton base contains a rectangle")

    formal_source = (HERE / "Symmetric37.lean").read_text()
    def lean_list(name):
        definition = re.search(rf"^def {name} : List Nat := \[([\d, ]+)\]$", formal_source, re.M)
        if definition is None:
            raise ValueError(f"Missing Lean definition {name}")
        return [int(value) for value in definition[1].split(",")]

    labels = lean_list("labels")
    if len(labels) != 56:
        raise ValueError("Invalid Lean label count")
    for p, q in enumerate(mates):
        same = [i for i in range(56) if i != p and labels[p] > 0 and labels[i] == labels[p]]
        if (labels[p] == 0) != (q == -2) or same != ([q] if q >= 0 else []):
            raise ValueError(f"The printed board differs from the Lean display at cell {p}")

    rows = (0, 4, 3, 2, 1, 5, 8, 9, 6, 7, 12, 13, 10, 11)
    cols = (1, 0, 3, 2)
    permutation = [4 * rows[p // 4] + cols[p % 4] for p in range(56)]
    if permutation != lean_list("perm"):
        raise ValueError("The Lean permutation differs from the stated grid action")
    if any(mates[permutation[p]] != (permutation[q] if q >= 0 else q) for p, q in enumerate(mates)):
        raise ValueError("The grid action fails to preserve the display")

    result = subprocess.run([lean, str(HERE / "Symmetric37.lean")], capture_output=True, text=True, check=True)
    check_output("37-edge witness and Lean proof", result.stdout, "lean.txt")


def check_upper(cxx, seconds):
    with tempfile.TemporaryDirectory() as working:
        folder = Path(working)
        for name in ["classify", "replay3", "involutions"]:
            subprocess.run([cxx, "-O3", "-std=c++17", str(HERE / "src" / f"{name}.cpp"),
                            "-o", str(folder / name)], check=True)
        env = os.environ.copy()
        env.pop("Z14_SIGNED", None)
        env.pop("Z14_UNION_FIND", None)
        def run(name, *args):
            result = subprocess.run([str(folder / name), *map(str, args)], cwd=folder, env=env,
                                    capture_output=True, text=True, check=True)
            return result.stdout

        for engine in ["bit masks", "union-find"]:
            if engine == "union-find":
                env["Z14_UNION_FIND"] = "1"
            for mode, count in [("single", 5), ("double", 3)]:
                lines = "".join(run("involutions", mode, a, seconds) for a in range(count))
                check_output(f"{mode} transposition ({engine})", lines, mode + ".txt")
        check_output("Order-three pair orbits", run("classify", "three"), "order-three-orbits.txt")
        check_output("Order-three cycle pairs", run("replay3"), "order-three-cycles.txt")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=["all", "upper", "witness"], default="all")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--seconds-per-case", type=int, default=3600)
    args = parser.parse_args()
    if args.seconds_per_case < 1:
        parser.error("--seconds-per-case must be positive")
    if args.part != "upper":
        check_witness(args.lean)
    if args.part != "witness":
        check_upper(args.cxx, args.seconds_per_case)


if __name__ == "__main__":
    main()
