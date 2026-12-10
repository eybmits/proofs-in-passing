"""Rebuild and exhaust the five inequivalent profiles in a fresh directory.

Usage: python3 reproduce_0017.py --out replay
Requires Python 3 and a C++17 compiler. Uses one worker, serially.
"""
import argparse
import hashlib
import json
import os
import platform
import subprocess
from pathlib import Path

from structural_bounds import column_profiles


HERE = Path(__file__).resolve().parent
CASES = [
    ("profile0", ["swap", "profile=0"]),
    ("profile2", ["swap", "profile=2"]),
    ("profile5", ["profile=5"]),
    ("profile1_vertical03_2", ["profile=1", "force=9,25"]),
    ("profile1_vertical02_3", ["profile=1", "force=5,29"]),
    ("profile1_vertical2_3", ["profile=1", "force=25,29"]),
    ("profile3", ["profile=3"]),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new directory for receipts")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--seconds-per-case", type=int, default=86400)
    parser.add_argument("--plan", action="store_true", help="build and write the job manifest only")
    args = parser.parse_args()
    if args.seconds_per_case < 1:
        parser.error("seconds per case must be positive")
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=False)
    cpp = HERE / "type_search.cpp"
    binary = output / "type_search"
    build = [args.cxx, "-O3", "-std=c++17", "-DNDEBUG", str(cpp), "-o", str(binary)]
    subprocess.run(build, check=True)
    manifest = {
        "platform": platform.platform(),
        "compiler_version": subprocess.check_output([args.cxx, "--version"], text=True).splitlines()[0],
        "build_argv": build,
        "source_sha256": digest(cpp),
        "binary_sha256": digest(binary),
        "profiles": column_profiles((0, 0, 1, 7)),
        "jobs": [],
        "complete_skeleton_exclusion": False,
    }
    assert len(manifest["profiles"]) == 7
    for label, selection in CASES:
        argv = [str(binary), "0017", str(args.seconds_per_case), "tips", "extra", "residual", *selection]
        manifest["jobs"].append({"case": label, "argv": argv, "status": "pending"})

    def save():
        temporary = output / "manifest.partial"
        temporary.write_text(json.dumps(manifest, indent=2) + "\n")
        temporary.replace(output / "manifest.json")

    save()
    if args.plan:
        return
    for job in manifest["jobs"]:
        stdout, stderr = [output / (job["case"] + "." + ext) for ext in ("out", "log")]
        with stdout.open("w") as out, stderr.open("w") as log:
            result = subprocess.run(job["argv"], stdout=out, stderr=log)
        statuses = [s for s in stdout.read_text().splitlines() if s.startswith("status=")]
        job.update(returncode=result.returncode, status=statuses[-1][7:] if statuses else "missing",
                   stdout_sha256=digest(stdout), stderr_sha256=digest(stderr))
        save()
        if result.returncode or job["status"] != "excluded":
            raise SystemExit(f"{job['case']} ended with {job['status']}; see its receipt")
    manifest["complete_skeleton_exclusion"] = True
    save()
    print("All seven labeled profiles excluded, including the two reflected cases.")


if __name__ == "__main__":
    main()
