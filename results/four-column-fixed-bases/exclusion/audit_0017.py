"""Reconcile disjoint profile and root receipts for the (0,0,1,7) search.

Run python3 audit_0017.py ./replay-plan/type_search. This performs quick
shallow replays and reports only subtrees whose searches finished or advanced
to a succeeding sibling. A partially searched last subtree never counts.
"""
import argparse
import json
import re
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT_CELLS = ["3,2", "3,5", "3,10", "3,12", "3,18", "3,24", "3,25", "3,30"]


def receipt(stem):
    source = HERE / ("type_0017_" + stem)
    paths = [source.with_suffix(ext) for ext in (".out", ".log")]
    out, log = [p.read_text() if p.exists() else "" for p in paths]
    finished = "status=excluded" in out.splitlines()
    roots = [(int(r), edge) for r, edge in re.findall(r"^entered_root=(\d+) cells=([\d,]+)$", log, re.M)]
    depths = re.findall(r"leaves=0 full-tests=\d+ depths=([\d,]+)", log)
    counts = [int(x) for x in depths[-1].strip(",").split(",")] if depths else []
    return finished, roots, counts, log


def audit(binary):
    def replay(*args):
        run = subprocess.run(
            [binary, "0017", "60", "tips", "extra", "residual", "profile=3", *args],
            check=True, capture_output=True, text=True,
        )
        return [s for s in run.stdout.splitlines() if s.startswith("layer ")]

    finished = {i: receipt(f"profile{i}")[0] for i in [0, 2, 5]}
    completed_vertical = []
    for stem, expected in [("vertical0", "9,25"), ("vertical1", "5,29"), ("root25-29", "25,29")]:
        ok, roots, _, _ = receipt("profile1_" + stem)
        if ok and roots == [(0, expected)]:
            completed_vertical.append(expected)
    finished[1] = len(completed_vertical) == 3
    finished[6] = finished[1]

    proved_roots = set()
    for stem in ["full", "roots03", "root4", "roots567"]:
        ok, roots, _, _ = receipt("profile3_" + stem)
        assert all(ROOT_CELLS[i] == edge for i, edge in roots)
        assert [i for i, _ in roots] == sorted(set(i for i, _ in roots))
        complete = roots if ok else roots[:-1]
        proved_roots.update(i for i, _ in complete)

    # Prefix numbers in the unpartitioned worker include six earlier
    # depth-three prefixes, from roots 5 and 6. Recompute that offset.
    offset = len(replay("start=5", "stop=6", "prefix=3"))
    all_seven = replay("start=7", "stop=7", "prefix=3")
    assert len(set(all_seven)) == len(all_seven)
    baseline_ok, previous_roots, baseline_count, _ = receipt("profile3_roots567")
    baseline_last = -1
    if baseline_count and previous_roots == [(i, ROOT_CELLS[i]) for i in [5, 6, 7]]:
        # A reported entry may still be open. Earlier subtrees have returned.
        completed_count = max(0, baseline_count[3] - offset - int(not baseline_ok))
        assert completed_count <= len(all_seven)
        baseline_last = completed_count - 1
    proved_prefixes = set(range(baseline_last + 1))
    splits = {}
    for path in sorted(HERE.glob("type_0017_profile3_root7_split*-*.log")):
        match = re.fullmatch(r"type_0017_profile3_root7_split(\d+)-(\d+)\.log", path.name)
        if not match:
            continue
        first, last = map(int, match.groups())
        assert 0 <= first <= last < len(all_seven)
        split_arg = f"split=3,{first},{last}"
        subset = replay("start=7", "stop=7", "prefix=3", split_arg)
        assert subset == all_seven[first:last+1]
        stem = f"profile3_root7_split{first}-{last}"
        ok, roots, _, log = receipt(stem)
        visited = [int(x) for x in re.findall(r"^entered_prefix=(\d+)$", log, re.M)]
        if visited:
            assert roots == [(7, ROOT_CELLS[7])]
            assert visited == list(range(first, first + len(visited)))
            assert max(visited) <= last
        if ok:
            assert visited == list(range(first, last+1))
        complete = visited if ok else visited[:-1]
        splits[f"{first}-{last}"] = complete
        proved_prefixes.update(complete)
    if proved_prefixes == set(range(len(all_seven))):
        proved_roots.add(7)
    finished[3] = proved_roots == set(range(8))
    finished[4] = finished[3]
    return {
        "excluded_profiles": sorted(i for i, ok in finished.items() if ok),
        "profile1_excluded_vertical_orbits": completed_vertical,
        "profile3_excluded_roots": sorted(proved_roots),
        "profile3_roots56_depth3_offset": offset,
        "profile3_root7_depth3_count": len(all_seven),
        "profile3_root7_baseline_last_proved_zero_based": baseline_last,
        "profile3_root7_split_proved_zero_based": splits,
        "profile3_root7_remaining_zero_based": sorted(set(range(len(all_seven))) - proved_prefixes),
        "complete_skeleton_exclusion": all(finished.values()),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    args = parser.parse_args()
    print(json.dumps(audit(args.binary), indent=2))
