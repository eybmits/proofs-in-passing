"""Cross-check a C++ closure interpreter against the independent literal-rule program.

Run from this directory after compiling check_interface.cpp to the desired path.
Pass the reference repository's second_order_zarankiewicz_numbers directory as the second argument.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
import random
import subprocess
import sys

if len(sys.argv) != 3:
    raise SystemExit('usage: crosscheck.py check-interface reference-package-directory')
sys.path.insert(0, str(Path(sys.argv[2]).resolve()))
from sodn.reference import closure_check

randomizer = random.Random(20261210)
binary = sys.argv[1]
summary = Counter()
for case in ('0008','0017','0026','0116','1124','2222'):
    skeleton = list(combinations(range(4),2)) + [(c,) for c in range(4) for _ in range(int(case[c]))]
    ones = [i*4+c for i, cs in enumerate(skeleton) for c in cs]
    free = sorted(set(range(56)) - set(ones))
    def coordinate(x):
        return x//4+1,x%4+1
    cases = []
    for k in range(19):
        for j in range(2):
            cells = randomizer.sample(free, k*2)
            cases.append(list(zip(cells[::2], cells[1::2])))
    inputs=''.join(' '.join(map(str, [len(edges), *(x for e in edges for x in e)]))+'\n' for edges in cases)
    run = subprocess.run([binary,case],input=inputs,text=True,capture_output=True,check=True)
    for es,res in zip(cases,run.stdout.splitlines(),strict=True):
        expected = closure_check(14,4,list(map(coordinate,ones)),[(coordinate(x),coordinate(y)) for x,y in es])['accepted']
        accepted,hall,tips,blocked,unsafe=map(int,res.split())
        assert bool(accepted) == expected
        assert not expected or (hall and tips)
        assert not unsafe
        summary['comparisons'] += 1
        summary['accepted' if accepted else 'rejected'] += 1
        summary['future_pairs_rejected_by_tip_test_and_direct_closure'] += blocked
print(json.dumps(summary,indent=2))
