"""Translate the sparse rational JSON witnesses without generating any coefficient or proof."""
import argparse
import json
from fractions import Fraction
from pathlib import Path


def row_name(n, i):
    if 0 <= i < n+1:
        return f'.coordinate {i}'
    start = n+1
    if i < start+max(0,n-5):
        return f'.difference {i-start+6}'
    return f'.shadow {i-start-max(0,n-5)}'


def generate(data):
    parts = ['import TwoCopy', 'import Mathlib.Tactic.IntervalCases', '', 'namespace FiveLoss.TwoCopy', '', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0', '']
    for key, cert in sorted(data.items(), key=lambda pair: int(pair[0])):
        n = int(key)
        ys = cert['y']
        assert len(ys) == 2 + min(n,5)
        terms = [(row, Fraction(y)) for row, y in zip(['.first', '.total', *(f'.difference {i}' for i in range(1,min(n,5)+1))], ys)]
        for k, value in cert['lambda'].items():
            i = int(k)
            assert 0 <= i < 2*(n+1) + max(0,n-5)
            terms.append((row_name(n, i), -Fraction(value)))
        parts += [f'def dual{n} : List Term := [', ',\n'.join(f'  ⟨{r}, {c}⟩' for r,c in terms) + ']', '']
        parts += [f'theorem excluded{n} : ¬ Feasible {n} :=', f'  exclude dual{n} (by decide +kernel) (by decide +kernel) (by decide +kernel)', '']
    parts += ['theorem excludedThrough25 {n : ℕ} (h : n ≤ 25) : ¬ Feasible n := by', '  interval_cases n <;> first | ' + ' | '.join(f'exact excluded{n}' for n in range(26)), '', '#print axioms excludedThrough25', '', 'end FiveLoss.TwoCopy', '']
    return '\n'.join(parts)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('short', type=Path, help='small-n-scalar.json for n=1…10')
    p.add_argument('json', type=Path, help='two-copy-lower-d6.json for n=11…25')
    p.add_argument('lean', type=Path)
    args = p.parse_args()
    data = json.loads(args.json.read_text())
    assert {int(k) for k in data} == set(range(11,26))
    low = json.loads(args.short.read_text())
    assert {int(k) for k in low} == set(range(1,11))
    # At zero photons the normalization rows give A₀=4 and A₀=2.
    zero = {'0': {'y': ['-1/2', '1/2'], 'lambda': {}}}
    args.lean.write_text(generate(zero | low | data))
