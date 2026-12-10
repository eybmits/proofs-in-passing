"""Check every witness using Lean 4.35.0 and the standard library."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean', help='Lean executable to run')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    records = json.loads((root / 'all-bases-37.json').read_text())
    expected = {''.join(map(str, parts))
                for parts in itertools.combinations_with_replacement(range(9), 4)
                if sum(parts) == 8}
    if set(records) != expected or len(expected) != 15:
        raise ValueError('incomplete coverage of singleton types')
    with tempfile.TemporaryDirectory() as output:
        for name in sorted(records):
            mate = records[name]['mate']
            if len(mate) != 56 or any(q not in (-2, -1) and
                    (not 0 <= q < 56 or p == q or mate[q] != p) for p, q in enumerate(mate)):
                raise ValueError(f'invalid matching for {name}')
            subprocess.run([sys.executable, str(root / 'generate.py'), '--base', name,
                            '--output-dir', output], check=True)
            trace = Path(output) / f'Base{name}.lean'
            if name == '0017' and trace.read_bytes() != (root / trace.name).read_bytes():
                raise ValueError('deposited Lean source differs from the generated trace')
            subprocess.run([args.lean, str(trace)], cwd=root, check=True)
    print('Lean verified all 15 maximum-base witnesses.')


if __name__ == '__main__':
    main()
