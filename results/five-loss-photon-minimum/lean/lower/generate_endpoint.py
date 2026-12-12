"""Translate the two compact SDP certificates into exact Lean Gram checks.

The input directory contains verify_small.py and small-{26,27}.json.gz.
The output directory receives one Lean module per spin sector and a summary.
No external Python packages are needed.
"""
import argparse
import gzip
import hashlib
import importlib.util
import json
import math
from fractions import Fraction
from itertools import chain
from pathlib import Path
from unittest.mock import patch


def gram(matrix):
    """Produce integer A,L,W with scale*(A-I)=L diag(W) L^T."""
    dim = len(matrix)
    den = 10**8 * math.lcm(*(x.denominator for x in chain.from_iterable(matrix)))
    raw = [[int(v * den) for v in row] for row in matrix]
    lower = [[0] * dim for _ in range(dim)]
    diag = []
    for i in range(dim):
        for k in range(i):
            v = raw[i][k] - sum(lower[i][r] * lower[k][r] * diag[r] for r in range(k))
            lower[i][k] = Fraction(v, diag[k])
        lower[i][i] = 1
        pivot = raw[i][i] - 1 - sum(lower[i][r]**2 * diag[r] for r in range(i))
        assert pivot > 0
        diag.append(Fraction(pivot))
    for k in range(dim):
        factor = math.lcm(*(Fraction(row[k]).denominator for row in lower))
        diag[k] /= factor**2
        for row in lower:
            row[k] = int(row[k] * factor)
    scale = math.lcm(*(v.denominator for v in diag))
    weights = [int(v * scale) for v in diag]
    return den, raw, scale, weights, lower


def hex_int(x):
    # Hexadecimal numerals avoid decimal conversion limits and roundoff.
    return hex(x)


def array(values):
    return '#[' + ', '.join(values) + ']'


def matrix(rows):
    return array(array(hex_int(v) for v in row) for row in rows)


def block_text(label, matrix_q):
    n = len(matrix_q)
    den, raw, scale, weights, lower = gram(matrix_q)
    return f'''/- Generated exactly from the compact endpoint certificate. -/
import EndpointGram

namespace FiveLoss.Endpoint.{label}
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def input : Input := ⟨{n}, {hex_int(den)}, {matrix(raw)}⟩
private def scale : ℤ := {hex_int(scale)}
private def weights : Array ℤ := {array(hex_int(w) for w in weights)}
private def lower : Array (Array ℤ) := {matrix(lower)}

theorem positive : input.Positive :=
  posDef_of_integer_gram input.den scale input.entry (lookup lower) (fun k => weights.getD k.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FiveLoss.Endpoint.{label}
'''


def load_verifier(directory):
    source = directory / 'verify_small.py'
    spec = importlib.util.spec_from_file_location('endpoint_coordinate_verifier', source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def capture(module, data):
    n = data['n']
    labels = [f'Q{spin}' for spin, _ in data['grams']]
    for spin in range(n % 2, 3*n+1, 2):
        pair_spins = range(abs(spin-n)//2, min(n, (spin+n)//2)+1)
        if any((n-a) % 2 == 0 for a in pair_spins):
            labels.append(f'S{spin}')
    blocks = []
    exact_pd = module.pd

    def record(matrix):
        blocks.append(matrix)
        return exact_pd(matrix)

    with patch.object(module, 'pd', record):
        module.verify(data)
    assert len(labels) == len(blocks)
    return [(f'N{n}{label}', block) for label, block in zip(labels, blocks)]


def input_text(certificates):
    parts = ['import EndpointSector', '', 'namespace FiveLoss.Endpoint', 'set_option maxRecDepth 20000', '']
    for data in certificates:
        n = data['n']
        grams = []
        for spin, upper in data['grams']:
            dim = min(n, (n+spin)//2) + 1 - abs(spin-n)//2
            raw = [[0]*dim for _ in range(dim)]
            assert len(upper) == dim*(dim+1)//2
            it = iter(upper)
            for i in range(dim):
                for j in range(i, dim):
                    raw[i][j] = raw[j][i] = next(it)
            tag = f'original{n}Q{spin}'
            grams.append(f'({spin}, {tag})')
            parts.append(f'def {tag} : Input := ⟨{dim}, {data["den"]}, {matrix(raw)}⟩\n')
        rows = [f'({l}, {a}, {b}, {w})' for l,a,b,w in data['detection']]
        chunks = []
        for i in range(0, len(rows), 20):
            chunk = f'detection{n}Part{i//20}'
            chunks.append(chunk)
            parts.append(f'private def {chunk} : List (ℕ × ℕ × ℕ × ℚ) := [\n  ' + ',\n  '.join(rows[i:i+20])+']\n')
        parts += [f'def compact{n} : Source := ⟨{n}, {data["trace_multiplier"]}, ['+', '.join(chunks)+'].flatten, ['+', '.join(grams)+']⟩', '']
    return '\n'.join(parts+['end FiveLoss.Endpoint', ''])


def emit(source, out):
    out.mkdir(parents=True, exist_ok=True)
    verifier = load_verifier(source)
    all_labels = []
    certificates = []
    for n in (26,27):
        with gzip.open(source / f'small-{n}.json.gz', 'rt') as file:
            data = json.load(file)
        assert data['n'] == n and data['depth'] == 5
        blocks = capture(verifier, data)
        names = [name for name, _ in blocks]
        all_labels.append(names)
        certificates.append(data)
        for name, matrix_q in blocks:
            (out / f'{name}.lean').write_text(block_text(name, matrix_q))
    (out / 'EndpointInputs.lean').write_text(input_text(certificates))
    imports = '\n'.join(f'import {name}' for names in all_labels for name in names)
    parts = ['import EndpointInputs', imports, '', 'namespace FiveLoss.Endpoint', 'open scoped ComplexOrder', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0','']
    runtime = ['import EndpointCertificates', '', 'open FiveLoss.Endpoint', '', 'def main : IO Unit := do']
    for data, names in zip(certificates, all_labels):
        n = data['n']
        parts += [f'def blocks{n} : List Input := [' + ', '.join(f'{name}.input' for name in names) + ']', '']
        for spin, _ in data['grams']:
            tag = f'N{n}Q{spin}'
            parts += [f'theorem original{n}Q{spin}_positive : original{n}Q{spin}.Positive :=',
                      f'  positive_of_scaled original{n}Q{spin} {tag}.input (by decide +kernel) (by decide +kernel) (by decide +kernel) {tag}.positive', '']
        parts += [f'theorem checked{n} : AllPositive blocks{n} ∧ AllPositive (compact{n}.grams.map Prod.snd) ∧',
                  f'    (8 * compact{n}.trace = -1/2) ∧',
                  f'    compact{n}.detection.all (validDetection {n}) = true :=',
                  '  ⟨⟨' + ', '.join(f'{name}.positive' for name in names) + ', True.intro⟩, ⟨' + ', '.join(f'original{n}Q{j}_positive' for j,_ in data['grams']) + ', True.intro⟩, by decide +kernel, by decide +kernel⟩',
                  f'#print axioms checked{n}', '',
                  f'theorem noGramBalance{n} (v : ℕ → (p : Input) → Fin p.dim → Fin p.dim → ℂ) :',
                  f'    gramBalance v blocks{n} 0 ≠ (-1/2 : ℝ) := by',
                  f'  exact ne_of_gt (lt_of_lt_of_le (by norm_num) (balance_nonneg checked{n}.1 v 0))',
                  f'#print axioms noGramBalance{n}', '']
        for name in names:
            if 'S' in name:
                spin = name.split('S')[1]
                runtime.append(f'  unless Sector.agrees (Sector.slack compact{n} {spin}) {name}.input do throw (IO.userError "mismatch at n={n}, doubled spin {spin}")')
        runtime.append(f'  IO.println "Matched every n={n} seed block"')
    parts += ['end FiveLoss.Endpoint', '']
    (out / 'EndpointCertificates.lean').write_text('\n'.join(parts))
    (out / 'SectorReplay.lean').write_text('\n'.join(runtime)+'\n')
    files = sorted(['EndpointCertificates.lean', 'SectorReplay.lean', 'EndpointInputs.lean'] + [name+'.lean' for names in all_labels for name in names])
    manifest = ''.join(hashlib.sha256((out / f).read_bytes()).hexdigest() + '  ' + f + '\n' for f in files)
    (out / 'endpoint-sha256.txt').write_text(manifest)
    print(len(files), 'generated Lean files;', hashlib.sha256(manifest.encode()).hexdigest(), 'manifest SHA-256')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    emit(args.source, args.out)
