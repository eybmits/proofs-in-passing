"""Build and replay the compact arithmetic proofs with the project's pinned Lean."""
import argparse
import concurrent.futures
import hashlib
import os
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

from generate_endpoint import emit
from checkpointed_proof import write_modules


PROJECT = Path(__file__).resolve().parent
STANDARD = '[propext, Classical.choice, Quot.sound]'


def run(args, *, env=None, cwd=None):
    p = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f'{args[-1]} returned {p.returncode}\n{p.stdout}')
    return p.stdout


def proof_module(n, spin):
    return f'''import EndpointInputs
import N{n}S{spin}

namespace FiveLoss.Endpoint
open scoped ComplexOrder
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem reconstructed{n}S{spin} : (Sector.asMatrix N{n}S{spin}.input.dim (Sector.slack compact{n} {spin})).PosDef :=
  Sector.posDef_of_agrees (by decide +kernel) N{n}S{spin}.positive
#print axioms reconstructed{n}S{spin}
end FiveLoss.Endpoint
'''


def audit(text, expected):
    found = [s for s in text.splitlines() if 'depends on axioms:' in s]
    if len(found) != expected or any(not s.endswith(STANDARD) for s in found):
        raise RuntimeError(f'Unexpected theorem dependency report\n{text}')
    for line in found:
        print(line, flush=True)


def replay(args, work):
    emit(args.source, work)
    if (work/'endpoint-sha256.txt').read_bytes() != (PROJECT/'endpoint-sha256.txt').read_bytes():
        raise RuntimeError('Generated source differs from the recorded SHA-256 manifest')
    if not shutil.which('lake'):
        raise RuntimeError('The pinned Lean toolchain and Lake are required on PATH')
    lean = run(['lake','env','which','lean'], cwd=PROJECT).strip()
    lean_path = run(['lake','env','printenv','LEAN_PATH'], cwd=PROJECT).strip()
    env = dict(os.environ, LEAN_PATH=str(work)+os.pathsep+lean_path)

    def compile_file(p):
        return run([lean, '-R', str(p.parent), '-o', str(work/(p.stem+'.olean')), str(p)], env=env, cwd=PROJECT)

    def batch(files, jobs):
        outputs = []
        with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
            futures = {ex.submit(compile_file, p): p for p in files}
            for i, done in enumerate(concurrent.futures.as_completed(futures),1):
                outputs.append(done.result())
                if i % 10 == 0 or i == len(files):
                    print(f'Checked {i} of {len(files)} modules', flush=True)
        return outputs

    compile_file(PROJECT/'EndpointGram.lean')
    compile_file(PROJECT/'EndpointSector.lean')
    compile_file(work/'EndpointInputs.lean')
    blocks = sorted(work.glob('N*.lean'),key=lambda p:-p.stat().st_size)
    only_shard = bool(args.sector or args.dimension_range)
    selected = []
    selected_blocks = []
    found = set()
    for p in blocks:
        if 'S' not in p.stem:
            continue
        n, spin = map(int, p.stem[1:].split('S'))
        pair_dimension = min(n, (n+spin)//2) + 1 - abs(n-spin)//2
        if only_shard:
            in_range = args.dimension_range and args.dimension_range[0] <= pair_dimension <= args.dimension_range[1]
            include = (n, spin) in args.sector or in_range
        else:
            include = args.kernel_all or pair_dimension <= 10
        if include:
            found.add((n,spin))
            target = work/f'Rebuilt{n}S{spin}.lean'
            target.write_text(proof_module(n,spin))
            selected.append(target)
            selected_blocks.append(p)
    if set(args.sector) - found:
        raise ValueError(f'No nonempty seed for {set(args.sector)-found}')
    if only_shard:
        if not selected:
            raise ValueError('No nonempty seed in the requested dimension range')
        batch(selected_blocks, args.jobs)
    else:
        batch(blocks, args.jobs)
        audit(compile_file(work/'EndpointCertificates.lean'), 4)
        print(run([lean, '-R', str(work), '--run', str(work/'SectorReplay.lean')], env=env, cwd=PROJECT), end='')
    if args.checkpoints:
        compile_file(PROJECT/'EndpointStages.lean')
        checkpoint_hashes = dict(reversed(line.split('  ',1)) for line in
                                 (PROJECT/'checkpoint-sha256.txt').read_text().splitlines())
        for n, spin in sorted(found):
            raw = run([lean, '-R', str(PROJECT), '--run', str(PROJECT/'StageValues.lean'), str(n), str(spin)], env=env, cwd=PROJECT)
            data, proofs, final = write_modules(work, n, spin, json.loads(raw))
            for proposal in [data, *proofs, final]:
                expected = checkpoint_hashes.get(proposal.name)
                if expected and hashlib.sha256(proposal.read_bytes()).hexdigest() != expected:
                    raise RuntimeError(f'Checkpoint source hash mismatch for {proposal.name}')
            compile_file(data)
            batch(proofs, min(args.jobs, 2))
            audit(compile_file(final), 1)
    else:
        for output in batch(selected, min(args.jobs, 2)):
            audit(output, 1)
    print(f'Passed {len(selected_blocks) if only_shard else len(blocks)} matrix proofs and {len(selected)} proofs of direct sector reconstruction')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='Directory containing verify_small.py and small-{26,27}.json.gz')
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--kernel-all', action='store_true', help='Attempt direct kernel reduction of all 80 sector reconstructions (resource intensive)')
    parser.add_argument('--sector', nargs=2, type=int, action='append', default=[], metavar=('N','DOUBLED_SPIN'), help='Replay only the named direct sector proof. Repeat for multiple sectors.')
    parser.add_argument('--dimension-range', nargs=2, type=int, metavar=('LOW','HIGH'), help='Replay direct proofs only for the inclusive range of intermediate-spin dimensions')
    parser.add_argument('--checkpoints', action='store_true', help='Split each selected sector proof into exact arithmetic checkpoints')
    parser.add_argument('--recorded', action='store_true', help='Replay the individual sector proofs listed in verified-sectors.json')
    args = parser.parse_args()
    args.sector = [tuple(x) for x in args.sector]
    if args.recorded:
        verified = json.loads((PROJECT/'verified-sectors.json').read_text())
        digest = hashlib.sha256((PROJECT/'endpoint-sha256.txt').read_bytes()).hexdigest()
        if verified['source_manifest_sha256'] != digest:
            parser.error('Recorded sectors belong to a different source manifest')
        key = 'checkpointed_kernel_doubled_spins' if args.checkpoints else 'direct_kernel_doubled_spins'
        args.sector.extend((int(n), spin) for n, spins in verified[key].items() for spin in spins)
        if not args.sector:
            parser.error('No sectors of this type are recorded')
    if args.checkpoints and not (args.sector or args.dimension_range):
        parser.error('--checkpoints requires a sector or dimension shard')
    if args.kernel_all and (args.sector or args.dimension_range):
        parser.error('Choose the full replay or a selected shard')
    if args.dimension_range and not 1 <= args.dimension_range[0] <= args.dimension_range[1]:
        parser.error('Use a positive inclusive dimension range')
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    with tempfile.TemporaryDirectory(prefix='five-loss-lean-') as directory:
        replay(args, Path(directory))
