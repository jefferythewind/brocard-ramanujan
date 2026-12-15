#!/usr/bin/env python3
"""Check the selected Lean proof from source with a pinned Mathlib installation.

Python 3.10+ and Lean 4.34.1. No network operations. Default mode builds the
entire proof. --bridge checks only the implications from the spectral input and
the elementary cutoff. It deliberately omits Final, Audit and the certificate.
"""
from pathlib import Path
import argparse, concurrent.futures as futures, hashlib, json, os, re
import subprocess, sys, tempfile

base = Path(__file__).resolve().parent
pins = json.loads((base / 'pins.json').read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--mathlib', type=Path, required=True, help='pinned Mathlib checkout with compiled cache')
parser.add_argument('--oai', type=Path, required=True, help='openai/math/lean directory')
parser.add_argument('--tariolle', type=Path, help='Tariolle/brocard-ramanujan/lean directory')
parser.add_argument('--bridge', action='store_true')
parser.add_argument('--jobs', type=int, default=3)
parser.add_argument('--replay', action='store_true', help='also replay the proof graph in a fresh kernel environment')
args = parser.parse_args()
if args.jobs < 1 or not args.bridge and not args.tariolle:
    parser.error('Use positive --jobs and provide --tariolle for a full build')
ml = args.mathlib.resolve()
oai = args.oai.resolve()
tar = args.tariolle.resolve() if args.tariolle else None
version = subprocess.check_output(['lean', '--version'], text=True, cwd=base).strip()
print(version, flush=True)
if '4.34.1' not in version or '5045d0056413266e57c625dcd7c365b10e377c52' not in version:
    raise SystemExit('Lean toolchain mismatch')

def checked(folder, name, key=None):
    data = (folder / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != pins[key or name]:
        raise ValueError(f'Unexpected file contents: {folder / name}')
    return data

manifest = json.loads(checked(ml, 'lake-manifest.json'))
libs = [ml] + [ml / '.lake/packages' / p['name'] for p in manifest['packages']]
cache = [folder / '.lake/build/lib/lean' for folder in libs]
if not (cache[0] / 'Mathlib').is_dir():
    raise SystemExit('Prepare the pinned Mathlib cache first. See README.md.')
roots = ['Factorial','TwoPoint'] if args.bridge else ['JointAudit']
line = re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?([A-Za-z0-9._]+)', re.M)
deps, own, reports = {}, set(), {}
ignore = {'Mathlib', 'Batteries', 'Lean', 'Init', 'Std', 'Qq', 'Aesop'}

with tempfile.TemporaryDirectory(prefix='weighted-proof-') as tmp:
    work = Path(tmp)
    (work / "lean-toolchain").write_bytes((base / "lean-toolchain").read_bytes())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work] + cache)),
               LEAN_NUM_THREADS='2')
    if not args.bridge:
        gen = work / 'make_certificate.py'
        gen.write_bytes(checked(tar, gen.name, 'Tariolle/' + gen.name))
        subprocess.run([sys.executable, '-I', '-B', gen.name], check=True, cwd=work)
        for key in pins:
            if key.startswith('BrocardKernel/'):
                checked(work, key)
        print('All 43 generated certificate files match the pinned hashes.', flush=True)

    def add(m):
        if m in deps or m.split('.')[0] in ignore:
            return
        f = m.replace('.', '/') + '.lean'
        if f.startswith('OAI/'):
            src = checked(oai, f)
        elif f.startswith('BrocardKernel/'):
            src = checked(work, f)
        elif m in ('KernelSmall', 'KernelSound'):
            src = checked(tar, f, 'Tariolle/' + f)
        else:
            own.add(m)
            src = (base / 'lean' / f).read_bytes()
        (work / f).parent.mkdir(exist_ok=True, parents=True)
        (work / f).write_bytes(src)
        deps[m] = line.findall(src.decode('utf-8'))
        for dep in deps[m]:
            add(dep)
    for root in roots:
        add(root)
    print(f'{len(deps)} source modules, including {len(own)} project modules', flush=True)
    if not args.bridge and len(deps) != 863:
        raise RuntimeError('Unexpected dependency graph')

    def compile_module(m):
        src = m.replace('.', '/')
        cmd = ['lean', '-j2', '-s65536', '-DautoImplicit=false', '-o', src+'.olean', src+'.lean']
        proc = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        output = proc.stdout
        if proc.returncode or any(s in output for s in ('sorryAx', 'native_decide', "uses 'sorry'")):
            raise RuntimeError(m + '\n' + output)
        return output

    done, pending = set(), {}
    with futures.ThreadPoolExecutor(args.jobs) as pool:
        while len(done) < len(deps):
            for m, ds in deps.items():
                if m not in done and m not in pending.values() and all(d not in deps or d in done for d in ds):
                    pending[pool.submit(compile_module, m)] = m
            if not pending:
                raise RuntimeError('Dependency cycle')
            for task in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                m = pending.pop(task)
                reports[m] = task.result()
                done.add(m)
                if m in own or m in ('KernelSmall', 'BrocardKernel.Certificate'):
                    print(reports[m], end='')
                if m in own or len(done) % 25 == 0:
                    print(f'[{len(done)}/{len(deps)}] {m}', flush=True)

    checked_names = ['Weighted.sharpened_of_global','Weighted.weighted_of_global','Weighted.cutoff_of_weighted','Weighted.paired_of_global']
    if not args.bridge:
        checked_names += ['Weighted.spectral','Weighted.sharpened','Weighted.refined',
                          'Weighted.weighted','Weighted.cutoff','Weighted.indices',
                          'Weighted.pairs','Audit.height','Audit.brocard','JointAudit.paired','JointAudit.original',
                          'JointAudit.cutoff','JointAudit.pairs']
    text = '\n'.join(reports.values())
    for name in checked_names:
        hit = re.search(re.escape("'" + name + "' depends on axioms: [") + r'([^\]]*)\]', text)
        if not hit or set(hit.group(1).split(', ')) != {'propext', 'Classical.choice', 'Quot.sound'}:
            raise RuntimeError('Missing or unexpected axiom report for ' + name)

    if args.replay:
        subprocess.run(['lean', '-s65536', '--run', str(base / 'ReplayAudit.lean'),
                        'bridge' if args.bridge else 'full'], cwd=work, env=env, check=True)
    print('PASS: conditional bridge only' if args.bridge else 'PASS: full Audit.height and Audit.brocard')
