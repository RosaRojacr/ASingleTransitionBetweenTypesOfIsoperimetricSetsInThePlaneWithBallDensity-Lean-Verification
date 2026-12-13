#!/usr/bin/env python3
"""Check the entire split edition from source using pre-built, pinned dependencies."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
src = root / 'Lean'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--packages', type=Path, default=root / '.lake/packages',
                    help='directory of pinned Mathlib and Lake dependency checkouts')
parser.add_argument('-j', type=int, choices=range(1, 9), default=2, help='concurrent modules')
args = parser.parse_args()
libs = []
for dep in json.loads((root / 'lake-manifest.json').read_text())['packages']:
    path = (args.packages / dep['name']).resolve()
    actual = subprocess.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True).strip()
    if actual != dep['rev']:
        raise SystemExit(f"Wrong revision: {path} requires {dep['rev']}")
    lib = path / '.lake/build/lib/lean'
    if lib.exists():
        libs.append(lib)
if not any((lib / 'Mathlib.olean').is_file() for lib in libs):
    raise SystemExit('Missing Mathlib.olean. Run lake exe cache get first.')

env = {k: v for k, v in os.environ.items() if not k.startswith('LEAN_')}
env['ELAN_TOOLCHAIN'] = (root / 'lean-toolchain').read_text().strip()
version = subprocess.check_output(['lean', '--version'], cwd=root, env=env, text=True).strip()
if '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' not in version:
    raise SystemExit('Unexpected Lean compiler: ' + version)
print(version, flush=True)
paths = {'.'.join(p.relative_to(src).with_suffix('').parts): p.relative_to(src) for p in src.rglob('*.lean')}
graph = {}
for name, rel in paths.items():
    deps = set(re.findall(r'^import (\S+)', (src / rel).read_text(encoding='utf8'), re.M))
    graph[name] = deps - {'Mathlib'}
    if not graph[name] <= paths.keys():
        raise SystemExit(f'Missing imports in {name}: {graph[name] - paths.keys()}')
reachable = set()
def visit(name):
    if name not in reachable:
        reachable.add(name)
        for dep in graph[name]:
            visit(dep)
visit('Book')
if reachable != paths.keys():
    raise SystemExit(f'Unreachable modules: {paths.keys() - reachable}')

def check(name):
    rel = paths[name]
    obj = build / rel.with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    # Preserve the reviewed build policy: the imported library permits style
    # warnings. The paper, its acceptance tests and the audit are strict.
    flags = ['-E', 'hasSorry']
    if name.startswith(('Paper.', 'Acceptance.', 'Audit.')):
        flags.append('-DwarningAsError=true')
    proc = subprocess.run(['lean', '-j1', *flags, '-o', obj, rel],
                          env=env, cwd=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise SystemExit(f'{rel}:\n{proc.stdout}')
    for axioms in re.findall(r'depends on axioms: \[([^\]]*)\]', proc.stdout):
        extra = {k.strip() for k in axioms.split(',')} - {'propext', 'Classical.choice', 'Quot.sound'}
        if extra:
            raise SystemExit(f'{rel}: unexpected axioms {extra}')
    if name.startswith('Acceptance.') and proc.stdout.strip():
        print(proc.stdout.strip(), flush=True)
    else:
        for line in proc.stdout.splitlines():
            if 'warning:' in line:
                print(line, flush=True)

with tempfile.TemporaryDirectory(prefix='ball-density-') as tmp, ThreadPoolExecutor(args.j) as pool:
    build = Path(tmp)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *libs]))
    order = TopologicalSorter(graph)
    order.prepare()
    running = {}
    ready = []
    n = 0
    while order.is_active():
        ready.extend(sorted(order.get_ready(), reverse=True))
        while ready and len(running) < args.j:
            name = ready.pop()
            running[pool.submit(check, name)] = name
        done, _ = wait(running, return_when=FIRST_COMPLETED)
        for future in done:
            future.result()
            name = running.pop(future)
            order.done(name)
            n += 1
            if n == 1 or n % 20 == 0 or name == 'Book':
                print(f'{n}/{len(paths)}  {name}', flush=True)
print('All split modules passed.')
