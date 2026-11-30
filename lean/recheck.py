#!/usr/bin/env python3
"""Recheck standalone modules in a real Mathlib project; fail on missing reports or nonstandard axioms."""
import argparse
import collections
import pathlib
import re
import shutil
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('project', type=pathlib.Path)
p.add_argument('--include-candidates', action='store_true')
p.add_argument('--out', type=pathlib.Path, default=root/'local-recheck')
a = p.parse_args()
project = a.project.resolve()
if not project.is_dir() or not (project/'lean-toolchain').is_file() or shutil.which('lake') is None:
    sys.exit('A working Mathlib project and Lake are required; no verification executed.')
a.out.mkdir(parents=True, exist_ok=True)

def run(args):
    return subprocess.run(args, cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
version = run(['lake', 'env', 'lean', '--version'])
(a.out/'environment.txt').write_text(version.stdout + '\nlean-toolchain:\n' + (project/'lean-toolchain').read_text())
if version.returncode:
    sys.exit('Could not start Lean; see environment.txt')
manifest = project/'lake-manifest.json'
if manifest.exists():
    shutil.copyfile(manifest, a.out/'lake-manifest.json')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
files = sorted((root/'checked').glob('*.lean'))
if a.include_candidates:
    files += sorted((root/'candidate').glob('*.lean'))
failed = False
for f in files:
    source = f.read_text()
    expected = collections.Counter(re.findall(r'^#print axioms\s+(\S+)', source, re.M))
    result = run(['lake', 'env', 'lean', str(f.resolve())])
    (a.out/(f.stem+'.log')).write_text(result.stdout)
    reports = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result.stdout)
    missing = expected.copy()
    invalid = []
    for name, ax in reports:
        matches = [key for key in missing if missing[key] and (name == key or name.endswith('.'+key))]
        if len(matches) == 1:
            missing[matches[0]] -= 1
        extra = {x.strip() for x in ax.split(',') if x.strip()} - allowed
        if extra:
            invalid.append((name, sorted(extra)))
    errors = [line for line in result.stdout.splitlines() if re.search(r'\berror:', line, re.I)]
    ok = result.returncode == 0 and not any(missing.values()) and not invalid and not errors
    print(f'{f.name}: {"PASS" if ok else "FAIL"}; {len(reports)} axiom reports; exit={result.returncode}')
    if not ok:
        print('Missing:', +missing, 'Unexpected axioms:', invalid, 'Errors:', errors[:3])
        failed = True
sys.exit(1 if failed else 0)
