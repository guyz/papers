"""Recompile into a fresh output directory and audit the printed dependencies."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
project = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here
os.chdir(here)
manifest = json.loads(Path('lake-manifest.json').read_text())
pin = next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib')
if (project / 'lean-toolchain').read_text().strip() != Path('lean-toolchain').read_text().strip():
    sys.exit('Lean version mismatch.')
paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                cwd=project, text=True).strip()
mathlib = project / '.lake/packages/mathlib'
revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=mathlib, text=True).strip()
if revision != pin:
    sys.exit('Mathlib revision mismatch.')
print(subprocess.check_output(['lean', '--version'], text=True).strip())
print('Mathlib', revision)
with tempfile.TemporaryDirectory() as tmp:
    build = Path(tmp, 'Point')
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + paths)
    lean = ['lean', '-DwarningAsError=true']
    for mod in ('Code', 'Share', 'Endpoints', 'Parameters', 'Tradeoff', 'Lower', 'Reader'):
        print('Checking', mod, flush=True)
        subprocess.run(lean + ['-o', str(build / (mod + '.olean')), 'Point/' + mod + '.lean'],
                       env=env, check=True)
    report = subprocess.check_output(lean + ['Point.lean'], env=env, text=True)
    print(report, end='')
    names = re.findall(r'^#print axioms (\S+)', Path('Point.lean').read_text(), re.M)
    for mod in ('Cyclic', 'Dense', 'Slots', 'Reroute'):
        src = Path(mod + '.lean').read_text()
        part = subprocess.check_output(lean + ['-o', str(Path(tmp, mod + '.olean')), mod + '.lean'],
                                       env=env, text=True)
        print(part, end='')
        report += part
        declared = re.findall(r'^#print axioms (\S+)', src, re.M)
        if set(declared) != {mod + '.' + n for n in re.findall(r'^theorem (\w+)', src, re.M)}:
            sys.exit('Incomplete axiom report in ' + mod)
        names.extend(declared)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for name in names:
        line = re.search("'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
        if line is None:
            sys.exit('Missing axiom report for ' + name)
        if line.group(1) and set(re.split(r',\s*', line.group(1))) - allowed:
            sys.exit('Unexpected axiom in ' + name)
    print('Verified', len(names), 'axiom reports.')
