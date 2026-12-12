"""Use only the Python standard library to recheck evidence. Does not execute Lean."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

if sys.version_info < (3, 11):
    sys.exit('Run with Python 3.11 or later.')
HERE = Path(__file__).resolve().parent
BASE = HERE / 'classes-lean'
logs = sorted(BASE.rglob('AUDIT.log'))
if len(logs) != 5:
    raise ValueError('Expected five project audit logs')
seen = set()
for log in logs:
    data = log.read_text()
    if not data.rstrip().endswith('leanchecker EXIT 0') or 'Exact union [propext, Classical.choice, Quot.sound].' not in data:
        raise ValueError(log)
    hashes = re.findall(r'^SHA256 ([a-f0-9]{64}) (.+)$', data, re.M)
    for digest, rel in hashes:
        f = (BASE / rel).resolve()
        if BASE not in f.parents or hashlib.sha256(f.read_bytes()).hexdigest() != digest:
            raise ValueError(rel)
        seen.add(f)
    modules = {f.stem for f in log.parent.glob('*.lean')}
    replay = re.findall(r'^replaying (\w+)\s*$', data, re.M)
    if sorted(replay) != sorted(modules):
        raise ValueError('Replay inventory mismatch in ' + str(log))
    print(log.relative_to(HERE), len(hashes), 'fingerprints and', len(modules), 'logged module replays')
expected = {p for p in BASE.rglob('*') if p.is_file() and '.lake' not in p.parts
            and (p.suffix in {'.lean','.json','.toml'} or p.name in {'lean-toolchain','check.py'})}
if seen != expected:
    raise ValueError(('Audit coverage mismatch', sorted(seen ^ expected)))
print(len(seen), 'distinct Lean source, build and checker inputs match the prior audit logs.')
result = subprocess.check_output([sys.executable,'-B',str(HERE/'verify'/'classes.py')])
if json.loads(result) != json.loads((HERE/'examples'/'results.json').read_text()):
    raise ValueError('Fresh finite computation differs from saved output')
print('Finite checks match the saved example. This check does not rerun the Lean kernel.')
