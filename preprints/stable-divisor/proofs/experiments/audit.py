"""Audit the source fingerprints and recorded Lean transcripts, then rerun both Python checks."""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def require(ok, field):
    if not ok:
        raise ValueError(field)


def audit():
    tracked = {}
    for line in (ROOT / 'evidence' / 'source-digests.txt').read_text().splitlines():
        digest, name = line.split('  ', 1)
        require(name not in tracked and Path(name).parts[0] in
                {'lean','experiments','review','evidence'} and '..' not in Path(name).parts, name)
        tracked[name] = digest
        require(sha256((ROOT / name).read_bytes()).hexdigest() == digest, name)
    lean = ROOT / 'lean'
    require(all(str(f.relative_to(ROOT)) in tracked for f in lean.rglob('*') if f.is_file()), 'Lean file inventory')
    require((ROOT / 'review/StableContent.lean').read_bytes() ==
            (lean / 'StableContent.lean').read_bytes(), 'statement sheet')
    requested = re.findall(r'^#print axioms (\S+)$', (lean / 'Check.lean').read_text(), re.M)
    report = (ROOT / 'evidence/axioms.log').read_text()
    recorded = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", report, re.M)
    require(len(set(requested)) == len(requested) == len(recorded) == 45, 'axiom count')
    require(requested == [name for name, _ in recorded] and 'Rect.stability' in requested, 'declarations')
    for name, axioms in recorded:
        require(set(axioms.split(', ')) == {'propext','Classical.choice','Quot.sound'}, name)
    require('Build completed successfully (8964 jobs).' in (ROOT/'evidence/build.log').read_text(), 'build')
    replay = (ROOT/'evidence/replay.log').read_text().strip()
    require('--fresh Rect' in replay and replay.endswith('Exit code 0'), 'replay')
    print(len(tracked), 'source and evidence digests verified. 45 recorded axiom checks. No Lean run.')
    for script in ('recur','fifteen'):
        result = subprocess.check_output([sys.executable, '-B',
                                          '-E', 'experiments/'+script+'.py'], cwd=ROOT)
        require(result == (ROOT/'evidence'/(script+'.txt')).read_bytes(), script)
        print(script, 'output matches transcript')


if __name__ == '__main__':
    audit()
