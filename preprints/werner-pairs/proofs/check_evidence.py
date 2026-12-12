"""Regenerate both exact certificates and check the earlier Lean run against its inputs."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def require(condition, context):
    if not condition:
        raise RuntimeError(context)


def certificates():
    for name, args in [('pairs.json', []), ('pairs4.json', ['4', '--terms'])]:
        expected = (HERE / 'certs' / name).read_bytes()
        actual = subprocess.check_output([sys.executable, '-B', 'pairs.py', *args], cwd=HERE / 'verify')
        require(actual == expected, 'Certificate differs: ' + name)
        print(name, 'regenerated exactly')


def check_log():
    lean = HERE / 'lean'
    log = (lean / 'AUDIT.log').read_text()
    files = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
             for p in lean.iterdir() if p.is_file() and
             (p.suffix in {'.lean', '.toml', '.json'} or p.name in {'lean-toolchain', 'check.py'})}
    recorded = re.findall(r'^SHA256 ([0-9a-f]{64}) (\S+)$', log, re.M)
    require(len(recorded) == len(files) == 71, 'Incomplete input inventory')
    require(files == {name: h for h, name in recorded}, 'Input fingerprints differ')
    modules = sorted(p.stem for p in lean.glob('*.lean'))
    require(len(modules) == 67, 'Incorrect number of Lean modules')
    require(modules == sorted(re.findall(r'^MODULE (\w+) CONSTANTS ', log, re.M)), 'Incomplete axiom log')
    require(modules == sorted(re.findall(r'^replaying (\w+)$', log, re.M)), 'Incomplete replay log')
    for marker in ['lake build EXIT 0', 'AXIOM UNION OK', 'KERNEL REPLAY 67 modules', 'leanchecker EXIT 0']:
        require(marker in log, 'Missing log entry: ' + marker)
    print('Matched 71 input digests and 67 modules in the previous Lean audit. No new Lean run.')


if __name__ == '__main__':
    certificates()
    check_log()
