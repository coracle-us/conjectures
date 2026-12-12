"""Audit the fresh-build transcript and the artifact handoff. Python >= 3.9."""
import hashlib
import re
import sys
import tarfile
from pathlib import Path
base=Path(__file__).resolve().parent.parent
lean=base/'lean'
logs=Path(sys.argv[1]) if len(sys.argv)>1 else base/'evidence'
assert __debug__
assert (lean/'Blind.lean').read_bytes()==(base/'review'/'Blind.lean').read_bytes()
build=(logs/'build.log').read_text()
assert 'Build completed successfully' in build
assert 'error:' not in build and 'warning: PlusFour' not in build
print('Build success verified')
expected=set(re.findall(r"^#print axioms (\w+(?:\.\w+)+)",(lean/'Check.lean').read_text(),re.M))
out=(logs/'axioms.log').read_text()
decls=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$",out,re.M)
assert len(expected)==len(decls) and expected=={name for name,_ in decls}
assert 'error:' not in out and 'sorryAx' not in out
trusted={'propext','Classical.choice','Quot.sound'}
for name,used in decls:
    assert set(used.split(', ')) <= trusted, (name,used)
print(len(decls),'axiom checks passed, allowed:', ', '.join(sorted(trusted)))
sources=[*lean.glob('*.lean'),*lean.glob('*/*.lean')]
for f in sources:
    # Lexical sanity check, separate from the kernel axiom reports.
    src=f.read_text()
    while True:
        t=re.sub(r'/-((?!/-|-/).)*-/','',src,flags=re.S)
        if t==src:break
        src=t
    src=re.sub(r'--[^\n]*','',src)
    m=re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|unsafe|extern|implemented_by)\b',src)
    assert not m, (f,m.group(0))
print('No forbidden proof tokens outside comments in',len(sources),'project sources')
if len(sys.argv)>2:
    archive=Path(sys.argv[2])
    digest=hashlib.sha256(archive.read_bytes()).hexdigest()
    print('Upstream archive SHA-256',digest)
    # A new tarball may have different gzip metadata. The file contents are decisive.
    with tarfile.open(archive) as t:
        files={x.name.partition('/')[2]:x for x in t if x.isfile()}
        names=[n for n in files if n.startswith(('Common/','AlonTarsiOrders/')) or
               n in ('Common.lean','AlonTarsiOrders.lean','LICENSE','lean-toolchain','lake-manifest.json','README.md')]
        for n in sorted(names):
            local=lean/('UPSTREAM.md' if n=='README.md' else n)
            assert t.extractfile(files[n]).read()==local.read_bytes(),n
        print(len(names),'matching upstream files, including licenses and manifests')
        assert len(names)==55
