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
assert (lean/'Schaper'/'Question.lean').read_bytes()==(base/'review'/'Question.lean').read_bytes()
assert (lean/"Schaper"/"ExactQuestion.lean").read_bytes()==(base/"review"/"ExactQuestion.lean").read_bytes()
build=(logs/'build.log').read_text()
assert 'Build completed successfully' in build
assert 'error:' not in build and 'warning: Schaper' not in build
replay=(logs/'replay.log').read_text()
assert 'Exit code 0' in replay and '--fresh Schaper' in replay
print('Build and replay success verified')
expected=set(re.findall(r"^#print axioms ([\w.']+)",(lean/'Check.lean').read_text(),re.M))
out=(logs/'axioms.log').read_text()
decls=re.findall(r"^'(.+?)' depends on axioms: \[([^\]]+)\]$",out,re.M)
decls.extend((n,'') for n in re.findall(r"^'(.+?)' does not depend on any axioms$",out,re.M))
assert len(expected)==len(decls) and expected=={name for name,_ in decls}
assert 'error:' not in out and 'sorryAx' not in out
trusted={'propext','Classical.choice','Quot.sound'}
for name,used in decls:
    assert set(used.split(', '))-{''} <= trusted, (name,used)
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
