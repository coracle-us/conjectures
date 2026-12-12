"""Reproduce generated Lean witnesses in a temporary directory and compare bytes."""
import os, sys, subprocess, tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as work:
    for prog in ['mkcover 0 4000','mkWick 14','mkTable','mkExact']:
        name,*args=prog.split()
        subprocess.run([sys.executable,'-B',base/'generators'/(name+'.py'),*args],
                       cwd=work,env={**os.environ,'PYTHONPATH':str(base)},check=True)
    sources=base.parent/'lean'/'PlusFour'
    count=0
    for f in sorted(Path(work).glob('*.lean')):
        if f.read_bytes()!=(sources/f.name).read_bytes():
            raise ValueError(f"mismatch in {f.name}")
        print("identical",f.name)
        count+=1
    if count!=15:
        raise ValueError(f"unexpected count {count}")
