"""Compile the three PDFs in a temporary folder. Optionally keep the results."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--offline',action='store_true',help='use only cached Tectonic resources')
parser.add_argument('--out',type=Path,help='new directory for rebuilt PDFs')
args=parser.parse_args()
root=Path(__file__).resolve().parent
if args.out:
    args.out.mkdir()
same=True
with tempfile.TemporaryDirectory() as wd:
    for name in ('layout','paper','erratum-v1','supplement'):
        shutil.copyfile(root/(name+'.tex'),Path(wd)/(name+'.tex'))
    for name in ('paper','erratum-v1','supplement'):
        cmd=['tectonic','-Z','deterministic-mode','--keep-logs']
        if args.offline:
            cmd.append('--only-cached')
        subprocess.run(cmd+[name+'.tex'],cwd=wd,check=True,
                       env=dict(os.environ,SOURCE_DATE_EPOCH='1797163200'))
        log=(Path(wd)/(name+'.log')).read_text(errors='replace')
        if any(s in log for s in ['Overfull ', 'Missing character:', 'undefined references']):
            raise ValueError('Typesetting issue: '+name)
        fn=name+'.pdf'
        data=(Path(wd)/fn).read_bytes()
        match=data==(root/fn).read_bytes()
        print(fn,sha256(data).hexdigest(),'identical' if match else 'different')
        if args.out:
            (args.out/fn).write_bytes(data)
        same=same and match
if not same:
    raise SystemExit('PDF bytes differ. Check Tectonic and resource versions before comparing renderings.')
