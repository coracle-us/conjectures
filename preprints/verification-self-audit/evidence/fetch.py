"""Optional anonymous retrieval of the public source layer. Files are data only."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlsplit

HOME=Path(__file__).resolve().parent

def fetch(out,central=False):
    out.mkdir(parents=True,exist_ok=True)
    sources=json.loads((HOME/'sources.json').read_bytes())
    if central:
        sources={k:sources[k] for k in ('zip-p14','doi-p14','git-p14','hex-p14',
                 'p14-old-tex','p14-new-tex','p14-old-pdf','p14-new-pdf')}
    errors=[]
    for key,obj in sources.items():
        url,expected=obj["url"],obj["sha256"]
        parsed=urlsplit(url)
        if not (re.fullmatch('[a-zA-Z0-9][a-zA-Z0-9.-]*',key) and parsed.scheme=='https' and
                parsed.netloc in {'raw.githubusercontent.com','zenodo.org','hexagonmath.org','arxiv.org'} and
                re.fullmatch('[a-f0-9]{64}',expected)):
            raise ValueError(key)
        dest=out/key
        if dest.exists():
            if dest.is_symlink() or sha256(dest.read_bytes()).hexdigest()!=expected:
                raise ValueError('Remove or quarantine mismatched cache file '+str(dest))
            continue
        try:
            data=subprocess.check_output(['curl','-q','-fsSL','--proto','=https','--proto-redir','=https',
                  '--max-redirs','3','--retry','2','--max-time','35','--max-filesize','6000000',url])
            if sha256(data).hexdigest()!=expected:
                raise ValueError(f'unexpected digest {sha256(data).hexdigest()}')
            with dest.open("xb") as f:
                f.write(data)
            print(key,len(data),flush=True)
        except (ValueError,subprocess.CalledProcessError) as exc:
            print('Failed',key,exc,file=sys.stderr,flush=True)
            errors.append(key)
    if errors:
        sys.exit("Incomplete source cache: "+", ".join(errors))
    print("All source bytes available and matched.")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache",type=Path)
    parser.add_argument('--central',action='store_true',help='only the eight article and archive inputs')
    args=parser.parse_args()
    fetch(args.cache,args.central)
