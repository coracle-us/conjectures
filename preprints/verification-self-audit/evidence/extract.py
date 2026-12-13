"""Read named, immutable public inputs as data. No imported research programs."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
import json
from pathlib import PurePosixPath,Path
import re
from zipfile import ZipFile

HOME=Path(__file__).resolve().parent
ROOTS={"alon-tarsi-p-plus-four":"PlusFour","schaper-layers":"Schaper","stable-divisor":"Rect"}

def digest(b):
    return sha256(b).hexdigest()

def require(condition,detail):
    if not condition:
        raise ValueError(detail)

def files(cache,plan):
    for k,record in plan.items():
        path=cache/k
        require(path.is_file() and not path.is_symlink() and path.stat().st_size<=6_000_000,k)
        b=path.read_bytes()
        require(digest(b)==record["sha256"],k)
        yield k,b

def archive(blob,prefix=""):
    out={}
    with ZipFile(BytesIO(blob)) as z:
        require(len(z.infolist())<500 and sum(e.file_size for e in z.infolist())<16_000_000,"size")
        for entry in z.infolist():
            if entry.is_dir():
                continue
            name=entry.filename
            p=PurePosixPath(name)
            require(not p.is_absolute() and '..' not in p.parts and str(p)==name and
                    '\\' not in name and name.startswith(prefix),name)
            key=name[len(prefix):]
            require(key not in out,'duplicate member')
            out[key]=z.read(entry)
    return out

def lengths(blobs):
    out={}
    for path,b in blobs.items():
        if not path.startswith("certs/"):
            continue
        cert=json.loads(b)
        name=cert['name']
        require(path=="certs/"+name+".json" and name not in out,name)
        out[name]=[]
        for term in cert['terms']:
            entries=term['v_sparse']
            indices={i[0] for i in entries}
            require(len(indices)==len(entries)==term['nnz'] and all(any(e[1:]) for e in entries),name)
            out[name].append(len(entries))
        require(len(out[name])==cert['num_terms'] and
                sum(n*(n-1)//2 for n in out[name])==cert['total_upper_pairs'],name)
    require(len(out)==28,'file count')
    return out

def grid(raw):
    K={}
    for s in raw.decode().splitlines():
        f,d,k,_,_=map(int,s.split())
        require((f,d) not in K,'duplicate key')
        K[f,d]=k
    require(set(K)=={(f,d) for f in range(1,41) for d in range(1,501)},"incomplete grid")
    # Sufficient statistics for every screened series, before any exclusions.
    # Mask bit i is set if the difference starting at zero-based i is wrong.
    masks=[]
    example=[]
    adjusted=[]
    for f in range(5,41):
        for r in range(1,2*f+1):
            linear={1:2*f+1,2:2*f,f:4*f+1,f+1:2*f+3,2*f-1:f,2*f:f}
            order=1 if r<=f+1 or r>=2*f-1 else 2
            step=4*f if r==f+2 else 2*f
            if order==1:
                target=linear.get(r,f+1)
            elif step==4*f:
                target=2*(4*f+9)
            else:
                delta=abs(r-f-(f+1)//2)
                shift=15 if f%2 else (16 if delta else 14)
                target=F(9*f+shift-2*delta,2)
            for start in range(r,r+step,2*f):
                y=[K[f,d] for d in range(start,501,step)]
                if r==f:
                    example.append(y[4:])
                for _ in range(order):
                    y=[b-a for a,b in zip(y,y[1:])]
                masks.append(sum(1<<i for i,diff in enumerate(y) if diff!=target))
                # The note subtracts 2/4 from a quadratic coefficient (1 from the second difference).
                if f%2==0 and f+3<=r<f+f//2:
                    adjusted.append(sum(1<<i for i,diff in enumerate(y) if diff!=target-1))
    return {"wrong_difference_masks":masks,"revised_branch_masks":adjusted,"class_d":example,
            "worked_values":[K[8,d] for d in (59,75,91)]}

def imports(raw):
    lines=raw.decode().splitlines()
    depth=0
    out=[]
    for line in lines:
        buf=""
        while line:
            if line.startswith('/-'):
                depth+=1
                line=line[2:]
            elif depth and line.startswith('-/'):
                depth-=1
                line=line[2:]
            elif not depth and line.startswith('--'):
                break
            else:
                if not depth:
                    buf+=line[0]
                line=line[1:]
        if not buf.strip() or buf.strip() in ("prelude","module"):
            continue
        found=re.fullmatch(r"import ([\w.]+)",buf.strip())
        if not found:
            break
        out.append(found[1])
    literal=re.findall(r'^import ([\w.]+)\s*$',raw.decode(),re.M)
    require(out==literal,"import parser disagreement")
    return out

def project(blobs,root):
    mods={name[12:-5].replace('/','.'):name for name in blobs
          if name.startswith('proofs/lean/') and name.endswith('.lean') and not name.endswith('lakefile.lean')}
    graph={mod:sorted(set(imports(blobs[name]))&set(mods)) for mod,name in mods.items()}
    sheets=[]
    for name,b in blobs.items():
        if name.startswith('proofs/review/') and name.endswith('.lean'):
            orig,=[s for s in mods.values() if s.split("/")[-1]==name.split("/")[-1]]
            require(blobs[orig]==b,"sheet mismatch")
            sheets.append(name)
    require(blobs['proofs/evidence/replay.log'].decode().splitlines()[-1]=='Exit code 0',root)
    return dict(root=root,graph=graph,hashes={k:digest(blobs[v]) for k,v in mods.items()},sheets=sorted(sheets))

def audit_logs(blobs,k):
    base="proofs/"+("lean/" if k=="werner-pairs" else "classes-lean/")
    seen=set()
    counts=[]
    for name,b in sorted(blobs.items()):
        if not name.startswith(base) or not name.endswith('AUDIT.log'):
            continue
        text=b.decode()
        require(text.rstrip().endswith("leanchecker EXIT 0"),name)
        rows=re.findall(r'^SHA256 ([0-9a-f]{64}) (.+)$',text,re.M)
        for h,path in rows:
            require(digest(blobs[base+path])==h,'audit digest')
            seen.add(base+path)
        local=sorted(PurePosixPath(s).stem for s in blobs if s.endswith('.lean') and
                     PurePosixPath(s).parent==PurePosixPath(name).parent)
        require(local==sorted(re.findall(r'^replaying (\w+)\s*$',text,re.M)),name)
        counts.append([len(rows),len(local)])
    target={s for s in blobs if s.startswith(base) and (s.endswith(('.lean','.json','.toml'))
            or s.split('/')[-1] in {'lean-toolchain','check.py'})}
    require(target==seen,"incomplete audited input set")
    return {"log_hash_rows_and_modules":counts,"distinct_paths":len(seen)}

def prime_table(blobs):
    header,*lines=blobs["proofs/evidence/screen.csv"].decode().splitlines()
    require(header=='p,n,digit','header')
    rows=[list(map(int,x.split(','))) for x in lines]
    require(all(p+4==n and 0<=d<p for p,n,d in rows),"screen format")
    return dict(count=len(rows),primes_sha256=digest(' '.join(str(p) for p,n,d in rows).encode()),
                zero=[p for p,n,d in rows if d==0],examples=[[p,d] for p,n,d in rows if n in (51,57,65,77,93)])

def december(src,plan):
    packages={}
    for k in sorted(n.removesuffix('-list') for n in src if n.endswith('-list')):
        members=archive(src[k+'-zip'],k+'/')
        mapping={}
        for line in src[k+'-list'].decode().splitlines():
            h,name=line.split('  ',1)
            require(name not in mapping,name)
            mapping[name]=h
        all_files=dict(members,**{'manuscript.pdf':src[k+'-pdf'],'RELEASE.md':src[k+'-note']})
        require({j:digest(v) for j,v in all_files.items()}==mapping,k+' manifest')
        note=src[k+'-note'].decode()
        cat,=[line for line in src['catalogue'].decode().splitlines() if ']('+k+'/)' in line]
        for suffix in ('-pdf','-zip'):
            meta=plan[k+suffix]
            doi='10.5281/zenodo.'+meta['url'].split('/')[4]
            require(doi in note and doi in cat and meta['sha256'] in note and
                    meta['url'].split('/')[-1] in note,k+' release')
        require('paper/main.tex' in members,k)
        obj={'archive_files':len(members),'manifest_entries':len(mapping)}
        if k in ROOTS:
            obj['imports']=project(members,ROOTS[k])
        if k=='alon-tarsi-p-plus-four':
            obj['screen']=prime_table(members)
            sheet=members['proofs/review/Blind.lean'].decode()
            problem=members['proofs/review/Original.md'].decode()
            instructions=members['proofs/review/Read-first.md'].decode()
            require('translation reviewer without the proof' in instructions and 'Original.md' in instructions,k)
            for p,d in obj['screen']['examples']:
                require(f'AT {p+4} ≡ {p*d} [ZMOD ({p}:ℤ)^2]' in sheet and
                        str(p+4) in problem and str(p*d) not in problem,'residues')
        if k in ("werner-pairs","separability-classes"):
            obj['audit']=audit_logs(members,k)
        if k=='matroid-correlation':
            sets=[]
            for stem in ('bounds','field'):
                body=members["proofs/evidence/"+stem+"-replay.txt"].decode()
                names=re.findall(r"^'(.+)' depends on axioms: \[",body,re.M)
                require(len(names)==body.count("depends on axioms:"),stem)
                sets.append(names)
            obj['named_rows']=[[len(g),len(set(g))] for g in sets]
            obj['name_union']=len(set(sum(sets,[])))
        packages[k]=obj
    return packages

def correspondence(src,plan):
    # An auditable reconstruction of the version choices, after seeing the files.
    root=src['collection'].decode().splitlines()
    keys=sorted(k[4:] for k in plan if k.startswith('git-p'))
    require(len(keys)==20,'PDF frame')
    for name in keys:
        path=plan['git-'+name]['url']
        target=plan['doi-'+name]['url'].split('/')[4]
        if int(name[1:3])>=10:
            ref='reference-'+name
            require(plan[ref]['url']==path.rsplit('/',1)[0]+'/README.md',ref)
            require(re.search(rb'zenodo[.](\d+)',src[ref])[1].decode()==target,ref)
        else:
            require(any(path.split('preprints/')[-1] in line and 'zenodo.'+target in line
                        for line in root),name)
    legacy=plan['doi-legacy-nim']['url'].split('/')[4]
    require(any(plan['git-p13']['url'].split('preprints/')[-1] in line and
                'zenodo.'+legacy in line for line in root),'root DOI')
    require(len(re.findall(r'zenodo[.]\d+',src['reference-p13'].decode()))>1,'versions')

def extract(cache,plan):
    src=dict(files(cache,plan))
    correspondence(src,plan)
    sup=archive(src["zip-p14"])
    require(sup["main.tex"]==src['p14-old-tex'] and len(sup)==34,'deposited TeX')
    for tag in ('old','new'):
        t=src['p14-'+tag+'-tex'].decode().splitlines()
        require(r'd_\chi^H(A) = d_{\bar\chi}^H(A)' in t[102],tag+' lemma')
        require(r'd_{\chi_m}^{D_7}(A) = d_{\zeta_7^m}^{C_7}(A)' in t[218],tag+' dihedral')
        require(r'd_{\bar\chi}^H = d_\chi^H' in t[256] and 'complex conjugate pairs' in t[291],tag+' repeat')
        require(r'\langle w_a, w_b \rangle = \prod' in t[242] and 'conjugate-linear in the first' in t[232],
                tag+' Gram convention')
        require("enumerates all $11{,}300$" in t[301 if tag=='old' else 302],tag+' code scope')
        require(('506{,}022' if tag=='old' else '506{,}024') in '\n'.join(t),tag+' count')
    require(b'5f-1' in src['early'] and b'4f+8' in src['fixed'],'intercept')
    require(b'd{=}10' in src['audit-tex'].splitlines()[125] and b'd{=}10' in src['generator'].splitlines()[190],
            'audit text')
    require(b'Fin 1' in src['Errata'].splitlines()[304] and b'1000' in src['Errata'].splitlines()[304],'witness')
    records=json.loads(sup["s7_lattice.json"])
    return dict(original=records,term_lengths=lengths(sup),greedy=grid(src['grid']),december=december(src,plan))
