"""Follow-up experiment. Four raw files differ only in four single-digit entries of row 24."""
import argparse
from copy import deepcopy
from hashlib import sha256
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
ARCHIVE="6ca69d380985f13cd9b155b846072dfc67e17b3795c07c3aa7a40614ca279384"
PROGRAMS={"verify_lieb7_all.py":"3871cbe727fdf4407dfd1f10840fcca95a773187d6d3299912ded09cdee69d16",
          "verify_lieb7_intransitive.py":"a16aaaf7b79ec60a371b41ac9d742e675d23126166f6014f73609414d0ca8687"}

def require(test,reason):
    if not test:
        raise ValueError(reason)

def subgroup(gens):
    todo=[tuple(range(7))]
    group=set(todo)
    for x in todo:
        for g in gens:
            y=tuple(x[j] for j in g)
            if y not in group:
                group.add(y)
                todo.append(y)
    return group

RAW="f4a839e8dab61156ac37c591878a81f847a9498d794d8f381282ad2460cd5197"

def variants(rows):
    original=rows[23]
    require(original['cid']==24 and rows[60]['cid']==61,'positions')
    for u,v in itertools.product((0,1),repeat=2):
        changed=deepcopy(rows)
        gs=changed[23]['gens']
        for i,flag in enumerate((u,v)):
            require(gs[i][1:3]==[1,2],"generator")
            if flag:
                gs[i][1:3]=[2,1]
        yield str(u)+str(v),changed

def facts(rows):
    out={}
    for tag,data in variants(rows):
        r=data[23]
        H=subgroup(r['gens'])
        O={tuple(sorted({g[x] for g in H})) for x in range(7)}
        require(O==set(map(tuple,r['orbits'])),'changed orbits')
        # A fixed conjugator takes the deposited generators of 61 to the double edit.
        if tag=='11':
            p=(0,3,4,5,6,1,2)
            source=rows[60]
            require([tuple(p[g[p.index(x)]] for x in range(7)) for g in source['gens']]
                    ==list(map(tuple,r['gens'])),'conjugator')
            require(H!=subgroup(source['gens']),'literal repetition')
            require({k:v for k,v in r.items() if k not in ('gens','cid','orbits')}==
                    {k:v for k,v in source.items() if k not in ('gens','cid','orbits')},'metadata')
        out[tag]={'order':len(H),'single_transpositions':sum(sum(i!=x for i,x in enumerate(g))==2 for g in H)}
    return out

def encode(table):
    return json.dumps(table,indent=2).encode('ascii')

def inputs(raw):
    require(sha256(raw).hexdigest()==RAW,'original bytes')
    rows=json.loads(raw)
    require(encode(rows)==raw,'serialization')
    for tag,table in variants(rows):
        data=encode(table)
        require(len(data)==len(raw),'file length')
        offsets=[i for i,(a,b) in enumerate(zip(raw,data)) if a!=b]
        require(len(offsets)==2*tag.count('1'),'changed bytes')
        yield tag,data,offsets

def run(path):
    require(sha256(path.read_bytes()).hexdigest()==ARCHIVE,'archive')
    log={}
    with ZipFile(path) as z,tempfile.TemporaryDirectory() as wd:
        wd=Path(wd)
        for name,h in PROGRAMS.items():
            code=z.read(name)
            require(sha256(code).hexdigest()==h,name)
            (wd/name).write_bytes(code)
        for name in z.namelist():
            if name=='transitive_s7_data.json' or re.fullmatch('certs/[A-Za-z0-9_]+[.]json',name):
                (wd/name).parent.mkdir(exist_ok=True)
                (wd/name).write_bytes(z.read(name))
        raw=z.read('s7_lattice.json')
        for tag,data,offsets in inputs(raw):
            (wd/'s7_lattice.json').write_bytes(data)
            proc=subprocess.run([sys.executable,'-I','-B','-S','verify_lieb7_all.py'],cwd=wd,
                 env={"LC_ALL":"C","PATH":os.defpath},capture_output=True,timeout=900)
            if (proc.returncode==0 and not proc.stderr and b'ALL ORDER-7 CHECKS PASSED' in proc.stdout):
                result='pass'
            elif (proc.returncode==1 and b'line 145, in check_1_lattice_and_direct' in proc.stderr and
                  b'AssertionError' in proc.stderr):
                result='reject_order'
            else:
                raise RuntimeError((tag,proc.returncode,proc.stderr[-450:],proc.stdout[-160:]))
            log[tag]={'input_sha256':sha256(data).hexdigest(),'offsets':offsets,
                      'exit':proc.returncode,'outcome':result}
            print(tag,log[tag],flush=True)
    return log

def changed(t):
    result=deepcopy(t)
    a,b,c=result[23]['gens']
    result[23]['gens'][1]=[a[i] for i in b]
    return result


def recoded_inputs(rows):
    """Use u and w=u XOR v as file coordinates in the new representation."""
    require(sha256(encode(rows)).hexdigest()==RAW,'original')
    base=encode(changed(rows))
    for tag,table in variants(rows):
        u,v=map(int,tag)
        new=str(u)+str(u^v)
        recoded=changed(table)
        require(changed(recoded)==table,'a is an involution in these four cases')
        H=subgroup(table[23]['gens'])
        require(H==subgroup(recoded[23]['gens']),'group changed')
        blob=encode(recoded)
        offsets=[n for n,(a,b) in enumerate(zip(base,blob)) if a!=b]
        require(len(blob)==len(base) and len(offsets)==2*new.count('1'),'distance to recoded starting file')
        require(blob!=encode(table),'unchanged representation')
        yield new,blob,dict(original_coordinates=tag,order=len(H),
                            offsets=offsets,sha256=sha256(blob).hexdigest())


def check(rows,receipt):
    require(set(receipt)=={'00','01','10','11'},'coordinates')
    out={}
    for pos,blob,facts in recoded_inputs(rows):
        item=receipt[pos]
        status=item['stage']
        require(status in ('pass','reject_order') and item==dict(facts,stage=status),'recoding receipt')
        out[pos]=[facts['original_coordinates'],facts['order'],status]
    return out


def stage(path):
    require(sha256(path.read_bytes()).hexdigest()==ARCHIVE,'archive')
    result={}
    with ZipFile(path) as z,tempfile.TemporaryDirectory() as wd:
        wd=Path(wd)
        for name,h in PROGRAMS.items():
            data=z.read(name)
            require(sha256(data).hexdigest()==h,name)
            (wd/name).write_bytes(data)
        raw=z.read('s7_lattice.json')
        require(sha256(raw).hexdigest()==RAW,'input')
        runner=('import runpy; p=runpy.run_path("verify_lieb7_all.py"); '
                'assert __debug__; p["check_4_intransitive"]()')
        for pos,blob,facts in recoded_inputs(json.loads(raw)):
            (wd/'s7_lattice.json').write_bytes(blob)
            p=subprocess.run([sys.executable,'-I','-B','-S','-c',runner],cwd=wd,
                      env={'LC_ALL':'C','PATH':os.defpath},capture_output=True,timeout=90)
            if p.returncode==0 and not p.stderr and b'96 classes' in p.stdout:
                status='pass'
            elif p.returncode==1 and b'line 145, in check_1_lattice_and_direct' in p.stderr and b'AssertionError' in p.stderr:
                status='reject_order'
            else:
                raise RuntimeError((pos,p.returncode,p.stderr[-500:],p.stdout[-160:]))
            result[pos]=dict(facts,stage=status)
            print(pos,result[pos],flush=True)
    return result
