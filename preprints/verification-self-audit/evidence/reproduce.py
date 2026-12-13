"""Recompute public quantitative claims offline. Optional direct comparison to public bytes."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations
from math import isqrt
from pathlib import Path
import json
import re
import subprocess
import sys

HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
import census
import extract
import archive
from extract import require

def read(name):
    return json.loads((HOME/name).read_bytes())

def deliveries(plan):
    h={k:r['sha256'] for k,r in plan.items()}
    ids=sorted(k[4:] for k in h if k.startswith('git-p'))
    require(len(ids)==20 and len(set(h['git-'+i] for i in ids))==20,'frame')
    changed=[key for key in ids if h['git-'+key]!=h['doi-'+key]]
    require(changed==['p14'] and h['p14-old-pdf']==h['doi-p14'] and
            h['p14-new-pdf']==h['git-p14'] and len({h[k] for k in ['p14-new-pdf','p14-old-pdf','hex-p14']})==3,
            'delivery mismatch')
    legacy=sorted(changed+['p13']) if h['doi-legacy-nim']!=h['git-p13'] else changed
    return {"pdf_pairs":len(ids),"changed":changed,"legacy_nim_changed":legacy,
            "sources":len(h),"distinct_digests":len(set(h.values()))}

def paircounts(groups):
    s7=sorted(k for k in groups if k.startswith('S7_'))
    require(s7==[f'S7_{i:02d}' for i in range(1,15)],"S7 names")
    totals={k:sum(d*(d-1)//2 for d in vs) for k,vs in groups.items()}
    return {'counted_files':len(totals),'all':sum(totals.values()),'S7':sum(totals[k] for k in s7),
            'S7_vector_count':sum(len(groups[k]) for k in s7),'S7_table':[totals[k] for k in s7]}

def render_checks(cache,table):
    def page(key,p):
        return subprocess.check_output(['pdftotext','-layout','-f',str(p),'-l',str(p),str(cache/key),'-']).decode()
    for k,number in [('p14-old-pdf','506,022'),('p14-new-pdf','506,024'),('hex-p14','506,024')]:
        t=page(k,8)
        lines=[s for s in t.splitlines() if re.search(r'S7[ _]\d\d\b',s)]
        require([int(s.split()[-1].replace(',','')) for s in lines]==table,k+' table')
        require(number in page(k,7) and 'enumerates all 11,300' in t,k+' text')
    primary=page('rank-source',3)
    require('Theorem 1' in primary and 'd = 10' in primary and '(3)' in primary and '(5)' in primary,'rank source page')
    for suffix in ['v1.0','v1.1']:
        for p in [6,7,13]:
            body=page('doi-audit-'+suffix,p)
            require('2603.02031' in body and re.search(r'd\s*=\s*10\b',body),(suffix,p))
    print("PDF prose and Table 2 counts matched with Poppler. Mathematical bars require visual inspection.")

def examples():
    # Gaussian integers throughout, encoded as ordered pairs.
    z,u,i,j=(0,0),(1,0),(0,1),(0,-1)
    def mul(a,b):
        return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def total(terms):
        return tuple(map(sum,zip(*terms)))
    def cycle(a,p):
        v=u
        for row,k in zip(a,p):
            v=mul(v,row[k])
        return v
    def rotations(a):
        n=len(a)
        return [cycle(a,[(k+d)%n for k in range(n)]) for d in range(n)]
    def validate(A):
        for k,row in enumerate(A):
            require(all((a,-b)==A[t][k] for t,(a,b) in enumerate(row)), 'Hermitian')
            require(row[k][0]>sum(abs(x)+abs(y) for t,(x,y) in enumerate(row) if t!=k),'strict dominance')
    three=(3,0)
    A=[[three,u,z,j],[u,three,u,z],[z,u,three,u],[i,z,u,three]]
    validate(A)
    require(rotations(A)==[(81,0),i,z,j],'matrix products')
    def labelled(b,w):
        return total(mul(x,y) for x,y in zip(rotations(b),w))
    chars=[u,i,(-1,0),j]
    plus,minus=labelled(A,chars),labelled(A,[u,j,(-1,0),i])
    require(plus==(79,0) and minus==(83,0) and labelled(list(zip(*A)),chars)==minus,'transpose')
    permanent=total(cycle(A,p) for p in permutations(range(4)))
    require(permanent==(119,0),'permanent')
    B=[[three if k==l else u if abs(k-l)==1 else z for l in range(7)] for k in range(7)]
    B[6][0]=i
    B[0][6]=j
    validate(B)
    require(rotations(B)==[(3**7,0),i,z,z,z,z,j],'D7 rotations')
    # A7. Test the two exceptional supported rotations and the nonexistence of an even inverter.
    forward=tuple(range(1,7))+(0,)
    back=(6,)+tuple(range(6))
    for perm in permutations(range(7)):
        if sum(a>b for k,a in enumerate(perm) for b in perm[k+1:])%2:
            continue
        require(not all(perm[forward[x]]==back[perm[x]] for x in range(7)), 'even inverter')
        if cycle(B,perm)!=z and any(perm[perm[x]]!=x for x in range(7)):
            require(perm in (forward,back),'unexpected supported cycle')
    # The Gram example has a three-cycle on 0,2,3 and a unit block elsewhere.
    C=[[u if a==b else z for b in range(7)] for a in range(7)]
    for a in (0,2,3):
        C[a][a]=three
    C[0][2]=C[2][0]=C[2][3]=C[3][2]=u
    C[3][0]=i
    C[0][3]=j
    validate(C)
    require(cycle(C,(2,1,3,0,4,5,6))==i and cycle(C,(3,1,0,2,4,5,6))==j,'Gram example')
    return {"chi":plus[0],"bar_chi":minus[0],"permanent":permanent[0],
            "scaled_seven_rotation_products":["2187","i","0","0","0","0","-i"]}

def orientation():
    """Reconstruct all ordered pairs of tensor rows independently from the two definitions."""
    counts={}
    for k in (2,3):
        for t in range(1,k+1):
            reps=[a+b for a in permutations(range(k)) if tuple(sorted(a[:t]))==a[:t]
                  for b in permutations(range(k,7))]
            swap=list(range(7))
            for j in range(t):
                swap[j],swap[j+k]=swap[j+k],swap[j]
            different=0
            for a in reps:
                for b in reps:
                    u,v=a[:k]+b[k:],b[:k]+a[k:]
                    table=tuple(v[swap[u.index(x)]] for x in range(7))
                    factors=[(a[j+k],a[j]) for j in range(t)]+[(b[j],b[j+k]) for j in range(t)]
                    factors.extend((b[j],a[j]) for j in range(t,k))
                    factors.extend((a[j],b[j]) for j in range(k+t,7))
                    gram=tuple(y for x,y in sorted(factors))
                    require(sorted(x for x,y in factors)==list(range(7)) and
                            all(table[gram[x]]==x for x in range(7)),(k,t,a,b))
                    different+=int(gram!=table)
            counts[f'{k},{t}']=[len(reps)**2,different]
    return counts

def rank():
    M,p=1000,Q(1,50)
    def z2(d):
        u=(M-d)**2-2*M*M*(d+1)*p
        require(u>0,'z sign')
        return u*u/((2*M*(d+1))**2*M*p*(1-p))
    lo=p*p*(1-p)**1998
    even=(1+(1-2*p)**2)/2
    upper=(11*p*(1-p)**999+2036*even**M)/(1-(1-p)**11000)
    require(z2(1)>400 and lo>Q(1,2**200),'d=1')
    require(even==Q(1201,1250) and 2**11-1-11==2036,'subsets')
    require(z2(10)<Q(111,20)**2 and Q(113,20)**2<32 and
            upper<Q(4,10**10)<Q(1,30*3**16),'d=10')
    require(Q(11,100)*Q(2,11)==p,'dependent alternative')
    return {"squared_z":[str(z2(1)),str(z2(10))],"conditional_failure_at_most_Q":{"1":False,"10":True}}

def greedy(obj):
    masks=iter(obj['wrong_difference_masks'])
    fixed=iter(obj['revised_branch_masks'])
    classes=[]
    revised=[]
    branch=[]
    fits=Counter(rows=0,five_f_minus_one=0,four_f_plus_eight=0)
    for f in range(5,41):
        vals=obj["class_d"][f-5]
        require(len(vals)==len(range(9*f,501,2*f)),f)
        for h,k in enumerate(vals,4):
            fits['rows']+=1
            for name,value in [('five_f_minus_one',5*f-1),('four_f_plus_eight',4*f+8)]:
                if value==k-(4*f+1)*h:
                    fits[name]+=1
        for r in range(1,2*f+1):
            order=1 if r<=f+1 or r>=2*f-1 else 2
            step=4*f if r==f+2 else 2*f
            for start in range(r,r+step,2*f):
                ds=range(start,501,step)
                m=next(masks)
                require(0<=m<2**max(len(ds)-order,0),'residual mask')
                n=sum(v<=250 for v in ds)
                # First observation of the longest terminal run matching all applicable differences.
                early_idx=(m&((1<<max(0,n-order))-1)).bit_length()
                late_idx=m.bit_length()
                record=(len(ds),n,early_idx,late_idx,order)
                classes.append(record)
                if f%2==0 and f+3<=r<f+f//2:
                    y=next(fixed)
                    require(0<=y<2**max(len(ds)-order,0),'revised residual mask')
                    record=(len(ds),n,(y&((1<<max(0,n-order))-1)).bit_length(),y.bit_length(),order)
                    branch.append((classes[-1],record))
                revised.append(record)
    require(next(masks,None) is None,'excess masks')
    require(next(fixed,None) is None,'excess revised masks')
    eligible=[r for r in classes if r[0]>=5]
    five=[r for r in eligible if r[1]>=5]
    def breakdown(values):
        frames={}
        for minimum in [3,4,5,6]:
            pool=[r for r in values if r[0]>=5 and r[1]>=5 and r[1]-r[2]>=minimum]
            frames[str(minimum)]={'eligible':len(pool),'breaks_after_250':sum(late>=n for N,n,at,late,d in pool),
              'any_new_violation':sum(late>at for N,n,at,late,d in pool),
              'quadratic':sum(row[4]==2 for row in pool)}
        return frames
    a,b,c=obj['worked_values']
    return {'series':len(classes),'full_five':len(eligible),'early_five':len(five),
            'terminal_length_sensitivity':breakdown(five),'class_d':dict(fits),'adjusted':breakdown(revised),
            'worked_second_difference':{'observed':c-2*b+a,'as_coded':(9*8+16-2)//2,'repaired':(9*8+14-2)//2},
            'changed_series':len(branch),'changed_early_five':sum(a[1]>=5 for a,b in branch),
            'changed_eligible_before_after':[breakdown(list(x))['3']['eligible'] for x in zip(*branch)]}

def check_prime_screen(s):
    limit=2**20
    prime=bytearray(b'\1')*(limit+5)
    prime[:2]=b'\0\0'
    for p in range(2,isqrt(limit+4)+1):
        if prime[p]:
            for j in range(p*p,limit+5,p):
                prime[j]=0
    primes=[p for p in range(5,limit) if prime[p]]
    expected=sha256(' '.join(map(str,primes)).encode()).hexdigest()
    require(expected==s['primes_sha256'] and len(primes)==s['count'],'prime frame')
    hits=[p+4 for p in primes if p not in s['zero']]
    outside=[n for n in hits if n>16 and not prime[n] and not (prime[n-2] and n-2!=234781 and n-2<limit)
             and not prime[(n-1)//2]]
    return {"rows":len(primes),"nonzero":len(hits),"outside":len(outside),"zero_rows":s["zero"],
            "five":[[p+4,p*d] for p,d in s['examples']]}

def later(observations):
    roots={}
    used={}
    for k,v in observations.items():
        if 'imports' not in v:
            continue
        obj=v['imports']
        seen=set()
        stack=[obj['root']]
        while stack:
            name=stack.pop()
            if name not in seen:
                stack.extend(obj['graph'][name])
                seen.add(name)
        used[k]={(module,obj['hashes'][module]) for module in seen}
        roots[k]=dict(reachable=len(seen),sheets=len(obj["sheets"]))
    common=used['schaper-layers'] & used['stable-divisor']
    return dict(archives=len(observations),members=sum(v['archive_files'] for v in observations.values()),
               manifests=sum(v['manifest_entries'] for v in observations.values()),roots=roots,
               shared_by_module_prefix=dict(Counter(m.split('.')[0] for m,h in common)),
               named_matroid_logs=[observations['matroid-correlation'][k] for k in ('named_rows','name_union')],
               audit={k:v['audit'] for k,v in observations.items() if 'audit' in v},
               screen=check_prime_screen(observations['alon-tarsi-p-plus-four']['screen']))

def verify_four(rows, fixtures):
    # Fail on unexpected exceptions, rows, or rejection reasons.
    facts=archive.facts(rows)
    for tag,raw,offsets in archive.inputs(archive.encode(rows)):
        expected='pass' if tag in ('00','11') else 'reject_order'
        require(fixtures['edits'][tag]==dict(input_sha256=sha256(raw).hexdigest(),
                offsets=offsets,exit=int(expected!='pass'),outcome=expected),'pinned '+tag)
        try:
            totals=census.check(json.loads(raw))
        except ValueError as e:
            detail=e.args[0]
            require(detail=={'01':('order',24),'10':('order',24),
                              '11':('duplicate subgroup',61)}.get(tag),(tag,detail))
            verdict=str(detail)
        else:
            require(tag=='00','unexpected acceptance')
            verdict='complete'
        f=facts[tag]
        print(tag,'order',f['order'],'transpositions',f['single_transpositions'],
              'census',verdict,'archived receipt',expected,flush=True)
    require([(v['order'],v['single_transpositions']) for v in facts.values()]
            ==[(8,2),(16,3),(16,3),(8,0)],'orders')
    recoded=archive.check(rows,fixtures['recoding'])
    require({k:row[2] for k,row in recoded.items()}==dict(
        {'00':'pass','01':'reject_order','10':'pass','11':'reject_order'}),'recode')
    print('recoded coordinates -> original, order, recorded stage:',recoded)
    return totals

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources',type=Path,help='rehash and extract the entire public source set')
    p.add_argument('--pdf',action='store_true',help='check prose and table numbers via Poppler')
    p.add_argument('--run',type=Path,metavar='ZIP',help='execute the two pinned archived programs')
    p.add_argument('--write-inputs',type=Path,help='create a new folder of the four exact files')
    args=p.parse_args()
    if args.pdf and not args.sources: p.error('use --sources with --pdf')
    data,plan=read('data.json'),read('sources.json')
    fixtures=read('fixtures.json')
    if args.sources:
        fresh=extract.extract(args.sources,plan)
        require(fresh==data and archive.encode(fresh['original'])==archive.encode(data['original']),
                'source extraction')
        print('Re-extracted',len(plan),'pinned inputs')
    if args.write_inputs:
        args.write_inputs.mkdir()
        for tag,b,_ in archive.inputs(archive.encode(data['original'])):
            (args.write_inputs/(tag+'.json')).write_bytes(b)
    stats=verify_four(data['original'],fixtures)
    results=dict(deliveries=deliveries(plan),census=stats,pairs=paircounts(data['term_lengths']),
        characters=examples(),orientation=orientation(),rank=rank(),
        greedy=greedy(data['greedy']),december=later(data['december']))
    for k,v in results.items():
        print(k,json.dumps(v,sort_keys=True,separators=(',',':')),flush=True)
    require(results==read('results.json'),'computed quantities differ')
    if args.pdf: render_checks(args.sources,results['pairs']['S7_table'])
    if args.run:
        print('Running the unmodified archived code',flush=True)
        outcome=archive.run(args.run)
        require(outcome==fixtures['edits'],'whole program outcomes')
        require(archive.stage(args.run)==fixtures['recoding'],'recoded stage')
        print('PASS full runs 00 accept, 01 reject (145), 10 reject (145), 11 accept')
        print('PASS recoded stage in coordinate order 00,01,10,11: accept,reject,accept,reject')
    else:
        print('PASS calculations and stored receipts. No original checker executed.')
if __name__=='__main__':
    main()
