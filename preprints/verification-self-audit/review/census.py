#!/usr/bin/env python3
"""Enumerate the S7 subgroup conjugacy classes from scratch, then compare four lists."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, combinations
from pathlib import Path
import json

P=Path(__file__).resolve().parent
E=bytes(range(7))
G=tuple(map(bytes,permutations(E)))
# p q = p after q. bytes.translate does all seven lookups in C.
TABLE={p:p+bytes(249) for p in G}
INV={p:bytes(map(p.index,E)) for p in G}
def mul(p,q):
    return q.translate(TABLE[p])
def conj(p,x):
    return mul(mul(p,x),INV[p])
@lru_cache(128)
def left(p):
    return {x:mul(p,x) for x in G}
@lru_cache(128)
def action(p):
    return {x:conj(p,x) for x in G}
def orbit(start,moves):
    seen={start}
    todo=[start]
    while todo:
        x=todo.pop()
        for m in moves:
            y=m[x]
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return frozenset(seen)
def span(gens):
    return orbit(E,[left(p) for p in gens])

def small_basis(elements):
    H={E}
    gens=[]
    for p in elements:
        if p not in H:
            gens.append(p)
            H=span(gens)
    return gens,H

def enumerate_groups():
    """Everything through the return is independent of any input or archive data."""
    swaps=[]
    for a in range(6):
        s=list(E)
        s[a],s[a+1]=s[a+1],s[a]
        swaps.append(action(bytes(s)))
    owner={}
    reps=[]
    def record(K,basis):
        if K in owner:
            return
        idx=len(reps)
        todo=[K]
        owner[K]=idx
        while todo:
            L=todo.pop()
            for c in swaps:
                M=frozenset(c[x] for x in L)
                if M not in owner:
                    owner[M]=idx
                    todo.append(M)
                assert owner[M]==idx
        reps.append((K,basis))

    record(frozenset([E]),[])
    attempted=covered=0
    for H,basis in reps: # expands until no newly generated classes remain
        norm=[p for p in G if all(conj(p,g) in H for g in basis)]
        ns,N=small_basis(norm)
        assert N==set(norm) and len(norm)*sum(i==owner[H] for i in owner.values())==len(G)
        # <H, g> is unchanged by g -> hg or g -> g^-1 and is conjugated
        # by g -> ngn^-1 for n in N(H). Thus one g per orbit suffices.
        moves=[INV]+[left(h) for h in basis]+[action(n) for n in ns]
        used=set(H)
        for x in G:
            if x in used:
                continue
            piece=orbit(x,moves)
            assert piece.isdisjoint(used)
            used.update(piece)
            attempted+=1
            covered+=len(piece)
            extended=basis+[x]
            K=span(extended)
            assert H<K and x in K
            record(K,extended)
        assert len(used)==len(G)
    assert covered==sum(len(G)-len(H) for H,_ in reps)
    return reps,owner,attempted,covered

def even(p):
    return sum(p[i]>p[j] for i,j in combinations(E,2))%2==0
def nirr(H,gens):
    moves=[action(p) for p in gens]
    remaining=set(H)
    count=0
    while remaining:
        cl=orbit(min(remaining),moves)
        assert cl<=remaining
        remaining.difference_update(cl)
        count+=1
    return count
def derived_order(H,gens):
    # Normal closure of all generator commutators is the derived subgroup.
    comm={mul(conj(x,y),INV[y]) for x,y in combinations(gens,2)}
    _,D=small_basis(conj(p,c) for c in comm for p in H)
    return len(D)
def orbits(H):
    return sorted({tuple(sorted({p[k] for p in H})) for k in E},key=lambda x:(-len(x),x))
def projection(H,b):
    return len({bytes(p[i] for i in b) for p in H})
def classify(H,obs):
    if len(obs)==1:
        return 'TRANSITIVE','S7' if len(H)==len(G) else 'other transitive'
    if len(obs[-1])==1:
        return 'DIRECT_FIXED_POINT','direct'
    for mask in range(1,1<<(len(obs)-1)):
        b=[x for j,o in enumerate(obs) if (mask>>j)&1 for x in o]
        if projection(H,b)*projection(H,set(E)-set(b))==len(H):
            return 'DIRECT_NO_FIXED_POINT','direct'
    sizes=tuple(map(len,obs))
    # Goursat cases here are the (4,3) subgroups of quotient order > 2.
    goursat=sizes==(4,3) and projection(H,obs[0])*projection(H,obs[1])>2*len(H)
    return 'INDECOMP_SUBDIRECT_'+str(sizes),'Goursat' if goursat else 'other subdirect'
def inspect(H,basis,size):
    obs=orbits(H)
    status,category=classify(H,obs)
    comm=derived_order(H,basis)
    return dict(order=len(H),class_size=size,nirr=nirr(H,basis),comm_order=comm,
                ab_order=len(H)//comm,in_A7=all(map(even,H)),orb_sizes=list(map(len,obs)),
                status=status,category=category)
def counts(indices,info):
    return dict(classes=len(indices),subgroups=sum(info[i]['class_size'] for i in indices),
                nirr=sum(info[i]['nirr'] for i in indices))
def compare(rows,owner,info,base):
    byclass=defaultdict(list)
    actual={}
    mismatches={}
    for r in rows:
        cid=r['cid']
        assert cid not in actual
        basis=[bytes(g) for g in r['gens']]
        H=span(basis)
        actual[cid]=H
        i=owner[H]
        byclass[i].append(cid)
        computed={k:v for k,v in info[i].items() if k!='category'}
        computed['orbits']=[list(t) for t in orbits(H)]
        assert set(computed)==set(r)-{'cid','gens','split_info'}
        bad={k:dict(listed=r[k],computed=v) for k,v in computed.items() if v!=r[k]}
        si=r['split_info']
        if si and 'b1' in si:
            a,b=si['b1'],si['b2']
            assert sorted(a+b)==list(E) and a and b
            assert all(p[x] in a for p in H for x in a)
            m,n=projection(H,a),projection(H,b)
            if (m,n)!=(si['h1_ord'],si['h2_ord']) or m*n!=len(H):
                bad['split_info']=dict(listed=si,computed=[m,n])
        elif si:
            assert si['orbits']==computed['orbits']
            projs=[projection(H,o) for o in computed['orbits']]
            if projs!=si['restr_orders']:
                bad['restr_orders']=dict(listed=si['restr_orders'],computed=projs)
        if bad:
            mismatches[cid]=bad
    dup=[]
    for i,cids in byclass.items():
        for a,b in combinations(cids,2):
            p=next(p for p in G if frozenset(conj(p,g) for g in actual[a])==actual[b])
            dup.append(dict(class_index=i,cids=[a,b],equal=actual[a]==actual[b],
                            conjugator_image_list=list(p),**info[i]))
    missing=sorted(set(range(len(info)))-set(byclass))
    return dict(rows=len(rows),row_totals=counts([owner[h] for h in actual.values()],info),
            unique=counts(byclass,info),coverage_complete=not missing,distinct=not dup,
            missing=counts(missing,info),missing_classes=[dict(class_index=i,
                    original_cids=base.get(i,[]),**info[i]) for i in missing],
            duplicates=dup,metadata_disagreements=mismatches,
            cid_to_class_index={cid:owner[H] for cid,H in actual.items()}),byclass

def main():
    assert __debug__
    reps,owner,attempted,covered=enumerate_groups()
    sizes=Counter(owner.values())
    info=[inspect(H,basis,sizes[i]) for i,(H,basis) in enumerate(reps)]
    census=dict(total=counts(range(len(info)),info),examined_extensions=attempted,
                extensions_mod_conjugacy_before_pruning=covered,categories={})
    for cat in sorted({r['category'] for r in info}):
        census['categories'][cat]=counts([i for i,r in enumerate(info) if r['category']==cat],info)
    print(json.dumps(census))
    census['classes']=[dict(class_index=i,generators=list(map(list,b)),**info[i]) for i,(_,b) in enumerate(reps)]
    (P/'census.json').write_text(json.dumps(census,indent=2)+'\n')
    # First read of any supplied data occurs here.
    results={}
    base={}
    for label in ('00','01','10','11'):
        rows=json.loads((P/(label+'.json')).read_bytes())
        result,byclass=compare(rows,owner,info,base)
        if label=='00':
            base=byclass
        print(label,json.dumps({k:v for k,v in result.items() if k!='cid_to_class_index'}))
        results[label]=result
    (P/'coverage.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':
    main()
