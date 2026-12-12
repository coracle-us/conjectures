#!/usr/bin/env python3
"""Generate the states, witnesses and exact noise thresholds of classes/main.pdf.

Partition names give one label per site, so '1123' means 12|3|4. A down-set
is specified by its list of maximal partitions. A label is specified by a
list of maximal false down-sets. --input takes such a JSON and outputs a
normalized state as disjoint coordinate subspaces plus a global diagonal.
--entries also lists the extra matrix entries above that diagonal.
--atom 4 1123,1213,1231 selects a single forbidden ideal.
--bound 17 7 2 needs no enumeration. Without options run the checks.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations, product
import json
from math import factorial,comb,prod,isqrt
from colors import (check,partitions,canon,parse,name,maxima,refines,generated,
                    falling,positive_integer,load_json)

def rank_obstruction(n,k,d):
    n=positive_integer(n)
    k=positive_integer(k,1)
    d=positive_integer(d)
    if k>n:
        raise ValueError("number of blocks exceeds number of parties")
    a=[1]+[0]*k
    for _ in range(n):
        a=[0]+[j*a[j]+a[j-1] for j in range(1,k+1)]
    onto=sum((-1)**(k-j)*comb(k,j)*j**n for j in range(k+1))
    check(a[k]*factorial(k)==onto,"Stirling identity")
    h=isqrt(a[k]-1)+1
    D=d**n
    return {"parties":n,"blocks":k,"dimension_each":d,"required_types":a[k],
            "minimum_rank_from_count":h,"state_dimension":D,"term_limit":D*D,
            "certifies_empty":h>D,"excess":a[k]-D*D}

def subset(M,H):
    return all(generated(p,H) for p in M)

def atoms(n,H,q=None):
    H=maxima(n,H)
    least=max(map(max,H))
    if least<2:
        raise ValueError("the full ideal cannot be false")
    q=least if q is None else positive_integer(q)
    if q<least:
        raise ValueError("not enough colors")
    h=len(H)
    pop=sum(falling(q,max(p)) for p in partitions(n) if not generated(p,H))
    K=q-2+h
    shifts=[]
    for m in H:
        for a in range(q):
            shifts.append(tuple((i-1+a)%q for i in m))
    check(len(set(shifts))==len(shifts)==q*h and
          all(canon(w) in H for w in shifts),"injective color shifts")
    out={"forbidden_maxima":[name(p) for p in H],"q":q,"n":n,"trace":pop,
         "witness_rank_one_subtraction":"sum of all constant words, unnormalized projector",
         "witness_constant_projector_factor":q-1,"witness_unit_words_zero_based":shifts,
         "witness_trace":q*K,"normalized_reading":str(Q(-q,pop)),
         "threshold_lower_white_fraction":str(Q(q**n,q**n+K*pop))}
    if q==least:
        sigma=next(p for p in H if max(p)==q)
        out.update({"critical_white_fraction":out["threshold_lower_white_fraction"],
                    "critical_identity_coefficient":str(Q(1,K)),
                    "repair_omit_each_color_on":name(sigma)})
        check(h+q-2==K and h+q-1==K+1,"constant sector")
        remainders=Counter()
        for tau in partitions(n):
            k=max(tau)
            if not 2<=k<=q:
                continue
            used=sum(refines(p,tau) for p in H)+(q-k)*int(refines(sigma,tau))
            available=1+K*int(not generated(tau,H))
            check(available>=used,"threshold population")
            remainders[available-used]+=falling(q,k)
        out["repair_diagonal_count_by_integer_surplus"]=dict(sorted(remainders.items()))
    return out

def realize(spec,entries=False):
    n=positive_integer(spec["n"])
    false=[maxima(n,H) for H in spec["maximal_false"]]
    if any(subset(H,G) or subset(G,H) for H,G in combinations(false,2)):
        raise ValueError("the false ideals must form an antichain")
    qmin=max((max(p) for H in false for p in H),default=2)
    q=positive_integer(spec.get("q",qmin))
    r=len(false)
    width=1
    while width**n<r:
        width+=1
    dims=spec.get("dimensions",[q*width]*n)
    if len(dims)!=n or any(positive_integer(d)<q for d in dims):
        raise ValueError("choose suitable local dimensions")
    D=prod(dims)
    buckets=[range(d//q) for d in dims]
    if prod(map(len,buckets))<r:
        raise ValueError("insufficient local flag tuples")
    flags=product(*buckets)
    layers=[]
    # Multiply by this integer, then add a single identity globally.
    mult=1+max((q-2+len(H) for H in false),default=0)
    N=D
    cover=set()
    for H in false:
        branch=atoms(n,H,q)
        key=next(flags)
        check(key not in cover,"flag collision")
        cover.add(key)
        N+=mult*branch["trace"]
        branch.update({"flag_tuple_zero_based":list(key),
               "coordinate_intervals_inclusive":[[q*i,q*i+q-1] for i in key]})
        layers.append(branch)
    out={"n":n,"q":q,"dimensions":dims,"matrix_order":D,"total_integer_trace":N,
         "state":"(identity + multiplier times the sum of the indicated X_H blocks) / total_integer_trace",
         "multiplier":mult,"layers":layers}
    for branch in layers:
        read=Q(branch["witness_trace"]-mult*q,N)
        check(read<0,"negative projected witness")
        branch["full_state_flagged_reading"]=str(read)
    queries=[]
    for query in spec.get("queries",[]):
        M=maxima(n,query)
        bad=next((i for i,H in enumerate(false) if subset(M,H)),None)
        ans={"maximal":[name(p) for p in M],"passes":bad is None}
        if bad is not None:
            ans.update({"rejecting_flag":layers[bad]["flag_tuple_zero_based"],
                        "reading":layers[bad]["full_state_flagged_reading"]})
        else:
            # On each layer use the indicated product phase average, then
            # complete by the nonnegative diagonals in that layer.
            ans["partition_for_each_layer"]=[name(next(p for p in M if not generated(p,H)))
                                               for H in false]
        queries.append(ans)
    out["queries"]=queries
    if entries:
        extra=[]
        for H,b in zip(false,layers,strict=True):
            flag=tuple(b["flag_tuple_zero_based"])
            def idx(w):
                j=0
                for i,x in enumerate(w):
                    j=dims[i]*j+q*flag[i]+x
                return j
            for w in product(range(q),repeat=n):
                if not generated(canon(w),H):
                    extra.append((idx(w),idx(w)))
            for a in range(q):
                for c in range(q):
                    if a!=c:
                        extra.append((idx((a,)*n),idx((c,)*n)))
        check(len(set(extra))==len(extra),"repeated entry")
        check(N==D+mult*sum(i==j for i,j in extra),"matrix trace")
        out["zero_based_extra_unit_entries_before_multiplier"]=sorted(extra)
    return out

def families(P):
    for i,p in enumerate(P):
        yield (p,)
        rest=[q for q in P[i+1:] if not refines(p,q) and not refines(q,p)]
        for tail in families(rest):
            yield (p,)+tail

def inventory(n):
    P=partitions(n)
    labels={frozenset(j for j,p in enumerate(P) if generated(p,M)):M for M in families(P)}
    sizes=Counter(map(len,labels))
    del labels[frozenset(range(len(P)))]
    seq=sorted(labels,key=lambda s:(len(s),sorted(s)))
    more=[[j for j,t in enumerate(seq) if s<t] for s in seq]
    pred={}
    def extend(i,seen):
        for j in more[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in pred or extend(pred[j],seen):
                pred[j]=i
                return True
        return False
    for i in range(len(seq)):
        extend(i,set())
    succ={i:j for j,i in pred.items()}
    chains=[]
    for i in range(len(seq)):
        if i not in pred:
            chain=[i]
            while chain[-1] in succ:
                chain.append(succ[chain[-1]])
            chains.append(chain)
    check(sorted(i for c in chains for i in c)==list(range(len(seq))),"cover")
    check(all(seq[i]<seq[j] for c in chains for i,j in zip(c,c[1:])),"inclusions")
    width=max(sizes.values())
    check(len(chains)==width,"sharp width")
    layer=max(sizes,key=sizes.get)
    for M in labels.values():
        atoms(n,M)
    out={"partitions":[name(p) for p in P],"proper_ideals":len(labels),
         "cardinality_layer_counts_including_top":dict(sorted(sizes.items())),
         "width_of_proper":width,"witness_layer":layer,
         "chains_as_bit_masks":[[sum(1<<j for j in seq[i]) for i in c] for c in chains]}
    biggest=[labels[s] for s in seq if len(s)==layer]
    demo=realize({"n":n,"maximal_false":biggest})
    out["largest_layer_example"]={k:demo[k] for k in ("matrix_order","total_integer_trace","multiplier")}
    return out

def demo():
    bounds=[rank_obstruction(n,k,2) for n in range(2,18) for k in range(1,n+1)]
    bad=[r for r in bounds if r["certifies_empty"]]
    check(bad and all(row["parties"]==17 for row in bad),"first failed layer")
    four=inventory(4)
    check(four["proper_ideals"]==345 and four["width_of_proper"]==45,"width")
    example=atoms(4,[p for p in partitions(4) if max(p)==3])
    check(example["critical_white_fraction"]=="9/44","predicted transition")
    data=realize(load_json(Path(__file__).resolve().parents[1]/"examples"/"classes.json"),True)
    check(any(q["passes"] for q in data["queries"]) and
          any(not q["passes"] for q in data["queries"]),"example label")
    return {"first_violations":bad,"four":four,"three":inventory(3),
            "four_party_atom":example,"labeled_state":data}

def main():
    p=ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument("--input",type=Path)
    g.add_argument("--bound",nargs=3,type=int,metavar=("N","K","D"))
    g.add_argument("--atom",nargs=2,metavar=("N","MAXIMAL"))
    p.add_argument("--entries",action="store_true")
    a=p.parse_args()
    if a.input:
        result=realize(load_json(a.input),a.entries)
    elif a.bound:
        result=rank_obstruction(*a.bound)
    elif a.atom:
        result=atoms(int(a.atom[0]),a.atom[1].split(","))
    else:
        result=demo()
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__=="__main__":
    main()

