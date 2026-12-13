#!/usr/bin/env python3
"""Degree-one character of C4 in S7. Gaussian integers are [real,imaginary]."""
from itertools import permutations
from pathlib import Path
import json

P=Path(__file__).resolve().parent
E=tuple(range(7))
g=(1,2,3,0,4,5,6)
Z=(0,0)
U=(1,0)
I=(0,1)
def bar(x):
    return x[0],-x[1]
def times(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c
def total(xs):
    pairs=list(xs)
    return sum(x for x,y in pairs),sum(y for x,y in pairs)
def term(B,s):
    m=U
    for k,j in enumerate(s):
        m=times(m,B[k][j])
    return m

def leading_minor(B,n):
    def signed(s):
        inversions=sum(s[i]>s[j] for i in range(n) for j in range(i+1,n))
        return times(((-1)**inversions,0),term(B,s))
    return total(signed(s) for s in permutations(range(n)))

def report(B):
    s,c=E,U
    powers=[]
    while not powers or s!=E:
        q=term(B,s)
        powers.append(dict(permutation=s,character=c,monomial=q,chi_term=times(c,q),
                           bar_chi_term=times(bar(c),q)))
        s,c=tuple(g[i] for i in s),times(c,I)
    assert c==U and len(powers)==4 and powers[0]['character']==U
    # Normalizing degree chi(identity) = 1 for both characters.
    d=total(row['chi_term'] for row in powers)
    db=total(row['bar_chi_term'] for row in powers)
    per=total(term(B,p) for p in permutations(E))
    return dict(powers=powers,d_chi=d,d_bar_chi=db,permanent=per,
                real=(d[1]==db[1]==per[1]==0),same_matrix_equal=(d==db),
                both_dominated=(max(d[0],db[0])<=per[0]))

def main():
    assert __debug__
    A=[[Z]*7 for _ in E]
    for k in E:
        A[k][k]=(3,0) if k<4 else U
    for k in range(3):
        A[k][k+1]=A[k+1][k]=U
    A[3][0],A[0][3]=I,bar(I)
    AT=list(zip(*A))
    assert all(AT[k][j]==bar(A[k][j]) for k in E for j in E)
    minors=[leading_minor(A,n) for n in range(1,8)]
    assert all(x>0 and y==0 for x,y in minors)
    a,b=report(A),report(AT)
    for r in [a,b]:
        print({k:v for k,v in r.items() if k!='powers'})
    result=dict(matrix=A,leading_principal_minors=minors,A=a,transpose=b,
                transpose_identity=(a['d_bar_chi']==b['d_chi'] and b['d_bar_chi']==a['d_chi']),
                permanent_invariant=(a['permanent']==b['permanent']))
    (P/'character.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':
    main()
