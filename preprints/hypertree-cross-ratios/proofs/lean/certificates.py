"""Independent rational arithmetic check of the printed integer certificate data.

The Lean proofs use only the displayed integer matrices, without the inverse method.
"""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
blocks={17:[(0,4,5),(0,9,10),(0,13,14),(1,5,7),(1,9,11),(1,14,15),(2,3,5),(2,9,12),(2,14,16),(3,11,13),(4,12,15),(6,8,11),(6,10,15),(7,10,16),(7,8,12)],
22:[(6,7,8),(0,9,10),(0,14,15),(0,20,21),(1,10,11),(1,15,16),(2,5,7),(2,10,12),(2,15,17),(2,19,21),(3,4,7),(3,13,15),(3,18,21),(4,12,14),(4,17,20),(5,9,13),(11,14,18),(5,16,20),(6,12,16),(8,13,19)]}
def get(n,x):
 """Exact inverse with two zero rows and a common denominator."""
 T=blocks[n]
 m=len(T)
 A=[]
 for k,(a,b,c) in enumerate(T):
  z=[0]*n
  z[a],z[b],z[c]=x[b]-x[c],x[c]-x[a],x[a]-x[b]
  A.append([F(t) for t in z[2:]+[int(i==k) for i in range(m)]])
 det=F(1)
 for k in range(m):
  p=next((p for p in range(k,m) if A[p][k]),None)
  if p is None:return None
  if p!=k:det=-det;A[k],A[p]=A[p],A[k]
  t=A[k][k]
  det*=t
  A[k]=[z/t for z in A[k]]
  for i in range(m):
   if i==k:continue
   t=A[i][k]
   A[i]=[a-t*b for a,b in zip(A[i],A[k])]
 D=[[F(0)]*m,[F(0)]*m]+[row[m:] for row in A]
 den=lcm(*(z.denominator for row in D for z in row))
 D=[[int(t*den) for t in row] for row in D]
 for k in range(m):
  slopes=set()
  for j,(a,b,c) in enumerate(T):
   assert (x[b]-x[c])*D[a][k]+(x[c]-x[a])*D[b][k]+(x[a]-x[b])*D[c][k]==int(k==j)*den
   if k!=j:
    s=F(D[b][k]-D[a][k],x[b]-x[a])
    if s in slopes:return None
    slopes.add(s)
 assert det.denominator == 1
 return int(det),den,D

def check(n):
 T=blocks[n]
 m=len(T)
 det,N,D=get(n,range(n))
 expected={17:(4165344000,8677800),22:(-277714666886400,964287037800)}
 assert (det,N)==expected[n]
 src=Path(f'Hypertree/Block{n}.lean').read_text()
 triples='!['+', '.join('⟨'+', '.join(map(str,t))+'⟩' for t in T)+']'
 columns='!['+', '.join('!['+', '.join(map(str,col))+']' for col in zip(*D))+']'
 for literal in (triples,columns):
  assert ''.join(literal.split()) in ''.join(src.split())
 assert f'ExpansionCertificate triples coordinate columns {N}' in src
 print(f'BLOCK n={n} det={det} common denominator={N} distinct slopes per omitted triple={m-1}')
if __name__=='__main__':
 if not __debug__:raise SystemExit('Run without optimization')
 for n in blocks:check(n)
