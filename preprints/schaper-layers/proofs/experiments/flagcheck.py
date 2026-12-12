"""Direct independent exact tests with square-zero perturbations of three entries."""
from random import Random
from itertools import permutations,product
from math import prod
from functools import lru_cache
@lru_cache(None)
def flips(n):
    return [(w,(-1)**sum(w[i]>w[j] for i in range(n)for j in range(i+1,n)))for w in permutations(range(n))]
def det(A,n):
    return sum(s*prod(A[i][x]for i,x in enumerate(w))for w,s in flips(n))
def mul(a,b):
    c=[0]*8
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if not i&j:c[i+j]+=x*y
    return c
def power(a,n):
    b=[1]+[0]*7
    while n:
        if n&1:b=mul(b,a)
        a=mul(a,a);n>>=1
    return b
def deltas(A,n,V):
    out=[0]*8
    for s in range(8):
        M=[line.copy() for line in A]
        for k,(i,j) in enumerate(V):
            if s>>k&1:M[i][j]+=1
        out[s]=det(M,n)
    for b in (1,2,4):
        for i in range(8):
            if i&b:out[i]-=out[i-b]
    return out
def direct(A,i,j,a,b,c):
    J=[k for k in range(4)if k!=j]
    I=[k for k in range(4)if k!=i]
    s=0
    for w,sig in flips(3):
        V=list(zip(I,[J[x] for x in w]))
        v=power(deltas(A,2,V),c)
        v=mul(v,power(deltas(A,3,V),b))
        v=mul(v,power(deltas(A,4,V),a))
        s+=sig*v[-1]
    return (-1)**(i+j)*s
def rhs(A,i,j,a,b,c):
    r=a+b+c
    def apply(A,n):
        B=[[A[u][v]+A[u][j]*A[i][v] for v in range(4)]for u in range(4)]
        return det(B,n)-det(A,n) # determinant linear in rank-one update
    d,e,f=[det(A,n)for n in (2,3,4)]
    Q=f**(a-1)*e**b*d**c
    t=(b*e**(b-1)*apply(A,3)*f**(a-1)*d**c)if b else 0
    u=(c*d**(c-1)*apply(A,2)*f**(a-1)*e**b)if c else 0
    v=(a-1)*Q*A[i][j]
    return (r+2)*(((r+1)*(a+b)+a*(a-1))*Q*A[i][j]-a*(t+u+v)-(r+1-a)*t)
if __name__=='__main__':
    rng=Random(5297)
    count=0
    for a,b,c in [(1,0,0),(1,1,1),(2,2,3),(4,4,5),(2,5,12),(6,1,12),(10,10,11),(60,37,84)]:
        for trial in range(9):
            A=[[rng.randint(-4,4) for _ in range(4)]for _ in range(4)]
            if trial<4:
                A[trial]=[0]*4
            for i,j in product(range(4),repeat=2):
                x,y=direct(A,i,j,a,b,c),rhs(A,i,j,a,b,c)
                assert x==y,(A,a,b,c,i,j,x,y)
                count+=1
    print('signed 3-minors verified',count)

