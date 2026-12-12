"""Exact all-order inner estimates for the Brualdi face.

Run python3 -B inner_unified.py with Python 3.10+ and assertions enabled.
No floating-point input or external dependencies.
The quadratic form is computed directly from order-two cofactors.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt
from functools import lru_cache
if not __debug__:
    raise ValueError("Enable assertions")

def root(x):
    """Round sqrt upwards on the 10^-12 grid."""
    assert x>=0
    h=10**12
    k=isqrt(x.numerator*h*h//x.denominator)
    return F(k+(k*k*x.denominator < x.numerator*h*h),h)

def der(n):
    return sum((-1)**j*(factorial(n)//factorial(j)) for j in range(n+1))

radii=(543,510,480,450,430,410,400,390)
edges=((1,2),(2,1),(1,3),(2,3),(3,4))

def edge(i,j):
    return ((0,0,1),(i,j,1),(i,0,-1),(0,j,-1))

def quadratic(n,D):
    """F_2 polarized and evaluated at pairs of ordered edge directions."""
    scale=F(n**n,2*factorial(n)*D**(n-2))
    vals=[]
    for a,b in edges:
        value=0
        if b<n:
            for i,j,t in edge(1,2):
                for r,c,u in edge(a,b):
                    if i==r or j==c:
                        continue
                    I,J={i,r},{j,c}
                    value+=t*u*completion(n,2,int(0 in I),int(0 in J),len((I&J)-{0}))
        vals.append(value*scale)
    return vals

def avoid(q,d):
    assert 0<=d<=q
    return sum((-1)**j*comb(d,j)*factorial(q-j) for j in range(d+1))

@lru_cache(None)
def completion(n,k,i,j,l):
    # Normalized complementary permanent, scaled by a_n * D^(n-k).
    # i,j indicate inclusion of the distinguished label, l is tail overlap.
    m=n-1
    A,B=der(m),der(m-1)
    U,V,W=(m-1)*B,A,A+B
    q=n-k
    h=m-2*k+i+j+l
    if i and j:
        return W**q*avoid(q,h)
    if i or j:
        return V*W**(q-1)*avoid(q,h)
    c=U*W**(q-1)*avoid(q-1,h)
    if q>=2:
        c+=V**2*W**(q-2)*(avoid(q,h)-avoid(q-1,h))
    return c

@lru_cache(None)
def orbits(n,h,d):
    # Two h-sets, membership masks on d named labels and exterior overlap l.
    m=n-d
    masks=[(i,h-i.bit_count()) for i in range(1<<d) if 0<=h-i.bit_count()<=m]
    return [(i,j,l,comb(m,u)*comb(u,l)*comb(m-u,v-l))
            for i,u in masks for j,v in masks
            for l in range(max(0,u+v-m),min(u,v)+1)]

def projected(n,k):
    # Compute C_E G for E=E00+E12-E10-E02 in zero-based coordinates.
    h=k-1
    G=[sum(comb(s,j)*factorial(h-j)*(-1)**(h-j)*n**j
           for j in range(s+1)) for s in range(h+1)]
    C={}
    for i,j,l,count in orbits(n,h,3):
        value=0
        for a,b,sgn in edge(1,2):
            if (i>>a)&1 or (j>>b)&1:continue
            u,v=i|(1<<a),j|(1<<b)
            value+=sgn*completion(n,k,u&1,v&1,l+((u&v)>>1).bit_count())
        C[i,j,l]=value
    H={}
    for i,j,l,count in orbits(n,h,3):
        u,v=h-i.bit_count(),h-j.bit_count()
        cells=(l,u-l,v-l,n-3-u-v+l)
        value=0
        for r in range(8):
            size=h-r.bit_count()
            if not 0<=size<=n-3:continue
            for x,y,z in product(*(range(c+1) for c in cells[:3])):
                w=size-x-y-z
                if not 0<=w<=cells[3]:continue
                p=G[(r&j).bit_count()+x+z]
                for c,t in zip(cells,(x,y,z,w)):p*=comb(c,t)
                value+=p*C[i,r,x+y]
        H[i,j,l]=value
    return H

def index(i,j,l,a,b):
    # Relabel the ordered triple (0,a,b) as (0,1,2).
    def mask(m):
        return (m&1)+2*((m>>a)&1)+4*((m>>b)&1)
    return mask(i),mask(j),l+(i&j&~(1|(1<<a)|(1<<b))).bit_count()

def orbit_values(n,k):
    H=projected(n,k)
    m=n-1
    D=m*der(m)+(m-1)*der(m-1)
    scale=F(n**n,factorial(n)*D**(n-k)*n**(k-1)*k)**2
    vals=[]
    for a,b in edges:
        d=max(2,a,b)+1
        if d>n:
            vals.append(F(0))  # No disjoint-edge orbit at n=4.
            continue
        # tr(C_E G C_F^T G). The transpose reverses the edge F.
        val=sum(cnt*H[index(i,j,l,1,2)]*H[index(j,i,l,b,a)]
                for i,j,l,cnt in orbits(n,k-1,d))
        vals.append(val*scale)
    return vals

def modes(n,values):
    a,b,c,d,e=values
    def ratio(w,t,l,j,z):
        num=a*w+b*t+c*(l-2*w)+2*d*(j-t)+e*(z+w+t-l-2*j)
        return num/(w+l+z)
    m=n-1
    u=m*(m-1)
    vals=[ratio(u,u,2*u*(m-1),u*(m-1),u*u),
          ratio(2*(m-2),2*(m-2),2*(m-2)**2,(m-2)**2,0),
          ratio(2*m,-2*m,2*m*m,-m*m,0),
          ratio(1,-1,0,0,0)]
    if m>=4:vals.append(ratio(1,1,0,0,0))
    assert min(vals)>=0
    return vals

def small(n):
    m=n-1
    R2=F(radii[n-4],1000)**2 if n<12 else F(27,25)**2/m
    D=m*der(m)+(m-1)*der(m-1)
    t=F((m-1)*der(m-1),D)
    alpha=F(m*m+m-1,m*(m-1))
    t0=F(m-1,m*m+m-1)
    q=F(1,m)-alpha*t0*t0
    d2=alpha*(t-t0)**2
    d=root(d2)
    S=root(R2-q)+d
    qs=modes(n,quadratic(n,D))
    gain=min(qs)
    norms=[max(modes(n,orbit_values(n,k))) for k in range(3,n+1)]
    def loss(s):
        return sum(root(x)*s**(k-2) for k,x in enumerate(norms,3))
    if n==4:
        assert gain==F(11,24) and qs[0]==F(8,11) and q+d2==F(9,32)
        assert norms==[F(272,81),F(25,9)]
        assert S<F(121,500) and R2>q+d2
        r=F(1,5)
        assert (r*r+q+d2-R2)/(2*d*r)>F(7,10)
        return min(gain-loss(r),gain+(qs[0]-gain)*F(49,100)-loss(S))
    return gain-loss(S)

def large():
    m=20
    v,z,A=F(9,40),F(47,100),F(21,20)
    assert F(2,der(m-1))<F(1,10**4)
    assert root(F(27,25)**2-1+F(1,m))+F(1,10**4)<z
    assert (1+F(1,m*m-1))*root(F(1,m))<v
    x=v+z
    u=v*x
    T=A*x*x*(F(1,2)+2*u/3+3*u**2/4+u**3/(1-u))
    assert 0<T<F(7,22)
    assert 1+T+T*T/(2*(1-T/3))<F(11,8)
    # C_2=A/2, C_3=2*A*v/3, C_4>=A^2/8.
    L=(F(3,8)-A*x*x/2-2*A*v/3*(v**3+3*v*v*z)-A*A/8*(v**4+4*v**3*z))/z**2
    assert L==F(4303705611,9048064000)
    return F(1,2)-L

if __name__=='__main__':
    for n in range(4,21):
        gain=small(n)
        assert gain>F(1,50)
        print(n,"net gain millionths >=",int(10**6*gain))
    gain=large()
    assert gain>F(1,50)
    print("21+ net gain millionths >=",int(10**6*gain))
