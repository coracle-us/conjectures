"""Direct recurrence and exhaustive small finite zero-set tests."""
from itertools import combinations_with_replacement

def mex(vals):
    return next(i for i in range(5) if i not in vals)

def play(S,n):
    a=[]
    for x in range(n):
        a.append(mex({a[x-s] for s in S if s<=x}))
    return a

def games():
    count=0
    for m in range(1,16):
        b=4*m+1;c=b+1;L=b+c
        for k in range(4):
            for u in range(L):
                d=c+1+k*L+u
                S=[2,b,c,d]
                stable=u%4==2 or u==8*m+1
                p=L if stable else d+(c if u%4==1 else b)
                # d+p consecutive equal-position checks suffice to certify
                # continued repetition even when d exceeds p.
                w=play(S,p+p+d)
                assert w[p:]==w[:-p]
                w=w[:p]
                z=bytes(int(v==0) for v in w)
                assert (z+z).find(z,1)==p
                matches=all(v==int((('0011'*m+'0213'*m+'021')*2)[x%L]) for x,v in enumerate(w))
                assert matches==stable
                rev=[mex({w[(x+s)%p] for s in S}) for x in range(p)]
                assert (rev==w)==(u%4!=0)
                h=sum(x!=0 and y==0 for x,y in zip(w,rev))
                assert all(y==0 for x,y in zip(w,rev) if x==0)
                assert h==(min(u//4+1,2*m-u//4) if u%4==0 else 0)
                assert (h==0)==(u%4!=0 or u==8*m)
                assert 12*h<=p and (12*h==p)==(d+1==8*m)
                count+=1
    print(count,'direct games passed',flush=True)

def counts():
    total=0
    for p in range(1,9):
        for S in combinations_with_replacement(range(p),4):
            for bits in range(1<<p):
                z=[(bits>>i)&1 for i in range(p)]
                B=[sum(z[(i-s)%p] for s in S) for i in range(p)]
                if any(bool(z[i])!=(v==0) for i,v in enumerate(B)):continue
                A=[sum(z[(i+s)%p] for s in S) for i in range(p)]
                h=sum(a==0 and not v for a,v in zip(A,z))
                e=sum(a==4 and b!=4 for a,b in zip(A,B))
                assert all(a==4 for a,b in zip(A,B) if b==4)
                assert all(a==0 for a,v in zip(A,z) if v)
                assert B.count(3)-A.count(3)==h+3*e
                assert (B.count(3)==A.count(3))==(h==0)
                total+=1
    print(total,'admissible cyclic count instances passed',flush=True)

if __name__=='__main__':
    games(); counts()
