"""Independent integer recurrence for the scalar core using its two differential equations."""
from math import comb,factorial
from collections import Counter
def triangle(n):
    g=Counter()
    g[0,0]=1
    for m in range(1,n+1):
        k=m-1
        g[0,k+1]=-(k+3)*(k+1)*g[0,k]+6*k*k*(k+1)*g[0,k-1]
        for k in range(m):
            i=m-1-k
            g[i+1,k]=(4*i+12)*g[i,k]+(24*i-4*i*(i-1))*g[i-1,k]-96*i*(i-1)*g[i-2,k]-k*k*(g[i+1,k-1]+24*g[i,k-1])
    return g
def b(n,N,g):
    fall=lambda x,y:comb(x,y)*factorial(y)
    return sum(z*fall(n,a)*sum(comb(n-a,k)*fall(k,r)**2*g[n-a-k,k-r] for k in range(n-a+1)) for (a,r),z in N.items() if a<=n)
if __name__=="__main__":
    import wick,digits
    M=100
    N=wick.numerator()[0]
    g=triangle(M)
    cp=digits.coeffs(M)
    for n in range(M+1):assert b(n,N,g)==digits.compute_B(n,cp)
    print("verified scalar core through",M)

