// Finite field evaluation of the factorial sum, with no big-integer dependencies.
// c++ -std=c++17 -O3 screen.cpp -o screen && ./screen 1048576 > screen.csv
// All intermediates fit in signed 64 bits for the allowed bound. F and Q
// are reduced after each coefficient. The two convolution kernels have
// l1 norms below 72000000 and 6200. The F recurrence contributes at most
// (63*(bound+7)+5000)*bound. The Horner step is reduced twice.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using i64 = std::int64_t;
constexpr i64 U[] = {2,-22,44,528,-5248,27456,-96896,223744,-198144,
                     -814592,3914752,-7106560,1785856,16121856,-27131904,14155776};
constexpr i64 V[] = {2,-24,50,583,-5562,28956,-102024,230544,-191584,
                     -890304,4109952,-7147520,1343488,16711680,-27131904,14155776};
constexpr i64 R[] = {1,-10,0,304,-1264,2016,-1152};
constexpr i64 D[] = {1,-18,132,-520,1200,-1632,1216,-384};
i64 mod(i64 x, i64 p) {const i64 r=x%p; return r<0 ? r+p : r;}
i64 inv(i64 a, i64 p) {
    i64 x=1;
    for (i64 k=p-2;k;k>>=1) {
        if (k&1) x=x*a%p;
        a=a*a%p;
    }
    return x;
}
i64 digit(i64 p, i64* F, i64* Q) {
    // F=[t^k] F(-t/G), Q=[t^k] t^3 P(t). Indices -15,...,-1 are zero.
    for (i64 k=0;k<=p+7;k++) {
        i64 w=(k<7 ? R[k] : 0) + (10-k)*F[k-1] + 10*(k-2)*F[k-2]
              - (276+28*(k-3))*F[k-3] + (1216+24*(k-4))*F[k-4]
              - 2016*F[k-5] + 1152*F[k-6];
        F[k]=w%p;
        i64 y=(k<16 ? -V[k] : 0);
        for (int j=0;j<16;j++) y+=U[j]*F[k-j];
        for (int j=1;j<=7;j++) y-=D[j]*Q[k-j];
        Q[k]=y%p;
    }
    const i64 v=inv(24,p);
    i64 a=0;
    for (i64 j=p-1;j>=1;j--) a=(a+Q[j+8])*j%p*v%p;
    return mod((a+Q[8]-82944)*inv(4,p)*(p%4==3 ? -1 : 1),p);
}
int main(int argc,char** argv) {
    const int n=argc>1 ? std::atoi(argv[1]) : 1000;
    if (n<5||n>2000000) return 2;
    std::vector<i64> f(n+24),q(n+24);
    std::vector<bool> prime(n+1,true);
    for(int i=2;i*i<=n;i++) if(prime[i])
        for(int j=i*i;j<=n;j+=i) prime[j]=false;
    int count=0,bad=0;
    std::puts("p,n,digit");
    for (int p=5;p<=n;p++) if(prime[p]) {
        i64 d=digit(p,f.data()+16,q.data()+16);
        std::printf("%d,%d,%lld\n",p,p+4,static_cast<long long>(d));
        ++count;
        if(!d) {++bad;std::fprintf(stderr,"zero at p = %d\n",p);}
        if(count%5000==0) {std::fflush(stdout);std::fprintf(stderr,"%d primes through %d\n",count,p);}
    }
    std::fprintf(stderr,"tested %d primes through %d; %d zero digits\n",count,n,bad);
}
