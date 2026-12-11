// Rotationally reduced exhaustive check. No assumption that the pattern
// comes from legal play at heap zero, or that p is its least period.
#include <array>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <cstdlib>
using U = uint64_t;
int p;
U mask, tested, applicable, defective,ties,all_ordered,ordered_bad;
int a[64], best;
U rot(U z, int s) { return ((z<<s)|(z>>(p-s))) & mask; }
int bits(U t) {return __builtin_popcountll(t);}
void check(U z,int period) {
    ++tested;
    int size=bits(z);
    if (5*size<p || 2*size>p) return;
    int k=0, shifts[64];
    U plus[64],minus[64], cover=z;
    for(int s=1;s<p;++s){
        U r=rot(z,s);
        if (r&z) continue;
        shifts[k]=s;
        plus[k]=r; minus[k]=rot(z,p-s); ++k;cover|=r;
    }
    if(k<4||cover!=mask) return;
    ++applicable;
    for(int i=0;i<k-3;i++)for(int j=i+1;j<k-2;j++){
        U t=z|plus[i]|plus[j];
        if(bits(t)+2*size<p) continue;
        for(int l=j+1;l<k-1;l++){
            U v=t|plus[l];
            if(bits(v)+size<p)continue;
            for(int n=l+1;n<k;n++){
                if ((v|plus[n])!=mask) continue;
                all_ordered+=24*period;
                int h=p-bits(z|minus[i]|minus[j]|minus[l]|minus[n]);
                if(!h)continue;
                ++defective;
                ordered_bad+=24*period;
                if(h>best)best=h;
                if(12*h==p)++ties;
                if(12*h>p){
                    std::cout<<"HIT p="<<p<<" h="<<h<<" Z="<<z<<" moves="<<shifts[i]<<","<<shifts[j]<<","<<shifts[l]<<","<<shifts[n]<<std::endl;
                    std::exit(1);
                }
            }
        }
    }
}
// Binary necklaces by the prefix period recursion. At a leaf whose prefix
// period divides p, exactly one representative of the rotations is visited.
void generate(int pos, int period, U z){
    if(pos>p){if(p%period==0)check(z,period);return;}
    a[pos]=a[pos-period];
    generate(pos+1,period,2*z+a[pos]);
    if(a[pos-period]==0){
        a[pos]=1;
        generate(pos+1,pos,2*z+1);
    }
}
int main(int argc,char**argv) {
    int m=argc>1?std::atoi(argv[1]):28;
    if(m<4||m>37)return 2;
    std::cout<<"p necklaces eligible ordered_admissible ordered_h_positive max_h equality_orbits\n";
    for(p=1;p<=m;++p){
        mask=(U(1)<<p)-1;tested=applicable=defective=ties=all_ordered=ordered_bad=0;best=0;
        generate(1,1,0);
        U sum=0;
        for(int s=0;s<p;s++){ int x=p,y=s;while(y){int z=x%y;x=y;y=z;}sum+=U(1)<<x; }
        assert(tested*p==sum);
        if(p==12)assert(ordered_bad==1152);
        std::cout<<p<<" "<<tested<<" "<<applicable<<" "<<all_ordered<<" "<<ordered_bad<<" "<<best<<" "<<ties<<std::endl;
    }
}
