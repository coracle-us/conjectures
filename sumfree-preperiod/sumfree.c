/* Strict greedy 2-sumfree sequences S_{f,g} (van Berkel-Bosma, arXiv 2609.18522).
   s0=f, s1=g; next = smallest integer > previous that is not a sum of two distinct earlier terms.
   For each (f,d) read from stdin, prints "f d k p M" where D (first differences) is periodic after
   k terms with minimal period p, certified by the paper's Theorem 15 with block length M
   (characteristic sequence blocks [M,2M),[2M,3M),[3M,4M),[4M,5M) identical and non-null). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static unsigned char *issum, *inS; static ll *el; static ll cap=0;
static ll gen(ll f, ll g, ll V){ /* returns number of elements <= V */
  memset(issum,0,V+1); memset(inS,0,V+1); ll E=0;
  el[E++]=f; inS[f]=1; el[E++]=g; inS[g]=1; if(f+g<=V) issum[f+g]=1;
  for(ll s=g+1;s<=V;s++){ if(issum[s]) continue; inS[s]=1;
    for(ll j=0;j<E;j++){ ll t=s+el[j]; if(t>V) break; issum[t]=1; }
    el[E++]=s; }
  return E;
}
int main(void){
  ll f,d;
  while(scanf("%lld %lld",&f,&d)==2){
    ll g=f+d, V=1<<16; int done=0;
    while(!done){
      if(V+1>cap){ cap=V+1; issum=realloc(issum,cap); inS=realloc(inS,cap); el=realloc(el,cap*sizeof(ll)); }
      ll E=gen(f,g,V); ll nd=E-1; /* D_j = el[j]-el[j-1], j=1..nd */
      ll L=nd/2, start=nd-L; ll p=0;
      for(ll q=1;q<=L/6 && !p;q++){ int ok=1; for(ll j=start;j+q<=nd;j++) if(el[j]-el[j-1]!=el[j+q]-el[j+q-1]){ok=0;break;} if(ok)p=q; }
      if(!p){ V*=2; if(V>(1LL<<33)){printf("%lld %lld FAIL\n",f,d);done=1;} continue; }
      ll k=start; while(k>=1 && el[k]-el[k-1]==el[k+p]-el[k+p-1]) k--; /* D_{k} != D_{k+p}; periodic after k terms */
      ll m=el[k+p]-el[k]; ll M=m*((el[k]+m)/m);
      if(5*M>V){ V=5*M+16; continue; }
      int ok=1, nonnull=0; for(ll x=M;x<4*M;x++){ if(inS[x]!=inS[x+M]){ok=0;break;} if(inS[x]) nonnull=1; }
      if(!ok||!nonnull){ V*=2; continue; }
      printf("%lld %lld %lld %lld %lld\n",f,d,k,p,M); fflush(stdout); done=1;
    }
  }
  return 0;
}
