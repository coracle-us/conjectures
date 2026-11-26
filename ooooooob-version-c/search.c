/* OOOOOOB Version C (Danai-Ellis-Thanatipanonda, arXiv 2605.23213, Conj 3.1).
   Move: remove one token from any pile, or one token from each of two distinct piles.
   State: counts c[1..n] of piles of each size (empty piles dropped).
   Rank: counts with total piles <= P  <->  n-subsets of {0..P+n-1}, y_i = (c_1+..+c_i)+i-1.
   Usage: search n A   -> tests all positions with 2<=c_i<=A for i=1..n. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int n, P; static u64 B[200][16]; static unsigned char *memo;
static u64 rnk(const int *c){ u64 r=0; int s=0; for(int i=1;i<=n;i++){ s+=c[i]; r+=B[s+i-1][i]; } return r; }
static int win(int *c); /* 1 = N-position */
static int outcome(int *c){ u64 r=rnk(c); if(memo[r]) return memo[r]-1; int w=win(c); memo[r]=w+1; return w; }
static int win(int *c){
  for(int i=1;i<=n;i++) if(c[i]){
    c[i]--; if(i>1) c[i-1]++;
    int o=outcome(c);
    c[i]++; if(i>1) c[i-1]--;
    if(!o) return 1;
  }
  for(int i=1;i<=n;i++) for(int j=i;j<=n;j++){
    if(i==j? c[i]<2 : (!c[i]||!c[j])) continue;
    c[i]--; if(i>1) c[i-1]++; c[j]--; if(j>1) c[j-1]++;
    int o=outcome(c);
    c[j]++; if(j>1) c[j-1]--; c[i]++; if(i>1) c[i-1]--;
    if(!o) return 1;
  }
  return 0;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int A=atoi(argv[2]); P=n*A;
  for(int a=0;a<200;a++){B[a][0]=1; for(int b=1;b<16;b++) B[a][b]= a? B[a-1][b-1]+B[a-1][b] : 0;}
  u64 N=B[P+n][n]; memo=calloc(N,1); if(!memo){fprintf(stderr,"oom\n");return 1;}
  int c[16]={0}; for(int i=1;i<=n;i++) c[i]=2;
  long tested=0, bad=0;
  while(1){
    int tot=0; for(int i=1;i<=n;i++) tot+=i*c[i];
    int isP=!outcome(c);
    int excl = (n==3 && c[1]==2 && c[2]==2 && c[3]==3);
    int pred = (tot%3==0);
    tested++;
    if(!excl && isP!=pred){ bad++; if(bad<=40){ printf("MISMATCH counts"); for(int i=1;i<=n;i++) printf(" %d",c[i]); printf(" tokens=%d actual=%c predicted=%c\n",tot,isP?'P':'N',pred?'P':'N'); } }
    int i=1; while(i<=n && c[i]==A){c[i]=2;i++;} if(i>n) break; c[i]++;
  }
  printf("n=%d A=%d states=%llu tested=%ld mismatches=%ld\n",n,A,N,tested,bad);
  return 0;
}
