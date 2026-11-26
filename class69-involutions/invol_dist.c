/* Distribution of occurrences of Class 69 mesh patterns over involutions of [n].
   Patterns (tau, shaded boxes (col,row)):
     A = 12 {(0,1),(1,0),(1,1),(2,2)}   B = rc(A) = 12 {(0,0),(1,1),(1,2),(2,1)}
     C = 21 {(0,1),(1,0),(1,1),(2,2)}   D = rc(C) = 21 {(0,0),(1,1),(1,2),(2,1)}
   Conjecture 1 of arXiv 2606.14367v2: A, B, C, D equidistributed on involutions.
   Usage: invol_dist n part nparts   (splits the work by the partner of 1). Output: counts per k. */
#include <stdio.h>
#include <stdlib.h>
#define MAXN 20
static int n, part, nparts; static int p[MAXN+1];
static long long dist[4][MAXN*MAXN];
static const int TAU[4]={12,12,21,21};
static const int BX[4][4][2]={{{0,1},{1,0},{1,1},{2,2}},{{0,0},{1,1},{1,2},{2,1}},
                              {{0,1},{1,0},{1,1},{2,2}},{{0,0},{1,1},{1,2},{2,1}}};
static int S[MAXN+2][MAXN+2]; /* S[x][y] = #{positions < x with value < y}, 0-based positions/values */
static inline int rect(int x0,int x1,int y0,int y1){ /* positions [x0,x1), values [y0,y1) */
  if(x0>=x1||y0>=y1) return 0; return S[x1][y1]-S[x0][y1]-S[x1][y0]+S[x0][y0]; }
static void process(void){
  int v[MAXN]; for(int i=0;i<n;i++) v[i]=p[i+1]-1;
  for(int x=0;x<=n;x++) for(int y=0;y<=n;y++) S[x][y]= (x==0||y==0)?0 : S[x-1][y]+S[x][y-1]-S[x-1][y-1]+(v[x-1]==y-1);
  int c[4]={0,0,0,0};
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){
    int lo=v[a]<v[b]?v[a]:v[b], hi=v[a]<v[b]?v[b]:v[a]; int t = v[a]<v[b]?12:21;
    int xs[4]={0,a+1,b+1,n}, ys[4]={0,lo+1,hi+1,n}; /* column i: positions [xs..], excluding a,b themselves */
    int colL[3]={0,a+1,b+1}, colR[3]={a,b,n}; int rowL[3]={0,lo+1,hi+1}, rowR[3]={lo,hi,n};
    (void)xs;(void)ys;
    for(int k=0;k<4;k++){ if(TAU[k]!=t) continue; int ok=1;
      for(int q=0;q<4&&ok;q++){ int i=BX[k][q][0], j=BX[k][q][1];
        if(rect(colL[i],colR[i],rowL[j],rowR[j])) ok=0; }
      c[k]+=ok; }
  }
  for(int k=0;k<4;k++) dist[k][c[k]]++;
}
static int used[MAXN+2];
static void rec(int i){
  while(i<=n && used[i]) i++;
  if(i>n){ process(); return; }
  used[i]=1; p[i]=i; rec(i+1);
  for(int j=i+1;j<=n;j++) if(!used[j]){ used[j]=1; p[i]=j; p[j]=i; rec(i+1); used[j]=0; }
  used[i]=0;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); part=argc>2?atoi(argv[2]):0; nparts=argc>3?atoi(argv[3]):1;
  /* choose partner of 1: j=1 (fixed) .. n ; job index j-1 */
  for(int j=1;j<=n;j++){ if((j-1)%nparts!=part) continue;
    for(int q=0;q<=n+1;q++) used[q]=0;
    used[1]=1; used[j]=1; p[1]=j; p[j]=1; rec(2); }
  for(int k=0;k<4;k++){ printf("%c",'A'+k); for(int m=0;m<n*n;m++) if(dist[k][m]) printf(" %d:%lld",m,dist[k][m]); printf("\n"); }
  return 0;
}
