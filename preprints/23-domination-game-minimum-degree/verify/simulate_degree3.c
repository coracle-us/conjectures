/* Checks the stage bounds of the min-degree-3 strategy (7n/13) on random graphs with min degree >= 3 (mixed degrees), exact integers.
   At every Dominator turn: stage = first violated structural condition; Dominator plays a prescribed vertex (EVERY prescribed vertex is checked).
   At Staller's turn every legal move is checked against the stage's Staller bound; one is then chosen (random or minimum gain). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;static u64 rs=0x9E3779B97F4A7C15ULL;static u64 rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*2685821657736338717ULL;}
#define MX 200
int n;int adj[MX][MX],dg[MX];char dom[MX];
static int wd(int v,const char*D){int c=0;for(int i=0;i<dg[v];i++)c+=!D[adj[v][i]];return c;}
/* tables: 0: every blue 4. 1: blue 4 if white degree >=3 or a white neighbour has white degree >=3, else 3. 2: blue 2,3,4,4 for white degree 1,2,3,>=4 */
static int bw(int t,int v,const char*D){int w=wd(v,D);if(!w)return 0;if(t==0)return 4;if(t==2)return w>=3?4:w+1;if(w>=3)return 4;for(int i=0;i<dg[v];i++)if(!D[adj[v][i]]&&wd(adj[v][i],D)>=3)return 4;return 3;}
static int pot(int t,const char*D){int s=0;for(int v=0;v<n;v++)s+=D[v]?bw(t,v,D):7;return s;}
static int legal(int v,const char*D){return !D[v]||wd(v,D)>0;}
static void play(int v,char*D){D[v]=1;for(int i=0;i<dg[v];i++)D[adj[v][i]]=1;}
/* stage s=1..10: table, S-bound, D-bound */
static const int tab[11]={0,0,0,1,2,2,2,2,2,2,2},Sb[11]={0,7,7,7,6,6,8,8,10,13,99},Db[11]={0,19,19,19,20,20,22,18,21,13,99};
static int presc(int s,int v,const char*D){int w=wd(v,D);int W=!D[v];switch(s){case 1:return W&&w>=4;case 2:return !W&&w>=5;case 3:return W&&w==3;case 4:return !W&&w==4;case 5:return W&&w==2;case 6:return !W&&w==3;case 7:return W&&w==1;case 8:return !W&&w==2;case 9:return W;}return 0;}
int main(int c,char**v){printf("command:");for(int i=0;i<c;i++)printf(" %s",v[i]);puts("");int games=atoi(v[1]);long cS[11]={0},cD[11]={0};int mS[11],mD[11];for(int i=0;i<11;i++)mS[i]=mD[i]=1<<30;long viol=0;int worst=-1000000;
 for(int g=0;g<games;g++){n=8+rnd()%(g%5==0?150:30);static char M[MX][MX];memset(M,0,sizeof M);int kind=rnd()%4;
  /* degrees: random graph then raise to >=3; kinds: near 3-regular, with hubs, clustered, product-like */
  memset(dg,0,sizeof dg);
  #define ADD(a,b) do{int A=a,B=b;if(A!=B&&!M[A][B]){M[A][B]=M[B][A]=1;adj[A][dg[A]++]=B;adj[B][dg[B]++]=A;}}while(0)
  if(kind==1)for(int h=0;h<1+n/12;h++)for(int k=0;k<n/3;k++)ADD((int)(rnd()%n),h);
  if(kind==2)for(int i=0;i<n;i++){ADD(i,(i+1)%n);if(i<n/2)ADD(i,i+n/2);};
  if(kind==3)for(int i=0;i+4<n;i+=5)for(int a=0;a<5;a++)for(int b=0;b<a;b++)if(rnd()%5)ADD(i+a,i+b);
  for(int i=0;i<n;i++){int tr=0;while(dg[i]<3){int b=rnd()%n;if(dg[b]>=3&&tr++<60)continue;ADD(i,b);}}
  memset(dom,0,n);int st=1,moves=0;int start=7*n;int mode=rnd()%3;
  int Sstart=g&1;if(Sstart){int x=rnd()%n;int p0=pot(0,dom);play(x,dom);moves++;if(p0-pot(0,dom)<16){viol++;printf("VIOL first S\n");}}
  for(;;){int left=0;for(int i=0;i<n;i++)left+=!dom[i];if(!left)break;
   int s,ex=-1;for(s=1;s<=9;s++){int k=0;for(int i=0;i<n;i++)if(presc(s,i,dom)&&rnd()%(++k)==0)ex=i;if(ex>=0)break;}
   if(s<st){viol++;printf("VIOL stage went back\n");}st=s;int t=tab[s];int p0=pot(t,dom);char D[MX];
   for(int i=0;i<n;i++)if(presc(s,i,dom)){memcpy(D,dom,n);play(i,D);int gn=p0-pot(t,D);cD[s]++;if(gn<mD[s])mD[s]=gn;if(gn<Db[s])viol++;}
   play(ex,dom);moves++;left=0;for(int i=0;i<n;i++)left+=!dom[i];if(!left)break;
   p0=pot(t,dom);int bg=1<<30,bi=-1,k=0;for(int i=0;i<n;i++)if(legal(i,dom)){memcpy(D,dom,n);play(i,D);int gn=p0-pot(t,D);cS[s]++;if(gn<mS[s])mS[s]=gn;if(gn<Sb[s])viol++;
     if(mode==0?gn<bg:(mode==1?rnd()%(++k)==0:gn<bg||(gn==bg&&rnd()%2))){bg=gn;bi=i;}}
   play(bi,dom);moves++;}
  if(13*moves>7*n){viol++;printf("VIOL length n=%d moves=%d\n",n,moves);}if(13*moves-7*n>worst)worst=13*moves-7*n;}
 printf("games %d violations %ld  max(13*moves-7n)=%d\n",games,viol,worst);
 for(int s=1;s<=9;s++)printf("stage %2d: D moves checked %ld min gain %d (bound %d) | S moves checked %ld min gain %d (bound %d) | bound sum %d\n",s,cD[s],cD[s]?mD[s]:-1,Db[s],cS[s],cS[s]?mS[s]:-1,Sb[s],Db[s]+Sb[s]);}
