// Second enumeration program, written separately from generate.cpp and check.cpp.
//
// MODE A  (poly CAP K NMAX): all simple 3-connected planar graphs with max degree <= CAP and cp <= K
//   (n <= NMAX; NMAX=0 means no limit, the search must then stop by itself), and test cc <= 2 cp on each.
// Completeness: let G be simple 3-connected, != K4. Take a subdivision S in G of a simple 3-connected H,
//   H != G. (i) If some subdivided path P=a..b of S has an inner vertex, 3-connectivity gives a path from
//   inside P to S-V(P) avoiding a,b : operation VE or EE below. (ii) Otherwise S=H is a subgraph. If it spans,
//   a missing edge gives VV. If not, an outside vertex v has 3 disjoint paths to H, ends y1,y2,y3: if y1y2 is
//   not an edge of H use VV, else reroute edge y1y2 through v and join v to y3 : VE. So |E(H)| grows, every
//   stage is simple, 3-connected and a topological minor of G, hence planar, max degree <= CAP, cp <= K.
//   VV: join two nonadjacent vertices. VE: subdivide ab, join to y not in {a,b}. EE: subdivide two distinct
//   edges, join the two new vertices. The embedding is unique, so both ends lie on a common face.
// MODE B  (maps M): every connected planar multigraph (loops, parallel edges) with max degree <= 4 and at most
//   M edges, as maps, built one edge at a time; test the literal statement cp<=3 => cc<=2cp by brute force.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <unordered_set>
#include <algorithm>
using namespace std;
typedef unsigned int u32;
const int MD=128, MV=40;
struct Map{ int n,m; signed char org[MD],nx[MD],pv[MD];
  int deg(int v)const{int c=0;for(int d=0;d<2*m;d++)c+=org[d]==v;return c;}
  void insBefore(int nd,int e){int p=pv[e];nx[p]=nd;pv[nd]=p;nx[nd]=e;pv[e]=nd;org[nd]=org[e];}
  // subdivide the edge of dart e (u->w); returns the dart x->w lying on the same face walk as e
  int subdiv(int e){int r=e^1,a=2*m,b=2*m+1,w=org[r];m++;int x=n++;
    if(nx[r]==r){nx[b]=pv[b]=b;}else{nx[b]=nx[r];pv[b]=pv[r];nx[pv[r]]=b;pv[nx[r]]=b;}
    org[b]=w;org[a]=x;org[r]=x;nx[a]=pv[a]=r;nx[r]=pv[r]=a;return a;}
  void addEdge(int c1,int c2){int a=2*m,b=a+1;m++;insBefore(a,c1);insBefore(b,c2);}
  int fnext(int d)const{return nx[d^1];}
};
// canonical code of a map up to orientation-preserving and reversing isomorphism
static string canon(const Map&M){
  int D=2*M.m; int dg[MV]={0},fl[MD]; for(int d=0;d<D;d++)dg[(int)M.org[d]]++;
  bool s[MD]={0}; for(int d=0;d<D;d++)if(!s[d]){int c=0,e=d;do{s[e]=1;c++;e=M.fnext(e);}while(e!=d);do{fl[e]=c;e=M.fnext(e);}while(e!=d);}
  // face on the other side of dart d is the face of d^1
  map<long,int> cnt; vector<long> key(2*D);
  for(int d=0;d<D;d++)for(int o=0;o<2;o++){long a=fl[d],b=fl[d^1];if(o)swap(a,b);
    long k=((dg[(int)M.org[d]]*64L+dg[(int)M.org[d^1]])*256+a)*256+b;key[2*d+o]=k;cnt[k]++;}
  long bk=-1;int bc=1<<30;for(auto&p:cnt)if(p.second<bc){bc=p.second;bk=p.first;}
  string best; char cur[4*MD];
  for(int d=0;d<D;d++)for(int o=0;o<2;o++)if(key[2*d+o]==bk){
    signed char el[MD/2];memset(el,-1,sizeof el);bool vs[MV]={0};int q[MV],qh=0,qt=0,L=0,ne=0;bool less=best.empty(),bad=false;
    q[qt++]=d;vs[(int)M.org[d]]=1;
    while(qh<qt&&!bad){int s0=q[qh++],e=s0;
      auto put=[&](char c){cur[L]=c;if(!less){if(c<best[L])less=true;else if(c>best[L])bad=true;}L++;};
      do{int k=e>>1;if(el[k]<0)el[k]=++ne;put(el[k]);if(bad)break;
        int w=M.org[e^1];if(!vs[w]){vs[w]=1;q[qt++]=e^1;}
        e=o?M.pv[e]:M.nx[e];}while(e!=s0);
      if(!bad)put(0);}
    if(!bad&&less)best.assign(cur,L);
  }
  return best;}
static Map decode(const string&c){Map M;memset(&M,0,sizeof M);M.n=0;M.m=0;bool sn[MD]={0};int first=-1,prev=-1;
  for(char ch:c){if(!ch){M.nx[prev]=first;M.pv[first]=prev;first=prev=-1;M.n++;continue;}
    int k=ch-1;int d=2*k+(sn[k]?1:0);sn[k]=1;M.m=max(M.m,k+1);M.org[d]=M.n;if(first<0)first=d;else{M.nx[prev]=d;M.pv[d]=prev;}prev=d;}
  return M;}
// ---- cp, cc on simple graphs
static u32 A[MV];
static u32 core(u32 S){for(bool ch=true;ch;){ch=false;for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t);if(__builtin_popcount(A[v]&S)<2){S&=~(1u<<v);ch=true;}}}return S;}
static bool pack(u32 S,int k);
static bool cyc(u32 S,int v,int u,u32 P,u32 forb,int k){ // induced path v..u ; close at v
  for(u32 t=A[u]&S&~P&~forb;t;t&=t-1){int w=__builtin_ctz(t);u32 back=A[w]&P&~(1u<<u);
    if(back==0){if(cyc(S,v,w,P|(1u<<w),forb,k))return true;}
    else if(back==(1u<<v)){if(pack(S&~(P|(1u<<w)),k-1))return true;}}
  return false;}
static bool pack(u32 S,int k){ if(k<=0)return true; S=core(S); if(k==1)return S!=0; if(__builtin_popcount(S)<3*k)return false;
  int b=-1,bd=99;for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t);int d=__builtin_popcount(A[v]&S);if(d<bd){bd=d;b=v;}}
  for(u32 t=A[b]&S;t;t&=t-1){int u=__builtin_ctz(t);if(cyc(S,b,u,(1u<<b)|(1u<<u),0,k))return true;}
  return pack(S&~(1u<<b),k);}
static bool fvs(u32 S,int k){ S=core(S); if(!S)return true; if(k<=0)return false;
  // branch on a shortest cycle
  u32 best=0;int bl=99;
  for(u32 t=S;t;t&=t-1){int r=__builtin_ctz(t);int par[MV],dist[MV],q[MV],h=0,e=0;memset(dist,-1,sizeof dist);q[e++]=r;dist[r]=0;par[r]=-1;
    while(h<e){int u=q[h++];for(u32 z=A[u]&S;z;z&=z-1){int w=__builtin_ctz(z);if(dist[w]<0){dist[w]=dist[u]+1;par[w]=u;q[e++]=w;}
      else if(par[u]!=w&&par[w]!=u){int l=dist[u]+dist[w]+1;if(l<bl){u32 P=0;for(int x=u;x>=0;x=par[x])P|=1u<<x;for(int x=w;x>=0;x=par[x])P|=1u<<x;bl=l;best=P;}}}}}
  for(u32 t=best;t;t&=t-1)if(fvs(S&~(t&-t),k-1))return true;
  return false;}
static void load(const Map&M){memset(A,0,sizeof A);for(int d=0;d<2*M.m;d++)A[(int)M.org[d]]|=1u<<M.org[d^1];}

static int poly(int CAP,int K,int NMAX){
  map<int,unordered_set<string>> lev; Map k4;memset(&k4,0,sizeof k4);
  {k4.n=4;k4.m=6;int R[4][3]={{0,2,4},{1,8,6},{3,7,10},{5,11,9}};// e0=01 e1=02 e2=03 e3=12 e4=13 e5=23
   for(int v=0;v<4;v++)for(int i=0;i<3;i++){int a=R[v][i],b=R[v][(i+1)%3];k4.org[a]=v;k4.nx[a]=b;k4.pv[b]=a;}
   int f=0;bool s[12]={0};for(int d=0;d<12;d++)if(!s[d]){f++;int e=d;do{s[e]=1;e=k4.fnext(e);}while(e!=d);}
   if(f!=4){printf("K4 embedding wrong %d\n",f);return 1;}}
  lev[6].insert(canon(k4));
  map<int,map<int,long>> cn; map<pair<int,int>,long> tight; long total=0,viol=0,kids=0; map<int,long> bycp;
  while(!lev.empty()){int m=lev.begin()->first;auto cur=move(lev.begin()->second);lev.erase(lev.begin());
    for(const string&c:cur){Map M=decode(c);if(M.n>30||M.m>60){printf("SIZE LIMIT\n");return 2;}
      load(M);u32 all=(1u<<M.n)-1;int cp=1;while(pack(all,cp+1))cp++;
      total++;cn[cp][M.n]++;bycp[cp]++;int cc=0;while(!fvs(all,cc))cc++;tight[{cp,cc}]++;
      if(cc>2*cp){viol++;printf("VIOLATION n=%d m=%d cp=%d cc=%d edges:",M.n,M.m,cp,cc);for(int e=0;e<M.m;e++)printf(" %d-%d",M.org[2*e],M.org[2*e+1]);puts("");}
      u32 A0[MV];memcpy(A0,A,sizeof A);int dg[MV];for(int v=0;v<M.n;v++)dg[v]=__builtin_popcount(A0[v]);
      bool s[MD]={0};
      auto offer=[&](const Map&N){kids++;if(K<90){load(N);if(pack((1u<<N.n)-1,K+1))return;}lev[N.m].insert(canon(N));};
      for(int d=0;d<2*M.m;d++)if(!s[d]){int F[MD],L=0,e=d;do{s[e]=1;F[L++]=e;e=M.fnext(e);}while(e!=d);
        for(int i=0;i<L;i++)for(int j=i+1;j<L;j++){int u=M.org[F[i]],v=M.org[F[j]];
          if(dg[u]<CAP&&dg[v]<CAP&&!(A0[u]>>v&1)){Map N=M;N.addEdge(F[i],F[j]);offer(N);}
          if(!NMAX||M.n+2<=NMAX){Map N=M;int x=N.subdiv(F[i]),y=N.subdiv(F[j]);N.addEdge(x,y);offer(N);}}
        if(!NMAX||M.n+1<=NMAX)for(int i=0;i<L;i++)for(int j=0;j<L;j++){int y=M.org[F[j]];
          if(y==M.org[F[i]]||y==M.org[F[i]^1]||dg[y]>=CAP)continue;Map N=M;int x=N.subdiv(F[i]);N.addEdge(x,F[j]);offer(N);}}
    }
    printf("edges %d: %zu graphs\n",m,cur.size());fflush(stdout);}
  for(auto&p:cn){printf("cp=%d total %ld; by n:",p.first,bycp[p.first]);for(auto&q:p.second)printf(" %d:%ld",q.first,q.second);puts("");}
  for(auto&p:tight)printf("cp=%d cc=%d: %ld\n",p.first.first,p.first.second,p.second);
  printf("TOTAL %ld graphs, %ld children tried, violations of cc<=2cp: %ld\n",total,kids,viol);return viol?3:0;}

static int packL(const vector<int>&C,size_t i,int used){int b=0;for(;i<C.size();i++)if(!(C[i]&used))b=max(b,1+packL(C,i+1,used|C[i]));return b;}
static int maps(int MM){
  unordered_set<string> cur,nxt;long viol=0,tot=0;map<pair<int,int>,long> t;
  {Map a;memset(&a,0,sizeof a);a.n=2;a.m=1;a.org[1]=1;a.nx[1]=a.pv[1]=1;cur.insert(canon(a));
   Map b;memset(&b,0,sizeof b);b.n=1;b.m=1;b.nx[0]=b.pv[0]=1;cur.insert(canon(b));}
  for(int m=1;m<=MM;m++){nxt.clear();long hyp=0;
    for(const string&c:cur){Map M=decode(c);tot++;int n=M.n,F=1<<n;vector<char> ac(F);vector<int> C;
      for(int S=0;S<F;S++){int p[MV];for(int v=0;v<n;v++)p[v]=v;bool ok=true;
        for(int e=0;e<M.m&&ok;e++){int a=M.org[2*e],b=M.org[2*e+1];if(!(S>>a&1)||!(S>>b&1))continue;while(p[a]!=a)a=p[a];while(p[b]!=b)b=p[b];if(a==b)ok=false;else p[a]=b;}
        ac[S]=ok;if(!ok){bool mn=true;for(int v=0;v<n;v++)if(S>>v&1)if(!ac[S^(1<<v)])mn=false;if(mn)C.push_back(S);}}
      int cp=packL(C,0,0),cc=n;for(int S=0;S<F;S++)if(ac[S])cc=min(cc,n-__builtin_popcount(S));
      t[{cp,cc}]++;if(cp<=3){hyp++;if(cc>2*cp){viol++;printf("VIOLATION m=%d n=%d cp=%d cc=%d\n",m,n,cp,cc);}}
      if(m==MM)continue;int dg[MV]={0};for(int d=0;d<2*M.m;d++)dg[(int)M.org[d]]++;
      for(int d=0;d<2*M.m;d++)if(dg[(int)M.org[d]]<4){Map N=M;int a=2*N.m,b=a+1;N.m++;N.insBefore(a,d);N.org[b]=N.n++;N.nx[b]=N.pv[b]=b;nxt.insert(canon(N));
        for(int e=M.fnext(d);;e=M.fnext(e)){ // e==d gives a loop in the corner of d
          int u=M.org[d],v=M.org[e];if(!(u==v?dg[u]>2:dg[v]>3)){Map Q=M;Q.addEdge(d,e);nxt.insert(canon(Q));}
          if(e==d)break;}}}
    printf("maps with %d edges: %zu, with cp<=3: %ld\n",m,cur.size(),hyp);fflush(stdout);cur.swap(nxt);}
  for(auto&p:t)printf("cp=%d cc=%d: %ld\n",p.first.first,p.first.second,p.second);
  printf("TOTAL %ld maps, violations: %ld\n",tot,viol);return viol?3:0;}
int main(int c,char**v){printf("command:");for(int i=0;i<c;i++)printf(" %s",v[i]);puts("");
  if(c==5&&!strcmp(v[1],"poly"))return poly(atoi(v[2]),atoi(v[3]),atoi(v[4]));
  if(c==3&&!strcmp(v[1],"maps"))return maps(atoi(v[2]));return 9;}
