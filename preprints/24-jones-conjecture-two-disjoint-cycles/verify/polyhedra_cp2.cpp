// Exhaustive generation of 3-connected planar (simple) graphs by number of edges, restricted to cp<=K.
// Tutte: every 3-connected graph other than a wheel arises from a smaller one by adding an edge or splitting a vertex;
// both keep the smaller graph as a minor, so the class cp<=K can be pruned level by level.
// Usage: poly K Emax [timecap_s]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <unordered_set>
#include <map>
#include <algorithm>
#include <ctime>
using namespace std;
typedef unsigned int u32; typedef vector<vector<int>> Rot; // rot[v]= cyclic neighbours (simple graph)
static string code_from(const Rot&r,int v0,int i0,int dir){ int n=r.size(); vector<int> lab(n,-1),start(n,0),order; string s;
  lab[v0]=0; start[v0]=i0; order.push_back(v0);
  for(size_t q=0;q<order.size();q++){ int v=order[q]; int d=r[v].size(); for(int k=0;k<d;k++){ int w=r[v][((start[v]+dir*k)%d+d)%d];
      if(lab[w]<0){ lab[w]=order.size(); order.push_back(w); int j=find(r[w].begin(),r[w].end(),v)-r[w].begin(); start[w]=j; }
      s.push_back((char)(lab[w]+1)); } s.push_back((char)0x7f); }
  return s; }
static string canon(const Rot&r){ string best; int n=r.size(); int md=99; for(auto&x:r) md=min(md,(int)x.size());
  for(int v=0;v<n;v++) if((int)r[v].size()==md) for(int i=0;i<md;i++) for(int dir=-1;dir<=1;dir+=2){ string s=code_from(r,v,i,dir); if(best.empty()||s<best) best=s; }
  return best; }
static Rot decode(const string&s){ Rot r(1); for(char c:s){ if(c==0x7f) r.push_back({}); else r.back().push_back(c-1);} r.pop_back(); return r; }
static Rot dual(const Rot&r){ int n=r.size(); vector<vector<int>> f(n); for(int v=0;v<n;v++) f[v].assign(r[v].size(),-1); Rot d; 
  // face to the left of dart (v,i): next dart from w after position of v
  vector<vector<pair<int,int>>> faces;
  for(int v=0;v<n;v++) for(int i=0;i<(int)r[v].size();i++) if(f[v][i]<0){ int id=faces.size(); faces.push_back({}); int a=v,k=i; while(f[a][k]<0){ f[a][k]=id; faces[id].push_back({a,k}); int w=r[a][k]; int j=find(r[w].begin(),r[w].end(),a)-r[w].begin(); a=w; k=(j+1)%r[w].size(); } }
  for(auto&F:faces){ vector<int> nb; for(auto&p:F){ int w=r[p.first][p.second]; int j=find(r[w].begin(),r[w].end(),p.first)-r[w].begin(); nb.push_back(f[w][j]); } d.push_back(nb);} return d; }
static void addedges(const Rot&r,vector<Rot>&out){ int n=r.size(); vector<vector<char>> seen(n); for(int v=0;v<n;v++) seen[v].assign(r[v].size(),0);
  for(int v=0;v<n;v++) for(int i=0;i<(int)r[v].size();i++) if(!seen[v][i]){ vector<pair<int,int>> F; int a=v,k=i; while(!seen[a][k]){ seen[a][k]=1; F.push_back({a,k}); int w=r[a][k]; int j=find(r[w].begin(),r[w].end(),a)-r[w].begin(); a=w; k=(j+1)%r[w].size(); }
     int L=F.size(); for(int x=0;x<L;x++) for(int y=x+2;y<L;y++){ if(x==0&&y==L-1) continue; int A=F[x].first,B=F[y].first; Rot q=r; 
        // insert B in A's rotation just before position k (corner between previous edge and dart k)
        q[A].insert(q[A].begin()+F[x].second,B); q[B].insert(q[B].begin()+F[y].second,A); out.push_back(q);} } }
static int N; static u32 ad[32];
static u32 peel(u32 m){ bool ch=true; while(ch){ ch=false; for(u32 t=m;t;t&=t-1){ int v=__builtin_ctz(t); if(__builtin_popcount(ad[v]&m)<=1){ m&=~(1u<<v); ch=true; } } } return m; }
static bool cpge(u32 m,int k);
static bool ext(u32 m,int k,int s,int v,u32 path){ // induced path from s to v; try to close
  u32 nb=ad[v]&m&~path; if((ad[v]>>s&1)&&__builtin_popcount(path)>=3){ return cpge(m&~path,k-1); }
  for(;nb;nb&=nb-1){ int w=__builtin_ctz(nb); u32 back=ad[w]&path; if(back & ~((1u<<s)|(1u<<v))) continue; if(ext(m,k,s,w,path|(1u<<w))) return true; }
  return false; }
static bool cpge(u32 m,int k){ if(k<=0) return true; m=peel(m); if(__builtin_popcount(m)<3*k) return false; if(k==1) return m!=0;
  // vertex of least degree
  int b=-1,bd=99; for(u32 t=m;t;t&=t-1){ int v=__builtin_ctz(t); int d=__builtin_popcount(ad[v]&m); if(d<bd){bd=d;b=v;} }
  if(ext(m,k,b,b,1u<<b)) return true; return cpge(m&~(1u<<b),k); }
static bool fvsle(u32 m,int k){ m=peel(m); if(!m) return true; if(k==0) return false; 
  // any FVS hits: edges bound prune
  int e=0,n=0; int bd=0,b=-1; for(u32 t=m;t;t&=t-1){ int v=__builtin_ctz(t); int d=__builtin_popcount(ad[v]&m); e+=d;n++; if(d>bd){bd=d;b=v;} } e/=2; if(e-k*bd> n-k-1+0 && e-k*bd>n-k) return false;
  // shortest-ish cycle branch: BFS cycle
  if(bd==2) { // disjoint cycles
    return fvsle(m&~(1u<<b),k-1);} 
  // branch on b: in or (not in -> branch over a cycle through others): use simple cycle branch
  // find shortest cycle
  u32 bestc=0; int bl=99; for(u32 t=m;t;t&=t-1){ int s=__builtin_ctz(t); int par[32],dist[32]; memset(dist,-1,sizeof dist); int Q[32],h=0,tl=0; Q[tl++]=s; dist[s]=0; par[s]=-1; bool done=false; while(h<tl&&!done){ int v=Q[h++]; for(u32 x=ad[v]&m;x;x&=x-1){ int w=__builtin_ctz(x); if(w==par[v]) continue; if(dist[w]<0){dist[w]=dist[v]+1;par[w]=v;Q[tl++]=w;} else { int L=dist[v]+dist[w]+1; if(L<bl){ u32 c=0; int a=v; while(a>=0){c|=1u<<a;a=par[a];} a=w; while(a>=0){c|=1u<<a;a=par[a];} if(__builtin_popcount(c)==L){bl=L;bestc=c;} } done=true; break; } } } if(bl==3) break; }
  for(u32 t=bestc;t;t&=t-1) if(fvsle(m&~(1u<<__builtin_ctz(t)),k-1)) return true; return false; }
static void load(const Rot&r){ N=r.size(); for(int v=0;v<N;v++){ ad[v]=0; for(int w:r[v]) ad[v]|=1u<<w; } }
int main(int c,char**v){ int K=atoi(v[1]),E=atoi(v[2]); double cap=c>3?atof(v[3]):1e9; int DMAX=c>4?atoi(v[4]):99; printf("command:"); for(int i=0;i<c;i++) printf(" %s",v[i]); puts(""); clock_t t0=clock();
  unordered_set<string> cur,nxt; for(int e=6;e<=E;e++){ if(e%2==0){ int k=e/2; Rot w(k+1); for(int i=0;i<k;i++){ w[k].push_back(i); w[i]={(i+k-1)%k,k,(i+1)%k}; } 
        // orientation: rim vertex i sees prev, hub, next ; hub sees 0..k-1: consistent up to reflection
        Rot w2=w; reverse(w2[k].begin(),w2[k].end()); // choose the planar one by Euler
        if((int)(dual(w).size())+k+1-e==2) cur.insert(canon(w)); else cur.insert(canon(w2)); }
    map<pair<int,int>,long> stat; long d4=0,bad=0,t2=0; map<int,long> byn;
    for(auto&s:cur){ Rot r=decode(s); load(r); int cpv=1; while(cpge((1u<<N)-1,cpv+1)) cpv++; int f=1; while(!fvsle((1u<<N)-1,f)) f++; stat[{cpv,f}]++; byn[N]++; int D=0; for(auto&x:r) D=max(D,(int)x.size()); if(D<=4) d4++; if(f>2*cpv){ bad++; printf("COUNTEREXAMPLE e=%d ",e); for(auto&x:r){ for(int y:x) printf("%d,",y); printf(" "); } puts(""); } }
    printf("e=%d graphs=%zu maxdeg<=4:%ld bad=%ld |",e,cur.size(),d4,bad); for(auto&p:stat) printf(" (cp%d,fvs%d):%ld",p.first.first,p.first.second,p.second); printf(" | n:"); for(auto&p:byn) printf(" %d:%ld",p.first,p.second); printf(" t=%.1fs\n",(clock()-t0)/(double)CLOCKS_PER_SEC); fflush(stdout);
    if((clock()-t0)/(double)CLOCKS_PER_SEC>cap) break;
    nxt.clear(); for(auto&s:cur){ Rot r=decode(s); vector<Rot> o; addedges(r,o); vector<Rot> o2; addedges(dual(r),o2); for(auto&q:o2) o.push_back(dual(q)); for(auto&q:o){ if(q.size()>30) continue; string cs=canon(q); if(nxt.count(cs)) continue; load(q); if(K<90&&cpge((1u<<N)-1,K+1)) continue; nxt.insert(cs);} }
    cur.swap(nxt); }
}
