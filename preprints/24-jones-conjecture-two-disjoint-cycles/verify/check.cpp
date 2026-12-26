// Independent checker for a list of graphs L (one plane rotation system per line: "v:a,b,c;..." ).
// Written separately from generate.cpp: own canonical form, own face tracing, own packing and feedback-vertex tests.
// Checks: (a) K4 is in L; (b) every graph in L is simple, planar as drawn (Euler), degrees 3..D; (c) each has an explicit
// feedback vertex set of size <= 2K, found and then verified by union-find; (d) for every member and every Barnette-Grunbaum
// step that keeps max degree <= D, the result is in L or has K+1 explicit disjoint cycles (each verified edge by edge).
// Usage: check K D file [r m]   (test only graphs number i with i mod m = r; run all r to cover the list)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <set>
#include <unordered_set>
#include <algorithm>
#include <numeric>
#include <iostream>
#include <fstream>
using namespace std; typedef uint64_t M; typedef vector<vector<int>> G;
static void die(const char*s){ printf("FAIL: %s\n",s); exit(1); }
// canonical form: maximum over all (dart, mirror) starts at a vertex of maximum degree of the BFS code written as numbers
static string form(const G&g){ int n=g.size(); size_t D=0; for(auto&x:g) D=max(D,x.size()); string best; for(int mir=0;mir<2;mir++){ G h=g; if(mir) for(auto&x:h) reverse(x.begin(),x.end());
   vector<vector<int>> back(n); for(int a=0;a<n;a++) for(int b:h[a]) for(size_t j=0;j<h[b].size();j++) if(h[b][j]==a) back[a].push_back(j);
   vector<int> num(n),from(n),ord(n); string s; for(int v=0;v<n;v++) if(h[v].size()==D) for(size_t i=0;i<D;i++){ fill(num.begin(),num.end(),-1); int c=0; num[v]=0; from[v]=i; ord[c++]=v; s.clear(); int cmp=0; // cmp: 0 equal so far, 1 larger
     auto put=[&](char ch){ if(!cmp&&s.size()<best.size()){ if(ch<best[s.size()]) return false; if(ch>best[s.size()]) cmp=1; } s+=ch; return true; }; bool alive=true;
     for(int q=0;q<c&&alive;q++){ int a=ord[q]; size_t d=h[a].size(); alive=put('A'+d); for(size_t k=0;k<d&&alive;k++){ size_t j=(from[a]+k)%d; int b=h[a][j]; if(num[b]<0){ num[b]=c; ord[c++]=b; from[b]=back[a][j]; } alive=put('0'+num[b]); } }
     if(alive&&s>best) best=s; } } return best; }
struct Dart{int v,w;};
static int nextCW(const G&g,int at,int came){ for(size_t j=0;j<g[at].size();j++) if(g[at][j]==came) return g[at][(j+1)%g[at].size()]; die("rotation"); return 0; }
static vector<vector<int>> faces(const G&g){ set<pair<int,int>> done; vector<vector<int>> F; for(int v=0;v<(int)g.size();v++) for(int w:g[v]) if(!done.count({v,w})){ vector<int> f; int a=v,b=w; while(done.insert({a,b}).second){ f.push_back(a); int c=nextCW(g,b,a); a=b; b=c; } F.push_back(f);} return F; }
static vector<M> adj(const G&g){ vector<M> a(g.size(),0); for(size_t v=0;v<g.size();v++) for(int w:g[v]) a[v]|=(M)1<<w; return a; }
static bool acyclic(const G&g,M out){ vector<int> p(g.size()); iota(p.begin(),p.end(),0); auto f=[&](int x){while(p[x]!=x) x=p[x]=p[p[x]]; return x;}; for(int v=0;v<(int)g.size();v++) if(!(out>>v&1)) for(int w:g[v]) if(w>v&&!(out>>w&1)){ int a=f(v),b=f(w); if(a==b) return false; p[a]=b; } return true; }
static bool findfvs(const G&g,const vector<M>&a,M out,int k,int from,M&res){ // choose vertices; prune by edge count: a forest on m vertices has <= m-1 edges
  if(acyclic(g,out)){res=out;return true;} if(k==0) return false; int n=g.size(),e=0,m=0; vector<int> d; for(int v=0;v<n;v++) if(!(out>>v&1)){ int x=__builtin_popcountll(a[v]&~out); e+=x; m++; if(v>=from) d.push_back(x);} e/=2; sort(d.rbegin(),d.rend()); int gain=0; for(int i=0;i<k&&i<(int)d.size();i++) gain+=d[i]; if(e-gain>m-k-1&&m>k) return false;
  for(int v=from;v<n;v++) if(!(out>>v&1)) if(findfvs(g,a,out|(M)1<<v,k-1,v+1,res)) return true; return false; }
static bool isCycle(const vector<M>&a,M c){ if(__builtin_popcountll(c)<3) return false; for(M t=c;t;t&=t-1) if(__builtin_popcountll(a[__builtin_ctzll(t)]&c)!=2) return false; M r=c&-c,o=0; while(r!=o){o=r; for(M t=r;t;t&=t-1) r|=a[__builtin_ctzll(t)]&c;} return r==c; } // induced cycle
static bool pick(const vector<M>&L,size_t i,M used,int k,vector<M>&sol){ if(k==0) return true; for(;i<L.size();i++) if(!(L[i]&used)){ sol.push_back(L[i]); if(pick(L,i+1,used|L[i],k-1,sol)) return true; sol.pop_back(); } return false; }
static void induced(const vector<M>&a,int s,int v,M path,M forb,vector<M>&L){ // induced cycles whose least vertex is s
  for(M t=a[v]&~path&~forb;t;t&=t-1){ int w=__builtin_ctzll(t); if(w<s) continue; M back=a[w]&path; if(__builtin_popcountll(path)>=2&&(back>>s&1)){ if(back==(((M)1<<s)|((M)1<<v))) L.push_back(path|(M)1<<w); continue; } if(back!=((M)1<<v)) continue; induced(a,s,w,path|(M)1<<w,forb,L); } }
static bool packing(const G&g,int k){ auto a=adj(g); vector<M> L,sol; for(auto&f:faces(g)){ M c=0; for(int v:f) c|=(M)1<<v; if(isCycle(a,c)) L.push_back(c);} auto cmp=[](M x,M y){return __builtin_popcountll(x)<__builtin_popcountll(y);}; sort(L.begin(),L.end(),cmp); bool ok=pick(L,0,0,k,sol);
  if(!ok){ L.clear(); sol.clear(); for(int s=0;s<(int)g.size();s++) induced(a,s,s,(M)1<<s,0,L); sort(L.begin(),L.end(),cmp); ok=pick(L,0,0,k,sol); }
  if(!ok) return false; M u=0; for(M c:sol){ if((u&c)||!isCycle(a,c)) die("bad packing certificate"); u|=c; } if((int)sol.size()!=k) die("size"); return true; }
static G build(const G&g,const vector<int>&f,int p,int q,int D,bool&ok){ // p,q index points on the face walk f: even = corner f[p/2], odd = edge f[p/2]f[p/2+1]
  ok=false; int L=f.size(); G h=g; auto corner=[&](int i,int lab){ int v=f[i],pr=f[(i+L-1)%L]; for(size_t j=0;j<h[v].size();j++) if(h[v][j]==pr){ h[v].insert(h[v].begin()+j+1,lab); return; } die("corner"); };
  int lab[2],pt[2]={p,q}; int next=g.size(); for(int t=0;t<2;t++) lab[t]=(pt[t]&1)?next++:f[pt[t]/2];
  if(lab[0]==lab[1]) return h; // corners first, while the neighbours still have their old names
  for(int t=0;t<2;t++) if(!(pt[t]&1)){ if((int)g[lab[t]].size()>=D) return h; corner(pt[t]/2,1000+t); }
  for(int t=0;t<2;t++) if(pt[t]&1){ int A=f[pt[t]/2],B=f[(pt[t]/2+1)%L]; for(int&x:h[A]) if(x==B){x=lab[t];break;} for(int&x:h[B]) if(x==A){x=lab[t];break;} h.push_back({A,1000+t,B}); }
  for(auto&r:h) for(int&x:r) if(x>=1000) x=lab[1-(x-1000)];
  for(size_t v=0;v<h.size();v++){ set<int> s(h[v].begin(),h[v].end()); if(s.size()!=h[v].size()||s.count(v)) return h; } ok=true; return h; }
int main(int c,char**v){ printf("command:"); for(int i=0;i<c;i++) printf(" %s",v[i]); puts(""); int K=atoi(v[1]),D=atoi(v[2]); int R=c>5?atoi(v[4]):0,Mo=c>5?atoi(v[5]):1; ifstream in(v[3]); string s; unordered_set<string> have; vector<G> all; while(getline(in,s)){ G g; size_t i=0; while(i<s.size()){ g.push_back({}); while(s[i]!=';'){ int x=0; while(isdigit(s[i])) x=10*x+s[i++]-'0'; g.back().push_back(x); if(s[i]==',') i++; } i++; } if(!have.insert(form(g)).second) die("duplicate"); all.push_back(g); }
  printf("read %zu graphs\n",all.size()); G k4={{1,2,3},{0,3,2},{0,1,3},{0,2,1}}; if(!have.count(form(k4))) die("K4 missing");
  long steps=0,inside=0,packed=0; unordered_set<string> okout; size_t cnt=0; vector<long> hist(20,0); for(size_t gi=0;gi<all.size();gi++){ if((int)(gi%Mo)!=R) continue; auto&g=all[gi]; int e=0; for(size_t x=0;x<g.size();x++){ if(g[x].size()<3||(int)g[x].size()>D) die("degree"); set<int> t(g[x].begin(),g[x].end()); if(t.size()!=g[x].size()||t.count(x)) die("simple"); for(int w:g[x]) if(!count(g[w].begin(),g[w].end(),(int)x)) die("symmetric"); e+=g[x].size(); } e/=2; auto F=faces(g); if((int)g.size()-e+(int)F.size()!=2) die("Euler");
    auto a=adj(g); int k=0; M res=0; for(k=1;k<=2*K;k++) if(findfvs(g,a,0,k,0,res)) break; if(k>2*K) die("no feedback vertex set of size 2K"); if(!acyclic(g,res)) die("fvs"); hist[k]++;
    for(auto&f:F) for(int p=0;p<2*(int)f.size();p++) for(int q=p+1;q<2*(int)f.size();q++){ bool ok; G h=build(g,f,p,q,D,ok); if(!ok) continue; steps++; string t=form(h); if(have.count(t)){inside++;continue;} if(okout.count(t)) {packed++;continue;} if(!packing(h,K+1)){ die("child neither listed nor with K+1 disjoint cycles"); } okout.insert(t); packed++; }
    if(++cnt%100000==0){ printf("done %zu\n",cnt); fflush(stdout);} }
  printf("steps checked %ld: listed %ld, with %d disjoint cycles %ld (distinct %zu)\n",steps,inside,K+1,packed,okout.size()); printf("feedback vertex numbers:"); for(int i=0;i<20;i++) if(hist[i]) printf(" %d:%ld",i,hist[i]); puts("\nALL CHECKS PASSED"); }
