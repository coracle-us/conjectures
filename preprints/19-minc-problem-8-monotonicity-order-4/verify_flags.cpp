// Exact order-four flag calculation. Compile with: c++ -std=c++20 -O3 verify_flags.cpp
// Integer magnitudes are bounded in the article. Checks stay active under -DNDEBUG.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <numeric>
#include <vector>

namespace {
using Int = long long;
static_assert(std::numeric_limits<Int>::digits >= 63);
static_assert(std::numeric_limits<int>::digits >= 31);
using Perm = std::array<int,4>;
using Matrix = std::array<Int,16>;
using Quad = std::array<int,4>;
using Flag = std::array<int,10>;
constexpr int full = 65535, id = 33825, num_quads = 715;
using Table = std::array<Int,num_quads>;
void require(bool ok, const char *msg) {
    if (!ok) {
        std::fprintf(stderr,"FAIL: %s\n",msg);
        std::exit(EXIT_FAILURE);
    }
}

// Expand the permanent of X+z*ones by the column pair taken in rows 0,1.
// For each pair, p,q are the constant terms and u,v the linear terms.
Int defect(const Matrix &x, Int w) {
    Int total = 0;
    for (int i=0; i<4; ++i) for (int j=i+1; j<4; ++j) {
        int k=0;
        while (k==i || k==j) ++k;
        int l=6-i-j-k;
        Int p=x[i]*x[4+j]+x[j]*x[4+i];
        Int q=x[8+k]*x[12+l]+x[8+l]*x[12+k];
        Int u=x[i]+x[j]+x[4+i]+x[4+j];
        Int v=x[8+k]+x[8+l]+x[12+k]+x[12+l];
        total+=16*p*q-w*(p*v+q*u);
    }
    return total;
}
struct Face {
    Matrix sum{};
    int weight=0;
    bool zero=false;
    std::vector<int> covers;
    Int paths=0;
};
std::array<Face,full+1> face;
std::vector<int> masks;
struct Action {
    Perm p;
    bool transpose;
    int operator()(int x) const {
        int y=0;
        for (int i=0; i<4; ++i) for (int j=0; j<4; ++j)
            if (x & (1<<(4*i+j))) {
                int a=p[transpose?j:i], b=p[transpose?i:j];
                y |= 1<<(4*a+b);
            }
        return y;
    }
};
std::vector<Action> stabilizer;
void make_faces() {
    std::vector<Perm> perms;
    Perm s{0,1,2,3};
    do {
        perms.push_back(s);
        for (bool t : {false,true}) stabilizer.push_back({s,t});
    } while (std::next_permutation(s.begin(),s.end()));
    require(perms.size()==24 && stabilizer.size()==48,"permutation count");
    int midpoints=0;
    for (int m=1; m<=full; ++m) {
        Face &f=face[m];
        int covered=0;
        for (const Perm &p : perms) {
            int bits=0;
            for (int i=0; i<4; ++i) bits |= 1<<(4*i+p[i]);
            if ((bits&m)!=bits) continue;
            covered |= bits;
            ++f.weight;
            for (int i=0; i<4; ++i) ++f.sum[4*i+p[i]];
        }
        if (covered!=m) continue;
        masks.push_back(m);
        // Two disjoint permutations with only two supported matchings
        // necessarily differ by a 4-cycle. Two 2-cycles would allow four.
        bool mid=(f.weight==2 && std::popcount(unsigned(m))==8);
        if (mid) ++midpoints;
        f.zero=mid || m==full;
        Int d=defect(f.sum,f.weight);
        require(f.zero ? d==0 : d>0,"classification of an original ray");
    }
    require(masks.size()==7443 && midpoints==72,"face and midpoint totals");
    // Strict inclusion implies strictly larger integer mask. In increasing
    // order, discard each superset that contains an earlier retained one.
    face[full].paths=1;
    Int paths=0;
    for (auto it=masks.rbegin(); it!=masks.rend(); ++it) {
        int m=*it;
        Face &f=face[m];
        for (int y : masks) if (m!=y && (m&y)==m) {
            bool skip=false;
            for (int z : f.covers) if ((z&y)==z) { skip=true; break; }
            if (!skip) {
                f.covers.push_back(y);
                require(0<face[y].paths && face[y].paths<=37656576,"suffix count");
                f.paths+=face[y].paths;
            }
        }
        require(0<f.paths && f.paths<=37656576,"flag count");
        if (f.weight==1) paths+=f.paths;
    }
    require(paths==37656576 && face[id].paths==1569024,"total flags");
    std::printf("admissible masks %zu, four-cycle midpoints %d\n",masks.size(),midpoints);
    std::printf("flags %lld, starting at identity %lld\n",paths,face[id].paths);
}

// A mixed finite difference gives 4! times the symmetric polarization.
// Repeated arguments occupy distinct slots.
Int polar(const Flag &flag, const Quad &q) {
    Int answer=0;
    for (unsigned bits=1; bits<16; ++bits) {
        Matrix x{};
        Int w=0;
        for (int a=0; a<4; ++a) if ((bits>>a)&1U) {
            const Face &f=face[flag[q[a]]];
            w+=f.weight;
            for (int h=0; h<16; ++h) x[h]+=f.sum[h];
        }
        answer+=(std::popcount(bits)%2 ? -1 : 1)*defect(x,w);
    }
    return answer;
}

std::vector<Quad> quads;
int index_of[10000];
int code(const Quad &q) { return q[0]*1000+q[1]*100+q[2]*10+q[3]; }
struct Add { int dest,source,scale; };
std::vector<Add> updates[10][10];
void prepare() {
    for (int a=0; a<10; ++a) for (int b=a; b<10; ++b)
    for (int c=b; c<10; ++c) for (int d=c; d<10; ++d) {
        Quad q{a,b,c,d};
        index_of[code(q)]=int(quads.size());
        quads.push_back(q);
    }
    require(quads.size()==num_quads,"quadruple count");
    // Replace ray i by i+j. The full binomial expansion reads only the parent.
    for (int i=0; i<10; ++i) for (int j=0; j<10; ++j) if (i!=j) {
        for (int a=0; a<num_quads; ++a) {
            Quad q=quads[a];
            int m=int(std::count(q.begin(),q.end(),i));
            int binom=1;
            for (int r=1; r<=m; ++r) {
                binom=binom*(m+1-r)/r;
                *std::find(q.begin(),q.end(),i)=j;
                std::sort(q.begin(),q.end());
                updates[i][j].push_back({a,index_of[code(q)],binom});
            }
        }
    }
}

Int reps=0, orbit_sum=0, two=0;
std::array<Int,6> leaves{},splits{};
Int least_mixed=std::numeric_limits<Int>::max();
void certify(const Table &c, int depth, unsigned zero) {
    // zero records the unchanged original zero rays. A replaced ray loses
    // this designation. The diagonal test below verifies that it is positive.
    auto low=std::min_element(c.begin(),c.end());
    if (*low>=0) {
        ++leaves[depth];
        for (int i=0; i<10; ++i) {
            bool expected=(zero>>i)&1U;
            require((c[index_of[1111*i]]==0)==expected,"unexpected diagonal");
            if (!expected) continue;
            for (int j=i+1; j<10; ++j) if ((zero>>j)&1U) {
                Int mixed=c[index_of[code({i,i,j,j})]];
                require(mixed>0,"two zero rays without a positive mixed term");
                least_mixed=std::min(least_mixed,mixed);
            }
        }
        int z=std::popcount(zero);
        require(z==1 || z==2,"number of zero rays");
        if (z==2) ++two;
        return;
    }
    require(depth<5,"depth limit");
    ++splits[depth];
    Quad q=quads[low-c.begin()];
    int a=q.front();
    auto other=std::find_if(q.begin(),q.end(),[a](int b){return b!=a;});
    require(other!=q.end(),"negative diagonal");
    int b=*other;
    for (int i : {a,b}) {
        int j=a+b-i;
        Table child=c;
        for (auto [d,s,m] : updates[i][j]) child[d]+=m*c[s];
        certify(child,depth+1,zero & ~(1U<<i));
    }
}
void visit(Flag &flag, int depth, int m, const std::vector<Action> &group) {
    require(depth<10 && !group.empty(),"flag length or stabilizer");
    flag[depth]=m;
    if (m==full) {
        require(depth==9 && group.size()==1,"terminal stabilizer or flag length");
        ++reps;
        orbit_sum+=Int(stabilizer.size()/group.size());
        unsigned zero=0;
        for (int i=0; i<10; ++i) if (face[flag[i]].zero) zero|=1U<<i;
        Table c;
        for (int t=0; t<num_quads; ++t) c[t]=polar(flag,quads[t]);
        certify(c,0,zero);
        return;
    }
    for (int y : face[m].covers) {
        bool canonical=true;
        std::vector<Action> subgroup;
        for (const auto &g : group) {
            int z=g(y);
            if (z<y) { canonical=false; break; }
            if (z==y) subgroup.push_back(g);
        }
        if (canonical) visit(flag,depth+1,y,subgroup);
    }
}
} // namespace
int main() {
    make_faces();
    prepare();
    Flag flag{};
    visit(flag,0,id,stabilizer);
    require(reps==32688 && orbit_sum==face[id].paths,"orbit count");
    std::printf("representatives %lld, covered identity flags %lld\n",reps,orbit_sum);
    std::printf("depth  splits  leaves\n");
    for (int d=0; d<=5; ++d) std::printf("%5d %7lld %7lld\n",d,splits[d],leaves[d]);
    require(splits==std::array<Int,6>{6744,3264,1512,624,168,0},"split counts");
    require(leaves==std::array<Int,6>{25944,10224,5016,2400,1080,336},"leaf counts");
    require(two==8808 && least_mixed==4608,"equality diagnostics");
    std::printf("leaves %lld, two zeros %lld, minimum mixed %lld\n",
                std::accumulate(leaves.begin(),leaves.end(),0LL),two,least_mixed);
    std::puts("Exact flag verification passed");
}
