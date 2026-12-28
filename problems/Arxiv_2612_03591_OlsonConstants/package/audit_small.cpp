// Independent exclusion of short profiles in groups of order at most 192.
// Directions are identified by the larger label. Count representations
// truncated at two. Pin a TRIPLE by walking its automorphism orbit.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {
#ifdef EXTENDED
constexpr int capacity=192;
using Half=unsigned __int128;
struct Bits {
    Half a,b;
    constexpr Bits(Half lo=0,Half hi=0) : a(lo),b(hi) {}
    constexpr bool operator==(const Bits&) const = default;
    Bits operator&(const Bits& y) const {return {a&y.a,b&y.b};}
    Bits operator|(const Bits& y) const {return {a|y.a,b|y.b};}
    Bits& operator|=(const Bits& y) {a|=y.a;b|=y.b;return *this;}
    Bits operator<<(int s) const {
        if(!s) return *this;
        if(s>=128) return {0,a<<(s-128)};
        return {a<<s,(b<<s)|(a>>(128-s))};
    }
    Bits operator>>(int s) const {
        if(!s) return *this;
        if(s>=128) return {b>>(s-128),0};
        return {(a>>s)|(b<<(128-s)),b>>s};
    }
    int count() const {
        return std::popcount(std::uint64_t(a))+std::popcount(std::uint64_t(a>>64))
                +std::popcount(std::uint64_t(b))+std::popcount(std::uint64_t(b>>64));
    }
};
#else
constexpr int capacity=128;
using Bits=unsigned __int128;
#endif
using Lengths = std::uint32_t;
using Triple = std::array<int,3>;

Bits point(int i) {
    assert(0<=i && i<capacity);
    return Bits(1)<<i;
}
int weight(Bits x) {
#ifdef EXTENDED
    return x.count();
#else
    return std::popcount(std::uint64_t(x))+std::popcount(std::uint64_t(x>>64));
#endif
}

struct Permutation {
    struct Term { Bits sources; int distance; };
    std::vector<Term> left, right;
    Bits operator()(Bits a) const {
        Bits t=0;
        for(auto &u:left) t |= (a & u.sources)<<u.distance;
        for(auto &u:right) t |= (a & u.sources)>>u.distance;
        return t;
    }
};

struct Group {
    std::vector<int> radices;
    int n=1;
    std::vector<int> opp, dir, row;
    std::vector<Permutation> translate;
    std::vector<std::vector<int>> sym;

    int plus(int x,int y) const {
        int z=0, position=1;
        for(int a:radices) {
            z+= ((x%a+y%a)%a)*position;
            position*=a;
            x/=a;
            y/=a;
        }
        return z;
    }
    int order(int x) const {
        int y=x, result=1;
        while(y!=0) { y=plus(y,x); ++result; }
        assert(n%result==0);
        return result;
    }
    // Check every group element, including the elements with both signs
    // identified. There is no need to generate the full automorphism group.
    void include(const std::vector<int>& table) {
        auto ordered=table;
        std::sort(ordered.begin(),ordered.end());
        for(int x=0;x<n;++x) {
            assert(ordered[x]==x);
            for(int y=0;y<n;++y)
                assert(table[plus(x,y)]==plus(table[x],table[y]));
        }
        std::vector<int> action;
        for(int d:dir) action.push_back(row[table[d]]);
        sym.push_back(action);
    }
    explicit Group(const std::vector<int>& ds) : radices(ds) {
        for(int a:ds) {
            assert(a>=2 && n<=capacity/a);
            n*=a;
        }
        opp.assign(n,-1);
        for(int x=0;x<n;++x) {
            for(int y=0;y<n;++y)
                if(plus(x,y)==0) {
                    assert(opp[x]==-1);
                    opp[x]=y;
                }
            assert(opp[x]!=-1);
            if(x>0 && x>=opp[x]) dir.push_back(x);
        }
        assert(dir.size()<=128);
        // Decreasing order, then decreasing integer label.
        std::vector<int> ords(n);
        for(int x:dir) ords[x]=order(x);
        std::sort(dir.begin(),dir.end(),[&](int a,int b) {
            if(ords[a]!=ords[b]) return ords[a]>ords[b];
            return a>b;
        });
        row.assign(n,-1);
        for(int i=0;i<int(dir.size());++i) {
            int d=dir[i];
            row[d]=row[opp[d]]=i;
            std::array<Bits,2*capacity-1> parts{};
            for(int t=0;t<n;++t) parts[capacity-1+plus(t,d)-t] |= point(t);
            Permutation p;
            for(int t=0;t<capacity;++t) {
                if(parts[capacity-1+t]!=0) p.left.push_back({parts[capacity-1+t],t});
                if(t && parts[capacity-1-t]!=0) p.right.push_back({parts[capacity-1-t],t});
            }
            for(int t=0;t<n;++t) assert(p(point(t))==point(plus(d,t)));
            translate.push_back(p);
        }
        // All global multiplications by small units, plus well-defined
        // elementary operations between the cyclic coordinates.
        std::vector<int> table(n);
        for(int a=2;a<std::min(n,13);++a) if(std::gcd(n,a)==1) {
            for(int x=0;x<n;++x) {
                int z=0;
                for(int j=0;j<a;++j) z=plus(z,x);
                table[x]=z;
            }
            include(table);
        }
        for(int p=1;int a:radices) {
            for(int q=1;int b:radices) {
                if(p!=q) {
                    for(int x=0;x<n;++x) {
                        int z=(x/q%b)*(a/std::gcd(a,b))%a;
                        table[x]=plus(x,z*p);
                    }
                    include(table);
                }
                q*=b;
            }
            p*=a;
        }
    }
};

int cube_index(const Triple& t) {return (128*t[0]+t[1])*128+t[2];}

struct Orbits {
    const Group& g;
    int width;
    std::vector<int> canonical;
    static Triple sorted(int x,int y,int z) {
        if(y<x) std::swap(x,y);
        if(z<y) std::swap(y,z);
        if(y<x) std::swap(x,y);
        return {x,y,z};
    }
    int least(int x,int y,int z) const {
        return canonical[cube_index(sorted(x,y,z))];
    }
    explicit Orbits(const Group& group) : g(group),width(int(g.dir.size())),
                                           canonical(128*128*128,-1) {
        std::vector<Triple> reached;
        for(int x=0;x<width;++x) for(int y=x+1;y<width;++y)
            for(int z=y+1;z<width;++z) {
                if(least(x,y,z)!=-1) continue;
                int first=cube_index({x,y,z});
                canonical[first]=first;
                reached.clear();
                reached.push_back({x,y,z});
                for(unsigned i=0;i<reached.size();++i) {
                    auto [a,b,c]=reached[i];
                    for(const auto& f:g.sym) {
                        auto t=sorted(f[a],f[b],f[c]);
                        int pos=cube_index(t);
                        if(canonical[pos]!=-1) {
                            assert(canonical[pos]==first);
                            continue;
                        }
                        assert(pos>first);
                        canonical[pos]=first;
                        reached.push_back(t);
                    }
                }
            }
    }
};

struct State {
    Bits one, two; // at least one, at least two
    State add(const Permutation& p) const {
        Bits t=p(one);
        return {one | t,two | p(two) | (one & t)};
    }
};

struct Check {
    struct Next {
        int label;
        Lengths possible;
        State reach;
        int count;
    };
    const Orbits& triples;
    const Group& g;
    int last, width;
    Lengths sizes[21][capacity+1]{};
    std::uint64_t trials=0;
    int total=0;
    int anchors=0;
    std::array<int,21> witness{};
    Bits compatible[128]{};

    Check(const Orbits& t,int target,int sabotage) : triples(t),g(t.g),last(target),width(t.width) {
        assert(last>=1 && last<=20 && sabotage>=0 && sabotage<last);
        int bound[21]={};
        for(int j=1;j<last;++j) bound[j]=j*j/2+int(j!=4 && j!=7);
        bound[last]=g.n;
        if(sabotage) bound[sabotage]=g.n;
        for(int r=1;r<=last;++r)
            for(int j=r;j<=last;++j)
                for(int s=1;s<=g.n && s<=bound[j]-bound[j-r];++s)
                    sizes[r][s] |= 1u<<j;
    }

    bool extend(int r,const State& st,Lengths possible,Bits options) {
        // Any valid completion must retain the same final cardinality
        // at each prefix and at every individual one-term extension.
        int m=weight(options);
        if(r+m<last) possible &= (1u<<(r+m+1))-1;
        if(!possible) return false;
        std::array<Next,128> todo;
        int count=0;
        for(int i=0;i<width;++i) {
            if((options&point(i))==0) continue;
            auto q=st.add(g.translate[i]);
            ++trials;
            if(q.one==q.two) continue;
            int s=weight(q.one);
            auto js=possible & sizes[r+1][s];
            if(!js) continue;
            if(js&(1u<<(r+1))) {
                total=r+1;
                witness[r]=i;
                return true;
            }
            todo[count++]={i,js,q,s};
        }
        if(r+count<std::countr_zero(possible)) return false;
        std::sort(todo.begin(),todo.begin()+count,[](const Next& a,const Next& b) {
            return a.count!=b.count ? a.count<b.count : a.label<b.label;
        });
        Bits earlier=0;
        for(int j=0;j<count;++j) {
            const auto& item=todo[j];
            int i=item.label;
            if(r+1+j>=std::countr_zero(item.possible)
                && extend(r+1,item.reach,item.possible,earlier & compatible[i])) {
                witness[r]=i;
                return true;
            }
            earlier|=point(i);
        }
        return false;
    }

    bool failed() {
        State init{1,0};
        for(int a=0;a<width;++a) {
            State one=init.add(g.translate[a]);
            assert(weight(one.one)==2 && one.two==0);
            if(sizes[1][2]&2) { total=1; witness[0]=a; return true; }
            for(int b=a+1;b<width;++b) {
                State two=one.add(g.translate[b]);
                assert(weight(two.one)==4 && two.two==0);
                if(sizes[2][4]&4) { total=2; witness[0]=a; witness[1]=b; return true; }
                if(last<3) continue;
                for(int c=b+1;c<width;++c) {
                    int head=cube_index({a,b,c});
                    if(triples.least(a,b,c)!=head) continue;
                    State start=two.add(g.translate[c]);
                    ++anchors;
                    if(start.one==start.two) continue;
                    auto js=sizes[3][weight(start.one)];
                    if(!js) continue;
                    if(!(js&8)) {
                        if(3+width-1-c<std::countr_zero(js)) continue;
                        Bits candidates=0;
                        for(int i=c+1;i<width;++i) {
                            if(triples.least(a,b,i)<head || triples.least(a,c,i)<head
                                  || triples.least(b,c,i)<head) continue;
                            candidates|=point(i);
                            compatible[i]=0;
                            for(int j=c+1;j<i;++j) if((candidates & point(j))!=0) {
                                if(triples.least(a,i,j)<head || triples.least(b,i,j)<head
                                      || triples.least(c,i,j)<head) continue;
                                compatible[i]|=point(j);
                                compatible[j]|=point(i);
                            }
                        }
                        if(!extend(3,start,js,candidates)) continue;
                    } else total=3;
                    witness[0]=a;
                    witness[1]=b;
                    witness[2]=c;
                    return true;
                }
            }
        }
        return false;
    }
    void result() {
        bool bad=failed();
        std::cout<<(bad?"found":"pass")<<" "<<anchors<<" "<<trials;
        if(bad) for(int i=0;i<total;++i) std::cout<<" "<<g.dir[witness[i]];
        std::cout<<"\n";
    }
};
}

int main(int argc,char** argv) {
    assert(argc>=2);
    int k=std::stoi(argv[1]);
    std::vector<int> factors;
    for(int j=2;j<argc;++j) factors.push_back(std::stoi(argv[j]));
    Group g(factors);
    Orbits triples(g);
    Check(triples,k,0).result();
    if(k>=2) Check(triples,k-1,0).result();
    if(k>=5) Check(triples,k,3+(g.n%(k-3))).result();
}
