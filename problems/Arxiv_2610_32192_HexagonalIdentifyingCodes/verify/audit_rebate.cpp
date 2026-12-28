// Alternate checker for the Round 3 active inequalities.
// Shared with the principal checker: the 54-site score, the geometry files
// and the readers in diamond.cpp. No shared payment or ring minimization code.
// No trusted hint. Run after export_quotes 0 and export_quotes 1.
#define LIFT_LIBRARY
#include "diamond.cpp"
#include <unordered_set>
#include <tuple>
#include <limits>

namespace audit {
constexpr I t=481604, goal=6*t, unreachable=1LL<<55, forbid=100000000000LL;
constexpr int primary=2993, ntypes=4227;
using Key=array<U,4>;
using Index=unsigned;
using Vec=array<I,32>;
using Matrix=array<Vec,32>;
using Boundary=pair<U,U>;
using Hints=unordered_map<U,I>;
struct Label{U word;int f,b;I grant;};
struct Link{U word;int f,b;I lb;};
struct Channel{
    vector<Label> labels;
    vector<Link> exterior;
    Index possible[32]{};
    map<Boundary,Hints> hints;
    map<Boundary,Matrix> matrices;
    map<array<U,3>,I> receipts;
};
Channel channels[6];
map<Key,I> prices2;
unordered_set<U> primaryProjection[6];
U center;
I base;
long long accepted=0,tested=0,obligations=0,branches=0,priced=0,dynamic=0,closed=0,contacts2=0;
I floorFound=unreachable;
int extraHigh=0;
I grant(int e){return e>=T?e-t:0;}
bool mainface(U v){auto it=idx.find(v);return it!=idx.end()&&it->second<primary;}
U embed(U w,int d){return _pdep_u64(_pext_u64(w,M[d]),M[(d+3)%6]);}
U leftmask(int d){return M[(d+4)%6]&~M[(d+3)%6];}
U rightmask(int d){return M[(d+2)%6]&~M[(d+3)%6];}
int left(U v,int d){return int(_pext_u64(v,leftmask(d)));}
int right(U v,int d){return int(_pext_u64(v,rightmask(d)));}
bool permitted(U w){for(U r:rows)if(!(w&r))return false;return true;}
pair<Key,int> normalize(Key a){
    auto [x,y,l,r]=a;
    auto op=[](int g,U x,U y,U l,U r)->Key{return
        {transform(x,g),transform(y,g),transform(l,g),transform(r,g)};};
    Key f=min(a,op(9,x,y,r,l)), b=min(op(3,y,x,r,l),op(6,y,x,l,r));
    return {min(f,b),int(f<b)-int(b<f)};
}
void setup(){
    readData();readCenters("core6750000_1.txt");assert(C.size()==primary);
    for(auto& a:C)assert(a.e<T);
    readCenters("rebate_extra.in");assert(C.size()==ntypes);
    for(auto& a:C){assert(permitted(a.word));extraHigh+=a.e>=T;}
    for(auto [w,j]:idx)if(j<primary)
        for(int i=0;i<6;i++)primaryProjection[i].insert(embed(w,(i+3)%6));
    ifstream f("rebate.in");I B,z;int n;
    f>>B>>z>>n;
    assert(f&&B==goal&&z==t&&n==82286);
    for(int i=0;i<n;i++){
        Key a;I p;for(U&v:a)f>>v;f>>p;
        auto [k,sig]=normalize(a);
        assert(f&&sig&&abs(p)<100000000);
        auto [it,ok]=prices2.emplace(k,p*sig);
        assert(it->second==p*sig);
    }
    cout<<"orbits "<<C.size()<<" high "<<extraHigh<<" canonical prices "<<prices2.size()<<endl;
}
int cached(U v){
    static U key[1<<22];static int value[1<<22];
    U k=(v*11995408973635179863ULL)>>42;
    assert(v);
    if(key[k]!=v){key[k]=v;value[k]=cost(v);assert(value[k]<INF);}
    return value[k];
}
// A claimed lower bound b on h(y)+q(y,x) means, with r=b-h(y)>0,
// that the funds cover r times the number of recipients. Each step
// therefore contributes a scalar. Reject any path with a primary if
// the low payer would be giving a positive amount to a special center.
// Use only five free overlap bits and visit the ring clockwise.
void certify(U w,int h,U l,U r,I b){
    assert(h>=0&&h<6&&w<=FULL&&w&&permitted(w)&&!idx.count(w));
    assert(0<=b&&b<=1000000000&&(!l||idx.count(l))&&(!r||idx.count(r)));
    assert((center&M[(h+3)%6])==embed(w,h));
    ++tested;
    int e=cached(w);I ask=b-grant(e);
    if(ask<=0)return;
    ++obligations;
    bool low=e<T,preferred=mainface(center);
    Vec prev;prev.fill(unreachable);
    prev[left(center,h)]=(low?6*(e-t):0)+grant(C[idx.at(center)].e)-ask;
    for(int i=1;i<=5;i++){
        int d=(h+6-i)%6;
        Vec next;next.fill(unreachable);
        bool flank=i==1||i==5;
        U name=i==1?r:(i==5?l:0);
        U middle=embed(w,d),occupied=M[(d+3)%6],incoming=rightmask(d);
        auto use=[&](U v,int a){
            auto it=idx.find(v);bool act=it!=idx.end();
            if(flank&&(act?v:0)!=name)return;
            int k=left(v,d);
            bool pr=act&&it->second<primary;
            I sub=(!low?act:preferred?pr:act)?ask:0;
            if(low&&!preferred&&pr)sub=forbid;
            if(prev[a]-sub>=next[k])return; // every incoming grant is nonnegative
            I g=grant(act?C[it->second].e:cached(v));
            next[k]=min(next[k],prev[a]-sub+g);
        };
        if(name){
            int a=right(name,d);
            if((name&occupied)==middle&&prev[a]!=unreachable)use(name,a);
        }else{
            U free=FULL&~(occupied|incoming);assert(popcount(free)==7);
            U need[156];int nr=0;
            for(U u:rows)if(!(middle&u))need[nr++]=u;
            for(unsigned a=0;a<32;a++)if(prev[a]!=unreachable){
                U pinned=middle|_pdep_u64(a,incoming);
                for(unsigned m=0;m<128;m++){
                    U v=pinned|_pdep_u64(m,free);
                    bool ok=true;
                    for(int j=nr-1;j>=0;j--)if(!(need[j]&v)){ok=false;break;}
                    if(ok)use(v,a);
                }
            }
        }
        prev=next;
    }
    assert(prev[right(center,h)]>=0);
}
void options(int d){
    Channel& s=channels[d];
    s.labels.push_back({0,-1,-1,0});
    U fixed=embed(center,d),rest=FULL&~M[(d+3)%6];
    assert(popcount(rest)==12);
    // Traverse subsets of the actual mask in descending order.
    U v=rest;
    do{
        U w=v|fixed;
        if(permitted(w)){
            ++contacts2;
            int e=cached(w),a=left(w,d),b=right(w,d);
            I value=grant(e);
            if(idx.count(w))s.labels.push_back({w,a,b,value});
            else{
                if(e<T&&mainface(center)){
                    int count=0;
                    for(int j=0;j<6;j++)count+=int(primaryProjection[j].count(w&M[j]));
                    assert(count);
                    value=(6LL*e+T-7*t)/min(count,5);
                }
                s.exterior.push_back({w,a,b,value});
                s.possible[b]|=1u<<a;
            }
        }
        v=(v-1)&rest;
    }while(v!=rest);
}
const Label* selected[6];
Boundary ends(int j){return {selected[(j+5)%6]->word,selected[(j+1)%6]->word};}
const Matrix& weights(int j){
    Channel& c=channels[j];Boundary k=ends(j);
    if(!c.hints.count(k))k={FULL,FULL};
    auto [pos,added]=c.matrices.try_emplace(k);
    auto& A=pos->second;
    if(added){
        for(auto& row:A)row.fill(unreachable);
        const auto& q=c.hints[k];
        for(auto u:c.exterior){
            auto it=q.find(u.word);I v=it==q.end()?u.lb:max(u.lb,it->second);
            A[u.b][u.f]=min(A[u.b][u.f],v);
        }
    }
    return A;
}
I payment(int j){
    auto [l,r]=ends(j);U m=selected[j]->word;
    auto& c=channels[j];auto [p,add]=c.receipts.try_emplace({l,m,r},0);
    if(add){
        int g=(6-j)%6;
        auto [k,sig]=normalize({transform(center,g),transform(m,g),transform(l,g),transform(r,g)});
        auto it=prices2.find(k);if(it!=prices2.end())p->second=sig*it->second;
    }
    return p->second;
}
// No gap decomposition or adaptive refinement. With a fixed tuple of
// active labels (including zeros) the individual transition costs are
// fixed. Compute a minimum diagonal entry of their min-plus product.
I cycle(int start,int n,int a,int target){
    Vec dp;dp.fill(unreachable);dp[a]=0;
    for(int i=0;i<n;i++){
        int d=(start+6-i)%6;
        auto l=selected[d];
        Vec nw;nw.fill(unreachable);
        if(l->word)nw[l->f]=dp[l->b];
        else{
            const Matrix& W=weights(d);
            for(int b=0;b<32;b++)if(dp[b]!=unreachable)
                for(Index m=channels[d].possible[b];m;m&=m-1){
                    int f=countr_zero(m);
                    nw[f]=min(nw[f],dp[b]+W[b][f]);
                }
        }
        dp=nw;
    }
    return dp[target];
}
void test(){
    ++branches;
    I v=base;int anchor=-1;
    for(int j=0;j<6;j++)if(selected[j]->word){
        v+=selected[j]->grant+payment(j);anchor=j;
    }
    if(v>=goal){++priced;return;}
    ++dynamic;
    I b=unreachable;
    if(anchor<0){
        for(int k=0;k<32;k++)b=min(b,cycle(5,6,k,k));
    }else b=cycle((anchor+5)%6,5,selected[anchor]->f,selected[anchor]->b);
    if(b==unreachable)return;
    ++closed;
    if(v+b<goal){
        cerr<<"failed "<<center<<" "<<v<<" + "<<b<<endl;
        for(int j=0;j<6;j++)cerr<<selected[j]->word<<" ";
        cerr<<endl;exit(2);
    }
    floorFound=min(floorFound,v+b);
}
void dfs(int d,Index reachable){
    if(!reachable)return;
    if(d<0){test();return;}
    const auto& s=channels[d];
    for(const auto& l:s.labels){
        selected[d]=&l;
        if(l.word){
            if(reachable>>l.b&1)dfs(d-1,1u<<l.f);
        }else{
            Index out=0;
            for(Index a=reachable;a;a&=a-1)out|=s.possible[countr_zero(a)];
            dfs(d-1,out);
        }
    }
}
void auditOne(int j,istream& source){
    int id,n;source>>id>>center>>n;
    assert(source&&id==j&&center==C[j].word&&n>=0);
    for(auto& c:channels)c=Channel{};
    base=6*(C[j].e-grant(C[j].e));
    for(int k=0;k<n;k++){
        U w,l,r;int h;I b;source>>w>>h>>l>>r>>b;assert(source);
        certify(w,h,l,r,b);
        auto& x=channels[(h+3)%6].hints[{l,r}][w];
        x=max(x,b);
    }
    for(int d=0;d<6;d++)options(d);
    dfs(5,~Index(0));
    ++accepted;
    if(accepted%250==0)cout<<"checked "<<accepted<<" quotes "<<tested<<" paths "<<dynamic<<endl;
}
}
int main(int argc,char**argv){
    using namespace audit;
    assert(argc==1||argc==2);
    setup();
    for(int parity=0;parity<2;parity++){
        if(argc==2&&stoi(argv[1])!=parity)continue;
        ifstream in("quotes"+to_string(parity)+".txt");assert(in);
        for(int i=parity;i<ntypes;i+=2)auditOne(i,in);
        in>>ws;assert(in.eof());
    }
    assert(accepted==(argc==1?ntypes:(ntypes+1-stoi(argv[1]))/2));
    assert(floorFound>=goal);
    cout<<"centers "<<accepted<<" contacts "<<contacts2<<" quotes "<<tested<<" positive demands "<<obligations<<endl;
    cout<<"label tuples "<<branches<<" immediate "<<priced<<" cyclic tests "<<dynamic<<" closed among tested "<<closed<<endl;
    cout<<"PASS alternative recurrence minimum among tested closed paths "<<floorFound<<" target "<<goal<<endl;
}

