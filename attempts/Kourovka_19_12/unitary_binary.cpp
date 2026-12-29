// Exact class certificates for PSU_n(2). C++20, one thread.
// GF(4)=GF(2)[w]/(w^2+w+1). Pairs of bits store 1,w coefficients.
// A random product proposes an edge. Final selected products are certified
// directly by primary kernels and (for split classes) intertwiner determinants.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using L=vector<U>;
constexpr int K=12;
using M=array<U,K>; // columns
static int n;
static mt19937 rnd;
static void check(bool b){if(!b)throw runtime_error("certificate check failed");}
constexpr U mask=0x55555555u;
inline U elt(U a,int j){return (a>>(2*j))&3;}
inline U e(int j){return U(1)<<(2*j);}
inline U wmul(U a){U b=(a>>1)&mask;return b^(((a&mask)^b)<<1);}
inline U scale(U a,U s){return s<2?(s?a:0):(s==2?wmul(a):a^wmul(a));}
inline U bar(U a){return a^((a>>1)&mask);}
inline int deg(U p){return p?int(bit_width(p)-1)/2:-1;}
inline int first(U u){return countr_zero(u)/2;}
inline U pm(U a,U b){
    U z=0;
    while(b){int i=first(b);z^=scale(a,elt(b,i))<<(2*i);b&=~(3u<<(2*i));}
    return z;
}
U divrem(U a,U b,U& r){
    U c=0;
    int d=deg(b);check(d>=0 && elt(b,d)==1);
    while(deg(a)>=d){int k=deg(a)-d;U u=elt(a,d+k);c^=u<<(2*k);a^=scale(b,u)<<(2*k);}
    r=a;return c;
}
bool polyDivides(U b,U a){U r;divrem(a,b,r);return r==0;}
U scalarpoly(U p,U s){
    U out=0,v=1;
    for(int j=deg(p);j>=0;--j){out^=scale(elt(p,j),v)<<(2*j);v=scale(v,s);}
    return out;
}
inline U dot(U a,U b){ // conj(a) . b by parity
    U lo=a&mask,hi=(a>>1)&mask, bl=b&mask,bh=(b>>1)&mask;
    return (popcount(((lo^hi)&bl)^(hi&bh))&1) | ((popcount((lo&bh)^(hi&bl))&1)<<1);
}
inline U applyV(const M& A,U v){
    U z=0;
    while(v){
        int j=first(v);
        z^=scale(A[j],elt(v,j));
        v&=~(3u<<(2*j));
    }
    return z;
}
inline M mul(const M& A,const M& B){
    M C{};for(int i=0;i<n;i++)C[i]=applyV(A,B[i]);return C;
}
M adj(const M& A){
    M C{};for(int j=0;j<n;j++)for(int i=0;i<n;i++)C[j]^=bar(elt(A[i],j))<<(2*i);return C;
}
M I{};
U det(const M& A,int d){
    U a=1;M piv{};
    for(int j=0;j<d;j++){
        U v=A[j];
        while(v){int i=first(v);U t=elt(v,i);
            if(!piv[i]){piv[i]=scale(v,bar(t));a=scale(a,t);break;}
            v^=scale(piv[i],t);
        }
        if(!v)return 0;
    }
    return a;
}
int rankM(const M& A,int d){
    int r=0;M piv{};
    for(int j=0;j<d;j++){
        U v=A[j];while(v){int i=first(v);U t=elt(v,i);
            if(!piv[i]){piv[i]=scale(v,bar(t));r++;break;}
            v^=scale(piv[i],t);
        }
    }
    return r;
}
L kernel(const M& A){
    L out; M B{},C{};
    for(int j=0;j<n;j++){
        U u=A[j],v=e(j);
        while(u){
            int i=first(u);U t=elt(u,i);
            if(!B[i]){B[i]=scale(u,bar(t));C[i]=scale(v,bar(t));break;}
            u^=scale(B[i],t);v^=scale(C[i],t);
        }
        if(!u){check(!applyV(A,v));out.push_back(v);}
    }
    return out;
}
M eval(const M& A,U p){
    M C=I;
    for(int j=deg(p)-1;j>=0;j--){
        C=mul(A,C);
        if(U u=elt(p,j))for(int k=0;k<n;k++)C[k]^=u<<(2*k);
    }
    return C;
}
U charpoly(M A){
    for(int j=0;j<n-2;j++){
        const int k=j+1;
        U v=A[j]&~(e(k)-1);if(!v)continue;
        const int p=first(v);
        if(p!=k){
            swap(A[p],A[k]);
            for(int i=0;i<n;i++){
                U u=elt(A[i],p)^elt(A[i],k);
                A[i]^=(u<<(2*p))^(u<<(2*k));
            }
        }
        v=scale(A[j]&~(e(k+1)-1),bar(elt(A[j],k)));
        if(v){
            for(int i=0;i<n;i++)A[i]^=scale(v,elt(A[i],k));
            A[k]^=applyV(A,v);
        }
    }
    U D[K+1]={1};
    for(int j=0;j<n;j++){
        U z=D[j]<<2,w=1;
        for(int i=j;i>=0 && w;i--){
            z^=scale(D[i],scale(w,elt(A[j],i)));
            if(i)w=scale(w,elt(A[i-1],i));
        }
        D[j+1]=z;
    }
    return D[n];
}
bool unitary(const M& A){
    return mul(adj(A),A)==I;
}
M specialBasis(){
    M B{};
    for(int i=0;i<n;i++){
        U v;
        do {
            v=rnd()&(e(n)-1);
            for(int j=0;j<i;j++)v^=scale(B[j],dot(B[j],v));
        }while(!dot(v,v));
        B[i]=v;
    }
    U d=det(B,n);check(d!=0);B[0]=scale(B[0],bar(d));
    check(unitary(B) && det(B,n)==1);
    return B;
}
M orient(M A,U d){ // conjugation by diag(d,1,...)
    for(auto& a:A)a^=elt(a,0)^scale(elt(a,0),d);
    A[0]=scale(A[0],bar(d));
    return A;
}
M rescale(M A,U d){for(auto& v:A)v=scale(v,d);return A;}
M companion(U P){
    M A{};int d=deg(P);
    for(int i=0;i<d-1;i++)A[i]=e(i+1);
    A[d-1]=P^e(d);return A;
}
M unitBlock(U P){
    // Find A-invariant Gram matrix by the transfer construction of UC §6.
    int d=deg(P);
    U Q=1;
    for(U a=1;a<=3;a++)if(!polyDivides(4|a,P)){
        for(int i=0;i<d;i++)Q=pm(Q,4|a);
        break;
    }
    check(deg(Q)==d);
    U beta=scale(P&3,bar(Q&3)); // reciprocal of Q(0)/P(0)
    U c=beta==1?1:bar(beta)^1;
    U Lp=scale(Q^P,bar(c));
    U t[K+1]={};t[0]=beta!=1;
    for(int i=1;i<=d;i++){
        t[i]=elt(Lp,d-i);
        for(int j=1;j<i;j++)t[i]^=scale(elt(P,d-j),t[i-j]);
    }
    M G{},B{},A=companion(P);
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)G[j]^=(j>=i?t[j-i]:bar(t[i-j]))<<(2*i);
    check(adj(G)==G && mul(adj(A),mul(G,A))==G && det(G,d));
    for(int i=0;i<d;i++){
        U u;
        do{
            u=rnd()&(e(d)-1);
            for(int j=0;j<i;j++)u^=scale(B[j],dot(B[j],applyV(G,u)));
        }while(!dot(u,applyV(G,u)));
        B[i]=u;
    }
    M X=mul(mul(adj(B),G),mul(A,B));
    check(mul(B,X)==mul(A,B));
    return X;
}

struct Solver{
    struct Label{
        L chain,blocks; // chain descending, blocks prime powers in canonical order
        vector<pair<U,int>> tests;
        U P=1;bool split=true;
        int id[4]={-1,-1,-1,-1};
    };
    vector<L> polys;
    L primes;
    unordered_map<U,vector<pair<U,int>>> fac;
    vector<Label> labels;
    map<L,int> lookup;
    unordered_map<U,vector<int>> buckets;
    vector<M> reps,invs;
    vector<int> which;
    vector<U> detline;
    uint64_t probes=0, rows=0, primchecks=0,splitChecks=0;
    int splitLabels=0;
    void polynomials(){
        polys.resize(n+1);polys[0]={1};
        for(int d=1;d<=n;d++){
            for(U c=1;c<=3;c++)for(U r=0;r<e(d/2);r++){
                U p=e(d)|c;
                for(int i=1;i<=d/2;i++){
                    U a=elt(r,i-1),b=scale(c,bar(a));
                    if(i+i==d && a!=b){p=0;break;}
                    p|=a<<(2*i);p|=b<<(2*(d-i));
                }
                if(!p)continue;
                for(int i=0;i<=d;i++)check(elt(p,i)==scale(c,bar(elt(p,d-i))));
                polys[d].push_back(p);
                U f=p;
                for(U t:primes){
                    if(2*deg(t)>deg(f))break;
                    int m=0;
                    while(true){U r;U a=divrem(f,t,r);if(r)break;f=a;m++;}
                    if(m)fac[p].push_back({t,m});
                }
                if(f!=1){
                    if(f==p)primes.push_back(f);
                    else check(fac.count(f) && fac[f].size()==1 && fac[f][0].first==f && fac[f][0].second==1);
                    fac[p].push_back({f,1});
                }
                U checkP=1;for(auto [pp,a]:fac[p])while(a-->0)checkP=pm(checkP,pp);
                check(checkP==p);
            }
            sort(polys[d].begin(),polys[d].end());
            check(polys[d].size()==3u*(1u<<(d-1)));
            check(adjacent_find(polys[d].begin(),polys[d].end())==polys[d].end());
        }
    }
    void generate(int rem,U base,L& chain,U determinant){
        for(int d=max(1,deg(base));d<=rem;d++){
            if(d<rem && 2*d>rem)continue;
            for(U z:polys[d-deg(base)]){
                U P=pm(base,z),dd=scale(determinant,elt(P,0));
                if(d==rem && dd!=1) continue;
                chain.push_back(P);
                if(d==rem){
                    Label a; a.chain.assign(chain.rbegin(),chain.rend());
                    for(U p:a.chain){
                        a.P=pm(a.P,p);
                        for(auto [t,m]:fac.at(p)){
                            if(m%3)a.split=false;
                            U v=1;for(int s=0;s<m;s++)v=pm(v,t);
                            a.blocks.push_back(v);
                        }
                    }
                    for(auto [t,m]:fac.at(a.chain[0])){
                        U u=1;
                        for(int j=1;j<=m;j++){
                            u=pm(u,t);
                            int expected=0;
                            for(U p:a.chain)for(auto [v,h]:fac.at(p))if(t==v)expected+=deg(t)*min(h,j);
                            a.tests.emplace_back(u,expected);
                        }
                    }
                    int id=labels.size();
                    check(lookup.emplace(a.chain,id).second);buckets[a.P].push_back(id);
                    splitLabels+=a.split;
                    labels.push_back(std::move(a));
                }else generate(rem-d,P,chain,dd);
                chain.pop_back();
            }
        }
    }
    M blockSum(const Label& L){
        static map<U,M> cache;
        M A{};int k=0;
        for(U p:L.blocks){
            if(!cache.count(p))cache[p]=unitBlock(p);
            const M& B=cache.at(p);
            for(int j=0;j<deg(p);j++)A[k+j]=B[j]<<(2*k);
            k+=deg(p);
        }
        check(k==n && unitary(A) && det(A,n)==1);return A;
    }
    bool certLabel(const M& A,int i){
        const auto& a=labels[i];
        int total=0;
        for(auto [p,r]:a.tests){
            if(n-rankM(eval(A,p),n)!=r)return false;
            ++primchecks;
            auto [t,j]=fac.at(p)[0];
            if(deg(p)+deg(t)>deg(a.chain[0]) || !polyDivides(pm(p,t),a.chain[0]))total+=r;
        }
        return total==n;
    }
    U orientation(const M& A,int i){
        // For split labels all GL centralizer determinants are cubes, hence 1.
        // Build an actual invertible intertwiner from the primary companions.
        if(!labels[i].split)return 1;
        ++splitChecks;
        M X{},C{};int k=0;
        for(U p:labels[i].blocks){
            int d=deg(p);M T=companion(p);
            for(int j=0;j<d;j++)C[k+j]=T[j]<<(2*k);
            bool found=false;
            for(U v:kernel(eval(A,p))){
                for(int j=0;j<d;j++){X[k+j]=v;v=applyV(A,v);}
                if(rankM(X,k+d)==k+d){found=true;break;}
            }
            check(found);k+=d;
        }
        U d=det(X,n);check(k==n && d && mul(A,X)==mul(X,C));
        return d;
    }
    struct Node { int result=-1; U test=0; array<int,K+1> branch{}; };
    vector<Node> nodes;
    unordered_map<U,int> root;
    int tree(const vector<int>& cand){
        int k=int(nodes.size());nodes.emplace_back();
        if(cand.size()==1){nodes[k].result=cand[0];return k;}
        // The proposal classifier only asks kernel tests that distinguish
        // the remaining possibilities. Verification always repeats all tests.
        U chosen=0; map<int,vector<int>> groups;
        for(auto [p,r]:labels[cand[0]].tests){
            if(chosen && deg(p)>=deg(chosen))continue;
            map<int,vector<int>> temp;
            for(int idx:cand){
                int value=0;
                for(auto [s,f]:labels[idx].tests)if(s==p)value=f;
                if(!value){
                    U t=fac.at(p)[0].first;
                    for(auto [s,f]:fac.at(labels[idx].P))if(t==s)value=f*deg(t);
                }
                check(value>0);temp[value].push_back(idx);
            }
            if(temp.size()>1){chosen=p;groups.swap(temp);}
        }
        check(chosen!=0);nodes[k].test=chosen;
        for(auto& [r,g]:groups){int t=tree(g);nodes[k].branch[r]=t;}
        return k;
    }
    int classify(const M& A){
        int t=root.at(charpoly(A));
        while(nodes[t].test){
            t=nodes[t].branch[n-rankM(eval(A,nodes[t].test),n)];check(t>0);
        }
        int i=nodes[t].result;
        return labels[i].id[orientation(A,i)];
    }
    void setup(){
        I={};for(int i=0;i<n;i++)I[i]=e(i);
        polynomials();L chain;generate(n,1,chain,1);
        for(auto& [p,b]:buckets)root.emplace(p,tree(b));
        for(int i=0;i<int(labels.size());i++){
            auto& a=labels[i];
            for(int d=1;d<=(a.split?3:1);d++){
                if(a.id[d]>=0)continue;
                M A=blockSum(a);check(certLabel(A,i) && charpoly(A)==a.P);
                A=orient(A,scale(U(d),bar(orientation(A,i))));
                check(orientation(A,i)==U(d) && unitary(A));
                int idx=reps.size();reps.push_back(A);invs.push_back(adj(A));
                which.push_back(i);detline.push_back(d);
                for(U u=1;u<=(n%3==0?3u:1u);u++){
                    L b;for(U p:a.chain)b.push_back(scalarpoly(p,u));
                    int j=lookup.at(b);M B=rescale(A,u);
                    check(unitary(B) && det(B,n)==1 && certLabel(B,j));
                    int& v=labels[j].id[orientation(B,j)];
                    check(v==idx || v<0);v=idx;
                }
            }
        }
        for(const auto& a:labels)for(int d=1;d<=(a.split?3:1);d++)check(a.id[d]>=0);
        for(int i=0;i<int(reps.size());i++)check(classify(reps[i])==i);
        cout<<"n "<<n<<" SU labels "<<labels.size()<<" split "<<splitLabels<<" PSU classes "<<reps.size()<<flush;
    }
    bool certificate(const M& A,int i){
        // A is a product of special isometries, independently checked in setup and target.
        // Check all prime-power kernels for a declared scalar translate of representative i.
        int j=which[i];
        for(U u=1;u<=(n%3==0?3u:1u);u++){
            M B=rescale(A,u);
            if(certLabel(B,j) && orientation(B,j)==detline[i])return true;
        }
        return false;
    }
    struct Edge{int j,a,t;};
    void target(int c){
        int k=int(reps.size()),done=0,stamp=0;
        vector<vector<Edge>> adjlist(k);
        vector<M> changes,targets;
        vector<int> mt(k,-1),seen(k,0),pending(k);
        vector<Edge> finalEdge(k);
        iota(pending.begin(),pending.end(),0);
        auto augment=[&](auto&& self,int i)->bool{
            for(auto v:adjlist[i])if(seen[v.j]!=stamp && mt[v.j]<0){
                mt[v.j]=i;finalEdge[i]=v;return true;
            }
            for(auto v:adjlist[i])if(seen[v.j]!=stamp){
                seen[v.j]=stamp;
                if(self(self,mt[v.j])){mt[v.j]=i;finalEdge[i]=v;return true;}
            }
            return false;
        };
        vector<int> active=pending;
        for(int batch=0;done<k;batch++){
            check(batch<2000);
            for(int s=0;s<(batch==0?3:2);s++){
                M W=specialBasis(),T=mul(mul(W,reps[c]),adj(W));
                int t=targets.size();targets.push_back(T);changes.push_back(W);
                for(int i:active){
                    int j=classify(mul(invs[i],T)); ++probes;
                    check(0<=j && j<k);
                    adjlist[i].push_back({j,i,t});
                    if(i!=j)adjlist[j].push_back({i,i,t});
                }
            }
            vector<int> rem;
            for(int i:pending){++stamp;if(augment(augment,i))done++;else rem.push_back(i);}
            pending.swap(rem);
            if(done<k){
                // The proposal subgraph is symmetric. A new edge crossing
                // the alternating-path cut has an endpoint in its smaller side.
                vector<char> left(k),right(k);vector<int> step=pending;
                for(int i:step)left[i]=1;
                bool restart=false;
                for(size_t w=0;w<step.size();w++){
                    for(auto ed:adjlist[step[w]])if(!right[ed.j]){
                        right[ed.j]=1;int i=mt[ed.j];
                        if(i<0){restart=true;continue;}
                        if(!left[i]){left[i]=1;step.push_back(i);}
                    }
                }
                active.clear();
                bool smaller=step.size()<=size_t(k)/2;
                for(int i=0;i<k;i++)if(restart || (smaller?left[i]:!right[i]))active.push_back(i);
                check(!active.empty());
            }
        }
        for(int i=0;i<int(changes.size());i++){
            const M& W=changes[i];const M& T=targets[i];
            check(unitary(W) && det(W,n)==1 && mul(T,W)==mul(W,reps[c]));
        }
        vector<int> seenout(k);
        for(int i=0;i<k;i++){
            auto [j,a,t]=finalEdge[i];
            check((a==i || a==j) && !seenout[j]++ && mt[j]==i);
            M B=mul(invs[a],targets[t]);
            check(mul(reps[a],B)==targets[t] && certificate(B,a==i?j:i));
            ++rows;
        }
    }
    void run(){
        rnd.seed(19120500u+n);setup();
        for(int c=0;c<int(reps.size());c++)target(c);
        check(rows==reps.size()*reps.size());
        cout<<" targets "<<reps.size()<<" rows "<<rows<<" probes "<<probes<<" primary checks "<<primchecks<<" split checks "<<splitChecks<<" passed"<<endl;
    }
};

int main(int argc,char**argv){
    int l=argc>1?stoi(argv[1]):4, r=argc>2?stoi(argv[2]):10;
    check(l>=4 && l<=r && r<=K);
    for(n=l;n<=r;n++){Solver test;test.run();}
}

