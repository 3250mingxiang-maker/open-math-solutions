// Verify all targets in GL_n(2) = PSL_n(2) via rational canonical forms.
// A sample only supplies candidate edges. The final checker uses the matrix
// products and kernel dimensions at prime powers, without the edge classifier.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;
static void check(bool v){ if(!v) throw runtime_error("verification failed"); }
int deg(int p){return int(bit_width(unsigned(p)))-1;}
int pm(int x,int y){
    int a=0;
    for(;y;y&=y-1) a^=x<<countr_zero(unsigned(y));
    return a;
}
int remp(int x,int y){
    check(y!=0);
    while(x>=y || deg(x)>=deg(y)) x^=y<<(deg(x)-deg(y));
    return x;
}
int pgcd(int x,int y){while(y){int r=remp(x,y); x=y; y=r;}return x;}

template<int n> struct Test {
    using M=array<uint16_t,n>; // columns
    using Label=vector<int>;   // invariant factors, in decreasing order
    static constexpr int Q=1<<n;
    M I{};
    mt19937 random{191204u+unsigned(n)};
    vector<Label> labels;
    vector<M> reps,invs;
    vector<int> primes;
    vector<vector<pair<int,int>>> signatures;
    vector<vector<int>> bucket=vector<vector<int>>(2*Q);
    long long probes=0,rows=0,tests=0;
    static int applyV(const M& A,unsigned x){
        unsigned y=0;
        for(;x;x&=x-1) y^=A[countr_zero(x)];
        return int(y);
    }
    static M mul(const M& A,const M& B){
        M C;
        for(int i=0;i<n;i++)C[i]=applyV(A,B[i]);
        return C;
    }
    static int nullity(M A){
        int a=0;
        M piv{};
        for(unsigned u:A){
            while(u){
                int k=countr_zero(u);
                if(!piv[k]){piv[k]=u;a++;break;}
                u^=piv[k];
            }
        }
        return n-a;
    }
    static M inverse(const M& A){
        M B{},C{};
        for(int i=0;i<n;i++){
            unsigned u=A[i],v=1<<i;
            while(u){
                int k=countr_zero(u);
                if(!B[k]){B[k]=u;C[k]=v;break;}
                u^=B[k]; v^=C[k];
            }
            check(u!=0);
        }
        for(int i=n-1;i>=0;i--)
            for(int j=0;j<i;j++)if(B[j]>>i&1){B[j]^=B[i];C[j]^=C[i];}
        return C;
    }
    static M randomBasis(mt19937& gen){
        M A{};
        do{for(auto& x:A)x=gen()&(Q-1);}while(nullity(A));
        return A;
    }
    static int charpoly(M A){
        // Upper Hessenberg reduction by conjugation, then leading minors.
        for(int j=0;j<n-2;j++){
            unsigned v=A[j]&~((2u<<j)-1);
            if(!v)continue;
            int p=countr_zero(v),k=j+1;
            if(k!=p){
                swap(A[p],A[k]);
                for(auto& u:A)if(((u>>p)^(u>>k))&1)u^=(1<<p)|(1<<k);
            }
            v=A[j]&~((2u<<k)-1);
            if(v){
                for(auto& u:A)if((u>>k)&1)u^=v;
                A[k]^=applyV(A,v);
            }
        }
        int D[n+1]={1};
        for(int j=0;j<n;j++){
            D[j+1]=D[j]<<1;
            for(int i=j;i>=0;--i){
                if(A[j]>>i&1)D[j+1]^=D[i];
                if(!i || !(A[i-1]>>i&1))break;
            }
        }
        return D[n];
    }
    M eval(const M& A,int p)const{
        M C=I;
        for(int j=deg(p)-1;j>=0;j--){
            C=mul(A,C);
            if(p>>j&1)for(int i=0;i<n;i++)C[i]^=I[i];
        }
        return C;
    }
    M companion(const Label& X)const{
        M A{};
        int t=0;
        for(int p:X){
            int d=deg(p);
            for(int j=0;j+1<d;j++)A[t+j]=1<<(t+j+1);
            A[t+d-1]=(p^(1<<d))<<t;
            t+=d;
        }
        check(t==n);
        return A;
    }
    void generate(int room,int base,Label& L){
        // Build from the smallest factor by multiplying by every monic
        // quotient with nonzero constant, including the quotient 1.
        for(int d=max(1,deg(base)); d<=room; ++d){
            if(d<room && 2*d>room)continue;
            int h=d-deg(base);
            for(int a=(1<<h)|1;a<(2<<h);a+=2){
                int p=pm(a,base);
                L.push_back(p);
                if(d==room)labels.emplace_back(L.rbegin(),L.rend());
                else generate(room-d,p,L);
                L.pop_back();
            }
        }
    }
    // A separate recursive enumeration with a direct divisibility test.
    void direct(int room,int top,Label& L,vector<Label>& out){
        if(!room){out.push_back(L);return;}
        for(int p=3;p<(2<<min(room,top?deg(top):room));p+=2){
            if(top && remp(top,p))continue;
            L.push_back(p); direct(room-deg(p),p,L,out); L.pop_back();
        }
    }
    bool cert(const M& A,int i){
        // Full elementary-divisor test. For each irreducible p in the
        // requested type, test nullities up through its greatest exponent.
        // The last nullities together already exhaust all n dimensions.
        int total=0;
        for(int p:primes)if(!remp(labels[i][0],p)){
            int last=0;
            for(int a=p;deg(a)<=deg(labels[i][0]) && !remp(labels[i][0],a);a=pm(a,p)){
                int wanted=0;
                for(int f:labels[i])wanted+=deg(pgcd(a,f));
                last=nullity(eval(A,a)); ++tests;
                if(last!=wanted)return false;
            }
            total+=last;
        }
        return total==n;
    }
    int classify(const M& A)const{
        auto& b=bucket[charpoly(A)];
        check(!b.empty());
        if(b.size()==1)return b[0];
        // All candidates in a bucket use the same list of test powers.
        for(int i:b){
            bool ok=true;
            for(auto [p,r]:signatures[i])if(nullity(eval(A,p))!=r){ok=false;break;}
            if(ok)return i;
        }
        throw runtime_error("no label");
    }
    void setup(){
        for(int i=0;i<n;i++)I[i]=1<<i;
        for(int p=3;p<2*Q;p+=2){
            bool ok=true;
            for(int d=3;2*deg(d)<=deg(p);d+=2)if(!remp(p,d)){ok=false;break;}
            if(ok)primes.push_back(p);
        }
        Label L;
        generate(n,1,L); sort(labels.begin(),labels.end());
        vector<Label> out;direct(n,0,L,out);
        check(labels==out && adjacent_find(labels.begin(),labels.end())==labels.end());
        int k=labels.size();
        signatures.resize(k);
        for(int i=0;i<k;i++){
            auto A=companion(labels[i]);
            reps.push_back(A);invs.push_back(inverse(A));
            check(mul(A,invs.back())==I && cert(A,i));
            int p=1;
            for(int d:labels[i])p=pm(p,d);
            check(charpoly(A)==p);
            bucket[p].push_back(i);
        }
        for(int f=Q+1;f<2*Q;f+=2)if(bucket[f].size()>1){
            for(int p:primes)if(!remp(f,p)){
                for(int a=p;deg(a)<=n && !remp(f,a);a=pm(a,p)){
                    if(deg(a)==n)break;
                    for(int i:bucket[f]){
                        int r=0;
                        for(int b:labels[i])r+=deg(pgcd(a,b));
                        signatures[i].push_back({a,r});
                    }
                }
            }
        }
        for(int i=0;i<k;i++)check(classify(reps[i])==i);
    }
    struct Edge{int v,base,w;};
    void target(int c){
        int k=labels.size();
        vector<vector<Edge>> graph(k);
        vector<M> conjugators,conjugates;
        vector<int> match(k,-1),seen(k);
        vector<Edge> assignment(k);
        int stamp=0,done=0;
        auto augment=[&](auto&& self,int i)->bool{
            for(auto e:graph[i])if(seen[e.v]!=stamp && match[e.v]<0){
                match[e.v]=i;assignment[i]=e;return true;
            }
            for(auto e:graph[i])if(seen[e.v]!=stamp){
                seen[e.v]=stamp;
                if(self(self,match[e.v])){match[e.v]=i;assignment[i]=e;return true;}
            }
            return false;
        };
        vector<int> missing(k);iota(missing.begin(),missing.end(),0);
        for(int batch=0;done<k;batch++){
            check(batch<100);
            for(int t=0;t<4;t++){
                int w=conjugators.size();
                M P=randomBasis(random);
                M C=mul(mul(P,reps[c]),inverse(P));
                conjugators.push_back(P);conjugates.push_back(C);
                for(int i=0;i<k;i++){
                    int j=classify(mul(invs[i],C)); ++probes;
                    graph[i].push_back({j,i,w});
                    if(i!=j)graph[j].push_back({i,i,w});
                }
            }
            vector<int> more;
            for(int i:missing){
                ++stamp;
                if(augment(augment,i))++done;
                else more.push_back(i);
            }
            missing.swap(more);
        }
        vector<int> used(k);
        for(int i=0;i<k;i++){
            auto [j,a,w]=assignment[i];
            check(!used[j]++ && match[j]==i);
            check(a==i || a==j);
            M P=conjugators[w],C=conjugates[w];
            check(!nullity(P) && mul(C,P)==mul(P,reps[c]));
            M B=mul(invs[a],C);
            check(mul(reps[a],B)==C && cert(B,a==i?j:i));
            // A reversed edge also works because BA is conjugate to AB.
            ++rows;
        }
    }
    void run(){
        setup();
        for(int c=0;c<int(labels.size());c++)target(c);
        check(rows==int64_t(labels.size())*labels.size());
        cout<<"n "<<n<<" classes/targets "<<labels.size()<<" rows "<<rows
            <<" probes "<<probes<<" kernel checks "<<tests<<" passed"<<endl;
    }
};
int main(){
    Test<4>().run(); Test<5>().run(); Test<6>().run();
    Test<7>().run(); Test<8>().run(); Test<9>().run(); Test<10>().run();
}
