// Deterministic class-product certificates, no group software needed.
// Matrices are represented by packed *columns*.  All comparisons are exact.
#include <array>
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <random>
#include <numeric>
using namespace std;
using u16=uint16_t;
using u32=uint32_t;
using u64=uint64_t;
void check(bool ok) { if(!ok) throw runtime_error("verification failed"); }
constexpr int ipow(int a,int b){ int x=1; while(b--) x*=a; return x; }

template<int n, int q> struct Field {
    static constexpr int V=ipow(q,n);
    using Mat=array<u16,n>;
    using Vec=array<int,n>;
    using Action=array<u16,V>;
    static constexpr int plus(int a,int b){
        if constexpr(q==4 || q==2) return a^b;
        else if constexpr(q==9) return (a%3+b%3)%3+3*((a/3+b/3)%3);
        else return (a+b)%q;
    }
    static constexpr int mul(int a,int b){
        if constexpr(q==4){
            int t=((b&1)?a:0)^((b&2)?2*a:0);
            return (t&4)?(t^7):t; // X^2+X+1
        } else if constexpr(q==9){
            // i^2=-1, a+bi stored as a+3b
            return (a%3*(b%3)+2*(a/3)*(b/3))%3+3*((a%3*(b/3)+(a/3)*(b%3))%3);
        } else return (a*b)%q;
    }
    static constexpr int neg(int a){ return (q==4||q==2)?a:(q==9?plus(a,a):(q-a)%q); }
    static constexpr int bar(int a){ return q==9?mul(mul(a,a),a):mul(a,a); }
    int herm(int v,int w) const{
        int z=0; for(int i=0;i<n;i++)z=plus(z,mul(coords[v][i],bar(coords[w][i])));
        return z;
    }
    array<Vec,V> coords;
    vector<Action> add;
    array<Action,q> scale;
    Mat I{};
    Field():add(V){
        for(int j=0;j<n;++j) I[j]=ipow(q,j);
        for(int v=0;v<V;++v){
            for(int j=0;j<n;++j) coords[v][j]=v/I[j]%q;
            for(int a=0;a<q;++a){
                int s=0; for(int j=0;j<n;++j)s+=I[j]*mul(a,coords[v][j]);
                scale[a][v]=s;
            }
        }
        for(int v=0;v<V;++v)for(int w=0;w<V;++w){
            int s=0; for(int j=0;j<n;++j)s+=I[j]*plus(coords[v][j],coords[w][j]);
            add[v][w]=s;
        }
    }
    int applyV(const Mat& A,int v) const{
        int out=0;
        for(int j=0;j<n;++j) if(int a=coords[v][j]) out=add[out][scale[a][A[j]]];
        return out;
    }
    Mat product(const Mat& A,const Mat& B) const{
        Mat out;
        for(int j=0;j<n;++j) out[j]=applyV(A,B[j]);
        return out;
    }
    Action action(const Mat& A) const{
        Action T;
        for(int i=0;i<V;++i)T[i]=applyV(A,i);
        return T;
    }
    static Mat left(const Action& T,const Mat& M){
        Mat out; for(int j=0;j<n;++j)out[j]=T[M[j]];
        return out;
    }
    Mat transpose(const Mat& A) const{
        Mat out{};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++) out[i]+=coords[A[j]][i]*I[j];
        return out;
    }
    int alternating(int v,int w) const{
        int b=0;
        for(int i=0;i<n;i+=2){
            b=plus(b,mul(coords[v][i],coords[w][i+1]));
            b=plus(b,neg(mul(coords[v][i+1],coords[w][i])));
        }
        return b;
    }
    // Multiplication on trace zero Zorn matrices for G2(3).
    // Store the two diagonal entries and the six off-diagonal entries.
    array<int,8> zorn(int v,int w) const{
        static_assert(n==7 && q==3);
        auto a=coords[v],b=coords[w];
        array<int,8> s{};
        s[0]=s[7]=a[0]*b[0];
        for(int i=0;i<3;++i){
            int j=(i+1)%3,h=(i+2)%3;
            s[0]+=a[1+i]*b[4+i]; s[7]+=a[4+i]*b[1+i];
            s[1+i]=a[0]*b[1+i]-b[0]*a[1+i]-a[4+j]*b[4+h]+a[4+h]*b[4+j];
            s[4+i]=b[0]*a[4+i]-a[0]*b[4+i]+a[1+j]*b[1+h]-a[1+h]*b[1+j];
        }
        for(auto &x:s)x=(x+60)%3;
        return s;
    }
    void verifyG2(const Mat& A)const{
        static_assert(n==7 && q==3);
        for(int i=0;i<7;++i)for(int j=0;j<7;++j){
            auto s=zorn(I[i],I[j]),t=zorn(A[i],A[j]);
            int sc=mul(2,plus(s[0],s[7])),tr=mul(2,plus(s[0],neg(s[7])));
            int v=tr; for(int k=1;k<7;k++)v+=I[k]*s[k];
            auto y=coords[applyV(A,v)];
            check(t[0]==plus(sc,y[0]) && t[7]==plus(sc,neg(y[0])));
            for(int k=1;k<7;k++)check(t[k]==y[k]);
        }
    }
};

template<int n,int q, char family> struct Group:Field<n,q>{
    using F=Field<n,q>;
    using M=typename F::Mat;
    using Act=typename F::Action;
    using F::V; using F::I; using F::add; using F::scale; using F::coords;
    using F::mul; using F::neg; using F::plus; using F::left; using F::product;
    using F::transpose; using F::action; using F::alternating;
    vector<pair<M,M>> base, gens;
    vector<Act> L,RT;
    vector<M> el;
    vector<u32> table;
    vector<u16> cls;
    vector<u32> path;
    vector<vector<u32>> orb;
    static constexpr bool sp=family=='C', sl=family=='A', su=family=='U';
    static constexpr bool modsign=(q%2==1&&(sp || (sl&&n%2==0&&q==3)));
    static_assert(!sl || (q==2 || q==3));
    static constexpr u64 expected(){
        u64 a=1,b=1;
        if constexpr(sp){
            for(int i=1;i<=n/2;i++){b*=q*q; a*=b-1;}
            for(int i=0;i<n*n/4;i++) a*=q;
            return a/gcd(2,q-1);
        }else if constexpr(sl){
            for(int i=1;i<=n;i++){b*=q; if(i>1)a*=b-1;}
            for(int i=0;i<n*(n-1)/2;i++)a*=q;
            return a/gcd(n,q-1);
        }else if constexpr(su){
            constexpr int t=q==9?3:2;
            for(int i=1;i<=n;i++){b*=t;if(i>1) a*=(i%2?b+1:b-1);}
            for(int i=0;i<n*(n-1)/2;i++)a*=t;
            return a/gcd(n,t+1);
        }else return (u64)ipow(q,6)*(ipow(q,6)-1)*(q*q-1);
    }
    M norm(M A)const{
        if constexpr(su){
            static_assert((q==9&&n==4)||(q==4&&n==5));
            if constexpr(q==9){
                int m=1;
                for(int z:{2,3,6})if(scale[z][A[0]]<scale[m][A[0]])m=z;
                if(m!=1)for(auto &x:A)x=scale[m][x];
            }
            return A;
        }
        if constexpr(modsign) if(A[0]>scale[q-1][A[0]]) for(auto &x:A)x=scale[q-1][x];
        return A;
    }
    void gen(){
        if constexpr(sp){
            for(int v=1;v<V;v++){
                M a=I,b=I;
                for(int j=0;j<n;++j){
                    int c=alternating(I[j],v);
                    a[j]=add[I[j]][scale[c][v]];b[j]=add[I[j]][scale[neg(c)][v]];
                }
                for(int j=0;j<n;++j)for(int k=0;k<n;++k)
                    check(alternating(a[j],a[k])==alternating(I[j],I[k]));
                base.push_back({a,b});
            }
        }else if constexpr(sl){
            for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(j!=k){
                M a=I,b=I;a[j]=add[I[j]][I[k]]; b[j]=add[I[j]][scale[neg(1)][I[k]]];
                base.push_back({a,b});
            }
        }else if constexpr(su){
            constexpr int c=q==9?3:1;
            check(plus(c,F::bar(c))==0);
            for(int v=1;v<V;v++)if(!this->herm(v,v)){
                M a=I,b=I;
                for(int j=0;j<n;++j){
                    int w=mul(c,this->herm(I[j],v));
                    a[j]=add[I[j]][scale[w][v]];
                    b[j]=add[I[j]][scale[neg(w)][v]];
                }
                for(int j=0;j<n;++j)for(int k=0;k<n;++k)
                    check(this->herm(a[j],a[k])==(j==k));
                base.push_back({a,b});
            }
        }else{
            static_assert(n==7&&q==3);
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
                M a=I,b=I;
                a[1+j]+=I[1+i]; a[4+i]+=2*I[4+j];
                b[1+j]+=2*I[1+i]; b[4+i]+=I[4+j];
                base.push_back({a,b});
            }
            M a=I; a[0]+=2*I[1]; a[4]+=2*I[0]+2*I[1]; a[2]+=I[6];a[3]+=2*I[5];
            base.push_back({a,product(a,a)});
            M b=I; b[0]=2;for(int i=0;i<3;i++){b[i+1]=2*I[4+i]; b[i+4]=2*I[1+i];}
            base.push_back({b,b});
            for(auto &g:base)this->verifyG2(g.first);
        }
        for(auto &g:base)check(product(g.first,g.second)==I);
        mt19937 r(1912);
        for(int j=0;j<3;j++){
            M a=I,b=I;
            for(int k=0;k<45+j;k++){
                auto &g=base[r()%base.size()];
                a=product(g.first,a);b=product(b,g.second);
            }
            check(product(a,b)==I);
            gens.push_back({a,b}); L.push_back(action(a)); RT.push_back(action(transpose(b)));
        }
    }
    u32 lookup(const M& a,bool insert=false){
        u64 h=0x9e3779b97f4a7c15ULL;
        for(u16 x:a) h=(h^x)*0x94d049bb133111ebULL;
        h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;h^=h>>28;
        size_t mask=table.size()-1,pos=h&mask;
        while(table[pos]!=0){
            u32 id=table[pos]-1;
            if(el[id]==a)return id;
            pos=(pos+1)&mask;
        }
        check(insert && el.size()<expected());
        el.push_back(a);table[pos]=u32(el.size());return table[pos]-1;
    }
    void enumerate(){
        gen();
        size_t z=1;while(z<expected()*3/2)z*=2;
        table.resize(z);el.reserve(expected());lookup(I,true);
        for(u32 i=0;i<el.size();i++)for(auto &T:L)lookup(norm(left(T,el[i])),true);
        check(el.size()==expected());
        cls.assign(el.size(),65535);
        path.assign(el.size(),0);
        for(u32 i=0;i<el.size();i++)if(cls[i]==65535){
            check(orb.size()<65535);u16 k=u16(orb.size());
            orb.push_back({i}); auto& Q=orb.back(); cls[i]=k;
            for(size_t j=0;j<Q.size();j++){
                const auto &x=el[Q[j]];
                for(size_t g=0;g<L.size();g++){
                    M y=norm(transpose(left(RT[g],transpose(left(L[g],x)))));
                    u32 l=lookup(y);
                    if(cls[l]==65535){
                        Q.push_back(l);cls[l]=k;
                        path[l]=4*Q[j]+u32(g)+1;
                    }
                    check(cls[l]==k);
                }
            }
            check(el.size()%Q.size()==0);
        }
    }
    M conjugator(u32 z)const{
        M h=I;
        const auto target=el[z];
        while(path[z]){
            const u32 step=path[z]-1;
            h=product(h,gens[step%4].first);
            z=step/4;
        }
        check(el[z]==el[orb[cls[z]][0]]);
        check(norm(product(h,el[z]))==norm(product(target,h)));
        return h;
    }

    void run(const string& name,ostream& out){
        cout<<name<<" expected "<<expected()<<endl;
        enumerate();
        int K=(int)orb.size();
        cout<<"  classes "<<K<<endl;
        out<<name<<' '<<el.size()<<' '<<K<<"\n";
        for(auto &O:orb){out<<O.size();for(auto x:el[O.front()])out<<' '<<x;out<<"\n";}
        // A deterministic permutation of each class affects proposal order only.
        mt19937 picks(20261229);
        for(auto &O:orb)for(size_t j=O.size()-1;j>1;--j)swap(O[j],O[1+picks()%j]);
        u64 probes=0;int max_rounds=0;
        for(int c=0;c<K;c++){
            M b=el[orb[c][0]];
            Act l=action(b);
            vector<vector<int>> a(K,vector<int>(K,-1));
            // The identity output requires the inverse of this exact target.
            M inv=I;
            for(u32 e=0;;e++){
                check(e<el.size());
                M z=norm(left(l,inv));
                if(z==I)break;
                inv=z;
            }
            u32 ii=lookup(inv);
            a[cls[ii]][0]=ii;
            vector<int> m(K,-1);
            vector<int> seen(K);
            auto dfs=[&](auto&& self,int i,int st)->bool{
                for(int j=0;j<K;j++)if(a[i][j]>=0&&seen[j]!=st){
                    seen[j]=st;
                    if(m[j]<0||self(self,m[j],st)){m[j]=i;return true;}
                }
                return false;
            };
            size_t prev=0,lim=8;int rounds=0;
            while(true){
                ++rounds;
                for(int i=0;i<K;i++)for(size_t z=prev;z<min(lim,orb[i].size());z++){
                    u32 ix=orb[i][z];u32 iy=lookup(norm(left(l,el[ix])));
                    a[i][cls[iy]]=ix; probes++;
                }
                fill(m.begin(),m.end(),-1); fill(seen.begin(),seen.end(),-1);
                int ok=0;for(int i=0;i<K;i++)ok+=dfs(dfs,i,i);
                if(ok==K)break;
                check(lim<el.size());
                prev=lim;lim*=2;
            }
            max_rounds=max(max_rounds,rounds);
            auto test=m;sort(test.begin(),test.end());
            out<<"target "<<c<<"\n";
            for(int j=0;j<K;j++){
                check(test[j]==j);
                int i=m[j];int ix=a[i][j];
                check(ix>=0 && cls[ix]==i);
                u32 iy=lookup(norm(product(el[ix],b)));
                check(cls[iy]==j);
                check(cls[lookup(norm(product(b,el[ix])))]==j);
                out<<i;
                for(auto x:el[ix])out<<' '<<x;
                for(auto x:conjugator(ix))out<<' '<<x;
                for(auto x:conjugator(iy))out<<' '<<x;
                out<<"\n";
            }
        }
        out.flush();check(out.good());
        cout<<"  verified "<<K*K<<" rows, "<<probes<<" proposed products, longest search "
            <<max_rounds<<" rounds"<<endl;
    }
};
int main(int argc,char** argv){
    check(argc==2);
    ofstream out(argv[1]);check(out.good());
    Group<4,3,'C'>().run("PSp4(3)",out);
    Group<4,4,'C'>().run("PSp4(4)",out);
    Group<6,2,'C'>().run("Sp6(2)",out);
    Group<4,5,'C'>().run("PSp4(5)",out);
    Group<7,3,'G'>().run("G2(3)",out);
    Group<4,3,'A'>().run("PSL4(3)",out);
    Group<5,2,'A'>().run("PSL5(2)",out);
    Group<4,9,'U'>().run("PSU4(3)",out);
    Group<5,4,'U'>().run("PSU5(2)",out);
    cout<<"all verified"<<endl;
}
