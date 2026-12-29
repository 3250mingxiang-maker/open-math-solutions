// Exact finite part of the degree proof. No solver, threads, input files or floating point.
// Path masks use bit 0 for the first root. All intervals of integer types are inclusive.
// A rejected mask pattern fails a necessary condition. Passing a test never asserts existence.
#ifdef NDEBUG
#error Verification requires assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>
#include <climits>
#include <numeric>
using namespace std;
using I = array<int,16>;
using P = array<int,4>;
int d,M,K,mu,T,L,Z;
vector<int> ts;
long long total3=0,total4=0,rowsChecked=0,layerCases=0;
int pc[16];
struct Dual {
    int L, N, gamma[4], target;
    int val[16][16]={};
    I base{};
    Dual(int length, P weights, P price):L(length),N(1<<L),target(0){
        for(int i=0;i<L-1;i++){gamma[i]=weights[i];target+=gamma[i]*(K+1);}
        for(int r=0;r<N;r++){
            for(int i=0;i<L;i++)if(r>>i&1)base[r]+=price[i];
            for(int s=0;s<N;s++)
                for(int i=0;i<L-1;i++)
                    if(pc[(r>>i)&3]+pc[(s>>i)&3]>=3)val[r][s]+=gamma[i];
        }
    }
    // For any nonnegative prices, the value used here is an upper bound.
    bool possible(const I &n,const P &sp) const {
        I ids{}; int len=0;
        for(int i=1;i<N;i++) if(n[i])ids[len++]=i;
        I lam=base;
        P alpha{};
        for(int a=0;a<L;a++)alpha[a]=lam[sp[a]];
        int fixed=0, slots[4]={};
        for(int a=0;a<L;a++){
            int deg=(a>0)+(a+1<L);
            slots[a]=d-mu-deg;
            if(a>0)fixed+=val[sp[a-1]][sp[a]];
        }
        // The remaining neighbors in the host exclude all spine vertices.
        auto vertex=[&](int i,int l){
            int best=INT_MIN;
            for(int f=i;;f=(f-1)&i){
                if(L<4 || (f&9)!=9){
                    int t=l*min(d-pc[i],d-mu-pc[f]);
                    for(int a=0;a<L;a++)if(f>>a&1)t+=val[i][sp[a]]-alpha[a];
                    best=max(best,t);
                }
                if(!f)break;
            }
            return best;
        };
        auto evaluate=[&](){
            int v=fixed;
            for(int a=0;a<L;a++)v+=alpha[a]*slots[a];
            for(int p=0;p<len;p++){
                int i=ids[p]; v+=n[i]*vertex(i,lam[i]);
                for(int r=0;r<=p;r++){
                    int j=ids[r]; int k=i==j?n[i]*(n[i]-1)/2:n[i]*n[j];
                    v+=k*max(0,val[i][j]-lam[i]-lam[j]);
                }
            }
            return v;
        };
        int best=evaluate();
        if(best<target){assert(evaluate()==best);return false;}
        for(int it=0;it<3;it++){
            int before=best;
            for(int p=0;p<len;p++){
                int i=ids[p];
                auto row=[&](int l){
                    int v=vertex(i,l)*n[i];
                    for(int r=0;r<len;r++){
                        int j=ids[r];
                        if(i==j)v+=n[i]*(n[i]-1)/2*max(0,val[i][i]-2*l);
                        else v+=n[i]*n[j]*max(0,val[i][j]-l-lam[j]);
                    }
                    return v;
                };
                int a=lam[i], old=row(a);
                for(int sign:{1,-1}){
                    int b=a+sign;
                    if(b<0)continue;
                    int v=row(b);
                    if(v<old){best+=v-old;lam[i]=b;break;}
                }
                if(best<target){assert(evaluate()==best);return false;}
            }
            for(int a=0;a<L;a++){
                int save=alpha[a];
                for(int sign:{1,-1}){
                    if(save+sign<0)continue;
                    alpha[a]=save+sign;
                    int v=evaluate();
                    if(v<best){best=v;break;}
                    alpha[a]=save;
                }
                if(best<target){assert(evaluate()==best);return false;}
            }
            if(before==best)break;
        }
        assert(best==evaluate());
        return true;
    }
};
struct Triple { int a,b,q,j,adj; };
int budget(int a){return a*(d-2*a)-2;}
bool valid(int a){return 1<=a && a<d/2 && budget(a)>=(M-a)*mu;}
vector<Triple> triples(){
    vector<Triple> tab;
    vector<Dual> tests;
    tests.emplace_back(3,P{2,2},P{0,2,0});
    tests.emplace_back(3,P{2,1},P{0,1,0});
    tests.emplace_back(3,P{1,2},P{0,1,0});
    tests.emplace_back(3,P{2,2},P{1,1,1});
    // The two path edges have types a,b. l is the size outside both
    // end stars in the middle star. j is the reverse intersection.
    for(int a=1;a<=T;a++)if(valid(a))
    for(int b=1;b<=T;b++)if(valid(b))
    for(int l=0;l<=min(a,b);l++)
    for(int j=1;j<=min(a,b);j++){
        int q=M-a-b+l;
        if(q*j<2+M*mu)continue;
        for(int adj=0;adj<=1;adj++){
            // Forced links between the two exclusive sides, after
            // removing the two end roots if they are nonadjacent in G.
            int m=min(a,b)-l-1+adj, h=max(a,b)-l-1+adj;
            int rem=q*j-2-(adj?0:m+h);
            int H=M-T-q-j-2+2*adj;
            if(m<0 || rem<l*(d-q) || 2*rem<(h-m-1)*h)continue;
            if(H>0) {
                bool ok=false;
                for(int r=0;r<=H;r++){
                    if((m+h)*r+max(m-1-r,0)*max(0,H-2*r)<=2*rem){ok=true;break;}
                }
                if(!ok)continue;
            }
            I n{0,a-j,l,b-l,b-j,j,a-l,q};
            P sp{3+4*adj,7,6+adj};
            for(int i=0;i<3;i++)--n[sp[i]];
            if(*min_element(n.begin(),n.end())<0)continue;
            bool yes=true;
            for(auto &test:tests)if(!test.possible(n,sp)){yes=false;break;}
            if(yes)tab.push_back({a,b,q,j,adj});
        }
    }
    return tab;
}
void cross_paths(int hmax){
    auto tab=triples();
    int low=M+1,low0=low;
    for(auto r:tab){
        low=min(low,r.q+r.j);
        if(!r.adj)low0=min(low0,r.q+r.j);
    }
    L=(mu ? low : low0)-mu;
    assert(L>0 && low0>=low);
    cout<<d<<" "<<mu<<" "<<T<<" "<<L<<" "<<low0-mu<<" "<<tab.size()<<" ";
    total3+=tab.size();
    vector<Dual> tests;
    tests.emplace_back(4,P{2,4,2},P{0,2,2,0});
    tests.emplace_back(4,P{2,3,2},P{0,2,2,0});
    tests.emplace_back(4,P{2,2,2},P{0,2,2,0});
    tests.emplace_back(4,P{1,3,2},P{0,1,2,0});
    tests.emplace_back(4,P{2,3,1},P{0,2,1,0});
    tests.emplace_back(4,P{2,2,2},P{1,1,1,1});
    long long checked=0;
    vector<vector<Triple>> rows(d+1);
    for(auto g:tab)rows[g.a].push_back(g);
    for(auto f:tab)if(f.adj<=mu)
    for(auto g:rows[f.b]){
        int a=f.a,b=f.b,t=g.b;
        int A=f.q,B=g.q,C=M-a-A,D=g.j,E=f.j,F=M-t-B,G=a-E,H=t-D;
        // Group counts split according to membership in the first and last star.
        int p0=max(0,A+B-M+b),q0=max(0,C+D-b),r0=max(0,E+F-b);
        if(p0+q0+r0>hmax+mu)continue;
        for(int chord=0;chord<=min(1,mu-f.adj);chord++){
            P sp{3+4*f.adj+8*chord,7+8*g.adj,14+f.adj,12+2*g.adj+chord};
            for(int p=p0;p<=min(A,B);p++)for(int q=q0;q<=min(C,D);q++)
            for(int r=r0;r<=min(E,F);r++)for(int s=0;s<=min(G,H)&&p+q+r+s<=hmax+mu;s++){
                int ylb=max(chord,p+q+r+s-mu);
                if(ylb>hmax)break;
                I n{0,G-s,b-C-D+q,C-q,b-E-F+r,E-r,M-b-A-B+p,A-p,
                       H-s,s,D-q,q,F-r,r,B-p,p};
                bool yes=true;
                for(int i=0;i<4;i++)if(--n[sp[i]]<0){yes=false;break;}
                if(!yes)continue;
                ++checked;
                for(auto &test:tests)if(!test.possible(n,sp)){yes=false;break;}
                assert(!yes && "low-overlap geodesic survives");
            }
        }
    }
    cout<<checked;
    total4+=checked;
}
int cap(int m){
    int r=mu;
    for(int a:ts)if(budget(a)>=m*(M-a-mu))r=max(r,a+mu);
    return r;
}
// Prove 4*b(y)+2*b2(y) >= d. deep is false for layer 3 -> 4,
// true for every subsequent transition.
void check_layer(bool deep){
    const int k=4,alpha=2;
    int TC=cap(2),TP=cap(1),D=deep?1:0;
    for(int t:ts){
        int s=M-t;
        for(int Y=0;k*Y<d;Y++)
        for(int X=max(deep?0:Z,Y-t);X<=min(Y+t,d);X++)
        for(int c=max({0,X-t,Y-t,X+Y-M+mu});c<=min({X,Y,s-2});c++){
            int p=X+Y-2*c, r=s-c-2, o=max(0,M-TC-c-p);
            for(int j=0;j<=r && k*Y+alpha*j<d;j++){
                ++layerCases;
                int h=r-j;
                // O is the baseline outside charge per layer-two vertex.
                // extra is the additional charge from common S to private non-S.
                int O=max({0,L-c-p,mu-1-D});
                int extra=max(0,c*(2*t-p-TC+2)+j*max(0,L-p-O));
                int loss=max(mu,X+j*D)+max(mu,Y+j)+c*max(mu,2+o)+j*(1+D+O)
                    +h*mu+p*(h+1)+p*max(0,j+1-TP)+extra;
                if(loss>budget(t))continue;
                // Bound the number of F links from one private S vertex
                // into the j layer-two common vertices, using its root edge.
                int Qmax=budget(t)-loss+extra+j*O;
                int rm=0;
                for(int a:ts){
                    if(budget(a)<M-a-mu)continue;
                    int gap=d-a-mu-c-p, cr=a+mu-1;
                    if(gap>0)cr=min(cr,mu+(budget(a)-(M-a-mu)+Qmax)/gap);
                    rm=max(rm,cr);
                }
                loss+=p*(max(0,j-rm)-max(0,j+1-TP));
                if(loss>budget(t))continue;
                // b is the total number of private layer-two vertices.
                // Minimize their number on the y side for a necessary bound.
                int pxmin=deep?max(0,(d-k*X+alpha-1)/alpha-j):0;
                if(pxmin>t-X+c)continue;
                int pymax=min(t-Y+c,(d-1-k*Y)/alpha-j);
                for(int b=pxmin;b<=t-X+c+pymax;b++){
                    int py=max(0,b-(t-X+c));
                    int plus=(deep?b:py)+h*min(b,max(0,Z-mu))
                        +max(0,c*(2*t-p-b)-extra)
                        +c*max(0,M-c-p-j-b-max(mu,2+o));
                    assert(loss+plus>budget(t) && "layer transition survives");
                }
            }
        }
    }
}

int main(){
    for(int i=1;i<16;i++)pc[i]=pc[i/2]+(i&1);
    cout<<"d mu T L L0 triples quadruples layer_cases"<<endl;
    for(d=4;d<=18;d++){
        M=d+1;K=d*M/2;Z=(d+3)/4;
        for(mu=0;mu<=d;mu++){
            ts.clear();
            for(int a=1;a<d/2;a++)if(valid(a))ts.push_back(a);
            if(ts.empty())continue;
            T=ts.back();
            cross_paths(Z-1);
            long long before=layerCases;
            check_layer(false);
            check_layer(true);
            cout<<" "<<layerCases-before<<endl;
            ++rowsChecked;
        }
    }
    cout<<"PASS "<<rowsChecked<<" "<<total3<<" "<<total4<<" "<<layerCases<<endl;
}
