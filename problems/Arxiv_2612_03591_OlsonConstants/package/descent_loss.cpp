// Propose a sufficient loss for one step of the finite-order descent.
// The independent checker recomputes all inequalities using Python integers
// and fractions. No numerical claim depends on the search being exhaustive.
// The word radius is truncated for speed. This only weakens the bounds.
//
// In the supplied range N <= 4557, b <= 2278, c <= 96 and all normalized
// word counts before truncation are at most N. The accumulated linear and
// quadratic moments before clearing fractions are at most N*b and N*b*b.
// The largest product after clearing denominators and multiplying by the
// squared sine denominator is below 10^35, within signed 128-bit arithmetic.
#include <algorithm>
#include <cassert>
#include <vector>
#include <numeric>
#include <unordered_map>
#include <array>
#include <cstdint>
#ifdef NDEBUG
#error "assertions required"
#endif
using namespace std;
using wide=__int128_t;
using ll=int64_t;
constexpr int LIM=64;
using Row=array<int,LIM+1>;
static int up(int x,int h){assert(x>=0&&h>=1);return (x+h-1)/h;}
static ll sine(int a,int b){
    assert(a>0&&2*a<=b);
    ll x=3141592LL*a/b;
    return x-(x*x*x+5999999999999LL)/6000000000000LL;
}

// Additional word-count gains from projecting the lifted group modulo
// one extreme term and twice that term, retaining the actual divisors.
constexpr int depth=12;
using ShortRow=array<int,depth+1>;
static vector<int> factors(int n){
    vector<int> list;
    for(int i=1;i*i<=n;i++)if(n%i==0){
        list.push_back(i);
        if(n/i!=i)list.push_back(n/i);
    }
    return list;
}
static ShortRow increments(int c,int x,int d,int h,int L,const int *points){
    int W=h*L;
    ShortRow rad[2];
    for(int copies=1;copies<=2;copies++){
        int Q=copies*W;
        auto &a=rad[copies-1];
        a.fill(Q);
        int base=(copies==1?max(up(x,3),up(max(0,x-points[h]),2)):max(up(x+1,2),x-h));
        a[1]=base;
        for(int s:factors(Q))if(s%d==0&&s*5<Q){
            int cells=Q/s;
            int initial=max(3,up(base,s));
            if(cells<2*initial)continue;
            int low=cells;
            for(int b:factors(gcd(h,s)))if(b%d==0&&copies*L%(s/b)==0){
                int p=copies*L/(s/b);
                int gone=min(2,p-1);
                for(int j=initial;2*j<=cells&&j<low;++j){
                    int zero=min(j-gone,h/b)*b;
                    if(copies==2){
                        if(j==3 && s/b%2)continue;
                        if(j%2 && cells%4==2 && s/b%2)continue;
                        if(s*j-b+points[b]+zero<x)continue;
                    }else if(2*s*j+min(points[h],zero-b+points[b])<x)continue;
                    low=j;
                    break;
                }
            }
            if(low==cells)continue;
            for(int r=2;r<=depth;r++)a[r]=min(a[r],s*(r*(low-1)+1));
        }
        for(int r=1;r<=depth;r++){
            if(h%2&&copies==2&&a[r]%2)a[r]++;
            if(Q%2&&!(a[r]%2))a[r]++;
        }
    }
    ShortRow out{};
    for(int j=2;j<=depth;j++)out[j]=max(rad[1][j],rad[0][j]+rad[0][j-1]);
    return out;
}

struct Period{
    int h,q,l,L;
    Row m;
    bool active;
};
struct Solver {
    int N,d,x,b,R,pair_gain;
    bool left;
    int older;
    const int *costs;
    vector<Period> init;
    Row waves[LIM+1]{};
    int lengths[LIM+1]{};
    int last[LIM+1]{};
    // For every possible period keep quotient cardinality bounds jointly
    // for all shorter word lengths. A full quotient eliminates the period.

    int c;
    int actual=0;
    struct Detail{
        ShortRow direct,add;
        bool active=false;
    } detail[21]{};
    void prepare(int k){
        if(detail[k].active)return;
        auto& Z=detail[k];
        Z.active=true;
        Z.direct.fill(N+1);Z.add.fill(N+1);
        int points[401]{};
        for(int t=0;t<rows;t++){
            int h=info[4*t];
            if(h<=400){
                int a=c-info[4*t+3];
                points[h]=min(h,d*(1+2*(a-__builtin_ctz(d))));
            }
        }
        static unordered_map<long long,ShortRow> cache;
        for(int t=0;t<rows;t++){
            int h=info[4*t];
            for(int l=info[4*t+2];2*k*l*h<N;l++){
                int W=h*l;
                if(actual && (actual!=h||W!=R))continue;
                long long id=((((long long)c*128+d)*512+h)*512+l);
                auto it=cache.find(id);
                if(it==cache.end())it=cache.emplace(id,increments(c,x,d,h,l,points)).first;
                int z=x;
                for(int j=2;j<=depth;j++){
                    int b=it->second[j];
                    int debt=max(0,2*W*j+h-N);
                    z=max(z+b,x+(j==2?min(pair_gain,2*W):up((j-1)*min(3*x,4*W),2)));
                    Z.direct[j]=min(Z.direct[j],z-debt);
                    Z.add[j]=min(Z.add[j],b-debt);
                }
            }
        }
    }

    int build(int k,int cnt){
        if(lengths[k]>=cnt||last[k])return lengths[k];
        int request=min(LIM,max(cnt+4,cnt*6/5));
        auto A=waves[k].data();
        A[0]=d;
        auto H=init;
        for(int r=1;r<=request;r++){
            int result=N;
            for(auto& P:H)if(P.active){
                const int h=P.h,q=P.q;
                auto& m=P.m;
                int w=r*(P.l-1)+1;
                for(int j=1;j<=r/2&&w<q;j++){
                    int total=m[j]+m[r-j];
                    if(total>q){w=q;break;}
                    if(total>2*j*P.L+m[r-j])total--;
                    else if(total==q&&q%2==0)total--;
                    w=max(w,total);
                }
                if(q%2&&w%2==0)w++;
                if(w>=q)P.active=false;
                else{m[r]=w;result=min(result,h*w);}
            }
            if(r>=2&&r<=k){
                int y=x+(r==2?min(pair_gain,2*R):up((r-1)*min(3*x,4*R),2));
                if(r>=4){
                    const int j=2*r+1,z=4*r-1,u=A[r-1];
                    const int low=u+min(2*R,up(j*x,6));
                    const int high=min({j*R,u+2*R,up(z*(3*u+j*x),3*z+j)});
                    y=max(y,max(low,high));
                }
                result=max(result,y);
            }
            if(N<=1200&&k>=2&&k<=20&&r>=2&&r<=depth){
                prepare(k);
                result=max({result,detail[k].direct[r],A[r-1]+detail[k].add[r]});
            }
            result=up(result,d)*d;
            A[r]=result;
            if(result>=N){last[k]=1;return lengths[k]=r;}
            for(auto& P:H)if(P.active){
                int& v=P.m[r];v=max(v,up(result,P.h));
                if(P.q%2&&v%2==0)v++;
                if(v>=P.q)P.active=false;
            }
        }
        return lengths[k]=request;
    }
    // Suppose U-M=t. Earlier proper supports contain X and a translate
    // of X for every deleted term. Those terms are disjoint from the
    // first word ball in the absence of protected positions.
    bool memory(const Row& A,int last,int delta){
        if(d!=1||older==0||A[1]!=x)return false;
        int eta=left?-1:1;
        ll base=b,rate=eta;
        for(int j=1;j<=last;j++){
            base+=ll(A[j]-A[j-1])*(b-j*delta);
            rate+=ll(A[j]-A[j-1])*(eta+j);
        }
        for(int t=0;t<delta;t++){
            int v=b+eta*t;
            ll sum=base+rate*t;
            int value=min(v,2*(delta-t))-t;
            for(int j=0;j<older&&costs[j]<value;j++)
                sum+=2*(value-costs[j]);
            if(sum<=v*v)return false;
        }
        return true;
    }
    // All short phases outside the aligned multiples obey a second
    // radius bound from the area of a lattice triangle.
    int rows;
    int *info;
    // Cost W is in [R,upper]. Bound non-aligned phases by counting
    // admissible positions both in the rows and modulo one extreme term.
    pair<int,int> angle(int upper){
        int best=1,scale=4;
        for(int t=0;t<rows;t++){
            int h=info[4*t],start=info[4*t+2],n=info[4*t+3];
            if(!n||h*start>upper)continue;
            for(int v=max(up(R,h),start);v*h<=upper;v++){
                int W=h*v;
                for(int r=1;r<=h;r++)if(h%r==0){
                    int cut=max(0,up(n*r,W)-1);
                    if(cut*scale>=best*(2*r))continue;
                    for(int m=r;m<=W;m+=r)if(m>=2 && v%(m/r)==0){
                        int fresh=max({1,up(2*(up(n*m,W)-1),3),cut*(m/r)});
                        if(scale*fresh<best*2*m){scale=2*m;best=fresh;}
                    }
                }
            }
        }
        return {best,scale};
    }

    pair<int,int> single_angle(){
        const int h=actual,L=R/h;
        int num=1,den=4;
        auto size=[&](int s)->int{
            for(int t=0;t<rows;t++)if(info[4*t]==s)
                return min(s,1+2*(c-info[4*t+3]));
            assert(false);
            return s;
        };
        int maxCentre=size(h);
        for(int r:factors(h)){
            int slice=size(h/r);
            for(int m:factors(R))if(m>=2&&m%r==0&&L%(m/r)==0){
                for(int j=1;j*den<2*m*num;++j){
                    int z=min(maxCentre,slice+2*(h/r)*(j*r/(2*m)));
                    int need=max(1,up(x-z,2));
                    if(R/r*(1+j*r/m)<need)continue;
                    if(R/m*(1+j+j/2)<need)continue;
                    num=j;den=2*m;break;
                }
            }
        }
        return {num,den};
    }

    bool aligned(int initial,int delta,wide num,wide den){
        if(initial<2 || N>1200 || 2*R>=N)return false;
        static constexpr ll z=100000;
        auto cap=[](int a,int b)->ll{
            ll s=2*a>=b ? 1000000LL : sine(a,b);
            return (z*1000000000000LL-1)/(s*s)+1;
        };
        int upper=(N-1)/(2*initial);
        if(actual)upper=R;
        ll generic=cap(x,10*upper);
        auto [a,g]=actual?single_angle():angle(upper);
        generic=min(generic,cap(a,g));
        if(generic*den>=num*z)return false;
        wide rest=0;
        for(int j=1;2*j*R<N;j++){
            ll a=cap(j*R,N);
            if(a>generic)rest+=wide(2)*a*(a-generic);
        }
        wide q=wide(b)*(N-b)*z;
        wide bound=generic+(rest*delta*delta+q-1)/q;
        return num*z>den*bound;
    }
    bool test(int delta,int initial){
        if(!delta)return true;
        if(delta>=b)return false;
        int k=initial;
        for(;;){
            int want=min(LIM,(b-1)/delta);
            int depth=build(k,want);
            auto& A=waves[k];
            if(A[depth]>N&&depth<=want)return true;
            int r=min(depth,want);
            // The identity contribution can be retained on the left of
            // half support, or by comparing the two endpoint values.
            bool keep=left || delta*(x-d)>=b*d;
            ll S=(keep?b:b-delta)*d;
            for(int j=1;j<=r;j++)S+=ll(A[j]-A[j-1])*(b-j*delta);
            if(S>b*b || memory(A,r,delta))return true;
            // Maximize the squared positive-part test. Start with the
            // contribution of the period only when 3*delta <= b.
            // Tighten the density using the first moment for the
            // side of size b+t, before taking the smaller side.
            int excess=0;
            if(!left && 2*b<N){
                ll value=ll(b)*d;
                ll slope=d;
                for(int j=1;j<=r;j++){
                    int add=A[j]-A[j-1];
                    value+=ll(add)*(b-j*delta);
                    slope+=ll(add)*(1+j);
                }
                for(int t=delta-d;t>0;t-=d){
                    if(value+slope*t<=ll(b+t)*(b+t)){excess=t;break;}
                }
            }
            ll p=b+excess,q=N;
            if(2*p>=q){p=1;q=2;}
            int prev=(keep && (left || 3*delta<=b) ? d : 0);
            ll a=b*prev,v=ll(b)*a;
            for(int j=1;j<=r;j++){
                ll z=b-j*delta;
                if((ll(b)*b-a)*p >= (b*q-prev*p)*z)break;
                a+=ll(A[j]-prev)*z;v+=ll(A[j]-prev)*z*z;
                prev=A[j];
            }
            assert(b*q>prev*p&&b*b>=a);
            wide gap=b*q-prev*p;
            // V / (den / delta^2) is a lower bound for b^2 a_*^2.
            wide V=wide(q*v-p*b*b*b)*gap+wide(p*q)*(b*b-a)*(b*b-a);
            wide den=wide(b)*(q-p)*gap*delta*delta;
            if(V<=den)return false;
            if(2*R>=N||V*sine(R,N)*sine(R,N)>den*1000000000000LL)return true;
            int target=k;
            while(target<want){
                ll s=sine(1,2*target+2);
                if(V*s*s<=den*1000000000000LL)break;
                target++;
            }
            if(target==k)return aligned(initial,delta,V,den);
            k=target;
        }
    }
    bool separate(int delta,int k){
        if(test(delta,k))return true;
        if(N>760||d!=1||k<2||k>20||2*delta>=b)return false;
        // Case split on the actual minimum cost and the kernel.
        // Process the smallest costs first.
        for(int W=R;2*k*W<N;++W)for(int t=0;t<rows;t++){
            int h=info[4*t];
            if(W%h || h*info[4*t+2]>W)continue;
            Solver V;
            V.N=N;V.c=c;V.d=d;V.x=x;V.pair_gain=pair_gain;V.R=W;V.b=b;
            V.rows=rows;V.info=info;V.older=older;V.costs=costs;V.left=left;
            V.actual=h;
            V.init=init;
            for(auto& p:V.init)p.L=max(p.L,up(W,p.h));
            if(!V.test(delta,k))return false;
        }
        return true;
    }

};
extern "C" int loss(int N,int c,int d,int x,int pair_gain,int B,int rows,int* info,int older,int* costs){
    assert(N>0&&N<=4557&&B<=N&&N%d==0&&B%d==0&&c<=96);
    Solver T;
    T.c=c;T.N=N;T.d=d;T.x=x;T.R=N;
    T.pair_gain=pair_gain;T.rows=rows;T.info=info;
    T.older=older;T.costs=costs;
    T.b=min(B-2*d,N-B+2*d);
    T.left=T.b==B-2*d;
    if(T.b<=0)return d;
    for(int j=0;j<rows;j++){
        int h=info[4*j],l=info[4*j+1],L=info[4*j+2],q=N/h;
        assert(h%d==0&&N%h==0&&L>0);
        if(2*L<q)T.R=min(T.R,L*h);
        if(q>3&&l<q){
            Period P{h,q,l,L,{},true};
            P.m[0]=1;
            T.init.push_back(P);
        }
    }
    // If the least lift cost is in [a,b], it gives injectivity through
    // floor((N-1)/(2b)). Check all cost ranges until the moment test
    // already suffices without a lift.
    auto success=[&](int delta){
        if(T.test(delta,1))return true;
        if(N>1200||d!=1||2*T.R>=N||delta>=T.b)return false;
        if(!T.separate(delta,min(LIM,(N-1)/(2*T.R))))return false;
        int z=(N-1)/(2*T.R);
        while(z>=2){
            int lower=up(N,2*z);
            Solver U;
            U.c=c;U.rows=rows;U.info=info;U.N=N;U.d=d;U.x=x;U.pair_gain=pair_gain;
            U.R=N;U.older=older;U.costs=costs;U.b=T.b;U.left=T.left;
            for(int j=0;j<rows;j++){
                int h=info[4*j],l=info[4*j+1],L=max(info[4*j+2],up(lower,h)),q=N/h;
                if(2*L<q)U.R=min(U.R,L*h);
                if(q>3&&l<q)U.init.push_back({h,q,l,L,{},true});
            }
            if(U.test(delta,1))return true;
            z=(N-1)/(2*U.R);
            if(z<2||!U.separate(delta,min(z,LIM)))return false;
        }
        return false;
    };
    int lo=0,hi=min(3*c/d+1,up(T.b,d));
    while(hi-lo>1){
        int mid=(lo+hi)/2;
        if(success(mid*d))lo=mid;
        else hi=mid;
    }
    return (lo+1)*d;
}
