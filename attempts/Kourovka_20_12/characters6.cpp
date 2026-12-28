// Enumerate projective characters on the five remaining letters.
// Every collision used by the test is a necessary equation in the actual group.
#include <array>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using Vec=array<int,5>;
using Side=array<int,4>;
int rows[4][2],idx;
void require(bool test){if(!test)throw runtime_error("character bound");}
int distinct(Side& u){
    int n=0;
    for(int x:u){int j=0;while(j<n && u[j]!=x)++j;if(j==n)u[n++]=x;}
    return n;
}
bool possible(Vec v,int p){
    Side B{0,v[0],v[1],v[2]};
    auto diff=[&](int i){return (p+B[rows[i][0]]-B[rows[i][1]])%p;};
    Side A{0,diff(0),v[3],(v[3]+diff(1))%p}, C{0,diff(2),v[4],(v[4]+diff(3))%p};
    Side X=A,Y=B,Z=C;
    int a=distinct(X),b=distinct(Y),c=distinct(Z);
    // No product of the three sets of distinct images can be unique.
    unsigned char frequency[64]{};
    for(int i=0;i<a;i++)for(int j=0;j<b;j++){
        int h=X[i]+Y[j];if(h>=p)h-=p;
        for(int k=0;k<c;k++){int t=h+Z[k];if(t>=p)t-=p; ++frequency[t];}
    }
    for(int i=0;i<p;++i)if(frequency[i]==1)return false;
    // At a residue with two or three positions all actual products coincide.
    int seen[64]{};
    int slots[64][3]{};
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){
        int t=(A[i]+B[j]+C[k])%p;
        if(seen[t]<3)slots[t][seen[t]]=16*i+4*j+k;
        ++seen[t];
    }
    for(int t=0;t<p;t++)if(seen[t] && seen[t]<=3){
        if(seen[t]==1)return false;
        for(int a=0;a<seen[t];++a)for(int b=0;b<a;++b){
            int x=slots[t][a],y=slots[t][b];
            int i=x/16,j=x/4%4,k=x%4,I=y/16,J=y/4%4,K=y%4;
            if((i!=I)+(j!=J)+(k!=K)<2)return false;
            // If the last entries agree, either matching cell forces
            // the other one to be its exact mate. Likewise at the first cut.
            auto exact=[](int u,int v,int U,int V,int side){
                if(rows[side+u/2][u%2]!=v)return true;
                return U==(u^1)&&V==rows[side+u/2][1-u%2];
            };
            if(k==K && !(exact(i,j,I,J,0)&&exact(I,J,i,j,0)))return false;
            if(i==I && !(exact(k,j,K,J,2)&&exact(K,J,k,j,2)))return false;
        }
    }
    return true;
}
long long visited=0,kept=0;
void list(Vec& v,int i,int p,bool active){
    if(i==5){
        if(!active)return;
        ++visited;
        if(possible(v,p)){
            ++kept;
            cout<<idx<<" "<<p;
            for(int x:v)cout<<" "<<x;
            cout<<"\n";
        }
        return;
    }
    for(int h=0;h<(active?p:2);++h){v[i]=h;list(v,i+1,p,active||h);}
}
int main(){
    while(cin>>idx){
        for(auto& r:rows){
            string s;require(bool(cin>>s)&&s.size()==2);
            r[0]=s[0]-'0';r[1]=s[1]-'0';
            require(r[0]>=0 && r[0]<4 && r[1]>=0 && r[1]<4 && r[0]!=r[1]);
        }
        for(int p:{43,41,37,31,29,23,19}){
            visited=kept=0;
            Vec v{};list(v,0,p,false);
            require(visited==1LL+p+p*p+p*p*p+p*p*p*p);
            cerr<<"PASS "<<idx<<" "<<p<<" "<<visited<<" "<<kept<<endl;
        }
    }
    require(cin.eof());
}

