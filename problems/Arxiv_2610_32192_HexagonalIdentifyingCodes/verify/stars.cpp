// Exhaustive low-star generation for the mean of two reflected face charges.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <bit>
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <limits>
using namespace std;
#ifdef NDEBUG
#error "Verification requires assertions"
#endif
using U=uint64_t;
using I=int64_t;
constexpr int INF=1000000000;
int E[1<<24],table[6][65536];
U s[7],r[156],M[6],F[6];int perm[12][54];
int rot[12][24];
struct Pair{U word;int cost;};
vector<Pair>pool[6];vector<U>check[6];U comparemask[6];
U countstar=0,countvisit=0,countlo[10]{};
int stopat;I cap,globalmin=10000000000LL;
FILE*fp;vector<int>stab;int orderby[6];
inline U reorient(U a,int i){
    U b=0;for(;a;a&=a-1)b|=1ULL<<perm[i][countr_zero(a)];return b;
}
void dfs(int d,U w,I cost){
    if(d==6){
        for(int i:stab)if(reorient(w,i)<w)return;
        countstar++;globalmin=min(cost,globalmin);
        for(int j=0;j<10;j++)if(cost<j*200000LL)countlo[j]++;
        if(countstar>U(stopat)){cerr<<"stopped at "<<countstar<<" stars\n";exit(4);}
        if(fp){fwrite(&w,8,1,fp);fwrite(&cost,8,1,fp);}
        return;
    }
    int j=orderby[d];
    for(auto [y,x]:pool[j]){
        if(cost+x>=cap)break;
        if((w^y)&comparemask[d])continue;
        U z=w|y;
        bool valid=true;for(U row:check[d])if(!(row&z)){valid=false;break;}
        if(!valid)continue;
        countvisit++;dfs(d+1,z,cost+x);
    }
}
int main(int argc,char**argv){
    if(argc<3)return 1;
    cap=atoll(argv[1]);stopat=atoi(argv[2]);
    FILE*f=fopen("energy.bin","rb");assert(f&&fread(E,4,1<<24,f)==1<<24);fclose(f);
    for(U&v:s){cin>>v;assert(popcount(v)==24);}
    for(U&v:r)cin>>v;
    for(auto&p:perm)for(int&v:p)cin>>v;
    for(int i=0;i<12;i++)for(int j=0;j<24;j++){
        auto a=_pdep_u64(1ULL<<j,s[0]);
        U b=reorient(a,i);assert((s[0]&b)==b);
        rot[i][j]=countr_zero(_pext_u64(b,s[0]));
    }
    for(int j=0;j<6;j++){
        M[j]=s[0]&s[1+j];F[j]=s[1+j]^M[j];assert(popcount(M[j])==16);
        fill_n(table[j],65536,INF);
        U mask=_pext_u64(M[j],s[j+1]);
        for(int x=0;x<(1<<24);x++)if(E[x]!=INF){
            auto k=_pext_u64(x,mask);table[j][k]=min(table[j][k],E[x]);
        }
    }
    if(argc>3){fp=fopen(argv[3],"wb");assert(fp);}
    U nc=0,no=0;
    for(int x=0;x<(1<<24);x++)if(E[x]!=INF){
        U b=_pdep_u64(x,s[0]);
        I lb=E[x];int mn[6];
        for(int j=0;j<6;j++){mn[j]=table[j][_pext_u64(b,M[j])];lb+=mn[j];}
        if(lb>=cap)continue;
        nc++;stab.clear();bool canonical=true;
        for(int i=1;i<12;i++){
            U t=reorient(b,i);
            if(t<b){canonical=false;break;}
            if(t==b)stab.push_back(i);
        }
        if(!canonical)continue;
        no++;
        for(int j=0;j<6;j++){
            auto &v=pool[j];v.clear();
            for(int a=0;a<256;a++){
                U y=(b&M[j])|_pdep_u64(a,F[j]);int energy=E[_pext_u64(y,s[j+1])];
                if(energy!=INF && lb+energy-mn[j]<cap)v.push_back({y,energy-mn[j]});
            }
            sort(v.begin(),v.end(),[](Pair a,Pair b){return a.cost<b.cost;});
        }
        int start=0;for(int j=1;j<6;j++)if(pool[j].size()<pool[start].size())start=j;
        U used=s[0];
        for(int d=0;d<6;d++){
            int j=orderby[d]=(start+d)%6;
            comparemask[d]=used&s[j+1];U next=used|s[j+1];check[d].clear();
            for(U row:r)if((row&next)==row&&(row&used)!=row)check[d].push_back(row);
            used=next;
        }
        assert(used==(1ULL<<54)-1);
        dfs(0,b,lb);
    }
    if(fp)fclose(fp);
    cerr<<"cut "<<cap<<" centers "<<nc<<" orbits "<<no<<" visits "<<countvisit<<" stars "<<countstar<<" min "<<globalmin<<"\n";
    for(int j=0;j<10;j++)cerr<<j*200000<<":"<<countlo[j]<<" ";cerr<<"\n";
}
