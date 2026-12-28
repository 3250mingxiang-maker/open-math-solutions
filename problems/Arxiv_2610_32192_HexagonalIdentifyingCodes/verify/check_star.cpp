// Independent exact replay of the 54-site current. No solver or GPU.
// Compile with assertions enabled, BMI2 (x86-64) and C++20.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <immintrin.h>
using namespace std;
#ifdef NDEBUG
#error "Verification requires assertions"
#endif
using U=uint64_t;using I=int64_t;
constexpr int INF=1000000000;
int en[1<<24];
int perm[12][54];U s[7],rows[156],edge;
unordered_map<U,I> price;
U LUT[12][6][512];
unordered_map<U,I> bank;
bool record=false;
I cutoff=1863400;
U linear(U w,int j){
    U b=0;
    while(w){int i=countr_zero(w);b|=1ULL<<perm[j][i];w&=w-1;}
    return b;
}
U transform(U w,int j){
    auto&a=LUT[j];return a[0][w&511]|a[1][w>>9&511]|a[2][w>>18&511]|
        a[3][w>>27&511]|a[4][w>>36&511]|a[5][w>>45];
}
bool legal(U w){for(U row:rows)if(!(w&row))return false;return true;}
I raw(U w){
    I t=0;for(U a:s){int e=en[_pext_u64(w,a)];assert(e!=INF);t+=e;}return t;
}
I corrected(U w,I cost){
    for(int j=0;j<6;j++){
        U a=transform(w,j)&edge;
        auto p=price.find(a);
        if(p!=price.end())cost+=p->second;
    }
    return cost;
}
void keep(U w,I v){
    if(!record || v>=cutoff)return;
    U a=w;
    for(int i=1;i<12;i++)a=min(a,transform(w,i));
    auto [it,ins]=bank.emplace(a,v);assert(ins||it->second==v);
}
void put(U k,I p){
    auto [it,ins]=price.emplace(k,p);assert(ins||it->second==p);
}
int main(int argc,char**argv){
    if(argc<3 || argc>5)return 1;
    record=argc>=4;
    if(argc==5)cutoff=atoll(argv[4]);
    assert(1863400<=cutoff&&cutoff<=10000000);
    ifstream f("stars.in");
    for(U&x:s){f>>x;assert(popcount(x)==24);}
    for(U&x:rows){f>>x;assert(x>0&&x<(1ULL<<54));}
    for(auto&p:perm)for(int&v:p){f>>v;assert(v>=0&&v<54);}
    assert(f);
    for(int j=0;j<12;j++)for(int k=0;k<6;k++)for(U a=0;a<512;a++)
        LUT[j][k][a]=linear(a<<(9*k),j);
    for(int j=0;j<12;j++){
        for(U a:s)assert(find(begin(s),end(s),transform(a,j))!=end(s));
        for(U a:rows)assert(find(begin(rows),end(rows),transform(a,j))!=end(rows));
    }
    FILE*ef=fopen("energy.bin","rb");assert(ef&&fread(en,4,1<<24,ef)==1<<24);fclose(ef);
    // Verify D6 invariance of the face score on the whole binary cube.
    for(int j:{1,6}){
        int tab[3][256];
        for(int k=0;k<3;k++)for(U x=0;x<256;x++)
            tab[k][x]=(int)_pext_u64(transform(_pdep_u64(x<<(8*k),s[0]),j),s[0]);
        for(int w=0;w<1<<24;w++)
            assert(en[w]==en[tab[0][w&255]|tab[1][w>>8&255]|tab[2][w>>16]]);
    }
    edge=s[0]; // replace by G intersect G+(2,0), as supplied by verifier
    ifstream q(argv[1]);I floor;int n;
    q>>floor>>n>>edge;
    assert(q&&floor>0&&floor<=1863400&&n>0&&popcount(edge)==42);
    int h[42],v[42];for(int&i:h)q>>i;for(int&i:v)q>>i;
    auto sym=[](U w,const int*t){U z=0;while(w){int j=countr_zero(w);w&=w-1;z|=1ULL<<t[j];}return z;};
    // Both reflections, k is in local edge coordinates.
    for(int j=0;j<42;j++){
        assert(0<=h[j]&&h[j]<42&&0<=v[j]&&v[j]<42);
        assert(h[h[j]]==j && v[v[j]]==j && h[v[j]]==v[h[j]]);
    }
    for(int i=0;i<n;i++){
        U k;I p;q>>k>>p;
        assert(q&&k<(1ULL<<42)&&p!=0&&abs(p)<1000000000);
        put(_pdep_u64(k,edge),p);put(_pdep_u64(sym(k,h),edge),-p);
        put(_pdep_u64(sym(k,v),edge),p);put(_pdep_u64(sym(sym(k,h),v),edge),-p);
    }
    I min0=INT64_MAX,min1=INT64_MAX;
    U c0=0,blocks=0,visits=0,hits=0;
    FILE*L=fopen(argv[2],"rb");assert(L);
    U w;I c;
    while(fread(&w,8,1,L)==1){
        assert(fread(&c,8,1,L)==1&&w<(1ULL<<54)&&legal(w)&&raw(w)==c);
        c0++;
        I val=corrected(w,c);
        keep(w,val);
        for(int j:{1,6})assert(corrected(transform(w,j),c)==val);
        min0=min(min0,val);
    }
    assert(feof(L)&&c0>0&&(cutoff!=1863400||c0==54995));fclose(L);
    U freebits=((1ULL<<54)-1)^edge;assert(popcount(freebits)==12);
    // For any negative edge occurrence, rotate its centre to the +x edge.
    // Unlike the GPU search, test BOTH signs of the vertical coordinate.
    for(auto [key,p]:price)if(p<0){
        blocks++;
        U need[156];int m=0;
        for(U a:rows)if(!(a&key))need[m++]=a;
        for(U a=0;a<4096;a++){
            visits++;
            U y=key|_pdep_u64(a,freebits);
            bool good=true;
            for(int i=0;i<m;i++)if(!(need[i]&y)){good=false;break;}
            if(!good)continue;
            hits++;
            I val=corrected(y,raw(y));
            keep(y,val);
            if(val<min1)min1=val;
        }
    }
    cout<<"low representatives "<<c0<<" minimum "<<min0<<"\n";
    cout<<"adverse projections "<<blocks<<" completions "<<visits<<" legal "<<hits<<" minimum "<<min1<<"\n";
    if(min(min0,min1)<floor){cerr<<"FAIL requested "<<floor<<"\n";return 6;}
    cout<<"PASS integer floor "<<floor<<"\n";
    if(record){
        ofstream out(argv[3]);assert(out);
        for(auto [w,c]:bank)out<<w<<" "<<c<<"\n";
        out.close();assert(out);
        cout<<"low corrected representatives "<<bank.size()<<"\n";
        for(int h:{10,100,1000,5000,10000,20000,50000,100000,200000,500000}){
            int cnt=0;
            for(auto [w,c]:bank)cnt+=c<floor+h;
            cout<<h<<":"<<cnt<<" ";
        }
        cout<<"\n";
    }
}
