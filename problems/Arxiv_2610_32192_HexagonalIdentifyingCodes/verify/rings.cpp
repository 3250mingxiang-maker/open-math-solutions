// Necessary local consistency of stars with a prescribed score cutoff.
// Relative edges are numbered counterclockwise, 0 for east.
// An oriented star with its side zero pointing toward the center
// contributes an arc from its side 1 to its reversed side 5.
#include <algorithm>
#include <array>
#include <unordered_map>
#include <cstdint>
#include <bit>
#include <cstdlib>
#include <cassert>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <immintrin.h>
using namespace std;
#ifdef NDEBUG
#error "Assertions must be active"
#endif
using U=uint64_t;
struct Star{U word; int energy; int key[6];};
struct Arc{int from,to,star;};
vector<Star> V;
vector<vector<Arc>> graph;
vector<int> mu;
int perm[12][54];int h[42],v[42];U mask;
U lut[12][6][512];
U trans(U w,int i){
    U a=0;for(int j=0;j<6;j++)a|=lut[i][j][(w>>(9*j))&511];return a;
}
U rev(U w){U a=0;while(w){int j=countr_zero(w);w&=w-1;a|=1ULL<<h[v[j]];}return a;}
unordered_map<U,int> ids;
int id(U a){
    auto[it,added]=ids.emplace(a,(int)ids.size());return it->second;
}
void prepare(const char*name){
    ifstream f("stars.in");U x;
    for(int j=0;j<163;j++)f>>x;
    for(auto&p:perm)for(int&i:p)f>>i;assert(f);
    for(int i=0;i<12;i++)for(int j=0;j<6;j++)for(int k=1;k<512;k++)
        lut[i][j][k]=lut[i][j][k&(k-1)]|(1ULL<<perm[i][9*j+countr_zero(unsigned(k))]);
    ifstream q("prices.in");int floor,n;
    q>>floor>>n>>mask;for(int&i:h)q>>i;for(int&i:v)q>>i;assert(q);
    ifstream in(name);assert(in);Star s;
    while(in>>s.word>>s.energy){
        for(int i=0;i<6;i++)s.key[i]=id(_pext_u64(trans(s.word,(6-i)%6),mask));
        for(int i=0;i<6;i++)id(rev(_pext_u64(trans(s.word,i),mask)));
        V.push_back(s);
    }
    assert(in.eof()&&!V.empty());
    sort(V.begin(),V.end(),[](auto&a,auto&b){return a.energy<b.energy;});
    for(auto&s:V)for(int i=6;i<12;i++){
        U k=_pext_u64(trans(s.word,i),mask);id(k);id(rev(k));
    }
    size_t m=ids.size();mu.resize(m);
    vector<U> keys(m);for(auto [k,x]:ids)keys[x]=k;
    for(int i=0;i<(int)m;i++)mu[i]=id(rev(keys[i]));
    assert(ids.size()==m);
    for(int i=0;i<(int)m;i++)assert(mu[mu[i]]==i);
    graph.resize(m);
    for(int j=0;j<(int)V.size();j++){
        auto&s=V[j];bool symmetric=false;
        for(int i=6;i<12;i++)if(trans(s.word,i)==s.word)symmetric=true;
        for(int i=0;i<(symmetric?6:12);i++){
            U w=trans(s.word,i);
            int a=id(_pext_u64(w,mask));
            int b=id(_pext_u64(trans(w,5),mask));
            int c=id(_pext_u64(trans(w,1),mask));
            graph[mu[a]].push_back({b,mu[c],j});
        }
    }
    assert(ids.size()==m);
    cout<<"representatives "<<V.size()<<" overlap ids "<<m<<"\n"<<flush;
}
vector<unsigned char> active;
int work;
bool walk(const int*k,int j,int start,int z){
    if(j==6)return start==z;
    if(work>100000)return true; // Retain a difficult case, never delete it without proof.
    for(auto a:graph[k[j%6]]){
        ++work;
        if(!active[a.star] || (j>0&&a.from!=z))continue;
        if(walk(k,j+1,j?start:a.from,a.to))return true;
    }
    return false;
}
bool ring(const Star&s){
    int i0=0;int k[6];int best=2147483647;
    for(int i=0;i<6;i++){
        int n=0;
        for(auto a:graph[s.key[i]])if(active[a.star]&&++n>=best)break;
        if(!n)return false;
        if(n<best){best=n;i0=i;}
    }
    for(int j=0;j<6;j++)k[j]=s.key[(i0+j)%6];
    work=0;return walk(k,0,0,0);
}
void test(int cutoff){
    active.assign(V.size(),0);
    vector<int> remaining,next;
    for(int i=0;i<(int)V.size()&&V[i].energy<cutoff;i++){
        active[i]=1;remaining.push_back(i);
    }
    cout<<"cut "<<cutoff<<" initial "<<remaining.size()<<flush;
    int r=0;
    while(!remaining.empty()){
        next.clear();
        for(int i:remaining)if(ring(V[i]))next.push_back(i);
        ++r;cout<<" "<<next.size()<<flush;
        if(r<=32){
            ofstream file("core"+to_string(cutoff)+"_"+to_string(r)+".txt");
            for(int i:next)file<<V[i].word<<" "<<V[i].energy<<"\n";
            file.close();assert(file);
        }
        if(next.size()==remaining.size())break;
        for(int i:remaining)active[i]=0;
        for(int i:next)active[i]=1;
        swap(next,remaining);
    }
    if(remaining.empty())cout<<" empty radius "<<r<<" ball "<<1+3*r*(r+1);
    cout<<"\n"<<flush;
}
#ifndef RINGS_LIBRARY
int main(int argc,char**argv){
    if(argc<3)return 2;
    prepare(argv[1]);for(int j=2;j<argc;j++)test(atoi(argv[j]));
}
#endif
