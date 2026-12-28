// Independent check of the first ring deletion. No side rotations in the
// compatibility test. Translations preserve lexicographic order on overlaps.
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <immintrin.h>
using namespace std;
#ifdef NDEBUG
#error "Keep assertions enabled"
#endif
using U=uint64_t;
U M[6],lut[12][6][512];
U rot(U w,int t){
    U r=0;
    for(int i=0;i<6;i++)r|=lut[t][i][(w>>(9*i))&511];
    return r;
}
// A positive answer of the bit filter only causes extra work. Every
// surviving comparison is made again with the entire 42-bit key.
struct Filter{
    vector<U> bits;
    Filter():bits(1<<21,0){}
    void add(U v){
        U h=v*0x96de1b173f119089ULL>>37;
        bits[h>>6]|=1ULL<<(h&63);
    }
    bool has(U v){
        U h=v*0x96de1b173f119089ULL>>37;
        return (bits[h>>6]>>(h&63))&1;
    }
};
Filter seen[6],needed[6];
using List=vector<U>;
unordered_map<U,List> candidates[6];
bool possible(U w){
    const List* side[6];int k=0;
    for(int i=0;i<6;i++){
        auto&a=candidates[i].at(_pext_u64(w,M[i]));
        if(a.empty())return false;
        side[i]=&a;if(a.size()<side[k]->size())k=i;
    }
    for(U x:*side[k]){
        unordered_set<U> live,next;
        live.insert(_pext_u64(x,M[(k+2)%6]));
        for(int l=1;l<6&&!live.empty();l++){
            int j=(k+l)%6;
            next.clear();
            for(U y:*side[j]){
                if(live.count(_pext_u64(y,M[(j+4)%6])))next.insert(_pext_u64(y,M[(j+2)%6]));
            }
            live.swap(next);
        }
        if(live.count(_pext_u64(x,M[(k+4)%6])))return true;
    }
    return false;
}
int main(){
    for(U&m:M){cin>>m;assert(cin&&popcount(m)==42);}
    ifstream f("stars.in");U x;for(int i=0;i<163;i++)f>>x;
    for(auto &a:lut){
        int order[54];for(int&j:order)f>>j;
        for(int i=0;i<6;i++)for(int j=1;j<512;j++)
            a[i][j]=a[i][j&(j-1)]|(1ULL<<order[9*i+countr_zero((unsigned)j)]);
    }
    assert(f);
    ifstream bank("replay_bank.txt");int c;vector<U> V,S;
    while(bank>>x>>c)V.push_back(x);
    assert(bank.eof()&&V.size()==4571712);
    for(U w:V)for(int t=0;t<12;t++){
        U y=rot(w,t);
        for(int j=0;j<6;j++)seen[j].add(_pext_u64(y,M[(j+3)%6]));
    }
    for(U w:V){
        bool good=true;
        for(int i=0;i<6&&good;i++)good=seen[i].has(_pext_u64(w,M[i]));
        if(!good)continue;
        S.push_back(w);
        for(int j=0;j<6;j++){
            U v=_pext_u64(w,M[j]);needed[j].add(v);candidates[j][v];
        }
    }
    cout<<"potential centers "<<S.size()<<endl;
    for(U w:V)for(int t=0;t<12;t++){
        U y=rot(w,t);
        for(int j=0;j<6;j++){
            U v=_pext_u64(y,M[(j+3)%6]);
            if(!needed[j].has(v))continue;
            auto it=candidates[j].find(v);
            if(it!=candidates[j].end())it->second.push_back(y);
        }
    }
    ifstream core("core6750000_1.txt");unordered_set<U>A;
    while(core>>x>>c)A.insert(x);assert(core.eof()&&A.size()==2993);
    int cnt=0;
    for(U w:S)if(possible(w)){
        assert(A.count(w));cnt++;
    }
    cout<<"step 1 input "<<V.size()<<" physical supports "<<cnt<<" retained "<<A.size()<<endl;
}
