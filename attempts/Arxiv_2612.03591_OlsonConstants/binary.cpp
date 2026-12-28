// Exhaustive maxima for F_2^r x C_q, specialized for the two missing order-192 types.
// Smaller products can also be run for independent tests.
// Usage: binary r q  (2^r q <= 192, 2^r <= 64, q = 3, 5 or 12).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#ifdef NDEBUG
#error "assertions required"
#endif
using namespace std;
using u64 = uint64_t;
constexpr int Max=192;
struct Bits { u64 w[3]; };
struct Point { int v,t; };
static int R,B,q,n,len;
static int rows[64],rev[128],depth,best;
static Point prefix[Max],answer[Max];
static u64 trials[Max],nodes[Max];
static bool bit(const Bits& s,int j){return (s.w[j>>6]>>(j%64))&1;}
static void put(Bits& s,int j){s.w[j>>6]|=u64(1)<<(j%64);}
static inline u64 exchangeBits(u64 x,int v) {
    if(v&1) x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
    if(v&2) x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);
    if(v&4) x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);
    if(v&8) x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);
    if(v&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);
    if(v&32)x=rotl(x,32);
    return x;
}
static inline Bits shift(const Bits& a,Point y){
    Bits b{};
    if(n==192){
        u64 x[3];
        for(int j=0;j<3;j++)x[j]=exchangeBits(a.w[j],y.v);
        int z=y.t*B,w=z>>6,r=z%64;
        for(int j=0;j<3;j++){
            b.w[(w+j)%3]=x[j]<<r;
            if(r)b.w[(w+j)%3]|=x[(j+2)%3]>>(64-r);
        }
    } else {
        // Scalar reference path for small tests.
        for(int z=0;z<n;z++) if(bit(a,z)) put(b,((z^y.v)+y.t*B)%n);
    }
    return b;
}
static inline bool extend(Bits s,Bits u,Point y,Bits& a,Bits& b){
    auto t=shift(s,y),v=shift(u,y);
    for(int j=0;j<3;j++){
        a.w[j]=s.w[j]|t.w[j];
        b.w[j]=(u.w[j]&~t.w[j])|(v.w[j]&~s.w[j]);
    }
    return b.w[0]|b.w[1]|b.w[2];
}

// Lexicographically greatest sequence of row masks in its orbit. The
// lexicographic comparison stops before any unknown row on the left.
// On the right, using zeros for the unknown bits gives a lower bound.
static inline bool canonical(int v){
    for(int p=1;p<=v;p<<=1){
        int block=v&-p;
        for(int w=block;w<block+p;w++){
#ifdef BASIC
            const int versions=1;
#else
            const int versions=(q==12?2:1);
#endif
            if(rows[p]<rows[w] || (versions==2 && rows[p]<rev[rows[w]])){
                if(p<v)return false;
            }
            for(int u=0;u<versions;u++){
                for(int j=0;j<p && p+j<v;j++){
                    int x=rows[w^j],other=(u?rev[x]:x);
                    if(rows[p+j]!=other){
                        if(rows[p+j]<other)return false;
                        break;
                    }
                }
            }
        }
    }
    return true;
}
static void visit(Bits s,Bits u,const Point* avail,int count,int last){
    if(depth>best){
        best=depth;
        copy(prefix,prefix+depth,answer);
        cerr<<"new maximum at least "<<best<<" after "<<nodes[depth]<<" previous nodes here\n";
    }
    if(depth+count<=best)return;
    nodes[depth]++;
    // New binary pivots cannot skip powers of two. Form the viable
    // list once, so the same individually impossible options can be
    // deleted from all children.
    int bound=last?int(bit_ceil(unsigned(last+1))):1;
    Point viable[Max];int l=0;
    Bits a,b;
    for(int j=0;j<count;j++){
        if(depth+l+count-j<=best)return;
        Point y=avail[j];
#ifndef BASIC
        if(q==12 && last>0 && y.v && y.t%2){
            if((y.t==1 || y.t==5) && !(rows[0]&(1<<5)))continue;
            if(y.t==3 && !(rows[0]&((1<<5)|(1<<3))))continue;
        }
#endif
        trials[depth]++;
        if(extend(s,u,y,a,b))viable[l++]=y;
    }
    for(int i=0;i<l && depth+l-i>best;i++){
        Point y=viable[i];int v=y.v, flag=1<<(q/2-y.t);
        if(v>bound)break;
#ifndef BASIC
        if(q==12 && v && y.t%2){
            if((y.t==1 || y.t==5) && !(rows[0]&(1<<5)))continue;
            if(y.t==3 && !(rows[0]&((1<<5)|(1<<3))))continue;
        }
        if(v && has_single_bit(unsigned(v)) && !rows[v] && q==12 && y.t>3)continue;
#endif
        rows[v]|=flag;
        if(canonical(v)){
            bool valid=extend(s,u,y,a,b);
            assert(valid);
            prefix[depth++]=y;
            visit(a,b,viable+i+1,l-i-1,v);
            depth--;
        }
        rows[v]^=flag;
    }
}
int main(int argc,char**argv){
    assert(argc==3);
    R=stoi(argv[1]);q=stoi(argv[2]);assert(0<=R && R<=6 && (q==3 || q==5 || q==12));
    B=1<<R;n=B*q;assert(n<=Max);
    Point avail[Max];
    Bits initial{};put(initial,0);
    for(int x=0;x<128;x++){
        rev[x]=q==12?0:x;
        if(q==12)for(int j=0;j<7;j++)if(x&(1<<j))rev[x]|=1<<(6-j);
    }
    for(int v=0;v<B;v++)for(int t=!v;t<=q/2;t++){
        Point y{v,t};avail[len++]=y;
        for(int z=0;z<n;z++){
            Bits one{};put(one,z);
            auto test=shift(one,y);
            assert(bit(test,(z%B^v)+B*((z/B+t)%q)));
            assert(popcount(test.w[0])+popcount(test.w[1])+popcount(test.w[2])==1);
        }
    }
    visit(initial,initial,avail,len,0);
    cout<<"{\"r\":"<<R<<",\"q\":"<<q<<",\"maximum\":"<<best<<",\"positions\":[";
    for(int j=0;j<best;j++)cout<<(j?",":"")<<"["<<answer[j].v<<","<<answer[j].t<<"]";
    cout<<"],\"trials\":[";
    for(int j=0;j<=best;j++)cout<<(j?",":"")<<trials[j];
    cout<<"],\"nodes\":[";
    for(int j=0;j<=best;j++)cout<<(j?",":"")<<nodes[j];
    cout<<"]}\n";
}
