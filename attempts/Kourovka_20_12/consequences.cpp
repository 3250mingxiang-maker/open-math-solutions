// One-relator implications for the anchored search. Each literal passed in
// represents the vanishing of a group word. Letters are encoded as 64 +/- i.
#include <string>
#include <vector>
#include <algorithm>
#include <map>
#include <unordered_map>
#include <cstdint>
#include <cstring>
#ifdef _WIN32
#define EXPORT_FN __declspec(dllexport)
#else
#define EXPORT_FN
#endif
using namespace std;
using W=string;
static char inv(char c) {return char(128-c);}
static W rev(const W &s) {
    W w(s.rbegin(),s.rend());
    for(auto &x:w) x=inv(x);
    return w;
}
static void append(W& t, char c) {
    if(!t.empty() && t.back()==inv(c)) t.pop_back();
    else t+=c;
}
static W canon(const W& in) {
    W a;
    for(char c:in)append(a,c);
    size_t l=0,r=a.size();
    while(l<r && a[l]==inv(a[r-1])) {l++;r--;}
    if(l==r)return W();
    W p=a.substr(l,r-l);
    for(size_t d=1;d<=p.size()/2;d++)
        if(p.size()%d==0 && p.compare(d,W::npos,p,0,p.size()-d)==0) {
            p.resize(d);break;
        }
    W best=p;
    size_t n=p.size();
    for(const W& q : {p+p, rev(p+p)}) {
        for(size_t i=0;i<n;i++)
            if(q[i]<=best[0] && q.compare(i,n,best)<0) best=q.substr(i,n);
    }
    return best;
}
struct Rule {
    char x=0;
    W rep,op;
    bool make(const W &w) {
        for(size_t j=0;j<w.size();j++) {
            char c=w[j];
            if(count(w.begin(),w.end(),c)+count(w.begin(),w.end(),inv(c))==1) {
                x=c;
                op=w.substr(j+1)+w.substr(0,j);
                rep=rev(op);
                return true;
            }
        }
        return false;
    }
    W apply(const W &s) const {
        W out;
        bool sub=false;
        for(char c:s) {
            if(c==x || c==inv(x)) {
                sub=true;
                for(char b:(c==x?rep:op))append(out,b);
            } else append(out,c);
        }
        return sub?canon(out):s;
    }
};
static vector<W> parse(int n,const char *text) {
    vector<W> ws(n);
    for(auto &w:ws) {w=text;text+=w.size()+1;}
    return ws;
}
extern "C" EXPORT_FN int implications(int n,const char *text,int cap,int* out){
    auto ws=parse(n,text);
    int num=0;
    auto add=[&](int i,int j,int k){
        if(num<cap) {
            out[3*num]=-i;
            out[3*num+1]=-j;
            out[3*num+2]=k;
        }
        num++;
    };
    for(int i=1;i<n;i++) {
        Rule rule;
        if(!rule.make(ws[i]))continue;
        unordered_map<W,int> classes;
        classes.reserve(n);
        for(int j=0;j<n;j++) {
            if(i==j)continue;
            W t=rule.apply(ws[j]);
            auto ins=classes.emplace(t,j);
            if(!ins.second) {
                int k=ins.first->second;
                add(i,k,j);
                if(k)add(i,j,k);
            }
        }
    }
    return num;
}
// Try short eliminations in different orders. For an elimination chain P,
// a base word z which reduces to the empty word gives P -> z.  Two words
// with identical images give P -> (z <-> w). P contains the ORIGINAL
// indices of all pivots used in that chain.
struct Batch {
    vector<W> ws;
    vector<int> pos;
    vector<int> premise;
    vector<int> recorded;
    int *out,used=0,cap;
    void consequence(int dest,int extra){
        if(recorded[dest] || used+3+(int)premise.size()>cap)return;
        recorded[dest]=1;
        out[used++]=dest;
        out[used++]=(int)premise.size()+(extra?1:0);
        for(auto x:premise)out[used++]=x;
        if(extra)out[used++]=extra;
    }
    void step(const vector<W>& source,int depth,int salt) {
        vector<pair<int,int>> cand;
        int offset=0;
        for(int i:pos) {
            auto &w=source[i]; Rule rule;
            if(!w.empty() && w.size()<24 && rule.make(w))
                cand.emplace_back(int(w.size()),i);
        }
        if(cand.empty())return;
        sort(cand.begin(),cand.end());
        // salt changes the first elimination only.
        if(depth==0)offset=salt;
        if(offset>=(int)cand.size())return;
        int pick=cand[offset].second;
        Rule rule;
        if(!rule.make(source[pick]))return;
        premise.push_back(pick);
        vector<W> next(source.size());
        unordered_map<W,int> known;
        known.reserve(pos.size()+1);
        known.emplace(W(),0);
        for(int i:pos) {
            next[i]=rule.apply(source[i]);
            known.emplace(next[i],i);
        }
        for(size_t i=1;i<next.size();i++) {
            if(recorded[i])continue;
            next[i]=rule.apply(source[i]);
            auto it=known.find(next[i]);
            if(it!=known.end())consequence((int)i,it->second);
        }
        if(!used && depth<6)step(next,depth+1,0);
        premise.pop_back();
    }
};
extern "C" EXPORT_FN int batch(int n,const char *text,int k,int *indices,int cap,int *out){
    Batch b;
    b.ws=parse(n,text);
    b.pos.assign(indices,indices+k);
    b.recorded.resize(n);
    for(auto p:b.pos)b.recorded[p]=1;
    b.out=out;b.cap=cap;
    for(int j=0;j<k && !b.used;j++)b.step(b.ws,0,j);
    return b.used;
}
