/* On-demand group consequences for marked arrays. Discovery only.
   Build equilateral implications for rotations sharing a long path.
   A shorter derived relation can be reused with entirely different parents. */
#include "consequences.cpp"
#include <array>
#include <tuple>
#include <queue>
#include <set>
using namespace std;
using Edge = array<int,5>; // i,rotation, j,rotation, derived word
struct Bridge {
    struct Face { int parent, rot; W word; };
    vector<W> words;
    unordered_map<W,int> ids;
    vector<Edge> steps;
    int nbase;
    int add(const W &w){
        auto r=ids.emplace(w,(int)words.size());
        if(r.second)words.push_back(w);
        return r.first->second;
    }
    Bridge(int n,const char* text) : nbase(n) {
        for(const auto &w:parse(n,text))add(w);
    }
    struct Check {
        Bridge& b;
        vector<int> orig;
        unordered_map<W,int> index;
        vector<vector<Face>> groups;
        struct T { W w; int x,r,y,s,depth; };
        vector<T> nodes;
        vector<int> trace;
        unordered_map<W,int> seen;
        vector<vector<int>> todo;
        int width,level,total=0;
        Check(Bridge& base,int k,const int* pos,int lim,int d): b(base),orig(b.words.size(),0),todo(256),width(lim),level(d) {
            for(int t=0;t<k;t++){
                int i=pos[t]; orig[i]=1;
                if(!i)continue;
                const W &w=b.words[i];
                if(!seen.emplace(w,(int)nodes.size()).second)continue;
                todo[0].push_back((int)nodes.size());
                nodes.push_back({w,-1,0,-1,0,0});
                trace.push_back(i);
            }
        }
        int save(int u) {
            if(trace[u]>=0)return trace[u];
            auto &r=nodes[u];
            int i=save(r.x),j=save(r.y),z=b.add(r.w);
            b.steps.push_back({i,r.r,j,r.s,z});
            return trace[u]=z;
        }
        bool run(int maxnodes,int maxhits){
            for(int ord=0;ord<256;ord++){
                while(!todo[ord].empty()){
                    int u=todo[ord].back(); todo[ord].pop_back();
                    if(++total>maxnodes || (ord>0 && !b.steps.empty() && (int)b.steps.size()>=maxhits))return !b.steps.empty();
                    const W source=nodes[u].w;
                    for(int turn=0;turn<2;turn++){
                        W w=turn?rev(source):source;
                        for(int start=0;start<(int)w.size();start++){
                            W r=w.substr(start)+w.substr(0,start);
                            int rot=start+turn*(int)w.size();
                            int n=(int)r.size();
                            for(int t=n;t>=1;--t){
                                if(n-t>width)continue;
                                auto it=index.emplace(r.substr(0,t),(int)groups.size());
                                if(it.second)groups.emplace_back();
                                auto &g=groups[it.first->second];
                                for(const auto &a:g){
                                    const W &s=a.word;
                                    int m=(int)s.size(),l=m+n-2*t;
                                    if(!l || l>width)continue;
                                    if(t<n && t<m && (r[t]==s[t]||r.back()==s.back()))continue;
                                    int v=a.parent;
                                    int d=1+max(nodes[u].depth,nodes[v].depth);
                                    if(d>level)continue;
                                    W z=canon(r.substr(t)+rev(s.substr(t)));
                                    if(z.empty()||seen.count(z))continue;
                                    auto hit=b.ids.find(z);
                                    bool goal=hit!=b.ids.end() && hit->second<(int)orig.size() && !orig[hit->second];
                                    if(!goal && (d==level||(int)nodes.size()>5000))continue;
                                    int id=(int)nodes.size();
                                    seen.emplace(z,id);
                                    nodes.push_back({z,u,rot,v,a.rot,d});
                                    trace.push_back(-1);
                                    if(goal) {
                                        save(id);
                                        if((int)b.steps.size()>=maxhits)return true;
                                    }
                                    int cost=min(255,2*d+int(z.size())*3);
                                    todo[max(ord,cost)].push_back(id);
                                }
                                g.push_back({u,rot,r});
                            }
                        }
                    }
                }
                if(!b.steps.empty())return true;
            }
            return false;
        }
    };
};
extern "C" EXPORT_FN Bridge* bridge_init(int n,const char* text){return new Bridge(n,text);}
extern "C" EXPORT_FN void bridge_free(Bridge* b){delete b;}
extern "C" EXPORT_FN int bridge_run(Bridge* b,int k,int* pos,int width,int depth,int visits,int maxhits,int cap,int* out){
    b->steps.clear();
    Bridge::Check c(*b,k,pos,width,depth);
    c.run(visits,maxhits);
    if((int)b->steps.size()>cap)return -1;
    int j=0;
    for(auto &e:b->steps) for(int t:e)out[j++]=t;
    return (int)b->steps.size();
}
