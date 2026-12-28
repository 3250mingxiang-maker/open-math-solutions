// Ascending-length overlap search in the order used by portable.slow_refine.
// The last move is exported together with every internal dependency.
#include "short_joins.cpp"
#include <iterator>
#include <numeric>
#include <tuple>
namespace {
struct Item {
    W word;
    vector<int> facts;
    W x,y;
};
struct Ref {
    int id;
    W rot;
};
struct Round {
    unordered_map<W,int> keys;
    vector<pair<int,vector<Ref>>> groups;
    vector<Item> next;
    unordered_map<W,int> live;
    void index(const W &w,int id) {
        if (w.size()>24) return;
        vector<W> rotations;
        for (const W &u : {w,rev(w)})
            for (size_t i=0;i<w.size();i++)
                rotations.push_back(u.substr(i)+u.substr(0,i));
        sort(rotations.begin(),rotations.end());
        rotations.erase(unique(rotations.begin(),rotations.end()), rotations.end());
        for (const W &r: rotations) {
            for (int k=1;k<=int(r.size());k++) {
                if (k*2<int(r.size())-3 && k<3) continue;
                auto result = keys.emplace(r.substr(0, k),int(groups.size()));
                if (result.second) groups.push_back({k,{}});
                groups[result.first->second].second.push_back({id,r});
            }
        }
    }
    bool step(Joins &join, vector<Item>& chosen, int rnd) {
        for (int j=0;j<int(chosen.size());j++) index(chosen[j].word,j);
        int width=max(9, min(16,5+rnd));
        for (auto &item:groups) {
            size_t k=item.first;
            auto &pool=item.second;
            for (int i=0;i<int(pool.size());i++) {
                const W &a=pool[i].rot;
                for (int j=i+1;j<int(pool.size());j++) {
                    const W &b=pool[j].rot;
                    if (a.size()+b.size() > size_t(width)+2*k) continue;
                    if (k<a.size() && k<b.size() &&
                        (a[k]==b[k] || a.back()==b.back())) continue;
                    W z=canon(a.substr(k)+rev(b.substr(k)));
                    auto hit=join.goals.find(z);
                    if (hit!=join.goals.end()) {
                        join.parents.emplace(z,make_pair(a,b));
                        join.export_hit(z,hit->second);
                        return true;
                    }
                    if (z.empty() || join.parents.count(z)) continue;
                    auto &p=chosen[pool[i].id].facts;
                    auto &q=chosen[pool[j].id].facts;
                    auto old=live.find(z);
                    if (old!=live.end() && next[old->second].facts.size()<=max(p.size(), q.size())) continue;
                    vector<int> facts;
                    set_union(p.begin(),p.end(),q.begin(),q.end(),back_inserter(facts));
                    if (old==live.end()) {
                        live.emplace(z,int(next.size()));
                        next.push_back({z,move(facts),a,b});
                    } else if (next[old->second].facts.size()>facts.size())
                        next[old->second]={z,move(facts),a,b};
                }
            }
        }
        vector<int> order(next.size());
        iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int i,int j){
            auto &a=next[i]; auto &b=next[j];
            return make_pair(a.word.size(),a.facts.size()) < make_pair(b.word.size(),b.facts.size());
        });
        for (int i=0;i<min(int(order.size()),60);i++) {
            auto &n=next[order[i]];
            join.parents.emplace(n.word,make_pair(n.x,n.y));
            chosen.push_back(move(n));
        }
        return order.empty() || chosen.size()>500;
    }
};
}
extern "C" EXPORT_FN int ordered(int n,const char *text,int k,int *positive,int cap,int *out) {
    try {
        auto words=parse(n,text);
        Joins join;
        join.out=out;
        join.capacity=cap;
        vector<Item> present;
        for (int i=0;i<k;i++) {
            auto &w=words.at(positive[i]);
            if (!w.empty() && join.parents.emplace(w,make_pair(W(),W())).second)
                present.push_back({w,{positive[i]},W(),W()});
        }
        for (int i=1;i<n;i++)
            if (!join.parents.count(words[i])) join.goals.emplace(words[i],i);
        for (int it=0;it<24;it++) {
            Round walk;
            if(walk.step(join,present,it)) break;
        }
        return join.entries;
    } catch (...) {
        return -1;
    }
}
