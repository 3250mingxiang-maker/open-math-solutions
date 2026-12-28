// Heuristic discovery of overlap derivations. Every inference exported here
// is re-evaluated on signed words by the independent Python checker.
#include "consequences.cpp"
#include <queue>
#include <set>

namespace {
struct Shorter {
    bool operator()(const W &a, const W &b) const {
        return a.size() != b.size() ? a.size() > b.size() : a > b;
    }
};
struct Joins {
    unordered_map<W,pair<W,W>> parents;
    priority_queue<W,vector<W>,Shorter> pending;
    unordered_map<W,vector<W>> index;
    unordered_map<W,int> goals;
    int count = 0, entries = 0;
    int *out, capacity;
    void add(int n) {
        if (entries<capacity) out[entries]=n;
        entries++;
    }
    void write(const W &w) {
        add(int(w.size()));
        for (char t : w) add(int(t)-64);
    }
    void trace(const W &w, set<W> &seen, int &total) {
        if (!seen.emplace(w).second) return;
        const auto &p = parents.at(w);
        if (p.first.empty()) return;
        trace(canon(p.first),seen,total);
        trace(canon(p.second),seen,total);
        write(p.first);
        write(p.second);
        total++;
    }
    void export_hit(const W &w, int id) {
        add(id);
        int pos=entries, total=0;
        add(0);
        set<W> seen;
        trace(w,seen,total);
        if (pos<capacity) out[pos]=total;
        count++;
    }
    void step(const W &w, size_t width) {
        for (int order=0;order<2;order++) {
            W r = order ? rev(w) : w;
            for (size_t shift=0;shift<r.size();shift++) {
                W a = r.substr(shift)+r.substr(0,shift);
                for (size_t k=1;k<=a.size();k++) {
                    auto &partners=index[a.substr(0,k)];
                    for (const W &b : partners) {
                        if (a.size()+b.size()>width+2*k) continue;
                        if (k<a.size() && k<b.size() &&
                            (a[k]==b[k] || a.back()==b.back())) continue;
                        W z=canon(rev(a.substr(k))+b.substr(k));
                        if (z.empty() || parents.count(z)) continue;
                        parents.emplace(z,make_pair(a,b));
                        auto hit=goals.find(z);
                        if (hit!=goals.end()) {
                            export_hit(z,hit->second);
                            if (count>=12) return;
                        }
                        pending.emplace(z);
                    }
                    partners.push_back(a);
                }
            }
        }
    }
};
} // namespace

extern "C" EXPORT_FN int joins(int n, const char *text, int k, int *positive,
        int steps, int width, int cap, int *out) {
    try {
        auto words=parse(n,text);
        Joins j;
        j.out=out;
        j.capacity=cap;
        for (int i=0;i<k;i++) {
            auto &w=words.at(positive[i]);
            if (w.empty()) continue;
            if (j.parents.emplace(w,make_pair(W(),W())).second &&
                int(w.size())<=width+4) j.pending.emplace(w);
        }
        for (int i=1;i<n;i++)
            if (!j.parents.count(words[i])) j.goals.emplace(words[i],i);
        for (int t=0;t<steps && !j.pending.empty();t++) {
            auto next=j.pending.top();
            j.pending.pop();
            j.step(next,size_t(width));
            if (j.count && (j.count>=12 || t>=k || j.parents.size()>500)) break;
        }
        return j.entries;
    } catch (...) {
        return -1;
    }
}
