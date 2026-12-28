
// Traverse weighted cyclic orders. A cycle of length l under an automorphism
// has events at a fixed offset in each block of C ticks (C = number of cycles).
// Every event for a selected position has mass l*C. Over a common period a
// set of j positions therefore has mean j. Start just before a minimum of
// cumulative mass minus j times elapsed time. All prefixes have mean >= j.
// Rotating by whole blocks is the automorphism. We may assume the start is
// at the representative of one of the cycles.
struct Event {int at, weight, label;};
static Event eventList[N];
static int placed[K+1];
static int boundBy[K+1][K+1];
static int cycleCount;
static vector<vector<int>> makeCycles(const vector<int>& perm) {
    vector<vector<int>> cycles;
    Mask done={};
    for(int i=0;i<num;i++)if(!has(done,i)){
        vector<int> cyc;
        int current=i;
        do {
            assert(!has(done,current)); setbit(done,current);
            cyc.push_back(current);
            current=perm[current];
        }while(current!=i);
        cycles.push_back(cyc);
    }
    return cycles;
}
// Composition preserves the automorphism property. The permutation only
// affects work, not the decision. Prefer long cycles with few short ones.
static vector<vector<int>> pickCycles(unsigned seed) {
    vector<int> perm(num);
    iota(perm.begin(),perm.end(),0);
    auto best=makeCycles(perm);
    if(generators.empty())return best;
    uint32_t key=seed;
    for(int j=0;j<1024;j++){
        key=mix(key+1);
        const auto& gen=generators[key%generators.size()];
        for(auto& y:perm)y=gen[y];
        auto cand=makeCycles(perm);
        if(cand.size()<best.size())best=move(cand);
        if(best.size()==1)break;
    }
    return best;
}

static int switchDepth=0;
static bool finishOrder(int r,Vec S,Vec U,const Index* list,int count,int lo,int hi){
    if(count<lo-r)return false;
    calls[r]++;
    const int next=r+1;
    const int lim=boundBy[next][hi];
    Index available[N];
    Item temp[N];
    int stack=0;
    for(int j=0;j<count;j++){
        if(stack+count-j<lo-r)return false;
        int i=list[j];
        steps[next]++;
        auto T=movev(S,i), all=S|T;
        int s=sizev(all);
        if(s>lim) continue;
        auto unique=uniquev(S,U,T,i);
        if(!anyv(unique)) continue;
        if(s<=f[next]){
            chosen[r]=i;found=next;found_size=s;return true;
        }
        temp[stack++]={Index(i),Index(s)};
    }
    if(stack>=lo-r){
        sort(temp,temp+stack,[](Item a,Item b){return a.c<b.c;});
        for(int j=0;j<stack;j++){
            auto [i,s]=temp[j];
            available[j]=i;
            if(j < max(lo-next,need[next][s]))continue;
            chosen[r]=i;
            auto t=movev(S,i);
            if(finishOrder(next,S|t,uniquev(S,U,t,i),available,j,max(lo,next+need[next][s]),hi))return true;
        }
    }
    return false;
}
static bool visit(int r,Vec S,Vec U,int lo,int hi,int cash,int due){
    if(r==switchDepth){
        Index available[N];
        int count=0;
        for(int i=placed[r-1]+1;i<num;i++)available[count++]=eventList[i].label;
        return finishOrder(r,S,U,available,count,lo,hi);
    }
    calls[r]++;
    int next=r+1;
    // A first occurrence is either selected here or absent from the set.
    for(int idx=placed[r-1]+1;idx<=num-(lo-r);idx++){
        const auto& pt=eventList[idx];
        while(due<=pt.at){
            hi=min(hi,cash/due);
            if(hi<lo)return false;
            int later=N*N+1;
            for(int i=0;i<r;i++){
                const auto& old=eventList[placed[i]];
                int gap=due-old.at;
                int when=old.at+(gap/old.weight+1)*old.weight;
                if(when-old.weight==due)cash+=old.weight;
                later=min(later,when);
            }
            due=later;
        }
        if(hi*pt.at>cash){
            if(lo*pt.at>cash)return false;
            hi=cash/pt.at;
        }
        steps[next]++;
        int x=pt.label;
        auto T=movev(S,x), all=S|T;
        int s=sizev(all);
        if(s>boundBy[next][hi])continue;
        auto unique=uniquev(S,U,T,x);
        if(!anyv(unique))continue;
        chosen[r]=x;
        if(s<=f[next]){found=next;found_size=s;return true;}
        int low=max(lo,next+need[next][s]);
        assert(low<=hi);
        if(num-idx-1>=low-next){
            placed[r]=idx;
            if(visit(next,all,unique,low,hi,cash+pt.weight,min(due,pt.at+pt.weight)))return true;
        }
    }
    return false;
}
static bool rotateSolve(unsigned seed){
    auto cycles=pickCycles(seed);
    if(seed) sort(cycles.begin(),cycles.end(),[=](const auto& a,const auto& b){
        return mix(seed^a.front())<mix(seed^b.front());
    });
    int C=cycles.size();
    cycleCount=C;
    if(policy==4 && moduli.size()>1 && C>=18) {policy=1;return solve();}
    for(int r=1;r<=goal;r++){
        int cap=0;
        for(int j=r;j<=goal;j++)boundBy[r][j]=cap=max(cap,f[j]-f[j-r]);
    }
    for(int a=0;a<C;a++){
        int used=0;
        for(int b=0;b<C;b++){
            const auto& cycle=cycles[b];
            int len=cycle.size();
            for(int t=0;t<len;t++){
                int tt=t+(b<a);
                eventList[used++]={C*tt+b-a,C*len,cycle[tt%len]};
            }
        }
        sort(eventList,eventList+num,[](auto x,auto y){return x.at<y.at;});
        assert(used==num&&eventList[0].at==0);
        for(int j=1;j<num;j++)assert(eventList[j-1].at<eventList[j].at&&eventList[j].at<N*N);
        placed[0]=0;
        chosen[0]=eventList[0].label;
        auto start=bitv(0)|bitv(reps[chosen[0]]);
        if(visit(1,start,start,3,goal,eventList[0].weight,eventList[0].weight))return true;
    }
    return false;
}
