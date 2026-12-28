// Search only for a set of size goal, after proving the profile through
// smallLimit. Bounds follow from completing the set to a minimal zero sum.
static int hard[K+1],soft[K+1],front_switch;
static bool use_pair;

static bool finishFixed(int r,Vec S,Vec U,const Index* list,int count,
                        bool marked,bool weak){
    int left=goal-r;
    if(count<left)return false;
    calls[r]++;
    int next=r+1;
    int cap=marked?hard[next]:soft[next];
    int boundary=hard[next];
    Item tmp[N]; int len=0;
    bool hasStrong=false;
    for(int j=0;j<count;j++){
        if(len+count-j<left)return false;
        int i=list[j];
        steps[next]++;
        auto T=movev(S,i),V=S|T;
        int a=sizev(V);
        if(a>cap)continue;
        auto unique=uniquev(S,U,T,i);
        if(!anyv(unique))continue;
        if(next==goal){
            chosen[r]=i;found=next;found_size=a;
            return true;
        }
        tmp[len++]={Index(i),Index(a)};
        if(a<=boundary)hasStrong=true;
    }
    if(len<left||!hasStrong)return false;
    Index pass[N];
    if(weak){
        // A completion requires a repeated term outside the current
        // prefix. Try each possible repeated term next, ignoring order.
        assert(!marked);
        for(int j=0;j<len;j++)if(tmp[j].c<=boundary){
            int i=tmp[j].x;
            int size=0;
            for(int k=0;k<len;k++)if(k!=j&&(!use_pair||has(good[i],tmp[k].x)))pass[size++]=tmp[k].x;
            if(size<left-1)continue;
            chosen[r]=i;
            auto T=movev(S,i);
            if(finishFixed(next,S|T,uniquev(S,U,T,i),pass,size,true,false))return true;
        }
    }else{
        sort(tmp,tmp+len,[](Item p,Item q){return p.c<q.c;});
        for(int j=left-1;j<len;j++){
            int i=tmp[j].x;
            int size=0;
            for(int k=0;k<j;k++)if(!use_pair||has(good[i],tmp[k].x))pass[size++]=tmp[k].x;
            if(size<left-1)continue;
            chosen[r]=i;
            auto T=movev(S,i);
            if(finishFixed(next,S|T,uniquev(S,U,T,i),pass,size,marked,tmp[j].c>boundary))return true;
        }
    }
    return false;
}
static bool visitFixed(int r,Vec S,Vec U,int cash,int due){
    const int next=r+1;
    if(r==front_switch){
        Index list[N];int len=0;
        for(int j=placed[r-1]+1;j<num;j++)list[len++]=eventList[j].label;
        return finishFixed(r,S,U,list,len,false,sizev(S)>hard[r]);
    }
    calls[r]++;
    for(int a=placed[r-1]+1;a<=num-(goal-r);a++){
        auto& pt=eventList[a];
        while(due<=pt.at){
            if(cash<goal*due)return false;
            int later=N*N+1;
            for(int i=0;i<r;i++){
                auto &old=eventList[placed[i]];
                int gap=due-old.at;
                int when=old.at+(gap/old.weight+1)*old.weight;
                if(when-old.weight==due)cash+=old.weight;
                later=min(later,when);
            }
            due=later;
        }
        if(cash<goal*pt.at)return false;
        int i=pt.label;
        steps[next]++;
        auto T=movev(S,i),V=S|T;
        int a1=sizev(V);
        if(a1>soft[next])continue;
        auto unique=uniquev(S,U,T,i);
        if(!anyv(unique))continue;
        chosen[r]=i;placed[r]=a;
        if(visitFixed(next,V,unique,cash+pt.weight,min(due,pt.at+pt.weight)))return true;
    }
    return false;
}
static bool fixed(unsigned seed,int smallLimit,bool pairSolve){
    front_switch=8;
    assert(3<=front_switch&&front_switch<goal);
    auto lower=[&](int a){return a<=smallLimit?f[a]:a;};
    for(int j=1;j<=goal;j++){
        soft[j]=n-lower(goal-j);
        hard[j]=min(soft[j],n+1-lower(goal+1-j));
        assert(hard[j]<=soft[j]);
    }
    auto cycles=pickCycles(seed);
    if(seed)sort(cycles.begin(),cycles.end(),[=](const auto& a,const auto& b){
        return mix(seed^a.front())<mix(seed^b.front());
    });
    int C=cycles.size();
    cycleCount=C;
    use_pair=pairSolve||(C>=18&&moduli.size()>1);
    if(use_pair){
        for(int i=0;i<num;i++){
            if(root(pairID(i,i))!=pairID(i,i))continue;
            for(int j=i+1;j<num;j++){
                int d=pairID(i,j);
                if(root(d)!=d)continue;
                Index list[N];int l=0;
                for(int x=num-1;x>j;x--)
                    if(root(pairID(i,x))>=d&&root(pairID(j,x))>=d)list[l++]=x;
                if(l<goal-2)continue;
                for(int a=0;a<l;a++){
                    int x=list[a];good[x]={};
                    for(int b=0;b<l;b++)if(a!=b&&root(pairID(x,list[b]))>=d)setbit(good[x],list[b]);
                }
                chosen[0]=i;chosen[1]=j;
                auto base=bitv(0)|bitv(reps[i])|bitv(reps[j])|bitv(plusg[reps[i]][reps[j]]);
                if(finishFixed(2,base,base,list,l,false,false))return true;
            }
        }
        return false;
    }
    for(int a=0;a<C;a++){
        int used=0;
        for(int b=0;b<C;b++){
            const auto& cycle=cycles[b];
            int len=cycle.size();
            for(int j=0;j<len;j++){
                int tick=j+(b<a);
                eventList[used++]={C*tick+b-a,C*len,cycle[tick%len]};
            }
        }
        sort(eventList,eventList+num,[](const auto& x,const auto& y){return x.at<y.at;});
        assert(used==num&&eventList[0].at==0);
        placed[0]=0;
        chosen[0]=eventList[0].label;
        auto start=bitv(0)|bitv(reps[chosen[0]]);
        if(visitFixed(1,start,start,eventList[0].weight,eventList[0].weight))return true;
    }
    return false;
}
