// Independent construction of the unconditional support table in effective.md.
// This uses forward multiples for the word layers and scans all possible h
// to bound the kernel occupancy at smaller orders.
#ifdef NDEBUG
#error "assertions required"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Integer = int64_t;

static Integer ceiling(Integer a, Integer b) {
    assert(a >= 0 && b > 0);
    return a/b + (a%b != 0);
}

static Integer wordBound(Integer lower,Integer directions,Integer slope) {
    // Calculate the two quadratic minima without the closed-form C_j.
    Integer size = directions, loss = 1, pieces = 1;
    while(size < 2*lower) {
        loss += size;
        size += slope;
        ++pieces;
    }
    Integer first = ceiling(loss, pieces*pieces);
    if(lower*pieces > loss)
        first = ceiling(lower*lower,2*pieces*lower-loss);
    Integer answer = min(first,ceiling(loss+size,(pieces+1)*(pieces+1)));
    if(2*lower <= directions) {
        Integer num = lower*(directions-lower);
        answer = max(answer,min(ceiling(directions+1,4),ceiling(num,directions-1)));
    }
    return answer;
}

int main() {
    vector<Integer> y{1,2,4}, capacity(1001);
    for(int k=3;k<=1000;++k){
        int h=k-1;
        for(int j=1;j<=h/2;++j) {
            Integer need=y.at(j);
            if(h<=128) need=max<Integer>(need,(j*j)/2+2-(j==4 || j==7));
            if(need<=h) capacity[h]=j;
        }
        assert(capacity[h]>=capacity[h-1]);
        Integer result=1+k*(k+1)/2, invol=0;
        while(invol<k && ((Integer(1)<<(invol+1))*(k-invol))<result)++invol;
        Integer removed=0;
        for(int left=k;left>=2;--left){
            result=min(result,removed+2*y[left-1]);
            Integer directions=2*left+1-min<Integer>(invol,left);
            Integer slope=ceiling(2*directions,3);
            Integer alt=2*left;
            for(int a=1;a<left;++a)
                alt=min(alt,2*(left-capacity[a]));
            slope=max(slope,alt-min<Integer>(left,invol));
            Integer smallSide=2;
            if(left<k)smallSide=min(y[left]-2,removed+2);
            removed+=wordBound(smallSide,directions,slope);
        }
        result=min(result,removed+2);
        y.push_back(max(y.back()+1,result));
    }
    for(int k=0;k<=1000;++k){
        assert(5*(y[k]-1)>=k*k);
        if(k>=96)assert(4*y[k]>k*(k+1));
        if(k)cout << ',';
        cout << y[k];
    }
}
