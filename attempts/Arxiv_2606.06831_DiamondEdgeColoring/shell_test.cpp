#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <sstream>
#include <string>
using namespace std;
int d,M,mu,L,Z,T;
vector<int> ts;
int budget(int t){return t*(d-2*t)-2;}
int cap(int m){
    int r=mu;
    for(int a:ts)if(budget(a)>=m*(M-a-mu))r=max(r,a+mu);
    return r;
}
bool check(int k,int alpha,bool deep,bool verbose){
    int TC=cap(2),TP=cap(1),D=deep?1:0;
    for(int t:ts){
        int s=M-t;
        for(int Y=0;k*Y<d;Y++)
        for(int X=max(deep?0:Z,Y-t);X<=min(Y+t,d);X++)
        for(int c=max({0,X-t,Y-t,X+Y-M+mu});c<=min({X,Y,s-2});c++){
            int p=X+Y-2*c, r=s-c-2, o=max(0,M-TC-c-p);
            for(int j=0;j<=r && k*Y+alpha*j<d;j++){
                int h=r-j;
                int O=max({0,L-c-p,mu-1-D});
                int extra=max(0,c*(2*t-p-TC+2)+j*max(0,L-p-O));
                int loss=max(mu,X+j*D)+max(mu,Y+j)+c*max(mu,2+o)+j*(1+D+O)
                    +h*mu+p*(h+1)+p*max(0,j+1-TP)+extra;
                if(loss>budget(t))continue;
                int Qmax=budget(t)-loss+extra+j*O;
                int rm=0;
                for(int a:ts){
                    if(budget(a)<M-a-mu)continue;
                    int gap=d-a-mu-c-p, cr=a+mu-1;
                    if(gap>0)cr=min(cr,mu+(budget(a)-(M-a-mu)+Qmax)/gap);
                    rm=max(rm,cr);
                }
                loss+=p*(max(0,j-rm)-max(0,j+1-TP));
                if(loss>budget(t))continue;
                int pxmin=deep?max(0,(d-k*X+alpha-1)/alpha-j):0;
                if(pxmin>t-X+c)continue;
                int pymax=min(t-Y+c,(d-1-k*Y)/alpha-j);
                for(int b=pxmin;b<=t-X+c+pymax;b++){
                    int py=max(0,b-(t-X+c));
                    int plus=(deep?b:py)+h*min(b,max(0,Z-mu))
                        +max(0,c*(2*t-p-b)-extra)
                        +c*max(0,M-c-p-j-b-max(mu,2+o));
                    if(loss+plus<=budget(t)){
                        if(verbose)cout<<" bad "<<deep<<": tXYcjhB "<<t<<' '<<X<<' '<<Y<<' '<<c<<' '<<j<<' '<<h<<' '<<b<<" D "<<loss+plus<<'/'<<budget(t);
                        return false;
                    }
                }
            }
        }
    }
    return true;
}
int main(){
 string line;
 while(getline(cin,line)){
    istringstream in(line);int l,l0;
    if(!(in>>d>>mu>>l>>l0>>Z))continue;
    M=d+1;L=min(mu?l:l0,l0)-mu;
    ts.clear();T=0;for(int a=1;a<d/2;a++)if(budget(a)>=mu*(M-a)){ts.push_back(a);T=a;}
    cout<<d<<" "<<mu<<" "<<L<<" "<<l0-mu<<" "<<Z;
    for(int alpha:{1,2}){
        vector<int> ok;
        for(int k=3;k<=8;k++){
            if(k*Z<d)continue;
            if(check(k,alpha,false,false)&&check(k,alpha,true,false))ok.push_back(k);
        }
        cout<<" a="<<alpha<<" ";
        for(int k:ok)cout<<k;
        if(ok.empty()){check(4,alpha,false,true);check(4,alpha,true,true);}
    }
    cout<<endl;
 }
}
