#include "det7.c"
/* Frozen table for six indistinguishable zeroes and ordered labels 1..6.
   Sum over cuts into six nonempty weakly increasing pieces. */
static B qcoef[720][924], idx12[720][6],cuts[924][7];
static int blocks[12], labels[6],nrp, nrc;
static void mp(int k,int mask){
    if(k==6){for(int j=0;j<6;j++)idx12[nrp][j]=labels[j];nrp++;return;}
    for(int j=0;j<6;j++)if(mask>>j&1){labels[k]=j;mp(k+1,mask^(1<<j));}
}
static void mc(int k,int n){
    if(k==6){
        for(int i=0;i<6;i++)cuts[nrc][i]=blocks[i];
        cuts[nrc][6]=n;nrc++;return;
    }
    for(int j=0;j<=n;j++){blocks[k]=j;mc(k+1,n-j);}
}
static int plan12(void){
    if(nrp)return 1;
    mp(0,63);mc(0,6);
    if(nrp!=720||nrc!=924)return 0;
    for(int k=0;k<720;k++)for(int j=0;j<924;j++){
        int a[12],h=0;
        for(int i=0;i<=6;i++){
            for(int z=0;z<cuts[j][i];z++)a[h++]=0;
            if(i<6)a[h++]=idx12[k][i]+1;
        }
        int d[7][13]={{1}};
        for(int i=0;i<12;i++){
            int z=0;
            for(int u=i;u<12&&(u==i||a[u-1]<=a[u]);u++){
                z+=!a[u];
                for(int b=1;b<=6;b++)d[b][u+1]=(d[b][u+1]+d[b-1][i]*invf[z])%7;
            }
        }
        qcoef[k][j]=d[6][12];
    }
    return 1;
}
static U run12[6];
static void loop12(int p,int i,int c){
    if(i==6){
        for(int j=0;j<924;j++)if(qcoef[p][j]){
            U w=0;
            for(int b=0;b<6;b++){
                int t=idx12[p][b];
                w=w*pw[cuts[j][b]]*wlen[t]+run12[b];
            }
            w=w*pw[cuts[j][6]]*suffixPow+suffix;
            U a=id(w);
            if(!ar[a])touched[nt++]=a;
            ar[a]+=c*qcoef[p][j];
        }
        return;
    }
    int t=idx12[p][i];
    for(int h=0;h<sz[t];h++){
        run12[i]=code[t][h];loop12(p,i+1,c*co[t][h]%7);
    }
}
API int row12(const U *meta,const U *word,const B *val,B *out,const B *test){
    if(!plan12())return -1;
    for(int j=0;j<6;j++){
        wlen[j]=pw[meta[3*j]];sz[j]=meta[3*j+1];
        code[j]=word;co[j]=val;word+=sz[j];val+=sz[j];
    }
    suffixPow=pw[meta[18]];suffix=meta[19];nt=0;
    for(int i=0;i<720;i++)loop12(i,0,1);
    int t=0;
    for(int j=0;j<nt;j++){
        int a=touched[j],c=ar[a]%7;ar[a]=0;
        if(c){
            if(test)t+=c*test[a];
            else scatter(a,c);
        }
    }
    if(test)*out=t%7;
    else flush(out);
    return nt;
}
