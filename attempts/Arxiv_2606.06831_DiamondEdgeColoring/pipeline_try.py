import re
from layer_test import layer
from verify_bounds import edge_types, budget
from vol_test import vol
def ext(d):
 maxa=0
 for t in edge_types(d,0):
    s=d+1-t
    for i in range(s-1):
        for j in range(2*t+1):
            k=i+j
            loss=2*i+j + i*max(0,d+1-k)+(s-2-i)*max(0,k-t)+i*(2*t-j)+(s-2-i)*j
            if loss<=budget(d,t):
                if 2*k<=d:
                    maxa=max(maxa,i*(i-1)//2+i*j)
                else: assert 2*k> d+2*t+2
 return maxa
def tbl(file='path_try.log'):
 for line in open(file):
    if not line.startswith('d='):continue
    d,mu,T,L,L0,n,count,y=map(int,re.findall(r'\d+',line.split(' sp:')[0].replace('L0=','Low=')))
    Z=min(d*40//100,y)
    yield d,mu,T,L,L0,Z
def go():
 for d,mu,T,L,L0,Z in tbl():
    ts=edge_types(d,mu)
    L=min(L0,L if mu else d+1)-mu
    L0=min(d,L0-mu)
    Z4=min([Z]+[k[2] for k in layer(d,mu,ts,L,Z,Z)])
    Z5=Z4
    while Z5>0:
        zn=min([Z5]+[k[2] for k in layer(d,mu,ts,L,Z5,Z5,True)])
        if zn==Z5:break
        Z5=zn
    a=ext(d)
    volu,eta=vol(d,mu,L0,Z5) if Z5 else (10000,0)
    spare=int(2*d*(d+1)-4*a-volu)
    if mu==0 or spare<0: print(d,mu,'L',L,L0,'Z',Z,Z4,Z5,'a',a,'eta',eta,'spare',spare)
if __name__=='__main__':go()
