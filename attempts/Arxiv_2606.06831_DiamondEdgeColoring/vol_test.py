from verify_bounds import *
from fractions import Fraction as Fr
def vol(d,mu,L,Z):
    M,D=d+1,d-mu
    ts=edge_types(d,mu)
    def check(a,et):
        # L lower on ordinary layer 2, Z on rest
        lines=[(D/L,min(d-a,L+mu)),(D/max(L,d-a-mu),d-a),((d-max(Z,mu))/Z,mu),(0,d-a)]
        return a*(max(c+et*y for c,y in lines)-et*D/2)-et
    val,eta=min((max(check(a,k/100) for a in ts),k) for k in range(401))
    return M*D+D*val,eta
if __name__=='__main__':
 for d in range(19,36):
    for mu in range(5):
        ts=edge_types(d,mu)
        if not ts:continue
        L= (d*2//5)+1+mu*2
        for Z in range(1,d):
            val,eta=vol(d,mu,L,Z)
            if val<=2*d*(d+1)-8:break
        print(d,mu,'L',L,'needZ',Z,'spare',int(2*d*(d+1)-val),'eta',eta)
