from continuous_try import *
def vol(g,L,T,eps=0,lam=0):
    f=1-lam
    R=max((x-2*x*x-2*g)/(1-T-x) for x in np.arange(0,T,.0005))
    b=np.linspace(L,f,600)
    B=2*b-eps-.25
    m=(-B+np.sqrt(B*B+3.5*(.125-2*g+b*(1+eps-b))))/1.75
    u=np.minimum(1,b+m+lam)
    c=(f+R)/b
    def est(eta):
        k=np.max(c+eta*u)-eta*f/2
        y=min(T-lam,k/(2*eta))
        return f*(k*y-eta*y*y-eta*g)+lam*R-lam*(1+eps)-eps,eta,y,b[np.argmax(c+eta*u)]
    return R,min(est(eta) for eta in np.arange(.05,30,.025))
if __name__=='__main__':
 for g,L,T in [(.025,.44,.45),(.024,.44,.45),(.023,.455,.455),(.022,.46,.46),(.021,.46,.46),(.02,.45,.46),(.019,.44,.465),(.018,.43,.47),(.016,.42,.47)]:
    print(g,L,T,*[tuple(round(k,4) for k in vol(g,L,T,eps,l)[1]) for eps,l in [(0,0),(.025,0),(0,.05),(0,.11)]])
