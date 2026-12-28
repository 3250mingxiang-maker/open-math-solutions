"""Exact endpoints and small cases for the mixed tensor estimates."""
if not __debug__:
    raise RuntimeError("assertions required")

from fractions import Fraction as F
from pathlib import Path
import json


def large():
    # General 5J + 4A bound, after dividing (66) by q^d.
    # For d≥10: c=ceil(d/4), d/2-c≥2 and (2d-1)/3-c≥3.
    assert 4*F(3,5**2)+4*F(1,5**5) < 1
    assert F(2,5**6)+F(4,5**3)+F(1,2*5**6) < 1
    # Same test with q≥343,d=6.
    assert F(2*20,343)+F(4,343**2)<1
    assert F(2,343**3)+F(4,343)+F(1,2*343**3)<1
    table=[]
    def row(a,v,q,u,M,J_2):
        t=2**a*v
        cost=5*u*J_2+4*M
        m=(t+3)//4
        assert cost<q**m
        table.append([a,v,q,cost,q**m-cost])
    # v>1, a≥2.
    row(2,3,25,8,3**5,128)
    row(2,5,7,8,3**7,128)
    row(2,7,7,7**3,3**9,128)
    row(3,3,7,8,3**6,1024)
    row(3,5,7,5**3,3**8,1024)
    row(4,3,7,3**3,3**7,2**24)
    assert 4**3<3*3**3 and 7**12>2**11 and 7**12>4
    # a=1, v>1.
    row(1,3,343,8,3**4,8)
    row(1,5,31,5**3,3**6,8)
    row(1,9,13,128,3**9,8)
    row(1,27,7,27**3,2**27,8)
    assert 3**16<2**27 and 3**(2*3+3)<2**(2*27)
    assert 3**2<31 and 2**2<7 and 29**3<7*27**3
    # v=1.
    row(6,1,5,1,3**6,2**22)
    row(7,1,5,1,3**7,2**63)
    assert 5**32>2**17
    return table


def mixed():
    data=[]
    for q in (7,13,19):
        invol=8*(q**9+q**3)+(q**8+q**4)+8*(q**7+q**5)+140*q**6
        odd=39*q**8+324*q**6
        cost=2*(1+F(q,6)+invol+odd)+4*1024*(q-1)//3+F(243*(q-1),2)
        assert cost<q**12
        data.append([2,3,q,str(q**12-cost)])
    q=7
    cost=2*(1+F(q,6)+2*1024*q**12+9840*q**12+19683*q**9)
    cost+=4*1024*2+3**9*3
    assert cost<q**18
    data.append([1,9,q,str(q**18-cost)])
    # (a,v)=(1,3) with no odd field action.
    q=7
    odd=lambda q: 3*q**4+(2*q-1)**3+3*((q-1)//2)**2*q**2
    inv=lambda q:q**4+q**2+20*q**3
    tight=2*(1+F(q,6)+odd(q)+inv(q))+4*64*2+3*3**4
    assert tight<q**6
    data.append([1,3,q,str(q**6-tight)])
    # Uniform majorant from seven, adding the costs at 25 if needed.
    # 2(u+1)J q^-3 and 4|L| q^-6, u=sqrt(q).
    cost=(F(2,7**5)+2*(F(3,7**2)+F(8,7**3)+F(3,4*7**2)
                       +F(1,7**2)+F(1,7**4)+F(20,7**3))
         +F(2*6*64,25**3)+F(4*64*5,25**5)+F(4*64,7**5)
         +F(81,2*7**5))
    assert cost<1
    return dict(rows=data,uniform=str(cost))


def pure():
    # a=3, small fields. The number of regular vectors at five comes
    # from the actual projective orbit calculation in quaternion.py.
    rows=[]
    q=5
    bad=q**8-52*4096+1+13*(q**4-1)
    assert 2*bad+4*4096+27<q**8
    rows.append([3,q,str(q**8-2*bad-4*4096-27)])
    # Endpoint of each of the two estimates at q=7.
    q=7
    for h,c in ((8,510),(16,254)):
        irr=h*(q**6+q**2)+c*q**4
        lin=2*(1+F(q,6)+irr+39*q**4)+4*1024*q+F(27*q,2)
        term=F(2*1024*6,25**4)+F(4*1024*5,25**7)+F(56,343**5)
        assert lin/q**8+term<1
        rows.append([3,q,str(1-lin/q**8-term)])
    # Projective involutions, add field cost only from q=25. Use the
    # full Sp group order in the small terms.
    q=5
    fixed=48*(q**12+q**4)+192*(q**10+q**6)+2*3216*q**8
    assert 6**4+6*8*6**2+3*8**2==3216 and 144*6<3216
    assert 6**5+10*8*6**3+15*8**2*6==30816 and 144*44<30816
    for a,bound in ((4,fixed),(5,2*30816*q**24)):
        d=2**a
        m=2**(a*a+2*a)
        A=3**a
        # Cost contributed by odd groups, field maps and group sizes.
        # q^(1/2) ≤ q, q^((d+1)/3) ≤ q^(d/2).
        cost=(F(2*bound,q**d)+F(3*A,q**(d//4))+F(2*(A+1),q**(d//2))+
              F(2+A,q**(d-1))+F(4*m,q**(d-2))+F(2*6*m,25**(d//2)))
        assert cost<1
        rows.append([a,q,str(1-cost)])
    return rows

def two_planes():
    data=[]
    for q,k in [(11,4),(13,8),(17,20),(19,34),(23,64),(25,None)]:
        if k is None:
            # Count the field coset for a group of semilinear maps.
            total=q**4-8*(q**3+q)-70*q*q-44*2*q*q
            j=128*8*2
        else:
            total=128*k*(q-1)
            j=128*((q-1)&(1-q))
        bad=12*q*q+F(q,6)
        maximum=9*(q-1)//2
        gap=total-bad-2*j-F(q**4*maximum,j)
        assert gap>0
        data.append([q,j,total,maximum,str(gap)])
    q=29
    lin=2*(1+F(q,6)+8*(q**3+q)+82*q*q)+4*128*q+F(9*q,2)
    assert lin<q**4
    q=49
    cost=2*(1+F(q,6)+8*(q**3+q)+82*q*q+44*8*q*q)+4*128*q*7+F(9*q,2)
    # 2*(9+1)q^(5/3) ≤ 20 q^2.
    assert cost+20*q**2<q**4
    semi=cost+20*q**2
    # Two copies over seven. At most 5 split or 5 nonsplit
    # projective involutions of the two-dimensional multiplicity group.
    q=7
    cost=2*(1+8*(q**6+q**2)+(35+44*5)*2*q**4+241**2)+4*4096+27
    assert cost<q**8
    return dict(small=data,linear=str(lin),semilinear=str(semi),pair=cost)


def one_plane():
    # The odd test is contained in a scalar times one rotation.
    # (66) for linear groups when 3 | q-1.
    rows=[]
    for q in (19,31):
        cost=2*(1+4*(q-1)+2*q-1+F(q,6))+4*16+F(3*(q-1),2)
        assert cost<q*q
        rows.append([q,str(cost)])
    assert 2*(10+2+F(1,6))+F(32,3)+F(3,2)<37
    assert 2*(10+2+F(1,6)+4)+F(32,3)+F(3,2)<343
    for u in (11,13,17):
        q=u*u
        m=(q-1)&(1-q)
        cost=2*(1+10*(q-1)+2*q-1+F(q,6)+6*((u+1)&(-u-1))*q)+64*m+F(3*q,2)
        assert cost<q*q
        rows.append([q,str(cost)])
    u=19
    q=u*u
    frac=F(2,q)*(10+2+F(1,6)+4+6*(u+1))+F(64*(u+1)*u,q*q)+F(3,2*q)
    assert frac<1
    assert 256-97>9 and 64-49>9 and 32-2*8>9
    return dict(costs=rows,large=str(frac))


def multiplicities():
    assert 11**4-11>(2**10+4)*12
    assert 11**2>2**5
    assert 7**6-7>(2**13+4)*8
    assert 7**8-7>(2**17+4)*8
    assert 7**12-7>(2**27+4)*8
    assert 7**4>2**9
    assert 2*128==4**4 and 2*8==4**2 and 2*1024<=2**15
    assert all(1+a*a+2*a<=2**(a+1)-1 for a in (4,5,6,7))
    assert 2*7+3<=2**8


def main():
    multiplicities()
    data=dict(large=large(),mixed=mixed(),pure=pure(),two=two_planes(),one=one_plane())
    Path("tensor_bounds.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print("Tensor estimates",data)


if __name__=="__main__":
    main()
