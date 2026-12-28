"""Exact-word branch lists for the two parallel markings 2 and 3."""
from strips7 import *
from mergers7 import opportunities
from cover7 import encode
def invol(i,w):
 # x,y,d -> x^{-1}, x^{-1}b_l, x^{-1}b_{other}
 m=[b'e',b'eh',b'ei'] if i==2 else [b'e',b'ei',b'eh']
 return clean(b''.join(m[k-F-1] if k>F else inv(m[F-k-1]) for k in w))
def events(i):
 return [relator(encode(s)+inv(encode(t)+(b'a' if k!=j else b''))) for (j,s),(k,t) in opportunities(i)]
def spec(i):
 a,b,c,Q,R,S,H,I,X,Y=data7(i)
 assert i in (2,3) and len(I[0])==19
 L=sorted(I[0])
 xform=lambda w:invol(i,w)
 assert {relator(xform(w)) for w in H[0]}==H[1]
 # cuts of the row and suffix pairs
 assert set(map(xform,X))==set(X)
 assert {inv(xform(w)) for w in Y}==set(Y)
 U=sorted({min(w,inv(w),xform(w),inv(xform(w))) for w in X})
 V=sorted({min(w,inv(xform(w))) for w in Y})
 E=events(i)
 assert len(E)==len(set(E))==43
 Z=[clean(inv(encode(t))+encode(s)) for (j,s),(k,t) in opportunities(i)[2:]]
 assert len(set(Z))==41 and {inv(xform(w)) for w in Z}==set(Z)
 return [('inner',w)for w in L]+[('row',w) for w in U]+[('col',w) for w in V]
if __name__=='__main__':
 for i in (2,3):
  print(i,Counter(m for m,w in spec(i)),spec(i))
