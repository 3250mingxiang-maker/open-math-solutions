# Checks on actual stabilizers for §§60, 64 and 66.  GAP 4.16.1.
SetAssertionLevel(2);
TestWreath := function(p,h)
    local n,k,g,a,b,G,T,U,V,block,i,j;
    n:=p^h;
    # Below each nonzero leaf the cyclic action is free on p symbols.
    # Omitting the leaf from the set represents the zero vector.
    g:=[];
    k:=1;
    while k<=n do
        for i in [0,p*k..p*n-p*k] do
            for j in [1..k] do
                block:=List([0..p-1],s->i+j+k*s);
                if j=1 then
                    a:=();
                fi;
                a:=a*CycleFromList(block);
            od;
            Add(g,a);
        od;
        k:=k*p;
    od;
    G:=Group(g);
    if Size(G)<>p^(n+(n-1)/(p-1)) then Error("wrong wreath group"); fi;
    a:=Concatenation([0],List([2..p],i->1));
    b:=List([1..p],s->1);
    for i in [2..h] do
        T:=a;
        a:=Concatenation(a,Flat(List([2..p],s->b)));
        b:=Concatenation(b,Flat(List([2..p],s->T)));
    od;
    a:=List(Filtered([1..n],i->a[i]=1),i->1+(i-1)*p);
    b:=List(Filtered([1..n],i->b[i]=1),i->1+(i-1)*p);
    T:=Stabilizer(G,a,OnSets);
    U:=Stabilizer(G,b,OnSets);
    V:=Stabilizer(T,b,OnSets);
    if not IsElementaryAbelian(T) or not IsElementaryAbelian(U)
       or Size(T)<>p^(n/p) or Size(T)<>Size(U) or Size(V)<>1
       or Length(a)=Length(b) then Error("incorrect joint stabilizers"); fi;
    Print("complementary patterns ",p," ",h," ranks ",n/p," ",n/p," joint ",Size(V),"\n");
end;;
TestWreath(3,1);
TestWreath(3,2);
TestWreath(3,3);
TestWreath(7,1);
TestWreath(7,2);

Test25 := function()
    local E,k,w,b,I,X,D,M,H,A,fro,base,sc,unpack,G,P,S,F,L,K,T,tw,
          lin,W,lost,V,Syl,ind,v,count,Q,J;
    E:=GF(25);
    k:=GF(5);
    b:=Basis(E);
    w:=Z(25)^8;
    I:=IdentityMat(3,E);
    X:=I{[2,3,1]};
    D:=DiagonalMat([1,w,w^2]*One(E));
    M:=DiagonalMat([1,w,w]*One(E));
    H:=List([0..2],i->List([0..2],j->w^(i*j)));
    A:=Group(X,D);
    if Size(A)<>27 or Size(Centre(A))<>3 or Exponent(A)<>3 or not IsNormal(Group(X,D,M,H),A)
        then Error("pairing group"); fi;
    base:=Concatenation(List(I,v->List(BasisVectors(b),x->x*v)));
    unpack:=v->Concatenation(List(v,x->Coefficients(b,x)));
    sc:=t->List(base,v->unpack(v*t));
    fro:=List(base,v->unpack(List(v,x->x^5)));
    G:=Group(sc(X),sc(D),sc(H),sc(M),sc(Z(25)^3*I),fro);
    P:=Group(sc(X),sc(D));
    if not IsNormal(G,P) or Size(G)<>27*8*24*2 then Error("normalizer"); fi;
    S:=SylowSubgroup(G,2);
    T:=sc(Z(25)*I);
    L:=Centralizer(S,T);
    K:=Centralizer(S,P);
    if Size(S)<>128 or Size(L)<>64 or Size(K)<>8
        then Error("wrong linear kernel"); fi;
    J:=NaturalHomomorphismByNormalSubgroup(S,K);
    Q:=Image(J);
    F:=Filtered(Elements(S),x->Order(x)=2);
    tw:=Filtered(F,x->not x in L);
    lin:=Filtered(F,x->x in L);
    ind:=x->6-RankMat(x-One(S));
    if ForAny(tw,x->ind(x)<>3) or Length(tw)>24 or
         Length(Set(tw,x->Image(J,x)))>4 then Error("field involutions"); fi;
    if Collected(List(lin,ind))<>[[0,1],[2,1],[4,1]]
      then Error("linear involutions"); fi;
    Print("25 projective 2-order ",Size(Q)," field involutions ",Length(tw),
          " in ",Length(Set(tw,x->Image(J,x)))," projective images, linear ",Collected(List(lin,ind)),"\n");
    W:=List(Filtered(F,x->ind(x)>0),x->NullspaceMat(x-One(S)));
    lost:=Set(Concatenation(List(W,U->Elements(VectorSpace(k,U)))));
    # Actual 3-Sylow and its free points in the tensor position.
    V:=VectorSpace(E,I);
    Syl:=Group(X,DiagonalMat([w,One(E),One(E)]));
    if Size(Syl)<>81 then Error("wrong Sylow"); fi;
    count:=0;
    for v in OrbitsDomain(Syl,AsList(V),OnRight) do
        if Length(v)=81 then count:=count+81; fi;
    od;
    if count<>13608 or Length(lost)+2*Size(S)+1+25/6 >= 11*count/24
        then Error("palette estimate"); fi;
    Print("25 exact 2-failure set ",Length(lost)," regular at 3 ",count,"\n");
end;;
Test25();
Print("refined blocks passed\n");
QUIT;
