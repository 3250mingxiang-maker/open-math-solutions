# F_3^49 example and independent checks of the selection of zero positions.
OddDegreeCheck := function()
    local ck,k,u,o,lines,t,l,q,mu,P,x,y,i,j,a,b,r,s,c,m,H,A,D,W,B,rows,d,
          z,g,e,gen,ep,Y,T,fl,Q,C,U,f0,f1,N,G,Zeros,wt,perm,localTests;
    ck:=function(ok)
        if ok<>true then Error("odd degree calculation failed"); fi;
    end;
    k:=GF(49);u:=Z(49);
    mu:=Set([0..15],i->u^(3*i));
    P:=List([0..2],i->Set(mu,x->u^i*x));
    ck(Size(Union(P))=48 and ForAll(P,p->Set(p,x->x^7)=p));
    lines:=List([0..7],i->Set(Filtered(AsList(GF(7)),t->not IsZero(t)),t->u^i*t));
    ck(ForAll(P,p->ForAll(lines,l->Size(Intersection(p,l))=2)));
    localTests:=0;
    for t in Combinations([1..3],2) do
        a:=Intersection(P[t[1]],Union(lines[1],lines[2]));
        b:=Intersection(P[t[2]],Union(lines[3],lines[4]));
        ck(Length(a)=4 and Length(b)=4);
        for x in a do for y in b do
            s:=Set(Cartesian(mu,[1,7]),h->Set([h[1]*x^h[2],h[1]*y^h[2]]));
            ck(Size(s)=32 and (x/y)^7<>x/y);
            localTests:=localTests+1;
        od; od;
    od;
    ck(localTests=48);

    # Binary [7,3] simplex code in each of seven blocks and independent rotations.
    k:=GF(2); u:=Z(8);
    B:=List([0..2],i->List([0..6],j->Trace(GF(8),k,u^(i+j))));
    ck(RankMat(B)=3 and B*TransposedMat(B)=NullMat(3,3,k));
    rows:=KroneckerProduct(IdentityMat(7,k),B);
    ck(RankMat(rows)=21);
    W:=Group(CycleFromList([1..7]),PermList(List([1..49],j->1+(j+6) mod 49)));
    ck(Size(W)=7^8 and IsTransitive(W,[1..49]));
    ck(ForAll(GeneratorsOfGroup(W),x->
      RankMat(Concatenation(rows,List(rows,v->Permuted(v,x))))=21));
    # Full representation on 49 coordinates over GF(3), and its signed
    # permutation copy. The nonzero signed basis is invariant and spans.
    A:=List(rows,v->DiagonalMat(List(v,t->(-One(GF(3)))^IntFFE(t))));
    gen:=List(GeneratorsOfGroup(W),w->PermutationMat(w,49,GF(3)));
    G:=Group(Concatenation(gen,A));
    ck(MTX.IsAbsolutelyIrreducible(GModuleByMats(GeneratorsOfGroup(G),GF(3))));
    e:=IdentityMat(49,GF(3));
    ep:=ActionHomomorphism(G,Concatenation(e,-e),OnRight);
    Y:=Image(ep); T:=Image(ep,Group(gen)); N:=Image(ep,Group(A));
    ck(Size(Y)=2^21*7^8 and Size(T)=7^8 and Size(N)=2^21);
    ck(PCore(Y,2)=N and Size(PCore(Y,7))=1);
    # On seven blocks of three independent binary generators, use all-one
    # nonzero block choices, then one zero block.
    f0:=Product(List([0..6],i->A[3*i+1]));
    f1:=f0*A[1];
    C:=Intersection(T,T^Image(ep,f0));
    U:=Intersection(T,T^Image(ep,f1));
    ck(Size(C)=7 and Size(U)=7 and C<>U);
    ck(NormalClosure(Y,ClosureGroup(C,U))=Y);

    # All 18 one-block list possibilities. The two sizes are different
    # types and all selections have trivial stabilizer under reflection.
    fl:=Concatenation(List([1..6],t->[t]),Cartesian([0,1,6],[2..5]));
    ck(Size(fl)=18 and ForAll(fl,tt->Set(tt,t->(-t) mod 7)<>Set(tt)));
    r:=Group(PermList(List([1..49],i->1+(-QuoInt(i-1,7) mod 7)*7+(i-1) mod 7)));
    ck(Size(r)=2 and ForAll(GeneratorsOfGroup(W),w->w^GeneratorsOfGroup(r)[1] in W));
    m:=Concatenation(rows,[List([1..49],j->One(k))]);
    ck(RankMat(m)=22);
    for i in [1..3] do
        Zeros:=Concatenation(List([0..6],j->7*j+2),[7*i+3]);
        ck(Size(Stabilizer(r,Set(Zeros),OnSets))=1);
        ck(RankMat(Concatenation(m,IdentityMat(49,k){Zeros}))=22+Length(Zeros));
    od;
    Print("degree 49 F3, group ",Size(Y),", sign rank 21, two 7-hits of order seven, ",
      "48 plane tests\n");
end;;
OddDegreeCheck();
Print("odd degree checks passed\n");
QUIT;
