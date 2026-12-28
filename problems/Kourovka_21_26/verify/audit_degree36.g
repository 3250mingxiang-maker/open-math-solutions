# Direct check of the groups and rank-nine 3-core of §§50–51.
D36Check := function()
    local ck,A,K,S,N,U,G,B,E,I,k,g,W,J,P,Q,D,a,b,p,t,u,c,v,m,r,
          R,X,L,oddcore,x,y,h,ep,rr,xx,ss,aa,bb,T,z,w,cs,hs,mins,base,
          larger,rank,mm,eq,st,O,i,j,proj,lambda;
    ck:=function(ok)
        if ok<>true then Error("degree 36 calculation failed"); fi;
    end;
    W:=Group((1,2,3),(1,4,7)(2,5,8)(3,6,9));
    N:=Normalizer(SymmetricGroup(9),W);
    J:=SylowSubgroup(N,2);
    ck(Size(W)=81 and Size(N)=324 and Size(J)=4);
    ck(ForAll(Filtered(AsList(J),x->Order(x)=2),x->NrMovedPoints(x)>=6));
    ck(Number(Combinations([1..9]),v->Size(Stabilizer(J,v,OnSets))=1)=384);
    E:=Filtered(Combinations([1..9]),s->ForAll([[1..3],[4..6],[7..9]],
           b->Length(Intersection(b,s)) mod 2=0));
    ck(Length(E)=64 and IsSubset(E,Orbit(W,E[10],OnSets)));
    G:=MaximalSubgroups(W);
    ck(Length(G)=4 and Set(G,Size)=[27]);
    ck(SortedList(List(G,H->Number(E,u->Size(Stabilizer(H,u,OnSets))=1)))
       =[27,27,54,54]);
    ck(Number(E,v->Size(Stabilizer(W,v,OnSets))=1)=0);
    # The 18-dimensional group X acts on nine F25 lines. The rational
    # matrices c, v represent a cube root and Frobenius respectively.
    k:=GF(5); I:=IdentityMat(2,k);
    c:=One(k)*[[0,1],[-1,-1]]; v:=One(k)*[[1,0],[-1,-1]];
    ck(Order(c)=3 and Order(v)=2 and c^v=c^-1);
    P:=[]; B:=[];
    for i in [1..9] do
        g:=IdentityMat(18,k); t:=[2*i-1,2*i]; g{t}{t}:=c;
        Add(P,g);
        if i mod 3 <> 0 then
            g:=IdentityMat(18,k); g{t}{t}:=v;
            u:=[2*i+1,2*i+2]; g{u}{u}:=v;
            Add(B,g);
        fi;
    od;
    U:=List(GeneratorsOfGroup(W),x->KroneckerProduct(PermutationMat(x,9,k),I));
    X:=Group(Concatenation(P,B,U));
    ck(MTX.IsAbsolutelyIrreducible(GModuleByMats(GeneratorsOfGroup(X),k)));
    D:=SylowSubgroup(GL(2,k),2);
    ck(Size(D)=32);
    lambda:=a->KroneckerProduct(a,I);
    L:=List(GeneratorsOfGroup(D),a->KroneckerProduct(IdentityMat(18,k),a));
    R:=Group(Concatenation(List(GeneratorsOfGroup(X),lambda),L));
    ck(MTX.IsAbsolutelyIrreducible(GModuleByMats(GeneratorsOfGroup(R),k)));
    O:=Orbit(R,IdentityMat(36,k)[1],OnRight);
    ck(RankMat(O)=36);
    ep:=ActionHomomorphism(R,O,OnRight);
    rr:=Image(ep);
    xx:=Image(ep,Group(List(GeneratorsOfGroup(X),lambda)));
    ck(Size(xx)=3^9*5184 and Size(rr)=3265173504 and Size(rr)=Size(R));
    ck(5^36*Size(rr)=47514528036117553710937500000000000);
    T:=Image(ep,Group(L));
    ck(Size(T)=32 and T=PCore(rr,2));
    oddcore:=PCore(rr,3);
    ck(IsElementaryAbelian(oddcore) and oddcore=Image(ep,Group(List(P,lambda))) and Size(oddcore)=3^9);
    # The normalizer of the 3-core induces (59) on 18 absolute weights.
    aa:=[];
    for p in P do
        a:=Image(ep,lambda(p));
        Append(aa,[a,a^-1]);
    od;
    st:=ActionHomomorphism(xx,aa,OnPoints);
    S:=Image(st);
    ck(IsTransitive(S,[1..18]) and Size(S)=5184 and Kernel(st)=oddcore);
    ck(Size(PCore(S,2))=64 and Size(PCore(S,3))=1);
    ck(Size(Centralizer(SymmetricGroup(18),S))=2);
    # Enumerate all 3-double cosets in X. Lifting to R simply repeats
    # these data, since the other direct factor is a 2-group.
    Q:=SylowSubgroup(xx,3); ck(Size(Q)=3^13);
    cs:=DoubleCosets(xx,Q,Q);
    hs:=List(cs,s->Intersection(Q,Q^Representative(s)));
    ck(Sum(cs,Size)=Size(xx) and ForAll([1..Length(cs)],
           i->Size(cs[i])*Size(hs[i])=Size(Q)^2));
    larger:=Union(List(hs,h->AsList(ConjugacyClassSubgroups(Q,h))));
    mins:=Filtered(larger,h->not ForAny(larger,g->Size(g)<Size(h) and IsSubgroup(h,g)));
    ck(Length(larger)=16 and Length(mins)=12 and Set(mins,Size)=[3^10]);
    ck(NormalClosure(xx,Group(Flat(List(mins,GeneratorsOfGroup))))=xx);
    proj:=Collected(List(mins,h->NrMovedPoints(Image(st,h))));
    ck(proj=[[6,3],[18,9]]);
    # Make the odd test small and attain the true 2-core, independently.
    K:=Group(Concatenation(List(B,g->Image(ep,lambda(g))),GeneratorsOfGroup(T)));
    ck(Size(K)=2^11 and Intersection(K,K^Image(ep,lambda(Product(P))))=T);
    Print("degree 36 F5, rank ",LogInt(Size(oddcore),3),", order ",Size(rr),", 3-minima ",
          Length(mins)," of size ",Size(mins[1]),", absolute supports ",proj,"\n");
    # A distinct nonabelian 3-core of degree 36 in characteristic 7.
    k:=GF(7); c:=PermutationMat((1,2,3),3,k);
    v:=DiagonalMat([One(k),Z(7)^2,Z(7)^4]);
    U:=Group(c,v);
    ck(Size(U)=27 and Size(Centre(U))=3 and not IsAbelian(U));
    W:=WreathProduct(AlternatingGroup(4),Group((1,2,3)));
    ck(Size(W)=5184);
    S:=SylowSubgroup(W,3); ck(Size(S)=81 and Size(PCore(W,3))=1);
    cs:=DoubleCosets(W,S,S);
    hs:=List(cs,s->Intersection(S,S^Representative(s)));
    ck(Minimum(List(hs,Size))=3);
    B:=[];
    for i in [1..12] do
        for a in [c,v] do
            g:=IdentityMat(36,k);
            t:=[3*i-2..3*i]; g{t}{t}:=a; Add(B,g);
        od;
    od;
    g:=List(GeneratorsOfGroup(W),x->KroneckerProduct(PermutationMat(x,12,k),
           IdentityMat(3,k)));
    m:=GModuleByMats(Concatenation(g,B),k);
    ck(MTX.IsAbsolutelyIrreducible(m));
    Print("degree 36 F7, core order ",27^12,", image order ",27^12*5184,
          ", least 3-intersection order ",27^12*3,"\n");
end;;
D36Check();
Print("degree 36 passed\n");
QUIT;
