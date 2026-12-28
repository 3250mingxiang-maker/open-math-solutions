# A fixed-coset failure in a 40-letter permutation group, and the
# unrestricted local lists for all powers of S5. Right GAP actions.
CheckS5 := function(v)
    if v<>true then Error("S5 fiber sanity check failed"); fi;
end;;

S5Fiber := function()
    local S,A,x,y,P,U,V,W,R,D,E,word,T,G,N,L,z,w,
          three,five,b3,b5,possible,rows,u,v,common,sizes;
    S:=SymmetricGroup(5); A:=AlternatingGroup(5);
    x:=(1,2)(3,4); y:=(1,3)(2,4);
    P:=Group(x,y,(1,2)); U:=Intersection(A,P);
    V:=Group((1,2,5)); W:=Group((5,1,3,4,2));
    CheckS5(List([S,A,P,U,V,W],Size)=[120,60,8,4,3,5]);
    b3:=Filtered(AsList(U),a->V^a=V);
    b5:=Filtered(AsList(U),a->W^a=W^y);
    CheckS5(Set(b3)=Set([(),x]) and Set(b5)=Set([y,x*y]));
    CheckS5(Union(b3,b5)=AsSSortedList(U));
    D:=DoubleCosets(S,P,P);
    SortBy(D,Size);
    CheckS5(List(D,Size)=[8,16,32,64]);
    R:=List(D,c->First(AsList(c),g->g in A));
    CheckS5(List(R,g->Size(Intersection(P,P^g)))=[8,4,2,1]);
    CheckS5(Intersection(P,P^R[2])=U and not IsSubgroup(U,Intersection(P,P^R[3])));
    T:=Group((1,2),(1,3)(2,4),(1,5)(2,6)(3,7)(4,8));
    CheckS5(Size(T)=128);
    G:=WreathProduct(S,T);
    E:=List([1..9],i->Embedding(G,i));
    N:=Group(Concatenation(List([1..8],i->List(GeneratorsOfGroup(A),g->Image(E[i],g)))));
    L:=Group(Concatenation(Concatenation(List([1..8],i->List(GeneratorsOfGroup(P),g->Image(E[i],g)))),
                         List(GeneratorsOfGroup(T),g->Image(E[9],g))));
    CheckS5(IsNormal(G,N) and Size(G)=5503765708800000000 and Size(N)=60^8);
    CheckS5(Size(L)=8^8*128 and Index(G,L) mod 2=1);
    word:=[1,4,3,4,2,4,3,4];
    z:=Product([1..8],i->Image(E[i],R[word[i]]));
    CheckS5(z in N and Size(Intersection(L,L^z))=128);
    possible:=[];
    for w in Cartesian(List(word,i->[i..4])) do
        if Size(Stabilizer(T,w,Permuted))=1 then Add(possible,w); fi;
    od;
    CheckS5(possible=[word]);
    Print("S5 fiber group ",Size(G)," index ",Index(G,N)," target size ",
           Size(Intersection(L,L^z))," unique word ",word,"\n");
    # Count distinct surviving double cosets, not just surviving elements.
    rows:=function(H)
        local r,a,b,c,Y,ans;
        Y:=AsList(ConjugacyClassSubgroups(S,H)); ans:=[];
        for a in Y do
            for b in Y do
                r:=List(Filtered(DoubleCosets(S,a,b),c->Size(c)=Size(H)^2),
                        c->Intersection(AsList(c),AsList(P)));
                Add(ans,Filtered(r,c->Length(c)>0));
            od;
        od;
        return ans;
    end;
    three:=rows(V); five:=rows(W);
    CheckS5([Length(three),Length(five)]=[100,36]);
    sizes:=[];
    for u in three do
        for v in five do
            common:=Intersection(Union(u),Union(v));
            Add(sizes,[Length(common),Number(u,c->not IsEmpty(Intersection(c,common))),
                  Number(v,c->not IsEmpty(Intersection(c,common)))]);
        od;
    od;
    CheckS5(ForAll(sizes,s->Minimum(s)>=2));
    CheckS5(Number(sizes,s->s=[2,2,2])=16);
    Print("one S5 coset ",Collected(sizes),"\n");
end;;
S5Fiber();
Print("S5 fiber checks passed\n");
QUIT;
