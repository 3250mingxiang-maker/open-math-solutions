# Full outer colors at three on one-sided Sylow cosets in C3(2), D4+(2).
# No group library samples or tabulated double cosets.
SizeScreen([4096,40]);;
Reset(GlobalMersenneTwister,2126);;
Reset(GlobalRandomSource,2126);;
RequireFlag:=function(b)
    if b<>true then Error("classical flag certificate"); fi;
end;;

FlagRows:=function(X,expected)
    local S,A,map,G,inn,P,B,H,L,D,r,t,ts,U,flag,flags,phi,hom,ims,V,n,
          orbs,l,idx,w,i,j,x,count,total,oneout,top,g,y,z,row;
    RequireFlag(IsSimpleGroup(X));
    G:=GeneratorsOfGroup(X);
    A:=AutomorphismGroup(X);
    map:=IsomorphismPermGroup(A);
    inn:=List(G,x->Image(map,InnerAutomorphism(X,x)));
    S:=Image(map,InnerAutomorphismsAutomorphismGroup(A));
    A:=Image(map);
    RequireFlag(Group(inn)=S and Size(X)=Size(S) and IsNormal(A,S));
    P:=SylowSubgroup(A,3); B:=Intersection(P,S);
    H:=ClosureGroup(S,P); r:=Index(P,B);
    RequireFlag(r=Index(H,S) and r in [1,3]);
    if r=3 then
        t:=First(GeneratorsOfGroup(P),a->not a in S);
        ts:=[(),t,t^2];
    else
        ts:=[()];
    fi;
    D:=DoubleCosets(H,P,P);
    L:=Filtered(D,d->Size(d)=Size(P)^2);
    RequireFlag(Sum(D,Size)=Size(H));
    U:=SylowSubgroup(X,2);
    flag:=List(Orbits(U,[1..LargestMovedPoint(X)]),Set);
    flags:=Orbit(X,flag,OnTuplesSets); n:=Length(flags);
    RequireFlag(n*Size(U)=Size(X));
    phi:=ActionHomomorphism(X,flags,OnTuplesSets);
    ims:=List(G,x->Image(phi,x));
    # Transfer the given action through the checked isomorphism X -> S.
    hom:=GroupHomomorphismByImagesNC(S,Group(ims),inn,ims);
    V:=Image(hom,B);
    orbs:=Orbits(V,[1..n]); w:=Length(orbs);
    RequireFlag(Set(orbs,Length)=[Size(B)]);
    l:=[]; idx:=[];
    for i in [1..w] do
        for x in orbs[i] do l[x]:=i; idx[x]:=w*(i-1); od;
    od;
    total:=ListWithIdenticalEntries(w*w,0);
    top:=ShallowCopy(total);
    for x in L do
        g:=Representative(x);
        g:=First(List(ts,y->g*y),j->j in S);
        RequireFlag(g<>fail);
        count:=ListWithIdenticalEntries(w*w,0);
        for y in ts do
            z:=Image(hom,g^y);
            for i in [1..n] do
                j:=idx[i]+l[i^z]; count[j]:=count[j]+1;
            od;
        od;
        total:=total+count;
        for j in [1..w*w] do
            if count[j]>top[j] then top[j]:=count[j]; fi;
        od;
    od;
    oneout:=total-top;
    RequireFlag(Sum(total)=Length(L)*r*n and Maximum(total)<=Size(U));
    row:=[Size(X),Size(A),Size(U),Size(P),Length(D),Length(L),n,w,Minimum(total),
          Maximum(total),Maximum(top),Minimum(oneout),Sum(total),Sum(total,i->i^2)];
    Print("Full colors ",row,"\n");
    RequireFlag(row=expected);
end;;
FlagRows(PSp(6,2),[1451520,1451520,512,81,256,212,2835,35,372,512,21,363,601020,295309056]);
FlagRows(NextIterator(SimpleGroupsIterator(174182400,174182400:NOPSL2)),
  [174182400,1045094400,4096,729,1216,920,42525,175,2592,4032,81,2511,117369000,449915031936]);
Print("classical flags passed\n");
QUIT;
