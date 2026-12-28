# Direct GAP cross-checks using permutation groups and subspace lattices.
# Run gap -q -A --quitonbreak audit_groups.g. No AssertLevel setting is needed.
Check2126 := function(b)
    if b <> true then Error("failed independent 21.26 check"); fi;
end;;

AuditSigned := function()
    local F,V,pts,mat,g,W,subs,spcs,good,S,rows,M,d,H,fixed,tests,answers,
          orbit,stabs,mins,K,regs,count,suborders,c,part,unique,dim,profile,p;
    F := GF(3);
    V := F^4;
    pts := AsSSortedList(V);
    mat := IdentityMat(4,F);
    mat[1][1] := -One(F);
    g := [mat, PermutationMat((1,2),4,F), PermutationMat((1,3)(2,4),4,F)];
    W := Group(List(g, m -> PermList(List(pts,x->Position(pts,x*m)))));
    subs := Concatenation(List(ConjugacyClassesSubgroups(W), AsList));
    Check2126(Size(W)=128 and Length(Set(subs))=576);
    suborders := Collected(List(subs,Size));
    Check2126(suborders=[[1,1],[2,43],[4,167],[8,215],[16,111],[32,31],[64,7],[128,1]]);
    spcs := Concatenation(List([0..4],i->AsList(Subspaces(V,i))));
    good := 0; tests := 0; count := 0; answers := []; unique := []; regs := [];
    profile := [];
    for S in spcs do
        dim := Dimension(S);
        if dim < 2 then continue; fi;
        M := TransposedMat(BasisVectors(Basis(S)));
        if Length(Union(M,-M)) <> 8 then continue; fi;
        good := good+1;
        rows := Set(AsList(S),x->Position(pts,x));
        for H in subs do
            if not ForAll(GeneratorsOfGroup(H), x->OnSets(rows,x)=rows) then continue; fi;
            tests := tests+1;
            # Obtain stabilizers orbit by orbit and by conjugating representatives.
            stabs := [];
            for part in OrbitsDomain(H,rows) do
                K := Stabilizer(H,part[1]);
                Append(stabs,AsList(ConjugacyClassSubgroups(H,K)));
            od;
            stabs := Set(stabs);
            mins := Filtered(stabs,K->not ForAny(stabs,
                            L->Size(L)<Size(K) and IsSubgroup(K,L)));
            for K in mins do
                count := count+1;
                Add(answers,[dim,Size(K)]);
                if not K in unique then
                    Add(unique,K);
                    orbit := OrbitsDomain(K,[1..81]);
                    Add(regs,Size(K)*Number(orbit,x->Length(x)=Size(K)));
                fi;
                p := regs[Position(unique,K)];
                Check2126(p>=24 and (dim=4 or (Size(K)<=2 and p>=54)));
                Add(profile,[dim,Size(K),p]);
            od;
        od;
    od;
    Check2126([Length(spcs),good,tests,count,Length(unique),Minimum(regs)]
              =[212,33,1232,1639,97,24]);
    Check2126(Collected(answers)=[[[2,1],104],[[2,2],64],[[3,1],520],[[3,2],64],
                  [[4,1],535],[[4,2],248],[[4,4],88],[[4,8],16]]);
    Check2126(List([2..4],d->Minimum(List(Filtered(profile,r->r[1]=d),Last)))=[72,54,24]);
    for c in Collected(profile) do
        Print("signed profile ",Concatenation(c[1],[c[2]]),"\n");
    od;
    for c in suborders do Print("signed subgroup ",c,"\n"); od;
    Print("signed summary ", [Size(W),Length(subs),Length(spcs),good,tests,count,
                                Length(unique),Minimum(regs)],"\n");
    Print("signed  ", Length(subs)," groups, ",tests," pairs, ",count,
          " minima, ",Length(unique)," distinct, least regular ",Minimum(regs),"\n");
end;;

# Use the permutation group PGammaL, then work over the preimage of an
# outer Sylow. The resulting P-double cosets cut out the outer color orbits.
AuditOuter := function(q,p)
    local G,S,P,U,B,D,J,C,orbs;
    G := PGammaL(2,q); S := PSL(2,q);
    Check2126(IsNormal(G,S));
    P := SylowSubgroup(G,p);
    U := Intersection(P,S); B := Index(P,U);
    D := DoubleCosets(ClosureGroup(S,P),P,P);
    orbs := [];
    for C in D do
        J := Intersection(P,P^Representative(C));
        Check2126(Size(C)*Size(J)=Size(P)^2);
        if Size(Intersection(J,S))=1 then Add(orbs,B/Size(J)); fi;
    od;
    Print("outer  ",q,"  ",p,"  ",Collected(orbs),"\n");
    return Collected(orbs);
end;;

RegularSets := function(G,P)
    local D;
    D := DoubleCosets(G,P,P);
    Check2126(Sum(D,Size)=Size(G));
    return List(Filtered(D,x->Size(x)=Size(P)^2), x->AsSSortedList(x));
end;;

# Partition one coordinate for all ordered pairs, by translating a fixed
# partition using transversal representatives. The lists are compressed to bits.
AllLists := function(S,p)
    local V,P,T,X,partitions,l,r;
    V := AsSSortedList(S);
    P := SylowSubgroup(S,p);
    T := RightTransversal(S,Normalizer(S,P));
    X := RegularSets(S,P);
    partitions := [];
    for l in T do
        for r in T do
            Add(partitions, List(X,c->BlistList(V,List(c,t->l^-1*t*r))));
        od;
    od;
    return partitions;
end;;

# Compare all 25 ordered pairs at two with the odd lists in Alt(5).
CheckFiveProfiles := function(S,p,rows)
    local facts,loss,rest,profile,a,b,fixed,c;
    facts:=[];
    for fixed in AllLists(S,2) do
        Check2126(Length(fixed)=3 and ForAll(fixed,x->SizeBlist(x)=16));
        for a in fixed do
            for b in rows do
                c:=List(b,x->SizeBlist(IntersectionBlist(a,x)));
                Add(facts,Reversed(SortedList(c)));
            od;
        od;
    od;
    loss:=Maximum(List(facts,x->16-Sum(x)));
    rest:=Minimum(List(facts,x->Sum(x)-x[1]));
    Check2126(loss=4 and ((p=3 and rest=8 and Length(facts)=7500) or
                         (p=5 and rest=6 and Length(facts)=2700)));
    for profile in Collected(facts) do
        Print("regular profile ",p," ",profile,"\n");
    od;
end;;

SmallLists := function(q)
    local S,G,P,V,X,Y,Z,H,a,b,c,z,y,t,bad,i,j,num,hit,k,d,sizes,
          pairs,least,orb,ok,shape,selected;
    if q=5 then S:=AlternatingGroup(5); i:=5; j:=3;
    elif q=7 then S:=GL(3,2); i:=7; j:=3;
    elif q=8 then S:=PSL(2,8); i:=2; j:=7;
    elif q=9 then S:=AlternatingGroup(6); i:=3; j:=5;
    else Error("unexpected list field"); fi;
    V:=AsSSortedList(S);
    if q=8 then
        G:=PGammaL(2,8);
        P:=SylowSubgroup(G,3);
        X:=List(RegularSets(G,P),c->BlistList(V,Filtered(c,t->t in S)));
        Check2126(List(X,SizeBlist)=[243,243]);
    else
        X:=List(RegularSets(S,SylowSubgroup(S,2)),c->BlistList(V,c));
    fi;
    Y:=AllLists(S,i);
    Z:=AllLists(S,j);
    pairs:=Length(Y)*Length(Z);
    if q=5 then
        CheckFiveProfiles(S,5,Y);
        CheckFiveProfiles(S,3,Z);
        H:=[0,0];
        for y in Y do
            for z in Z do
                bad:=0;
                for a in X do
                    for b in y do
                        t:=IntersectionBlist(a,b);
                        sizes:=List(z,c->SizeBlist(IntersectionBlist(t,c)));
                        Check2126(Sum(sizes)>=4 and Number(sizes,x->x>0)>=2);
                        if Sum(sizes)-Maximum(sizes)<2 then
                            Check2126(SortedList(sizes)=[0,0,0,0,1,4]);
                            bad:=bad+1;
                        fi;
                    od;
                od;
                Check2126(bad<=1);
                H[bad+1]:=H[bad+1]+1;
            od;
        od;
        Check2126(H=[3312,288]);
        Print("lists  A5   ",pairs," pairs, bad histogram ",H,"\n");
    else
        if q=7 then Check2126(pairs=50176 and Length(X)=1); fi;
        if q=8 then Check2126(pairs=104976 and Length(X)=2); fi;
        if q=9 then Check2126(pairs=129600 and Length(X)=4); fi;
        least:=Size(S);
        for a in X do
            for y in Y do
                selected:=List(y,b->IntersectionBlist(a,b));
                for z in Z do
                    ok:=0;
                    for t in selected do
                        hit:=0;
                        for c in z do
                            if SizeBlist(IntersectionBlist(t,c))>=2 then hit:=hit+1; fi;
                            if hit=2 then ok:=ok+1; break; fi;
                        od;
                    od;
                    least:=Minimum(least,ok);
                od;
            od;
        od;
        Check2126(least>=2 and (q<>8 or least=7));
        Print("lists  q=",q,"   ",Length(X)*pairs," first/pair choices, least usable second ",least,"\n");
    fi;
end;;

Seventeen := function()
    local G,V,P,X,p,Y,S,R,L,m,t,c,d,a,U,C,i,l,r,hit,loss,vals,cells,ok;
    G:=PSL(2,17); V:=AsSSortedList(G);
    P:=SylowSubgroup(G,2);
    X:=List(RegularSets(G,P),c->BlistList(V,c));
    Check2126(Length(X)=6 and ForAll(X,c->SizeBlist(c)=256));
    for p in [3,17] do
        # No use of the 2-group orbit reduction here.
        U:=SylowSubgroup(G,p); R:=RightTransversal(G,Normalizer(G,U));
        C:=RegularSets(G,U);
        hit:=0; loss:=0;
        for l in R do
            L:=List(C,c->List(c,t->l^-1*t));
            for r in R do
                cells:=List(L,c->BlistList(V,List(c,t->t*r)));
                for a in X do
                    vals:=List(cells,c->SizeBlist(IntersectionBlist(a,c)));
                    hit:=Maximum(hit,Maximum(vals));
                    loss:=Maximum(loss,SizeBlist(a)-Sum(vals));
                od;
            od;
        od;
        Check2126((p=3 and [hit,loss]=[22,8]) or (p=17 and [hit,loss]=[42,64]));
        Print("q=17   p=",p,"   ",Length(R)^2," pairs, max cell ",hit,", max excluded ",loss,"\n");
    od;
end;;

# A single coset of a 2-Sylow suffices at 7 and 9, even when the original
# 2-target meets the simple group. At 5 test the two nonidentity cosets
# inside the normalizer together.
OneSide := function(q)
    local S,V,U,Y,Z,A,B,C,hist,y,z,p,vals,other,N,rev;
    S:=PSL(2,q);
    V:=AsSSortedList(S); U:=SylowSubgroup(S,2);
    if q=7 then other:=7; else other:=5; fi;
    if q=5 then
        N:=Normalizer(S,U);
        Check2126(Size(N)=12 and Size(U)=4);
        C:=BlistList(V,Difference(AsSSortedList(N),AsSSortedList(U)));
    else
        C:=BlistList(V,AsList(U));
    fi;
    Y:=AllLists(S,3); Z:=AllLists(S,other);
    vals:=[]; rev:=[];
    for y in Y do
        A:=List(y,c->IntersectionBlist(c,C));
        p:=UnionBlist(A);
        for z in Z do
            B:=UnionBlist(z);
            Add(vals,Number(A,c->SizeBlist(IntersectionBlist(B,c))>0));
            Add(rev,Number(z,c->SizeBlist(IntersectionBlist(p,c))>0));
        od;
    od;
    hist:=Collected(vals);
    if q=5 then Check2126(Length(vals)=3600 and Minimum(vals)>0); fi;
    if q=7 then Check2126(hist=[[2,2048],[5,7936],[6,5376],[7,34816]]); fi;
    if q=9 then Check2126(hist=[[2,41504],[3,1024],[4,87072]]); fi;
    Print("one side q=",q," usable 3-colors ",hist,"\n");
    hist:=Collected(rev);
    if q=5 then Check2126(hist=[[2,3600]]); fi;
    if q=7 then Check2126(hist=[[2,1792],[3,48384]]); fi;
    if q=9 then Check2126(hist=[[2,544],[3,1536],[4,12192],[5,27136],
                              [6,67712],[8,20480]]); fi;
    Print("one side q=",q," usable ",other,"-colors ",hist,"\n");
end;;

Print("GAP ",GAPInfo.Version,"\n");
AuditSigned();
Check2126(AuditOuter(5,2)=[[1,1],[2,1]]);
Check2126(AuditOuter(8,3)=[[3,2]]);
Check2126(AuditOuter(9,2)=[[2,2]]);
Check2126(AuditOuter(16,2)=[[1,1],[2,1],[4,3]]);
Check2126(AuditOuter(25,2)=[[2,13],[4,22]]);
Check2126(AuditOuter(49,2)=[[2,30],[4,39]]);
for a2126 in [5,7,8,9] do SmallLists(a2126); od;
for a2126 in [5,7,9] do OneSide(a2126); od;
Seventeen();
Print("Independent permutation and linear checks passed.\n");
QUIT;
