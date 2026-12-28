Reset(GlobalMersenneTwister,26026);;
Reset(GlobalRandomSource,26026);;
SizeScreen([4000,40]);;
TestR:=function(t,l)
    local L,R,delta,rt,W,A,P,H,f,m,id,w,x,pm,u,fix,C,z,v,points,rows,bt,perm;
    L:=SimpleLieAlgebra(t,l,Rationals);
    R:=RootSystem(L);
    delta:=SimpleSystem(R);
    rt:=Concatenation(PositiveRoots(R),NegativeRoots(R));
    W:=WeylGroup(R);
    A:=ActionHomomorphism(W,rt,OnRight);
    P:=SylowSubgroup(Image(A),3);
    C:=CartanMatrix(R);
    z:=NullspaceMat(C*One(GF(3)));
    if z=[] then v:=List([1..l],i->0);
    else v:=List(z[1],IntFFE); fi;
    if not ([l,Length(rt),Size(W),Size(P)] in [[4,48,1152,9],[6,72,51840,81],[7,126,2903040,81]]) then
        Error("wrong root system"); fi;
    if (l=6 and Length(z)<>1) or (l<>6 and Length(z)<>0) then Error("root lattice"); fi;
    bt:=List(delta,i->Position(rt,i));
    if l=6 then
        perm:=Filtered(AsList(SymmetricGroup(6)),a->a<>() and
              ForAll([1..6],i->ForAll([1..6],j->C[i][j]=C[i^a][j^a])));
        if Length(perm)<>1 or
           Number(rt*delta^-1,y->Permuted(y,perm[1])=y)<>24 then
            Error("E6 graph automorphism");fi;
    fi;
    id:=IdentityMat(l,Rationals);
    rows:=[];
    for u in Filtered(AsList(P),x->x^3=()) do
        # Recover w in simple root coordinates.
        w:=List(bt,i->rt[i^u])*delta^-1;
        if not (w^3=id and ForAll(Flat(w),IsInt)) then Error("root coordinates");fi;
        fix:=List(Filtered([1..Length(rt)],i->i^u=i),i->rt[i]*delta^-1);
        H:=RankMat(w-id);
        pm:=NullspaceMat(TransposedMat(id+w+w^2)*One(GF(3)));
        if Length(pm)>0 then
            points:=List(AsList(VectorSpace(GF(3),pm)),r->List(r,IntFFE));
        else
            points:=[List([1..l],i->0)];
        fi;
        for x in points do
            if u=() and IsZero(x) then continue; fi;
            f:=Number(fix,a->(a*x) mod 3=0);
            m:=((Length(rt)-Length(fix))/3+f-H)/2;
            Add(rows,[m,(v*x) mod 3]);
        od;
    od;
    if Length(rows)<>[0,0,0,512,0,15308,19682][l] then Error("root inventory"); fi;
    Print("Root rows ",l," ",Collected(rows),"\n");
end;;
TestR("F",4);
TestR("E",6);
TestR("E",7);
if LoadPackage("ctbllib")<>true then Error("need lib");fi;
SizeScreen([4096,40]);;
Tally := function(n)
 local T,pr,x,y,l,r;
 T:=CharacterTable(n);
 pr:=Set(FactorsInt(Size(T)));
 r:=[];
 for x in pr do
    if x>2 then
       l:=Filtered([1..NrConjugacyClasses(T)],k->OrdersClassRepresentatives(T)[k]=x);
       y:=Set(l,k->Number(FactorsInt(SizesCentralizers(T)[k]),a->a=2));
       Add(r,[x,y]);
    fi;
 od;
 Print("Powers ",n," ",Size(T)," ",r,"\n");
end;;
for name in ["F4(2)","E6(2)","2E6(2).3","2F4(2)'","3D4(2).3"] do Tally(name);od;
# Check the Spin(9,3) lift count using the ordinary orthogonal Sylow,
# computing minus-space dimensions on all its involutions.
TestSpin:=function()
    local K,P,E,L,B,g,k,rows;
    K:=Omega(9,3);
    P:=SylowSubgroup(K,2);
    E:=One(K);
    if Size(P)<>16384 then Error("2-part"); fi;
    L:=Filtered(AsList(P),g->g*g=E);
    B:=List(L,g->RankMat(g-E));
    rows:=Collected(B);
    k:=2*Number(B,i->i mod 4=0)-1;
    Print("Spin ",rows," ",k,"\n");
    if k<>1615 then Error("spin involution lift"); fi;
end;;
TestSpin();
Print("exceptional checks passed\n");
QUIT;
