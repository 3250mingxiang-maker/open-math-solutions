# GAP constructs the full linear group in a permutation action. No basis
# of three planes and no specific generators of a Sylow are prescribed.
CheckSix := function(b)
    if b<>true then Error("binary six-space check failed"); fi;
end;;
SizeScreen([4096,60]);;
CheckBinarySix := function()
    local q,v,g,W,n,c,H,u,a,vals,j,types,cs,fix,orbs,rows,nn;
    q:=GF(2);
    v:=Filtered(AsList(q^6),x->not IsZero(x));
    g:=Action(GL(6,q),v,OnRight);
    CheckSix(Size(g)=Product([0..5],i->64-2^i));
    W:=SylowSubgroup(g,3);
    CheckSix(Size(W)=81);
    n:=Normalizer(g,W);
    CheckSix(Size(n)=324 and IsAbelian(SylowSubgroup(n,2)));
    CheckSix(Size(PCore(n,2))=1);
    Print("Linear ",[Size(g),Size(W),Size(n),Size(PCore(n,2))],"\n");
    rows:=[];
    for c in ConjugacyClassesSubgroups(W) do
        H:=Representative(c);
        orbs:=OrbitLengthsDomain(H,[1..63]);
        vals:=Concatenation([1],orbs); # restored zero
        Sort(vals);
        CheckSix(Sum(vals)=64);
        CheckSix((Maximum(vals)=Size(H))=(Size(H)<81));
        for j in [1..Size(c)] do
            Add(rows,[Size(H),Number(vals,x->x=1),Number(vals,x->x=3),
                Number(vals,x->x=9),Number(vals,x->x=27)]);
        od;
    od;
    CheckSix(Length(rows)=Length(AllSubgroups(W)));
    Print("Orbits ",Collected(rows),"\n");
    types:=Collected(List(Elements(W),a->[Order(a),Number([1..63],j->j^a=j)]));
    Print("Orders ",types,"\n");
    cs:=Filtered(ConjugacyClasses(W),c->Order(Representative(c))=9);
    CheckSix(Sum(cs,Size)=36);
    rows:=[];
    for c in cs do
        a:=Representative(c);
        CheckSix(Order(a)=9 and CycleStructurePerm(a)=[,,,,,,,7]);
        fix:=Size(Centralizer(g,a));
        CheckSix(fix=63);
        Add(rows,[Size(c),fix,Size(Centralizer(n,a))]);
    od;
    Sort(rows);
    Print("Nines ",rows,"\n");
    u:=SylowSubgroup(n,2);
    nn:=Filtered(Elements(W),x->Order(x)=9);
    CheckSix(Size(u)=4 and Set(OrbitLengthsDomain(u,nn,OnPoints))=[4]);
    Print("Free ",[Size(u),Size(nn),Length(OrbitsDomain(u,nn,OnPoints))],"\n");
end;;
CheckBinarySix();
Print("binary six checks passed\n");
QUIT;
