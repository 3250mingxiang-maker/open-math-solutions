# Independent finite-field and signed-basis arithmetic for §§48–49.
# All data are built using GAP internal fields and permutation groups.
CheckLayers:=function(x)
    if not x then Error("layer calculation failed");fi;
end;;
CheckLabel:=function(q,p,tgt)
    local a,F,D,i,O,R,t,res,vals;
    a:=Z(q); F:=GF(q); D:=Group(a^p);
    CheckLayers(Size(D)*p=q-1);
    O:=Group(a^((q-1)/p));
    res:=[];
    for i in [0..Size(D)/2-1] do
        R:=Set(Flat(List(Filtered(AsList(O),u->u<>One(F)),j->[a^(p*i)*j,-a^(p*i)*j])));
        CheckLayers(Length(R)=2*(p-1));
        for t in F do
            vals:=Set(Filtered(List(R,v->v+t),x->not IsZero(x)),x->x^p);
            Add(res,Length(vals));
        od;
    od;
    CheckLayers(Minimum(res)>=2 and Collected(res)=tgt);
    Print("field ",q," counts ",Collected(res),"\n");
end;;
CheckLabel(25,3,[[2,4],[3,56],[4,40]]);
CheckLabel(81,5,[[2,8],[5,32],[6,240],[7,288],[8,80]]);
CheckBasis:=function()
    local F,k,z,chi,C,i,rows,S,T,A,top,gen,W,F3,U,sigma,v;
    F:=GF(8); k:=GF(7); z:=Z(8);
    chi:=List(AsList(F),x->List([0..6],i->
       (-One(k))^IntFFE(Trace(F,GF(2),z^i*x))));
    CheckLayers(Length(Set(chi))=8 and RankMat(chi)=7);
    CheckLayers(not List([1..7],i->-One(k)) in chi);
    rows:=[]; gen:=[];
    for i in [1..7] do
        Add(gen,CycleFromList([7*i-6..7*i]));
        for v in chi do
            S:=List([1..49],j->One(k));
            S{[7*i-6..7*i]}:=v;
            Add(rows,S);
        od;
    od;
    rows:=Set(rows);
    CheckLayers(Length(rows)=50 and RankMat(rows)=49);
    top:=PermList(List([1..49],j->1+(j+6) mod 49));
    W:=Group(Concatenation(gen,[top]));
    CheckLayers(IsTransitive(W,[1..49]) and Size(W)=7^8);
    # Use a separate binary encoding of the signs for the group of order 2^21.
    T:=List(rows,v->List(v,x->(One(k)-x)/2));
    A:=List(T,v->List(v,x->IntFFE(x)*One(GF(2))));
    CheckLayers(RankMat(A)=21 and ForAll(GeneratorsOfGroup(W),g->
       RankMat(Concatenation(A,List(A,x->Permuted(x,g))))=21));
    CheckLayers(List([3,5,29],x->OrderMod(x,7))=[6,6,1]);
    F3:=GF(9);C:=List(AsList(F3),x->x);
    U:=Group(List([1,3],e->PermList(List(C,x->Position(C,Z(9)*x^e)))));
    CheckLayers(Size(U)=16);
    sigma:=Number(Combinations([1..9]),v->Size(Stabilizer(U,v,OnSets))=1);
    CheckLayers(sigma=288);
    Print("49 characters, binary dimension ",RankMat(A),", nine-point free words ",sigma,"\n");
end;;
CheckBasis();
Print("paired layers passed\n");
QUIT;
