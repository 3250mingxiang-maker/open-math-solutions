# Kourovka 21.26, §47. CTblLib and PrimGrp. All tests are mandatory.
if LoadPackage("ctbllib")<>true or LoadPackage("primgrp")<>true then
    Error("CTblLib and PrimGrp are required");
fi;
Reset(GlobalMersenneTwister,2126);;
Reset(GlobalRandomSource,2126);;
SporTest:=function(b)
    if b<>true then Error("sporadic check failed"); fi;
end;;
SporFile:=OutputTextFile("sporadic.tsv",false);;
SetPrintFormattingStatus(SporFile,false);;
PrintTo(SporFile,"socle\torder\touter\tprime\tP\tbad_numerator\tbad_denominator\n");
SporPart:=function(n,p) return p^Number(FactorsInt(n),x->x=p); end;;

# For P in H, count the order-p matches. A subgroup of index prime
# to p gives bounds on each class. In the 'layer' cases use a normal
# p-subgroup K of that subgroup and cap by the number of cosets of K in P.
# Partition by the two cosets of the socle when K is inside the socle.
SporBounds:=function(H,n,p,name,layer)
    local N,d,ids,c,h,F,B,K,L,k,q,V,W,r,blocks,I,i,j,sz,cap,u,T,
          counts,loss;
    N:=Size(H); d:=SporPart(N,p);
    ids:=Filtered([1..NrConjugacyClasses(H)],i->OrdersClassRepresentatives(H)[i]=p);
    c:=List(ids,i->SizesCentralizers(H)[i]);
    if name="" then return Maximum(c)*(d-1)^2/(p-1)/N;fi;
    h:=CharacterTable(name);
    SporTest(h<>fail and name in Maxes(H) and Size(h) mod d=0);
    F:=GetFusionMap(h,H);
    SporTest(F<>fail and Length(F)=NrConjugacyClasses(h));
    B:=SizesConjugacyClasses(h);
    if layer then
        K:=Maximum(List(Filtered(ClassPositionsOfNormalSubgroups(h),b->
                ForAll(b,i->IsPrimePowerInt(OrdersClassRepresentatives(h)[i])
                         and OrdersClassRepresentatives(h)[i] mod p=0 or i=1)),
                b->[Sum(b,i->B[i]),b]));
        k:=K[1]; L:=h/K[2]; V:=GetFusionMap(h,L); W:=SizesConjugacyClasses(L);
        SporTest(k>1 and k*Size(L)=Size(h) and d mod k=0);
        q:=d/k;
        I:=First(ClassPositionsOfNormalSubgroups(H),
            b->Sum(b,i->SizesConjugacyClasses(H)[i])=n);
        SporTest(I<>fail);
        blocks:=List(ids,i->q-1);
        if N=2*n and p=2 and ForAll(K[2],i->F[i] in I) then
            blocks:=List(ids,i->q/2-Number([i],x->x in I));
        fi;
    fi;
    counts:=[];
    for i in [1..Length(ids)] do
        r:=Filtered([1..Length(F)],j->F[j]=ids[i]);
        if not layer then
            u:=Sum(r,j->B[j]);
        else
            # A quotient class contains W[j] different cosets. The
            # number of hits is constant on all of those cosets.
            cap:=blocks[i]; T:=[]; u:=0;
            for j in Set(r,t->V[t]) do
                sz:=Sum(Filtered(r,t->V[t]=j),t->B[t])/W[j];
                SporTest(IsInt(sz) and sz<=k);
                if j=1 then u:=sz; else Add(T,[sz,W[j]]);fi;
            od;
            Sort(T);for j in Reversed(T) do
                u:=u+j[1]*Minimum(j[2],cap); cap:=Maximum(0,cap-j[2]);
            od;
        fi;
        Add(counts,Minimum(d-1,u));
    od;
    SporTest(ForAll(counts,x->IsPosInt(x)));
    loss:=Sum([1..Length(c)],i->c[i]*counts[i]^2)/(p-1)/N;
    Print("  ",Identifier(H)," ",p," via ",name," ",counts,"\n");
    return loss;
end;;

# Find distinct regular cells by deterministic words. Membership in
# one cell forces equality of the matrices of overlaps of P-orbits.
SporWitnesses:=function(n,i,order,need)
    local H,P,A,B,O,M,k,x,V,seen,d;
    H:=PrimitiveGroup(n,i); SporTest(Size(H)=order);
    A:=GeneratorsOfGroup(H)[1];B:=GeneratorsOfGroup(H)[2];
    P:=SylowSubgroup(H,2); d:=Size(P); O:=List(Orbits(P,[1..n]),Set);
    SporTest(d=SporPart(order,2) and Sum(O,Length)=n);
    seen:=[]; M:=[];
    for k in [7..2048] do
        x:=Product(List([0..LogInt(k,2)],j->A*B^(1+QuoInt(k,2^j) mod 2)));
        V:=List(O,u->List(O,v->Length(Intersection(OnSets(u,x),v))));
        if not V in M and Size(Intersection(P,P^x))=1 then
            Add(M,V); Add(seen,k);
            if Length(seen)=need then break;fi;
        fi;
    od;
    SporTest(Length(Set(M))=need and Length(seen)=need);
    Print("  degree ",n," verified ",need," distinct full cells by word ",k,"\n");
    return 1-need*d^2/order;
end;;

SporRow:=function(id,parent,T2,T3,layer2,layer3)
    local H,n,N,out,d,w,p,v,L,b,o,D;
    H:=CharacterTable(parent); n:=Size(CharacterTable(id)); N:=Size(H);out:=N/n;
    SporTest(out in [1,2] and (id=parent)=(out=1));
    d:=SporPart(N,2); D:=d^2/out; w:=1; o:=0;
    for p in Set(FactorsInt(N)) do
        v:=SporPart(N,p);
        if p=2 then
            if id="Co2" then L:=SporWitnesses(2300,1,N,12);
            elif id="Fi22" then L:=SporWitnesses(3510,2,N,100);
            else L:=SporBounds(H,n,2,T2,layer2); fi;
            b:=1-L;
        else
            if p=3 then L:=SporBounds(H,n,3,T3,layer3);
            else L:=SporBounds(H,n,p,"",false); fi;
            w:=Maximum(w,v);o:=o+L;
        fi;
        SporTest(L>=0 and L<1);
        PrintTo(SporFile,id,"\t",n,"\t",out,"\t",p,"\t",v,"\t",
                NumeratorRat(L),"\t",DenominatorRat(L),"\n");
    od;
    SporTest(n*(b-o)>6*Maximum(D,w^2));
    Print(id," whole units of largest cell ",Int(n*(b-o)/Maximum(D,w^2)),"\n");
end;;

# Nine smaller groups are covered by simple_cases.tsv. These are the
# other seventeen. A blank field means the centralizer maximum suffices.
SporRow("J4","J4","J4M4","",false,false);
SporRow("McL","McL.2","2^(2+4):(S3xS3)","3^4:(M10x2)",false,false);
SporRow("He","He.2","2^(1+6)_+.L3(2).2","",true,false);
SporRow("Suz","Suz.2","2^(4+6):3S6","3^(2+4):2(S4xD8)",true,false);
SporRow("Ru","Ru","2^3+8:L3(2)","",true,false);
SporRow("ON","O'N.2","","",false,false);
SporRow("Co1","Co1","2^(4+12).(S3x3S6)","3^6:2M12",true,false);
SporRow("Co2","Co2","","",false,false);
SporRow("Co3","Co3","2^2.[2^7*3^2].S3","3^5:(2xm11)",false,false);
SporRow("Fi22","Fi22.2","","3^(1+6)_+:2^(3+4):(S3xS3)",false,true);
SporRow("Fi23","Fi23","2^(6+8):(A7xS3)","Fi23M8",true,true);
SporRow("Fi24'","Fi24'.2","2^(3+12).(L3(2)xS6)","3^2.3^4.3^8.(S5x2S4)",false,false);
SporRow("HN","HN.2","2^3.2^2.2^6.(S3xL3(2))","",false,false);
SporRow("Ly","Ly","","",false,false);
SporRow("Th","Th","2^5.psl(5,2)","",false,false);
SporRow("B","B","[2^35].(S5xL3(2))","",false,false);
SporRow("M","M","2^[39].(L3(2)x3.S6)","",false,false);
CloseStream(SporFile);
Print("sporadic bounds passed\n");
QUIT;
