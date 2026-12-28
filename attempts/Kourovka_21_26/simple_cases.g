# Kourovka 21.26. Exact tests on non-PSL2 simple groups and their extensions.
# Run gap -q -A --quitonbreak simple_cases.g with CTblLib installed.
# No AssertLevel setting, external atlas generator downloads, or sampling.
if LoadPackage("ctbllib") <> true then Error("CTblLib is required"); fi;
Reset(GlobalMersenneTwister, 2126);;
Reset(GlobalRandomSource, 2126);;
CheckCase := function(b)
    if b<>true then Error("failed simple-group certificate"); fi;
end;;
CaseFile := OutputTextFile("simple_cases.tsv",false);;
SetPrintFormattingStatus(CaseFile,false);;
PrintTo(CaseFile,"group\torder\touter\tprime\touter_p\tH\tP\tmethod\tbad\tmax_minimum\n");
SaveCase := function(name,n,out,p,k,m,method,bad,mn)
    CheckCase(IsInt(bad) and bad>=0 and bad<n*k and (p=2 or mn=1));
    PrintTo(CaseFile,name,"\t",n,"\t",out,"\t",p,"\t",k,"\t",n*k,"\t",m,
        "\t",method,"\t",bad,"\t",mn,"\n");
end;;

# Return one subgroup for each P-conjugacy class of minimal intersections.
# In singular mode discard the trivial subgroup before computing minima.
MinCases := function(H,P,dc,singular)
    local classes,reps,d,J,found,O,x;
    classes:=[]; reps:=[];
    dc:=ShallowCopy(dc);
    SortBy(dc,c->-Size(c));
    for d in dc do
        J:=Intersection(P,P^Representative(d));
        CheckCase(Size(J)*Size(d)=Size(P)^2);
        if singular and Size(J)=1 then continue; fi;
        found:=ForAny(classes,C->ForAny(C,els->ForAll(els,t->t in J)));
        if not found then
            Add(reps,J);
            O:=Orbit(P,AsSSortedList(J),OnSets);
            CheckCase(Length(O)*Size(Normalizer(P,J))=Size(P));
            Add(classes,O);
        fi;
    od;
    CheckCase(Length(reps)>0 and IsSubgroup(H,P));
    return reps;
end;;

# Where the union bound for 2 and 3 together is insufficient, take a
# regular 2-cell and the opposite-flag suborbit at 3. Verify for *every*
# left and right flag, reducing by the two U actions.
FlagCheck := function(S,P)
    local Q,N,U,hom,B,Z,n,i,oi,adj0,adj,orbs,hh,cos,base,labels,j,x,F,counts,
        u,v,least;
    Q:=SylowSubgroup(S,3);
    N:=Normalizer(S,Q);
    hom:=ActionHomomorphism(S,RightCosets(S,N),OnRight);
    B:=Image(hom); U:=Intersection(S,P);
    Z:=Image(hom,U); n:=Index(S,N);
    CheckCase(Size(B)=Size(S) and Size(Z)=Size(U));
    i:=First([1..n],v->ForAll(GeneratorsOfGroup(Image(hom,N)),g->v^g=v));
    CheckCase(i<>fail and Size(Stabilizer(B,i))=Size(N));
    oi:=Orbits(Image(hom,Q),[1..n]);
    adj0:=First(oi,o->Length(o)=Size(Q));
    CheckCase(adj0<>fail);
    adj:=List([1..n],v->OnSets(Set(adj0),RepresentativeAction(B,i,v)));
    orbs:=Orbits(Z,[1..n]);
    hh:=ClosureGroup(S,P);
    cos:=Filtered(DoubleCosets(hh,P,P),c->Size(c)=Size(P)^2);
    CheckCase(Length(cos)>0 and Sum(orbs,Length)=n);
    labels:=[];
    for i in [1..Length(orbs)] do
        for j in orbs[i] do labels[j]:=i; od;
    od;
    for base in cos do
        x:=Representative(base);
        if not x in S then x:=x*First(AsList(P),z->x*z in S); fi;
        CheckCase(x in S and x in base and Size(Intersection(P,P^x))=1);
        F:=Image(hom,x);
        counts:=List(orbs,o->List(orbs,e->0));
        for i in [1..Length(orbs)] do
            for u in orbs[i] do
                for v in adj[u^F] do
                    counts[i][labels[v]]:=counts[i][labels[v]]+1;
                od;
            od;
        od;
        CheckCase(Sum(counts,Sum)=n*Size(Q));
        least:=Minimum(List([1..Length(orbs)],i->Minimum(List([1..Length(orbs)],
          j->counts[i][j]*Size(U)^2/(Length(orbs[i])*Length(orbs[j]))))));
        if least>=1000 then
            Print("flags ",Size(S)," ",n," points, ",Length(orbs),
                  " orbits, lower bound 1000, computed ",least,"\n");
            return 1000;
        fi;
    od;
    Error("no flag certificate");
end;;

# For O8+(2), compute the second moment for Sylow 3 on an arbitrary
# Sylow 2 coset, using the natural small permutation representation.
OrthogonalCheck := function(S)
    local P,Q,rr,V,losses,tbl,seen,g,counts,n,x,c,F,v,t;
    P:=SylowSubgroup(S,2); Q:=SylowSubgroup(S,3);
    rr:=List(DoubleCosets(S,Normalizer(S,Q),P),Representative);
    V:=Filtered(AsList(Q),x->Order(x)=3);
    losses:=[]; tbl:=[];
    seen:=NewDictionary(One(S),true);
    for g in rr do
        counts:=[]; n:=0;
        for x in V do
            c:=LookupDictionary(seen,x^g);
            if c=fail then
                F:=Orbit(P,x^g);
                Add(tbl,Length(F));
                c:=Length(tbl);
                for v in F do AddDictionary(seen,v,c); od;
            fi;
            if not IsBound(counts[c]) then counts[c]:=0; fi;
            counts[c]:=counts[c]+1;
        od;
        for t in [1..Length(counts)] do
            if IsBound(counts[t]) then n:=n+counts[t]^2/tbl[t]; fi;
        od;
        Add(losses,n/2);
    od;
    CheckCase([Size(P),Size(Q),Length(rr),Length(V),Length(tbl),Sum(tbl),Maximum(losses)]
      =[4096,243,93,134,196,365120,473/512]);
    Print("O8+ second moment ",Maximum(losses)," on ",Length(rr)," Sylow orbits\n");
end;;

# A cyclic Sylow permits a normalizer count. For others, union-bound by
# prime-order element transporters, grouping only by centralizer order.
# Switch to exact double cosets when this estimate is too costly.
EstimateCase := function(S,H,P,p)
    local X,C,F,t,l,D,sz,good,J,mx,g,skip;
    if IsCyclic(P) then
        g:=First(GeneratorsOfGroup(P),x->Order(x)=Size(P));
        return ["cyclic",Size(Normalizer(H,Subgroup(H,[g^(Size(P)/p)]))),1];
    fi;
    skip:=Size(S)<126000 or (Size(S)=174182400 and p in [2,3]);
    if not skip then
        X:=Filtered(ConjugacyClasses(P),c->Order(Representative(c))=p);
        C:=List(X,c->Size(Centralizer(H,Representative(c))));
        F:=List(X,Size);
        t:=Sum(Set(C),l->l*Sum(Filtered([1..Length(C)],i->C[i]=l),i->F[i])^2)/(p-1);
        CheckCase(IsInt(t) and t>0);
        if 2*t<Size(H) then return ["classes",t,1]; fi;
    fi;
    D:=DoubleCosets(H,P,P);
    sz:=List(D,Size);
    CheckCase(Sum(sz)=Size(H) and ForAll(sz,b->Size(P)^2 mod b=0));
    good:=Number(sz,d->d=Size(P)^2)*Size(P)^2;
    if good>0 then return ["cells",Size(H)-good,1]; fi;
    CheckCase(p=2);
    J:=MinCases(H,P,D,false);
    mx:=Maximum(List(J,Size));
    Print("nontrivial minima ",Size(S),".",Index(H,S)," ",SortedList(List(J,Size)),"\n");
    return ["minima",Size(H)-Size(P)^2/mx,mx];
end;;

# For U3(3)^2, the two regular inner cells in a free outer orbit
# and the fixed regular cell have different roles.
UnitaryCheck := function(S,H,P)
    local D,U,J,counts,mins;
    U:=Intersection(P,S); D:=DoubleCosets(H,P,P);
    J:=List(D,d->Intersection(P,P^Representative(d)));
    counts:=Collected(List(J,j->[Size(j),Size(Intersection(j,U))]));
    CheckCase(counts=[[[1,1],1],[[2,1],1],[[2,2],1],[[4,2],2],[[8,4],2],
                [[16,8],2],[[32,16],2],[[64,32],1]]);
    mins:=MinCases(H,P,D,true);
    CheckCase(SortedList(List(mins,j->[Size(j),Size(Intersection(j,U))]))=[[2,1],[2,2]]);
    Print("U3(3) minimal nontrivial classes 2, 2\n");
end;;

CheckSimple := function(S)
    local A,f,a,B,q,p,P,U,Y,H,primes,b,rows,t,loss,loss2,loss3,worst,odd,rest,
          flags,k,name,n,out,vals,V,order,full,targets;
    name:=Name(S); n:=Size(S);
    CheckCase(IsSimpleGroup(S) and not IsAbelian(S));
    if n=174182400 then OrthogonalCheck(S); fi;
    A:=AutomorphismGroup(S); a:=IsomorphismPermGroup(A);
    B:=Image(a,InnerAutomorphismsAutomorphismGroup(A)); A:=Image(a);
    CheckCase(Size(B)=n and IsNormal(A,B));
    f:=NaturalHomomorphismByNormalSubgroup(A,B);
    q:=Image(f); out:=Size(q);
    CheckCase(Size(A)=n*out);
    flags:=n in [25920,3265920,6065280];
    primes:=Set(FactorsInt(Size(A)));
    loss:=0; odd:=0; rest:=0;
    for p in primes do
        Y:=SylowSubgroup(q,p);
        H:=PreImage(f,Y);
        P:=SylowSubgroup(H,p);
        t:=EstimateCase(B,H,P,p);
        if n=6048 and p=2 then UnitaryCheck(B,H,P); fi;
        if flags and p=2 then CheckCase(FlagCheck(B,P)=1000); fi;
        if t[3]>1 then
            # Only necessary when the largest outer p-subgroup has no
            # trivial intersection. Enumerate all subgroups up to conjugacy.
            targets:=List(ConjugacyClassesSubgroups(Y),Representative);
        elif n=174182400 and p=3 then
            targets:=[TrivialSubgroup(Y),Y];
        else
            targets:=[Y];
        fi;
        vals:=[];
        for U in targets do
            if U<>Y then
                H:=PreImage(f,U); P:=SylowSubgroup(H,p);
                b:=EstimateCase(B,H,P,p);
            else
                H:=PreImage(f,U); P:=SylowSubgroup(H,p); b:=t;
            fi;
            k:=Size(U);
            CheckCase(Size(H)=k*n and Size(P)=k*Size(SylowSubgroup(B,p)));
            SaveCase(name,n,out,p,k,Size(P),b[1],b[2],b[3]);
            Add(vals,b[2]/Size(H));
            if n=174182400 then
                if p=2 and k=1 then loss2:=b[2]/Size(H); fi;
                if p=3 and k=3 then loss3:=b[2]/Size(H); fi;
                if p=2 and k=2 then CheckCase(b[3]=8); fi;
            fi;
        od;
        worst:=Maximum(vals);
        loss:=loss+worst;
        if p>2 then odd:=odd+worst; fi;
        if p>3 then rest:=rest+worst; fi;
    od;
    if flags then
        CheckCase(out mod 3 <> 0 and n*rest<1000);
    elif n=174182400 then
        CheckCase(out=6 and not IsAbelian(q) and loss2+loss3+rest<1);
        CheckCase(rest*n<(1-473/512)*2^22);
    else
        if loss>=1 then Print("failed ",name," ",loss,"\n"); fi;
        CheckCase(loss<1);
    fi;
    if n in [2520,5616,7920] then
        CheckCase(n*(1-loss)>Size(SylowSubgroup(B,2))^2*Size(SylowSubgroup(q,2)));
    fi;
    if n=6048 then CheckCase(n*odd<1024); fi;
    Print("checked ",name," ",n," outer ",out," sum ",loss,"\n");
end;;

# J3 need not be realized as a large permutation group. Use library
# character tables, with the fusion through a subgroup of order 3840.
CheckJ3 := function()
    local S,A,M,F,n,k,fu,fm,I,ns,ls,r,p,c,t,i,loss,J,odds,proj;
    S:=CharacterTable("J3"); A:=CharacterTable("J3.2");
    n:=Size(S); CheckCase(n=50232960 and Size(A)=2*n);
    M:=CharacterTable("2^(1+4).S5");
    CheckCase(Identifier(M) in Maxes(A) and Size(M)=3840);
    k:=First(ClassPositionsOfNormalSubgroups(M),
      b->Sum(b,i->SizesConjugacyClasses(M)[i])=32);
    F:=M/k; fu:=GetFusionMap(M,F); fm:=GetFusionMap(M,A);
    I:=Filtered([1..NrConjugacyClasses(M)],i->OrdersClassRepresentatives(M)[i]=2);
    CheckCase(List(I,i->[SizesConjugacyClasses(M)[i],fm[i],
      SizesConjugacyClasses(F)[fu[i]]])=[[1,2,1],[10,2,1],[120,2,15],[120,18,10]]);
    CheckCase(Size(F)=120 and List([2,18],i->SizesCentralizers(A)[i])=[3840,4896]);
    CheckCase(Filtered([1..NrConjugacyClasses(A)],i->OrdersClassRepresentatives(A)[i]=2)
        =[2,18]);
    t:=35^2*3840+24^2*4896;
    SaveCase("J_3",n,2,2,2,256,"table",t,1); loss:=t/Size(A);
    for p in [3,5,17,19] do
        J:=Filtered([1..NrConjugacyClasses(S)],i->OrdersClassRepresentatives(S)[i]=p);
        c:=Maximum(List(J,i->SizesCentralizers(S)[i]));
        r:=p^Number(FactorsInt(n),i->i=p);
        t:=(r-1)^2*c/(p-1);
        SaveCase("J_3",n,2,p,1,r,"table",t,1);
        loss:=loss+t/n;
    od;
    CheckCase(loss=17693671/25116480);
    Print("checked J_3 ",n," outer 2 sum ",loss,"\n");
end;;

# Using disjoint intervals avoids GAP's optional AtlasRep download for J3.
for case2126 in SimpleGroupsIterator(1,50232959:NOPSL2) do
    if not (Size(case2126) in [60,360]) then CheckSimple(case2126); fi;
od;
CheckJ3();
for case2126 in SimpleGroupsIterator(50232961,674999999:NOPSL2) do
    CheckSimple(case2126);
od;
CloseStream(CaseFile);
Print("simple cases passed\n");
QUIT;
