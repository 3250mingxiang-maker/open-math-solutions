# Independent audit of the simple_cases.tsv counts.
# This program loads no other script. Work with the last derived subgroup,
# Sylow conjugation actions and raw prime-order elements.
if LoadPackage("ctbllib")<>true then Error("CTblLib required");fi;
Reset(GlobalMersenneTwister,2621);;
Reset(GlobalRandomSource,2621);;
VerifyExtension := function(x)
    if not x then Error("extension audit failed");fi;
end;;
ReadExtension := function(line)
    local s;
    s:=SplitString(line,"\t");
    return rec(group:=s[1], n:=Int(s[2]), outer:=Int(s[3]), p:=Int(s[4]),
               k:=Int(s[5]), order:=Int(s[6]), sylow:=Int(s[7]),
               method:=s[8], bad:=Int(s[9]), m:=Int(s[10]));
end;;

# Here enumerate the actual elements of P, take their conjugation orbits
# and calculate the centralizer orders from full group class sizes.
ClassBound := function(H,P,p)
    local A,I,O,V,U,x,l,s,n,c;
    A:=Filtered(AsList(P),x->Order(x)=p);
    I:=OrbitsDomain(P,A,OnPoints);
    V:=[];
    for O in I do
        x:=O[1];
        c:=Size(H)/Size(ConjugacyClass(H,x));
        Append(V,List(O,j->c));
    od;
    VerifyExtension(Length(V)=Length(A));
    return Sum(Collected(V),pair->pair[1]*pair[2]^2)/(p-1);
end;;

CyclicBound := function(H,P,p)
    local el,C;
    el:=Filtered(AsList(P),g->Order(g)=p);
    VerifyExtension(Length(el)=p-1);
    C:=ConjugacyClass(H,el[1]);
    return Size(H)*Number(el,g->g in C)/Size(C);
end;;

# On Sylows the point stabilizers are intersections: a p-subgroup in the
# normalizer of a Sylow is contained in that Sylow. Use GAP's coset action.
# Return the exact failure count from the union of the free orbits.
FreeCount := function(H,P)
    local N,a,J,o,m,free;
    N:=Normalizer(H,P);
    m:=Index(H,N);
    a:=FactorCosetAction(H,N);
    J:=Image(a,P);
    VerifyExtension(Size(Kernel(a))=1);
    o:=OrbitLengthsDomain(J,[1..m]);
    VerifyExtension(Sum(o)=m);
    free:=Number(o,k->k=Size(P))*Size(P);
    return (m-free)*Size(N);
end;;

# Actual point stabilizers in the Sylow action. Test containment via the
# union of the conjugates of the earlier stabilizers. For the largest
# case use the Sylow normalizer and pull back the orbit representatives
# to avoid storing thousands of permutations on 42,525 points.
SingularCount := function(H,P)
    local N,d,T,J,K,classes,found,smallest,e,S,els,l,tests,c,order;
    N:=Normalizer(H,P);
    T:=List(DoubleCosets(H,N,P),Representative);
    J:=List(T,x->Stabilizer(P,P^x,OnPoints));
    VerifyExtension(Sum(J,j->Index(P,j))=Index(H,N));
    SortBy(J,Size);
    classes:=[];
    tests:=[];
    for K in J do
        if ForAny(tests,orb->ForAny(orb,t->ForAll(t,x->x in K))) then continue; fi;
        Add(classes,K);
        els:=GeneratorsOfGroup(K);
        Add(tests,Orbit(P,els,OnTuples));
    od;
    order:=List(classes,Size);
    VerifyExtension(Minimum(order)>1);
    return [Size(H)-Size(P)^2/Maximum(order), Maximum(order)];
end;;

# Repeat the three exceptional overlap tests directly on elements of a
# regular inner 2-cell. Count good images of a single flag for every pair
# of U-orbit representatives. No weighted incidence matrix is used.
DirectFlags := function(B,P)
    local Q,N,a,X,U,S,ds,x,A,points,b,orbs,reps,H,flags,usable,v,r,f,g,h,
          j,elts,left,y,z,acc,worst,targets;
    Q:=SylowSubgroup(B,3); N:=Normalizer(B,Q);
    a:=FactorCosetAction(B,N);
    VerifyExtension(Size(Kernel(a))=1);
    X:=Image(a); U:=Intersection(P,B); S:=Image(a,U);
    points:=[1..Index(B,N)];
    reps:=List(OrbitsDomain(S,points),o->o[1]);
    targets:=[];
    for b in reps do
        H:=SylowSubgroup(Stabilizer(X,b),3);
        VerifyExtension(Size(H)=Size(Q));
        orbs:=OrbitsDomain(H,points);
        Add(targets,BlistList(points,Concatenation(Filtered(orbs,o->Length(o)=Size(H)))));
    od;
    ds:=DoubleCosets(B,U,U);
    for x in List(Filtered(ds,d->Size(d)=Size(U)^2),Representative) do
        if Size(Intersection(P,P^x))<>1 then continue;fi;
        elts:=AsList(S);
        y:=Image(a,x);
        worst:=Size(S)^2;
        for r in reps do
            left:=List(elts,g->(r^g)^y);
            flags:=Concatenation(List(left,j->List(elts,g->j^g)));
            worst:=Minimum(worst,Minimum(List(targets,t->Number(flags,j->t[j]))));
            if worst<1000 then break;fi;
        od;
        if worst>=1000 then
            Print("audit flags ",Size(B)," at least ",worst,"\n");
            return;
        fi;
    od;
    Error("insufficient direct flag count");
end;;

# Independent of the orbit histogram: count order-three element coincidences
# over every single element of U on each orbit of Sylow 3-subgroups.
DirectOrthogonal := function(B)
    local U,T,C,g,V,total,nums,y,N,L;
    U:=SylowSubgroup(B,2); T:=SylowSubgroup(B,3);
    C:=AsSSortedList(U); N:=Normalizer(B,T);
    L:=Filtered(AsList(T),x->Order(x)=3);
    nums:=[];
    for g in List(DoubleCosets(B,N,U),Representative) do
        V:=Set(L,t->t^g);
        total:=0;
        for y in C do
            total:=total+Number(V,x->x^y in V);
        od;
        Add(nums,total/(2*Length(C)));
    od;
    VerifyExtension([Length(nums),Maximum(nums)]=[93,473/512]);
    Print("audit orthogonal maximum ",Maximum(nums),"\n");
end;;

VerifyOne := function(groupRows)
    local G,F,A,B,pi,O,Y,Z,J,H,P,n,k,name,expected,obs,rows,rows_p,
          m,p,amount,t,y,io,side,method,j,ListOut,aout;
    n:=groupRows[1].n;
    name:=groupRows[1].group;
    Print("checking ",name,"\n");
    G:=First(AllSmallNonabelianSimpleGroups([n]),g->Name(g)=name);
    VerifyExtension(G<>fail);
    if n=174182400 then DirectOrthogonal(G);fi;
    F:=AutomorphismGroup(G);
    A:=Image(IsomorphismPermGroup(F));
    B:=Last(DerivedSeriesOfGroup(A));
    VerifyExtension(Size(B)=n and Index(A,B)=groupRows[1].outer);
    pi:=NaturalHomomorphismByNormalSubgroup(A,B);
    O:=Image(pi);
    for p in Set(FactorsInt(Size(A))) do
        rows_p:=Filtered(groupRows,t->t.p=p);
        VerifyExtension(Length(rows_p)>0);
        Y:=SylowSubgroup(O,p);
        if Length(rows_p)>1 then
            VerifyExtension(IsAbelian(Y));
            ListOut:=AllSubgroups(Y);
        else
            ListOut:=[Y];
        fi;
        expected:=SortedList(List(rows_p,t->[t.k,t.sylow,t.bad,t.m]));
        obs:=[];
        for Z in ListOut do
            k:=Size(Z);
            H:=PreImage(pi,Z);
            P:=SylowSubgroup(H,p);
            rows:=Filtered(rows_p,j->j.k=k);
            VerifyExtension(rows<>[] and ForAll(rows,j->j.order=Size(H)));
            if n in [25920,3265920,6065280] and p=2 then DirectFlags(B,P); fi;
            if Length(rows)>1 then
                # The three involution subgroups in Out(L3(4)) differ.
                # Compute the free count first to distinguish the singular row.
                amount:=FreeCount(H,P); m:=1;
                if amount=Size(H) then
                    io:=SingularCount(H,P); amount:=io[1]; m:=io[2];
                fi;
            else
                method:=rows[1].method; m:=1;
                if method="classes" then amount:=ClassBound(H,P,p);
                elif method="cyclic" then amount:=CyclicBound(H,P,p);
                elif method="cells" then amount:=FreeCount(H,P);
                elif method="minima" then
                    io:=SingularCount(H,P); amount:=io[1]; m:=io[2];
                else Error("unexpected audit method");fi;
            fi;
            Add(obs,[k,Size(P),amount,m]);
        od;
        if expected<>SortedList(obs) then
            Print("audit discrepancy ",name," ",p," ",expected," vs ",obs,"\n");
            Error("audit discrepancy");
        fi;
    od;
    Print("audited ",name," ",Length(groupRows)," rows\n");
end;;

VerifyTableJ := function(rows)
    local G,A,sub,maxes,f,r,t,p,d,S,all,c,idx,used,z,vals,j,h,n,Q,
          ker,projection,rate,L;
    G:=CharacterTable("J3"); A:=CharacterTable("J3.2");
    maxes:=List(Maxes(A),CharacterTable);
    sub:=First(maxes,g->Size(g) mod 256=0);
    VerifyExtension(Size(sub)=3840);
    f:=GetFusionMap(sub,A);
    used:=Filtered([1..NrConjugacyClasses(sub)],i->OrdersClassRepresentatives(sub)[i]=2);
    d:=SizesConjugacyClasses(sub);
    ker:=First(ClassPositionsOfNormalSubgroups(sub),a->Sum(a,i->d[i])=32);
    Q:=sub/ker;
    projection:=GetFusionMap(sub,Q);
    S:=SymmetricGroup(5); L:=SylowSubgroup(S,2);
    rate:=[];
    for c in ConjugacyClasses(S) do
        if Order(Representative(c))<=2 then
            rate[Size(c)]:=Number(AsList(L),v->v in c)/Size(c);
        fi;
    od;
    vals:=[]; n:=Size(G);
    for j in Set(used,i->f[i]) do
        h:=Sum(Filtered(used,i->f[i]=j),
          i->d[i]*rate[SizesConjugacyClasses(Q)[projection[i]]]);
        Add(vals,[h,SizesCentralizers(A)[j]]);
    od;
    VerifyExtension(SortedList(vals)=[[24,4896],[35,3840]]);
    for t in rows do
        p:=t.p;
        if p=2 then z:=Sum(vals,b->b[1]^2*b[2]);
        else
            c:=Minimum(List(Filtered([1..NrConjugacyClasses(G)],
              i->OrdersClassRepresentatives(G)[i]=p),i->SizesConjugacyClasses(G)[i]));
            z:=(t.sylow-1)^2*n/((p-1)*c);
        fi;
        VerifyExtension(z=t.bad);
    od;
    Print("audited J_3 ",Length(rows)," rows\n");
end;;

AuditExtensions := function()
    local data,rows,names,g,n;
    data:=SplitString(ReplacedString(StringFile("simple_cases.tsv"),"\r\n","\n"),"\n");
    VerifyExtension(Length(data)=214);
    rows:=List(data{[2..Length(data)]},ReadExtension);
    names:=Set(rows,t->t.group); VerifyExtension(Length(names)=47);
    for g in names do
        if g="J_3" then VerifyTableJ(Filtered(rows,t->t.group=g));
        else VerifyOne(Filtered(rows,t->t.group=g));fi;
    od;
    Print("independent extension checks passed\n");
end;;
AuditExtensions();
QUIT;
