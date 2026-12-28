# Standalone GAP audit for the matched extensions.
# Build actual permutation subgroups of direct products, then take
# Sylow double cosets and compare their stabilizers up to conjugacy.
# No Python output is read. The table is compared by matched_audit.py.
Reset(GlobalMersenneTwister,212626);;
Reset(GlobalRandomSource,212626);;
MustMatch := function(b)
    if b<>true then Error("matched extensions check failed"); fi;
end;;
MatchOut := OutputTextFile("audit_matched.txt",false);;
SetPrintFormattingStatus(MatchOut,false);;
MatchOuter := [];;
MatchSides := [];;
MatchCodes := rec();;
Qtwo := Group((1,2));;
Qfour := Group((1,2),(3,4));;
Qthree := Group((1,2,3));;

RememberMatch := function(name,G,f,outer)
    local entry,K;
    MustMatch(f<>fail and Source(f)=G and IsSurjective(f));
    K:=Kernel(f);
    MustMatch(IsNormal(G,K) and Size(G)=Size(K)*Size(Range(f)));
    entry:=rec(name:=name,g:=G,f:=f,k:=K,c:=Range(f));
    if outer then
        MustMatch(not IsSolvableGroup(G));
        Add(MatchOuter,entry);
    else
        MustMatch(IsSolvableGroup(G));
        Add(MatchSides,entry);
    fi;
end;;

# Index two and three homomorphisms and the field/diagonal square.
MatchSimple := function()
    local add,GG,inner,subs,diagonal,field,mixed,i,gens,images,f,out;
    out:=function(v) if v then return 1; fi; return 0; end;
    add:=function(name,G,q)
        local K,h;
        K:=DerivedSubgroup(G);
        MustMatch(IsSimpleGroup(K) and Index(G,K)=Size(q) and Size(Centralizer(G,K))=1);
        h:=NaturalHomomorphismByNormalSubgroup(G,K);
        RememberMatch(name,G,h*IsomorphismGroups(Image(h),q),true);
    end;
    add("S5",SymmetricGroup(5),Qtwo);
    add("L7d",PGL(2,7),Qtwo);
    add("L8f",PGammaL(2,8),Qthree);
    GG:=PGammaL(2,9);
    inner:=DerivedSubgroup(GG);
    MustMatch(Size(inner)=360 and IsSimpleGroup(inner) and Size(Centralizer(GG,inner))=1);
    subs:=Filtered(NormalSubgroups(GG),g->Size(g)=720);
    MustMatch(Length(subs)=3);
    diagonal:=First(subs,g->ForAny(AsList(g),x->Order(x)=10));
    field:=First(subs,g->ForAll(AsList(g),x->Order(x)<8));
    mixed:=First(subs,g->g<>field and g<>diagonal);
    MustMatch(diagonal=PGL(2,9) and field=PSigmaL(2,9));
    MustMatch(ForAny(AsList(mixed),x->Order(x)=8));
    add("L9d",diagonal,Qtwo);
    add("L9f",field,Qtwo);
    add("L9m",mixed,Qtwo);
    gens:=GeneratorsOfGroup(GG);
    for i in [1..3] do
        images:=List(gens,x->(1,2)^out(not x in [field,diagonal,mixed][i]));
        f:=GroupHomomorphismByImages(GG,Qtwo,gens,images);
        RememberMatch(Concatenation("L9df",String(i)),GG,f,true);
    od;
    images:=List(gens,x->(1,2)^out(not x in field)*(3,4)^out(not x in diagonal));
    RememberMatch("L9dfV",GG,GroupHomomorphismByImages(GG,Qfour,gens,images),true);
end;;

MatchCompanions := function()
    local add,bin,g,t,u,V,j,x,d,w,F,R,G,a,b,s;
    add:=function(name,G,gen,target,imgs)
        RememberMatch(name,G,GroupHomomorphismByImages(G,target,gen,imgs),false);
    end;
    bin:=function(root,G,gen,fixed)
        local forms,x,y,n,s,i,im;
        n:=Length(gen);
        forms:=[1..2^n-1];
        for x in forms do
            s:=Concatenation(root,String(x));
            im:=List([0..n-1],i->(1,2)^QuoInt(x,2^i));
            add(s,G,Concatenation(gen,fixed),Qtwo,Concatenation(im,List(fixed,j->())));
            for y in Difference(forms,[x]) do
                add(Concatenation(s,String(y)),G,Concatenation(gen,fixed),Qfour,
                    Concatenation(List([1..n],i->im[i]*(3,4)^QuoInt(y,2^(i-1))),
                                  List(fixed,j->())));
            od;
        od;
    end;
    g:=Group((1,2),(1,3)(2,4));
    w:=WreathProduct(SymmetricGroup(3),g);
    MustMatch(Size(w)=10368);
    bin("W",w,[(1,2),Image(Embedding(w,5),(1,2)),Image(Embedding(w,5),(1,3)(2,4))],
         [(1,2,3)]);
    t:=Group((1,2,3));
    u:=WreathProduct(AlternatingGroup(4),t);
    MustMatch(Size(u)=5184);
    F:=(3,4)(7,8)(11,12);
    R:=(5,9)(6,10)(7,11)(8,12);
    for j in [1..3] do
        x:=[F,R,F*R][j];
        G:=ClosureGroup(u,x);
        MustMatch(Size(G)=10368);
        add(Concatenation("B",String(j)),G,Concatenation(GeneratorsOfGroup(u),[x]),
            Qtwo,Concatenation(List(GeneratorsOfGroup(u),a->()),[(1,2)]));
    od;
    V:=ClosureGroup(u,Group(F,R));
    MustMatch(Size(V)=20736);
    bin("D",V,[F,R],GeneratorsOfGroup(u));
    d:=Image(Embedding(u,4),(1,2,3));
    for a in [0..2] do
        for b in [0..2] do
            if a+b>0 then
                s:=Concatenation("T",String(a),String(b));
                add(s,u,[(1,2)(3,4),(2,3,4),d],Qthree,[(),(1,2,3)^a,(1,2,3)^b]);
            fi;
        od;
    od;
end;;

MatchFreq := function(H)
    local i;
    return List(Filtered([1..Length(H)],i->IsBound(H[i])),i->[i-1,H[i]]);
end;;
IncreaseMatch := function(H,k,v)
    if not IsBound(H[k+1]) then H[k+1]:=0; fi;
    H[k+1]:=H[k+1]+v;
end;;

# Intersections as sorted sets. Return the labels indexed by the right
# Sylow and basic data for a check against the submitted permutation model.
FactorHits := function(f,P,all)
    local I,dd,mi,lab;
    I:=List(all,R->AsSSortedList(Intersection(P,R)));
    dd:=Set(I);
    mi:=Filtered(dd,J->ForAll(dd,X->Length(X)>=Length(J) or not IsSubset(J,X)));
    lab:=List(I,J->Position(mi,J));
    MustMatch(Length(mi)>0 and Set(Filtered(lab,j->j<>fail))=[1..Length(mi)]);
    return [lab,Length(dd),List(Collected(List(mi,J->
        [Length(J),Length(Set(J,x->Image(f,x))),Number(I,X->X=J)])),
        y->Concatenation(y[1],[y[2]])),Length(mi)];
end;;

FactorWitnesses := function(entry)
    local G,K,f,primes,P,sets,base,l,b,i,j,gen,perms,img,words,orbs,S,rows,m,g,y,z,
          h,h0,weight,A,B,r,labels,H,s,d,c,w,cur,ok,mm,key,keys,q;
    G:=entry.g; K:=entry.k; f:=entry.f;
    primes:=Set(FactorsInt(Size(G)));
    P:=List(primes,p->SylowSubgroup(G,p));
    sets:=List(P,U->AsList(ConjugacyClassSubgroups(G,U)));
    # Disjoint union of the conjugation actions. Compute this action on
    # the kernel generators, then use every element of the image group.
    gen:=GeneratorsOfGroup(K);
    perms:=List(gen,x->[]);
    base:=[];
    words:=[];
    S:=0;
    for i in [1..Length(sets)] do
        l:=Length(sets[i]);
        Add(base,S);
        Add(words,[1+S..l+S]);
        for j in [1..Length(gen)] do
            Append(perms[j],List(sets[i],U->S+Position(sets[i],U^gen[j])));
        od;
        S:=S+l;
    od;
    img:=Group(List(perms,PermList));
    orbs:=OrbitsDomain(img,Cartesian(words),OnTuples);
    MustMatch(ForAll(words,a->IsTransitive(img,a)));
    MustMatch(Sum(orbs,Length)=Product(sets,Length));
    weight:=Size(K)/Size(img);
    MustMatch(IsInt(weight));
    # Direct enumeration of all simultaneous conjugators for each orbit
    # pair. Multiply back the action kernel and both orbit sizes.
    rows:=[];
    h:=[]; h0:=[];
    keys:=List(sets,a->[]);
    for A in orbs do
        labels:=[];
        mm:=1;
        for i in [1..Length(sets)] do
            j:=A[1][i]-base[i];
            if not IsBound(keys[i][j]) then
                keys[i][j]:=FactorHits(f,sets[i][j],sets[i]);
            fi;
            d:=keys[i][j];
            if not IsBound(rows[i]) then
                rows[i]:=[primes[i],Size(P[i]),Length(sets[i]),Size(PCore(G,primes[i])),d[2],d[3]];
            else
                MustMatch([d[2],d[3]]=[rows[i][5],rows[i][6]]);
            fi;
            labels[i]:=d;
            mm:=mm*d[4];
        od;
        for B in orbs do
            r:=B[1];
            c:=List([1..mm],i->0);
            for g in AsList(img) do
                cur:=0; ok:=true;
                for i in [1..Length(sets)] do
                    q:=labels[i][1][r[i]^g-base[i]];
                    if q=fail then ok:=false; break; fi;
                    cur:=cur*labels[i][4]+q-1;
                od;
                if ok then c[cur+1]:=c[cur+1]+weight; fi;
            od;
            MustMatch(Minimum(c)>0 and Sum(c)<=Size(K));
            w:=Length(A)*Length(B);
            IncreaseMatch(h,Sum(c),w);
            for s in c do IncreaseMatch(h0,s,w); od;
        od;
    od;
    entry.total:=Product(sets,Length);
    entry.min:=First(MatchFreq(h0))[1];
    entry.rows:=rows;
    PrintTo(MatchOut,"[\"",entry.name,"\",",Size(G),",",Size(entry.c),",",rows,
        ",",Collected(List(orbs,Length)),",",MatchFreq(h),",",MatchFreq(h0),"]\n");
    return entry.min;
end;;


FormMatched := function(a,b)
    local D,L,R,z,S,gens,common,B,pi;
    MustMatch(a.c=b.c);
    D:=DirectProduct(a.g,b.g);
    L:=Embedding(D,1);
    R:=Embedding(D,2);
    gens:=Concatenation(List(GeneratorsOfGroup(a.k),h->Image(L,h)),
                        List(GeneratorsOfGroup(b.k),h->Image(R,h)));
    for z in GeneratorsOfGroup(a.c) do
        Add(gens,Image(L,PreImagesRepresentative(a.f,z))*Image(R,PreImagesRepresentative(b.f,z)));
    od;
    S:=Subgroup(D,gens);
    pi:=Projection(D,1)*a.f;
    MustMatch(ForAll(gens,h->Image(pi,h)=Image(b.f,Image(Projection(D,2),h))));
    MustMatch(Size(S)*Size(a.c)=Size(D));
    MustMatch(Image(Projection(D,1),S)=a.g and Image(Projection(D,2),S)=b.g);
    return [S,pi];
end;;

# N-P double cosets give P-orbits of *right Sylows*. A P-orbit of
# intersection subgroups can occur for several such orbits. Combine
# those records before recording the number giving a fixed intersection.
MatchedProfile := function(a,b)
    local t,G,pi,p,P,N,K,orbs,classes,reps,weight,r,J,idx,m,X,L,o,c,Z,
          total,counts,x,i,v,nn,targets,labels,prior,S;
    t:=FormMatched(a,b);
    G:=t[1]; pi:=t[2];
    p:=FactorsInt(Size(a.c))[1];
    P:=SylowSubgroup(G,p);
    N:=Normalizer(G,P);
    K:=PCore(G,p);
    orbs:=DoubleCosets(G,N,P);
    MustMatch(Sum(orbs,Size)=Size(G));
    classes:=[]; reps:=[]; weight:=[];
    SortBy(orbs,d->-Size(d));
    for r in orbs do
        J:=Intersection(P,P^Representative(r));
        MustMatch(IsSubgroup(J,K));
        idx:=PositionProperty(reps,Q->Size(Q)=Size(J) and IsConjugate(P,Q,J));
        if idx=fail then
            Add(reps,J);
            o:=Orbit(P,J,OnPoints);
            MustMatch(Size(P)=Size(Normalizer(P,J))*Length(o));
            Add(classes,o);
            Add(weight,0);
            idx:=Length(classes);
        fi;
        m:=Size(r)/(Size(N)*Length(classes[idx]));
        MustMatch(IsInt(m));
        weight[idx]:=weight[idx]+m;
    od;
    nn:=Index(G,N);
    MustMatch(Sum([1..Length(classes)],i->weight[i]*Length(classes[i]))=nn);
    labels:=[];
    for i in [1..Length(classes)] do
        J:=reps[i];
        if ForAll(classes,O->Size(O[1])>=Size(J) or ForAll(O,h->not IsSubgroup(J,h))) then
            v:=[Size(J),Size(Image(pi,J)),weight[i]];
            Append(labels,List(classes[i],Q->v));
        fi;
    od;
    MustMatch(Length(labels)>0);
    counts:=List(Collected(labels),r->Concatenation(r[1],[r[2]]));
    total:=(a.total*b.total)^2;
    targets:=Length(labels)*Product(Filtered(Concatenation(a.rows,b.rows),row->row[1]<>p),
                                    row->Sum(row[6],z->z[4]));
    PrintTo(MatchOut,"[\"",a.name,"\",\"",b.name,"\",",Size(G),",",Size(a.c),",",p,",",
        Size(P),",",nn,",",Size(K),",",Sum(classes,Length),",",counts,",",
        total,",",total*targets,",",a.min*b.min,"]\n");
    return [Length(orbs),Length(classes),Length(labels)];
end;;


MatchSimple();
MatchCompanions();
MustMatch(Length(MatchOuter)=10 and Length(MatchSides)=69);
MatchSummary:=[];;
for a in Concatenation(MatchOuter,MatchSides) do
    value:=FactorWitnesses(a);
    if a in MatchOuter then Print(a.name," minimum kernel count ",value,"\n"); fi;
od;
for a in MatchOuter do
    for b in MatchSides do
        if a.c=b.c then Add(MatchSummary,MatchedProfile(a,b)); fi;
    od;
od;
CloseStream(MatchOut);
MustMatch(Length(MatchSummary)=160);
Print("Total right-Sylow orbits, intersection classes, distinct minima ",
      Sum(MatchSummary),"\n");
Print("matched extension checks passed\n");
QUIT;
