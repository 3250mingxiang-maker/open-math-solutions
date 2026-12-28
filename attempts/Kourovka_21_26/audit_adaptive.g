# Independent adaptive test in degree four over seven. GAP 4.16.1.
SizeScreen([4096,30]);;
AuditSeven := function()
    local ck,k,e,i,j,h,t,Q,H,swap,gens,G,V,U,Y,Z,orbs,T,good,
        s,S,bad,lost,I,P,c,A,F,R,count,L,n,let,co,p,K,w,small,hit,
        orders,result,ranks,nonreg,bs,x,g,mc,big;
    ck:=function(ok) if not ok then Error("adaptive test failed"); fi; end;
    k:=GF(7);
    e:=IdentityMat(2,k);
    i:=One(k)*[[0,6],[1,0]];
    j:=One(k)*[[2,3],[3,5]];
    h:=5*(i-j); t:=(-e+i+j+i*j)/2;
    Q:=Group(i,j,h);
    ck(Size(Q)=16 and IsQuaternionGroup(Q) and Order(t)=3);
    Y:=Group(t,2*e);
    ck(Size(Y)=9 and IsNormal(Group(i,j,h,t),Group(i,j)));
    U:=AsList(k^2);
    co:=OrbitsDomain(Y,U,OnRight);
    T:=Filtered(co,a->Length(a)=9);
    orbs:=Filtered(OrbitsDomain(Q,U,OnRight),a->Length(a)>1);
    ck(Length(orbs)=3 and ForAll(orbs,a->Length(a)=16));
    for s in orbs do
        ranks:=[];
        for w in U do
            hit:=List(T,a->Length(Intersection(a,List(s,x->x+w))));
            Add(ranks,[Sum(hit),Number(hit,x->x>0)]);
        od;
        ck(Minimum(List(ranks,a->a[1]))=9 and Minimum(List(ranks,a->a[2]))=3);
    od;
    Print("plane orbits ",Length(orbs)," shifts ",Length(U),"\n");
    gens:=Concatenation(List(GeneratorsOfGroup(Q),g->KroneckerProduct(g,e)),
          List(GeneratorsOfGroup(Q),g->KroneckerProduct(e,g)));
    swap:=IdentityMat(4,k){[1,3,2,4]};
    Add(gens,swap);
    G:=Group(gens);
    Z:=Group(KroneckerProduct(t,e),KroneckerProduct(e,t),2*IdentityMat(4,k));
    ck(Size(G)=256 and Size(Z)=27);
    V:=AsList(k^4);
    big:=Filtered(OrbitsDomain(Z,V,OnRight),a->Length(a)=27);
    bad:=Difference(V,Union(big));
    ck(Length(bad)=241);
    # GAP computes the conjugacy classes, unlike the explicit extensions
    # in adaptive.py. Action on the nonzero points is faithful.
    U:=Difference(V,[Zero(V[1])]);
    P:=Action(G,U,OnRight);
    ck(Size(P)=256);
    I:=Filtered(Elements(P),x->Order(x)=2);
    A:=[1..Length(U)];
    F:=List(I,x->Filtered(A,n->n^x=n));
    R:=[];
    small:=[];
    nonreg:=[];
    orders:=[];
    result:=[];
    for c in ConjugacyClassesSubgroups(P) do
        H:=Representative(c);
        let:=Filtered([1..Length(I)],i->I[i] in H);
        good:=Difference(A,Union(Concatenation([[]],F{let})));
        n:=Length(good);
        Append(orders,List([1..Size(c)],i->Size(H)));
        if n<807 then
            Append(small,List([1..Size(c)],i->[Size(H),n]));
        fi;
        if n>0 then
            if n<807 then
                for K in AsList(c) do
                    g:=RepresentativeAction(P,H,K);
                    AddSet(R,OnSets(good,g));
                od;
            fi;
            Append(result,List([1..Size(c)],i->n));
        else
            ck(Size(c)=1);
            orbs:=OrbitsDomain(H,A);
            T:=List(orbs,s->Stabilizer(H,s[1]));
            L:=List(T,y->AsList(ConjugacyClassSubgroups(H,y)));
            bs:=[];
            for p in [1..Length(T)] do
                S:=Union(orbs{Filtered([1..Length(T)],
                    i->ForAny(L[p],K->IsSubgroup(K,T[i])))});
                if Length(S)<807 then AddSet(R,S); fi;
                for x in L[p] do AddSet(bs,[x,Length(S)]); od;
            od;
            Add(nonreg,[Size(H),Collected(List(bs,a->a[2]))]);
            Add(result,Minimum(List(bs,a->a[2])));
        fi;
    od;
    Sort(nonreg);
    ck(Length(orders)=1103 and Length(R)=4);
    ck(Collected(small)=[[[64,576],3],[[128,0],1],[[128,384],2],[[256,0],1]]);
    ck(Collected(orders)=[[1,1],[2,67],[4,263],[8,359],[16,263],[32,111],[64,31],[128,7],[256,1]]);
    ck(Minimum(result)=384 and Number(result,x->x<807)=7);
    Print("subgroups by order ",Collected(orders),"\n");
    Print("nonregular subgroups ",nonreg,"\n");
    Print("small subgroups ",Collected(small),"\n");
    Print("counts by minimum ",Collected(result),"\n");
    # Compute every shift by direct set intersection, not convolution.
    lost:=[];
    for s in R do
        K:=Set(U{s});
        ck(Set(K,x->2*x)=K);
        count:=List(V,w->Number(bad,x->x-w in K));
        mc:=Maximum(count);
        ck(Length(K)/3-mc>Size(Z));
        Add(lost,[Length(K),mc,Number(count,n->n=mc)]);
    od;
    Sort(lost);
    ck(lost=[[384,48,12],[576,67,48],[576,96,1],[576,96,1]]);
    Print("translated exceptional sets ",lost,"\n");
end;;
AuditSeven();
Print("adaptive checks passed\n");
QUIT;
