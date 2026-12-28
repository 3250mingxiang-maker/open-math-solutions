# Independent enumeration in the *inner* simple group. Locate triality
# by its action on the inner double-coset incidence matrices.
Reset(GlobalMersenneTwister,661);;
Reset(GlobalRandomSource,661);;
SizeScreen([4096,40]);;
AssertInner:=function(x)
    if x<>true then Error("inner flag check"); fi;
end;;
InnerTest:=function(outer)
    local X,U,sig,F,A,P,I,Q,t,B,gs,L,psi,pt,tt,conv,ind,image,L2,i,j,k,x,y,
          r,s,w,tw,D,reg,mix,co,o,z,c,mm,total,peak,good,st,h,check;
    if outer then
        X:=POmega(1,8,2);
        X:=Action(X,First(Orbits(X,MovedPoints(X)),o->Length(o)=135));
    else
        X:=SmallSimpleGroup(1451520);
    fi;
    AssertInner(IsSimpleGroup(X));
    U:=SylowSubgroup(X,2);
    sig:=List(Orbits(U,MovedPoints(X)),Set);
    F:=Orbit(X,sig,OnTuplesSets);
    AssertInner(Length(F)=Index(X,U));
    gs:=GeneratorsOfGroup(X);
    if outer then
        A:=AutomorphismGroup(X);
        conv:=IsomorphismPermGroup(A);
        P:=SylowSubgroup(Image(conv),3);
        I:=Image(conv,InnerAutomorphismsAutomorphismGroup(A));
        Q:=Intersection(P,I);
        AssertInner(Size(P)=729 and Size(Q)=243);
        t:=PreImagesRepresentative(conv,First(GeneratorsOfGroup(P),g->not g in Q));
        B:=Image(GroupHomomorphismByImagesNC(I,X,List(gs,g->Image(conv,InnerAutomorphism(X,g))),gs),Q);
        AssertInner(Size(B)=243 and Image(t,B)=B and Order(t) mod 3=0);
    else
        B:=SylowSubgroup(X,3);
        AssertInner(Size(B)=81 and Size(AutomorphismGroup(X))=Size(X));
    fi;
    L:=List(gs,g->Permutation(g,F,OnTuplesSets));
    psi:=GroupHomomorphismByImagesNC(X,Group(L),gs,L);
    ind:=[1..Length(F)];
    co:=Orbits(Image(psi,B),ind); w:=Length(co); r:=[];
    AssertInner(Set(co,Length)=[Size(B)]);
    for i in [1..w] do for x in co[i] do r[x]:=i; od; od;
    if outer then
        # Point 1 is fixed by U. Construct the equivariant map from
        # there to the unique point fixed by t(U).
        AssertInner(F[1]=sig);
        tt:=GeneratorsOfGroup(Image(psi,Image(t,U)));
        pt:=Filtered(ind,i->ForAll(tt,g->i^g=i));
        AssertInner(Length(pt)=1);
        image:=[pt[1]]; st:=[1];
        L2:=List(gs,g->Image(psi,Image(t,g)));
        for i in st do
            for j in [1..Length(L)] do
                k:=i^L[j]; y:=image[i]^L2[j];
                if not IsBound(image[k]) then
                    Add(st,k); image[k]:=y;
                else
                    AssertInner(image[k]=y);
                fi;
            od;
        od;
        AssertInner(Set(image)=ind);
        s:=PermList(List(co,o->r[image[o[1]]]));
        AssertInner(Order(s)=3 and ForAll(ind,i->r[i]^s=r[image[i]]));
        tw:=PermList(Concatenation(List([1..w],i->List([1..w],j->w*(i^s-1)+j^s))));
    fi;
    D:=DoubleCosets(X,B,B); reg:=Filtered(D,c->Size(c)=Size(B)^2);
    AssertInner(Sum(D,Size)=Size(X));
    good:=0;
    total:=ListWithIdenticalEntries(w*w,0);
    peak:=ShallowCopy(total);
    for c in reg do
        z:=Image(psi,Representative(c));
        mix:=[];
        for o in co do
            mm:=ListWithIdenticalEntries(w,0);
            for i in o do j:=r[i^z]; mm[j]:=mm[j]+1; od;
            Append(mix,mm);
        od;
        if outer then
            # Unequal matrices certify distinct inner cosets under t.
            h:=Permuted(mix,tw);
            if h=mix then continue; fi;
            mm:=mix+h+Permuted(h,tw);
        else
            mm:=mix;
        fi;
        good:=good+1; total:=total+mix;
        for j in [1..w*w] do
            if mm[j]>peak[j] then peak[j]:=mm[j]; fi;
        od;
    od;
    check:=[Size(X),w,Length(D),Length(reg),good,Minimum(total),Maximum(total),
            Maximum(peak),Minimum(total-peak),Sum(total),Sum(total,i->i^2)];
    Print("Inner method ",check,"\n");
    if outer then
        AssertInner(check=[174182400,175,3376,2808,2760,2592,4032,81,2511,117369000,449915031936]);
    else
        AssertInner(check=[1451520,35,256,212,212,372,512,21,363,601020,295309056]);
    fi;
end;;
InnerTest(false);
InnerTest(true);
# A different decomposition, via one of 351 lines and its stabilizer.
B3Check:=function()
    local M,X,q,L,K,P,i,a,F,R,Y,st,g,u,j,m,freq,x,orbs,gens,act,J,frame,pt,frames,fl;
    M:=SO(7,3); q:=GF(3);
    L:=First(OrbitsDomain(M,AsList(FullRowSpace(q,7)),OnRight),o->Length(o)=702);
    L:=Set(L,v->OnLines(v,One(M)));
    X:=Action(M,L,OnLines);
    AssertInner(Length(L)=351 and Size(X)=9170703360);
    K:=Stabilizer(X,1); P:=SylowSubgroup(K,2);
    AssertInner(Size(P)=1024 and Size(K)=26127360);
    F:=List(Orbits(P,[1..351]),Set);
    Y:=Orbit(K,F,OnTuplesSets);
    AssertInner(Length(Y)=25515);
    gens:=GeneratorsOfGroup(K);
    act:=List(gens,g->Permutation(g,Y,OnTuplesSets));
    st:=GroupHomomorphismByImagesNC(K,Group(act),gens,act);
    freq:=ListWithIdenticalEntries(11,0);
    for a in Orbits(P,[1..351]) do
        i:=a[1];
        x:=RepresentativeAction(X,i,1);
        R:=Stabilizer(P,i)^x;
        AssertInner(IsSubgroup(K,R) and Length(a)*Size(R)=Size(P));
        orbs:=Orbits(Image(st,R),[1..Length(Y)]);
        for u in orbs do
            m:=Size(R)/Length(u);
            j:=Position(List([0..10],k->2^k),m);
            freq[j]:=freq[j]+1;
        od;
    od;
    AssertInner(Sum([1..11],i->freq[i]*2^(21-i))=Size(X));
    Print("Line stabilizers ",freq,"\n");
    AssertInner(freq=[6756,3142,1324,562,217,94,54,28,11,4,1]);
    J:=InvariantBilinearForm(M).matrix;
    frame:=[];
    for i in [1..7] do
        pt:=First([1..Length(L)],x->ForAll(frame,j->IsZero(L[x]*J*L[j])));
        AssertInner(pt<>fail and not pt in frame);
        Add(frame,pt);
    od;
    frames:=Orbit(X,Set(frame),OnSets);
    AssertInner(Length(frames)=28431);
    fl:=List(OrbitsDomain(P,frames,OnSets),Length);
    Print("Frames by orbit size ",List([0..10],j->Number(fl,k->k=2^j)),"\n");
end;;
B3Check();
# Realize the field involutions in the full group on projective points.
TestC29:=function()
    local M,J,z,d,om,phi,S,D,A,P,U,T,f,ordinary,outer;
    M:=Sp(4,9);
    J:=InvariantBilinearForm(M).matrix;
    z:=Z(9); d:=DiagonalMat([z,z,z^0,z^0]);
    AssertInner(d*J*TransposedMat(d)=z*J);
    om:=Orbit(M,One(M)[1],OnLines);
    phi:=ActionHomomorphism(M,om,OnLines);
    S:=Image(phi);
    D:=ClosureGroup(S,Permutation(d,om,OnLines));
    f:=PermList(List(om,v->Position(om,List(v,x->x^3))));
    A:=ClosureGroup(D,f);
    AssertInner(Size(S)=1721606400 and Size(D)=2*Size(S) and Size(A)=2*Size(D));
    P:=SylowSubgroup(A,2); U:=Intersection(P,D);
    T:=Filtered(AsList(P),x->Order(x)=2);
    ordinary:=Number(T,x->x in U);
    outer:=Length(T)-ordinary;
    AssertInner(Size(U)=512 and Size(P)=1024);
    Print("C2(9) involutions ",[ordinary,outer],"\n");
    AssertInner(ordinary=115 and outer=52);
end;;
TestC29();
Print("inner classical tests passed\n");
QUIT;
