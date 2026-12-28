# Independent finite replay for the alternating group argument of §38.
# GAP acts on the right. No input is read from the other programs.
TestAlternating := function(b)
    if b<>true then Error("alternating group check failed"); fi;
end;;

FreeCells := function(n,k)
    local S,D,c,h;
    S:=SymmetricGroup(n);
    D:=SylowSubgroup(S,2);
    c:=DoubleCosets(S,D,D);
    h:=Collected(List(c,z->Size(D)^2/Size(z)));
    TestAlternating(h[1]=[1,k] and Sum(c,Size)=Size(S));
    Print("S",n," 2-cell spectrum ",h,"\n");
end;;

HalfLists := function(n,want)
    local A,U,V,N,rep,pts,op,P,x0,seen,j,r,x,y,z,labels,g,h,o,lens,
          c,d,k,w,bad,largest,total,self,t,p,cyclic,points,parity,orbs;
    A:=AlternatingGroup(n);
    U:=SylowSubgroup(A,2);
    TestAlternating(Size(U)=64);
    V:=SylowSubgroup(A,3);
    N:=Normalizer(A,V);
    rep:=List(DoubleCosets(A,N,U),Representative);
    # Each regular double coset is an orbit of length |V| on right cosets.
    pts:=RightCosets(A,V);
    op:=ActionHomomorphism(A,pts,OnRight);
    P:=Image(op,V);
    TestAlternating(Size(P)=Size(V));
    x0:=Position(pts,RightCoset(V,One(A)));
    orbs:=Orbits(P,[1..Length(pts)]);
    labels:=ListWithIdenticalEntries(Length(pts),0);
    for j in [1..Length(orbs)] do
        r:=orbs[j];
        if Length(r)=Size(V) then
            for x in r do labels[x]:=j; od;
        fi;
    od;
    TestAlternating(0 in labels);
    bad:=0; largest:=0; total:=0;
    points:=List(AsList(U),g->Image(op,g));
    for g in rep do
        x:=x0^Image(op,g);
        for h in rep do
            y:=Image(op,h^-1);
            c:=List(points,t->labels[(x^t)^y]);
            d:=Number(c,i->i=0);
            k:=Maximum(Concatenation([0],List(Collected(Filtered(c,i->i>0)),t->t[2])));
            bad:=Maximum(bad,d); largest:=Maximum(largest,k); total:=Maximum(total,d+k);
        od;
    od;
    cyclic:=[];
    for p in [5,7] do
        V:=SylowSubgroup(A,p);
        N:=Normalizer(A,V);
        rep:=List(DoubleCosets(A,N,U),Representative);
        self:=Maximum(List(rep,g->Size(Intersection(U,N^g))));
        Add(cyclic,self);
    od;
    w:=Concatenation([bad,largest,total],cyclic);
    TestAlternating(w=want and total+Sum(cyclic)<64 and bad+Sum(cyclic)+7<64);
    Print("A",n," worst counts ",w," orbit spectrum ",Collected(List(orbs,Length)),"\n");
end;;

FreeCells(7,11);
FreeCells(9,11);
FreeCells(10,22);
FreeCells(12,197);
HalfLists(8,[28,9,37,4,1]);
HalfLists(9,[34,12,37,16,2]);
Print("alternating checks passed\n");
QUIT;
