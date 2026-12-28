# Check the full linear lifts on vectors and the field automorphisms.
# GAP 4.16.1. There are no Python inputs.
SizeScreen([4096,30]);;
TestQuaternion := function(q,d)
    local ck,r,E,k,m,delta,c,b,f,i,j,h,t,e,U,T,A,G,H,
          emb,X,D,I,V,R,lin,full,free,lost,
          counts,n,a,l,L,W,F,B,hist;
    ck:=function(ok) if not ok then Error("quaternion test"); fi; end;
    E:=GF(q); r:=Characteristic(E); k:=GF(r);
    f:=DegreeOverPrimeField(E);
    m:=2^PValuation(q-1,2);
    delta:=2^d;
    c:=First(Tuples(AsList(k),2),u->u*u=-One(k));
    i:=[[0,-1],[1,0]]*One(E);
    j:=[[c[1],c[2]],[c[2],-c[1]]]*One(E);
    b:=First(AsList(Units(k)),x->(2*x^2)^m=One(E));
    h:=b*(i-j);
    e:=IdentityMat(2,E);
    t:=(i+j+i*j-e)/2;
    ck(Order(t)=3 and IsQuaternionGroup(Group(i,j)) and
       IsNormal(Group(i,j,h,t),Group(i,j)) and h^2=-2*b*b*e);
    I:=IdentityMat(delta,E);
    U:=Z(q)^((q-1)/m)*I;
    if d=1 then
        B:=Basis(E);
        V:=AsList(E^2);
        W:=Concatenation(List(I,v->List(BasisVectors(B),x->x*v)));
        emb:=v->Concatenation(List(v,x->Coefficients(B,x)));
        A:=List([i,j,h,U],g->List(W,v->emb(v*g)));
        F:=List(W,v->emb(List(v,x->x^r)));
        G:=Group(A);
        H:=Group(Concatenation(A,[F]));
        ck(Size(G)=8*m and Size(H)=8*m*f and IsNormal(H,G));
        L:=List(V,emb);
        lin:=Filtered(OrbitsDomain(G,L,OnRight),a->Length(a)>1);
        full:=Filtered(OrbitsDomain(H,L,OnRight),a->Length(a)>1);
        free:=Filtered(full,a->Length(a)=Size(H));
        if q=25 then
            ck(Length(free)=2);
            free:=Concatenation(List(free,a->OrbitsDomain(G,a,OnRight)));
            ck(Length(free)=4 and ForAll(free,a->Length(a)=64 and
                          not a[1]*F in a));
        else
            ck(Length(free)=3);
        fi;
        # Two eigenlines of t together with the origin.
        lost:=Set(Filtered(V,x->RankMat([x,x*t])<2),emb);
        ck(Length(lost)=2*q-1);
        counts:=[];
        for a in free do
            R:=Set(a);
            Add(counts,Length(R)-Maximum(List(L,u->Number(lost,x->x-u in R))));
        od;
        Sort(counts);
        ck(Minimum(counts)>=9 and (q=7 or Minimum(counts)>9));
        Print("plane ",[q,Collected(List(lin,Length)),
                     Collected(List(full,Length)),counts],"\n");
        return;
    fi;
    ck(f=1);
    X:=[];
    D:=[];
    for n in [1..d] do
        emb:=g->KroneckerProduct(KroneckerProduct(IdentityMat(2^(n-1),E),g),
                                            IdentityMat(2^(d-n),E));
        Append(X,List([i,j],emb));
        Add(D,emb(h));
    od;
    T:=I{Concatenation([1..delta/4],[delta/2+1..3*delta/4],
                       [delta/4+1..delta/2],[3*delta/4+1..delta])};
    G:=Group(Concatenation(X,D,[U,T]));
    ck(Size(G)=m*2*8^d);
    V:=AsList(E^delta);
    # Count all nonzero orbits, with only the scalar 2-part in G.
    # No projective coordinates have been chosen in this enumeration.
    full:=Filtered(OrbitsDomain(G,V,OnRight),a->Length(a)>1);
    hist:=Collected(List(full,Length));
    ck(ForAll(hist,a->a[1] mod m=0 and (q-1)/m in DivisorsInt(a[2])));
    l:=List(hist,a->[a[1]/m,a[2]*m/(q-1)]);
    ck(Sum(l,a->a[1]*a[2])=(q^delta-1)/(q-1));
    if q=5 and d=3 then ck(Last(l)=[1024,52]); fi;
    if q>7 then
        ck(Last(l)=[128,[4,8,20,34,64][Position([11,13,17,19,23],q)]]);
    fi;
    Print("tensor ",[q,d,l],"\n");
end;;
for q in [7,13,25,49] do TestQuaternion(q,1); od;
for q in [5,7,11,13,17,19,23] do TestQuaternion(q,2); od;
TestQuaternion(5,3);
Print("quaternion checks passed\n");
QUIT;
