# Independent GAP replay of both rational matrix examples. Matrix groups
# act on rows on the right here. Use the opposite 3-cycle if necessary.
Require8 := function(ok)
    if ok<>true then Error("failed noncore check"); fi;
end;;

Replay8 := function(large)
    local k,e,i,j,g,rot,inv,h,r,w,d,c,z,s,vecs,gen,diag,extra,F,R,T,
          P,D,Y,U,S,mins,three,n,nonfree,sizes,E0,reps,orbs,counts,X,M,ker;
    k:=GF(5); e:=IdentityMat(2,k);
    # Pauli generators with off-diagonal i and diagonal j.
    i:=One(k)*[[0,-1],[1,0]]; j:=One(k)*[[2,0],[0,-2]];
    rot:=(-e+i+j+i*j)/2; inv:=i-j;
    d:=x->KroneckerProduct(KroneckerProduct(x,x),x);
    gen:=x->[KroneckerProduct(x,IdentityMat(4,k)),
             KroneckerProduct(e,KroneckerProduct(x,e)),
             KroneckerProduct(IdentityMat(4,k),x)];
    c:=PermutationMat((2,3,5)(4,7,6),8,k);
    s:=PermutationMat((3,5)(4,6),8,k);
    z:=2*IdentityMat(8,k);
    Y:=Concatenation(gen(i),gen(j));
    extra:=[];
    if large then Add(Y,z); extra:=[s,d(inv)]; fi;
    F:=Group(Y);
    T:=Group(Concatenation(gen(rot),[c]));
    R:=Group(Concatenation(Y,GeneratorsOfGroup(T),extra));
    Require8(Size(T)=81 and IsSubgroup(R,T));
    Require8(IsSolvableGroup(R) and MTX.IsAbsolutelyIrreducible(GModuleByMats(GeneratorsOfGroup(R),k)));
    Require8(PCore(R,2)=F and Size(PCore(R,3))=1);
    P:=SylowSubgroup(R,2);
    D:=List(DoubleCosets(R,P,P),Size);
    Require8(Maximum(D)*Size(F)=Size(P)^2 and Sum(D)=Size(R));
    # Use GAP's double cosets and conjugates of each intersection.
    D:=DoubleCosets(R,T,T);
    S:=Union(List(D,a->AsList(ConjugacyClassSubgroups(T,Intersection(T,T^Representative(a))))));
    mins:=Filtered(S,u->not ForAny(S,v->Size(v)<Size(u) and IsSubgroup(u,v)));
    Require8(Length(S)=16 and Length(mins)=12 and ForAll(mins,u->Size(u)=3));
    E0:=IdentityMat(8,k);
    three:=Collected(List(mins,u->5^(8-RankMat(First(AsList(u),x->x<>E0)-E0))));
    Require8(three=[[1,3],[625,9]]);
    vecs:=AsList(k^8);
    orbs:=OrbitLengthsDomain(F,vecs,OnRight);
    Require8(Sum(orbs)=5^8);
    nonfree:=5^8-Number(orbs,a->a=Size(F))*Size(F);
    if large then
        Require8([Size(R),Size(F),nonfree]=[82944,256,52705]);
        orbs:=OrbitLengthsDomain(P,vecs,OnRight);
        Require8(5^8-Number(orbs,a->a=Size(P))*Size(P)=108001);
        counts:=Collected(List(Filtered(AsList(P),u->Order(u)=2),
                 v->5^(8-RankMat(v-E0))));
        Require8(counts=[[1,1],[25,4],[625,150],[15625,4]]);
        Print("full 2-Sylow nonfree 108001, involution counts ",counts,"\n");
    else
        Require8([Size(R),Size(F),nonfree]=[10368,128,25057]);
    fi;
    Print("affine order ",5^8*Size(R)," minima ",Length(mins),
      " nonfree 2 ",nonfree," lower bound ",5^8-nonfree-625,"\n");
end;;
Replay8(false);
Replay8(true);
Print("noncore examples passed\n");
QUIT;
