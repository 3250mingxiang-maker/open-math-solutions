# Direct replay in the 24-dimensional F5 representation. Switch to the
# faithful action on the nonzero vectors of the twelve planes for cosets.
LinkedCheck := function()
    local ck,y,u,v,e,z,c,s,a,b,i,j,k,p,g,h,t,m,two,three,o,ep,xx,r,
          aa,bb,rho,hits,ht,cell,proj,cores,small,q,vec;
    ck:=function(ok)
        if ok<>true then Error("linked matrix or coset test"); fi;
    end;
    y:=WreathProduct(AlternatingGroup(4),Group((1,2,3)));
    ck(Size(y)=5184 and Size(Centralizer(SymmetricGroup(12),y))=1);
    k:=GF(5); e:=IdentityMat(24,k); z:=IdentityMat(2,k);
    c:=One(k)*[[0,1],[-1,-1]]; s:=One(k)*[[1,0],[-1,-1]];
    a:=c+3*z;
    ck(Order(c)=3 and Order(s)=2 and Order(a)=8 and c^s=c^-1 and a^s=a^5);
    p:=[];
    for i in [0..2] do
        for j in [1..3] do
            t:=List(e,ShallowCopy);
            u:=[8*i+2*j-1,8*i+2*j]; v:=[8*i+7,8*i+8];
            t{u}{u}:=c; t{v}{v}:=c^-1;
            Add(p,t);
        od;
    od;
    g:=List(GeneratorsOfGroup(y),x->KroneckerProduct(PermutationMat(x,12,k),z));
    h:=Group(Concatenation(g,p));
    m:=GModuleByMats(GeneratorsOfGroup(h),k);
    ck(MTX.IsIrreducible(m) and not MTX.IsAbsolutelyIrreducible(m));
    b:=x->KroneckerProduct(IdentityMat(12,k),x);
    r:=Group(Concatenation(g,p,[b(s),b(a)]));
    ck(MTX.IsAbsolutelyIrreducible(GModuleByMats(GeneratorsOfGroup(r),k)));
    o:=Orbit(r,e[1],OnRight);
    ck(Length(o)=288 and IsSubset(o,e));
    ep:=ActionHomomorphism(r,o,OnRight);
    xx:=Image(ep);
    ck(Size(xx)=1632586752 and Size(xx)=Size(r));
    ck(5^24*Size(xx)=97309753417968750000000000);
    cores:=[PCore(xx,2),PCore(xx,3)];
    ck(List(cores,Size)=[8,19683] and IsElementaryAbelian(cores[2]));
    ck(cores[1]=Group([Image(ep,b(a))]) and cores[2]=Image(ep,Group(p)));
    two:=SylowSubgroup(xx,2);
    three:=SylowSubgroup(xx,3);
    ck(Size(two)=1024 and Size(three)=1594323);
    # Any Sylow 2 action modulo the common scalars is abelian.
    ck(IsSubgroup(cores[1],DerivedSubgroup(two)));
    ck(Intersection(two,two^Image(ep,Product(p)))=cores[1]);
    cell:=DoubleCosets(xx,three,three);
    ht:=Collected(List(cell,Size));
    ck(ht=[[1594323,16],[14348907,16],[43046721,32]] and Sum(cell,Size)=Size(xx));
    # Project the Sylow onto Y using the block system of the 288 points.
    vec:=List(o,w->QuoInt(PositionProperty(w,x->x<>Zero(k))-1,2)+1);
    aa:=List([1..12],i->Set(Positions(vec,i)));
    rho:=ActionHomomorphism(xx,aa,OnSets);
    ck(Image(rho)=y);
    hits:=List(cell,d->Intersection(three,three^Representative(d)));
    ck(ForAll([1..Length(cell)],i->Size(hits[i])*Size(cell[i])=Size(three)^2));
    bb:=Union(List(hits,d->AsList(ConjugacyClassSubgroups(Image(rho,three),Image(rho,d)))));
    small:=Filtered(bb,l->not ForAny(bb,w->Size(w)<Size(l) and IsSubgroup(l,w)));
    ck(Length(bb)=16 and Length(small)=12 and ForAll(small,w->Size(w)=3));
    proj:=Collected(List(small,NrMovedPoints));
    ck(proj=[[3,3],[12,9]]);
    q:=Group(Flat(List(small,GeneratorsOfGroup)));
    ck(Size(NormalClosure(y,q))=5184);
    Print("degree 24, rank 9, group ",Size(xx),", cores ",List(cores,Size),"\n");
    Print("3-double cosets ",ht,", minimal image supports ",proj,"\n");
end;;
LinkedCheck();
Print("rank-nine example passed\n");
QUIT;
