# Nine four-spaces in §51.0. A block is Mat_2(5). Use the 24 matrices
# of a binary tetrahedral group on each block as a small invariant set.
EdgeExample := function()
    local ck,k,e,i,j,t,q,g,elts,at,rot,build,action,
          z,x,y,h,a,u,r,f,l,p,top,orient,perm,aut,
          m,rev,flip,full,onezero,sg,sg2,ms,lines,st,mats,D,o;
    ck:=function(ok)
        if ok<>true then Error("edge example"); fi;
    end;
    k:=GF(5); e:=IdentityMat(2,k);
    i:=One(k)*[[0,-1],[1,0]]; j:=One(k)*[[2,0],[0,-2]];
    t:=(-e+i+j+i*j)/2;
    q:=Group(i,j); g:=Group(i,j,t);
    elts:=AsList(g);
    ck(Size(q)=8 and Size(g)=24 and Order(t)=3);
    ck(ForAll(elts,x->DeterminantMat(x)=One(k)));
    ck(RankMat(List(elts,Flat))=4);
    # First check the projective count on a single block.
    mats:=List([i,j],x->KroneckerProduct(x,e));
    Append(mats,List([i,j],x->KroneckerProduct(e,TransposedMat(x^-1))));
    D:=Group(mats); lines:=AsList(Subspaces(k^4,1));
    ck(Size(D)=32 and Length(lines)=156);
    st:=Collected(List(lines,x->Number(AsList(D),
                    v->BasisVectors(Basis(x))[1]*v in x)/2));
    ck(st=[[1,96],[4,60]]);
    Print("projective lines by stabilizer ",st,"\n");
    # Blocks are the directed edges in three directed triangles.
    # Use the source vertex as the index of its outgoing edge.
    rot:=(1,2,3)(4,5,6)(7,8,9);
    at:=function(b,m)
        local idx;
        idx:=Position(elts,m);
        if idx=fail then Error("edge image"); fi;
        return 24*(b-1)+idx;
    end;
    build:=fn->PermList(Concatenation(List([1..9],b->List(elts,x->fn(b,x)))));
    action:=function(vtx,h)
      return build(function(b,x)
         if b=vtx then return at(b,h*x);
         elif b^rot=vtx then return at(b,x*h^-1);
         else return at(b,x); fi;
      end);
    end;
    perm:=function(d)
      return build(function(b,x)
         if (b^rot)^d=(b^d)^rot then return at(b^d,x); fi;
         ck(((b^rot)^d)^rot=b^d);
         return at((b^rot)^d,x^-1);
      end);
    end;
    x:=List([1..9],v->action(v,i));
    y:=List([1..9],v->action(v,j));
    u:=List([1..9],v->action(v,t));
    z:=List(x,v->v^2);
    m:=perm((1,2,3)); top:=perm((1,4,7)(2,5,8)(3,6,9));
    p:=Group(Concatenation(u,[m,top]));
    f:=Group(Concatenation(x,y));
    h:=ClosureGroup(f,p);
    ck([Size(f),Size(p),Size(h)]=[2^24,3^13,2^24*3^13]);
    a:=Group(z);
    ck(PCore(h,2)=f and Size(PCore(h,3))=1);
    ck(DerivedSubgroup(f)=a and Center(f)=a and Size(a)=64);
    # The 216 points span the nine four-spaces. On a block the local
    # left and right copies span the full matrix algebra by rank four
    # above. The scalar characters at the nine blocks are distinct.
    ck(Length(Orbit(h,1))=216);
    ck(Length(Set(List([1..9],b->Stabilizer(a,at(b,e)))))=9);
    full:=Product(x); onezero:=full*x[1]^-1;
    sg:=z[4]*z[7]; sg2:=z[1]*sg;
    ms:=List([onezero*sg,full*sg,full*sg2],v->Intersection(p,p^v));
    ck(ms=[Group(u[1]),Group(m),Group(top)]);
    ck(NormalClosure(h,Group(Concatenation(List(ms,GeneratorsOfGroup))))=h);
    # Add two permutation reflections and an outer inversion.
    rev:=perm((2,3)(5,6)(8,9)); flip:=perm((4,7)(5,8)(6,9));
    orient:=i-j;
    ck(g^orient=g and q^orient=q and t^orient*t in q);
    aut:=build(function(b,x) return at(b,x^orient); end);
    l:=ClosureGroup(f,Group(rev,flip,aut));
    r:=ClosureGroup(h,l);
    ck(IsNormal(r,h) and Size(l)=8*Size(f) and Size(r)=8*Size(h));
    # One minus sign on position five breaks both reflections. The
    # image in U has odd length, excluding a simultaneous sign reversal.
    o:=Product(u)*u[5];
    ck(Intersection(l,l^o)=f);
    ck(List([onezero*sg,full*sg,full*sg2],v->Intersection(p,p^v))=ms);
    Print("nine blocks, H order ",Size(h),", extension order ",Size(r),"\n");
    Print("three 3-intersections ",List(ms,Size),", chosen 2-intersection ",
          Size(Intersection(l,l^o)),"\n");
end;;
EdgeExample();
Print("edge example passed\n");
QUIT;
