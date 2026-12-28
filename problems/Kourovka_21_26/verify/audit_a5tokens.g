# Independent check using conjugacy classes of subgroups and double cosets.
SizeScreen([4096,30]);;
CheckTokens:=function()
    local ck,A,S,U,V,W,m3,m5,all,h,g,i,y,B,orbs,stabs,kinds,ps,co,rows,
          D,images,blocked,counts,l,r,pr,ok,n,b,X,proj,p,z,pair,x,act,first;
    ck:=function(check) if check<>true then Error("A5 parity"); fi; end;
    act:=function(t,h) return OnTuples(t,h); end;
    A:=AlternatingGroup(5); S:=SymmetricGroup(4);
    U:=Group((1,2)(3,4),(1,3)(2,4));
    V:=Group((1,2,5)); W:=Group((5,1,3,4,2));
    m3:=AsList(ConjugacyClassSubgroups(A,V));
    m5:=AsList(ConjugacyClassSubgroups(A,W));
    all:=Cartesian(m3,m5);
    ck(Length(all)=60 and Size(Normalizer(S,U))=24);
    # Identify all orbits via transport and test transporter parity.
    stabs:=List(all,x->Stabilizer(U,x,act));
    kinds:=List([1..60],function(i)
        if IsSubgroup(S,all[i][1]) then return 2; fi;
        return Size(stabs[i])-1;
    end);
    ck(Set(kinds)=[0,1,2] and kinds[Position(all,[V,W])]=1);
    ps:=[]; orbs:=[];
    for i in [0..2] do
        B:=Filtered([1..60],z->kinds[z]=i);
        first:=all[B[1]];
        ck(Set(Orbit(S,first,act),row->Position(all,row))=B);
        ck(IsSubgroup(A,Stabilizer(S,first,act)));
        for x in B do
            ps[x]:=SignPerm(RepresentativeAction(S,first,all[x],act));
        od;
        Add(orbs,[Length(B),Number(ps{B},z->z=-1)]);
    od;
    Print("Orbits ",orbs,"\n");
    co:=List(RightCosets(S,U),AsSSortedList);
    ck(Length(co)=6);
    images:=List(all,y->List(co,h->List(h,g->act(y,g))));
    proj:=function(i)
        local L;
        L:=[m3,m5][i];
        return List(L,x->List(L,y->List(DoubleCosets(A,x,y),d->Intersection(AsSSortedList(d),AsSSortedList(U)))));
    end;
    D:=[proj(1),proj(2)];
    rows:=[];
    blocked:=[0,0]; counts:=[0,0,0,0,0];
    for l in [1..60] do
        for r in [1..60] do
            b:=0;
            for i in [1..6] do
                g:=co[i][1];
                ok:=Filtered([1..4],z->ForAll([1,2],p->images[r][i][z][p]<>all[l][p]));
                n:=Length(ok);
                ck((n=0)=(kinds[l]=1 and kinds[r]=1 and ps[l]*ps[r]*SignPerm(g)=-1
                         and stabs[r]^g=stabs[l]));
                counts[1+n]:=counts[1+n]+1;
                if n=0 then b:=b+1; fi;
                if () in co[i] and (ps[l]=ps[r])=(kinds[r]<>0) then
                    ck(n>=2);
                    X:=co[i]{ok};
                    pr:=[kinds[l],kinds[r],n];
                    for p in [1,2] do
                        y:=[m3,m5][p];
                        pair:=D[p][Position(y,all[r][p])][Position(y,all[l][p])];
                        Add(pr,Number(pair,z->not IsEmpty(Intersection(z,X))));
                    od;
                    Add(rows,pr);
                fi;
            od;
            ck(b<=1 and (b=1)=(kinds[l]=1 and kinds[r]=1));
            blocked[1+b]:=blocked[1+b]+1;
        od;
    od;
    ck(Sum(counts)=21600 and Length(rows)=1800);
    Print("All counts ",counts,"\nBlocked ",blocked,"\nProfiles ",
          List(Collected(rows),x->Concatenation(x[1],[x[2]])),"\n");
end;;
CheckTokens();
Print("a5tokens checks passed\n");
QUIT;
