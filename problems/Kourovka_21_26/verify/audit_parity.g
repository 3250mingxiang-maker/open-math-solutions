# Independent small sign calculations. Only use GAP finite groups and fields.
SizeScreen([4096,20]);;
Reset(GlobalMersenneTwister,2126);;
Reset(GlobalRandomSource,2126);;
checkParity:=function(q)
  if q<>true then Error("parity tests"); fi;
end;;

AuditLists:=function()
  local S,A,H,U,P,s,Y,B,cell,cols,l,r,a,b,z,u,v,h,w,ct,words,rec0,
        three,five,part,n,i,k,j,table,pair,cells,out;
  S:=SymmetricGroup(5); A:=AlternatingGroup(5);
  H:=Stabilizer(S,5); s:=(1,2); P:=Group((1,2)(3,4),(1,3)(2,4),s);
  U:=Intersection(P,A);
  Y:=DoubleCosets(A,U,U);
  B:=Filtered(Y,c->Size(c)=16);
  checkParity(Length(Y)=6 and Length(B)=3);
  cell:=List(B,AsSSortedList);
  SortBy(cell,c->-Length(Intersection(c,OnSets(c,s))));
  checkParity(OnSets(cell[1],s)=cell[1] and OnSets(cell[2],s)=cell[3]);
  cells:=Concatenation([AsSSortedList(U),Difference(AsSSortedList(Intersection(H,A)),
                            AsSSortedList(U))],cell);
  cells:=List(cells,c->[c,Set(c,x->s*x)]);
  checkParity(List(cells,x->Length(x[1]))=[4,8,16,16,16]);
  part:=function(p)
    local sub,res,a,b,colors,x;
    sub:=AsList(ConjugacyClassSubgroups(S,SylowSubgroup(S,p)));
    res:=[];
    for a in sub do for b in sub do
      colors:=Filtered(DoubleCosets(S,a,b),c->Size(c)=p^2);
      checkParity(Length(colors)=(120-Size(Normalizer(S,a)))/p^2);
      Add(res,[IsSubgroup(H,a) and IsSubgroup(H,b),List(colors,AsSSortedList)]);
    od;od;
    return res;
  end;
  three:=part(3);five:=part(5);table:=[];
  checkParity([Length(three),Length(five)]=[100,36]);
  for a in three do for b in five do
    w:=Intersection(Union(a[2]),Union(b[2]));
    cols:=function(X)
      local Z;
      Z:=Intersection(X,w);
      return [Length(Z),Filtered(a[2],t->not IsEmpty(Intersection(Z,t))),
                   Filtered(b[2],t->not IsEmpty(Intersection(Z,t)))];
    end;
    out:=List(cells,X->List(X,cols));
    for j in [1,2] do
      for i in [3..5] do
        z:=out[i][j];
        checkParity(z[1]>=8 and Length(z[2])>=4 and Length(z[3])=2);
      od;
      z:=out[2][j];checkParity(z[1]>=2 and Length(z[3])=2);
      if a[1] then checkParity(Length(z[2])=1 and Length(out[1][j][2])=1);
      else checkParity(Length(z[2])>=2); fi;
    od;
    h:=Minimum(List([1,2],j->Length(Intersection(out[4][j][2],out[5][j][2]))));
    u:=out[1][1];v:=out[1][2];
    checkParity(h>=2 and Maximum(u[1],v[1])>=2);
    checkParity(ForAll([2,3],i->Length(Union(u[i],v[i]))>=2));
    if not a[1] then checkParity(Maximum(Length(u[2]),Length(v[2]))>=2); fi;
    Add(table,[Position([false,true],a[1])-1,h,Maximum(Length(u[2]),Length(v[2])),
                              Maximum(Length(u[3]),Length(v[3]))]);
  od;od;
  Print("Lists ",List(Collected(table),v->Concatenation(v[1],[v[2]])),"\n");
end;;

AuditRanks:=function()
  local r,F,G,P,X,pts,trips,z,k,T,Y,t,span,pass,d,c,i,j,v,g,
        total,rows,n,N,table,m,copy;
  F:=GF(2);table:=[];
  for r in [1..3] do
    G:=GL(r,F);P:=SylowSubgroup(G,2);
    pts:=Filtered(AsList(F^r),v->not IsZero(v));
    X:=Action(P,pts,OnRight);
    checkParity(Size(X)=2^(r*(r-1)/2));
    for z in [r+1..7] do
      total:=0;n:=0;rows:=[];
      for t in UnorderedTuples([1..Length(pts)],z) do
        total:=total+1;
        if RankMat(pts{t})<>r then continue; fi;
        n:=n+1;pass:=true;
        for i in Set(t) do
          copy:=ShallowCopy(t);Remove(copy,Position(copy,i));
          if RankMat(pts{copy})<r then continue;fi;
          if not ForAny(AsList(X),g->i^g<>i and SortedList(OnTuples(copy,g))=copy) then
            pass:=false;break;
          fi;
        od;
        if pass then Add(rows,Maximum(List(Collected(t),v->v[2])));fi;
      od;
      checkParity(z-r<=3 or Length(rows)=0);
      Add(table,[r,z,total,n,Length(rows),Collected(rows)]);
    od;
  od;
  Print("Ranks ",table,"\n");
end;;

AuditLists();
AuditRanks();
Print("parity checks passed\n");
QUIT;
