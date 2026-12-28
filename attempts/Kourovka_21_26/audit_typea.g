# Exact exceptional tests for PSL and PSU. No certificate data are imported.
SizeScreen([4096,30]);;
Reset(GlobalMersenneTwister,2126);;
Reset(GlobalRandomSource,2126);;
TypeACheck:=function(ok)
    if ok<>true then Error("type A local test"); fi;
end;;

Frames6:=function()
  local G,U,F,z,o,I,J,i,v,hom,H,g,D,P,B,pts,clique,X,Y,Q,orbs,m0,good,L,rows,x,h,labels,k,a,gi,toact,p,N,prev,step,queue,u,y,vals,norms,weights,hs,check;
  check:=function(ok) if ok<>true then Error("unitary six");fi;end;
  G:=GU(6,2);F:=GF(4);z:=Z(4);o:=One(F);
  I:=IdentityMat(6,F); J:=InvariantSesquilinearForm(G).matrix;
  B:=List([1..6],j->I[j]+z*I[7-j]);
  check(B*J*TransposedMat(List(B,row->List(row,x->x^2)))=I);
  D:=DiagonalMat([z,o,o,o,o,o]);
  H:=Group(List([D,PermutationMat((1,2),6,F),PermutationMat((1,2,3,4,5,6),6,F)],g->B^-1*g*B));
  if not IsSubgroup(G,H) then Error("membership");fi;
  P:=SylowSubgroup(G,2);
  check(Size(H)=3^6*Factorial(6) and Size(P)=32768 and Size(G)=82771476480);
  pts:=Orbit(G,B[1],OnLines);
  clique:=Set(B,v->Position(pts,OnLines(v,I)));
  hom:=ActionHomomorphism(G,pts,OnLines);
  X:=Image(hom); Y:=Image(hom,H); Q:=Image(hom,P);
  check([Size(X),Size(Y),Size(Q),Length(pts)]=[27590492160,174960,32768,672]);
  if not ForAll(GeneratorsOfGroup(Y),g->OnSets(clique,g)=clique) then Error("frame");fi;
  norms:=[];
  for p in [5,7,11] do
    N:=Normalizer(X,SylowSubgroup(X,p));
    Add(norms,Size(N));
  od;
  orbs:=Orbit(X,clique,OnSets);
  check(norms=[360,126,165] and Length(orbs)=157696);
  toact:=grp->Group(List(GeneratorsOfGroup(grp),g->Permutation(g,orbs,OnSets)));
  H:=toact(Y); U:=toact(Q);
  m0:=Position(orbs,clique);
  L:=[1..Length(orbs)];
  rows:=Orbits(H,L);
  hs:=SortedList(List(rows,Length));
  good:=Concatenation(Filtered(rows,r->Length(r) mod 2187=0));
  check(Length(good)=65610);
  D:=Orbits(U,L);
  check(Length(D)=46);
  X:=GeneratorsOfGroup(toact(X));
  # Schreier tree rooted at the reference frame.
  prev:=[];step:=[];prev[m0]:=m0;queue:=[m0];
  for x in queue do
    for g in X do
      y:=x^g;
      if not IsBound(prev[y]) then
        Add(queue,y);prev[y]:=x;step[y]:=g;
      fi;
    od;
  od;
  check(Length(queue)=Length(L));
  labels:=[];
  for i in [1..Length(D)] do for k in D[i] do labels[k]:=i;od;od;
  weights:=[]; vals:=[];
  for i in [1..Length(D)] do
    y:=D[i][1]; gi:=();
    while y<>m0 do gi:=step[y]*gi;y:=prev[y];od;
    check(m0^gi=D[i][1]);
    rows:=List(D,h->0);
    for k in good do a:=labels[k^gi];rows[a]:=rows[a]+1;od;
    check(Sum(rows)=Length(good));
    Add(weights,rows);
    Append(vals,List([1..Length(D)],k->32768*rows[k]/Length(D[k])));
  od;
  check(ForAll([1..46],i->ForAll([1..46],k->weights[i][k]*Length(D[i])=weights[k][i]*Length(D[k]))));
  check(ForAll(vals,IsInt) and Minimum(vals)>=8064);
  Print("Unitary frames ",[hs,Collected(List(D,Length)),Minimum(vals),Maximum(vals),Sum(vals),Sum(vals,x->x^2)],"\n");
end;;

# For one-sided tests enumerate all mixed double cosets at 3. A left
# normalizer and right unipotent orbit suffice on each translating factor.
OneSide:=function(S,H,expected)
   local U,D,P,orbs,V,d,g,h,y,tbl,C,j,i,n,c,mx,cos,rows,X,record;
   U:=SylowSubgroup(S,2); P:=SylowSubgroup(H,3);
   TypeACheck(IsSubgroup(H,S) and IsNormal(H,S) and IsSimpleGroup(S));
   orbs:=DoubleCosets(H,Normalizer(H,P),U);
   TypeACheck(Sum(orbs,Size)=Size(H));
   # Preindex elements of H by their double cosets.
   D:=DoubleCosets(H,P,P);
   tbl:=NewDictionary(One(H),true);
   for j in [1..Length(D)] do
     c:=D[j]; i:=0;
     if Size(c)=Size(P)^2 then i:=j; fi;
     for y in AsList(c) do AddDictionary(tbl,y,i); od;
   od;
   TypeACheck(Sum(D,Size)=Size(H));
   V:=List(orbs,Representative);
   rows:=[];
   for g in V do
     for h in V do
       X:=List(AsList(U),u->LookupDictionary(tbl,g*u*h^-1));
       C:=Collected(Filtered(X,i->i<>0));
       n:=Number(X,i->i<>0);
       if n=0 then Add(rows,[0,0,0,0]);continue;fi;
       mx:=Maximum(List(C,x->x[2]));
       Add(rows,[n,n-mx,Length(C),mx]);
     od;
   od;
   record:=Concatenation([Size(S),Size(H),Size(U),Size(P),Length(V)],
            List([1..3],i->Minimum(List(rows,r->r[i]))),
            [Maximum(List(rows,r->r[4]))]);
   TypeACheck(record=expected and Length(rows)=Length(V)^2);
   Print("One side ",record,"\n");
end;;


# Work on the cosets of a Sylow, distinguishing the four regular 3-cells.
Colors:=function(G,prime)
  local A,H,S,Q,P,U,N,f,a,orbs,rep,X,Y,Z,lst,n,dubs,total,sz,rank,d,
        free,labels,id,rows,z,i,j,r,h,g,X0,R0,M,W,val,vals,mult,v,ans,loc,lifts,t;
  f:=AutomorphismGroup(G);
  a:=IsomorphismPermGroup(f);
  S:=Image(a,InnerAutomorphismsAutomorphismGroup(f)); A:=Image(a);
  P:=SylowSubgroup(A,2); U:=Intersection(P,S);
  Q:=SylowSubgroup(S,prime);
  H:=ClosureGroup(S,P);
  N:=Normalizer(S,Q);
  sz:=Size(S);
  TypeACheck(IsNormal(A,S) and Size(G)=sz and IsSimpleGroup(G) and IsSubgroup(H,S));
  f:=ActionHomomorphism(S,RightCosets(S,Q),OnRight);
  X:=Image(f); Y:=Image(f,Q); Z:=Image(f,U);
  id:=1;
  if Size(Stabilizer(X,id))<>Size(Q) or not ForAll(GeneratorsOfGroup(Y),y->id^y=id) then Error("start");fi;
  n:=Index(S,Q);
  free:=Filtered(Orbits(Y,[1..n]),o->Length(o)=Size(Q));
  labels:=List([1..n],x->0);
  for i in [1..Length(free)] do
    for j in free[i] do labels[j]:=i;od;
  od;
  orbs:=Orbits(Z,[1..n]);
  rep:=List(DoubleCosets(S,N,U),c->Image(f,Representative(c)));
  TypeACheck(Size(Y)=Size(Q) and Size(X)=sz and Size(Z)=Size(U));
  TypeACheck(Length(free)=4 or (prime=13 and Length(free)=33));
  # Average counts over the right U-factor. Each U-orbit on Q\S contributes
  # with uniform multiplicity.
  lst:=List([0..Length(free)],x->0);
  M:=List(orbs,o->List(rep,h->ShallowCopy(lst)));
  rank:=[];
  for i in [1..Length(orbs)] do
    mult:=Size(Z)/Length(orbs[i]);
    for v in orbs[i] do rank[v]:=i;od;
    for j in [1..Length(rep)] do
      h:=rep[j]^-1;
      for v in orbs[i] do
        r:=labels[v^h]+1; M[i][j][r]:=M[i][j][r]+mult;
      od;
    od;
  od;
  dubs:=Filtered(DoubleCosets(H,P,P),d->Size(d)=Size(P)^2);
  W:=0; vals:=[];total:=List([1..Length(rep)^2],i->0);
  for d in dubs do
    z:=Representative(d);
    if not z in S then z:=z*First(AsList(P),p->z*p in S); fi;
    TypeACheck(z in S and z in d and Size(Intersection(P,P^z))=1);
    # For L3(3) use both inner cells in a full regular 2-cell.
    lifts:=[One(H)];
    if sz=5616 then lifts:=List(RightCosets(P,U),Representative);fi;
    ans:=List(total,i->0);
    for t in lifts do
    g:=Image(f,z^t);
    rows:=[];
    for a in rep do
      i:=rank[id^a];
      mult:=Size(Z)/Length(orbs[i]);
      X0:=Collected(List(orbs[i],v->rank[v^g]));
      for j in [1..Length(rep)] do
        R0:=Sum(X0,b->M[b[1]][j]*b[2])*mult;
        if Sum(R0)<>Size(U)^2 then Error("weight");fi;
        Remove(R0,1);
        Add(rows,[Sum(R0),Sum(R0)-Maximum(R0),Maximum(R0)]);
      od;
    od;
    val:=[Minimum(List(rows,x->x[1])),Minimum(List(rows,x->x[2])),Maximum(List(rows,x->x[3]))];
    Add(vals,val);
    loc:=List(rows,t->Minimum(1,QuoInt(t[2],40)));
    ans:=List([1..Length(ans)],i->Maximum(ans[i],loc[i]));
    od;
    total:=total+ans;
    W:=W+1;
  od;
  if sz=5616 then
    TypeACheck(W=7);
    if prime=3 then TypeACheck(Minimum(total)>=3);
    else TypeACheck(ForAll(vals,t->t[1]>=250 and t[3]<=21));fi;
  elif sz=6065280 then
    TypeACheck(W=46 and Number(vals,t->t[1]>=4608 and t[2]>=3456)>=3);
  else
    TypeACheck(sz=3265920 and W=8 and Number(vals,t->t[1]>=8000 and t[2]>=6000)>=3);
  fi;
  if sz>10000 then
    Print("Flag inventory ",Collected(vals),"\n");
    vals:=Filtered(vals,t->(sz=6065280 and t[1]>=4608 and t[2]>=3456) or
                           (sz=3265920 and t[1]>=8000 and t[2]>=6000));
    W:=3;
  fi;
  Print("Flags ",[sz,prime,Length(free),Length(orbs),Length(rep),W,Minimum(total),
     Minimum(List(vals,t->t[1])),Minimum(List(vals,t->t[2])),Maximum(List(vals,t->t[3]))],"\n");
end;;

UnitaryFive:=function()
   local S,P,D,stats;
   S:=PSU(5,2);P:=SylowSubgroup(S,3);
   D:=List(DoubleCosets(S,P,P),Size);
   stats:=Collected(D);
   TypeACheck(Sum(D)=Size(S) and Size(P)=243 and Number(D,d->d=Size(P)^2)=192);
   Print("Unitary five ",stats,"\n");
end;;
OneSide(PSU(3,3),PSU(3,3),[6048,6048,32,27,3,24,21,6,9]);
OneSide(PSU(4,2),PSU(4,2),[25920,25920,64,81,5,18,9,2,21]);
OneSide(PSL(3,4),PGL(3,4),[20160,60480,64,27,31,48,39,6,9]);
UnitaryFive();
Frames6();
Colors(PSL(3,3),3);
Colors(PSL(3,3),13);
Colors(PSL(4,3),3);
Colors(PSU(4,3),3);
Print("typea checks passed\n");
QUIT;
