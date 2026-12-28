Reset(GlobalMersenneTwister,212699);;
Reset(GlobalRandomSource,212699);;
SizeScreen([65536,30]);;
AuxCheck:=function(t)
    if t<>true then Error("auxiliary action");fi;
end;;

# An odd cover on eleven points. The quotient on the first eight is
# itself an extension of the permutations on points 6,7,8 by A5.
AuxAction:=function()
 local S,A,P,D,G,T,B,L,W,X,Z,pi,f,u,classes,q,s,ac,az,Y,v,pts,
       dd,stinfo,rep,g,r,t,h,z,c,il,ci,pfix,fixed,fibers,m,delta,dz;
 S:=SymmetricGroup(5);
 A:=AlternatingGroup(5);
 P:=Group((1,2),(1,2)(3,4),(1,3)(2,4));
 D:=Intersection(A,P);
 s:=(1,2)(6,7)(9,10);
 T:=ClosureGroup(D,s);
 B:=ClosureGroup(ClosureGroup(ClosureGroup(A,s),(6,7,8)),(9,10,11));
 pi:=ActionHomomorphism(B,[1..8],OnPoints);
 G:=Image(pi); L:=Image(pi,T);
 f:=ActionHomomorphism(G,[6,7,8],OnPoints);
 W:=Normalizer(B,D);
 AuxCheck([Size(B),Size(G),Size(Image(f)),Size(D),Size(W)]=[1080,360,6,4,216]);
 AuxCheck(IsSubgroup(W,T) and Image(pi,D)=D and Image(f,Image(pi,W))=Image(f));
 AuxCheck(IsOddInt(Index(Intersection(W,PreImage(pi,Kernel(f))),D)));
 classes:=[];
 for c in ConjugacyClassesSubgroups(A) do
    h:=Representative(c);
    if Size(h)<60 then
       m:=Normalizer(A,h);
       q:=FactorGroup(m,h);
       delta:=Index(A,m)*Index(q,SylowSubgroup(q,2));
       Append(classes,List([1..Size(c)],i->[Size(h),Size(m),delta]));
    fi;
 od;
 Print("Groups ",Collected(classes),"\n");
 X:=List(RightCosets(A,D),AsSSortedList);
 Y:=List(RightCosets(S,P),AsSSortedList);
 pts:=Cartesian(Y,[9,10,11]);
 Z:=Cartesian(X,pts);
 # Work with right cosets and right actions throughout.
 ac:=function(pt,g)
   local a;
   a:=RestrictedPerm(g,[1..5]);
   return [Set(pt[1],x->x*a),pt[2]^g];
 end;
 az:=function(zz,g)
   local a;
   a:=RestrictedPerm(g,[1..5]);
   return [Set(zz[1],x->x^a),ac(zz[2],g)];
 end;
 stinfo:=[];
 fixed:=[];
 for z in Z do
    dz:=AsSet(Orbit(D,z,az));
    dd:=Size(Stabilizer(D,z,az));
    t:=Stabilizer(T,z,az);
    q:=Number(AsList(T),a->az(z,a) in dz)/Size(D);
    AuxCheck(Size(t)=dd*q and q=Size(Image(f,Image(pi,t))));
    v:=Size(Stabilizer(W,z,az));
    rep:=Size(W)/v;
    AuxCheck(Length(dz)*dd=4 and Index(W,D)=54);
    Add(stinfo,[rep,Length(dz),dd,q,v/dd]);
    Add(fixed,[dd,q]);
 od;
 AuxCheck(Length(stinfo)=675);
 Print("Orbits ",Collected(stinfo),"\n");
 pfix:=List(pts,p->Image(pi,Stabilizer(T,p,ac)));
 fibers:=[];
 for g in G do
    u:=RestrictedPerm(g,[1..5]);
    if SignPerm(u)=-1 then u:=(1,2)*u;fi;
    AuxCheck(u in A);
    h:=g*u^-1;
    q:=Image(f,L);
    m:=Size(Intersection(q,q^Image(f,g)));
    il:=Intersection(L,L^g);
    AuxCheck(Intersection(L,L^h)=PreImage(RestrictedMapping(f,L),Intersection(q,q^Image(f,g))));
    r:=AsSSortedList(RightCoset(D,u));
    for c in [1..Length(pts)] do
       stinfo:=fixed[Position(Z,[r,pts[c]])];
       ci:=Filtered(AsList(il),x->x in pfix[c]);
       AuxCheck(Length(ci)=stinfo[1]*Minimum(stinfo[2],m));
       AuxCheck(Number(ci,x->x in D)=stinfo[1]);
       Add(fibers,[m,stinfo[1],stinfo[2],Length(ci)]);
    od;
 od;
 AuxCheck(Length(fibers)=16200);
 Print("Fibers ",Collected(fibers),"\n");
end;;

# GAP applies permutations from the right, so x^-1*y on the left
# corresponds to y*x^-1 in this calculation.
AuxRatios:=function()
 local labels,i,j,x,y,b,t,d,sets,rows;
 labels:=[(),(3,4,5),(2,3,4)];
 t:=(1,2);
 sets:=[[],[],[]];
 rows:=[];
 for i in [1..3] do
   x:=labels[i];
   AuxCheck(x in AlternatingGroup(5));
   for j in Difference([1..3],[i]) do
     y:=labels[j];
     for b in [0,1] do
       d:=(y*x^-1)^(t^b);
       AuxCheck(Order(d)=3);
       AddSet(sets[i],d);
       Add(rows,Concatenation([i-1,j-1,b],List([1..5],r->r^d)));
     od;
   od;
 od;
 AuxCheck(List(sets,Length)=[3,3,4] and Length(Union(sets))=10);
 Print("Ratios ",rows,"\n");
end;;

AuxDiag:=function()
 local S,C,z,k,T,keep,words,e,results,rows,os,A,M,q,act;
 S:=AlternatingGroup(5);
 z:=(1,2);
 C:=Group((1,2,3,4,5));
 AuxCheck(Size(Intersection(C,C^z))=1);
 rows:=[];
 for e in [0,1] do
   os:=OrbitsDomain(Group((1,2)),AsList(S),function(x,g)
      if g=() then return x;fi;
      return (x^-1)^(z^e);
   end);
   Add(rows,[e,Number(os,x->Length(x)=1),Number(os,x->Length(x)=2)]);
 od;
 Print("Pair ",rows,"\n");
 # Normalize ordinary tuples modulo common left multiplication.
 q:=v->List(v,x->v[1]^-1*x);
 results:=[];
 for k in [3,4] do
    if k=3 then
       T:=Group((1,2));
    else
       T:=Group((1,2),(1,3)(2,4));
    fi;
    AuxCheck(Index(SymmetricGroup(k),T) mod 2=1);
    words:=Cartesian(List([1..k],i->AsList(C)));
    keep:=Filtered(words,w->Size(Stabilizer(T,w,Permuted))=1);
    for e in Cartesian(List([1..k],i->[0,1])) do
       M:=Stabilizer(T,Set([e,List(e,x->1-x)]),function(X,g)
             return Set(X,v->Permuted(v,g));end);
       A:=Set(keep,w->q(List([1..k],i->w[i]^(z^e[i]))));
       act:=function(w,g)
          local a;
          a:=z^((e[1]+e[1^g]) mod 2);
          return q(Permuted(List(w,x->x^a),g));
       end;
       os:=OrbitsDomain(M,A,act);
       AuxCheck(ForAll(os,t->Length(t)=Size(M)) and Length(os)>=3);
       Add(results,Concatenation([k],e,[Size(M),Length(keep),Length(A),Length(os)]));
    od;
 od;
 Print("Trees ",results,"\n");
end;;

AuxWeights:=function()
 local L,F,V,a,b,u,w,Id,e1,e2,D,swap,A,B,W,Z,r,i,j,ix,T,rows,uu,g,h,s;
 F:=GF(3);
 Id:=i->IdentityMat(i,F);
 L:=SylowSubgroup(GL(2,3),2);
 e1:=DiagonalMat(List([1,-1,-1],i->i*One(F)));
 e2:=DiagonalMat(List([-1,1,-1],i->i*One(F)));
 D:=Group(List([KroneckerProduct(e1,Id(3)),KroneckerProduct(e2,Id(3)),
            KroneckerProduct(Id(3),e1),KroneckerProduct(Id(3),e2)],
            t->KroneckerProduct(t,Id(2))));
 swap:=KroneckerProduct(PermutationMat((2,4)(3,7)(6,8),9,F),Id(2));
 T:=Group(Concatenation([swap],List(GeneratorsOfGroup(L),g->KroneckerProduct(Id(9),g))));
 W:=ClosureGroup(T,D);
 AuxCheck([Size(L),Size(D),Size(T),Size(W)]=[16,16,32,512]);
 rows:=[];
 V:=F^2;
 uu:=Filtered(AsList(V),p->p<>Zero(V));
 ix:=[1,5,9];
 # Row vector actions on the full tensor space of dimension 18.
 A:=AsList(W);B:=AsList(T);Z:=AsList(D);
 for i in [1..9] do
    for a in uu do
       for b in uu do
          u:=List([1..9],q->b);
          for j in ix do u[j]:=a;od;
          u[i]:=Zero(V);
          w:=Concatenation(u);
          r:=RankMat([a,b]);
          g:=Number(A,t->w*t=w);
          h:=Number(Z,t->w*t=w);
          s:=Number(B,t->w*t=w);
          AuxCheck(h=1 and s<=g);
          Add(rows,[Number([i],k->k in ix),r,g,h,s]);
       od;
    od;
 od;
 Print("Weights ",Collected(rows),"\n");
end;;
AuxAction();
AuxDiag();
AuxWeights();
AuxRatios();;
Print("auxiliary checks passed\n");
QUIT;
