Reset(GlobalMersenneTwister,22616);;
Reset(GlobalRandomSource,22616);;
SizeScreen([8192,20]);;
TestDegree:=function()
 local M,P,s,z,X,a,ps,pz,D,G,F,i,j,V,B,L,orbits,words,r,H,hist,
      e,R,old,profile,letters,small,counts,pairs,T,assign,vs,AB,AA,BB,AC,W,more;
 M:=SymmetricGroup(5);;
 s:=(1,2);
 z:=(1,2)(3,4);
 P:=Group(z,(1,3)(2,4),s);
 X:=RightCosets(M,P);
 a:=ActionHomomorphism(M,X,OnRight);
 ps:=Image(a,s);
 pz:=Image(a,z);
 D:=Image(a,P);
 if Size(D)<>8 or Length(X)<>15 or pz=() or not pz in Centre(D) then Error("D");fi;
 letters:=List([1..15],u->Size(Stabilizer(D,u)));
 if Collected(letters)<>[[1,8],[2,4],[4,2],[8,1]] then Error("type");fi;
 for i in [1..15] do
   if letters[i]=2 and not IsConjugate(D,Stabilizer(D,i),Group(ps)) then
      Error("reflection");fi;
 od;
 assign:=w->SortedList(List(w,u->letters[1+(u-1) mod 15]));
 # Form the full wreath product first so the fixed coset of D is
 # retained in the degree. WreathProduct(D,...) compresses to 14.
 W:=WreathProduct(Image(a),Group((1,2)));
 G:=Group(Concatenation(List(GeneratorsOfGroup(D),x->Image(Embedding(W,1),x)),
         List(GeneratorsOfGroup(D),x->Image(Embedding(W,2),x)),
         GeneratorsOfGroup(Image(Embedding(W,3)))));
 if Size(G)<>128 then Error("pair group");fi;
 T:=List(Cartesian([1..15],[16..30]),w->Set(w));
 V:=List(T,u->Stabilizer(G,u,OnSets));
 pairs:=List(T,assign);
 counts:=List(ConjugacyClassesSubgroups(G),c->[Representative(c),Size(c)]);
 profile:=[]; more:=[];
 for r in counts do
   H:=r[1];
   # Work with exact stabilizer intersections in the product action.
   vs:=List(V,K->Size(Intersection(H,K)));
   AA:=Minimum(vs{Positions(pairs,[1,1])});
   AB:=Minimum(vs{Positions(pairs,[1,2])});
   BB:=Minimum(vs{Positions(pairs,[2,2])});
   AC:=Minimum(vs{Positions(pairs,[1,4])});
   small:=Minimum(List(Filtered([1..225],k->Maximum(pairs[k])>2),j->vs[j]));
   if AA>small or AB>small or AC>Minimum(List(Filtered([1..225],
          k->Maximum(pairs[k])=8 or Minimum(pairs[k])>=4),j->vs[j])) then
       Error("two-letter inequality"); fi;
   Append(profile,List([1..r[2]],k->[Size(H),AA,AB,BB,small]));
   Append(more,List([1..r[2]],k->Concatenation([Size(H)],
              List(Set(pairs),c->Minimum(vs{Positions(pairs,c)})))));
 od;
 if Length(profile)<>576 then Error("subgroups");fi;
 Print("Pairs ",Collected(profile),"\n");
 Print("Full ",Collected(more),"\n");
 G:=WreathProduct(Image(a),SylowSubgroup(SymmetricGroup(4),2));
 e:=List([1..4],i->Embedding(G,i));
 B:=List(e,m->Image(m,ps));
 Append(B,List([2..4],i->Image(e[1],pz)*Image(e[i],pz)));
 Append(B,GeneratorsOfGroup(Image(Embedding(G,5))));
 F:=Group(B);
 if Size(F)<>1024 then Error("test group");fi;
 words:=List(Cartesian([1..15],[16..30],[31..45],[46..60]),w->Set(w));
 orbits:=OrbitsDomain(F,words,OnSets);
 hist:=Collected(List(orbits,O->[assign(O[1]),Index(F,Stabilizer(F,O[1],OnSets))]));
 if Length(orbits)<>252 or Sum(orbits,Length)<>50625 or Length(hist)<>72 then
      Error("word orbits");fi;
 Print("Four ",hist,"\n");
 for i in [2,4,8] do
    R:=Filtered(orbits,O->Maximum(assign(O[1]))<=i);
    old:=Length(R);
    L:=Number(R,O->Length(O)=1024);
    for j in [4,8,16] do
        Print("Counts ",[i,j,L,old],"\n");
        old:=Binomial(old+1,2); L:=Binomial(L,2);
    od;
 od;
end;;
TestDegree();
Print("degree checks passed\n");
QUIT;
