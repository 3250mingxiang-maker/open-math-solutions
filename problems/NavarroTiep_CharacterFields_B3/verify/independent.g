# Direct class-power test. No calls to Conductor, GaloisCyc or the exporter.
if LoadPackage("ctbllib")<>true then Error("CTblLib"); fi;
spor := ["2.M12","12.M22","2.J2","3.J3","2.HS","3.McL","6.Suz","2.Co1","2.Ru","3.ON","6.Fi22","3.F3+","2.B",
         "M11","M23","M24","J1","J4","Co2","Co3","He","HN","Ly","Th","Fi23","M"];;
small := ["2.A5","6.A6","6.A7","2.A8","2.L3(2)","(4^2x3).L3(4)","2.U4(2)","(3^2x4).U4(3)","(2^2x3).U6(2)",
          "2.S6(2)","6.O7(3)","2^2.O8+(2)","2^2.Sz(8)","3.G2(3)","2.G2(4)","2.F4(2)","(2^2x3).2E6(2)","2F4(2)'","L2(8)","U3(3)"];;
cov:=Concatenation(spor,small);;
ids:=Set(AllCharacterTableNames(IsQuasisimple,true));;
if Length(Set(cov))<>46 or not IsSubset(ids,Set(cov)) then Error("coverage"); fi;
logstream:=OutputTextFile("independent.jsonl",false);;
SetPrintFormattingStatus(logstream,false);
DenseJSON:=function(xs)
  if IsInt(xs) then return String(xs); fi;
  return Concatenation("[",JoinStringsWithSeparator(List(xs,DenseJSON),","),"]");
end;;
# Compose stored power maps whenever their exponents generate k modulo order.
# This avoids computing a missing map on every class of a large table.
MapOnOrder:=function(t,order,k)
  local stored,primes,paths,todo,u,v,b,g,im;
  stored:=ComputedPowerMaps(t);
  primes:=Filtered([2..Length(stored)],a->IsBound(stored[a]) and Gcd(a,order)=1);
  paths:=[]; paths[1]:=[]; todo:=[1];
  for u in todo do
    if IsBound(paths[k]) then break; fi;
    for b in primes do
      v:=u*b mod order;
      if not IsBound(paths[v]) then
        paths[v]:=Concatenation(paths[u],[b]); Add(todo,v);
      fi;
    od;
  od;
  if not IsBound(paths[k]) then return PowerMap(t,k); fi;
  im:=[1..NrConjugacyClasses(t)];
  for b in paths[k] do im:=stored[b]{im}; od;
  return im;
end;;
CheckByPowers:=function(name)
local t,irr,o,sz,n,z,groups,sortedk,j,i,k,m,p,b,a,pm,h,glob,loc,pc,keep,order,exp,chi,deg,rows,moved,eligible,nhigh,ker,quot,base,mult,uname;
t:=CharacterTable(name); irr:=Irr(t); o:=OrdersClassRepresentatives(t);
sz:=Size(t); n:=Length(irr); z:=ClassPositionsOfCentre(t); exp:=Lcm(o);
nhigh:=0; eligible:=0;
if name in cov then
  base:=Last(SplitString(name,"."));
  quot:=CharacterTable(base);
  mult:=ExtensionInfoCharacterTable(quot)[1];
  if Identifier(quot)<>base or Size(quot)*Length(z)<>sz then
    Error("wrong universal cover ",name);
  fi;
  groups:=Filtered(ClassPositionsOfNormalSubgroups(t),u->Length(u)<n);
  if not ForAll(groups,u->IsSubset(z,u)) or not z in groups then Error("normal"); fi;
  # Each quotient has exactly those rows killing the selected central kernel.
  sortedk:=[];
  for ker in groups do
    rows:=Filtered([1..n],i->ForAll(ker,j->irr[i][1]=irr[i][j]));
    if Sum(rows,i->irr[i][1]^2)*Length(ker)<>sz then Error("kernel"); fi;
    Add(sortedk,[ker,Length(rows)]);
  od;
  PrintTo(logstream,"[\"cover\",\"",name,"\",",sz,",",n,",",DenseJSON(o{z}),",",DenseJSON(sortedk),",\"",mult,"\"]\n");
fi;
if name="Sz(8)" then
  rows:=Filtered(irr,x->x[1]=14);
  if Length(rows)<>2 or not ForAll(rows,x->Set(ValuesOfClassFunction(x))=Set([14,-2,2*E(4),-2*E(4),-1,0,1])) then Error("Suzuki"); fi;
  Print("Sz(8) both degree 14 rows have field Q(i)\n");
fi;
for p in Set(FactorsInt(sz)) do
  if p=2 then continue; fi;
  b:=PValuation(exp,p);
  if b<1 then Error("Cauchy"); fi;
  eligible:=eligible+Number(irr,x->x[1] mod p<>0);
  if b=1 then continue; fi;
  pc:=Filtered([1..n],j->o[j]=p^PValuation(o[j],p));
  # CRT can be done separately at each class order. Skip every class on
  # which the power automorphism must be the identity.
  keep:=[1..n];
  for a in Reversed([2..b]) do
    pm:=ShallowCopy([1..n]);
    for order in Set(o) do
      m:=p^PValuation(order,p);
      if m<p^a then continue; fi;
      k:=ChineseRem([m,order/m],[1+p^(a-1),1]) mod order;
      if k mod m <> 1+p^(a-1) or (k-1) mod (order/m) <> 0 then Error("CRT"); fi;
      h:=MapOnOrder(t,order,k);
      if h=fail then Error("power"); fi;
      for j in Positions(o,order) do pm[j]:=h[j]; od;
    od;
    if Set(pm)<>[1..n] or List(pm,j->o[j])<>o then Error("permutation"); fi;
    moved:=Filtered([1..n],j->pm[j]<>j);
    glob:=Filtered(keep,i->ForAny(moved,j->irr[i][j]<>irr[i][pm[j]]));
    for i in glob do
      chi:=irr[i]; deg:=chi[1];
      loc:=Filtered(pc,j->chi[j]<>chi[pm[j]]);
      if deg mod p<>0 then
        nhigh:=nhigh+1;
        if IsEmpty(loc) then Error("eligible failure ",name," ",i," ",p); fi;
      fi;
      PrintTo(logstream,"[\"high\",\"",name,"\",",i,",",deg,",",p,",",a,",",DenseJSON(loc),"]\n");
    od;
    keep:=Difference(keep,glob);
  od;
od;
PrintTo(logstream,"[\"table\",\"",name,"\",",n,",",eligible,",",nhigh,"]\n");
end;;
for id in Concatenation(cov,Difference(ids,cov)) do CheckByPowers(id); od;
PrintTo(logstream,"[\"done\",",Length(ids),"]\n");
CloseStream(logstream);
Print("PASS ",Length(ids)," tables, ",Length(cov)," universal covers\n");
QUIT;
