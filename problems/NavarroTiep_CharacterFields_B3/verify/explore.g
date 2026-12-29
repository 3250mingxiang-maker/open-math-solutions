# Ordinary characters in the GAP Character Table Library.
# Write one record for every table, and the full p-class data for each hard pair.
if LoadPackage("ctbllib") <> true then Error("CTblLib required"); fi;
out := OutputTextFile("tables.jsonl",false);;
SetPrintFormattingStatus(out,false);
PrintTo(out,"[\"version\",\"",GAPInfo.Version,"\",\"",PackageInfo("ctbllib")[1].Version,"\"]\n");
EncodeCyc := function(x)
  local c;
  c := Conductor(x);
  return [c,CoeffsCyc(x,c)];
end;;
CheckTable := function(id)
  local t,irr,sz,ords,w,n,idx,vs,d,c,cs,p,a,glob,pc,ok,ii,x,r,k,ctr,lc;
  t := CharacterTable(id);
  if t=fail then Error(id); fi;
  irr := Irr(t); sz := Size(t); ords := OrdersClassRepresentatives(t);
  w := SizesConjugacyClasses(t); n := Length(ords);
  ctr := Number(w,x->x=1); lc := Number(irr,x->x[1]=1);
  if n<>Length(irr) or lc<>1 or ctr=sz or Sum(irr,x->x[1]^2)<>sz or
     Sum(w)<>sz or ords[1]<>1 then Error("bad table ",id); fi;
  # Every proper normal subgroup is central iff each nontrivial character
  # kernel is central, where it suffices to check irreducible characters.
  for idx in [1..n] do
    vs := ValuesOfClassFunction(irr[idx]); d := vs[1];
    if d>1 and ForAny([2..n],j->w[j]>1 and vs[j]=d) then Error("kernel ",id); fi;
  od;
  PrintTo(out,"[\"table\",\"",id,"\",",sz,",",ctr,",",ords,",",w,",",
          List(irr,x->x[1]),",",List(irr,x->Conductor(ValuesOfClassFunction(x))),"]\n");
  for idx in [1..n] do
    vs := ValuesOfClassFunction(irr[idx]); d := vs[1];
    c := Conductor(vs);
    cs := List(vs,Conductor);
    if c<>Lcm(cs) or not ForAll([1..n],j->ords[j] mod cs[j]=0) then Error("conductor"); fi;
    for p in Set(FactorsInt(c)) do
      if p<=2 or c mod (p*p)<>0 then continue; fi;
      a := PValuation(c,p);
      glob := First([1..n],j->cs[j] mod (p^a)=0);
      pc := Filtered([1..n],j->p^PValuation(ords[j],p)=ords[j]);
      ok := [];
      for ii in pc do
        x := vs[ii];
        if p^a mod Conductor(x)<>0 then Error("containment"); fi;
        if GaloisCyc(x,1+p^(a-1))<>x then Add(ok,ii); fi;
      od;
      if d mod p<>0 and IsEmpty(ok) then Print("CANDIDATE ",id," ",idx," ",p,"\n"); fi;
      PrintTo(out,"[\"test\",",idx,",",p,",",a,",",glob,",",EncodeCyc(vs[glob]),
              ",",pc,",",List(pc,j->EncodeCyc(vs[j])),",",ok,"]\n");
    od;
  od;
end;;
ids := Set(AllCharacterTableNames(IsQuasisimple,true));;
for j in [1..Length(ids)] do
  Print(j,"/",Length(ids)," ",ids[j],"\n");
  CheckTable(ids[j]);
od;
PrintTo(out,"[\"done\",",Length(ids),"]\n");
CloseStream(out);
Print("DONE\n");
QUIT;
