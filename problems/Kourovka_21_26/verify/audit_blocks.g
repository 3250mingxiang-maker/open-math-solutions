Reset(GlobalMersenneTwister,212695);;
Reset(GlobalRandomSource,212695);;
SizeScreen([10000,30]);;
AuditBlocks:=function()
 local sq,v,z,sqsub,X,E,L,W,points,tt,pairs,G,types,all,src,
    info,H,U,V,B,d,n,m,stats,rare,r,free,y,choices,
    summary,profile,stages,ds,good,a,b,f;
 # A square instead of S5. The four orbits have sizes 8,4,2,1.
 sq:=Group((1,2,3,4),(1,3));
 z:=(1,3)(2,4);
 v:=Group(z,(1,2)(3,4));
 sqsub:=[TrivialSubgroup(sq),Group((1,3)),v,sq];
 if Size(sq)<>8 or Size(v)<>4 or (1,3) in v then Error("square");fi;
 X:=Concatenation(List(sqsub,J->AsList(RightCosets(sq,J))));
 E:=Action(sq,X,OnRight);
 if Size(E)<>8 or List(OrbitsDomain(E,[1..15]),Length)<>[8,4,2,1] then
    Error("square image");fi;
 W:=WreathProduct(SymmetricGroup(15),Group((1,2)));
 L:=Group(Concatenation(List(GeneratorsOfGroup(E),g->Image(Embedding(W,1),g)),
                        List(GeneratorsOfGroup(E),g->Image(Embedding(W,2),g)),
                        GeneratorsOfGroup(Image(Embedding(W,3)))));
 points:=Cartesian([1..15],[16..30]);
 tt:=Concatenation(List([1..4],i->List([1..2^(4-i)],j->i)));
 pairs:=List(points,u->SortedList([tt[u[1]],tt[u[2]-15]]));
 G:=Action(L,points,OnSets);
 types:=Set(pairs);
 if Size(G)<>128 or Length(types)<>10 then Error("pair action");fi;
 src:=List(pairs,x->Position(types,x));
 all:=Concatenation(List(ConjugacyClassesSubgroups(G),AsList));
 if Length(all)<>576 then Error("coverage");fi;
 info:=[];
 for H in all do
    U:=OrbitsDomain(H,[1..225]);
    V:=List([1..10],i->Minimum(List(Filtered(U,u->src[u[1]]=i),
                                     u->Size(H)/Length(u))));
    B:=List([1..10],i->Filtered(Concatenation(Filtered(U,u->Length(u)=Size(H))),
                                 k->src[k]=i));
    Add(info,rec(group:=H,cost:=V,free:=B));
 od;
 profile:=Collected(List(info,t->t.cost));
 Print("Scores ",profile,"\n");
 rare:=Filtered(info,t->t.cost[4]<Minimum(t.cost{[5,6,8]}));
 if not ForAll(rare,t->t.cost{[1..4]}=[1,1,1,1]) then Error("ties");fi;
 Print("Rare ",Collected(List(rare,t->Size(t.group))),"\n");
 good:=[1,2,3,5,6,8];
 summary:=[];stages:=[];
 for r in [1,2] do
    stats:=[0,0,0,0,0];
    for n in rare do
       free:=n.free[r];
       y:=free[1];
       ds:=Concatenation([n.group],MaximalSubgroups(n.group));
       for d in ds do
          stats[1]:=stats[1]+1;
          f:=First(info,t->t.group=d);
          for m in info do
             if not IsSubgroup(m.group,n.group) or not IsNormal(m.group,d) then
                continue;
             fi;
             stats[2]:=stats[2]+1;
             if not IsSubset(Orbit(m.group,y),free) then continue;fi;
             stats[3]:=stats[3]+1;
             if Size(Stabilizer(m.group,y))<>Index(n.group,d) then continue;fi;
             stats[4]:=stats[4]+1;
             if d=n.group and not IsSubgroup(d,DerivedSubgroup(m.group)) then
                 continue;
             fi;
             stats[5]:=stats[5]+1;
             choices:=Set(List(Difference([1,2,3],[r]),k->Set([k,r])));
             for a in good do
                for b in good do
                   if a<>b and m.cost[a]=1 and f.cost[b]=1 then
                      AddSet(choices,Set([a,b]));
                   fi;
                od;
             od;
             if Length(choices)<3 then Error("alternatives");fi;
             Add(summary,[r,Size(n.group),Length(free),Size(d),Size(m.group),choices]);
          od;
       od;
    od;
    Add(stages,Concatenation([r],stats));
 od;
 Print("Stages ",stages,"\n");
 Print("Alternatives ",Collected(summary),"\n");
end;;
AuditBlocks();
Print("block checks passed\n");
QUIT;
