# Independent paired-plane calculation at r=5 (§27.4). The 16 points
# are four copies of the nonzero scalars. A vector is a partial transversal.
Reset(GlobalMersenneTwister,2712);;
Reset(GlobalRandomSource,2712);;
CheckPair := function(ok)
    if ok<>true then Error("paired-plane check failed");fi;
end;;

PairResult := function()
    local C,V,G,F,P,j,N,H,S,orb,orbs,minims,match,cells,k,row,cap,x,
          plane,avail,totals,A,dirs,membership;
    C:=CyclicGroup(IsPermGroup,4);
    P:=WreathProduct(C,CyclicGroup(IsPermGroup,2));
    G:=WreathProduct(P,CyclicGroup(IsPermGroup,2));
    N:=ConjugacyClassesSubgroups(G);
    CheckPair([Length(N),Sum(N,Size),Size(G)]=[2579,16952,2048]);
    V:=[];
    for row in Tuples([0..4],4) do
        Add(V,List(Filtered([1..4],i->row[i]<>0),i->4*(i-1)+row[i]));
    od;
    F:=ActionHomomorphism(G,V,OnSets);
    CheckPair(Size(Image(F))=Size(G));
    # Nonzero indices i,j in [1..4] mean consecutive powers of 2 mod 5.
    # Two axes and four sets with constant ratio give all punctured lines.
    dirs:=[[1,2,3,4],[5,10,15,20]];
    for k in [0..3] do Add(dirs,List([1..4],i->5*i+1+((i+k-1) mod 4))); od;
    CheckPair(Set(Concatenation(dirs))=[1..24]);
    totals:=[];
    for j in N do
        H:=Image(F,Representative(j));
        orbs:=ShallowCopy(OrbitsDomain(H,[1..625]));
        SortBy(orbs,o->-Length(o));
        minims:=[]; cells:=[];
        if Length(orbs[1])=Size(H) then
            Add(cells,Concatenation(Filtered(orbs,o->Length(o)=Size(H))));
        else
            for orb in orbs do
                S:=Stabilizer(H,orb[1]);
                match:=0;
                for k in [1..Length(minims)] do
                    if ForAny(minims[k],s->IsSubgroup(S,s)) then
                        if Size(minims[k][1])=Size(S) then match:=k;else match:=-1;fi;
                        break;
                    fi;
                od;
                if match=0 then
                    Add(minims,Orbit(H,S,OnPoints));
                    Add(cells,ShallowCopy(orb));
                elif match>0 then Append(cells[match],orb);fi;
            od;
        fi;
        CheckPair(Length(cells)>0);
        for A in cells do
            membership:=BlistList([1..625],A);
            for plane in [1,2] do
                avail:=[];
                for x in [1..24] do
                    if plane=1 then
                        Add(avail, Number([1..24],y->membership[1+25*x+y]));
                    else
                        Add(avail, Number([1..24],y->membership[1+25*y+x]));
                    fi;
                od;
                cap:=Maximum(List(dirs,z->Minimum(avail{z})));
                CheckPair(cap>=2);
                Add(totals,cap);
            od;
        od;
    od;
    CheckPair(Collected(totals)=[[4,12],[8,893],[12,4],[16,1709],[18,10],
        [20,879],[22,36],[23,2],[24,2357]]);
    Print("paired planes ",Length(totals)," ordered tests, histogram ",Collected(totals),"\n");
end;;
PairResult();
Print("paired-plane audit passed\n");
QUIT;
