# Independently realize the signed actions on all 24 labelled letters,
# check the local A5 representatives, and record small permutation minima.
SizeScreen([4096,30]);;
WordsA5:=function()
    local ck,A,U,t,a,b,c,letters,cells,i,j,x,y,G,L,act,H,base,red,
          D,bs,V,small,k,CC,grp,size,hist,bin,w,l,sz,entries,
          cnt,mp,dom,D0,EL,others;
    ck:=function(ok) if not ok then Error("signed words"); fi; end;
    A:=AlternatingGroup(5);
    U:=Group((1,2)(3,4),(1,3)(2,4)); t:=(1,2);
    a:=(2,3)(4,5); b:=(3,4,5); c:=(2,3,4);
    letters:=[(),c,c^t,b,a,a^t];
    cells:=List(letters,y->AsSSortedList(DoubleCoset(U,y,U)));
    ck(Length(Set(cells))=6 and Union(cells)=AsSSortedList(A));
    ck(List(cells,Length)=[4,4,4,16,16,16]);
    ck(List(letters,x->x^t)=Permuted(letters,(2,3)(5,6)));
    # Eight tree permutations, independent sign exchanges on the four fibers.
    dom:=[1..24];
    act:=p->PermList(List(dom,i->6*((QuoInt(i-1,6)+1)^p-1)+(i-1) mod 6+1));
    G:=Group((2,3)(5,6),act((1,2)),act((1,3)(2,4)));
    ck(Size(G)=128);
    base:=Cartesian(List([0..3],i->6*i+[1..6]));
    D:=w->Filtered([1..4],i->w[i] mod 6 in [1,2,3]);
    red:=Filtered(base,w->ForAll(w,i->i mod 6<>1));
    ck(Length(base)=1296 and Length(red)=625);
    EL:=AsSSortedList(G);
    # Compute the permutation stabilizer of each subset by its full orbit.
    bs:=w->BlistList(EL,AsList(Stabilizer(G,w,OnSets)));
    H:=List(base,bs);
    V:=List(red,w->H[Position(base,w)]);
    D0:=List(red,D);
    cnt:=0; mp:=10000;
    for i in [1..Length(base)] do
        k:=0;
        for j in [1..Length(red)] do
            if IsSubset(D(base[i]),D0[j]) and IsSubsetBlist(H[i],V[j]) then k:=k+1; fi;
        od;
        cnt:=cnt+k; mp:=Minimum(mp,k);
    od;
    ck(mp>0);
    Print("U removal ",[mp,cnt],"\n");
    CC:=ConjugacyClassesSubgroups(G);
    hist:=List([0..7],i->[2^i,0,0,0,0]);
    small:=List(D0,d->Filtered([1..625],l->Length(d)>Length(D0[l]) and IsSubset(d,D0[l])));
    for x in CC do
        grp:=Representative(x);
        size:=Size(x);
        bin:=LogInt(Size(grp),2)+1;
        hist[bin][2]:=hist[bin][2]+size;
        y:=BlistList(EL,AsList(grp));
        L:=List(V,v->IntersectionBlist(v,y));
        for i in [1..625] do
            if not ForAny(small[i],j->IsSubsetBlist(L[i],L[j])) then
                sz:=Length(D0[i]);
                ck(sz<=2 and not D0[i] in [[1,2],[3,4]]);
                hist[bin][3+sz]:=hist[bin][3+sz]+size;
                if sz>0 then
                    w:=red[i];
                    others:=Orbit(grp,w,OnSets);
                    entries:=Set(Filtered(others,v->D(v)=D0[i]),v->v{D0[i]});
                    ck(Length(entries)=2^sz);
                    for l in D0[i] do
                        ck(ForAny(others,v->Difference(D0[i],D(v))=[l] and
                           (sz=1 or Difference(D(v),D0[i])=[l^( (1,2)(3,4) )])));
                    od;
                fi;
            fi;
        od;
    od;
    Print("Word rows ",hist,"\n");
    ck(Sum(hist,r->r[2])=576);
end;;
WordsA5();

# Ancillary test, no reliance on a library of transitive groups in the proof.
MinimaSmall:=function()
    local n,j,G,P,p,dc,ms,mm,types,rows;
    rows:=[];
    for n in [2..7] do
        for j in [1..NrTransitiveGroups(n)] do
            G:=TransitiveGroup(n,j);
            types:=[];
            for p in [2,3,5,7] do
                P:=SylowSubgroup(G,p);
                dc:=DoubleCosets(G,P,P);
                ms:=List(dc,d->Intersection(P,P^Representative(d)));
                mm:=Filtered(ms,a->not ForAny(ms,b->Size(b)<Size(a)
                       and ForAny(AsList(P),g->IsSubgroup(a,b^g))));
                if Length(mm)=0 then Error("missing minimum"); fi;
                Add(types,Maximum(List(mm,Size)));
                if p=2 and Maximum(List(mm,a->Maximum(OrbitLengths(a,[1..n]))))>4 then
                    Error("large orbit");
                fi;
            od;
            Add(rows,[n,j,Size(G),types]);
        od;
    od;
    if Length(rows)<>36 then Error("small group coverage"); fi;
    Print("Transitive degrees 2 through 7 ",Collected(List(rows,x->x[4])),"\n");
end;;
MinimaSmall();
Print("a5words checks passed\n");
QUIT;
