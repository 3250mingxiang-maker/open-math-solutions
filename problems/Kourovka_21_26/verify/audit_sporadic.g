# Independent CTblLib replay. The regular-cell witnesses use a different
# word sequence and a direct test against all involutions of the Sylow.
if LoadPackage("ctbllib")<>true then Error("no tables");fi;
if LoadPackage("primgrp")<>true then Error("package missing");fi;
Reset(GlobalMersenneTwister,2718);;Reset(GlobalRandomSource,2718);;
CheckWords:=function(degree,id,order,goal)
   local X,R,B,S,I,W,t,word,j,o,test;
   X:=PrimitiveGroup(degree,id); R:=SylowSubgroup(X,2);
   if Size(X)<>order or Size(R)<>262144 then Error("group order");fi;
   S:=GeneratorsOfGroup(X);
   I:=Concatenation(List(Filtered(ConjugacyClasses(R),C->
        Order(Representative(C))=2),AsList));
   Print(degree," involutions ",Length(I),"\n");
   B:=ShallowCopy(Orbits(R,[1..degree])); SortBy(B,x->-Length(x));
   W:=[];
   for j in [4..1200] do
       t:=j; word:=S[2]^3*S[1];
       while t>0 do
          word:=S[2]^(2-(t mod 2))*S[1]*word;
          t:=QuoInt(t,2);
       od;
       o:=List(B,y->Set(y,u->u^word));
       test:=List(B,x->List(o,y->Number(x,u->u in y)));
       if not test in W and ForAll(I,h->not h^word in R) then
           Add(W,test); if Length(W)=goal then break;fi;
       fi;
   od;
   if Length(Set(W))<>goal then Error("cell count");fi;
   return 1-goal*Size(R)^2/order;
end;;

ValidateSpor:=function(v)
    if not v then Error("failed a sporadic row");fi;
end;;

# The fourth column identifies a kernel by its order. Zero skips the
# quotient. Each chosen subgroup and whole-group fusion is checked anew.
ASubs:=[
 ["J4",2,"J4M4",0],
 ["McL",2,"2^(2+4):(S3xS3)",0],["McL",3,"3^4:(M10x2)",0],
 ["He",2,"2^(1+6)_+.L3(2).2",128],
 ["Suz",2,"2^(4+6):3S6",1024],["Suz",3,"3^(2+4):2(S4xD8)",0],
 ["Ru",2,"2^3+8:L3(2)",2048],
 ["Co1",2,"2^(4+12).(S3x3S6)",65536],["Co1",3,"3^6:2M12",0],
 ["Co3",2,"2^2.[2^7*3^2].S3",0],["Co3",3,"3^5:(2xm11)",0],
 ["Fi22",3,"3^(1+6)_+:2^(3+4):(S3xS3)",2187],
 ["Fi23",2,"2^(6+8):(A7xS3)",16384],["Fi23",3,"Fi23M8",59049],
 ["Fi24'",2,"2^(3+12).(L3(2)xS6)",0],
 ["Fi24'",3,"3^2.3^4.3^8.(S5x2S4)",0],
 ["HN",2,"2^3.2^2.2^6.(S3xL3(2))",0],["Th",2,"2^5.psl(5,2)",0],
 ["B",2,"[2^35].(S5xL3(2))",0],["M",2,"2^[39].(L3(2)x3.S6)",0]
];;

# For any slope a >= 0, at most cap chosen nonidentity cosets
# contribute at most cap*a plus the total excess over a in all cosets.
AuditLoss:=function(nm,H,p,P)
    local C,A,D,K,L,F,m,T,X,B,Q,U,inner,r,sigma,Y,
        z,j,f,count,res,x,cap,R,pay,s;
    C:=SizesConjugacyClasses(H);
    A:=Positions(OrdersClassRepresentatives(H),p);
    if p=2 and nm="Co2" then return CheckWords(2300,1,Size(H),12);fi;
    if p=2 and nm="Fi22" then return CheckWords(3510,2,Size(H),100);fi;
    D:=First(ASubs,row->row[1]=nm and row[2]=p);
    if D=fail then return (P-1)^2/Minimum(C{A})/(p-1);fi;
    ValidateSpor(D[3] in Maxes(H));
    L:=CharacterTable(D[3]); F:=GetFusionMap(L,H);
    ValidateSpor(IsInt(Size(H)/Size(L)) and Gcd(Size(H)/Size(L),p)=1);
    m:=SizesConjugacyClasses(L);
    T:=D[4];
    if T>0 then
        ValidateSpor(ForAll(FactorsInt(T),x->x=p));
        K:=First(ClassPositionsOfNormalSubgroups(L),c->Sum(m{c})=T);
        ValidateSpor(K<>fail);
        Q:=L/K; U:=GetFusionMap(L,Q);
        B:=SizesConjugacyClasses(Q);
        inner:=First(ClassPositionsOfNormalSubgroups(H),c->2*Sum(C{c})=Size(H));
        if p=2 and inner<>fail then
            ValidateSpor(IsSubset(inner,Set(F{K})));
        fi;
    fi;
    res:=0;
    for z in A do
        if T=0 then
            count:=Sum(m{Positions(F,z)});
        else
            Y:=List(B,b->0);
            for j in Positions(F,z) do Y[U[j]]:=Y[U[j]]+m[j];od;
            R:=[2..Length(Y)];
            X:=List(R,x->Y[x]/B[x]);
            ValidateSpor(ForAll(X,IsInt));
            cap:=P/T-1;
            if p=2 and inner<>fail then
                cap:=P/(2*T);
                if z in inner then cap:=cap-1;fi;
            fi;
            pay:=Minimum(List(Union([0],Set(X)),s->
                    s*cap+Sum(R,j->Maximum(0,Y[j]-s*B[j]))));
            count:=Y[1]+pay;
        fi;
        res:=res+Minimum(count,P-1)^2/C[z];
    od;
    return res/(p-1);
end;;

AuditSpor:=function()
    local rows,src,ext,names,f,H,G,n,N,ord,seen,ls,bad,p,d,D,u,j,R,soc,t;
    src:=SplitString(ReplacedString(StringFile("sporadic.tsv"),"\r\n","\n"),"\n");
    ValidateSpor(Length(src)=129);
    rows:=List(src{[2..129]},x->SplitString(x,"\t"));
    names:=["J4","McL","He","Suz","Ru","ON","Co1","Co2","Co3","Fi22",
            "Fi23","Fi24'","HN","Ly","Th","B","M"];
    ext:=["McL","He","Suz","ON","Fi22","Fi24'","HN"];
    ValidateSpor(Set(rows,v->v[1])=Set(names));
    for f in names do
        G:=CharacterTable(f); n:=Size(G);
        ValidateSpor(Length(ClassPositionsOfNormalSubgroups(G))=2);
        if f in ext then H:=CharacterTable(Concatenation(f,".2"));else H:=G;fi;
        N:=Size(H); ValidateSpor((f in ext and N=2*n) or (not f in ext and N=n));
        ls:=Filtered(rows,v->v[1]=f);
        ValidateSpor(List(ls,v->Int(v[4]))=Set(FactorsInt(N)));
        seen:=0; D:=1;
        for j in ls do
            R:=List(j{[2..7]},Int); p:=R[3];d:=R[4];
            ValidateSpor(R[1]=n and R[2]=N/n and N mod d=0 and (N/d) mod p<>0
              and d>1 and Set(FactorsInt(d))=[p]);
            bad:=AuditLoss(f,H,p,d);
            ValidateSpor(R[6]>0 and bad=R[5]/R[6] and bad>0);
            seen:=seen+bad*N;D:=Maximum(D,d^2*Gcd(N/n,N/d));
        od;
        ValidateSpor(N-seen>6*D);
        Print("certified ",f," with ",Length(ls)," primes\n");
    od;
    Print("sporadic audit passed\n");
end;;
AuditSpor();
QUIT;
