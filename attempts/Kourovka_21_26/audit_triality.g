# Permutations of the singular points of the dot product over GF(3).
# No inputs from the flag enumeration.
SizeScreen([4096,30]);;
CheckTriality:=function()
    local F,ck,pts,E,D,H,moves,mon,B,P,refl,words,record,row,g,
          signature,m,x,y,phi,I,s,all,perm;
    ck:=function(ok) if not ok then Error("triality audit"); fi; end;
    F:=GF(3);
    pts:=Filtered(AsList(F^8),x->x*x=Zero(F) and
         First(x,y->y<>Zero(F))=One(F));
    ck(Length(pts)=1120);
    phi:=x->Permutation(x,pts,OnLines);
    E:=IdentityMat(8,F);
    D:=MutableCopyMat(E);
    D[1,1]:=-D[1,1];
    H:=KroneckerProduct(IdentityMat(4,F),[[1,1],[1,-1]]*One(F));
    ck(H*H=-E and H=TransposedMat(H));
    moves:=[(1,2),(1,3)(2,4),(1,5)(2,6)(3,7)(4,8)];
    mon:=Concatenation([D],List(moves,x->PermutationMat(x,8,F)));
    B:=Group(List(mon,phi));
    P:=ClosureGroup(B,phi(H));
    ck(Size(B)=16384 and Size(P)=32768 and IsNormal(P,B));
    ck(Number(AsList(P),x->Order(x)=2)=1615);
    refl:=function(a)
        local c;
        c:=a*One(F);
        ck(c*c=One(F));
        return E+List(c,y->y*c);
    end;
    words:=[
        [[0,0,0,0,1,-1,-1,-1],[1,0,1,1,-1,0,0,0],[1,0,1,0,0,1,0,1],
         [1,1,1,1,1,-1,0,1],[1,1,1,0,-1,1,-1,-1],[1,0,0,1,0,-1,0,-1]],
        [[0,1,-1,-1,0,0,-1,0],[1,0,0,0,1,-1,1,0],[1,1,-1,1,1,1,1,0],
         [1,1,1,-1,0,1,-1,1],[0,1,-1,0,0,1,0,-1],[0,0,1,0,0,1,-1,-1]],
        [[1,0,-1,0,0,0,-1,1],[1,-1,0,-1,-1,-1,-1,-1],[0,1,0,0,1,1,0,-1],
         [1,1,-1,1,0,-1,-1,-1],[1,0,-1,-1,0,-1,0,0],[1,1,-1,1,1,0,-1,-1]]
    ];
    record:=[];
    all:=P;
    for row in words do
        ck(Length(row)=6);
        g:=Product(row,refl);
        ck(g*TransposedMat(g)=E);
        perm:=phi(g);
        all:=ClosureGroup(all,perm);
        I:=Intersection(P,P^perm);
        ck(Size(I)=1);
        signature:=[];
        for x in [H,E] do
            for y in [H,E] do
                m:=x*g*y;
                Add(signature,Number(Flat(m),z->z<>Zero(F)));
            od;
        od;
        Sort(signature);
        Add(record,signature);
        Print("Sylow intersection order ",Size(I)," invariant ",signature,"\n");
    od;
    ck(Length(Set(record))=3);
    s:=3^12*80*8*80*728/4;
    ck(Size(all)=8*s and 2^PValuation(Size(all),2)=Size(P));
    ck(5*(2*Size(P)*2^12+5000*s/(Size(P)*2^12))<3^22);
    ck(758623*183000<373000^2 and (373000+144*3^4+18)/3^12<4/5);
    Print("PGO order ",Size(all)," Sylow order ",Size(P),"\n");
    Print("triality checks passed\n");
end;;
CheckTriality();
QUIT;
