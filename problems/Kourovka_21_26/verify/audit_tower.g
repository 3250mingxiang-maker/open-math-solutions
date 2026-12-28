# Three order-three Sylow intersections in a group on 36 points. All
# computations are with the elements of the actual permutation group.
CheckTower := function()
  local check, v, c, f, shift, t, m, w, u, b, a, p, g, q, r, o, i,
        full, miss, s, d, xs, ys, k, img, z, top, x, j, e, ii;
  check:=function(ok)
    if ok<>true then Error("tower test"); fi;
  end;
  # On each block the first point is zero. Nonzero field elements are
  # numbered 2,3,4 in multiplicative order.
  shift:=i->(4*i+2,4*i+3,4*i+4);
  v:=List([0..8],i->(4*i+1,4*i+2)(4*i+3,4*i+4));
  c:=List([0..8],shift);
  f:=List([0..8],i->(4*i+3,4*i+4));
  t:=x->PermList(List([0..35],j->4*((QuoInt(j,4)+1)^x-1)+1+j mod 4));
  m:=t((1,2,3)); top:=t((1,4,7)(2,5,8)(3,6,9));
  w:=Group(m,top);
  u:=Group(c);
  b:=Group(Orbit(w,f[1]*f[2]));
  a:=Group(Concatenation(v,List([1..9],i->v[i]^c[i])));
  p:=ClosureGroup(u,w);
  g:=ClosureGroup(ClosureGroup(a,b),p);
  check([Size(a),Size(u),Size(b),Size(w)]=[2^18,3^9,64,81]);
  check(Size(g)=2^24*3^13 and Size(p)=3^13 and IsSolvableGroup(g));
  check(PCore(g,2)=a and Size(PCore(g,3))=1);
  q:=NaturalHomomorphismByNormalSubgroup(g,a);
  r:=Image(q);
  o:=PCore(r,3);
  check(o=Image(q,u) and Size(o)=3^9);
  k:=ClosureGroup(a,u);
  check(IsNormal(g,k) and Size(k)=12^9);
  img:=NaturalHomomorphismByNormalSubgroup(g,k);
  check(Size(Image(img))=5184 and Image(img,b)=PCore(Image(img),2));
  full:=Product(v);
  miss:=v[1]*full;
  s:=f[4]*f[5]*f[7]*f[8];
  d:=s*f[1]*f[2];
  xs:=[miss*s,full*s,full*d];
  ys:=List(xs,x->Intersection(p,p^x));
  check(ys=[Group(c[1]),Group(m),Group(top)]);
  check(NormalClosure(g,Group(Concatenation(List(ys,GeneratorsOfGroup))))=g);
  check(NormalClosure(g,ys[1])=k);
  check(Intersection(u,u^full)=TrivialSubgroup(u));
  Print("tower order ",Size(g),", successive cores ",
        [Size(a),Size(o),Size(Image(img,b)),Size(w)],"\n");
  Print("three intersections ",List(ys,Size),", normal closures ",
        List(ys,z->Size(NormalClosure(g,z))),"\n");
  # Recompute using only two small GAP actions. Decompose the cosets
  # according to the orbits on the upper binary quotient. On V, orbits
  # for the base of P are indexed by subsets of the nine blocks.
  e:=[];
  for x in OrbitsDomain(w,AsList(b),OnPoints) do
      j:=Stabilizer(w,x[1],OnPoints);
      for ii in OrbitsDomain(j,Combinations([1..9]),
          function(l,h) return Set(l,i->QuoInt((4*i)^h-1,4)+1); end) do
          Add(e,[3^(9-Length(ii[1]))*Size(j)/Length(ii),
             Length(x)*Length(ii)*3^Length(ii[1])]);
      od;
  od;
  check(Sum(e,y->y[2])=2^24 and ForAll(e,y->Product(y)=Size(p)));
  check(Minimum(List(e,y->y[1]))=3);
  Print("double cosets by intersection order ",Collected(List(e,y->y[1])),"\n");
end;;
CheckTower();
Print("tower checks passed\n");
QUIT;
