/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import translated_paths

@[expose] public section

/-!
## Excluding a cover by three rows

For three middle elements, no three prescribed rows can provide two
lifts of every active prefix. Other rows and the last factor are arbitrary.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C L : Finset G} {x y p a b c i j k l m n : G}

theorem DoubleCover.bad (cov : DoubleCover A B C L) (sub : L ⊆ A) : ¬ Triple A B C := by
  rintro ⟨i,hi,j,hj,k,hk,uniq⟩
  have un : UniqueMul (A*B) C (i*j) k := by
    intro q d hq hd eq
    obtain ⟨r,hr,s,hs,rfl⟩ := mem_mul.mp hq
    obtain ⟨rfl,rfl,rfl⟩ := uniq r hr s hs d hd eq
    exact ⟨rfl,rfl⟩
  obtain ⟨a,ha,u,hu,b,hb,v,hv,ne,e,f⟩ := cov _ (mul_mem_mul hi hj) k hk un
  have ea := (uniq a (sub ha) u hu k hk (by rw [e])).1
  have eb := (uniq b (sub hb) v hv k hk (by rw [f])).1
  exact ne (ea.trans eb.symm)

/-- A left translation of the row set and a compensated right translation
of the middle set preserve the cover. -/
theorem DoubleCover.normalize (cov : DoubleCover A B C L) (a j : G) :
    DoubleCover (A.image (a⁻¹ * ·)) (B.image (· * j⁻¹)) (C.image (j * ·))
      (L.image (a⁻¹ * ·)) := by
  intro q hq t ht un
  obtain ⟨r,hr,s,hs,rfl⟩ := mem_mul.mp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  have old : UniqueMul (A*B) C (u*v) d := by
    intro w b hw hb e
    obtain ⟨g,hg,h,hh,rfl⟩ := mem_mul.mp hw
    have same : a⁻¹*g*(h*j⁻¹)*(j*b) = a⁻¹*u*(v*j⁻¹)*(j*d) := by
      convert congrArg (a⁻¹ * ·) e using 1 <;> group
    obtain ⟨f,k⟩ := un (mul_mem_mul (mem_image_of_mem _ hg) (mem_image_of_mem _ hh))
      (mem_image_of_mem _ hb) same
    have bd := mul_left_cancel k
    exact ⟨mul_right_cancel (bd ▸ e : g*h*d = u*v*d),bd⟩
  obtain ⟨r,hr,s,hs,f,hf,g,hg,ne,e,t⟩ := cov _ (mul_mem_mul hu hv) d hd old
  refine ⟨_,mem_image_of_mem _ hr,_,mem_image_of_mem _ hs,_,mem_image_of_mem _ hf,
    _,mem_image_of_mem _ hg,fun eq => ne (mul_left_cancel eq),?_,?_⟩
  · convert congrArg (fun z => a⁻¹*z*j⁻¹) e using 1 <;> group
  · convert congrArg (fun z => a⁻¹*z*j⁻¹) t using 1 <;> group

/-- The three possible repeated labels when x² = y² and xy ≠ yx. -/
theorem square_repeats (sq : x*x = y*y) (nc : x*y ≠ y*x)
    (mult : Multiple {1,x,y} {1,x,y} p) : p ∈ ({x,y,x*x} : Finset G) := by
  by_contra out
  simp only [mem_insert,mem_singleton,not_or] at out
  have desc (a : G) (ha : a ∈ ({1,x,y} : Finset G))
      (b : G) (hb : b ∈ ({1,x,y} : Finset G)) (eq : a*b = p) :
      a = 1 ∧ p = 1 ∨ a = x ∧ p = x*y ∨ a = y ∧ p = y*x := by
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with e|e|e <;> rcases hb with f|f|f <;>
      rw [e,f] at eq <;> (try simp only [one_mul,mul_one] at eq) <;> grind
  have n1 : x*y ≠ 1 := fun h => nc (h.trans (mul_eq_one_comm.mp h).symm)
  have n2 : y*x ≠ 1 := fun h => nc ((mul_eq_one_comm.mp h).trans h.symm)
  obtain ⟨i,hi,r,hr,j,hj,s,hs,ne,e,f⟩ := mult
  have h := desc i hi r hr e
  have k := desc j hj s hs f
  grind

theorem no_square_cover (h2 : HasUniqueNProd 2 G) (hc : C.Nonempty)
    (sq : x*x = y*y) (nc : x*y ≠ y*x) (sub : ({1,x,y} : Finset G) ⊆ A) :
    ¬ DoubleCover A {1,x,y} C {1,x,y} := by
  intro cov
  let U : Finset G := {1,x,y}
  let F : Finset G := {x,y,x*x}
  let P := A*U
  have hf : ActiveIn P C F := fun p hp c hc' un => square_repeats sq nc (cov p hp c hc' un)
  have h1 : (1 : G) ∈ U := by simp [U]
  have hx : x ∈ U := by simp [U]
  have hy : y ∈ U := by simp [U]
  have nx : x ≠ 1 := fun e => nc (by rw [e,mul_one,one_mul])
  have ny : y ≠ 1 := fun e => nc (by rw [e,mul_one,one_mul])
  have nxy : x ≠ y := fun e => nc (by rw [e])
  have nt : x*x ≠ 1 := by
    intro ht
    obtain ⟨z,hz,hz'⟩ := shift_exit h2 nx (show ({1,x} : Finset G).Nonempty by simp)
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> exact hz' (by simp [ht])
  have one : 1 ∈ P \ F := by
    apply mem_sdiff.mpr
    refine ⟨?_,by simp [F,nx.symm,ny.symm,nt.symm]⟩
    exact mem_mul.mpr ⟨1,sub h1,1,h1,mul_one _⟩
  have xy : x*y ∈ P \ F := by
    apply mem_sdiff.mpr
    refine ⟨mul_mem_mul (sub hx) hy,?_⟩
    simp [F,nx,ny,nxy.symm]
  have yx : y*x ∈ P \ F := by
    apply mem_sdiff.mpr
    refine ⟨mul_mem_mul (sub hy) hx,?_⟩
    simp [F,nx,ny,nxy.symm]
  have endpt : x*x ∈ U*P := by
    exact mem_mul.mpr ⟨1,h1,_,mul_mem_mul (sub hx) hx,one_mul _⟩
  have cover : Ends P F U (x*x) (x*x) := by
    refine ⟨endpt,endpt,?_⟩
    intro z hz miss
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_mul.mp hz
    have ht' : t ∈ F := by
      by_contra h
      exact miss (mul_mem_mul hs (mem_sdiff.mpr ⟨ht,h⟩))
    left
    have tx : x*(x*x) ∈ U*(P \ F) := by
      rw [← mul_assoc,sq,mul_assoc]
      exact mul_mem_mul hy yx
    have ty : y*(x*x) ∈ U*(P \ F) := by
      rw [sq,← mul_assoc,← sq,mul_assoc]
      exact mul_mem_mul hx xy
    have inX : x ∈ U*(P \ F) := mem_mul.mpr ⟨x,hx,1,one,mul_one _⟩
    have inY : y ∈ U*(P \ F) := mem_mul.mpr ⟨y,hy,1,one,mul_one _⟩
    have mix : x*y ∈ U*(P \ F) := mem_mul.mpr ⟨1,h1,_,xy,one_mul _⟩
    have mix' : y*x ∈ U*(P \ F) := mem_mul.mpr ⟨1,h1,_,yx,one_mul _⟩
    simp only [U,mem_insert,mem_singleton] at hs
    simp only [F,mem_insert,mem_singleton] at ht'
    rcases hs with e|e|e <;> rcases ht' with f|f|f <;>
      rw [e,f] at miss ⊢ <;> (try simp only [one_mul] at miss ⊢) <;> grind
  exact (cover.force hf h2 (cov.bad sub) ⟨1,h1⟩ hc).1 rfl

#print axioms DoubleCover.bad
#print axioms DoubleCover.normalize
#print axioms square_repeats
#print axioms no_square_cover

theorem DoubleCover.not_commute (cov : DoubleCover A B C L) (h2 : HasUniqueNProd 2 G)
    (hb : B.Nonempty) (hc : C.Nonempty) (sub : L ⊆ A) (rows : L = {a,b,c}) :
    ¬ Commute (a⁻¹*b) (a⁻¹*c) := by
  intro h
  have ha : A.Nonempty := ⟨a,sub (by simp [rows])⟩
  refine no_abelian_cover h2 ha hb hc sub (z := a) ?_ cov
  intro x hx y hy
  simp only [rows,mem_insert,mem_singleton] at hx hy
  rcases hx with e|e|e <;> rcases hy with f|f|f <;> rw [e,f] <;>
    first | exact h | exact h.symm | simp [Commute]

theorem DoubleCover.no_reversal (cov : DoubleCover A B C L) (h2 : HasUniqueNProd 2 G)
    (hb : B.Nonempty) (hc : C.Nonempty) (sub : L ⊆ A) (rows : L = {a,b,c})
    (e : a*i = b*j) (f : a*j = c*i) : False := by
  apply cov.not_commute h2 hb hc sub rows
  have eb : a⁻¹*b = i*j⁻¹ := by rw [inv_mul_eq_iff_eq_mul,← mul_assoc,e,mul_inv_cancel_right]
  have ec : a⁻¹*c = j*i⁻¹ := by rw [inv_mul_eq_iff_eq_mul,← mul_assoc,f,mul_inv_cancel_right]
  rw [eb,ec]
  show i*j⁻¹*(j*i⁻¹) = j*i⁻¹*(i*j⁻¹)
  group

/-- Two equations with the same middle letter on the two noncentral
rows. The third equation gives commutation or the common-square case. -/
theorem DoubleCover.no_common_tip (cov : DoubleCover A B C L) (h2 : HasUniqueNProd 2 G)
    (cb : #B = 3) (hc : C.Nonempty) (sub : L ⊆ A) (rows : L = {a,b,c})
    (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (hm : m ∈ B) (hn : n ∈ B)
    (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (mj : m ≠ j) (nj : n ≠ j) (mn : m ≠ n)
    (e : a*i = b*j) (f : a*k = c*j) (g : b*m = c*n) : False := by
  let x := i*j⁻¹
  let y := k*j⁻¹
  have eb : b = a*x := by unfold x; rw [← mul_assoc,e,mul_inv_cancel_right]
  have ec : c = a*y := by unfold y; rw [← mul_assoc,f,mul_inv_cancel_right]
  have nc : x*y ≠ y*x := by
    intro eq
    apply cov.not_commute h2 ⟨i,hi⟩ hc sub rows
    rw [eb,ec,inv_mul_cancel_left,inv_mul_cancel_left]
    exact eq
  have cols : B = {j,i,k} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,singleton_subset_iff,hj,hi,hk]
    · simp [ij.symm,ik,kj.symm,cb]
  have options {r : G} (hr : r ∈ B) (h : r ≠ j) : r = i ∨ r = k := by
    simpa [cols,h] using hr
  have sq : x*x = y*y := by
    have t : x*(m*j⁻¹) = y*(n*j⁻¹) := by
      apply mul_left_cancel (a := a)
      rw [← mul_assoc a x,← eb,← mul_assoc a y,← ec,← mul_assoc b,← mul_assoc c,g]
    rcases options hm mj with h|h <;> rcases options hn nj with d|d <;> rw [h,d] at t
    · exact (mn (h.trans d.symm)).elim
    · exact t
    · exact (nc t).elim
    · exact (mn (h.trans d.symm)).elim
  have row : L.image (a⁻¹ * ·) = {1,x,y} := by
    simp [rows,eb,ec]
  have col : B.image (· * j⁻¹) = {1,x,y} := by
    simp [cols,x,y]
  have cv := cov.normalize a j
  rw [row,col] at cv
  have inc : ({1,x,y} : Finset G) ⊆ A.image (a⁻¹ * ·) := by
    rw [← row]
    exact image_mono _ sub
  exact no_square_cover h2 (hc.image _) sq nc inc cv

#print axioms DoubleCover.not_commute
#print axioms DoubleCover.no_reversal
#print axioms DoubleCover.no_common_tip

omit [Group G] in
/-- The six incidences in a triangle of row pairs labelled by three
middle letters. Each row uses two different letters. -/
theorem triangle_choices (cb : #B = 3)
    (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (hl : l ∈ B) (hm : m ∈ B) (hn : n ∈ B)
    (ij : i ≠ j) (kl : k ≠ l) (mn : m ≠ n)
    (ik : i ≠ k) (jm : j ≠ m) (ln : l ≠ n) :
    j = l ∨ i = n ∨ k = m ∨ (i = l ∧ j = k) ∨ (i = m ∧ j = n) ∨ (k = n ∧ l = m) := by
  obtain ⟨r,s,t,_,_,_,eq⟩ := card_eq_three.mp cb
  simp only [eq,mem_insert,mem_singleton] at hi hj hk hl hm hn
  grind only

theorem DoubleCover.edge (cov : DoubleCover A B C L) (h2 : HasUniqueNProd 2 G)
    (hb : B.Nonempty) (hc : C.Nonempty) (sub : L ⊆ A) (rows : L = {a,b,c}) :
    ∃ i ∈ B, ∃ j ∈ B, a*i = b*j ∧ ∀ t ∈ B, c*t ≠ a*i := by
  have ca : c ∈ A := sub (by simp [rows])
  obtain ⟨p,hp,r,hr,un,out⟩ := avoid_row h2 (cov.bad sub) hb hc ca
  obtain ⟨u,hu,i,hi,v,hv,j,hj,ne,e,f⟩ := cov p hp r hr un
  have one : u = a ∨ u = b := by
    have h : u ≠ c := fun h => out i hi (h ▸ e)
    simpa [rows,h] using hu
  have two : v = a ∨ v = b := by
    have h : v ≠ c := fun h => out j hj (h ▸ f)
    simpa [rows,h] using hv
  rcases one with s|s <;> rcases two with t|t
  · exact (ne (s.trans t.symm)).elim
  · rw [s] at e; rw [t] at f
    exact ⟨i,hi,j,hj,e.trans f.symm,by rwa [e]⟩
  · rw [s] at e; rw [t] at f
    exact ⟨j,hj,i,hi,f.trans e.symm,by rwa [f]⟩
  · exact (ne (s.trans t.symm)).elim

/-- A three-row obstruction for arbitrary outer factors. -/
theorem no_three_cover (h2 : HasUniqueNProd 2 G) (cb : #B = 3)
    (hc : C.Nonempty) (sub : L ⊆ A) (cl : #L = 3) : ¬ DoubleCover A B C L := by
  intro cov
  have hb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,b,c,ab,ac,bc,rows⟩ := card_eq_three.mp cl
  have acb : L = {a,c,b} := by ext z; simp [rows,or_comm]
  have bca : L = {b,c,a} := by ext z; simp [rows]; tauto
  have bac : L = {b,a,c} := by ext z; simp [rows]; tauto
  have cab : L = {c,a,b} := by ext z; simp [rows]; tauto
  obtain ⟨i,hi,j,hj,e,oc⟩ := cov.edge h2 hb hc sub rows
  obtain ⟨k,hk,l,hl,f,ob⟩ := cov.edge h2 hb hc sub acb
  obtain ⟨m,hm,n,hn,g,_⟩ := cov.edge h2 hb hc sub bca
  have ij : i ≠ j := fun h => ab (mul_right_cancel (h ▸ e : a*j = b*j))
  have kl : k ≠ l := fun h => ac (mul_right_cancel (h ▸ f : a*l = c*l))
  have mn : m ≠ n := fun h => bc (mul_right_cancel (h ▸ g : b*n = c*n))
  have ik : i ≠ k := fun h => oc l hl (by rw [h,f])
  have jm : j ≠ m := fun h => oc n hn (by rw [e,h,g])
  have ln : l ≠ n := fun h => ob m hm (by rw [f,h,g])
  rcases triangle_choices cb hi hj hk hl hm hn ij kl mn ik jm ln with
    t | t | t | ⟨t,v⟩ | ⟨t,v⟩ | ⟨t,v⟩
  · subst l
    exact cov.no_common_tip h2 cb hc sub rows hi hj hk hm hn ij ik kl jm.symm ln.symm mn e f g
  · subst n
    exact cov.no_common_tip h2 cb hc sub bac hj hi hm hk hl ij.symm jm mn ik.symm ln kl e.symm g f
  · subst m
    exact cov.no_common_tip h2 cb hc sub cab hl hk hn hi hj kl.symm ln mn.symm ik jm ij f.symm g.symm e
  · subst l k
    exact cov.no_reversal h2 hb hc sub rows e f
  · subst m n
    exact cov.no_reversal h2 hb hc sub bac e.symm g
  · subst n m
    exact cov.no_reversal h2 hb hc sub cab f.symm g.symm

#print axioms triangle_choices
#print axioms DoubleCover.edge
#print axioms no_three_cover

/-- All first coordinates of lifts of p in A × B. -/
def rowSet (A B : Finset G) (p : G) : Finset G :=
  A.filter fun i => ∃ b ∈ B, i*b = p

theorem mem_rowSet : a ∈ rowSet A B p ↔ a ∈ A ∧ ∃ b ∈ B, a*b = p := mem_filter

theorem rowSet_subset : rowSet A B p ⊆ A := filter_subset _ _

theorem Multiple.row_card (h : Multiple A B p) : 2 ≤ #(rowSet A B p) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ne,e,f⟩ := h
  have sub : ({a,c} : Finset G) ⊆ rowSet A B p := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_rowSet.mpr ⟨ha,b,hb,e⟩,mem_rowSet.mpr ⟨hc,d,hd,f⟩⟩
  simpa [ne] using card_le_card sub

/-- A row that contributes a grouped unique pair at the other cut
can have only one repeated cell when there are three middle elements. -/
theorem only_collision (bad : ¬ Triple A B C) (cb : #B = 3) (ha : a ∈ A)
    {r q : G} (hr : r ∈ B*C) (un : UniqueMul A (B*C) a r)
    (pa : a ∈ rowSet A B p) (qa : a ∈ rowSet A B q)
    (mp : Multiple A B p) (mq : Multiple A B q) : p = q := by
  obtain ⟨_,b,hb,rfl⟩ := mem_rowSet.mp pa
  obtain ⟨_,d,hd,rfl⟩ := mem_rowSet.mp qa
  by_contra ne
  have bd : b ≠ d := fun h => ne (by rw [h])
  obtain ⟨i,hi,_,_,j,hj,_,_,ij,_,_,ni,nj⟩ := two_columns bad ha hr un
  have bi : b ≠ i := fun h => ni (h ▸ mp)
  have bj : b ≠ j := fun h => nj (h ▸ mp)
  have di : d ≠ i := fun h => ni (h ▸ mq)
  have dj : d ≠ j := fun h => nj (h ▸ mq)
  have sub : ({b,d,i,j} : Finset G) ⊆ B := by
    simp [insert_subset_iff,singleton_subset_iff,hb,hd,hi,hj]
  have upper := card_le_card sub
  simp [cb,bd,bi,bj,di,dj,ij] at upper

/-- With four rows each prescribed row occurs in an active double.
No restriction is imposed on the number of columns of C. -/
theorem through_row (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (ha : a ∈ A) :
    ∃ p ∈ A*B, ∃ d ∈ C, UniqueMul (A*B) C p d ∧
      ∃ w ∈ A, a ≠ w ∧ rowSet A B p = {a,w} := by
  have cover := no_three_cover h2 cb hc (erase_subset a A)
    (by rw [card_erase_of_mem ha,ca])
  unfold DoubleCover at cover
  push Not at cover
  obtain ⟨p,hp,d,hd,un,n⟩ := cover
  obtain ⟨i,hi,b,hb,j,hj,s,hs,ij,e,f⟩ := multiple_left bad hp hd un
  have pair : i = a ∨ j = a := by
    by_contra! h
    exact n ⟨i,mem_erase.mpr ⟨h.1,hi⟩,b,hb,j,mem_erase.mpr ⟨h.2,hj⟩,s,hs,ij,e,f⟩
  have pi : i ∈ rowSet A B p := mem_rowSet.mpr ⟨hi,b,hb,e⟩
  have pj : j ∈ rowSet A B p := mem_rowSet.mpr ⟨hj,s,hs,f⟩
  have both : ∃ w ∈ rowSet A B p, a ≠ w ∧ a ∈ rowSet A B p := by
    rcases pair with h|h
    · subst i; exact ⟨j,pj,ij,pi⟩
    · subst j; exact ⟨i,pi,ij.symm,pj⟩
  obtain ⟨w,hw,aw,pa⟩ := both
  obtain ⟨wa,t,ht,et⟩ := mem_rowSet.mp hw
  refine ⟨p,hp,d,hd,un,w,wa,aw,?_⟩
  apply Subset.antisymm
  · intro z hz
    by_contra he
    obtain ⟨za,zw⟩ := not_or.mp (by simpa only [mem_insert,mem_singleton] using he :
      ¬(z = a ∨ z = w))
    obtain ⟨h,r,hr,er⟩ := mem_rowSet.mp hz
    exact n ⟨z,mem_erase.mpr ⟨za,h⟩,r,hr,w,mem_erase.mpr ⟨aw.symm,wa⟩,t,ht,zw,er,et⟩
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨pa,hw⟩

/-- Every bad (4,3,r) has two active doubles on disjoint pairs of
rows, even if r is arbitrarily large. -/
theorem four_three_disjoint (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ p ∈ A*B, ∃ c ∈ C, ∃ q ∈ A*B, ∃ d ∈ C,
      UniqueMul (A*B) C p c ∧ UniqueMul (A*B) C q d ∧
      #(rowSet A B p) = 2 ∧ #(rowSet A B q) = 2 ∧
      Disjoint (rowSet A B p) (rowSet A B q) := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,h,r,hr,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty ha (hb.mul hc)
  obtain ⟨p,hp,c,hc',up,w,hw,aw,ep⟩ := through_row h2 bad ca cb hc h
  obtain ⟨q,hq,d,hd,uq,avoid⟩ := avoid_row h2 bad hb hc hw
  have mp := multiple_left bad hp hc' up
  have mq := multiple_left bad hq hd uq
  have nw : w ∉ rowSet A B q := by
    intro ho
    obtain ⟨_,b,hb',e⟩ := mem_rowSet.mp ho
    exact avoid b hb' e
  have na : a ∉ rowSet A B q := by
    intro ho
    have pa : a ∈ rowSet A B p := by simp [ep]
    have e := only_collision bad cb h hr un pa ho mp mq
    exact nw (by rw [← e,ep]; simp)
  have dis : Disjoint (rowSet A B p) (rowSet A B q) := by
    rw [ep,disjoint_left]
    intro z hz hz'
    rcases mem_insert.mp hz with e|e
    · exact na (e ▸ hz')
    · exact nw (mem_singleton.mp e ▸ hz')
  have sz := card_le_card (show rowSet A B p ∪ rowSet A B q ⊆ A from
    union_subset rowSet_subset rowSet_subset)
  rw [card_union_of_disjoint dis,ca] at sz
  have lo := mp.row_card
  have low := mq.row_card
  exact ⟨p,hp,c,hc',q,hq,d,hd,up,uq,by omega,by omega,dis⟩

#print axioms mem_rowSet
#print axioms rowSet_subset
#print axioms Multiple.row_card
#print axioms only_collision
#print axioms through_row
#print axioms four_three_disjoint

end Kourovka.«20.12»

/-!
## Disjoint active collisions at the opposite cut

A three-row cover would contain every edge of a triangle. Row avoidance
rules out a common vertex. These facts guarantee a matching of size two
whenever all active row sets have size two.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C L M : Finset G} {a b c p q : G}

def Active (A B C : Finset G) (p : G) : Prop :=
  p ∈ A*B ∧ ∃ d ∈ C, UniqueMul (A*B) C p d

def TwoEdges (A B C : Finset G) : Prop :=
  ∃ p q, Active A B C p ∧ Active A B C q ∧
    #(rowSet A B p) = 2 ∧ #(rowSet A B q) = 2 ∧
    Disjoint (rowSet A B p) (rowSet A B q)

theorem multiple_of_rows (ha : a ∈ rowSet A B p) (hb : b ∈ rowSet A B p)
    (la : a ∈ L) (lb : b ∈ L) (ab : a ≠ b) : Multiple L B p := by
  obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp ha
  obtain ⟨_,j,hj,f⟩ := mem_rowSet.mp hb
  exact ⟨a,la,i,hi,b,lb,j,hj,ab,e,f⟩

theorem active_avoiding (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (ha : a ∈ A) :
    ∃ p, Active A B C p ∧ a ∉ rowSet A B p := by
  obtain ⟨t,ht,d,hd,un,out⟩ := avoid_row h2 bad hb hc ha
  refine ⟨t,⟨ht,d,hd,un⟩,?_⟩
  intro h
  obtain ⟨_,j,hj,e⟩ := mem_rowSet.mp h
  exact out j hj e

omit [Group G] in
theorem pair_from_member (size : #L = 2) (ha : a ∈ L) : ∃ b, a ≠ b ∧ L = {a,b} := by
  obtain ⟨r,s,ne,eq⟩ := card_eq_two.mp size
  rw [eq] at ha
  rcases mem_insert.mp ha with h|h
  · exact ⟨s,by rw [h]; exact ne,by rw [h,eq]⟩
  · rw [mem_singleton] at h
    exact ⟨r,by rw [h]; exact ne.symm,by rw [h,eq,pair_comm]⟩

/-- The graph of all active doubles has a matching with two edges
when it comprises the entire active family and the middle size is three. -/
theorem matching_of_doubles (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (cb : #B = 3) (hc : C.Nonempty)
    (size : ∀ p, Active A B C p → #(rowSet A B p) = 2) : TwoEdges A B C := by
  by_contra notwo
  have meet {p q : G} (h : Active A B C p) (k : Active A B C q) :
      ∃ z ∈ rowSet A B p, z ∈ rowSet A B q := by
    apply not_disjoint_iff.mp
    exact fun hd => notwo ⟨p,q,h,k,size _ h,size _ k,hd⟩
  have hb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,hp,d,hd,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (ha.mul hb) hc
  have ep : Active A B C p := ⟨hp,d,hd,un⟩
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp (size p ep)
  have ax : a ∈ A := rowSet_subset (A := A) (B := B) (p := p) (by simp [pair])
  have bx : b ∈ A := rowSet_subset (A := A) (B := B) (p := p) (by simp [pair])
  obtain ⟨q,eq,qa⟩ := active_avoiding h2 bad hb hc ax
  obtain ⟨r,er,rb⟩ := active_avoiding h2 bad hb hc bx
  have qb : b ∈ rowSet A B q := by
    obtain ⟨z,hz,h⟩ := meet ep eq
    simp only [pair,mem_insert,mem_singleton] at hz
    rcases hz with s|s
    · exact (qa (s ▸ h)).elim
    · exact s ▸ h
  obtain ⟨c,bc,other⟩ := pair_from_member (size q eq) qb
  have ac : a ≠ c := fun e => qa (by simp [e,other])
  have cx : c ∈ A := rowSet_subset (A := A) (B := B) (p := q) (by simp [other])
  have third : rowSet A B r = {a,c} := by
    obtain ⟨u,hu,h⟩ := meet ep er
    obtain ⟨v,hv,k⟩ := meet eq er
    simp only [pair,mem_insert,mem_singleton] at hu
    simp only [other,mem_insert,mem_singleton] at hv
    have first : u = a := hu.resolve_right (fun e => rb (e ▸ h))
    have second : v = c := hv.resolve_left (fun e => rb (e ▸ k))
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨first ▸ h,second ▸ k⟩
    · simp [size r er,ac]
  have incl : ({a,b,c} : Finset G) ⊆ A := by
    simp [insert_subset_iff,singleton_subset_iff,ax,bx,cx]
  apply no_three_cover h2 cb hc incl (by simp [ab,ac,bc])
  intro t ht s hs ut
  have et : Active A B C t := ⟨ht,s,hs,ut⟩
  have both {z : G} {i j : G} (ez : Active A B C z)
      (e : rowSet A B z = {i,j}) : i ∈ rowSet A B t ∨ j ∈ rowSet A B t := by
    obtain ⟨v,hv,h⟩ := meet ez et
    simp only [e,mem_insert,mem_singleton] at hv
    rcases hv with f|f
    · exact .inl (f ▸ h)
    · exact .inr (f ▸ h)
  rcases both ep pair with pa|pb
  · rcases both eq other with qb'|qc
    · exact multiple_of_rows pa qb' (by simp) (by simp) ab
    · exact multiple_of_rows pa qc (by simp) (by simp) ac
  · rcases both er third with ra|rc
    · exact multiple_of_rows ra pb (by simp) (by simp) ab
    · exact multiple_of_rows pb rc (by simp) (by simp) bc

/-- A collision in every AB row ensures that a unique grouped product
at A,BC can use at most two middle entries. Applied after inversion,
this bounds the whole active row set on the other side. -/
theorem opposite_doubles (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (act : Active C⁻¹ B⁻¹ A⁻¹ p) :
    #(rowSet C⁻¹ B⁻¹ p) = 2 := by
  obtain ⟨hp,d,hd,un⟩ := act
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun t => bad (reverse_triple t)
  have low := (multiple_left rev hp hd un).row_card
  obtain ⟨a,ha,rfl⟩ := mem_inv.mp hd
  obtain ⟨t,ht,y,hy,ut,w,_,_,e⟩ := through_row h2 bad ca cb hc ha
  obtain ⟨_,b,hb,rfl⟩ := mem_rowSet.mp (show a ∈ rowSet A B t by simp [e])
  obtain ⟨i,hi,j,hj,ne,eq⟩ := (multiple_left bad ht hy ut).other
  have out : ∀ s ∈ C⁻¹, s*b⁻¹ ≠ p := by
    intro s hs ess
    have h : s*j⁻¹*i⁻¹ = p*a⁻¹ := by
      rw [← ess, mul_assoc,← mul_inv_rev,eq,mul_inv_rev,← mul_assoc]
    exact ne (inv_injective (un (mul_mem_mul hs (inv_mem_inv hj)) (inv_mem_inv hi) h).2.symm)
  have bound : #(rowSet C⁻¹ B⁻¹ p) ≤ #((B⁻¹).erase b⁻¹) := by
    apply card_le_card_of_injOn (fun s => s⁻¹*p)
    · intro s h
      obtain ⟨hs,k,hk,rfl⟩ := mem_rowSet.mp h
      change s⁻¹*(s*k) ∈ (B⁻¹).erase b⁻¹
      rw [inv_mul_cancel_left]
      exact mem_erase.mpr ⟨fun h => out s hs (by rw [h]),hk⟩
    · intro i _ j _ eq
      exact inv_injective (mul_right_cancel eq)
  rw [card_erase_of_mem (inv_mem_inv hb),card_inv,cb] at bound
  omega

/-- Both disjoint markings exist simultaneously, for any last size. -/
theorem both_disjoint (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    TwoEdges A B C ∧ TwoEdges C⁻¹ B⁻¹ A⁻¹ := by
  obtain ⟨p,hp,c,hc',q,hq,d,hd,up,uq,cp,cq,dis⟩ := four_three_disjoint h2 bad ca cb hc
  refine ⟨⟨p,q,⟨hp,c,hc',up⟩,⟨hq,d,hd,uq⟩,cp,cq,dis⟩,?_⟩
  exact matching_of_doubles h2 (fun h => bad (reverse_triple h)) hc.inv
    (by rw [card_inv,cb]) (card_pos.mp (by rw [card_inv,ca]; decide))
    (fun _ h => opposite_doubles h2 bad ca cb hc h)

#print axioms multiple_of_rows
#print axioms active_avoiding
#print axioms pair_from_member
#print axioms matching_of_doubles
#print axioms opposite_doubles
#print axioms both_disjoint

end Kourovka.«20.12»

/-!
## The whole first collision graph at sizes four and three

Two different rows of a bad triple with three middle letters can meet
in at most one product. With four rows at most one edge can lie outside
the forced perfect matching, even counting inactive collisions.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C D : Finset G} {a b c i j k l p q r s : G}

omit [DecidableEq G] in
theorem triple_of_witness
    (h : ∃ g, ∃! w : Fin 3 → G, (w 0 ∈ A ∧ w 1 ∈ B ∧ w 2 ∈ C) ∧
        (List.ofFn w).prod = g) : Triple A B C := by
  obtain ⟨g,w,⟨⟨ha,hb,hc⟩,hg⟩,hu⟩ := h
  refine ⟨w 0,ha,w 1,hb,w 2,hc,?_⟩
  intro x hx y hy z hz e
  have he : (![x,y,z] : Fin 3 → G) = w := by
    apply hu
    refine ⟨⟨hx,hy,hz⟩,?_⟩
    rw [← hg]
    simpa [List.ofFn_succ,mul_assoc] using e
  exact ⟨congrFun he 0,congrFun he 1,congrFun he 2⟩

/-- A two-step chain of letters under one nontrivial left shift is
impossible in a bad triple with exactly three middle letters. -/
theorem no_letter_chain (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (cb : #B = 3) (hc : C.Nonempty)
    (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (ne : s ≠ 1)
    (e : s*i = j) (f : s*j = k) : False := by
  have ij : i ≠ j := fun h => ne (mul_right_cancel ((e.trans h.symm).trans (one_mul i).symm))
  have jk : j ≠ k := fun h => ne (mul_right_cancel ((f.trans h.symm).trans (one_mul j).symm))
  have ik : i ≠ k := by
    intro h
    have sq : s*s = 1 := by
      suffices hh : s*s*i = 1*i from mul_right_cancel hh
      rw [mul_assoc,e,f,one_mul,h]
    obtain ⟨t,ht,out⟩ := shift_exit h2 ne (show ({1,s} : Finset G).Nonempty by simp)
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> exact out (by simp [sq])
  have form : B = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,singleton_subset_iff,hi,hj,hk]
    · simp [ij,ik,jk,cb]
  have cov : DoubleCover A B C A := fun _ hp _ hd u => multiple_left bad hp hd u
  have trans := cov.normalize 1 i
  have mid : B.image (· * i⁻¹) = {1,s,s*s} := by
    have ej : j*i⁻¹ = s := by rw [← e,mul_inv_cancel_right]
    have ek : k*i⁻¹ = s*s := by rw [← f,mul_assoc,ej]
    simp [form,ej,ek]
  rw [mid] at trans
  apply trans.bad (Subset.refl _)
  let X : Finset G := {1,s}
  apply triple_of_witness
  apply commuting_squares h2 (ha.image _) (hc.image _) (show X.Nonempty by simp [X])
  · have x : (1 : G) ∈ X := by simp [X]
    have y : s ∈ X := by simp [X]
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨by simpa using mul_mem_mul x x,by simpa using mul_mem_mul x y,mul_mem_mul y y⟩
  · intro a h
    simp only [X,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp
  · intro a h b t
    simp only [X,mem_insert,mem_singleton] at h t
    rcases h with rfl|rfl <;> rcases t with rfl|rfl <;> simp

/-- The entire row incidence graph is simple when the middle size is three. -/
theorem one_intersection (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (cb : #B = 3) (hc : C.Nonempty) (ab : a ≠ b)
    (ap : a ∈ rowSet A B p) (bp : b ∈ rowSet A B p)
    (aq : a ∈ rowSet A B q) (bq : b ∈ rowSet A B q) : p = q := by
  obtain ⟨ha,i,hi,e⟩ := mem_rowSet.mp ap
  obtain ⟨_,j,hj,f⟩ := mem_rowSet.mp bp
  obtain ⟨_,k,hk,g⟩ := mem_rowSet.mp aq
  obtain ⟨_,l,hl,h⟩ := mem_rowSet.mp bq
  by_contra pq
  let t := b⁻¹*a
  have ne : t ≠ 1 := fun w => ab (inv_mul_eq_one.mp w).symm
  have ij : t*i = j := by unfold t; rw [mul_assoc,e,← f,inv_mul_cancel_left]
  have kl : t*k = l := by unfold t; rw [mul_assoc,g,← h,inv_mul_cancel_left]
  have di : i ≠ j := fun w => ab (mul_right_cancel (by rw [w] at e; exact e.trans f.symm))
  have dk : k ≠ l := fun w => ab (mul_right_cancel (by rw [w] at g; exact g.trans h.symm))
  have ik : i ≠ k := fun w => pq (by rw [← e,w,g])
  have jl : j ≠ l := fun w => pq (by rw [← f,w,h])
  have either : j = k ∨ l = i := by
    obtain ⟨x,y,z,_,_,_,form⟩ := card_eq_three.mp cb
    simp only [form,mem_insert,mem_singleton] at hi hj hk hl
    grind only
  rcases either with rfl | rfl
  · exact no_letter_chain h2 bad ⟨a,ha⟩ cb hc hi hj hl ne ij kl
  · exact no_letter_chain h2 bad ⟨a,ha⟩ cb hc hk hi hj ne kl ij

#print axioms triple_of_witness
#print axioms no_letter_chain
#print axioms one_intersection

/-- First coordinates of unique pairs for A, BC. -/
def Available (A B C : Finset G) (a : G) : Prop :=
  a ∈ A ∧ ∃ q ∈ B*C, UniqueMul A (B*C) a q

/-- All unique pairs with a given first coordinate have the same
two possible middle letters, and a fixed two-sided left neighbor. -/
theorem row_direction (bad : ¬ Triple A B C) (cb : #B = 3)
    (ha : a ∈ A) (hb : b ∈ B) (hit : Multiple A B (a*b)) :
    ∃ s : G, s ≠ 1 ∧ ∀ q ∈ B*C, UniqueMul A (B*C) a q →
      s*(a*q) ∈ A*(B*C) ∧ s⁻¹*(a*q) ∈ A*(B*C) := by
  obtain ⟨i,hi,j,hj,ij,_,_,other⟩ := other_two cb hb
  let t := a*j*i⁻¹*a⁻¹
  have e : t*(a*i) = a*j := by unfold t; group
  have f : t⁻¹*(a*j) = a*i := by rw [← e,inv_mul_cancel_left]
  have ne : t ≠ 1 := fun w => ij (mul_left_cancel (by rw [w,one_mul] at e; exact e))
  refine ⟨t,ne,?_⟩
  intro q hq u
  obtain ⟨v,hv,c,hc,w,hw,d,hd,vw,g,h,ov,ow⟩ := two_columns bad ha hq u
  have v1 := other v hv (fun h => ov (h.symm ▸ hit))
  have w1 := other w hw (fun h => ow (h.symm ▸ hit))
  have lifts : ∃ r ∈ C, ∃ s ∈ C, i*r = q ∧ j*s = q := by
    rcases v1 with rfl|rfl <;> rcases w1 with rfl|rfl
    · exact (vw rfl).elim
    · exact ⟨c,hc,d,hd,g,h⟩
    · exact ⟨d,hd,c,hc,h,g⟩
    · exact (vw rfl).elim
  obtain ⟨r,hr,s,hs,gr,gs⟩ := lifts
  constructor
  · rw [← gr,← mul_assoc a,← mul_assoc t,e,mul_assoc a]
    exact mul_mem_mul ha (mul_mem_mul hj hr)
  · rw [← gs,← mul_assoc a,← mul_assoc t⁻¹,f,mul_assoc a]
    exact mul_mem_mul ha (mul_mem_mul hi hs)

/-- There must be two available rows, regardless of the size of C. -/
theorem two_available (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ a b, a ≠ b ∧ Available A B C a ∧ Available A B C b := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,h,q,hq,u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty ha (hb.mul hc)
  obtain ⟨p,hp,c,hc',up,w,_,_,pair⟩ := through_row h2 bad ca cb hc h
  obtain ⟨_,i,hi,ei⟩ := mem_rowSet.mp (show a ∈ rowSet A B p by simp [pair])
  have mp := multiple_left bad hp hc' up
  rw [← ei] at mp
  obtain ⟨s,ne,dir⟩ := row_direction bad cb h hi mp
  obtain ⟨b,k,r,hr,v,miss,_⟩ := directional_unique h2 ha (hb.mul hc) ne ne
  refine ⟨a,b,?_,⟨h,q,hq,u⟩,⟨k,r,hr,v⟩⟩
  rintro rfl
  exact miss.elim (· (dir _ hr v).1) (· (dir _ hr v).2)

#print axioms row_direction
#print axioms two_available

/-- The forced pair of disjoint doubles. -/
structure Marking (A B C : Finset G) (p q : G) : Prop where
  first : Active A B C p
  second : Active A B C q
  left : #(rowSet A B p) = 2
  right : #(rowSet A B q) = 2
  disjoint : Disjoint (rowSet A B p) (rowSet A B q)

theorem Marking.symm (d : Marking A B C p q) : Marking A B C q p :=
  ⟨d.second,d.first,d.right,d.left,d.disjoint.symm⟩

theorem marking_exists (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ p q, Marking A B C p q := by
  obtain ⟨p,q,h⟩ := (both_disjoint h2 bad ca cb hc).1
  exact ⟨p,q,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem Active.multiple (h : Active A B C p) (bad : ¬ Triple A B C) : Multiple A B p := by
  obtain ⟨hp,c,hc,u⟩ := h
  exact multiple_left bad hp hc u

theorem Marking.partition (d : Marking A B C p q) (ca : #A = 4) :
    rowSet A B p ∪ rowSet A B q = A := by
  apply eq_of_subset_of_card_le (union_subset rowSet_subset rowSet_subset)
  rw [card_union_of_disjoint d.disjoint,d.left,d.right,ca]

theorem Marking.extra_outside (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (ax : Available A B C a) : a ∉ rowSet A B r := by
  obtain ⟨ha,u,hu,un⟩ := ax
  intro ar
  rw [← d.partition ca] at ha
  rcases mem_union.mp ha with h|h
  · exact rp (only_collision bad cb (rowSet_subset ar) hu un ar h hr (d.first.multiple bad))
  · exact rq (only_collision bad cb (rowSet_subset ar) hu un ar h hr (d.second.multiple bad))

theorem Marking.extra_rows (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (ax : Available A B C a) (bx : Available A B C b) (ab : a ≠ b) :
    rowSet A B r = (A.erase a).erase b := by
  apply eq_of_subset_of_card_le
  · intro z hz
    have za : z ≠ a := fun e => d.extra_outside bad ca cb hr rp rq ax (e ▸ hz)
    have zb : z ≠ b := fun e => d.extra_outside bad ca cb hr rp rq bx (e ▸ hz)
    exact mem_erase.mpr ⟨zb,mem_erase.mpr ⟨za,rowSet_subset hz⟩⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,bx.1⟩),card_erase_of_mem ax.1,ca]
    exact hr.row_card

/-- Every multiple prefix is a double, including inactive ones. -/
theorem first_doubles (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (hr : Multiple A B r) :
    #(rowSet A B r) = 2 := by
  obtain ⟨p,q,d⟩ := marking_exists h2 bad ca cb hc
  by_cases rp : r = p
  · rw [rp,d.left]
  by_cases rq : r = q
  · rw [rq,d.right]
  obtain ⟨a,b,ab,ax,bx⟩ := two_available h2 bad ca cb hc
  rw [d.extra_rows bad ca cb hr rp rq ax bx ab,card_erase_of_mem (mem_erase.mpr ⟨ab.symm,bx.1⟩),
    card_erase_of_mem ax.1,ca]

/-- At most one extra collision beyond the two marked edges. -/
theorem Marking.unique_extra (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (hr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (hs : Multiple A B s) (sp : s ≠ p) (sq : s ≠ q) : r = s := by
  obtain ⟨a,b,ab,ax,bx⟩ := two_available h2 bad ca cb hc
  have eq := (d.extra_rows bad ca cb hr rp rq ax bx ab).trans
    (d.extra_rows bad ca cb hs sp sq ax bx ab).symm
  obtain ⟨i,hi,k,hk,j,hj,l,hl,ij,e,f⟩ := hr
  have ir := mem_rowSet.mpr ⟨hi,k,hk,e⟩
  have jr := mem_rowSet.mpr ⟨hj,l,hl,f⟩
  exact one_intersection h2 bad cb hc ij ir jr (eq ▸ ir) (eq ▸ jr)

#print axioms Marking.symm
#print axioms marking_exists
#print axioms Active.multiple
#print axioms Marking.partition
#print axioms Marking.extra_outside
#print axioms Marking.extra_rows
#print axioms first_doubles
#print axioms Marking.unique_extra

/-- An extra edge has one endpoint in each of the marked pairs. -/
theorem Marking.crosses (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (hr : Multiple A B r) (rp : r ≠ p) : ∃ z ∈ rowSet A B q, z ∈ rowSet A B r := by
  obtain ⟨i,hi,k,hk,j,hj,l,hl,ij,e,f⟩ := hr
  have ir := mem_rowSet.mpr ⟨hi,k,hk,e⟩
  have jr := mem_rowSet.mpr ⟨hj,l,hl,f⟩
  rw [← d.partition ca] at hi hj
  rcases mem_union.mp hi with h|h
  · rcases mem_union.mp hj with g|g
    · exact (rp (one_intersection h2 bad cb hc ij ir jr h g)).elim
    · exact ⟨_,g,jr⟩
  · exact ⟨_,h,ir⟩

/-- One row in the second marked pair occurs in every multiple label
except the first one. -/
theorem Marking.pivot (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ z ∈ rowSet A B q, ∀ r, Multiple A B r → r ≠ p → z ∈ rowSet A B r := by
  by_cases extra : ∃ r, Multiple A B r ∧ r ≠ p ∧ r ≠ q
  · obtain ⟨r,hr,rp,rq⟩ := extra
    obtain ⟨z,hz,hit⟩ := d.crosses h2 bad ca cb hc hr rp
    refine ⟨z,hz,?_⟩
    intro s hs sp
    by_cases sq : s = q
    · rwa [sq]
    · rwa [d.unique_extra h2 bad ca cb hc hs sp sq hr rp rq]
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(rowSet A B q) by rw [d.right]; decide)
    refine ⟨z,hz,?_⟩
    intro s hs sp
    have sq : s = q := by by_contra ne; exact extra ⟨s,hs,sp,ne⟩
    rwa [sq]

/-- Each marked prefix is forced, with two different last coordinates,
even after arbitrary nonempty right padding. -/
theorem Marking.survives (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (hd : D.Nonempty) :
    ∃ i ∈ C*D, ∃ j ∈ C*D, i ≠ j ∧ UniqueMul (A*B) (C*D) p i ∧
      UniqueMul (A*B) (C*D) p j := by
  obtain ⟨z,hz,pivot⟩ := d.pivot h2 bad ca cb hc
  have hb : B.Nonempty := card_pos.mp (by omega)
  have pad := bad_right_pad bad D
  have pin {r i : G} (mem : (r,i) ∈ grouped A B (C*D)) (out : avoids B z (r,i)) : r = p := by
    obtain ⟨hr,hi,un⟩ := mem_grouped.mp mem
    by_contra ne
    obtain ⟨_,b,hb',e⟩ := mem_rowSet.mp (pivot r (multiple_left pad hr hi un) ne)
    exact out b hb' e
  obtain ⟨⟨r,i⟩,hr,⟨s,j⟩,hs,ne,or',os⟩ := two_avoiding h2 pad hb (hc.mul hd) (rowSet_subset hz)
  have er := pin hr or'
  have es := pin hs os
  subst r s
  obtain ⟨_,hi,ui⟩ := mem_grouped.mp hr
  obtain ⟨_,hj,uj⟩ := mem_grouped.mp hs
  exact ⟨_,hi,_,hj,fun e => ne (by rw [e]),ui,uj⟩

#print axioms Marking.crosses
#print axioms Marking.pivot
#print axioms Marking.survives

/-- If the marked pairs both have the same direction, a missing
forward neighbor of a double forces a second extra collision. -/
theorem Marking.shift_closed (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (first : rowSet A B p = {a,s*a}) (second : rowSet A B q = {b,s*b})
    (hr : Multiple A B r) : s*r ∈ A*B := by
  by_contra out
  have ap : a ∈ rowSet A B p := by simp [first]
  have bq : b ∈ rowSet A B q := by simp [second]
  have ax : s*a ∈ A := rowSet_subset (p := p) (B := B) (by simp [first])
  have bx : s*b ∈ A := rowSet_subset (p := q) (B := B) (by simp [second])
  have ab : a ≠ b := fun e => disjoint_left.mp d.disjoint (e ▸ ap) bq
  have ss : s ≠ 1 := by
    intro e
    have ct := d.left
    simp [first,e] at ct
  have skip {t : G} (h : s*t ∈ A) : t ∉ rowSet A B r := by
    intro tr
    obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp tr
    apply out
    rw [← e,← mul_assoc]
    exact mul_mem_mul h hi
  have rp : r ≠ p := fun e => skip ax (e.symm ▸ ap)
  have rq : r ≠ q := fun e => skip bx (e.symm ▸ bq)
  have back {t w : G} (pair : rowSet A B w = {t,s*t})
      (meet : ∃ z ∈ rowSet A B w, z ∈ rowSet A B r) : t ∈ rowSet A B (s⁻¹*r) := by
    obtain ⟨z,hz,zr⟩ := meet
    have ta : t ∈ A := rowSet_subset (B := B) (p := w) (by simp [pair])
    have tx : s*t ∈ A := rowSet_subset (B := B) (p := w) (by simp [pair])
    have ze : z = s*t := by
      rw [pair,mem_insert,mem_singleton] at hz
      exact hz.resolve_left fun h => skip tx (h ▸ zr)
    obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp zr
    refine mem_rowSet.mpr ⟨ta,i,hi,?_⟩
    rw [← e,ze,mul_assoc s,inv_mul_cancel_left]
  have ar := back first (d.symm.crosses h2 bad ca cb hc hr rq)
  have br := back second (d.crosses h2 bad ca cb hc hr rp)
  have hs := multiple_of_rows ar br (rowSet_subset ap) (rowSet_subset bq) ab
  have mp : s⁻¹*r ≠ p := fun e => disjoint_left.mp d.disjoint (e ▸ br) bq
  have mq : s⁻¹*r ≠ q := fun e => disjoint_left.mp d.disjoint ap (e ▸ ar)
  have eq := d.unique_extra h2 bad ca cb hc hs mp mq hr rp rq
  exact inv_ne_one.mpr ss (mul_right_cancel (eq.trans (one_mul r).symm))

/-- The two disjoint marked directions must differ up to inversion.
The orientation of either marked pair is arbitrary. -/
theorem Marking.different_directions (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (first : rowSet A B p = {a,s*a}) (second : rowSet A B q = {b,s*b}) : False := by
  have ne : s ≠ 1 := by
    intro e
    have ct := d.left
    simp [first,e] at ct
  have ia : rowSet A B p = {s*a,s⁻¹*(s*a)} := by rw [inv_mul_cancel_left,first,pair_comm]
  have ib : rowSet A B q = {s*b,s⁻¹*(s*b)} := by rw [inv_mul_cancel_left,second,pair_comm]
  obtain ⟨r,hr,c,hc',un,miss⟩ := left_gap h2 ⟨p,d.first.1⟩ hc ne
  have mult := multiple_left bad hr hc' un
  exact miss.elim (· (d.shift_closed h2 bad ca cb hc first second mult))
    (· (d.shift_closed h2 bad ca cb hc ia ib mult))

#print axioms Marking.shift_closed
#print axioms Marking.different_directions

end Kourovka.«20.12»

/-!
## The missing middle letter

A double uses two middle letters. At the other cut, any collision
through an available last entry must use the omitted letter.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X Y : Finset G} {a b c i j k p q r s z : G}

/-- Exactly one of the three middle letters is missing at the double p. -/
def Omitted (A B : Finset G) (p i : G) : Prop :=
  i ∈ B ∧ ∀ b ∈ B, (∃ a ∈ A, a*b = p) ↔ b ≠ i

/-- In row z only the cell at i can have a second lift. -/
def RestrictedRow (A B : Finset G) (z i : G) : Prop :=
  ∀ r, Multiple A B r → z ∈ rowSet A B r → z*i = r

omit [Group G] in
theorem one_remaining (cb : #B = 3) (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ha : a ∈ B) (hb : b ∈ B) (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j) :
    a = b := by
  obtain ⟨x,y,t,_,_,_,eq⟩ := card_eq_three.mp cb
  simp only [eq,mem_insert,mem_singleton] at hi hj ha hb
  grind only

omit [Group G] in
theorem third_letter (cb : #B = 3) (hi : i ∈ B) (_hj : j ∈ B) (_ij : i ≠ j) :
    ∃ k ∈ B, k ≠ i ∧ k ≠ j := by
  obtain ⟨a,ha,b,hb,ab,ai,bi,_⟩ := other_two cb hi
  by_cases aj : a = j
  · exact ⟨b,hb,bi,by rw [← aj]; exact ab.symm⟩
  · exact ⟨a,ha,ai,aj⟩

theorem omitted_of_double (cb : #B = 3) (size : #(rowSet A B p) = 2) :
    ∃ i, Omitted A B p i := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp size
  obtain ⟨ha,i,hi,e⟩ := mem_rowSet.mp (show a ∈ rowSet A B p by simp [eq])
  obtain ⟨hb,j,hj,f⟩ := mem_rowSet.mp (show b ∈ rowSet A B p by simp [eq])
  have ij : i ≠ j := fun h => ab (mul_right_cancel ((congrArg (a * ·) h.symm).trans
    (e.trans f.symm)))
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb hi hj ij
  refine ⟨k,hk,?_⟩
  intro t ht
  constructor
  · rintro ⟨v,hv,g⟩ rfl
    have h : v ∈ rowSet A B p := mem_rowSet.mpr ⟨hv,t,ht,g⟩
    rw [eq,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ki (mul_left_cancel (g.trans e.symm))
    · exact kj (mul_left_cancel (g.trans f.symm))
  · intro ne
    by_cases ti : t = i
    · exact ⟨a,ha,by rw [ti,e]⟩
    · have tj := one_remaining cb hk hi ki ht hj ne ti kj.symm ij.symm
      exact ⟨b,hb,by rw [tj,f]⟩

theorem Omitted.excludes (op : Omitted A B p i) (ha : a ∈ rowSet A B p) :
    a*i ≠ p := by
  intro e
  exact ((op.2 i op.1).mp ⟨a,rowSet_subset ha,e⟩) rfl

/-- Switching a repeated cell at BC would change the last entry. -/
theorem Omitted.restrict (op : Omitted A B p i) (_hc : c ∈ C)
    (un : UniqueMul (A*B) C p c) : RestrictedRow C⁻¹ B⁻¹ c⁻¹ i⁻¹ := by
  intro r mr hr
  obtain ⟨_,v,hv,eq⟩ := mem_rowSet.mp hr
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hv
  by_cases bi : b = i
  · rwa [bi] at eq
  obtain ⟨a,ha,e⟩ := (op.2 b hb).mpr bi
  rw [← eq] at mr
  obtain ⟨d,hd,t,ht,cd,f⟩ := mr.other
  obtain ⟨w,hw,rfl⟩ := mem_inv.mp hd
  obtain ⟨x,hx,rfl⟩ := mem_inv.mp ht
  have h : x*w = b*c := inv_injective (by rw [mul_inv_rev,mul_inv_rev,f])
  have h' : a*x*w = p*c := by rw [mul_assoc,h,← mul_assoc,e]
  exact (cd (congrArg Inv.inv (un (mul_mem_mul ha hx) hw h').2.symm)).elim

/-- Two inverse columns are restricted for each marked double. -/
theorem Marking.restrict_two (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3)
    (hc : C.Nonempty) (op : Omitted A B p i) :
    ∃ X ⊆ C⁻¹, #X = 2 ∧ ∀ z ∈ X, RestrictedRow C⁻¹ B⁻¹ z i⁻¹ := by
  have pin := d.survives h2 bad ca cb hc (show (1 : Finset G).Nonempty from ⟨1,mem_singleton_self _⟩)
  rw [mul_one] at pin
  obtain ⟨a,ha,b,hb,ab,u,v⟩ := pin
  refine ⟨{a⁻¹,b⁻¹},by simp [insert_subset_iff,singleton_subset_iff,ha,hb],by simp [ab],?_⟩
  intro z hz
  rw [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact op.restrict ha u
  · exact op.restrict hb v

#print axioms one_remaining
#print axioms third_letter
#print axioms omitted_of_double
#print axioms Omitted.excludes
#print axioms Omitted.restrict
#print axioms Marking.restrict_two

/-- If the right double omits the same letter as p, the corresponding
first row has to be the row of q marked by this letter. -/
theorem Marking.pin_opposite (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (ca : #A = 4) (op : Omitted A B p i) (om : Omitted C⁻¹ B⁻¹ r i⁻¹)
    (ha : a ∈ A⁻¹) (u : UniqueMul (C⁻¹*B⁻¹) A⁻¹ r a) :
    a⁻¹ ∈ rowSet A B q ∧ a⁻¹*i = q := by
  have pin := om.restrict ha u
  rw [inv_inv,inv_inv,inv_inv] at pin
  have ax : a⁻¹ ∈ A := by simpa using inv_mem_inv ha
  rw [← d.partition ca] at ax
  rcases mem_union.mp ax with hp|hq
  · exact (op.excludes hp (pin p (d.first.multiple bad) hp)).elim
  · exact ⟨hq,pin q (d.second.multiple bad) hq⟩

/-- The repeated marking on the left excludes this letter pair on the
right, with no bound on the last size. -/
theorem Marking.no_shared_omission (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (ca : #A = 4) (op : Omitted A B p i) (oq : Omitted A B q i)
    (act : Active C⁻¹ B⁻¹ A⁻¹ r) : ¬ Omitted C⁻¹ B⁻¹ r i⁻¹ := by
  intro om
  obtain ⟨_,a,ha,u⟩ := act
  obtain ⟨aq,e⟩ := d.pin_opposite bad ca op om ha u
  exact oq.excludes aq e

/-- At most one last entry gives a unique grouped pair at this label. -/
def AtMostOne (A B C : Finset G) (p : G) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, UniqueMul (A*B) C p i → UniqueMul (A*B) C p j → i = j

theorem Marking.shared_omission (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (ca : #A = 4) (op : Omitted A B p i) (om : Omitted C⁻¹ B⁻¹ r i⁻¹) :
    AtMostOne C⁻¹ B⁻¹ A⁻¹ r := by
  intro a ha b hb u v
  have e := (d.pin_opposite bad ca op om ha u).2
  have f := (d.pin_opposite bad ca op om hb v).2
  exact inv_injective (mul_right_cancel (e.trans f.symm))

/-- Avoiding one vertex of q produces an edge different from both
marked ones if p contributes at most one unique output. -/
theorem Marking.third_avoiding (_d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty)
    (one : AtMostOne A B C p) (hz : z ∈ rowSet A B q) :
    ∃ r, Active A B C r ∧ r ≠ p ∧ r ≠ q ∧ z ∉ rowSet A B r := by
  obtain ⟨⟨r,i⟩,hr,⟨s,j⟩,hs,ne,orr,oss⟩ := two_avoiding h2 bad hb hc (rowSet_subset hz)
  have use_pair {t a : G} (ht : (t,a) ∈ grouped A B C) (out : avoids B z (t,a))
      (tp : t ≠ p) : Active A B C t ∧ t ≠ p ∧ t ≠ q ∧ z ∉ rowSet A B t := by
    obtain ⟨h,ha,un⟩ := mem_grouped.mp ht
    have nt : z ∉ rowSet A B t := by
      intro h'
      obtain ⟨_,k,hk,e⟩ := mem_rowSet.mp h'
      exact out k hk e
    exact ⟨⟨h,a,ha,un⟩,tp,fun e => nt (e.symm ▸ hz),nt⟩
  by_cases rp : r = p
  · subst r
    refine ⟨s,use_pair hs oss ?_⟩
    intro sp
    subst s
    obtain ⟨_,hi,u⟩ := mem_grouped.mp hr
    obtain ⟨_,hj,v⟩ := mem_grouped.mp hs
    exact ne (by rw [one _ hi _ hj u v])
  · exact ⟨r,use_pair hr orr rp⟩

#print axioms Marking.pin_opposite
#print axioms Marking.no_shared_omission
#print axioms Marking.shared_omission
#print axioms Marking.third_avoiding

omit [Group G] in
/-- Each point belongs to at most two of these four sets. -/
theorem four_set_bound {V K : Finset G} (vx : V ⊆ A) (kx : K ⊆ A) (xx : X ⊆ A)
    (yx : Y ⊆ A) (h : Disjoint (X ∩ Y) (V ∪ K)) (g : Disjoint (V ∩ K) (X ∪ Y)) :
    #X + #Y + #V + #K ≤ 2 * #A := by
  have u := card_le_card (union_subset (inter_subset_left.trans xx) (union_subset vx kx) :
    X ∩ Y ∪ (V ∪ K) ⊆ A)
  have v := card_le_card (union_subset (inter_subset_left.trans vx) (union_subset xx yx) :
    V ∩ K ∪ (X ∪ Y) ⊆ A)
  rw [card_union_of_disjoint h] at u
  rw [card_union_of_disjoint g] at v
  have x := card_union_add_card_inter X Y
  have y := card_union_add_card_inter V K
  omega

/-- Count the union of the supports of any family of extra multiple labels.
There is no size assumption on A here. -/
theorem Marking.support_bound {K : Finset G} (d : Marking A B C p q)
    (bad : ¬ Triple A B C) (ij : i ≠ j)
    (xs : X ⊆ A) (ys : Y ⊆ A)
    (rx : ∀ z ∈ X, RestrictedRow A B z i) (ry : ∀ z ∈ Y, RestrictedRow A B z j)
    (extra : ∀ z ∈ K, ∃ r, Multiple A B r ∧ r ≠ p ∧ r ≠ q ∧ z ∈ rowSet A B r) :
    #X + #Y + 4 + #K ≤ 2 * #A := by
  let V := rowSet A B p ∪ rowSet A B q
  have vs : V ⊆ A := union_subset rowSet_subset rowSet_subset
  have ks : K ⊆ A := by
    intro z hz
    obtain ⟨_,_,_,_,h⟩ := extra z hz
    exact rowSet_subset h
  have mark {z : G} (hz : z ∈ V) :
      ∃ r, Multiple A B r ∧ (r = p ∨ r = q) ∧ z ∈ rowSet A B r := by
    rcases mem_union.mp hz with h|h
    · exact ⟨p,d.first.multiple bad,.inl rfl,h⟩
    · exact ⟨q,d.second.multiple bad,.inr rfl,h⟩
  have h : Disjoint (X ∩ Y) (V ∪ K) := by
    rw [disjoint_left]
    intro z both hz
    obtain ⟨zx,zy⟩ := mem_inter.mp both
    have conflict {r : G} (mr : Multiple A B r) (zr : z ∈ rowSet A B r) : False :=
      ij (mul_left_cancel ((rx z zx r mr zr).trans (ry z zy r mr zr).symm))
    rcases mem_union.mp hz with z1|z2
    · obtain ⟨r,mr,_,zr⟩ := mark z1
      exact conflict mr zr
    · obtain ⟨r,mr,_,_,zr⟩ := extra z z2
      exact conflict mr zr
  have g : Disjoint (V ∩ K) (X ∪ Y) := by
    rw [disjoint_left]
    intro z both hz
    obtain ⟨zv,zk⟩ := mem_inter.mp both
    obtain ⟨r,mr,eq,zr⟩ := mark zv
    obtain ⟨t,mt,tp,tq,zt⟩ := extra z zk
    have conflict {b : G} (atb : RestrictedRow A B z b) : False := by
      have tr := (atb _ mt zt).symm.trans (atb _ mr zr)
      exact eq.elim (fun e => tp (tr.trans e)) (fun e => tq (tr.trans e))
    exact (mem_union.mp hz).elim (fun e => conflict (rx z e)) (fun e => conflict (ry z e))
  have bound := four_set_bound vs ks xs ys h g
  have size : #V = 4 := by
    unfold V
    rw [card_union_of_disjoint d.disjoint,d.left,d.right]
  rwa [size] at bound

/-- Distinct omissions on the left bound the extra columns on the right,
including columns used by collisions which are not active. -/
theorem Marking.opposite_bound {K : Finset G} (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j)
    (f : Marking C⁻¹ B⁻¹ A⁻¹ r s)
    (extra : ∀ z ∈ K, ∃ t, Multiple C⁻¹ B⁻¹ t ∧ t ≠ r ∧ t ≠ s ∧ z ∈ rowSet C⁻¹ B⁻¹ t) :
    8 + #K ≤ 2 * #C := by
  obtain ⟨X,xs,cx,rx⟩ := d.restrict_two h2 bad ca cb hc op
  obtain ⟨Y,ys,cy,ry⟩ := d.symm.restrict_two h2 bad ca cb hc oq
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun h => bad (reverse_triple h)
  have b := f.support_bound rev (inv_injective.ne ij) xs ys rx ry extra
  rwa [cx,cy,card_inv] at b

#print axioms four_set_bound
#print axioms Marking.support_bound
#print axioms Marking.opposite_bound

end Kourovka.«20.12»
