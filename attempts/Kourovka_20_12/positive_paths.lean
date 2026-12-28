/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fivebound
public import ray_columns
public import private_contacts

@[expose] public section

/-!
## Both matchings in a private block
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {R : Finset G} {ι : Type*} {l r' : ι → G}

theorem PrivateBlock.free (h : PrivateBlock A L R)
    (left : L ⊆ A) (right : R ⊆ A) (sep : Disjoint L R)
    (cl : ∀ i, l i ∈ L) (cr : ∀ i, r' i ∈ R)
    (il : Function.Injective l) (ir : Function.Injective r') :
    Function.Injective (FreeGroup.lift (ratios l r')) := by
  have d : RowPairing A l r' :=
    ⟨il,ir,fun i => left (cl i),fun i => right (cr i),
      fun i j e => disjoint_left.mp sep (cl i) (by rw [e];exact cr j)⟩
  apply d.free
  intro X hx
  obtain ⟨a,ha,one⟩ := h X hx
  exact ⟨a,ha,one.imp (fun k i => k _ (cl i)) (fun k i => k _ (cr i))⟩

/-- Choose one of the two ways to match the rows. -/
def pairedRatios (u x y : G) (s i : Bool) : G :=
  (if i then x else 1) * (if i == s then u else u*y⁻¹)

theorem MixedRows.both_pairs (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) (s : Bool) :
    Function.Injective (FreeGroup.lift (pairedRatios u x y s)) := by
  let f (i : Bool) := (i != s)
  have inj : Function.Injective f := by
    intro i j
    cases s <;> cases i <;> cases j <;> simp [f]
  have eq : pairedRatios u x y s = ratios (endRows 1 x) (endRows u y ∘ f) := by
    funext i
    cases i <;> cases s <;> simp [pairedRatios,ratios,endRows,f]
  rw [eq]
  obtain ⟨nx,ny,_⟩ := three_distinct d.size rfl
  rw [MixedRows.parts] at pr
  apply pr.free subset_union_left subset_union_right d.disjoint _ _
    (endRows_inj nx.symm _) ((endRows_inj ny.symm _).comp inj)
  · intro i;cases i <;> simp [endRows]
  intro i
  simp only [Function.comp_apply,endRows]
  split <;> simp

theorem both_pairs_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) (s : Bool) :
    Function.Injective (FreeGroup.lift (pairedRatios u x y s)) := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  exact d.both_pairs (d.five_private g.left g.cols.le (paired_85 _ _ _ _)) s

#print axioms PrivateBlock.free
#print axioms MixedRows.both_pairs
#print axioms both_pairs_85

end Kourovka.«20.12»

/-!
## An obstruction to positive paths with colliding endpoints
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {A L R X Y : Finset G}
variable {m n : ℕ}

/-- A product on one side is also reached from a different multiplier. -/
def SharedAt (A L X : Finset G) (x : G) : Prop :=
  ∃ a ∈ L, ∃ y ∈ X, y ≠ x ∧ ∃ b ∈ A, x*a = y*b

omit [DecidableEq G] in
theorem SharedAt.extend (h : SharedAt A L X x) (s : X ⊆ Y) : SharedAt A L Y x := by
  obtain ⟨a,ha,y,hy,e⟩ := h
  exact ⟨a,ha,y,s hy,e⟩

omit [DecidableEq G] in
theorem SharedAt.conflict (h : SharedAt A L X x) (k : ∀ a ∈ L, UniqueMul X A x a) : False := by
  obtain ⟨a,ha,y,hy,n,b,hb,e⟩ := h
  exact n (k a ha hy hb e.symm).1

/-- In a nonempty path, a private side can only be the left side of
the first multiplier or the right side of the last one. -/
structure RowPath (A L R X : Finset G) (x y : G) : Prop where
  start : x ∈ X
  stop : y ∈ X
  leaving : SharedAt A R X x
  entering : SharedAt A L X y
  left : ∀ z ∈ X, z = x ∨ SharedAt A L X z
  right : ∀ z ∈ X, z = y ∨ SharedAt A R X z

theorem RowPath.join (h : RowPath A L R X x y) (k : RowPath A L R Y y z) :
    RowPath A L R (X ∪ Y) x z := by
  refine ⟨mem_union_left _ h.start,mem_union_right _ k.stop,h.leaving.extend subset_union_left,
    k.entering.extend subset_union_right,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with l|r
    · exact (h.left a l).imp_right (·.extend subset_union_left)
    rcases k.left a r with rfl|s
    · exact .inr (h.entering.extend subset_union_left)
    exact .inr (s.extend subset_union_right)
  intro a ha
  rcases mem_union.mp ha with l|r
  · rcases h.right a l with rfl|s
    · exact .inr (k.leaving.extend subset_union_right)
    exact .inr (s.extend subset_union_left)
  exact (k.right a r).imp_right (·.extend subset_union_right)

omit [DecidableEq G] in
theorem RowPath.covered (h : RowPath A L R X x y) (s : X ⊆ Y)
    (f : SharedAt A L Y x) (g : SharedAt A R Y y) (u : z ∈ X) :
    SharedAt A L Y z ∧ SharedAt A R Y z := by
  constructor
  · rcases h.left z u with rfl|l
    · exact f
    exact l.extend s
  rcases h.right z u with rfl|r
  · exact g
  exact r.extend s

omit [DecidableEq G] in
theorem RowPath.obstruct (h : RowPath A L R X x y) (pr : PrivateBlock A L R)
    (f : SharedAt A L X x) (g : SharedAt A R X y) : False := by
  obtain ⟨z,hz,k⟩ := pr X ⟨x,h.start⟩
  obtain ⟨l,r⟩ := h.covered (Subset.refl _) f g hz
  exact k.elim l.conflict r.conflict

theorem RowPath.step (l : L ⊆ A) (r : R ⊆ A) (sep : Disjoint L R) (hit : t ∈ R*L⁻¹)
    (x : G) : RowPath A L R {x,x*t} x (x*t) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hit
  obtain ⟨c,hc,rfl⟩ := mem_inv.mp hb
  have ne : x*(a*c⁻¹) ≠ x := fun e =>
    disjoint_left.mp sep hc ((mul_inv_eq_one.mp (mul_left_cancel (e.trans (mul_one x).symm))) ▸ ha)
  have eq : x*(a*c⁻¹)*c = x*a := by group
  have s : SharedAt A R {x,x*(a*c⁻¹)} x := ⟨a,ha,_,by simp,ne,c,l hc,eq.symm⟩
  have h : SharedAt A L {x,x*(a*c⁻¹)} (x*(a*c⁻¹)) := ⟨c,hc,_,by simp,ne.symm,a,r ha,eq⟩
  refine ⟨by simp,by simp,s,h,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with e|e
    · exact .inl e
    rw [mem_singleton.mp e]; exact .inr h
  intro z hz
  rcases mem_insert.mp hz with e|e
  · rw [e];exact .inr s
  exact .inl (mem_singleton.mp e)

theorem RowPath.power (l : L ⊆ A) (r : R ⊆ A) (sep : Disjoint L R)
    (hit : t ∈ (R*L⁻¹)^(n+1)) (x : G) : ∃ X, RowPath A L R X x (x*t) := by
  induction n generalizing t with
  | zero =>
    rw [Nat.zero_add,pow_one] at hit
    exact ⟨_,RowPath.step l r sep hit x⟩
  | succ n ih =>
    rw [pow_succ] at hit
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hit
    obtain ⟨X,h⟩ := ih ha
    rw [← mul_assoc]
    exact ⟨_,h.join (RowPath.step l r sep hb _)⟩

theorem PrivateBlock.positive (pr : PrivateBlock A L R)
    (l : L ⊆ A) (r : R ⊆ A) (sep : Disjoint L R) (n : ℕ) :
    (1 : G) ∉ (R*L⁻¹)^(n+1) := by
  intro h
  obtain ⟨X,p⟩ := RowPath.power l r sep h 1
  rw [one_mul] at p
  exact p.obstruct pr p.entering p.leaving

theorem PrivateBlock.input_positive (pr : PrivateBlock A L R)
    (l : L ⊆ A) (r : R ⊆ A) (sep : Disjoint L R) (n : ℕ) :
    (1 : G) ∉ (L⁻¹*R)^(n+1) := by
  have rot : ∀ k : ℕ, (L⁻¹*R)^k * L⁻¹ = L⁻¹ * (R*L⁻¹)^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (L⁻¹*R),mul_assoc, mul_assoc L⁻¹,← mul_assoc,ih,
        mul_assoc,pow_succ]
  rw [pow_succ,← mul_assoc,rot]
  intro h
  obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp h
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_mul.mp ha
  apply pr.positive l r sep n
  rw [pow_succ']
  have eq : b*s*t = 1 := by
    rw [mul_assoc]
    exact mul_eq_one_comm.mp e
  exact eq ▸ mul_mem_mul (mul_mem_mul hb hs) ht

#print axioms SharedAt.extend
#print axioms SharedAt.conflict
#print axioms RowPath.join
#print axioms RowPath.covered
#print axioms RowPath.obstruct
#print axioms RowPath.step
#print axioms RowPath.power
#print axioms PrivateBlock.positive
#print axioms PrivateBlock.input_positive

end Kourovka.«20.12»

/-!
## Concatenating blocks along arbitrary positive paths
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {A L R X Y : Finset G}
variable {m n : ℕ}

variable {V : Finset G}

theorem SharedAt.of_other (cut : ∀ s ∈ V, s = a ∨ SharedAt A L V s)
    (k : ∀ i ∈ L, UniqueMul (X*V) A z i) (hx : x ∈ X) (hv : v ∈ V)
    (eq : x*v = z) : v = a := by
  rcases cut v hv with e|⟨i,hi,y,hy,ne,b,hb,h⟩
  · exact e
  have e := (k i hi (mul_mem_mul hx hy) hb
    (by rw [← eq,mul_assoc,← h,mul_assoc])).1
  exact (ne (mul_left_cancel (e.trans eq.symm))).elim

theorem only_end (cut : ∀ s ∈ V, s = a ∨ SharedAt A L V s)
    (k : ∀ i ∈ L, UniqueMul (X*V) A z i) (hz : z ∈ X*V) :
    ∃ x ∈ X, ∀ i ∈ ({a} : Finset G)*L, UniqueMul X (V*A) x i := by
  obtain ⟨x,hx,v,hv,h⟩ := mem_mul.mp hz
  have va := SharedAt.of_other cut k hx hv h
  subst v
  refine ⟨x,hx,?_⟩
  intro t ht y b hy hb eq
  obtain ⟨p,hp,i,hi,rfl⟩ := mem_mul.mp ht
  obtain ⟨q,hq,j,hj,rfl⟩ := mem_mul.mp hb
  rw [mem_singleton.mp hp,← mul_assoc,← mul_assoc,h] at eq
  obtain ⟨e,f⟩ := k i hi (mul_mem_mul hy hq) hj eq
  have qa := SharedAt.of_other cut k hy hq e
  subst q
  exact ⟨mul_right_cancel (e.trans h.symm),by rw [mem_singleton.mp hp,f]⟩

theorem PrivateBlock.concat (pr : PrivateBlock A L R) (h : RowPath A L R V 1 t) :
    PrivateBlock (V*A) L ({t}*R) := by
  intro X hx
  obtain ⟨z,hz,k⟩ := pr _ (hx.mul ⟨1,h.start⟩)
  rcases k with l|r
  · have p := only_end h.left l hz
    rw [show ({1} : Finset G) = 1 from rfl,one_mul] at p
    obtain ⟨x,hx,a⟩ := p
    exact ⟨x,hx,.inl a⟩
  obtain ⟨x,hx,a⟩ := only_end h.right r hz
  exact ⟨x,hx,.inr a⟩

/-- The same private-block obstruction is available at both ends,
with every intermediate translate retained as a possible competitor. -/
theorem PrivateBlock.travel (pr : PrivateBlock A L R)
    (l : L ⊆ A) (r : R ⊆ A) (sep : Disjoint L R) (ht : t ∈ (R*L⁻¹)^n) :
    ∃ W : Finset G, A ⊆ W ∧ ({t} : Finset G)*R ⊆ W ∧
      Disjoint L ({t}*R) ∧ PrivateBlock W L ({t}*R) := by
  cases n with
  | zero =>
    rw [pow_zero,Finset.mem_one] at ht
    subst t
    rw [show ({1} : Finset G) = 1 from rfl,one_mul]
    exact ⟨A,Subset.refl _,r,sep,pr⟩
  | succ n =>
    obtain ⟨V,p⟩ := RowPath.power l r sep ht 1
    rw [one_mul] at p
    refine ⟨V*A,?_,?_,?_,pr.concat p⟩
    · intro a ha
      simpa using mul_mem_mul p.start ha
    · exact mul_subset_mul (singleton_subset_iff.mpr p.stop) r
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨x,hx,a,ha,rfl⟩ := mem_mul.mp h
    rw [mem_singleton.mp hx] at hv
    apply pr.positive l r sep (n+1)
    rw [pow_succ]
    exact mem_mul.mpr ⟨t,ht,_,mul_mem_mul ha (inv_mem_inv hv),by group⟩

#print axioms SharedAt.of_other
#print axioms only_end
#print axioms PrivateBlock.concat
#print axioms PrivateBlock.travel

end Kourovka.«20.12»

/-!
## A private block cannot force privacy only at one last point
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {A L R X Y : Finset G}
variable {m n : ℕ}

variable {V : Finset G}

theorem all_private_impossible (all : ∀ X : Finset G, X.Nonempty →
    ∃ x ∈ X, ∀ i ∈ R, UniqueMul X A x i)
    (r : R ⊆ A) (hi : i ∈ R) (hj : j ∈ R) (ne : i ≠ j) : False := by
  let k := i*j⁻¹
  have e : k*j = 1*i := by simp [k]
  have nk : k ≠ 1 := fun h => ne (mul_inv_eq_one.mp h)
  obtain ⟨a,ha,p⟩ := all {1,k} (by simp)
  rcases mem_insert.mp ha with h|h
  · subst a
    exact nk (p i hi (by simp) (r hj) e).1
  rw [mem_singleton.mp h] at p
  exact nk (p j hj (by simp) (r hi) e.symm).1.symm

theorem PrivateBlock.two_last (pr : PrivateBlock A L R) (r : R ⊆ A)
    (hi : i ∈ R) (hj : j ∈ R) (ne : i ≠ j) (v : a ∈ V)
    (left : ∀ s ∈ V, SharedAt A L V s)
    (right : ∀ s ∈ V, s = a ∨ SharedAt A R V s) : False := by
  have u : a*i ∈ ({a} : Finset G)*R := mul_mem_mul (by simp) hi
  have w : a*j ∈ ({a} : Finset G)*R := mul_mem_mul (by simp) hj
  apply all_private_impossible (A := V*A) _ (mul_subset_mul (singleton_subset_iff.mpr v) r)
    u w (fun h => ne (mul_left_cancel h))
  intro X hx
  obtain ⟨z,hz,k⟩ := pr _ (hx.mul ⟨a,v⟩)
  rcases k with l|p
  · obtain ⟨x,hx',b,hb,e⟩ := mem_mul.mp hz
    obtain ⟨c,hc,y,hy,n,d,hd,f⟩ := left b hb
    have eq := (l _ hc (mul_mem_mul hx' hy) hd (by rw [← e,mul_assoc,← f,mul_assoc])).1
    exact (n (mul_left_cancel (eq.trans e.symm))).elim
  exact only_end right p hz

omit [DecidableEq G] in
theorem PrivateBlock.swap (pr : PrivateBlock A L R) : PrivateBlock A R L := by
  intro X hx
  obtain ⟨x,hx',p⟩ := pr X hx
  exact ⟨x,hx',p.symm⟩

/-- Allow the empty path in either branch. -/
def OpenPath (A L R V : Finset G) (x y : G) : Prop :=
  x ∈ V ∧ y ∈ V ∧ (∀ z ∈ V, z = x ∨ SharedAt A L V z) ∧
    (∀ z ∈ V, z = y ∨ SharedAt A R V z)

theorem exists_open_path (l : L ⊆ A) (r : R ⊆ A) (sep : Disjoint L R)
    (h : t ∈ (R*L⁻¹)^n) (x : G) : ∃ V, OpenPath A L R V x (x*t) := by
  cases n with
  | zero =>
    rw [pow_zero,Finset.mem_one] at h
    subst t
    simp only [mul_one]
    exact ⟨{x},by simp [OpenPath]⟩
  | succ n =>
    obtain ⟨V,p⟩ := RowPath.power l r sep h x
    exact ⟨V,p.start,p.stop,p.left,p.right⟩

omit [DecidableEq G] in
theorem OpenPath.swap (h : OpenPath A L R V x y) : OpenPath A R L V y x :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

#print axioms all_private_impossible
#print axioms PrivateBlock.two_last
#print axioms PrivateBlock.swap
#print axioms exists_open_path
#print axioms OpenPath.swap

end Kourovka.«20.12»

/-!
## Rigidity of the first and last rows of a positive product
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {A L R X Y : Finset G}
variable {m n : ℕ}

variable {i' j' : G}

theorem OpenPath.both (h : OpenPath A L R X x y) (k : OpenPath A L R Y u v)
    (l : L ⊆ A) (hi : i ∈ L) (hi' : i' ∈ L) (ne : x ≠ u) (e : x*i = u*i') :
    ∀ z ∈ X ∪ Y, SharedAt A L (X ∪ Y) z := by
  intro z hz
  rcases mem_union.mp hz with a|b
  · rcases h.2.2.1 z a with rfl|p
    · exact ⟨i,hi,u,mem_union_right _ k.1,ne.symm,i',l hi',e⟩
    exact p.extend subset_union_left
  rcases k.2.2.1 z b with rfl|p
  · exact ⟨i',hi',x,mem_union_left _ h.1,ne,i,l hi,e.symm⟩
  exact p.extend subset_union_right

theorem OpenPath.align (h : OpenPath A L R X x y) (k : OpenPath A L R Y u v)
    (pr : PrivateBlock A L R) (l : L ⊆ A) (r : R ⊆ A)
    (hi : i ∈ L) (hi' : i' ∈ L) (hj : j ∈ R) (hj' : j' ∈ R)
    (many : ∃ a ∈ R, ∃ b ∈ R, a ≠ b)
    (e : x*i = u*i') (f : y*j = v*j') : x = u := by
  by_contra ne
  have left := h.both k l hi hi' ne e
  by_cases yv : y = v
  · subst v
    obtain ⟨a,ha,b,hb,n⟩ := many
    apply pr.two_last r ha hb n (mem_union_left _ h.2.1) left
    intro z hz
    rcases mem_union.mp hz with p|p
    · exact (h.2.2.2 z p).imp_right (·.extend subset_union_left)
    exact (k.2.2.2 z p).imp_right (·.extend subset_union_right)
  have right := h.swap.both k.swap r hj hj' yv f
  obtain ⟨z,hz,a⟩ := pr (X ∪ Y) ⟨_,mem_union_left _ h.1⟩
  exact a.elim (left z hz).conflict (right z hz).conflict

/-- Even though the middle product need not have a unique spelling,
neither outside letter can change. -/
theorem PrivateBlock.rigid (pr : PrivateBlock A L R)
    (l : L ⊆ A) (r : R ⊆ A) (sep : Disjoint L R)
    (manyL : ∃ a ∈ L, ∃ b ∈ L, a ≠ b) (manyR : ∃ a ∈ R, ∃ b ∈ R, a ≠ b)
    (hi : i ∈ L) (hi' : i' ∈ L) (hj : j ∈ R) (hj' : j' ∈ R)
    (hu : u ∈ (R*L⁻¹)^m) (hv : v ∈ (R*L⁻¹)^n)
    (e : i⁻¹*u*j = i'⁻¹*v*j') : i = i' ∧ u = v ∧ j = j' := by
  obtain ⟨X,h⟩ := exists_open_path l r sep hu i⁻¹
  obtain ⟨Y,k⟩ := exists_open_path l r sep hv i'⁻¹
  have eq : i⁻¹*i = i'⁻¹*i' := by simp
  have a := h.align k pr l r hi hi' hj hj' manyR eq e
  have b := h.swap.align k.swap pr.swap r l hj hj' hi hi' manyL e eq
  have c := inv_injective a
  subst i'
  exact ⟨rfl,mul_left_cancel b,mul_left_cancel (e.trans (by rw [b]))⟩

#print axioms OpenPath.both
#print axioms OpenPath.align
#print axioms PrivateBlock.rigid

end Kourovka.«20.12»
