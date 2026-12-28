/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import «partial»

@[expose] public section

/-!
## Changing coordinates along a reference tuple
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}

/-- A single input of the problem, with its ordered-tuple quantifiers. -/
def OneTuple (A : Fin n → Finset G) : Prop :=
  ∃ g : G, ∃! a : Fin n → G, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod = g

def BadTuple (A : Fin n → Finset G) : Prop :=
  (∀ i, (A i).Nonempty) ∧ ¬ OneTuple A

theorem post_zero (a : Fin n → G) : post a 0 = (List.ofFn a).prod := by
  simp [post]

theorem post_end (a : Fin n → G) : post a n = 1 := by
  simp [post,List.drop_eq_nil_of_le]

theorem post_here (a : Fin n → G) (i : Fin n) :
    a i * post a (i.val+1) = post a i.val := by
  apply mul_left_cancel (a := pre a i.val)
  rw [← mul_assoc,← pre_next,split_prod,split_prod]

/-- Normalize at a reference tuple so every normalized factor contains 1. -/
def recenterAt (a : Fin n → G) (i : Fin n) (g : G) : G :=
  (post a i.val)⁻¹ * g * post a (i.val+1)

theorem recenterAt_inj (a : Fin n → G) (i : Fin n) :
    Function.Injective (recenterAt a i) := by
  intro g t h
  exact mul_left_cancel (mul_right_cancel h)

theorem recenterAt_self (a : Fin n → G) (i : Fin n) : recenterAt a i (a i) = 1 := by
  rw [recenterAt,mul_assoc,post_here,inv_mul_cancel]

theorem recenter_prefix (a b : Fin n → G) (hk : k ≤ n) :
    pre (fun i => recenterAt a i (b i)) k =
      (List.ofFn a).prod⁻¹ * pre b k * post a k := by
  induction k with
  | zero => simp [pre,post_zero]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    rw [pre_next _ i,pre_next b i,ih (Nat.le_of_succ_le hk)]
    dsimp only [recenterAt,i]
    group

theorem recenter_prod (a b : Fin n → G) :
    (List.ofFn fun i => recenterAt a i (b i)).prod =
      (List.ofFn a).prod⁻¹ * (List.ofFn b).prod := by
  simpa [pre,post_end,List.take_of_length_le] using recenter_prefix a b (le_refl n)

variable [DecidableEq G]

def recenter (a : Fin n → G) (A : Fin n → Finset G) (i : Fin n) :=
  (A i).image (recenterAt a i)

theorem recenter_one (ha : ∀ i, a i ∈ A i) (i : Fin n) : 1 ∈ recenter a A i :=
  mem_image.mpr ⟨a i,ha i,recenterAt_self a i⟩

theorem recenter_card (a : Fin n → G) (A : Fin n → Finset G) (i : Fin n) :
    #(recenter a A i) = #(A i) :=
  card_image_of_injective _ (recenterAt_inj a i)

theorem recenter_lift (h : OneTuple (recenter a A)) : OneTuple A := by
  obtain ⟨d,b,⟨hb,eq⟩,one⟩ := h
  choose c hc e using fun i => mem_image.mp (hb i)
  have eb : (fun i => recenterAt a i (c i)) = b := funext e
  rw [← eb,recenter_prod] at eq
  refine ⟨(List.ofFn c).prod,c,⟨hc,rfl⟩,?_⟩
  rintro u ⟨hu,eu⟩
  have z := one (fun i => recenterAt a i (u i)) ⟨fun i => mem_image_of_mem _ (hu i),
    by rw [recenter_prod,eu,eq]⟩
  exact funext fun i => recenterAt_inj a i (congrFun (z.trans eb.symm) i)

theorem BadTuple.recentered (h : BadTuple A) (a : Fin n → G) : BadTuple (recenter a A) :=
  ⟨fun i => (h.1 i).image _,fun r => h.2 (recenter_lift r)⟩

#print axioms post_zero
#print axioms post_end
#print axioms post_here
#print axioms recenterAt_inj
#print axioms recenterAt_self
#print axioms recenter_prefix
#print axioms recenter_prod
#print axioms recenter_one
#print axioms recenter_card
#print axioms recenter_lift
#print axioms BadTuple.recentered

end Kourovka.«20.12»

/-!
## Isolating a product inside a subgroup
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}

/-- A representation of an element of H uses only members of H. -/
def IsolatedAt (H : Subgroup G) (A : Fin n → Finset G) : Prop :=
  ∀ b : Fin n → G, (∀ i, b i ∈ A i) → (List.ofFn b).prod ∈ H → ∀ i, b i ∈ H

variable {H : Subgroup G}

open Classical in
noncomputable def insideAt (H : Subgroup G) (A : Fin n → Finset G) (i : Fin n) :=
  (A i).filter (fun x => x ∈ H)

theorem mem_insideAt {i : Fin n} : g ∈ insideAt H A i ↔ g ∈ A i ∧ g ∈ H :=
  by classical exact mem_filter

theorem insideAt_subset (H : Subgroup G) (A : Fin n → Finset G) (i : Fin n) :
    insideAt H A i ⊆ A i :=
  fun _ h => (mem_insideAt.mp h).1

theorem IsolatedAt.lift (h : IsolatedAt H A) (good : OneTuple (insideAt H A)) :
    OneTuple A := by
  obtain ⟨d,b,⟨hb,rfl⟩,one⟩ := good
  have mem : (List.ofFn b).prod ∈ H := by
    apply H.list_prod_mem
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (mem_insideAt.mp (hb i)).2
  refine ⟨_,b,⟨fun i => insideAt_subset H A i (hb i),rfl⟩,?_⟩
  rintro a ⟨ha,ea⟩
  exact one a ⟨fun i => mem_insideAt.mpr ⟨ha i,h a ha (ea.symm ▸ mem) i⟩,ea⟩

theorem IsolatedAt.bad (h : IsolatedAt H A) (bad : BadTuple A) (u : ∀ i, 1 ∈ A i) :
    BadTuple (insideAt H A) :=
  ⟨fun i => ⟨1,mem_insideAt.mpr ⟨u i,H.one_mem⟩⟩,fun g => bad.2 (h.lift g)⟩

theorem hom_tuple_prod (f : G →* D) (a : Fin n → G) :
    f (List.ofFn a).prod = (List.ofFn fun i => f (a i)).prod := by
  rw [map_list_prod,List.map_ofFn]
  rfl

/-- Use an arity theorem in a subgroup, with the inputs still written in G. -/
theorem one_in_subgroup (h : HasUniqueNProd n H) (ha : ∀ i, (A i).Nonempty)
    (sub : ∀ i, ∀ x ∈ A i, x ∈ H) : OneTuple A := by
  classical
  let V : Fin n → Finset H := fun i => (A i).subtype (· ∈ H)
  have nv (i : Fin n) : (V i).Nonempty := by
    obtain ⟨x,hx⟩ := ha i
    exact ⟨⟨x,sub i x hx⟩,mem_subtype.mpr hx⟩
  obtain ⟨d,b,⟨hb,eq⟩,one⟩ := h V nv
  refine ⟨H.subtype d,fun i => H.subtype (b i),
    ⟨fun i => mem_subtype.mp (hb i),by rw [← hom_tuple_prod,eq]⟩,?_⟩
  rintro a ⟨ma,ea⟩
  let c : Fin n → H := fun i => ⟨a i,sub i (a i) (ma i)⟩
  have ec : (List.ofFn c).prod = d := by
    apply H.subtype_injective
    rw [hom_tuple_prod]
    exact ea
  have z := one c ⟨fun i => mem_subtype.mpr (ma i),ec⟩
  exact funext fun i => congrArg H.subtype (congrFun z i)

theorem IsolatedAt.good (h : IsolatedAt H A) (u : ∀ i, 1 ∈ A i)
    (p : HasUniqueNProd n H) : OneTuple A :=
  h.lift (one_in_subgroup p (fun i => ⟨1,mem_insideAt.mpr ⟨u i,H.one_mem⟩⟩)
    (fun _ _ e => (mem_insideAt.mp e).2))

#print axioms mem_insideAt
#print axioms insideAt_subset
#print axioms IsolatedAt.lift
#print axioms IsolatedAt.bad
#print axioms hom_tuple_prod
#print axioms one_in_subgroup
#print axioms IsolatedAt.good

end Kourovka.«20.12»

/-!
## Crossing ordered tuples over a point in a group action
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}
variable {X : Type*} [MulAction G X] {x d : X}

/-- An element acting in both directions inside the set must fix the point. -/
def ExtremeAt (G : Type*) [Group G] [MulAction G X] (E : Finset X) (d : X) : Prop :=
  ∀ g : G, g • d ∈ E → g⁻¹ • d ∈ E → g • d = d

def DiffuseAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ E : Finset X, E.Nonempty → ∃ d ∈ E, ExtremeAt G E d

variable [DecidableEq G] [DecidableEq X]

def tupleOrbit (A : Fin n → Finset G) (x : X) : Finset X :=
  (values A).image (· • x)

theorem mem_tupleOrbit : d ∈ tupleOrbit A x ↔
    ∃ a, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod • x = d := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,rfl⟩ := mem_values.mp hg
    exact ⟨a,ha,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact mem_image.mpr ⟨_,mem_values.mpr ⟨a,ha,rfl⟩,rfl⟩

theorem splice_smul (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∈ A i)
    (e : (List.ofFn b).prod • x = d) (hk : k ≤ n) :
    (pre a k * (pre b k)⁻¹) • d ∈ tupleOrbit A x := by
  apply mem_tupleOrbit.mpr
  refine ⟨splice a b k,splice_valid ha hb k,?_⟩
  rw [splice_prod _ _ hk,← e,← mul_smul,← split_prod b k,mul_assoc,inv_mul_cancel_left]

/-- In every tuple giving this image, all the suffix images agree. -/
theorem ExtremeAt.suffix (e : ExtremeAt G (tupleOrbit A x) d)
    (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∈ A i)
    (ea : (List.ofFn a).prod • x = d) (eb : (List.ofFn b).prod • x = d) (hk : k ≤ n) :
    post a k • x = post b k • x := by
  have h := e _ (splice_smul ha hb eb hk)
    (by rw [mul_inv_rev,inv_inv]; exact splice_smul hb ha ea hk)
  rw [← ea,← split_prod a k] at h
  have eq : (pre a k * (pre b k)⁻¹) • ((pre b k * post b k) • x) =
      (pre a k * post a k) • x := by
    rw [split_prod b k,eb,← ea,← split_prod a k]
    exact h
  rw [← mul_smul,mul_assoc,inv_mul_cancel_left,mul_smul,mul_smul] at eq
  exact (MulAction.injective (pre a k) eq).symm

theorem ExtremeAt.isolated (e : ExtremeAt G (tupleOrbit A x) d)
    (ha : ∀ i, a i ∈ A i) (ea : (List.ofFn a).prod • x = d) :
    IsolatedAt (MulAction.stabilizer G x) (recenter a A) := by
  intro u hu hit
  choose b hb em using fun i => mem_image.mp (hu i)
  have z : (fun i => recenterAt a i (b i)) = u := funext em
  rw [← z,recenter_prod,MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff,ea] at hit
  intro i
  have near := e.suffix ha hb ea hit i.isLt.le
  have far := e.suffix ha hb ea hit i.isLt
  rw [← em i,MulAction.mem_stabilizer_iff,recenterAt,mul_smul,mul_smul,
    inv_smul_eq_iff,near,far,← mul_smul,post_here]

theorem DiffuseAction.find (h : DiffuseAction G X) (x : X) (ne : ∀ i, (A i).Nonempty) :
    ∃ a, (∀ i, a i ∈ A i) ∧ IsolatedAt (MulAction.stabilizer G x) (recenter a A) := by
  obtain ⟨d,hd,e⟩ := h (tupleOrbit A x) (((Fintype.piFinset_nonempty.mpr ne).image _).image _)
  obtain ⟨a,ha,ea⟩ := mem_tupleOrbit.mp hd
  exact ⟨a,ha,e.isolated ha ea⟩

omit [DecidableEq G] [DecidableEq X] in
/-- The stabilizer of a single point suffices, at every arity. -/
theorem DiffuseAction.extension (h : DiffuseAction G X) (x : X)
    (p : HasUniqueNProd n (MulAction.stabilizer G x)) : HasUniqueNProd n G := by
  classical
  intro A ne
  obtain ⟨a,ha,e⟩ := h.find x ne
  exact recenter_lift (e.good (recenter_one ha) p)

omit [DecidableEq G] [DecidableEq X] in
theorem diffuse_cosets (H : Subgroup G) (h : DiffuseAction G (G ⧸ H))
    (p : HasUniqueNProd n H) : HasUniqueNProd n G :=
  h.extension (↑(1:G) : G ⧸ H) (by rwa [MulAction.stabilizer_quotient])

#print axioms mem_tupleOrbit
#print axioms splice_smul
#print axioms ExtremeAt.suffix
#print axioms ExtremeAt.isolated
#print axioms DiffuseAction.find
#print axioms DiffuseAction.extension
#print axioms diffuse_cosets

end Kourovka.«20.12»

/-!
## Extension from stabilizers, with no normality or index assumption
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}
variable {X : Type*} [MulAction G X] {x d : X}

variable {f : G →* D}

/-- Only injectivity on the individual sets is needed in this direction. -/
theorem lift_image_tuple [DecidableEq D]
    (u : OneTuple (fun i => (A i).image f))
    (inj : ∀ i, Set.InjOn f ↑(A i)) : OneTuple A := by
  obtain ⟨d,b,⟨hb,eb⟩,one⟩ := u
  choose c hc r using fun i => mem_image.mp (hb i)
  have eq : (fun i => f (c i)) = b := funext r
  refine ⟨_,c,⟨hc,rfl⟩,?_⟩
  rintro v ⟨hv,ev⟩
  have h := one (fun i => f (v i)) ⟨fun i => mem_image_of_mem _ (hv i),
    by rw [← hom_tuple_prod,ev,hom_tuple_prod,eq,eb]⟩
  exact funext fun i => inj i (hv i) (hc i) (congrFun (h.trans eq.symm) i)

theorem HasUniqueNProd.pullback (h : HasUniqueNProd n D)
    (f : G →* D) (inj : Function.Injective f) : HasUniqueNProd n G := by
  classical
  intro A ha
  exact lift_image_tuple (f := f)
    (h (fun i => (A i).image f) (fun i => (ha i).image f)) (fun _ => inj.injOn)

theorem HasUniqueNProd.subgroup (h : HasUniqueNProd n G) (H : Subgroup G) :
    HasUniqueNProd n H :=
  h.pullback H.subtype H.subtype_injective

theorem DiffuseAction.stabilizer_iff (h : DiffuseAction G X) (x : X) (n : ℕ) :
    HasUniqueNProd n G ↔ HasUniqueNProd n (MulAction.stabilizer G x) :=
  ⟨fun p => p.subgroup _,h.extension x⟩

theorem diffuse_cosets_iff (H : Subgroup G) (h : DiffuseAction G (G ⧸ H)) (n : ℕ) :
    HasUniqueNProd n G ↔ HasUniqueNProd n H :=
  ⟨fun p => p.subgroup H,diffuse_cosets H h⟩

theorem diffuse_of_chain [LinearOrder X] (mon : ∀ g : G, Monotone (fun x : X => g • x)) :
    DiffuseAction G X := by
  intro E ne
  refine ⟨E.min' ne,min'_mem E ne,?_⟩
  intro g hi hj
  have h := mon g (E.min'_le _ hj)
  exact le_antisymm (by simpa using h) (E.min'_le _ hi)

theorem DiffuseAction.foelner_stabilizer (h : DiffuseAction G X) (x : X)
    [DecidableEq (MulAction.stabilizer G x)]
    (amen : LeftFoelner (MulAction.stabilizer G x)) (hn : 2 ≤ n) :
    HasUniqueNProd n G ↔ HasUniqueNProd 2 G :=
  (h.stabilizer_iff x n).trans ((foelner_iff amen hn).trans (h.stabilizer_iff x 2).symm)

theorem foelner_cosets (H : Subgroup G) [DecidableEq H] (h : DiffuseAction G (G ⧸ H))
    (amen : LeftFoelner H) (hn : 2 ≤ n) : HasUniqueNProd n G ↔ HasUniqueNProd 2 G :=
  (diffuse_cosets_iff H h n).trans ((foelner_iff amen hn).trans (diffuse_cosets_iff H h 2).symm)

#print axioms lift_image_tuple
#print axioms HasUniqueNProd.pullback
#print axioms HasUniqueNProd.subgroup
#print axioms DiffuseAction.stabilizer_iff
#print axioms diffuse_cosets_iff
#print axioms diffuse_of_chain
#print axioms DiffuseAction.foelner_stabilizer
#print axioms foelner_cosets

end Kourovka.«20.12»
