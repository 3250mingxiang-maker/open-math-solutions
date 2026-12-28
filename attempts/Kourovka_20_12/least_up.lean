/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import critical_group

/-!
# Kourovka 20.12. Minimizing across groups preserves every factor in a nonconstant image
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type} [Group G] [Group D] {n : ℕ}
variable {A : Fin n → Finset G} {f : Fin n → G → D}

/-- At this fixed arity, no bad input in any UP group uses fewer letters. -/
structure LeastUP (A : Fin n → Finset G) : Prop where
  up : HasUniqueNProd 2 G
  bad : BadTuple A
  least : ∀ (D : Type) (_ : Group D), HasUniqueNProd 2 D →
    ∀ B : Fin n → Finset D, BadTuple B → tupleCost A ≤ tupleCost B

theorem LeastUP.local_least (m : LeastUP A) : LeastCost A :=
  ⟨m.bad,m.least G inferInstance m.up⟩

theorem LeastUP.minimal (m : LeastUP A) : MinimalTuple A := m.local_least.minimal

theorem LeastUP.shift [DecidableEq G] (m : LeastUP A) (a : Fin n → G) :
    LeastUP (recenter a A) := by
  refine ⟨m.up,m.bad.recentered a,fun D inst p B h => ?_⟩
  simpa only [tupleCost,recenter_card] using m.least D inst p B h

/-- Minimize before choosing a particular group or particular coordinates. -/
theorem least_over_up (h2 : HasUniqueNProd 2 G) (bad : ¬ HasUniqueNProd n G) :
    ∃ (D : Type) (_ : Group D) (B : Fin n → Finset D), LeastUP B ∧ ∀ i, 1 ∈ B i := by
  classical
  obtain ⟨A,b,_⟩ := normalized_failure bad
  let p : ℕ → Prop := fun k => ∃ (D : Type) (_ : Group D), HasUniqueNProd 2 D ∧
    ∃ B : Fin n → Finset D, BadTuple B ∧ tupleCost B = k
  have ex : ∃ k, p k := ⟨_,G,inferInstance,h2,A,b.bad,rfl⟩
  obtain ⟨D,inst,up,B,h,e⟩ := Nat.find_spec ex
  have l : LeastUP B := ⟨up,h,fun T j q V v =>
    e.le.trans (Nat.find_min' ex ⟨T,j,q,V,v,rfl⟩)⟩
  choose a ha using h.1
  exact ⟨D,inst,recenter a B,l.shift a,recenter_one ha⟩

variable [DecidableEq D]

omit [Group G] [Group D] in
theorem tupleCost_image (A : Fin n → Finset G) (f : Fin n → G → D) :
    tupleCost (readSets A f) ≤ tupleCost A :=
  sum_le_sum fun _ _ => card_image_le

/-- Equality of products for just one partner per tuple suffices. -/
theorem LeastUP.image (m : LeastUP A) (q : KeepsMate A f) (diff : ¬ TupleFlat A f)
    (up : HasUniqueNProd 2 D) : LeastUP (readSets A f) := by
  refine ⟨up,m.minimal.nontrivial_image q diff,fun T i p B h => ?_⟩
  exact (tupleCost_image A f).trans (m.least T i p B h)

theorem LeastUP.image_cost (m : LeastUP A) (q : KeepsMate A f) (diff : ¬ TupleFlat A f)
    (up : HasUniqueNProd 2 D) : tupleCost (readSets A f) = tupleCost A :=
  le_antisymm (tupleCost_image A f)
    (m.least D inferInstance up _ (m.image q diff up).bad)

omit [DecidableEq D] in
/-- There are only two possibilities in any UP group. Either each coordinate
is constant or each coordinate is injective. -/
theorem LeastUP.rigid (m : LeastUP A) (q : KeepsMate A f) (up : HasUniqueNProd 2 D) :
    TupleFlat A f ∨ ∀ i, Set.InjOn (f i) (A i) := by
  classical
  by_cases c : TupleFlat A f
  · exact Or.inl c
  right
  intro i
  apply card_image_iff.mp
  refine le_antisymm card_image_le ?_
  by_contra! lt
  exact (m.image_cost q c up).not_lt (sum_lt_sum
    (fun j _ => show #(readSets A f j) ≤ #(A j) from card_image_le) ⟨i,mem_univ _,lt⟩)


variable [DecidableEq G]

theorem one_read (one : ∀ i, 1 ∈ A i) (p : tupleGroup A →* D) :
    ∀ i, 1 ∈ readSets A (fromSupport p) i := by
  intro i
  refine mem_image.mpr ⟨1,one i,?_⟩
  rw [fromSupport_eq p i 1 (one i)]
  exact map_one p

theorem top_read (p : tupleGroup A →* D) (on : Function.Surjective p) :
    tupleGroup (readSets A (fromSupport p)) = ⊤ := by
  let L := tupleGroup (readSets A (fromSupport p))
  let K := (L.comap p).map (tupleGroup A).subtype
  have inc : tupleGroup A ≤ K := by
    apply (Subgroup.closure_le K).mpr
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    refine ⟨⟨y,in_tupleGroup hi⟩,?_,rfl⟩
    apply (show p ⟨y,in_tupleGroup hi⟩ ∈ L → _ from fun h => h)
    rw [← fromSupport_eq p i y hi]
    exact in_tupleGroup (i := i) (mem_image_of_mem _ hi)
  apply top_unique
  intro y _
  obtain ⟨g,rfl⟩ := on y
  obtain ⟨t,ht,e⟩ := inc g.property
  have eq : t = g := (tupleGroup A).subtype_injective e
  subst t
  exact ht

omit [DecidableEq D] in
theorem nonflat_read [Nontrivial D] (one : ∀ i, 1 ∈ A i)
    (p : tupleGroup A →* D) (on : Function.Surjective p) :
    ¬ TupleFlat A (fromSupport p) := by
  intro h
  have tr : ∀ g, p g = 1 := by
    apply support_generates
    intro i x hx
    have eq := h i x hx 1 (one i)
    rw [fromSupport_eq p i x hx,fromSupport_eq p i 1 (one i)] at eq
    exact eq.trans (map_one p)
  obtain ⟨y,hy⟩ := exists_ne (1 : D)
  obtain ⟨g,rfl⟩ := on y
  exact hy (tr g)

theorem LeastUP.project [Nontrivial D] (m : LeastUP A) (one : ∀ i, 1 ∈ A i)
    (p : tupleGroup A →* D) (on : Function.Surjective p) (up : HasUniqueNProd 2 D) :
    let B := readSets A (fromSupport p)
    LeastUP B ∧ (∀ i, 1 ∈ B i) ∧ tupleGroup B = ⊤ ∧ ∀ i, #(B i) = #(A i) := by
  have q := m.bad.support_map p
  have diff := nonflat_read one p on
  refine ⟨m.image q diff up,one_read one p,top_read p on,fun i => ?_⟩
  exact card_image_iff.mpr (((m.rigid q up).resolve_left diff) i)

#print axioms LeastUP.local_least
#print axioms LeastUP.minimal
#print axioms LeastUP.shift
#print axioms least_over_up
#print axioms tupleCost_image
#print axioms LeastUP.image
#print axioms LeastUP.image_cost
#print axioms LeastUP.rigid
#print axioms one_read
#print axioms top_read
#print axioms nonflat_read
#print axioms LeastUP.project

end Kourovka.«20.12»
