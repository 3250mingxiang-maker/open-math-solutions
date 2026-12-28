/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import slice_bounds

/-!
# Kourovka 20.12. Deleting labels pinned to their layer and column block
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- Any representation of either copy of t has the indicated first
multiplier and its column belongs to K. -/
def Pinned (u : G) (L B C K : Finset G) (t : G) : Prop :=
  ∀ i ∈ ({1,u} : Finset G), ∀ j ∈ ({1,u} : Finset G),
    ∀ p ∈ L*B, ∀ c ∈ C, j*(p*c) = i*t → j = i ∧ c ∈ K

structure SliceData (u a : G) (L B C K P : Finset G) : Prop where
  inside : K ⊆ C
  present : P ⊆ L*B*K
  free : ∀ t ∈ P, t ≠ a → SingleAt L B K t
  pin : ∀ t ∈ L*B*K, t ∉ P → Pinned u L B C K t

theorem Pinned.separate (h : Pinned u L B C K t) (sub : T ⊆ C)
    (apart : Disjoint T K) : t ∉ L*B*T := by
  intro ht
  obtain ⟨v,hv,c,hc,rfl⟩ := mem_mul.mp ht
  exact disjoint_left.mp apart hc (h 1 (by simp) 1 (by simp) _ hv _ (sub hc) rfl).2

theorem Pinned.excludes (h : Pinned u L B C K t) (ne : u ≠ 1) (hp : p ∈ L*B*C) :
    t ≠ u⁻¹*p ∧ t ≠ u*p := by
  obtain ⟨v,hv,c,hc,rfl⟩ := mem_mul.mp hp
  constructor
  · intro e
    exact ne.symm (h u (by simp) 1 (by simp) _ hv _ hc
      (by rw [e,mul_inv_cancel_left,one_mul])).1
  intro e
  exact ne (h 1 (by simp) u (by simp) _ hv _ hc (by rw [e,one_mul])).1

theorem SliceData.single (h : SliceData u a L B C K P) (r : SliceData u b L B C T Q)
    (eq : C = K ∪ T) (sep : Disjoint K T) (hp : p ∈ P) (ne : p ≠ a) (off : p ∉ Q) :
    SingleAt L B C p := by
  apply (h.free p hp ne).extend h.inside
  intro v hv c hc e
  rw [eq,mem_union] at hc
  apply hc.resolve_right
  intro ct
  have t := mem_mul.mpr ⟨v,hv,c,ct,e⟩
  exact (r.pin p t off).separate h.inside sep (h.present hp)

theorem SliceData.neighbors (h : SliceData u a L B C K P) (r : SliceData u b L B C T Q)
    (eq : C = K ∪ T) (sep : Disjoint K T)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C) (ne : u ≠ 1)
    (hp : p ∈ P ∪ Q) (out : p ∉ {a,b} ∪ (P ∩ Q)) :
    u⁻¹*p ∈ P ∪ Q ∧ u*p ∈ P ∪ Q := by
  simp only [mem_union,mem_insert,mem_singleton,mem_inter] at hp out
  have one : SingleAt L B C p := by
    rcases hp with l|l
    · exact h.single r eq sep l (by tauto) (by tauto)
    exact r.single h (eq.trans (union_comm _ _)) sep.symm l (by tauto) (by tauto)
  have step (v : G) (hv : v ∈ L*B*C) (e : v = u⁻¹*p ∨ v = u*p) : v ∈ P ∪ Q := by
    rw [eq,mul_union,mem_union] at hv
    have no (F : Finset G) (k : Pinned u L B C F v) : False :=
      e.elim (k.excludes ne one.mem).1 (k.excludes ne one.mem).2
    rcases hv with l|l
    · exact mem_union_left _ (Classical.byContradiction fun m => no K (h.pin _ l m))
    exact mem_union_right _ (Classical.byContradiction fun m => no T (r.pin _ l m))
  exact ⟨step _ (one.neighbors bad).1 (.inl rfl),step _ (one.neighbors bad).2 (.inr rfl)⟩

#print axioms Pinned.separate
#print axioms Pinned.excludes
#print axioms SliceData.single
#print axioms SliceData.neighbors

end Kourovka.«20.12»
