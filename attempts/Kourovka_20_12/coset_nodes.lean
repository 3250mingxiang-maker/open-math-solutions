/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import paired_shift

/-!
# Kourovka 20.12. Two families of weighted shifts for a coset of order two
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}


/-- E lies in H and F in yH with y squared in H. We only need the
displayed finite membership checks and one direction of conjugation. -/
structure CosetData (H : Subgroup G) (E F : Finset G) (y : G) : Prop where
  comm : AbelianInside H
  first : ∀ a ∈ E, a ∈ H
  second : ∀ b ∈ F, y⁻¹*b ∈ H
  endPair : ∀ b ∈ F, b*y ∈ H
  act : ∀ a ∈ H, y⁻¹*a*y ∈ H

/-- A noncommuting rectangle would have different layers at its
diagonal corners and parallel left multipliers. -/
def NoSkew (E F : Finset G) : Prop :=
  ∀ a ∈ E, ∀ b ∈ F, ∀ u ∈ E, ∀ t ∈ F, t*a⁻¹ = u*b⁻¹ →
    Commute (t*a⁻¹) (b*a⁻¹)

def cosetNodes (E F : Finset G) (y : G) : Finset (G × G) :=
  ((E ×ˢ F).image fun p => (1,y⁻¹*p.1*p.2)) ∪
    ((E ×ˢ F).image fun p => (y⁻¹,p.1*p.2*y))

theorem left_node (ha : a ∈ E) (hb : b ∈ F) :
    (1,y⁻¹*a*b) ∈ cosetNodes E F y :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩))

theorem right_node (ha : a ∈ E) (hb : b ∈ F) :
    (y⁻¹,a*b*y) ∈ cosetNodes E F y :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩))

theorem node_cases (m : e ∈ cosetNodes E F y) :
    ∃ a ∈ E, ∃ b ∈ F, e = (1,y⁻¹*a*b) ∨ e = (y⁻¹,a*b*y) := by
  rcases mem_union.mp m with h|h
  · obtain ⟨⟨a,b⟩,p,rfl⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp p).1,b,(mem_product.mp p).2,Or.inl rfl⟩
  obtain ⟨⟨a,b⟩,p,rfl⟩ := mem_image.mp h
  exact ⟨a,(mem_product.mp p).1,b,(mem_product.mp p).2,Or.inr rfl⟩

theorem CosetData.weights (s : CosetData H E F y) (e : G × G) (m : e ∈ cosetNodes E F y) :
    e.2 ∈ H := by
  obtain ⟨a,ha,b,hb,rfl|rfl⟩ := node_cases m
  · change y⁻¹*a*b ∈ H
    rw [show y⁻¹*a*b = (y⁻¹*a*y)*(y⁻¹*b) by group]
    exact H.mul_mem (s.act _ (s.first a ha)) (s.second b hb)
  change a*b*y ∈ H
  rw [mul_assoc]
  exact H.mul_mem (s.first a ha) (s.endPair b hb)

omit [DecidableEq G] in
theorem CosetData.ratio (s : CosetData H E F y) (ht : t ∈ F) (hb : b ∈ F) :
    t*b⁻¹ ∈ H := by
  rw [show t*b⁻¹ = (t*y)*(b*y)⁻¹ by group]
  exact H.mul_mem (s.endPair _ ht) (H.inv_mem (s.endPair _ hb))

theorem CosetData.internal (s : CosetData H E F y) (h2 : HasUniqueNProd 2 G)
    (m : e ∈ cosetNodes E F y) (ha : a ∈ E ∪ F) (hb : b ∈ E ∪ F) (ne : a ≠ b)
    (r : b*a⁻¹ ∈ H) : BalancedMoves (E ∪ F) H (cosetNodes E F y) e a b := by
  refine inverse_moves s.comm m (s.weights e m) ha hb ne ?_
    (fun _ _ nx => positive_power_ne h2 nx (by decide))
  obtain ⟨u,_,v,_,rfl|rfl⟩ := node_cases m
  · simpa using r
  simpa using s.act _ r

#print axioms left_node
#print axioms right_node
#print axioms node_cases
#print axioms CosetData.weights
#print axioms CosetData.ratio
#print axioms CosetData.internal

end Kourovka.«20.12»
