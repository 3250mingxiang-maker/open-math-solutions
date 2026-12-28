/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mixedexact

/-!
# Kourovka 20.12. A prescribed available row gives two disjoint suffix pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

/-- The ratio of the two columns giving a prescribed suffix. -/
def turnOf (x y c : G) : G := c⁻¹ * (y⁻¹*x*c)

def PairedAt (A B C : Finset G) (i x y c : G) : Prop :=
  ratioPair x y c ⊆ C ∧ UniqueMul A (B*C) i (x*c)

omit [DecidableEq G] in
theorem turn_ne (xy : x ≠ y) (c : G) : turnOf x y c ≠ 1 := by
  intro e
  have t := inv_mul_eq_one.mp e
  exact xy.symm (inv_mul_eq_one.mp (mul_right_cancel (t.symm.trans (one_mul _).symm)))

theorem turn_same (h : ¬ Disjoint (ratioPair x y c) (ratioPair x y d)) :
    turnOf x y c = turnOf x y d := by
  obtain ⟨z,hz,k⟩ := not_disjoint_iff.mp h
  simp only [ratioPair,mem_insert,mem_singleton] at hz k
  unfold turnOf
  rcases hz with rfl|rfl <;> rcases k with e|e
  · rw [e]
  · rw [e];group
  · rw [← e];group
  rw [mul_left_cancel e]

theorem PairedAt.turn (m : PairedAt A B C i x y c) (hi : i ∈ A) (hx : x ∈ B) (hy : y ∈ B) :
    i*(x*c)*turnOf x y c ∈ A*(B*C) ∧ i*(x*c)*(turnOf x y c)⁻¹ ∈ A*(B*C) := by
  constructor
  · rw [turnOf,show i*(x*c)*(c⁻¹*(y⁻¹*x*c)) = i*(x*(y⁻¹*x*c)) by group]
    exact mul_mem_mul hi (mul_mem_mul hx (m.1 (by simp [ratioPair])))
  rw [show i*(x*c)*(turnOf x y c)⁻¹ = i*(y*c) by unfold turnOf;group]
  exact mul_mem_mul hi (mul_mem_mul hy (m.1 (by simp [ratioPair])))

theorem Required.fresh (h : Required A B C i x) (k : Required A B C i y) (xy : x ≠ y)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (cb : #B = 3)
    (va : Available A B C i) (hb : j ∈ A)
    (only : ∀ z, Available A B C z → z = i ∨ z = j)
    (hj : t ∈ B) (rb : Multiple A B (j*t)) (c : G) :
    ∃ d, PairedAt A B C i x y d ∧ turnOf x y c ≠ turnOf x y d ∧
         Disjoint (ratioPair x y c) (ratioPair x y d) := by
  obtain ⟨l,nl,alt⟩ := row_direction bad cb hb hj rb
  obtain ⟨_,r,hr,_⟩ := va
  obtain ⟨z,hz,s,hs,v,left,right⟩ := directional_unique h2 ⟨j,hb⟩ ⟨r,hr⟩ nl (turn_ne xy c)
  have zi : z = i := by
    rcases only _ ⟨hz,s,hs,v⟩ with a|a
    · exact a
    subst z
    exact (left.elim (· (alt _ hs v).1) (· (alt _ hs v).2)).elim
  subst z
  obtain ⟨d,hd,rfl⟩ := h.ratio k hs v
  have hit : PairedAt A B C i x y d := ⟨hd,v⟩
  have ne : turnOf x y c ≠ turnOf x y d := by
    intro eq
    rw [eq] at right
    exact right.elim (· (hit.turn hz h.1 k.1).1) (· (hit.turn hz h.1 k.1).2)
  exact ⟨d,hit,ne,Classical.byContradiction fun m => ne (turn_same m)⟩

theorem Required.matching (h : Required A B C i x) (k : Required A B C i y) (xy : x ≠ y)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (cb : #B = 3)
    (va : Available A B C i) (hb : j ∈ A)
    (only : ∀ z, Available A B C z → z = i ∨ z = j)
    (hj : t ∈ B) (rb : Multiple A B (j*t)) :
    ∃ c d, PairedAt A B C i x y c ∧ PairedAt A B C i x y d ∧
         Disjoint (ratioPair x y c) (ratioPair x y d) := by
  obtain ⟨c,hc,_⟩ := h.fresh k xy h2 bad cb va hb only hj rb 1
  obtain ⟨d,hd,_,sep⟩ := h.fresh k xy h2 bad cb va hb only hj rb c
  exact ⟨c,d,hc,hd,sep⟩

#print axioms turn_ne
#print axioms turn_same
#print axioms PairedAt.turn
#print axioms Required.fresh
#print axioms Required.matching

end Kourovka.«20.12»
