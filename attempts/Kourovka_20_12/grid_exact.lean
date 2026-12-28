/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import grid_count
public import parallel_final

/-!
# Kourovka 20.12. The exact prefix count in small four-by-three grids
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem Marking.exact_prefixes (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (size : #C ≤ 5) :
    Multiple A B t ↔ t = p ∨ t = q := by
  refine ⟨fun m => ?_,?_⟩
  · obtain ⟨i,j,k,z,letters,ep,eq,choice⟩ := d.frame cb
    have eb : move i⁻¹ 1 B = {1,i⁻¹*j,i⁻¹*k} := by simp [move,letters]
    have num : #({1,i⁻¹*j,i⁻¹*k} : Finset G) = 3 := by rw [← eb,move_card,cb]
    have n := move_bad bad p⁻¹ i⁻¹ 1 1
    have m' := m.translate p⁻¹ i⁻¹
    rw [d.relative_rows ca ep eq,eb] at n m'
    have length : #(move 1 1 C) ≤ 5 := by rwa [move_card]
    have r : p⁻¹*t = 1 ∨ p⁻¹*t = p⁻¹*q := by
      rcases choice with rfl|rfl
      · have h : TwoLayers (i⁻¹*z) (i⁻¹*k) (p⁻¹*q) (move 1 1 C) := ⟨h2,n,num,hc.image _⟩
        exact (h.exact_prefixes length).mp m'
      have h : MixedRows (i⁻¹*j) (i⁻¹*z) (p⁻¹*q) (move 1 1 C) := ⟨h2,n,num,hc.image _⟩
      exact (h.exact_prefixes length).mp m'
    exact r.imp (fun e => (inv_mul_eq_one.mp e).symm) mul_left_cancel
  rintro (rfl|rfl)
  · exact d.first.multiple bad
  exact d.second.multiple bad

theorem Marking.ten (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (size : #C ≤ 5) :
    #(A*B) = 10 ∧ ActiveIn (A*B) C {p,q} := by
  have all : ∀ t, Multiple A B t → t = p ∨ t = q :=
    fun _ => (d.exact_prefixes h2 bad ca cb hc size).mp
  have n := d.num_products all
  rw [ca,cb] at n
  exact ⟨by omega,(d.active_pair bad all).2⟩

/-- Every row belongs to one of the two repeated prefixes. All other
products of the first two factors have a unique representation. -/
theorem ten_prefixes (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (size : #C ≤ 5) :
    #(A*B) = 10 ∧ ∃ p q, Marking A B C p q ∧
      (∀ t, Multiple A B t ↔ t = p ∨ t = q) ∧ (∀ t, Active A B C t ↔ t = p ∨ t = q) := by
  obtain ⟨p,q,d⟩ := marking_exists h2 bad ca cb hc
  have all := fun t => d.exact_prefixes (t := t) h2 bad ca cb hc size
  exact ⟨(d.ten h2 bad ca cb hc size).1,p,q,d,all,(d.active_pair bad (fun t => (all t).mp)).1⟩

#print axioms Marking.exact_prefixes
#print axioms Marking.ten
#print axioms ten_prefixes

end Kourovka.«20.12»
