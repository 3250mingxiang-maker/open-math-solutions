/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import four_by_four

/-!
# Kourovka 20.12. Size bounds from the four-by-five exclusion
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem two_in_middle (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) : 2 ≤ #B := by
  obtain ⟨p,hp,c,mc,one⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (ha.mul hb) hc
  obtain ⟨a,_,i,hi,b,_,j,hj,ne,e,r⟩ := multiple_left bad hp mc one
  have ij : i ≠ j := by rintro rfl;exact ne (mul_right_cancel (e.trans r.symm))
  have le := card_le_card (show ({i,j} : Finset G) ⊆ B by simp [insert_subset_iff,singleton_subset_iff,hi,hj])
  rwa [card_pair ij] at le

theorem three_ends_four (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 3) : 4 ≤ #A ∧ 4 ≤ #C := by
  have left {X Y Z : Finset G} (g : ¬ Triple X Y Z)
      (nx : X.Nonempty) (ny : Y.Nonempty) (nz : Z.Nonempty) (m : #Y ≤ 3) : 4 ≤ #X := by
    have bound := outer_three h2 g nx ny nz
    by_contra! low
    have := middle_four h2 g (by omega) ny nz
    omega
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun g => bad (reverse_triple g)
  exact ⟨left bad ha hb hc cb,by simpa using left rev hc.inv hb.inv ha.inv (by simpa)⟩

/-- A bad product of this kind must have at least thirteen elements
in the three sets combined and at least seventy-two input tuples. -/
theorem size_from_five (h2 : HasUniqueNProd 2 G)
    (five : ∀ {X Y Z : Finset G}, #X=4 → #Y=3 → #Z=5 → Triple X Y Z)
    (bad : ¬ Triple A B C) (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (cb : #B ≤ 3) : 13 ≤ #A+#B+#C ∧ 72 ≤ #A*#B*#C := by
  by_cases small : #B ≤ 2
  · obtain ⟨a,c⟩ := binary_ends h2 bad ha hb hc small
    have b := two_in_middle h2 bad ha hb hc
    exact ⟨by omega,Nat.mul_le_mul (Nat.mul_le_mul a b) c⟩
  have b : #B = 3 := by omega
  obtain ⟨a,c⟩ := three_ends_four h2 bad ha hb hc cb
  have size : 13 ≤ #A+#B+#C := by
    by_contra! low
    rcases (show (#A=4 ∧ #C=4) ∨ (#A=4 ∧ #C=5) ∨ (#A=5 ∧ #C=4) by omega) with h|h|h
    · exact bad (triple_434 h2 h.1 b h.2)
    · exact bad (five h.1 b h.2)
    exact bad (reverse_triple (five (by rw [card_inv,h.2]) (by rw [card_inv,b])
      (by rw [card_inv,h.1])))
  refine ⟨size,?_⟩
  rcases (show 6 ≤ #A ∨ 6 ≤ #C ∨ (5 ≤ #A ∧ 5 ≤ #C) by omega) with h|h|h
  · exact Nat.mul_le_mul (Nat.mul_le_mul h b.ge) c
  · exact Nat.mul_le_mul (Nat.mul_le_mul a b.ge) h
  exact (show 72 ≤ 5*3*5 by decide).trans (Nat.mul_le_mul (Nat.mul_le_mul h.1 b.ge) h.2)

#print axioms two_in_middle
#print axioms three_ends_four
#print axioms size_from_five

end Kourovka.«20.12»
