/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import protected_slices

/-!
# Kourovka 20.12. Every repeated prefix or suffix has two distinct grouping partners
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem Multiple.partners (h : Multiple A B t) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (size : #C ≤ 5) :
    ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧ UniqueMul (A*B) C t c ∧ UniqueMul (A*B) C t d := by
  obtain ⟨p,q,m⟩ := marking_exists h2 bad ca cb hc
  have open_at {v w : G} (z : Marking A B C v w) := z.survives h2 bad ca cb hc
    (show (1 : Finset G).Nonempty from ⟨1,mem_singleton_self _⟩)
  rcases (m.exact_prefixes h2 bad ca cb hc size).mp h with e|e
  · simpa only [e,mul_one] using open_at m
  simpa only [e,mul_one] using open_at m.symm

theorem Multiple.partners_right (h : Multiple B C t) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (cc : #C = 4) (cb : #B = 3) (ha : A.Nonempty) (size : #A ≤ 5) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ UniqueMul A (B*C) i t ∧ UniqueMul A (B*C) j t := by
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun r => bad (reverse_triple r)
  have m : Multiple C⁻¹ B⁻¹ t⁻¹ :=
    Multiple.reversed (by simpa only [inv_inv] using h)
  obtain ⟨v,hv,w,hw,ne,left,right⟩ := m.partners h2 rev (by rwa [card_inv])
    (by rwa [card_inv]) ha.inv (by rwa [card_inv])
  obtain ⟨i,hi,rfl⟩ := mem_inv.mp hv
  obtain ⟨j,hj,rfl⟩ := mem_inv.mp hw
  have go {a : G} (k : UniqueMul (C⁻¹*B⁻¹) A⁻¹ t⁻¹ a⁻¹) : UniqueMul A (B*C) a t := by
    intro p r hp hr e
    have l : r⁻¹ ∈ C⁻¹*B⁻¹ := by
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp hr
      rw [mul_inv_rev]
      exact mul_mem_mul (inv_mem_inv hc) (inv_mem_inv hb)
    have z := k l (inv_mem_inv hp) (by rw [← mul_inv_rev,e,mul_inv_rev])
    exact ⟨inv_injective z.2,inv_injective z.1⟩
  exact ⟨_,hi,_,hj,fun e => ne (congrArg Inv.inv e),go left,go right⟩

omit [Group G] [DecidableEq G] in
theorem both_values {P : G → Prop} (v : ∃ i, ∃ j, i ≠ j ∧ P i ∧ P j)
    (limit : ∀ i, P i → i = a ∨ i = b) : P a ∧ P b := by
  obtain ⟨i,j,ne,hi,hj⟩ := v
  rcases limit _ hi with rfl|rfl <;> rcases limit _ hj with rfl|rfl
  · contradiction
  · exact ⟨hi,hj⟩
  · exact ⟨hj,hi⟩
  contradiction

#print axioms Multiple.partners
#print axioms Multiple.partners_right
#print axioms both_values

end Kourovka.«20.12»
