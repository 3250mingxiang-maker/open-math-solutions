/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import repeated_layers

/-!
# Kourovka 20.12. Overlap bounds for the rows and middle letters of any two products
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

def StepDomain (S : Finset G) (t : G) : Finset G := S.filter fun x => x*t ∈ S

/-- At most one missing right translate forces every point into a
common coset of the cyclic subgroup of the translating element. -/
theorem one_exit_coset (h2 : HasUniqueNProd 2 G) (ht : t ≠ 1) (hs : S.Nonempty)
    (almost : #S ≤ #(StepDomain S t)+1) :
    ∃ z ∈ S, ∀ x ∈ S, z⁻¹*x ∈ Subgroup.zpowers t := by
  obtain ⟨z,hz,out⟩ := shift_exit h2 ht hs
  refine ⟨z,hz,?_⟩
  let R := S.filter fun x => z⁻¹*x ∉ Subgroup.zpowers t
  intro y hy
  by_contra ny
  have inside : R.Nonempty := ⟨y,mem_filter.mpr ⟨hy,ny⟩⟩
  obtain ⟨x,hx,bound⟩ := shift_exit h2 ht inside
  obtain ⟨mem,far⟩ := mem_filter.mp hx
  have endx : x*t ∉ S := by
    intro hit
    apply bound
    refine mem_filter.mpr ⟨hit,?_⟩
    intro inH
    have ht' : t ∈ Subgroup.zpowers t := Subgroup.mem_zpowers t
    have back := (Subgroup.zpowers t).mul_mem inH ((Subgroup.zpowers t).inv_mem ht')
    rw [← mul_assoc,mul_inv_cancel_right] at back
    exact far back
  have size := card_sdiff_add_card_eq_card (show StepDomain S t ⊆ S from filter_subset _ _)
  have few : #(S \ StepDomain S t) ≤ 1 := by omega
  have eq : z = x := card_le_one.mp few z
    (mem_sdiff.mpr ⟨hz,fun k => out (mem_filter.mp k).2⟩) x
    (mem_sdiff.mpr ⟨mem,fun k => endx (mem_filter.mp k).2⟩)
  apply far
  simp [eq]

theorem middle_domain (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (cb : 3 ≤ #B) (hc : C.Nonempty) (ht : t ≠ 1) :
    #(StepDomain B t)+2 ≤ #B := by
  by_contra! small
  obtain ⟨z,_,inside⟩ := one_exit_coset h2 ht (card_pos.mp (show 0 < #B by omega)) (by omega)
  apply move_bad bad 1 z⁻¹ 1 1
  apply cyclic_middle (z := t) h2 (ha.image _) (by rwa [move_card]) (hc.image _)
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_move.mp hv
  simpa using inside x hx

theorem first_domain_inv (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (ht : t ≠ 1) :
    #(StepDomain A⁻¹ t)+2 ≤ #A := by
  by_contra! small
  obtain ⟨z,_,inside⟩ := one_exit_coset h2 ht ha.inv (by rw [card_inv]; omega)
  have no := move_bad bad 1 z⁻¹ 1 1
  have pin (x : G) (hx : x ∈ move 1 z⁻¹ A) : x ∈ Subgroup.zpowers t := by
    obtain ⟨i,hi,rfl⟩ := mem_move.mp hx
    simpa using (Subgroup.zpowers t).inv_mem (inside _ (inv_mem_inv hi))
  apply no_abelian_cover h2 (ha.image _) (hb.image _) (hc.image _)
    (Subset.refl (move 1 z⁻¹ A)) (z := 1) _ (fun _ hp _ hd u => multiple_left no hp hd u)
  intro i hi j hj
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (pin _ hi)
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp (pin _ hj)
  simp only [inv_one,one_mul]
  show _ * _ = _ * _
  rw [← zpow_add,← zpow_add,add_comm]

theorem shared_rows_bound (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (cb : 3 ≤ #B) (hc : C.Nonempty) (ne : p ≠ q) :
    #(rowSet A B p ∩ rowSet A B q) + 2 ≤ #B := by
  have nt : p⁻¹*q ≠ 1 := fun e => ne (inv_mul_eq_one.mp e)
  apply le_trans _ (middle_domain h2 bad ha cb hc nt)
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (fun a => a⁻¹*p)
  · intro a h
    obtain ⟨u,v⟩ := mem_inter.mp h
    obtain ⟨_,b,hb,eq⟩ := mem_rowSet.mp u
    obtain ⟨_,d,hd,eq'⟩ := mem_rowSet.mp v
    change a⁻¹*p ∈ StepDomain B (p⁻¹*q)
    apply mem_filter.mpr
    constructor
    · rwa [← eq,inv_mul_cancel_left]
    rwa [← mul_assoc,mul_inv_cancel_right,← eq',inv_mul_cancel_left]
  exact fun _ _ _ _ e => inv_injective (mul_right_cancel e)

theorem shared_letters_bound (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (ne : p ≠ q)
    (hit : ∀ i ∈ S, Uses A B p i ∧ Uses A B q i) : #S + 2 ≤ #A := by
  have nt : p*q⁻¹ ≠ 1 := fun e => ne (mul_inv_eq_one.mp e)
  apply le_trans _ (first_domain_inv h2 bad ha hb hc nt)
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (fun i => i*p⁻¹)
  · intro i h
    obtain ⟨⟨_,a,hA,eq⟩,⟨_,d,hD,eq'⟩⟩ := hit i h
    change i*p⁻¹ ∈ StepDomain A⁻¹ (p*q⁻¹)
    apply mem_filter.mpr
    constructor
    · rw [← eq,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
      exact inv_mem_inv hA
    rw [← mul_assoc,inv_mul_cancel_right,← eq',mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
    exact inv_mem_inv hD
  exact fun _ _ _ _ e => mul_right_cancel e

#print axioms one_exit_coset
#print axioms middle_domain
#print axioms first_domain_inv
#print axioms shared_rows_bound
#print axioms shared_letters_bound

end Kourovka.«20.12»
