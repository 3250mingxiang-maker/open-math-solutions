/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SameLevel

/-!
# Obtaining a doubly covered interval when there are one or two positive heights
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E S : Finset G} {f : G → G × ℤ} {h L : ℕ}

theorem short_double (box : Rectangle p A E f h L) (short : L ≤ 2) :
    ∃ S ⊆ E, ∃ u : ℤ, Covers p S f u u ∧ S.card ≤ 2*(turns A.card)+2 ∧
      weight S f = 2*u ∧ u ≤ 2*((turns A.card : ℕ) : ℤ)+2 := by
  obtain ⟨S,sub,u,fill,num,eq,small⟩ := hit_full box short
  obtain ⟨D,sd,big,w,row⟩ := unused_row (S := S) box (by omega)
  have de := sd.trans sdiff_subset
  have da := de.trans box.part
  have hl := many_rows box (by omega)
  obtain ⟨j,hj,i,hi,ji⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have ii := (mem_sdiff.mp (sd hi)).2
  have jj : j ∉ insert i S := fun h =>
    (mem_sdiff.mp (sd hj)).2 ((mem_insert.mp h).resolve_left ji)
  have same := (row j hj).trans (row i hi).symm
  have twice := doubled fill ii jj (box.diagram _ (da hi)) (box.diagram _ (da hj)) same
  refine ⟨_,insert_subset (de hj) (insert_subset (de hi) sub),_,twice,?_,?_,?_⟩
  · rw [card_insert_of_notMem jj,card_insert_of_notMem ii]
    omega
  · rw [weight_insert jj,weight_insert ii,same,eq]
    omega
  · have := box.hi i (da hi)
    omega

theorem unused_one (box : Rectangle p A E f h L) (two : L = 2)
    (size : S.card ≤ 2*(turns A.card)+2) : ∃ i ∈ E \ S, (f i).2 = 1 := by
  have hd := many_unused box size
  have cap := level_capacity box.diagram box.inj 2
  rw [← box.size] at cap
  rw [two] at hd
  by_contra! absent
  have sub : E \ S ⊆ A.filter (fun i => (f i).2 = 2) := by
    intro i hi
    have he := (mem_sdiff.mp hi).1
    have := box.tall i he
    have := box.hi i (box.part he)
    have := absent i hi
    exact mem_filter.mpr ⟨box.part he,by omega⟩
  have := card_le_card sub
  omega

theorem shallow_cover (box : Rectangle p A E f h L) (short : L ≤ 2) :
    Covers p A f (2*((turns A.card : ℕ) : ℤ)+2) (weight A f-(2*((turns A.card : ℕ) : ℤ)+2)) := by
  obtain ⟨S,sub,u,twice,num,eq,small⟩ := short_double box short
  have sa := sub.trans box.part
  have full := weight_mono box.nn sa
  by_cases low : L ≤ 1
  · exact seed_complete box.diagram sa box.nn twice
      (fun i hi _ => by have := box.hi i hi; omega) (by omega) small
  obtain ⟨i,hi,one⟩ := unused_one box (by omega) num
  obtain ⟨he,hn⟩ := mem_sdiff.mp hi
  have ha := box.part he
  have cov := Coverage.extend twice hn (box.diagram i ha) (by omega)
  exact seed_complete box.diagram (insert_subset ha sa) box.nn cov
    (fun j hj _ => by have := box.hi j hj; omega) (by rw [weight_insert hn]; omega) small

omit [Fintype G] [DecidableEq G] in
theorem shallow_large (box : Rectangle p A E f h L) (short : L ≤ 2) : 82 ≤ h := by
  nlinarith [box.dense,box.large,box.count,Nat.mul_le_mul_right h short]

theorem shallow_seed (box : Rectangle p A E f h L) (short : L ≤ 2)
    (high : 720 ≤ A.card) :
    ∃ B, EndpointSize h A.card B ∧ Covers p A f B (weight A f-B) := by
  have hh := shallow_large box short
  refine ⟨2*((turns A.card : ℕ) : ℤ)+2,⟨by omega,by omega,?_⟩,shallow_cover box short⟩
  intro _
  unfold turns
  split <;> omega

#print axioms shallow_large
#print axioms shallow_cover
#print axioms short_double
#print axioms unused_one
#print axioms shallow_seed

end Arxiv.«2612.03591».Threshold
