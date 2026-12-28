/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import StartingFibre
public import KernelChoice
public import Distances

/-!
# Running the same-height choices with an exact deficiency bound
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S R : Finset G} {f : G → G × ℤ} {h L j g : ℕ}

omit [Fintype G] in
theorem level_remaining (box : Strip p A E f h L) (hr : R ⊆ E)
    (base : A \ E ⊆ S) (sub : S ⊆ A \ R)
    (num : S.card ≤ A.card-E.card+2*j)
    (avail : 2*j+1+L*(h/2)+R.card ≤ E.card) :
    ∃ D ⊆ (A \ R) \ S, h < 2*D.card ∧ ∃ w : ℤ, ∀ i ∈ D, (f i).2 = w := by
  have inside : (A \ R) \ S ⊆ E := by
    intro i hi
    obtain ⟨ha,no⟩ := mem_sdiff.mp hi
    exact of_not_not fun bad => no (base (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,bad⟩))
  have le : L*(h/2) < ((A \ R) \ S).card := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset (hr.trans box.part)]
    have := card_le_card box.part
    omega
  obtain ⟨w,_,_,big⟩ := crowded box inside le
  exact ⟨_,filter_subset (fun i => (f i).2 = w) _,by omega,w,fun _ hi => (mem_filter.mp hi).2⟩

theorem level_run (box : Strip p A E f h L) (hr : R ⊆ E) (start : g ≤ (sums (A \ E) id).card)
    (j : ℕ) (avail : 2*j+1+L*(h/2)+R.card ≤ E.card) :
    ∃ S ⊆ A \ R, A \ E ⊆ S ∧ ∃ u : ℤ, ∃ X : Finset G, Attained p S f u X ∧
      0 < X.card ∧ S.card ≤ A.card-E.card+2*j ∧ weight S f = 2*u ∧
      u ≤ (j : ℤ)*L ∧ h-X.card ≤ holes h (h-g) j := by
  induction j with
  | zero =>
    obtain ⟨hit,eq,card⟩ := starting_fibre box
    have sub : A \ E ⊆ A \ R := by
      intro i hi
      obtain ⟨ha,no⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨ha,fun k => no (hr k)⟩
    exact ⟨_,sub,Subset.rfl,_,_,hit,by omega,by rw [card_sdiff_of_subset box.part]; omega,
      by simpa using eq,by simp,by rw [holes]; omega⟩
  | succ j ih =>
    obtain ⟨S,sub,base,u,X,hit,pos,num,eq,small,deficit⟩ := ih (by omega)
    by_cases full : h ≤ X.card
    · refine ⟨S,sub,base,u,X,hit,pos,by omega,eq,?_,by omega⟩
      push_cast
      nlinarith
    obtain ⟨k,hk,ne,low⟩ := good_shift box.size pos (by omega)
    obtain ⟨D,sd,big,w,row⟩ := level_remaining box hr base sub num (by omega)
    have de := sd.trans sdiff_subset
    have da := de.trans sdiff_subset
    obtain ⟨i,hi,j,hj,ji,move⟩ := row_difference hk ne
      (fun x hx => box.diagram x (da hx))
      (fun _ hx _ hy => box.inj (da hx) (da hy)) row (by rwa [← box.size])
    have ii := (mem_sdiff.mp (sd hi)).2
    have jj : j ∉ insert i S := fun h =>
      (mem_sdiff.mp (sd hj)).2 ((mem_insert.mp h).resolve_left ji)
    have same := (row j hj).trans (row i hi).symm
    have grown := attained_step hit ii jj (box.diagram _ (da hi)) same hk move
    have le := attained_le grown
    rw [shift_card,← box.size] at le
    have bound := omitted_after_choice (by omega : X.card < h) low le
    refine ⟨_,insert_subset (de hj) (insert_subset (de hi) sub),
      base.trans (Subset.trans (subset_insert _ _) (subset_insert _ _)),_,_,grown,?_,?_,?_,?_,?_⟩
    · rw [shift_card]
      exact pos.trans_le (card_le_card subset_union_left)
    · rw [card_insert_of_notMem jj,card_insert_of_notMem ii]
      omega
    · rw [weight_insert jj,weight_insert ii,same,eq]
      omega
    · have := box.hi i (da hi)
      push_cast
      nlinarith
    · rw [shift_card,holes,Nat.le_div_iff_mul_le box.pos,mul_comm _ h]
      exact bound.trans (Nat.mul_le_mul deficit deficit)

#print axioms level_remaining
#print axioms level_run

end Arxiv.«2612.03591».Threshold
