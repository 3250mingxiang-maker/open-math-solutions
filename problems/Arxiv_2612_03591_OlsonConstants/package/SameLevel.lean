/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import KernelChoice
public import Attained
public import Deficiency

/-!
# Filling one fibre by choices at a common height
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E S : Finset G} {f : G → G × ℤ} {h L : ℕ}

theorem same_level (box : Rectangle p A E f h L) (short : L ≤ 2) (r : ℕ)
    (limit : r ≤ turns A.card) :
    ∃ S ⊆ E, ∃ u : ℤ, ∃ X : Finset G, Attained p S f u X ∧ 0 < X.card ∧
      S.card ≤ 2*r ∧ weight S f = 2*u ∧ u ≤ 2*r ∧ factor h r*(h-X.card) ≤ h*h := by
  induction r with
  | zero =>
    refine ⟨∅,empty_subset _,0,{0},?_,by simp,by simp,by simp [weight],by simp,?_⟩
    · intro x hx
      rw [mem_singleton.mp hx]
      exact ⟨by simp,card_pos.mpr ⟨∅,mem_reps.mpr ⟨empty_subset _,by rw [sum_empty]; rfl⟩⟩⟩
    · rw [card_singleton,factor]
      have : h-1+1 = h := Nat.sub_add_cancel box.pos
      nlinarith [congrArg (fun a => h*a) this]
  | succ r ih =>
    obtain ⟨S,sub,u,X,hit,pos,num,eq,small,deficit⟩ := ih (by omega)
    by_cases full : h ≤ X.card
    · refine ⟨S,sub,u,X,hit,pos,by omega,eq,by omega,?_⟩
      simp [Nat.sub_eq_zero_of_le full]
    obtain ⟨k,hk,ne,low⟩ := good_shift box.size pos (by omega)
    obtain ⟨D,sd,big,w,row⟩ := unused_row (S := S) box (by omega)
    have de := sd.trans sdiff_subset
    have da := de.trans box.part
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
    refine ⟨_,insert_subset (de hj) (insert_subset (de hi) sub),_,_,grown,?_,?_,?_,?_,?_⟩
    · rw [shift_card]
      exact pos.trans_le (card_le_card subset_union_left)
    · rw [card_insert_of_notMem jj,card_insert_of_notMem ii]
      omega
    · rw [weight_insert jj,weight_insert ii,same,eq]
      omega
    · have := box.hi i (da hi)
      omega
    · rw [shift_card]
      exact factor_step box.pos deficit bound

theorem hit_full (box : Rectangle p A E f h L) (short : L ≤ 2) :
    ∃ S ⊆ E, ∃ u : ℤ, Fills p S f u u ∧ S.card ≤ 2*(turns A.card) ∧
      weight S f = 2*u ∧ u ≤ 2*((turns A.card : ℕ) : ℤ) := by
  obtain ⟨S,sub,u,X,hit,_,num,eq,small,deficit⟩ := same_level box short _ le_rfl
  have cap : 2*h ≤ 3*A.card := by nlinarith [box.short,Nat.mul_le_mul_right h box.levels]
  have hd := full_after_turns box.pos cap deficit
  exact ⟨S,sub,u,attained_fills hit (by rw [← box.size]; omega),num,eq,small⟩

#print axioms same_level
#print axioms hit_full

end Arxiv.«2612.03591».Threshold
