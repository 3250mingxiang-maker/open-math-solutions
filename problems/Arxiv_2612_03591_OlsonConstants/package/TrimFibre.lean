/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BlockCover
public import Choices
public import LastWidth
public import Middle

/-!
# Covering a single fibre using a set of bounded weight
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

omit [Fintype G] in
theorem union_weight {T : Finset G} (_ss : S ⊆ A) (st : T ⊆ A)
    (nn : ∀ i ∈ A, 0 ≤ (f i).2) :
    weight (S ∪ T) f ≤ weight S f + weight T f := by
  have dis : Disjoint S (T \ S) := disjoint_sdiff
  have same : S ∪ (T \ S) = S ∪ T := by ext x; simp
  have remain := weight_mono (fun i hi => nn i (st hi)) (show T \ S ⊆ T from sdiff_subset)
  rw [← same,weight_union f dis]
  omega

omit [Fintype G] in
theorem trim_targets (nn : ∀ i ∈ D, 0 ≤ (f i).2) (X : Finset G)
    (enough : ∀ x ∈ X, 2 ≤ (reps D f (x,l)).card) :
    ∃ S ⊆ D, weight S f ≤ 2*X.card*l ∧ ∀ x ∈ X, 2 ≤ (reps S f (x,l)).card := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp [weight],by simp⟩
  | @insert x X fresh ih =>
    obtain ⟨S,sub,low,done⟩ := ih (fun i hi => enough i (mem_insert_of_mem hi))
    obtain ⟨U,hu,V,hv,ne⟩ := one_lt_card.mp
      (show 1 < (reps D f (x,l)).card from enough x (mem_insert_self _ _))
    obtain ⟨su,eq₁⟩ := mem_reps.mp hu
    obtain ⟨sv,eq₂⟩ := mem_reps.mp hv
    have top : S ∪ (U ∪ V) ⊆ D := union_subset sub (union_subset su sv)
    refine ⟨_,top,?_,?_⟩
    · have one := union_weight su sv nn
      have both := union_weight sub (union_subset su sv) nn
      have wu : weight U f = l := congrArg Prod.snd eq₁
      have wv : weight V f = l := congrArg Prod.snd eq₂
      rw [card_insert_of_notMem fresh]
      push_cast
      nlinarith
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact one_lt_card.mpr ⟨U,mem_reps.mpr
        ⟨subset_union_left.trans subset_union_right,eq₁⟩,V,mem_reps.mpr
        ⟨subset_union_right.trans subset_union_right,eq₂⟩,ne⟩
    exact (done _ hy).trans (card_le_card (fun s hs => mem_reps.mpr
      ⟨(mem_reps.mp hs).1.trans subset_union_left,(mem_reps.mp hs).2⟩))

theorem single_height (box : Strip p A E f h L) (sub : D ⊆ E)
    (low : (L+1)*h+4 ≤ 2*D.card) :
    Prepared p D f 1 (L+1) ((2*(h : ℤ)-1)*(L+1)) := by
  let z : ℤ := L+1
  have sa := sub.trans box.part
  have cov := block_cover (a := 1) (b := (L : ℤ)) box.onto
    (fun i hi => box.diagram i (sa hi)) (rect_inj box sa)
    (fun i hi => ⟨box.tall _ (sub hi),box.hi _ (sa hi)⟩) 0
    (by rw [← box.size,show ((L : ℤ)-1+1).toNat = L by omega,add_zero]; exact low)
  let X := univ.filter fun x : G => p x = (z : ZMod q)
  have size : X.card ≤ h := by
    rw [box.size,Nat.card_eq_fintype_card]
    exact fibre_le_kernel p univ _
  obtain ⟨S,ss,cost,cover⟩ := trim_targets (l := z) (fun i hi => box.nn i (sa hi)) X
    (fun x hx => cov z (by unfold z; omega) (by unfold z; omega) _ (mem_filter.mp hx).2)
  refine ⟨S,ss,z,z,?_,by omega,le_rfl,?_⟩
  · intro j lo hi x hx
    obtain rfl := lo.antisymm hi
    exact cover _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have le : (X.card : ℤ) ≤ h := by omega
  unfold z at *
  nlinarith [mul_le_mul_of_nonneg_right le (show (0 : ℤ) ≤ L+1 by omega)]

#print axioms union_weight
#print axioms trim_targets
#print axioms single_height

end Arxiv.«2612.03591».Threshold
