/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial
public import OddInterpolation

/-!
# Sums above zero and two in a quotient of order four
-/

@[expose] public section

namespace Arxiv.«2612.03591».Projection

open Finset Grid

variable {K : Type*} [Field K] [DecidableEq K]

/-- Field sums of choices projecting to z. -/
def fibre (S : Finset (ZMod 4 × K)) (z : ZMod 4) : Finset K :=
  (S.powerset.filter (fun T => (∑ i ∈ T, i.1) = z)).image (fun T => ∑ i ∈ T, i.2)

theorem in_fibre {S : Finset (ZMod 4 × K)} {z : ZMod 4} {u : K} :
    u ∈ fibre S z ↔ ∃ T ⊆ S, (∑ i ∈ T, i.1) = z ∧ (∑ i ∈ T, i.2) = u := by
  simp only [fibre,mem_image,mem_filter,mem_powerset,and_assoc]

theorem zero_fibre (S : Finset (ZMod 4 × K)) : 0 ∈ fibre S 0 :=
  in_fibre.mpr ⟨∅, empty_subset _,sum_empty,sum_empty⟩

private theorem lift_fibre (S : Finset (ZMod 4 × K)) (hf : IsZeroSumFree S)
    (T : Finset (ZMod 4 × K)) (ht : T ⊆ S.erase (2,0)) (hn : T.Nonempty)
    (hz : (∑ i ∈ T, i.1) = 0 ∨ (∑ i ∈ T, i.1) = 2) (he : (2,0) ∈ S) :
    (∑ i ∈ T, i.2) ∈ (fibre S 0).erase 0 ∧ (∑ i ∈ T, i.2) ∈ fibre S 2 := by
  have h := ht.trans (erase_subset _ _)
  have hx : ((2 : ZMod 4),(0 : K)) ∉ T := fun h' => notMem_erase _ _ (ht h')
  have hz' : (∑ i ∈ insert ((2 : ZMod 4),(0 : K)) T, i.2) = (∑ i ∈ T, i.2) := by
    rw [sum_insert hx]
    exact zero_add _
  have hg := insert_subset he h
  rcases hz with hh|hh
  · refine ⟨mem_erase.mpr ⟨?_,in_fibre.mpr ⟨T,h,hh,rfl⟩⟩,
      in_fibre.mpr ⟨_,hg,?_,hz'⟩⟩
    · intro heq
      apply hf T h hn
      exact Prod.ext (Prod.fst_sum.trans hh) (Prod.snd_sum.trans heq)
    · rw [sum_insert hx,hh,add_zero]
  · have hu : (∑ i ∈ insert ((2 : ZMod 4),(0 : K)) T, i.1) = 0 := by
      rw [sum_insert hx,hh]
      exact (by decide : (2 : ZMod 4)+2=0)
    refine ⟨mem_erase.mpr ⟨?_,in_fibre.mpr ⟨_,hg,hu,hz'⟩⟩,in_fibre.mpr ⟨T,h,hh,rfl⟩⟩
    intro heq
    apply hf _ hg (insert_nonempty _ _)
    exact Prod.ext (Prod.fst_sum.trans hu) (Prod.snd_sum.trans (hz'.trans heq))

private theorem even_digits (s : ZMod 4) (hs : s = 0 ∨ s = 2) :
    s = (if decide (s = 2) then 2 else 0) := by
  rcases hs with rfl | rfl <;> decide

private theorem twice_parity (n : ℕ) :
    n • (2 : ZMod 4) = if Even n then 0 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [succ_nsmul,ih,Nat.even_add_one]
    by_cases h : Even n <;> simp [h,show (2 : ZMod 4)+2=0 by decide]

private theorem decode_two (B : Finset (ZMod 4 × K)) (b : B → Bool)
    (hb : ∀ i : B, i.val.1 = if b i then 2 else 0)
    (T : Bool → Finset B) (hT : ∀ x, T x ⊆ row b x) (hne : ∃ x, (T x).Nonempty) :
    ∃ U ⊆ B, U.Nonempty ∧
      (∑ i ∈ U, i.1) = (if Even (T true).card then 0 else 2) ∧
      (∑ i ∈ U, i.2) = ∑ x, ∑ i ∈ T x, i.val.2 := by
  have hx (x : Bool) (i : B) (hi : i ∈ T x) : b i = x := (mem_filter.mp (hT x hi)).2
  have hd : Disjoint (T true) (T false) := by
    intro t ht hf
    have h : t ⊆ ∅ := by
      intro i hi
      have hh : true = false := (hx true i (ht hi)).symm.trans (hx false i (hf hi))
      contradiction
    exact h
  let V := T true ∪ T false
  have hv : V.Nonempty := by
    obtain ⟨x,i,hi⟩ := hne
    cases x
    · exact ⟨i,mem_union_right _ hi⟩
    · exact ⟨i,mem_union_left _ hi⟩
  refine ⟨V.image Subtype.val,image_subset_iff.mpr (fun i _ => i.property),hv.image _,?_,?_⟩
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he), show V = _ from rfl, sum_union hd]
    have h1 : (∑ i ∈ T true, i.val.1) = ∑ _i ∈ T true, (2 : ZMod 4) := by
      exact sum_congr rfl fun i hi => by rw [hb i,hx true i hi]; rfl
    have h0 : (∑ i ∈ T false, i.val.1) = 0 :=
      sum_eq_zero fun i hi => by rw [hb i,hx false i hi]; rfl
    rw [h1,h0,add_zero,sum_const,twice_parity]
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he), show V = _ from rfl, sum_union hd,
      Fintype.sum_bool]

private theorem even_separated (h2 : (2 : K) ≠ 0)
    (S B : Finset (ZMod 4 × K)) (hB : B = S.erase (2,0))
    (hf : IsZeroSumFree S) (b : B → Bool)
    (hb : ∀ i : B, i.val.1 = if b i then 2 else 0) (x : Bool) :
    Separated (row b x) (fun i => i.val.2) := by
  have hsub : B ⊆ S := hB.symm ▸ erase_subset _ _
  have h1 (i) (hi : i ∈ row b x) : i.val.1 = if x then 2 else 0 := by
    rw [hb i,(mem_filter.mp hi).2]
  intro i hi j hj
  refine ⟨fun he' => Subtype.ext (Prod.ext ((h1 i hi).trans (h1 j hj).symm) he'),?_⟩
  intro hn
  have hn' : i.val.2 + j.val.2 = 0 := eq_neg_iff_add_eq_zero.mp hn
  have hij : i.val ≠ j.val := by
    intro hij
    rw [← hij, ← two_mul] at hn'
    have hz := (mul_eq_zero.mp hn').resolve_left h2
    have ha : i.val ∈ S.erase (2,0) := (le_of_eq hB : B ⊆ S.erase (2,0)) i.property
    cases x
    · exact not_isZeroSumFree_of_zero_mem
        (show (0 : ZMod 4 × K) ∈ S by
          rw [← show i.val = 0 from Prod.ext (h1 i hi) hz]
          exact hsub i.property) hf
    · exact (mem_erase.mp ha).1 (Prod.ext (h1 i hi) hz)
  apply hf {i.val,j.val} (insert_subset (hsub i.property) (singleton_subset_iff.mpr
    (hsub j.property))) (insert_nonempty _ _)
  rw [sum_pair hij]
  refine Prod.ext (show i.val.1 + j.val.1 = 0 from ?_) hn'
  rw [h1 i hi,h1 j hj]
  cases x <;> decide


private theorem small_fibre (S : Finset (ZMod 4 × K)) (hc : S.card = 2)
    (x : ZMod 4 × K) (hx : x ∈ S) (h₁ : x.1 = 2) :
    (fibre S 0).card ≤ 2 := by
  let V := S.powerset.filter fun T => (∑ i ∈ T, i.1) = 0
  have erase (U W : Finset (ZMod 4 × K)) (hu : U ∈ V) (hw : W ∈ V)
      (he : U.erase x = W.erase x) (hi : x ∈ U) : x ∈ W := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at he
    have heq := sum_erase_add U Prod.fst hi
    rw [he, (mem_filter.mp hw).2, (mem_filter.mp hu).2, h₁] at heq
    exact (by decide : (0 : ZMod 4)+2 ≠ 0) heq
  have hin : Set.InjOn (fun U : Finset (ZMod 4 × K) => U.erase x) (↑V : Set _) := by
    intro U hu W hw he
    by_cases hi : x ∈ U
    · have hi' := erase U W hu hw he hi
      have he' := congrArg (insert x) he
      simpa [hi,hi'] using he'
    · have hi' : x ∉ W := fun h => hi (erase W U hw hu he.symm h)
      simpa [hi,hi'] using he
  have hs : V.card ≤ (S.erase x).powerset.card := by
    apply card_le_card_of_injOn _ _ hin
    intro U hu
    exact mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (mem_filter.mp hu).1))
  rw [card_powerset,card_erase_of_mem hx,hc] at hs
  exact card_image_le.trans hs

private theorem unrestricted_rows (h2 : (2 : K) ≠ 0)
    (S B : Finset (ZMod 4 × K)) (hB : B = S.erase (2,0))
    (hf : IsZeroSumFree S) (b : B → Bool)
    (hb : ∀ i : B, i.val.1 = if b i then 2 else 0) (he : (2,0) ∈ S)
    (D : Finset K) (hz : 0 ∉ D)
    (hd : ∀ u ∈ (fibre S 0).erase 0, u ∈ fibre S 2 → u ∈ D) :
    let a := (row b false).card
    let c := (row b true).card
    a*(a+1)+c*(c+1) ≤ 2*D.card := by
  let w (i : B) := i.val.2
  have ha := many_rows b w 1 D h2 (even_separated h2 S B hB hf b hb)
    hz (by simp) (by
      intro T hT hne y _ _ _
      obtain ⟨U,hu,hU,hu₁,hu₂⟩ := decode_two B b hb T hT hne
      have hq : (∑ i ∈ U, i.1) = 0 ∨ (∑ i ∈ U, i.1) = 2 := by rw [hu₁]; split <;> simp
      have h := lift_fibre S hf U (hu.trans (le_of_eq hB)) hU hq he
      unfold w
      rw [← hu₂]
      exact hd _ h.1 h.2)
  simp only [Fintype.sum_bool,MvPolynomial.totalDegree_one] at ha
  dsimp only
  omega

/-- The field capacities in the two fibres of even projection. -/
theorem even_rows (h2 : (2 : K) ≠ 0)
    (S : Finset (ZMod 4 × K)) (hf : IsZeroSumFree S) (hs : ∀ i ∈ S, i.1=0 ∨ i.1=2) :
    let x := (fibre S 0).card
    let y := (fibre S 2).card
    ∃ a c : ℕ, a+c = S.card ∧ (a=1 → c=1 → x ≤ 2) ∧
      a*(a+1)+c*(c+1)+2 ≤ 2*x+2*c ∧
      (a*(a+1)+c*(c+1)+2 ≤ 2*x ∨ a*(a+1)+c*(c+1)+2 ≤ 2*y + 2*c) := by
  let B := S.erase (2,0)
  let b (i : B) := decide (i.val.1 = 2)
  let a := (row b false).card
  let c := (row b true).card
  have hh : B ⊆ S := erase_subset _ _
  have hb (i : B) : i.val.1 = if b i then 2 else 0 := even_digits _ (hs _ (hh i.property))
  have hlen : a + c = B.card := by
    have h := card_rows b
    rw [Fintype.sum_bool,Fintype.card_coe,add_comm] at h
    exact h
  let D := (fibre S 0).erase 0
  have hd : D.card+1 = (fibre S 0).card := card_erase_add_one (zero_fibre _)
  dsimp only
  by_cases he : ((2 : ZMod 4),(0 : K)) ∈ S
  · have hcard : B.card+1 = S.card := card_erase_add_one he
    have hx := unrestricted_rows h2 S B rfl hf b hb he D (notMem_erase _ _)
      (fun _ h _ => h)
    have hy := unrestricted_rows h2 S B rfl hf b hb he ((fibre S 2).erase 0)
      (notMem_erase _ _) (fun _ h h' => mem_erase.mpr ⟨(mem_erase.mp h).1,h'⟩)
    have hy' : ((fibre S 2).erase 0).card + 1 = (fibre S 2).card := by
      apply card_erase_add_one
      exact in_fibre.mpr ⟨{(2,0)},singleton_subset_iff.mpr he,by simp,by simp⟩
    change a*(a+1)+c*(c+1) ≤ 2*D.card at hx
    change a*(a+1)+c*(c+1) ≤ 2*((fibre S 2).erase 0).card at hy
    refine ⟨a,c+1,by omega,fun ha hc => small_fibre S (by omega) _ he rfl,?_,Or.inr ?_⟩
    · linarith
    · linarith
  · have hB : B = S := erase_eq_of_notMem he
    have hw := parity_alternative h2 b (fun i => i.val.2) D (fibre S 2) (notMem_erase _ _)
      (even_separated h2 S B rfl hf b hb) (by
      intro T hT hne
      obtain ⟨U,hu,hU,hu₁,hu₂⟩ := decode_two B b hb T hT hne
      rw [← hu₂]
      by_cases h : Even (T true).card
      · rw [ite_eq_left h] at hu₁ ⊢
        refine mem_erase.mpr ⟨?_,in_fibre.mpr ⟨U,hu.trans hh,hu₁,rfl⟩⟩
        intro heq
        exact hf U (hu.trans hh) hU (Prod.ext (Prod.fst_sum.trans hu₁) (Prod.snd_sum.trans heq))
      · rw [ite_eq_right h] at hu₁ ⊢
        exact in_fibre.mpr ⟨U,hu.trans hh,hu₁,rfl⟩)
    change a*(a+1)+c*(c+1) ≤ 2*D.card + 2*c ∧
      (a*(a+1)+c*(c+1) ≤ 2*D.card ∨ a*(a+1)+c*(c+1)+2 ≤ 2*(fibre S 2).card+2*c) at hw
    have hc : a+c = S.card := hlen.trans (congrArg Finset.card hB)
    refine ⟨a,c,hc,?_,by omega,by omega⟩
    intro ha hce
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (row b true).card by change 0<c; omega)
    have hi' : b i = true := (mem_filter.mp hi).2
    exact small_fibre S (by omega) _ (hh i.property) (by rw [hb i, hi']; rfl)

#print axioms small_fibre
#print axioms unrestricted_rows
#print axioms even_rows

#print axioms in_fibre
#print axioms zero_fibre
#print axioms lift_fibre
#print axioms even_digits
#print axioms twice_parity
#print axioms decode_two
#print axioms even_separated

end Arxiv.«2612.03591».Projection
