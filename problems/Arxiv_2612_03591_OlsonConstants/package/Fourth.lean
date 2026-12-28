/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import EvenFibres
public import FourthSquare
public import KernelCount
public import Transfer
public import Support

/-!
# A cyclic factor of order four and an odd prime factor

Orient the two odd fibres together. Changing the count in the oriented
row by two is possible if the other parity of the even fibres contributes.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Projection

open Finset Support

variable {p : ℕ} [Fact p.Prime]

private theorem projected_four (A S Y R : Finset (ZMod 4 × ZMod p))
    (hs : S ⊆ A) (hy : Y ⊆ A) (hd : Disjoint S Y) (hr : R ⊆ Y)
    (w : ZMod 4 × ZMod p → ZMod 4 × ZMod p) (f : ZMod 4 × ZMod p → ZMod p)
    (hw : Set.InjOn w (↑A : Set _))
    (ux : ∀ i ∈ S, w i = i) (uy : ∀ i ∈ Y, w i = (1,f i))
    (hu : ∀ T ⊆ A, (∑ i ∈ T, w i) = ∑ i ∈ R, w i → T = R) :
    let B := Y.image f
    let T := R.image f
    B.card = Y.card ∧ T.card = R.card ∧
      (∀ r ≤ B.card, r ≡ T.card [MOD 2] →
        let u := if r ≡ T.card [MOD 4] then (fibre S 0).card else (fibre S 2).card
        0 < u → u + r*(B.card-r) + (if r=T.card then 0 else 1) ≤ p) := by
  have iy : Set.InjOn f (↑Y : Set _) := by
    intro i hi j hj he
    apply hw (hy hi) (hy hj)
    rw [uy _ hi,uy _ hj,he]
  have ir : Set.InjOn f (↑R : Set _) := iy.mono hr
  have sumY (U) (hU : U ⊆ Y) :
      ∑ i ∈ U, w i = (U.card • (1 : ZMod 4),∑ i ∈ U, f i) := by
    rw [sum_congr rfl (fun i hi => uy i (hU hi))]
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  let T := R.image f
  refine ⟨card_image_of_injOn iy,card_image_of_injOn ir,?_⟩
  intro r hr' hr2
  let z : ZMod 4 := if r ≡ T.card [MOD 4] then 0 else 2
  have hz : z + r • (1 : ZMod 4) = T.card • (1 : ZMod 4) := toggle_count hr2
  have heq : (if r ≡ T.card [MOD 4] then (fibre S 0).card else (fibre S 2).card) =
      (fibre S z).card := by
    unfold z
    split <;> rfl
  dsimp only
  rw [heq]
  intro hpos
  apply fibre_capacity _ _ T (image_mono f hr) r hr' hpos
  · intro he
    have hz' : z = 0 := by simp [z,he,Nat.ModEq]
    rw [hz']
    exact zero_fibre _
  intro x hx U hU hcard hadd
  obtain ⟨P,hP,hP₁,hP₂⟩ := in_fibre.mp hx
  obtain ⟨Q,hQ,rfl⟩ := subset_image_iff.mp hU
  have iq : Set.InjOn f (↑Q : Set _) := iy.mono hQ
  have ht : T.card = R.card := card_image_of_injOn ir
  rw [card_image_of_injOn iq] at hcard
  change x + (∑ j ∈ Q.image f, j) = ∑ j ∈ R.image f, j at hadd
  rw [sum_image iq,sum_image ir] at hadd
  have hen : P ∪ Q = R := by
    apply hu _ (union_subset (hP.trans hs) (hQ.trans hy))
    rw [sum_union (hd.mono hP hQ),sumY Q hQ,sumY R hr,
      sum_congr rfl (fun i hi => ux i (hP hi))]
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sum,hP₁,hcard]
      rw [← ht]
      exact hz
    · simp only [Prod.snd_add,Prod.snd_sum,hP₂]
      exact hadd
  have hem : P = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    have hi' : i ∈ R := hen ▸ mem_union_left Q hi
    exact disjoint_left.mp hd (hP hi) (hr hi')
  rw [hem,empty_union] at hen
  rw [hem,sum_empty] at hP₂
  exact ⟨hP₂.symm,congrArg (fun D => D.image f) hen⟩

theorem four_prime_square (hp : 2 < p) {A : Finset (ZMod 4 × ZMod p)}
    (hf : IsZeroSumFree A) : A.card*A.card < 8*p := by
  let S := A.filter fun i => i.1=0 ∨ i.1=2
  let Y := A.filter fun i => ¬(i.1=0 ∨ i.1=2)
  let R := A.filter fun i => i.1 = -1
  let w := signed R id
  let f := fun i => (w i).2
  have hs : S ⊆ A := filter_subset _ _
  have hy : Y ⊆ A := filter_subset _ _
  have hd : Disjoint S Y := disjoint_left.mpr fun _ h k =>
    (mem_filter.mp k).2 (mem_filter.mp h).2
  have hr : R ⊆ Y := by
    intro x h
    obtain ⟨hx,hπ⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hx,by rw [hπ]; decide⟩
  have hsy : S.card + Y.card = A.card := card_filter_add_card_filter_not _
  have hu : ∀ U ⊆ A, (∑ i ∈ U, w i) = ∑ i ∈ R, w i → U = R := by
    apply (signing_iff (hr.trans hy) w).mp
    have he : signed R w = id := by
      funext i
      by_cases hi : i ∈ R <;> simp [w,signed,hi]
    rw [he]
    exact hf
  have hin : Set.InjOn w (↑A : Set _) := by
    intro x hx y hy he
    by_contra hn
    apply hf {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (insert_nonempty _ _)
    rw [sum_pair hn]
    simp only [w,signed,id_eq] at he
    split at he <;> split at he
    · exact (hn (neg_injective he)).elim
    · rw [← he,add_neg_cancel]
    · rw [he,neg_add_cancel]
    · exact (hn he).elim
  have ux (i) (hi : i ∈ S) : w i = i := by
    have hn : i ∉ R := fun h => disjoint_left.mp hd hi (hr h)
    simp [w,signed,hn]
  have uy (i) (hi : i ∈ Y) : w i = (1,f i) := by
    refine Prod.ext ?_ rfl
    obtain ⟨ha,hπ⟩ := mem_filter.mp hi
    by_cases h : i ∈ R
    · simp [w,signed,h,(mem_filter.mp h).2]
    · have hn : i.1 ≠ -1 := fun he => h (mem_filter.mpr ⟨ha,he⟩)
      have hv : ∀ a : ZMod 4, ¬(a=0 ∨ a=2) → a ≠ -1 → a = 1 := by decide
      simp [w,signed,h,hv _ hπ hn]
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2)]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hfree : IsZeroSumFree S := fun U hU => hf U (hU.trans hs)
  obtain ⟨a,c,hac,hsmall,he,ha⟩ := even_rows h2 S hfree (fun i hi => (mem_filter.mp hi).2)
  obtain ⟨hB,_,hlt⟩ := projected_four A S Y R hs hy hd hr w f hin ux uy hu
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have hn : (Y.image f).card ≤ p := by simpa [ZMod.card] using card_le_univ (Y.image f)
  rw [← hsy,← hB,← hac]
  exact fourth_square a c _ _ p _ _ hp hodd (card_le_card (image_mono f hr)) hn
    (card_pos.mpr ⟨_,zero_fibre S⟩) hsmall he ha hlt

theorem both_four_product (hp : 2 < p) :
    (∀ A : Finset (ZMod 4 × ZMod p),
      Real.sqrt (2 * Fintype.card (ZMod 4 × ZMod p)) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant (ZMod 4 × ZMod p) ≤
      olsonConstant (ZMod (Fintype.card (ZMod 4 × ZMod p))) := by
  have he : Even (Fintype.card (ZMod 4 × ZMod p)) := by
    rw [Fintype.card_prod,ZMod.card]
    exact Even.mul_right (by decide : Even (4 : ℕ)) _
  suffices her : ∀ A : Finset (ZMod 4 × ZMod p),
      Real.sqrt (2 * Fintype.card (ZMod 4 × ZMod p)) ≤ A.card → ¬ IsZeroSumFree A from
    ⟨her,Bounds.subocz_of_erdos_even he her⟩
  intro A hA hf
  have hn : A.card*A.card < 2 * Fintype.card (ZMod 4 × ZMod p) := by
    rw [Fintype.card_prod,ZMod.card,ZMod.card]
    linarith only [four_prime_square hp hf]
  have hr : (A.card : ℝ) * A.card < 2 * (Fintype.card (ZMod 4 × ZMod p) : ℝ) := by
    exact_mod_cast hn
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) * Fintype.card (ZMod 4 × ZMod p) by positivity),
    Real.sqrt_nonneg ((2 : ℝ) * Fintype.card (ZMod 4 × ZMod p))]

theorem both_four_cyclic (hp : 2 < p) :
    (∀ A : Finset (ZMod (4*p)),
      Real.sqrt (2 * Fintype.card (ZMod (4*p))) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant (ZMod (4*p)) ≤ olsonConstant (ZMod (Fintype.card (ZMod (4*p)))) := by
  have hcop : Nat.Coprime 2 p :=
    ((Fact.out : p.Prime).odd_of_ne_two hp.ne').coprime_two_left
  have hcop' : Nat.Coprime 4 p := hcop.pow_left 2
  exact Bounds.both_transport (ZMod.chineseRemainder hcop').toAddEquiv (both_four_product hp)

#print axioms projected_four
#print axioms four_prime_square
#print axioms both_four_product
#print axioms both_four_cyclic

end Arxiv.«2612.03591».Projection
