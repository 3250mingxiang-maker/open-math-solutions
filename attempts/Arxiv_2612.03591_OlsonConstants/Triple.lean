/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ProjectedRow
public import Profile

/-!
# Both bounds at three times a prime

Decompose into a prime kernel and a pair of opposite cosets. The choice
of a lift of the quotient generator needs no splitting assumption.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Projection

open Finset
open Support

variable {G : Type*} [AddCommGroup G]

theorem orientation_injective [DecidableEq G] {A : Finset G}
    (hf : IsZeroSumFree A) (R : Finset G) : Set.InjOn (signed R id) (↑A : Set G) := by
  intro x hx y hy he
  by_contra hn
  apply hf {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (insert_nonempty _ _)
  rw [sum_pair hn]
  simp only [signed,id_eq] at he
  split at he <;> split at he
  · exact (hn (neg_injective he)).elim
  · rw [← he,add_neg_cancel]
  · rw [he,neg_add_cancel]
  · exact (hn he).elim

variable {p : ℕ} [Fact p.Prime]

private theorem two_fibres (A X Y R : Finset G) (hx : X ⊆ A) (hy : Y ⊆ A)
    (hd : Disjoint X Y) (hr : R ⊆ Y) (w : G → G) (f : G → ZMod p)
    (j : ZMod p →+ G) (g : G)
    (hw : Set.InjOn w (↑A : Set G))
    (ux : ∀ i ∈ X, w i = j (f i)) (uy : ∀ i ∈ Y, w i = j (f i) + g)
    (hu : ∀ S ⊆ A, (∑ i ∈ S, w i) = ∑ i ∈ R, w i → S = R) :
    let P := X.image f
    let B := Y.image f
    let T := R.image f
    P.card = X.card ∧ B.card = Y.card ∧ T.card = R.card ∧
    (∀ S ⊆ P, ∀ U ⊆ B, j ((∑ i ∈ S, i) + ∑ i ∈ U, i) + U.card • g =
        j (∑ i ∈ T, i) + T.card • g → S = ∅ ∧ U = T) := by
  classical
  have ix : Set.InjOn f (↑X : Set G) := by
    intro a ha b hb h
    apply hw (hx ha) (hx hb)
    rw [ux a ha,ux b hb,h]
  have iy : Set.InjOn f (↑Y : Set G) := by
    intro a ha b hb h
    apply hw (hy ha) (hy hb)
    rw [uy a ha,uy b hb,h]
  have ir : Set.InjOn f (↑R : Set G) := iy.mono hr
  have sumY (U : Finset G) (hU : U ⊆ Y) :
      ∑ i ∈ U, w i = j (∑ i ∈ U, f i) + U.card • g := by
    rw [sum_congr rfl (fun i hi => uy i (hU hi)),sum_add_distrib,sum_const,map_sum]
  refine ⟨card_image_of_injOn ix, card_image_of_injOn iy,card_image_of_injOn ir,?_⟩
  intro S hs U ht he
  obtain ⟨S',hs',rfl⟩ := subset_image_iff.mp hs
  obtain ⟨U',ht',rfl⟩ := subset_image_iff.mp ht
  have is' : Set.InjOn f (↑S' : Set G) := ix.mono hs'
  have it' : Set.InjOn f (↑U' : Set G) := iy.mono ht'
  rw [sum_image is',sum_image it',sum_image ir,card_image_of_injOn it',
    card_image_of_injOn ir] at he
  have heq : S' ∪ U' = R := by
    apply hu _ (union_subset (hs'.trans hx) (ht'.trans hy))
    rw [sum_union (hd.mono hs' ht'),sumY U' ht',sumY R hr,
      sum_congr rfl (fun i hi => ux i (hs' hi)),← map_sum,← add_assoc,← map_add]
    exact he
  have hem : S' = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    have hi' : i ∈ R := heq ▸ mem_union_left U' hi
    exact disjoint_left.mp hd (hs' hi) (hr hi')
  rw [hem,empty_union] at heq
  simp [hem,heq]


/-- A prime kernel with cyclic quotient of order three. -/
theorem quotient_three_triangle (h2 : (2 : ZMod p) ≠ 0)
    (π : G →+ ZMod 3) (g : G) (hg : π g = 1)
    (j : ZMod p →+ G) (hj : Function.Injective j)
    (hl : ∀ x : G, π x = 0 → ∃ u, j u = x)
    {A : Finset G} (hf : IsZeroSumFree A) :
    A.card * (A.card+1) ≤ 6*p+2 := by
  classical
  let X := A.filter fun x => π x = 0
  let Y := A.filter fun x => π x ≠ 0
  let R := A.filter fun x => π x = -1
  let w := signed R (id : G → G)
  have hx : X ⊆ A := filter_subset _ _
  have hy : Y ⊆ A := filter_subset _ _
  have hd : Disjoint X Y := disjoint_left.mpr fun _ h k =>
    (mem_filter.mp k).2 (mem_filter.mp h).2
  have hr : R ⊆ Y := by
    intro x h
    obtain ⟨hx,hπ⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hx,by rw [hπ]; decide⟩
  have hxy : X.card + Y.card = A.card := card_filter_add_card_filter_not _
  have hu : ∀ S ⊆ A, (∑ i ∈ S, w i) = ∑ i ∈ R, w i → S = R := by
    apply (signing_iff (hr.trans hy) w).mp
    have he : signed R w = id := by
      funext i
      by_cases hi : i ∈ R <;> simp [w,signed,hi]
    rw [he]
    exact hf
  have choose_f (x : G) : ∃ u : ZMod p,
      (x ∈ X → w x = j u) ∧ (x ∈ Y → w x = j u + g) := by
    by_cases hX : x ∈ X
    · have hR : x ∉ R := fun h => disjoint_left.mp hd hX (hr h)
      have h0 : π (w x) = 0 := by
        simpa [w,signed,hR] using (mem_filter.mp hX).2
      obtain ⟨u,hu'⟩ := hl _ h0
      exact ⟨u,fun _ => hu'.symm,fun h => (disjoint_left.mp hd hX h).elim⟩
    by_cases hY : x ∈ Y
    · obtain ⟨ha,hπ⟩ := mem_filter.mp hY
      have h0 : π (w x - g) = 0 := by
        rw [map_sub,hg,sub_eq_zero]
        by_cases hR : x ∈ R
        · simp [w,signed,hR,(mem_filter.mp hR).2]
        · have hne : π x ≠ -1 := fun h => hR (mem_filter.mpr ⟨ha,h⟩)
          have hv : ∀ a : ZMod 3, a ≠ 0 → a ≠ -1 → a = 1 := by decide
          simp [w,signed,hR,hv _ hπ hne]
      obtain ⟨u,hu'⟩ := hl _ h0
      exact ⟨u,fun h => (hX h).elim, fun _ => sub_eq_iff_eq_add.mp hu'.symm⟩
    exact ⟨0,fun h => (hX h).elim,fun h => (hY h).elim⟩
  choose f hfx hfy using choose_f
  let P := X.image f
  let B := Y.image f
  let T := R.image f
  have hb : T ⊆ B := image_mono f hr
  obtain ⟨hp,hB,_,huniq⟩ := two_fibres A X Y R hx hy hd hr w f j g
    (orientation_injective hf R) hfx hfy hu
  have hfree : IsZeroSumFree P := by
    intro S hs hn he
    apply hn.ne_empty
    exact (huniq S hs T hb (by rw [he,zero_add])).1
  have hm : A.card = P.card + B.card := by
    change A.card = (X.image f).card + (Y.image f).card
    rw [hp,hB,hxy]
  rw [hm]
  apply third_triangle _ _ _ p (card_le_card hb)
  intro r hr' ht'
  have hπ : π (T.card • g - r • g) = 0 := by
    rw [map_sub,map_nsmul,map_nsmul,hg,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,
      sub_eq_zero]
    exact ((ZMod.natCast_eq_natCast_iff _ _ 3).mpr ht').symm
  obtain ⟨b,hb'⟩ := hl _ hπ
  let z := (∑ i ∈ T, i) + b
  have hz (he : r = T.card) : z = ∑ i ∈ T, i := by
    have h0 : b = 0 := hj (by rw [hb',he,sub_self,map_zero])
    simp [z,h0]
  apply single_row h2 P B T hb r hr' z hz hfree
  intro S hS U hU hcard hsum
  apply huniq S hS U hU
  rw [hcard,hsum,show z = (∑ i ∈ T, i) + b from rfl,map_add,hb']
  abel


theorem with_quotient_three (h2 : (2 : ZMod p) ≠ 0)
    (π : G →+ ZMod 3) (g : G) (hg : π g = 1)
    (j : ZMod p →+ G) (hj : Function.Injective j)
    (hl : ∀ x : G, π x = 0 → ∃ u, j u = x)
    {A : Finset G} (hf : IsZeroSumFree A) :
    A.card * A.card < 6*p := by
  have ht := quotient_three_triangle h2 π g hg j hj hl hf
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  by_cases h : A.card ≤ 2
  · nlinarith
  · nlinarith

theorem prime_equiv (H : Type*) [AddCommGroup H] (h : Nat.card H = p) :
    Nonempty (ZMod p ≃+ H) := by
  have e : Nonempty (ZMod (Nat.card H) ≃+ H) :=
    ⟨zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card h)⟩
  rwa [h] at e

variable [Fintype G]

theorem triple_prime_triangle (hp : 2 < p) (hc : Fintype.card G = 3*p)
    {A : Finset G} (hf : IsZeroSumFree A) : A.card * (A.card+1) ≤ 6*p+2 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2)]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p (G := G)
    (by rw [hc]; exact dvd_mul_left _ _)
  let H := AddSubgroup.zmultiples x
  have hh : Nat.card H = p := (Nat.card_zmultiples x).trans hx
  have hq : Nat.card (G ⧸ H) = 3 := by
    have he := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [hh,Nat.card_eq_fintype_card,hc] at he
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) he.symm
  let e := Classical.choice (prime_equiv H hh)
  let e' := (Classical.choice (prime_equiv (G ⧸ H) hq)).symm
  let j := H.subtype.comp e.toAddMonoidHom
  let π := e'.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  have hj : Function.Injective j := fun _ _ he => e.injective (Subtype.ext he)
  obtain ⟨g,hg⟩ := (e'.surjective.comp (QuotientAddGroup.mk'_surjective H)) 1
  refine quotient_three_triangle h2 π g hg j hj ?_ hf
  intro a h
  have ha : a ∈ H := (QuotientAddGroup.eq_zero_iff a).mp
    (e'.injective (h.trans (map_zero e').symm))
  obtain ⟨z,hz⟩ := e.surjective ⟨a,ha⟩
  exact ⟨z,congrArg Subtype.val hz⟩

theorem triple_prime_square (hp : 2 < p) (hc : Fintype.card G = 3*p)
    {A : Finset G} (hf : IsZeroSumFree A) : A.card * A.card < 6*p := by
  have ht := triple_prime_triangle hp hc hf
  by_cases h : A.card ≤ 2
  · nlinarith
  · nlinarith

open Bounds

/-- The sharper target holds for every group of order three times an odd prime. -/
theorem target_three_prime (hp : 2 < p) (hc : Fintype.card G = 3*p) : TargetExcluded G := by
  intro A size hf
  have bound := triple_prime_triangle hp hc hf
  unfold target at size
  split at size
  · next h =>
    obtain ⟨_,s,hs,eq⟩ := h.1
    rw [exceptional_value hs eq] at size
    rw [hc] at eq
    nlinarith
  · have le : A.card ≤ candidate (Fintype.card G) :=
      (covered_iff_candidate (by omega)).mp (.inr (.inl (by omega)))
    omega

/-- Both statements including at order nine. -/
theorem both_triple_prime (hp : 2 < p) (hc : Fintype.card G = 3*p) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  have ex := target_conclusions (target_three_prime hp hc)
  exact ⟨ex.1,ex.2.1⟩

#print axioms orientation_injective
#print axioms two_fibres
#print axioms quotient_three_triangle
#print axioms with_quotient_three
#print axioms prime_equiv
#print axioms triple_prime_triangle
#print axioms triple_prime_square
#print axioms target_three_prime
#print axioms both_triple_prime

end Arxiv.«2612.03591».Projection
