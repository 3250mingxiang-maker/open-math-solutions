/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial

/-!
A covering bound for a binary component and a component of odd prime power order.
We use sign characters over the prime field and a group algebra over that field.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Cover

open Finset AddMonoidAlgebra

variable {X G I J : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]

private theorem mass [DecidableEq G] (A : Finset X) (v : X → G) (z : X → ZMod p) :
    (∏ x ∈ A, (1 + single (v x) (z x))).coeff 0 =
      ∑ B ∈ A.powerset, if (∑ x ∈ B, v x) = 0 then ∏ x ∈ B, z x else 0 := by
  classical
  have hexp (B : Finset X) : (∏ x ∈ B, single (v x) (z x)) =
      single (∑ x ∈ B, v x) (∏ x ∈ B, z x) := by
    induction B using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | @insert x B hx ih =>
      rw [prod_insert hx, ih, single_mul_single, sum_insert hx, prod_insert hx]
  simp only [prod_one_add, coeff_sum, Finsupp.finsetSum_apply, hexp]
  apply sum_congr rfl
  intro B _
  split
  · next h => simp [h]
  · next h => simp [h]

def twist (e : I → X → ZMod p) (T : Finset I) (x : X) : ZMod p :=
  ∏ i ∈ T, e i x

variable [Fintype I]

theorem total_mass (A : Finset X) (v : X → G) (e : I → X → ZMod p)
    (h : ∀ B ⊆ A, B.Nonempty → (∑ x ∈ B, v x) = 0 → ∃ i, (∏ x ∈ B, e i x) = -1)
    (z : X → ZMod p) :
    (∑ T ∈ (univ : Finset I).powerset,
       (∏ x ∈ A, (1 + single (v x) (z x * twist e T x))).coeff 0) =
        (2 : ZMod p) ^ Fintype.card I := by
  classical
  simp only [mass]
  rw [sum_comm, sum_eq_single_of_mem ∅ (empty_mem_powerset A)]
  · simp
  intro B hB hne
  by_cases hb : (∑ x ∈ B, v x) = 0
  · obtain ⟨i,hi⟩ := h B (mem_powerset.mp hB) (nonempty_iff_ne_empty.mpr hne) hb
    have heq (T : Finset I) :
        (∏ x ∈ B, twist e T x) = ∏ j ∈ T, ∏ x ∈ B, e j x := by
      unfold twist
      rw [prod_comm]
    simp only [hb, ite_true, prod_mul_distrib, heq]
    rw [← mul_sum, ← prod_one_add, prod_eq_zero (mem_univ i) (by rw [hi, add_neg_cancel]),
      mul_zero]
  · simp [hb]

variable [Fintype J]

theorem distance_bound (hp : (2 : ZMod p) ≠ 0)
    (A : Finset X) (v : X → G) (e : I → X → ZMod p)
    (h : ∀ B ⊆ A, B.Nonempty → (∑ x ∈ B, v x) = 0 → ∃ i, (∏ x ∈ B, e i x) = -1)
    (b : J → G) (a : J → ℕ) (hkill : ∀ j, p ^ a j • b j = 0)
    (hgen : ∀ x ∈ A, v x ∈ AddSubgroup.closure (Set.range b))
    (z : X → ZMod p) :
    ∃ T : Finset I, (A.filter fun x => z x * twist e T x = -1).card ≤
      ∑ j, (p ^ a j - 1) := by
  classical
  obtain ⟨T,_,ht⟩ := exists_ne_zero_of_sum_ne_zero
    ((total_mass A v e h z).trans_ne (pow_ne_zero _ hp))
  let S := A.filter fun x => z x * twist e T x = -1
  have hn : ∏ x ∈ S, Bounds.diff p (v x) ≠ 0 := by
    intro he
    have hd : (∏ x ∈ S, (1 + single (v x) (z x * twist e T x))) =
        ∏ x ∈ S, Bounds.diff p (v x) := by
      apply prod_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2, Bounds.diff, sub_eq_add_neg, single_neg]
    have hsa : S ⊆ A := filter_subset _ A
    rw [← prod_sdiff hsa, hd, he, mul_zero] at ht
    exact ht (by simp)
  refine ⟨T, ?_⟩
  simpa using Bounds.indexed_weight_bound p b a v (fun _ => 0) hkill hn
    (fun x hx => by simpa using hgen x (mem_filter.mp hx).1)

/-- Covering the Boolean cube by balls centered at binary characters. -/
theorem covering (hp : (2 : ZMod p) ≠ 0)
    (A : Finset X) (v : X → G) (e : I → X → ZMod p)
    (he : ∀ i x, e i x ^ 2 = 1)
    (h : ∀ B ⊆ A, B.Nonempty → (∑ x ∈ B, v x) = 0 → ∃ i, (∏ x ∈ B, e i x) = -1)
    (b : J → G) (a : J → ℕ) (hkill : ∀ j, p ^ a j • b j = 0)
    (hgen : ∀ x ∈ A, v x ∈ AddSubgroup.closure (Set.range b)) :
    2 ^ A.card ≤ 2 ^ Fintype.card I *
      ∑ j ∈ range ((∑ i, (p ^ a i - 1)) + 1), A.card.choose j := by
  classical
  let radius := ∑ i, (p ^ a i - 1)
  let z (S : Finset X) (x : X) : ZMod p := if x ∈ S then -1 else 1
  choose f hf using fun S => distance_bound hp A v e h b a hkill hgen (z S)
  let err (S : Finset X) := A.filter fun x => z S x * twist e (f S) x = -1
  let ball := (range (radius+1)).biUnion fun j => A.powersetCard j
  have assoc (S : Finset X) : err S ∈ ball :=
    mem_biUnion.mpr ⟨(err S).card, mem_range.mpr (Nat.lt_succ_of_le (hf S)),
      mem_powersetCard.mpr ⟨filter_subset _ A, rfl⟩⟩
  have hn : (1 : ZMod p) ≠ -1 := by
    intro hn
    apply hp
    rw [← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp hn
  have ident : Set.InjOn (fun S => (f S, err S)) (↑A.powerset : Set (Finset X)) := by
    intro S hS W hW heq
    have heq₁ : f S = f W := congrArg Prod.fst heq
    have heq₂ : err S = err W := congrArg Prod.snd heq
    ext x
    by_cases hx : x ∈ A
    · have ht : (twist e (f W) x)^2 = 1 := by
        rw [twist, ← prod_pow]
        simp [he]
      have hm : x ∈ err S ↔ x ∈ err W := by rw [heq₂]
      rcases sq_eq_one_iff.mp ht with ht | ht
      · simpa [err, hx, z, heq₁, ht, hn] using hm
      · apply not_iff_not.mp
        simpa [err, hx, z, heq₁, ht, hn] using hm
    · have hs : x ∉ S := fun hs => hx (mem_powerset.mp hS hs)
      have hw : x ∉ W := fun hw => hx (mem_powerset.mp hW hw)
      simp [hs,hw]
  have hsize : A.powerset.card ≤ ((univ : Finset I).powerset ×ˢ ball).card :=
    card_le_card_of_injOn (fun S => (f S, err S))
      (fun S _ => mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), assoc S⟩) ident
  rw [card_powerset, card_product, card_powerset, card_univ] at hsize
  refine hsize.trans (Nat.mul_le_mul_left _ ?_)
  unfold ball
  exact card_biUnion_le.trans (le_of_eq (by simp [radius]))

def sign (p : ℕ) (t : ZMod 2) : ZMod p := if t = 0 then 1 else -1

theorem sign_sum (A : Finset X) (w : X → ZMod 2) :
    (∏ x ∈ A, sign p (w x)) = sign p (∑ x ∈ A, w x) := by
  classical
  have mul (s t : ZMod 2) : sign p s * sign p t = sign p (s+t) := by
    have tr : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases tr s with rfl | rfl <;> rcases tr t with rfl | rfl <;>
      simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]
  induction A using Finset.induction_on with
  | empty => simp [sign]
  | @insert x A hx ih => rw [prod_insert hx, sum_insert hx, ih, mul]

theorem product_bound (hp : (2 : ZMod p) ≠ 0)
    (b : J → G) (a : J → ℕ) (hkill : ∀ j, p ^ a j • b j = 0)
    (hgen : ∀ y, y ∈ AddSubgroup.closure (Set.range b))
    {A : Finset ((I → ZMod 2) × G)} (hA : IsZeroSumFree A) :
    2 ^ A.card ≤ 2 ^ Fintype.card I *
      ∑ j ∈ range ((∑ i, (p ^ a i - 1)) + 1), A.card.choose j := by
  classical
  refine covering hp A Prod.snd (fun i x => sign p (x.1 i)) ?_ ?_ b a hkill
    (fun x _ => hgen x.2)
  · intro i x
    unfold sign
    split <;> simp
  intro B hB hne hz
  have hn : (∑ x ∈ B, x.1) ≠ 0 := by
    intro ho
    apply hA B hB hne
    apply Prod.ext
    · exact (map_sum (AddMonoidHom.fst (I → ZMod 2) G) (fun x => x) B).trans ho
    · exact (map_sum (AddMonoidHom.snd (I → ZMod 2) G) (fun x => x) B).trans hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨i, ?_⟩
  rw [sign_sum]
  have ht : ∑ x ∈ B, x.1 i ≠ 0 := by simpa using hi
  simp [sign,ht]

theorem times_three {A : Finset ((I → ZMod 2) × ZMod 3)} (hA : IsZeroSumFree A) :
    2 ^ A.card ≤ 2 ^ Fintype.card I * (1 + A.card + A.card.choose 2) := by
  have hgen (y : ZMod 3) : y ∈ AddSubgroup.closure (Set.range fun _ : Unit => (1 : ZMod 3)) := by
    have h1 : (1 : ZMod 3) ∈ AddSubgroup.closure (Set.range fun _ : Unit => (1 : ZMod 3)) :=
      AddSubgroup.subset_closure ⟨(), rfl⟩
    simpa using (AddSubgroup.closure _).nsmul_mem h1 y.val
  have hh := product_bound (p := 3) (by decide) (fun _ : Unit => (1 : ZMod 3))
    (fun _ => 1) (by decide) hgen hA
  simpa [sum_range_succ] using hh

private theorem polynomial_estimate {r : ℕ} (hr : 4 ≤ r) :
    (2*r+1)*(2*r+2) < 6*2^r ∧ 2*(r+1)^2+ (r+1) + 1 < 2^(r+2) := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    obtain ⟨h1,h2⟩ := ih
    constructor
    · rw [pow_succ]
      nlinarith
    · rw [show r+1+2=r+2+1 by omega,pow_succ (2 : ℕ) (r+2)]
      nlinarith

theorem binary_three_card (hr : 4 ≤ Fintype.card I)
    {A : Finset ((I → ZMod 2) × ZMod 3)} (hA : IsZeroSumFree A) :
    A.card ≤ 2*Fintype.card I+1 := by
  let r := Fintype.card I
  by_contra! h
  obtain ⟨B,hBA,hB⟩ := exists_subset_card_eq (show 2*r+2 ≤ A.card by omega)
  have hf : IsZeroSumFree B := fun T hT hn => hA T (hT.trans hBA) hn
  have hu := times_three hf
  rw [hB, Nat.choose_two_right] at hu
  have hi : 1 + (2*r+2) + (2*r+2) * (2*r+2-1) / 2 < 2^(r+2) := by
    have he := (polynomial_estimate hr).2
    change 2*(r+1)^2+(r+1)+1 < 2^(r+2) at he
    rw [show 2*r+2-1=2*r+1 by omega]
    have : (2*r+2)*(2*r+1) = 2*((r+1)*(2*r+1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    nlinarith
  rw [show 2*r+2=r+(r+2) by omega, pow_add] at hu
  -- Expand only the exponential on the left of the original inequality.
  simp only [show r+(r+2)=2*r+2 by omega] at hu
  exact (Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2^r)).not_ge hu

theorem both_binary_three [DecidableEq I] (hr : 4 ≤ Fintype.card I) :
    (∀ A : Finset ((I → ZMod 2) × ZMod 3),
      Real.sqrt (2 * Fintype.card ((I → ZMod 2) × ZMod 3)) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant ((I → ZMod 2) × ZMod 3) ≤
      olsonConstant (ZMod (Fintype.card ((I → ZMod 2) × ZMod 3))) := by
  refine Bounds.both_of_triangle (k := 2*Fintype.card I+1) ?_
    (fun _ ha => binary_three_card hr ha)
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,ZMod.card]
  have := (polynomial_estimate hr).1
  nlinarith

#print axioms mass
#print axioms total_mass
#print axioms distance_bound
#print axioms covering
#print axioms sign_sum
#print axioms product_bound
#print axioms times_three
#print axioms polynomial_estimate
#print axioms binary_three_card
#print axioms both_binary_three

end Arxiv.«2612.03591».Cover
