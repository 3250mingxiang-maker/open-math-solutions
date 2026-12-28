/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Deficit

/-!
# Packing at an integral reference height
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage Packing

variable {G : Type} {A : Finset G} {f : G → G × ℤ}
  {h a R m P J : ℕ}

def ht (f : G → G × ℤ) (i : G) : ℕ := (f i).2.toNat

structure Chart (A : Finset G) (f : G → G × ℤ) (h R P J : ℕ) : Prop where
  lower : A.card ≤ h*R+zeros A f
  upper : h*R ≤ A.card+h
  positive : ∀ i ∈ exterior A f, 0 < ht f i
  cap : ∀ j, ((exterior A f).filter fun i => ht f i = j).card ≤ h
  pack : P + (∑ t ∈ range R, t)*h = (exterior A f).card*R
  cheap : Cheap A.card h (zeros A f) P
  total : ∑ i ∈ exterior A f, ht f i = P+J

theorem packed_cost {s r : ℕ} (size : m = a+h*s+r) (hr : r ≤ h)
    (eq : 2*P = h*s*(s+1)+2*(s+1)*r) : Cheap m h a P := by
  have h₁ := Bounds.height_capacity size eq.ge
  have h₂ : m*m+h*m+a*a ≤ 2*h*P+a*h+2*a*m := by
    have := Nat.mul_le_mul_right r hr
    omega
  have hl : (m : ℤ)*m+h*m+(a : ℤ)*a ≤ 2*(h : ℤ)*P+a*h+2*(a : ℤ)*m := by exact_mod_cast h₂
  unfold Cheap
  linarith

variable [AddCommGroup G] [DecidableEq G] {q : ℕ} {p : G →+ ZMod q}

omit [DecidableEq G] in
theorem weight_exterior (nn : ∀ i ∈ A, 0 ≤ (f i).2) :
    weight A f = ((∑ i ∈ exterior A f, ht f i : ℕ) : ℤ) := by
  unfold exterior ht
  rw [sum_filter_of_ne]
  · exact weight_sum nn
  · intro i _ hi
    omega

omit [DecidableEq G] [AddCommGroup G] in
theorem positive_ht (i : G) (hi : i ∈ exterior A f) : 0 < ht f i := by
  have := (mem_filter.mp hi).2
  unfold ht
  omega

omit [DecidableEq G] in
theorem capacity_ht [Finite G] (hp : Compatible p A f)
    (inj : Set.InjOn (fun i => (f i).1) A) (j : ℕ) :
    ((exterior A f).filter fun i => ht f i = j).card ≤ Nat.card p.ker := by
  apply le_trans (card_le_card ?_) (level_capacity hp inj (j : ℤ))
  intro i hi
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  obtain ⟨ha,hp⟩ := mem_filter.mp hi
  unfold ht at e
  exact mem_filter.mpr ⟨ha,by omega⟩

theorem make_chart [Finite G] (ha : IsZeroSumFree A) (align : Oriented A p f)
    (hk : h = Nat.card p.ker) : ∃ R P J : ℕ, Chart A f h R P J := by
  let E := exterior A f
  let s := E.card/h
  let r := E.card%h
  have num : E.card = h*s+r := (Nat.div_add_mod _ _).symm
  have hr : r ≤ h := (Nat.mod_lt _ (show 0 < h by rw [hk]; exact Nat.card_pos)).le
  obtain ⟨hp,nn,_,R,hr',eq⟩ := align
  have hn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (nn i hi).1
  have size : A.card = zeros A f+h*s+r := by
    have he : zeros A f+E.card=A.card := exterior_count hn
    omega
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  have cap := capacity_ht hp inj
  rw [← hk] at cap
  let P := (∑ j ∈ range (s+1), j)*h+(s+1)*r
  have val : 2*P = h*s*(s+1)+2*(s+1)*r := by
    have hi := sum_range_id_mul_two (s+1)
    rw [Nat.add_sub_cancel] at hi
    unfold P
    nlinarith [congrArg (fun x => x*h) hi]
  have pack := packing_identity (A := E) (P := P) (R := s+1) (h := h) r
    (by rw [Nat.add_sub_cancel,num,mul_comm h]) (by rw [Nat.add_sub_cancel,val]; ring)
  have loss := Packing.loss positive_ht cap (M := 0) (z := 0)
    (by have := initial_capacity positive_ht cap 0; omega) pack
  have le : P ≤ ∑ i ∈ exterior A f, ht f i := by omega
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le le
  exact ⟨s+1,P,J,by nlinarith,by nlinarith,positive_ht,cap,pack,packed_cost size hr val,hJ⟩

omit [DecidableEq G] in
theorem chart_weight (nn : ∀ i ∈ A, 0 ≤ (f i).2) (chart : Chart A f h R P J) :
    weight A f = (P : ℤ)+J := by rw [weight_exterior nn,chart.total]; omega

#print axioms packed_cost
#print axioms weight_exterior
#print axioms positive_ht
#print axioms capacity_ht
#print axioms make_chart
#print axioms chart_weight

end Arxiv.«2612.03591».Threshold
