/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Refinement

/-!
# Complete rows after tightening the endpoint
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage Packing

variable {G : Type} {A : Finset G} {f : G → G × ℤ}
  {h u R P J : ℕ}

def row (A : Finset G) (f : G → G × ℤ) (j : ℕ) : Finset G :=
  (exterior A f).filter (fun i => ht f i = j)

structure FullRows (A : Finset G) (f : G → G × ℤ) (h u : ℕ) : Prop where
  pos : 0 < h
  top : h ≤ 29
  width : (250 ≤ A.card ∧ 12*h ≤ A.card ∧ A.card < 3*((u+1)*h) ∧
      ∀ i ∈ A, h*ht f i ≤ 7*A.card) ∨
    (4 ≤ u ∧ ∀ i ∈ A, 2*(ht f i+5) ≤ h*u*(u+1))
  cap : ∀ j, (row A f j).card ≤ h
  full : ∀ v ≤ u, low (exterior A f) (ht f) v = v*h

theorem row_mem {i : G} {j : ℕ} (hi : i ∈ row A f j) :
    i ∈ A ∧ (f i).2 = j := by
  obtain ⟨ht,e⟩ := mem_filter.mp hi
  obtain ⟨ha,pos⟩ := mem_filter.mp ht
  unfold Threshold.ht at e
  exact ⟨ha,by omega⟩

theorem row_size (data : FullRows A f h u) {v : ℕ} (pos : 1 ≤ v) (le : v ≤ u) :
    (row A f v).card = h := by
  obtain _|t := v
  · omega
  have he := data.full _ le
  rw [step,data.full t (by omega),Nat.succ_mul] at he
  exact Nat.add_left_cancel he

theorem through_four (data : FullRows A f h u) : 4 ≤ u := by
  rcases data.width with ⟨_,thick,late,_⟩|⟨four,_⟩
  case inr => exact four
  by_contra! h'
  have hlt := Nat.mul_le_mul_right h (show u+1 ≤ 4 by omega)
  omega

theorem saturated_type (pos : 0 < h) (_top : h ≤ 29)
    (test : Growth.smallValue (h/2) ≤ h) :
    h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 9 := by
  by_cases low : h ≤ 9
  · interval_cases h <;> first | decide | contradiction
  exfalso
  have sq : h/2*(h/2)/2 + 1 ≤ h := by
    unfold Growth.smallValue at test
    split_ifs at test <;> omega
  have strong : h/2*(h/2) ≥ 4*(h/2)+h/2 := by
    nlinarith [Nat.mul_le_mul_left (h/2) (show 5 ≤ h/2 by omega)]
  omega

variable [AddCommGroup G] [Fintype G] [DecidableEq G]
  {q : ℕ} [NeZero q] {p : G →+ ZMod q} {B : ℤ} {c : ℕ}

theorem covered_rows (onto : Function.Surjective p)
    (ha : IsZeroSumFree A) (crit : Critical A) (align : Oriented A p f)
    (hk : h = Nat.card p.ker) (cap : KernelBounds h (zeros A f))
    (hm : 500 ≤ A.card)
    (criteria : Upper A.card h (zeros A f) (weight A f) B →
      Cheap A.card h (zeros A f) (weight A f) → h ≤ 26 ∧ EndpointSize h A.card B)
    (cover : Covers p A f B (weight A f-B)) :
    h/2 = zeros A f ∧ ∃ u, FullRows A f h u := by
  have pos : 0 < h := hk.symm ▸ Nat.card_pos
  have cp := cap
  rw [hk] at cp
  have upper := upper_of_covered onto ha crit align cp cover
  rw [← hk] at upper
  have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (align.2.1 i hi).1
  have cheap : Cheap A.card h (zeros A f) (weight A f) := by
    obtain ⟨I,hI,eq⟩ := align.2.2.2
    have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha I
    exact quadratic align.1 nn inj hk rfl rfl
  obtain ⟨top,size⟩ := criteria upper cheap
  obtain ⟨R,P,J,chart⟩ := make_chart ha align hk
  have eqW := chart_weight nn chart
  have dev := deviation hm le_rfl top upper chart.cheap eqW size
  have cut := cutting hm pos top
  obtain ⟨lt,loss⟩ := first_omissions hm top cap.1 chart.lower cut.early dev
  have maxi := max_height hm top chart.upper dev
  have covered := refined onto hk cap.1 ha align cut chart (chart_dense chart lt loss) maxi
  have step := upper_of_covered onto ha crit align cp covered
  rw [← hk] at step
  obtain ⟨sat,limit⟩ := narrow_deviation hm top cut.upper cut.last step chart.cheap eqW
  obtain ⟨lt,no⟩ := no_omissions hm top cap.1 chart.lower cut.early limit
  have exactRows := chart_dense chart lt no.le
  have late := cut.late
  refine ⟨sat,37*A.card/(100*h)+1,pos,by omega,
    .inl ⟨by omega,by omega,by nlinarith,fun i hi => ?_⟩,chart.cap,fun v hv => ?_⟩
  · exact (Nat.mul_le_mul_left h (chart_bound chart i hi)).trans maxi
  · have := chart_upto chart exactRows hv
    have := initial_capacity chart.positive chart.cap v
    omega

#print axioms row_mem
#print axioms row_size
#print axioms through_four
#print axioms saturated_type
#print axioms covered_rows

end Arxiv.«2612.03591».Threshold
