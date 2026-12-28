/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Reduction

/-!
The elementary packing estimate, saturation test, and numerical conclusion
from the covered intervals in effective.md, plus an alternative gap test. No assumptions
about the existence of the quotient or of the intervals are implicit.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset

/-- Among positive heights with at most h positions at a height, filling
the cheapest positions gives a lower bound on the total. -/
theorem cheapest_positions {X : Type*} (A : Finset X) (w : X → ℕ) (h s r : ℕ)
    (hw : ∀ x ∈ A, 0 < w x)
    (hc : ∀ i : ℕ, (A.filter fun x => w x = i).card ≤ h)
    (hn : A.card = h*s+r) :
    h*s*(s+1) + 2*(s+1)*r ≤ 2 * ∑ x ∈ A, w x := by
  let d := fun x i => if w x + i = s + 1 then i else 0
  have point (x : X) (hx : x ∈ A) :
      s+1 ≤ w x + ∑ i ∈ range (s+1), d x i := by
    by_cases ha : s+1 ≤ w x
    · omega
    let j := s+1-w x
    have hj : j ∈ range (s+1) := mem_range.mpr (by dsimp [j]; have := hw x hx; omega)
    have hv : d x j = j := ite_eq_left (by dsimp [j]; omega)
    have hh := single_le_sum (f := d x) (fun i _ => Nat.zero_le _) hj
    omega
  have level (i : ℕ) (hi : i ∈ range (s+1)) :
      (∑ x ∈ A, d x i) ≤ i*h := by
    have hz := mem_range.mp hi
    have hf : (A.filter fun x => w x + i = s + 1) =
        A.filter fun x => w x = s+1-i := by
      apply filter_congr
      intro x _
      omega
    unfold d
    rw [← sum_filter, hf, sum_const, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hc _)
  have hp := sum_le_sum point
  have hl := sum_le_sum level
  rw [sum_const, smul_eq_mul, hn, sum_add_distrib, sum_comm (s := A) (t := range (s+1))] at hp
  rw [← sum_mul] at hl
  have ht := sum_range_id_mul_two (s+1)
  rw [Nat.add_sub_cancel] at ht
  nlinarith [congrArg (fun v => v*h) ht]

/-- The quadratic form of the capacity estimate including the remainder. -/
theorem height_capacity {k a h s r W : ℕ} (hk : k = a + h*s+r)
    (hw : h*s*(s+1) + 2*(s+1)*r ≤ 2*W) :
    k*k + h*k + a*a + h*r ≤ 2*h*W + a*h + 2*a*k + r*r := by
  rw [hk]
  nlinarith [Nat.mul_le_mul_left h hw]

theorem saturation {k a h q s r W D : ℕ}
    (hk : k = a+h*s+r) (hr : r < h) (ha : 2*a ≤ h)
    (hcost : 8*h*D+h*h < 4*k)
    (hw : h*s*(s+1) + 2*(s+1)*r ≤ 2*W) (hi : W ≤ q+D)
    (hn : (Even (h*q) ∧ 2*(h*q) ≤ k*k) ∨ (Odd (h*q) ∧ 2*(h*q)+4 ≤ k*(k+1))) :
    (Even (h*q) ∧ 2*a=h) ∨ (Odd (h*q) ∧ 2*a+1=h) := by
  have he := height_capacity hk hw
  have hh := Nat.mul_le_mul_left h hi
  have hx := Nat.mul_le_mul_right r hr.le
  have hy : 4*a*h ≤ 4*a*a+h*h := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ha
    rw [hd]
    nlinarith
  rcases hn with ⟨hn,ho⟩ | ⟨hn,ho⟩
  · left
    refine ⟨hn,?_⟩
    by_contra ht
    have hp : 2*a+1 ≤ h := by omega
    nlinarith [Nat.mul_le_mul_right k hp]
  · right
    refine ⟨hn,?_⟩
    have hh' : 2*a ≠ h := by
      intro hq
      apply Nat.not_even_iff_odd.mpr hn
      exact (even_iff_two_dvd.mpr (show 2 ∣ h from ⟨a,hq.symm⟩)).mul_right q
    by_contra ht
    have hp : 2*a+2 ≤ h := by omega
    nlinarith [Nat.mul_le_mul_right k hp]

/-- The three height bounds obtained from endpoint coverage. -/
def Endpoint (h q W : ℕ) : Prop :=
  (h=1 ∧ W ≤ q+1) ∨ ((h=3 ∨ h=5) ∧ W ≤ q) ∨
    ((h=2 ∨ h=4 ∨ h=6 ∨ h=7 ∨ h=9) ∧ W < q)

/-- At a saturated kernel the endpoint bounds force exactly the numerical
alternatives used in the two conjectures. -/
theorem endpoint_covered {k a h q s r W : ℕ}
    (hk : k = a+h*s+r) (hr : r<h) (hbig : 7 ≤ k)
    (hw : h*s*(s+1) + 2*(s+1)*r ≤ 2*W) (hi : Endpoint h q W)
    (hsat : (Even (h*q) ∧ 2*a=h) ∨ (Odd (h*q) ∧ 2*a+1=h)) :
    CoveredSize (h*q) k := by
  have ha : 2*a=h ∨ 2*a+1=h := hsat.imp And.right And.right
  have hbound := height_capacity hk hw
  have hx := Nat.mul_le_mul_right r hr.le
  rcases hi with ⟨rfl,hi⟩ | ⟨rfl | rfl,hi⟩ | ⟨rfl | rfl | rfl | rfl | rfl,hi⟩
  · have : a=0 := by omega
    subst a
    right; left; nlinarith
  · have : a=1 := by omega
    subst a
    right; left; nlinarith
  · have : a=2 := by omega
    subst a
    right
    by_cases hz : r=0
    · subst r
      by_cases ht : 2*(5*q)=25*s*(s+1)
      · exact Or.inr ⟨s,by omega,by omega,ht⟩
      · left
        have hd : 2*q > 5*s*(s+1) := by
          by_contra! he
          apply ht
          nlinarith
        nlinarith
    · left
      have hs : r*r+4 ≤ 5*r := by nlinarith [show 1 ≤ r by omega]
      nlinarith
  · have : a=1 := by omega
    subst a
    exact Or.inl ⟨even_two.mul_right _,by nlinarith⟩
  · have : a=2 := by omega
    subst a
    exact Or.inl ⟨(by decide : Even 4).mul_right _,by nlinarith⟩
  · have : a=3 := by omega
    subst a
    exact Or.inl ⟨(by decide : Even 6).mul_right _,by nlinarith⟩
  · have : a=3 := by omega
    subst a
    right; left; nlinarith
  · have : a=4 := by omega
    subst a
    right; left; nlinarith

/-- Twice the refined endpoint minus one, for at most nine omissions. -/
def seedBudget (h : ℕ) : ℕ := 4 * (10/h+1) + 1

theorem seed_cost {h k : ℕ} (hp : 1 ≤ h) (hh : h ≤ 29) (hk : 750 ≤ k) :
    8*h*seedBudget h + h*h + 8 < 4*k := by
  interval_cases h <;> norm_num [seedBudget] <;> omega

/-- A gap of w places in the cyclic projection forces each available
toggle distance to be at most w. The set is rotated to start at zero. -/
theorem gap_restore (Y : Finset ℕ) {q h w v u : ℕ} (hne : Y.Nonempty)
    (hi : ∀ z ∈ Y, z+w < q)
    (hp : ∀ z ∈ Y, ∃ y ∈ Y, z+v ≤ y ∨ y+v ≤ z)
    (hy : u ≤ h*Y.card) (hc : 2*(h*q) < u+4*h*w) : v ≤ w := by
  by_contra! hv
  obtain ⟨z,hz⟩ := hne
  obtain ⟨y,hm,hd⟩ := hp z hz
  have hsum : w+v < q := by
    have := hi z hz
    have := hi y hm
    omega
  have hsub : Y ⊆ range (q-w-v) ∪ Ico v (q-w) := by
    intro t ht
    have hit := hi t ht
    obtain ⟨s,hs,hd'⟩ := hp t ht
    have his := hi s hs
    simp only [mem_union,mem_range,mem_Ico]
    omega
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range, Nat.card_Ico] at hcard
  have hsize : Y.card + 2*w + 2*v ≤ 2*q := by omega
  nlinarith [Nat.mul_le_mul_left h hsize,Nat.mul_le_mul_left h hv.le]

/-- The uniform growth bound in the interval used for the infinite induction. -/
theorem restore_budget {k c s h w : ℕ} (hk : 1000 ≤ k) (hc : 3*k < 4*c)
    (hc' : c ≤ k) (hs : c ≤ s) (hw : s*s ≤ 2*h*w + 14*c+1024) :
    k*(k+1) < 4*h*w := by
  have hlow : 9*k*k ≤ 16*c*c := by nlinarith [Nat.mul_le_mul hc.le hc.le]
  nlinarith [Nat.mul_le_mul hs hs]

/-- If the translates by one restored term are disjoint, they exceed the
budget. For height v at most half the quotient order, this forces v ≤ w. -/
theorem restore_height {h v w m budget : ℕ} (hb : m ≤ budget) (hw : budget < 2*h*w)
    (hd : w < v → 2*h*w ≤ m) : v ≤ w := by
  by_contra! h
  exact hw.not_ge ((hd h).trans hb)

#print axioms cheapest_positions
#print axioms height_capacity
#print axioms saturation
#print axioms endpoint_covered
#print axioms seed_cost
#print axioms gap_restore
#print axioms restore_budget
#print axioms restore_height

end Arxiv.«2612.03591».Bounds
