/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial

/-!
# Numerical bound for cyclic groups of order four times an odd prime
-/

@[expose] public section

namespace Arxiv.«2612.03591».Projection

private theorem near_two (n t : ℕ) (ht : t ≤ n) :
    ∃ r ≤ n, r ≡ t [MOD 2] ∧ 2*r ≤ n+2 ∧ n ≤ 2*r+2 ∧
      (r=t → 2*r ≤ n+1 ∧ n ≤ 2*r+1) := by
  by_cases h : 2*t ≤ n
  · refine ⟨t+2*((n-2*t+2)/4),?_,?_,?_,?_,?_⟩ <;> first | omega | (unfold Nat.ModEq; omega)
  · refine ⟨t-2*((2*t-n+2)/4),?_,?_,?_,?_,?_⟩ <;> first | omega | (unfold Nat.ModEq; omega)

private theorem near_four (n t : ℕ) (ht : t ≤ n) :
    ∃ r ≤ n, r ≡ t [MOD 4] ∧ 2*r ≤ n+4 ∧ n ≤ 2*r+4 ∧
      (r=t → 2*r ≤ n+3 ∧ n ≤ 2*r+3) := by
  by_cases h : 2*t ≤ n
  · refine ⟨t+4*((n-2*t+4)/8),?_,?_,?_,?_,?_⟩ <;> first | omega | (unfold Nat.ModEq; omega)
  · refine ⟨t-4*((2*t-n+4)/8),?_,?_,?_,?_,?_⟩ <;> first | omega | (unfold Nat.ModEq; omega)

private theorem imbalance (n r k : ℕ) (hr : r ≤ n) (h₁ : 2*r ≤ n+k)
    (h₂ : n ≤ 2*r+k) : n*n ≤ 4*r*(n-r)+k*k := by
  have he : n-r+r = n := by omega
  rcases le_total (n-r) r with ha | ha
  · have hb : r-(n-r) ≤ k := by omega
    have hc : r-(n-r)+(n-r)=r := by omega
    nlinarith [Nat.mul_le_mul hb hb, congrArg (fun x => x*x) hc,
      congrArg (fun x => x*x) he, congrArg (fun x => x*(n-r)) hc]
  · have hb : n-r-r ≤ k := by omega
    have hc : n-r-r+r=n-r := by omega
    nlinarith [Nat.mul_le_mul hb hb, congrArg (fun x => x*x) hc,
      congrArg (fun x => x*x) he, congrArg (fun x => x*r) hc]

private theorem row_square (a b n : ℕ) :
    (a+b+n)*(a+b+n) + 8*b ≤ 4*(a*(a+1)+b*(b+1))+2*n*n+2 := by
  nlinarith [two_mul_le_add_sq (a+1) b, two_mul_le_add_sq (a+b) n]

private theorem larger_square (a b n : ℕ) :
    (a+b+n+1)*(a+b+n+1) ≤ 4*(a*(a+1)+b*(b+1))+2*n*n+2 := by
  nlinarith [two_mul_le_add_sq a b, two_mul_le_add_sq (a+b+1) n]

private theorem small_unmarked (m p : ℕ) (hm : m ≤ 8) (hp : 4 ≤ p) (ho : Odd p)
    (h : m*m+2*m ≤ 8*p+17) : m*m < 8*p := by
  obtain ⟨k,hk⟩ := ho
  interval_cases m <;> omega

private theorem at_three (a b n x : ℕ) (h : a*(a+1)+b*(b+1)+2 ≤ 2*x)
    (hx : x ≤ 3) (hn : n ≤ 3) (hs : a=1 → b=1 → x ≤ 2) :
    (a+b+n)*(a+b+n) ≤ 4*4 := by
  have hh : ∀ c : ℕ, c*(c+1) ≤ 4 → c ≤ 1 := by
    intro c hc
    by_contra! hl
    have := Nat.mul_le_mul (show 2 ≤ c by omega) (show 3 ≤ c+1 by omega)
    omega
  have ha := hh a (by omega)
  have hb := hh b (by omega)
  have hm : a+b+n ≤ 4 := by
    by_contra! hc
    obtain ⟨rfl,rfl⟩ : a=1 ∧ b=1 := by omega
    have := hs rfl rfl
    omega
  exact Nat.mul_le_mul hm hm

/-- x and y are the two field support sizes for the even and odd
selections, respectively, using rows above zero and two. -/
theorem fourth_square (a b n t p x y : ℕ) (hp : 3 ≤ p) (ho : Odd p)
    (ht : t ≤ n) (hn : n ≤ p) (hx : 0 < x)
    (hsmall : a=1 → b=1 → x ≤ 2)
    (he : a*(a+1)+b*(b+1)+2 ≤ 2*x + 2*b)
    (ha : a*(a+1)+b*(b+1)+2 ≤ 2*x ∨ a*(a+1)+b*(b+1)+2 ≤ 2*y + 2*b)
    (hs : ∀ r ≤ n, r ≡ t [MOD 2] →
      let u := if r ≡ t [MOD 4] then x else y
      0 < u → u + r*(n-r) + (if r=t then 0 else 1) ≤ p) :
    (a+b+n)*(a+b+n) < 8*p := by
  rcases ha with ha|ha
  · obtain ⟨r,hr,h4,h₁,h₂,h₃⟩ := near_four n t ht
    have hb := hs r hr (h4.of_dvd (by decide : 2 ∣ 4))
    dsimp only at hb
    rw [ite_eq_left h4] at hb
    specialize hb hx
    have hu := larger_square a b n
    by_cases h : r=t
    · rw [ite_eq_left h] at hb
      have hi := imbalance n r 3 hr (h₃ h).1 (h₃ h).2
      by_cases hm : 6 ≤ a+b+n
      · linarith only [hu,hi,hb,ha,hm]
      have hlim : (a+b+n)*(a+b+n) ≤ 5*5 :=
        Nat.mul_le_mul (by omega) (by omega)
      by_cases hp' : 4 ≤ p
      · omega
      have := at_three a b n x ha (by omega) (by omega) hsmall
      omega
    · rw [ite_eq_right h] at hb
      have hi := imbalance n r 4 hr h₁ h₂
      have haux : (a+b+n)*(a+b+n)+2*(a+b+n) ≤ 8*p+17 := by
        linarith only [hu,hi,hb,ha]
      by_cases hm : 9 ≤ a+b+n
      · omega
      have hh : 4 ≤ p := by unfold Nat.ModEq at h4; omega
      exact small_unmarked _ _ (by omega) hh ho haux
  · obtain ⟨r,hr,h2,h₁,h₂,h₃⟩ := near_two n t ht
    have hb := hs r hr h2
    have hx' : 0 < y := by
      have hh : 2*b ≤ b*(b+1) := by
        cases b with
        | zero => simp
        | succ b => nlinarith only [Nat.zero_le b]
      omega
    let u := if r ≡ t [MOD 4] then x else y
    have hu : 0 < u ∧ a*(a+1)+b*(b+1)+2 ≤ 2*u + 2*b := by
      unfold u
      split <;> omega
    specialize hb hu.1
    change u + r*(n-r) + _ ≤ p at hb
    have hs' := row_square a b n
    by_cases h : r=t
    · rw [ite_eq_left h] at hb
      have hi := imbalance n r 1 hr (h₃ h).1 (h₃ h).2
      linarith only [hu.2,hi,hs',hb]
    · rw [ite_eq_right h] at hb
      have hi := imbalance n r 2 hr h₁ h₂
      linarith only [hu.2,hi,hs',hb]

#print axioms near_two
#print axioms near_four
#print axioms imbalance
#print axioms row_square
#print axioms larger_square
#print axioms small_unmarked
#print axioms at_three
#print axioms fourth_square

end Arxiv.«2612.03591».Projection
