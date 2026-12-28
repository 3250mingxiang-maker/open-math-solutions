/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rate

/-!
# The first exponential increase and three linear estimates
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

variable {m j w d : ℕ}

/-- A sufficient loss at any given stage of the initial chain.
    Here w is the deficit relative to the starting support. -/
def LaunchGain (m w d : ℕ) : Prop :=
  (100*(w+2) < 84*m → w+2 ≤ 2*d) ∧
  (84*m ≤ 100*(w+2) → 84*m ≤ 200*d) ∧
  (336*m ≤ 100*(w+2) → 126*m ≤ 200*d) ∧
  (714*m ≤ 100*(w+2) → 147*m ≤ 200*d)

def Launch (m j w : ℕ) : Prop :=
  (84*m ≤ 100*(w+2) ∨ 2*3^j ≤ (w+2)*2^j) ∧
  (2*m/125 ≤ j →
    let r := j - 2*m/125
    168*m+84*r*m ≤ 200*(w+2) ∧
    126*r*m ≤ 200*(w+2) + 84*m ∧
    147*r*m ≤ 200*(w+2) + 336*m)

theorem exponential (hj : 16 ≤ j) : 105*(j+1)*2^j ≤ 4*3^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = (105*(j+1+1)*2)*2^j := by ring
      _ ≤ (105*(j+1)*3)*2^j := Nat.mul_le_mul_right _ (by omega)
      _ = 105*(j+1)*2^j*3 := by ring
      _ ≤ 4*3^j*3 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem after_delay (hm : 1000 ≤ m) (hj : 2*m/125 ≤ j)
    (hw : 84*m ≤ 100*(w+2) ∨ 2*3^j ≤ (w+2)*2^j) : 84*m ≤ 100*(w+2) := by
  rcases hw with h|h
  · exact h
  have t := exponential (j := j) (by omega)
  have : 105*(j+1) ≤ 2*(w+2) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^j by positivity)
    nlinarith
  omega

theorem launch_zero (hm : 1000 ≤ m) : Launch m 0 0 := by
  refine ⟨Or.inr (by decide),fun h => ?_⟩
  omega

theorem launch_step (hm : 1000 ≤ m) (h : Launch m j w) (gain : LaunchGain m w d) :
    Launch m (j+1) (w+d) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := gain
  have post : 84*m ≤ 100*(w+d+2) ∨ 2*3^(j+1) ≤ (w+d+2)*2^(j+1) := by
    by_cases hx : 84*m ≤ 100*(w+2)
    · left; omega
    right
    have h' := h.1.resolve_left hx
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right (2^j) (h₁ (by omega))]
  refine ⟨post,fun hj => ?_⟩
  by_cases now : j+1 = 2*m/125
  · have := after_delay hm hj post
    simp only [now,Nat.sub_self,mul_zero,zero_mul]
    omega
  let r := j - 2*m/125
  have late : 2*m/125 ≤ j := by omega
  obtain ⟨pa,pb,pc⟩ := h.2 late
  change 168*m+84*r*m ≤ _ at pa
  change 126*r*m ≤ _ at pb
  change 147*r*m ≤ _ at pc
  have ha := h₂ (by omega)
  have hb : 126*r*m + 126*m ≤ 200*(w+d+2)+84*m := by
    by_cases six : 6 ≤ r
    · have hl := Nat.mul_le_mul_right m six
      have hi := h₃ (by nlinarith)
      omega
    have hl := Nat.mul_le_mul_right m (show r ≤ 5 by omega)
    nlinarith
  have hc : 147*r*m + 147*m ≤ 200*(w+d+2)+336*m := by
    by_cases many : 12 ≤ r
    · have hl := Nat.mul_le_mul_right m many
      have hi := h₄ (by nlinarith)
      omega
    have hl := Nat.mul_le_mul_right m (show r ≤ 11 by omega)
    nlinarith
  dsimp only
  rw [show j+1-2*m/125 = r+1 by unfold r; omega]
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem launch_finish (hm : 1000 ≤ m) (hj : m ≤ 20*j) (h : Launch m j w) :
    23*m*m ≤ 1000*w := by
  have hi := (h.2 (by omega)).2.2
  have hl := Nat.mul_le_mul_right m (show 17*m ≤ 500*(j-2*m/125) by omega)
  nlinarith [Nat.mul_le_mul_right m hm]

#print axioms exponential
#print axioms after_delay
#print axioms launch_zero
#print axioms launch_step
#print axioms launch_finish

end Arxiv.«2612.03591».Threshold
