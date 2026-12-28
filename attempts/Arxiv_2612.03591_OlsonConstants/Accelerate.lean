/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Launch

/-!
# The rate estimate supplies the three required increments
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

variable {m w x v b j : ℕ}

theorem sustained (hm : 1000 ≤ m) (hx : x ≤ 2*m+1) (hv : v+1 ≤ x)
    (hs : 168*m ≤ 100*v) (hit : 2*b ≤ x+j*v)
    (rate : v*j ≤ 2*required b x v*(j+1)) :
    (336*m ≤ 100*b → 126*m ≤ 200*required b x v) ∧
    (714*m ≤ 100*b → 147*m ≤ 200*required b x v) := by
  have upper := Nat.mul_le_mul_left j (show v ≤ 2*m by omega)
  have lower := Nat.mul_le_mul_right j hs
  constructor
  · intro lo
    have large : 3 ≤ j := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_right m (show j ≤ 2 by omega)]
    apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
    nlinarith [Nat.mul_le_mul_right m large]
  · intro lo
    have large : 7 ≤ j := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_right m (show j ≤ 6 by omega)]
    apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
    nlinarith [Nat.mul_le_mul_right m large]

theorem select_bound (hm : 1000 ≤ m) (w : ℕ) (_hx : 188*m ≤ 100*x)
    (hu : x ≤ 2*m+1) (hv : v+1 ≤ x) (hs : 168*m ≤ 100*v) :
    ∃ b, 0 < b ∧ b ≤ w+2 ∧ b ≤ 8*m ∧ LaunchGain m w (required b x v) := by
  by_cases hi : 336*m ≤ 100*(w+2)
  · let b := min (w+2) ((714*m+99)/100)
    have hp : 0 < b := by unfold b; omega
    have bl : 336*m ≤ 100*b := by unfold b; omega
    obtain ⟨j,hit,rate⟩ := loss_fraction hp hv (by omega) (by omega)
    obtain ⟨h,h'⟩ := sustained hm hu hv hs hit rate
    have h₁ := h bl
    refine ⟨b,hp,min_le_left _ _,by unfold b; omega,?_,?_,?_,?_⟩
    · omega
    · omega
    · exact fun _ => h₁
    · intro late
      exact h' (by unfold b; omega)
  let b := min (w+2) ((84*m+99)/100)
  have hp : 0 < b := by unfold b; omega
  have h := four_rate (v := v) hp (show 2*b ≤ x by unfold b; omega)
  refine ⟨b,hp,min_le_left _ _,by unfold b; omega,?_,?_,?_,?_⟩
  · have hl : 100*(w+2) < 84*m → b = w+2 := by unfold b; omega
    omega
  · have hl : 84*m ≤ 100*(w+2) → 84*m ≤ 100*b := by unfold b; omega
    omega
  · omega
  · omega

#print axioms sustained
#print axioms select_bound

end Arxiv.«2612.03591».Threshold
