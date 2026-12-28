/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import QuotientFive

/-!
# Translating the three centered counts
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {a b c d i j k p r s t : ℕ}

def Seventh (a b c d i j k p : ℕ) : Prop :=
  ∀ r ≤ b, ∀ s ≤ c, ∀ t ≤ d, (r+2*s+3*t)%7 = (i+2*j+3*k)%7 →
    a*(a+1)/2 + (r*(b-r)+s*(c-s)+t*(d-t)) +
      (if r=i ∧ s=j ∧ t=k then 1 else 2) ≤ p

theorem recenter {x y z L : ℕ} (hr : r ≤ b) (hs : s ≤ c) (ht : t ≤ d)
    (small : b*b+c*c+d*d ≤ 4*(r*(b-r)+s*(c-s)+t*(d-t)) + L) :
    (b+2*x)*(b+2*x)+(c+2*y)*(c+2*y)+(d+2*z)*(d+2*z) ≤
    4*((r+x)*(b+2*x-(r+x))+(s+y)*(c+2*y-(s+y))+(t+z)*(d+2*z-(t+z))) + L := by
  rw [show b+2*x-(r+x) = b-r+x by omega,
      show c+2*y-(s+y) = c-s+y by omega,show d+2*z-(t+z) = d-t+z by omega]
  zify [hr,hs,ht] at small ⊢
  nlinarith only [small]

theorem small_shift (b i : ℕ) (hb : b > 0) :
    ∃ (d t : Fin 3) (x : ℕ), b = d.val+2*x ∧ 0 < d.val ∧
      ∀ r : Fin 3, r.val+x = i → r=t := by
  let x := (b-1)/2
  refine ⟨⟨b-2*x,by dsimp [x];omega⟩,⟨(i-x)%3,by omega⟩,x,?_,?_,?_⟩
  · dsimp [x]; omega
  · dsimp [x]; omega
  · intro r hr
    apply Fin.ext
    dsimp only
    omega

theorem other_shift (b : ℕ) :
    ∃ (d : Fin 4) (x : ℕ), b = d.val+2*x ∧ (b = 0 → d.val = 0) ∧
      (2 ≤ b → 2 ≤ d.val) := by
  let x := (b-2)/2
  refine ⟨⟨b-2*x,by dsimp [x];omega⟩,x,?_,?_,?_⟩
  all_goals dsimp [x]; omega

theorem remainder_seven (A B : ℕ) :
    ∃ z : Fin 7, ∀ y, y%7 = z.val → (y+B)%7 = A%7 :=
  ⟨⟨(A+7-B%7)%7,by omega⟩,by intro y; dsimp only; omega⟩

#print axioms recenter
#print axioms small_shift
#print axioms other_shift
#print axioms remainder_seven

end Arxiv.«2612.03591».Fibres
