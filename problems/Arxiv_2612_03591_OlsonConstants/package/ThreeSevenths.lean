/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Recentering
public import SevenCells

/-!
# Keeping the improvement from an alternative count vector
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {a b c d i j k p r s t : ℕ}

theorem three_positive (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (price : Seventh a b c d i j k p) :
    2*(a*(a+1)) + b*b+c*c+d*d ≤ 4*p+1 := by
  obtain ⟨B,I,x,eb,hB,eI⟩ := small_shift _ i hb
  obtain ⟨C,J,y,ec,hC,eJ⟩ := small_shift _ j hc
  obtain ⟨D,K,z,ed,hD,eK⟩ := small_shift _ k hd
  obtain ⟨w,h⟩ := remainder_seven (i+2*j+3*k) (x+2*y+3*z)
  obtain ⟨r,s,t,hr,hs,ht,mod,cost⟩ := three_centers B C D hB hC hD w I J K
  subst b c d
  have total := h _ mod
  have test := price (r.val+x) (by omega) (s.val+y) (by omega) (t.val+z) (by omega) (by omega)
  have loss := recenter (x := x) (y := y) (z := z) hr hs ht cost
  obtain ⟨m,hm⟩ := Nat.even_mul_succ_self a
  split at test
  · next h =>
    rw [ite_eq_left ⟨eI _ h.1,eJ _ h.2.1,eK _ h.2.2⟩] at loss
    omega
  · split at loss <;> omega

theorem two_positive (shape : (b=0 ∧ 2≤c ∧ 2≤d) ∨ (c=0 ∧ 2≤d ∧ 2≤b) ∨
    (d=0 ∧ 2≤b ∧ 2≤c)) (price : Seventh a b c d i j k p) :
    2*(a*(a+1)) + b*b+c*c+d*d ≤ 4*p+9 := by
  obtain ⟨B,x,eb,hb,hB⟩ := other_shift b
  obtain ⟨C,y,ec,hc,hC⟩ := other_shift c
  obtain ⟨D,z,ed,hd,hD⟩ := other_shift d
  obtain ⟨w,h⟩ := remainder_seven (i+2*j+3*k) (x+2*y+3*z)
  obtain ⟨r,s,t,hr,hs,ht,mod,cost⟩ := two_centers B C D (by omega) w
  subst b c d
  have total := h _ mod
  have test := price (r.val+x) (by omega) (s.val+y) (by omega) (t.val+z) (by omega) (by omega)
  have loss := recenter (x := x) (y := y) (z := z) hr hs ht cost
  obtain ⟨m,hm⟩ := Nat.even_mul_succ_self a
  split at test <;> omega

#print axioms three_positive
#print axioms two_positive

end Arxiv.«2612.03591».Fibres
