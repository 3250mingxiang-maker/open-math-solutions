/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SeparateCost

/-!
# A quadratic bound on the number of vacant low positions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Packing

variable {G : Type} {A : Finset G} {f : G → G × ℤ}
  {h m M N s a b d e W R P j J r : ℕ} {B : ℤ}

theorem extra_cost (sz : b+N=M) (cost : N*N+h*N+2*d*e ≤ 2*h*W)
    (upper : Upper M h b W B) :
    2*(d : ℤ)*e ≤ excess M h b B := by
  obtain ⟨u,hu,cap,lim⟩ := upper
  have hl : ((h-(2*b+1) : ℕ) : ℤ) ≤ (h : ℤ)-2*b-u := by omega
  have eq : (b : ℤ)+N=M := by omega
  have bound : (N : ℤ)*N+h*N+2*d*e ≤ 2*h*W := by exact_mod_cast cost
  have form : (M : ℤ)^2+(h-2*(b : ℤ))*M-b*(h-(b : ℤ))=(N : ℤ)*N+h*N := by
    rw [← eq]
    ring
  unfold excess
  nlinarith only [form,bound,lim,mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg M)]

def curveCost (m h a s : ℕ) (B : ℤ) : ℕ :=
  let v := m-a-s*h
  (Nat.sqrt (v*v+2*(excess m h a B).toNat)-v)/2

theorem curve_count (pos : 0 < h) (chart : Chart A f h R P j)
    (upper : Upper A.card h (zeros A f) (P+j : ℕ) B)
    (sz : zeros A f+(exterior A f).card = A.card)
    (half : 2*a ≤ h) (small : zeros A f ≤ a) (large : m ≤ A.card)
    (below : s*h+a ≤ m) : Dense A f h s (curveCost m h a s B) := by
  let E := exterior A f
  let x := low E (ht f) s
  let d := s*h-x
  let u := m-a-s*h
  have le : x ≤ s*h := initial_capacity chart.positive chart.cap s
  have count : x+d = s*h := by unfold d; omega
  have cost := separate_cost pos chart.positive chart.cap count
  rw [chart.total] at cost
  have prev := (extra_cost sz cost upper).trans (excess_mono large small half le_rfl)
  have real : 2*d*(E.card-x) ≤ (excess m h a B).toNat := by
    have hd : (2 : ℤ)*d*(↑(E.card-x : ℕ)) ≤ ↑(excess m h a B).toNat := by
      exact prev.trans (by omega)
    exact_mod_cast hd
  have rem : u+d ≤ E.card-x := by
    change zeros A f + E.card = _ at sz
    unfold u
    omega
  have gap := (Nat.mul_le_mul_left (2*d) rem).trans real
  have sq : u+2*d ≤ Nat.sqrt (u*u+2*(excess m h a B).toNat) := by
    apply Nat.le_sqrt.mpr
    nlinarith only [gap]
  change s*h ≤ x+(Nat.sqrt (u*u+2*(excess m h a B).toNat)-u)/2
  omega

#print axioms extra_cost
#print axioms curve_count

end Arxiv.«2612.03591».Threshold
