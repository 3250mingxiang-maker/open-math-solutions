/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Overhead
public import Depth

/-!
# Repeated tightening of the endpoint at a fixed lower bound on the size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

/-- Lower bound for the reference height. -/
def firstR (m h a : ℕ) : ℕ := (m-a+h-1)/h

/-- Upper bound for excess weight after using endpoint B. -/
def slack (m h a : ℕ) (B : ℤ) : ℕ := (excess m h a B).toNat/(2*h)

def finalTest (m h a : ℕ) (B : ℤ) : Bool :=
  let x := excess m h a B
  decide (x < 0 ∨ (a = h/2 ∧ h ≤ 9 ∧ x < (m : ℤ)))

def pairedTest (m h a r J u z t s : ℕ) : Bool :=
  decide (z+2 ≤ t*h ∧ 4*t+z/h ≤ s ∧ s ≤ u ∧ s*h+z ≤ u*h ∧
    4*(h*s)*(h*s)+a*(h-a) ≤ m*m ∧
    r+J+4*t ≤ (s+1)*(u*h-s*h-z)+2*s+1)

def tripleTest (m h a r J u z : ℕ) : Bool :=
  let e := h/2+4
  decide (e+J/(r-1)+1 ≤ h ∧ e+z+2 ≤ 2*h ∧
    r+J+e+z ≤ u*h+1 ∧ 2*e+a ≤ m)

def tryDepth (m h a r J u : ℕ) (next : ℤ → Bool) : Bool :=
  let z := J/(r-u)
  let t := (z+1)/h+1
  let s := 4*t+z/h
  decide (1 ≤ u ∧ u < r) &&
    ((pairedTest m h a r J u z t s && next (2*t+1)) ||
     (tripleTest m h a r J u z && next 3))

def repairTest (h r J s k t : ℕ) (B : ℤ) (next : ℤ → Bool) : Bool :=
  let low : ℤ := k*(2*(t : ℤ)+1)
  decide (s < r ∧ 1 ≤ k ∧ 2*t ≤ s ∧ J/(r-s)+2*k ≤ t*h ∧
    B ≤ k*(2*(s : ℤ)+1-2*t)+1 ∧ low < B) && next low

def explore (m h a r J : ℕ) (B : ℤ) (next : ℤ → Bool) : Bool :=
  tryDepth m h a r J (r/2) next ||
    tryDepth m h a r J ((r+1)/2) next ||
    ([r/2,(r+1)/2,2*r/3,3*r/4] ++ List.range r).any fun s =>
      [1,2,3,4,5,6,7,8,9,10].any fun k =>
        let t := (J/(r-s)+2*k-1)/h+1
        repairTest h r J s k t B next

def tighten (m h a : ℕ) : ℕ → ℤ → Bool
  | 0,B => finalTest m h a B
  | n+1,B =>
    let r := firstR m h a
    let J := slack m h a B
    finalTest m h a B ||
      explore m h a r J B (tighten m h a n)

variable {m M h a b r R u J j : ℕ} {B W P : ℤ}

theorem low_height (le : m ≤ M) (ha : b ≤ a) (pos : 0 < h) (height : M ≤ h*R+b) :
    firstR m h a ≤ R := by
  rw [firstR,Nat.div_le_iff_le_mul_add_pred pos]
  omega

theorem slack_bound (le : m ≤ M) (ha : b ≤ a) (half : 2*a ≤ h) (pos : 0 < h)
    (upper : Upper M h b W B) (cheap : Cheap M h b P) (eq : W = P+j) :
    2*(h : ℤ)*j ≤ excess m h a B ∧ j ≤ slack m h a B := by
  have hi := (excess_limit upper cheap eq).trans (excess_mono le ha half le_rfl)
  refine ⟨hi,?_⟩
  rw [slack,Nat.le_div_iff_mul_le (by omega),mul_comm]
  have safe : excess m h a B ≤ ((excess m h a B).toNat : ℤ) := by omega
  exact_mod_cast hi.trans safe

theorem final_bound (le : m ≤ M) (ha : b ≤ a) (half : 2*a ≤ h) (pos : 0 < h)
    (upper : Upper M h b W B) (cheap : Cheap M h b P) (eq : W = P+j)
    (done : finalTest m h a B = true) :
    h ≤ 9 ∧ h/2 = b ∧ 2*h*j < M := by
  have bound := (slack_bound le ha half pos upper cheap eq).1
  have nn : 0 ≤ 2*(h : ℤ)*j := by positivity
  simp only [finalTest,decide_eq_true_eq] at done
  rcases done with fail | ⟨sat,small,loss⟩
  · omega
  have full : a = b := by
    by_contra! ne
    have previous := (excess_limit upper cheap eq).trans
      (excess_mono le (show b ≤ a-1 by omega) (by omega) le_rfl)
    have comp : excess m h (a-1) B + m ≤ excess m h a B := by
      have e : ((a-1 : ℕ) : ℤ) = a-1 := by omega
      have h₀ : h-(2*a+1) = 0 := by omega
      have h₁ : 1 ≤ ((h-(2*(a-1)+1) : ℕ) : ℤ) := by omega
      unfold excess
      rw [e,h₀,Nat.cast_zero]
      nlinarith [mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg m),
        show 2*(a : ℤ) ≤ h by omega]
    omega
  have fin : 2*h*j < m := by exact_mod_cast bound.trans_lt loss
  exact ⟨small,by omega,by omega⟩

theorem moved_depth (inside : u < r) (low : r ≤ R) (fit : j ≤ J) :
    u+(R-r) < R ∧ j/(R-(u+(R-r))) ≤ J/(r-u) := by
  rw [show R-(u+(R-r)) = r-u by omega]
  exact ⟨by omega,Nat.div_le_div_right fit⟩

#print axioms low_height
#print axioms slack_bound
#print axioms final_bound
#print axioms moved_depth

end Arxiv.«2612.03591».Threshold
