/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Shortcuts
public import GuideSlices

/-!
# Ordinary targets without an upper cutoff
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds Batch

variable {n k : ℕ}

theorem ordinary {G : Type} [AddCommGroup G] [Fintype G]
    (hn : Fintype.card G = n) (lo : ¬ 25 ∣ 2 * n) (hk : candidate n+1 = k)
    (checked : ∀ f ∈ types n, Eliminated f k) : TargetExcluded G := by
  have no : ¬ Special (Fintype.card G) := by
    rintro ⟨_,s,_,eq⟩
    rw [hn,mul_assoc] at eq
    exact lo ⟨_,eq⟩
  obtain ⟨f,h,ord,pf,⟨lab⟩⟩ := label_group G
  have mem : f ∈ types n := by
    rw [← hn,← h]
    exact get_decomposition pf ord (by have := divisor_count pf; omega)
      (fun a ha => (pf a ha).two_le)
  intro A size
  unfold target at size
  rw [ite_eq_right (fun a => no a.1),hn,hk] at size
  exact checked f mem G h lab A size

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target_even {n : ℕ} (hn : Fintype.card G = n)
    (even : Even n)
    (cut : 2*n ≤ (candidate n+1)*(candidate n+1))
    (er : ∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) :
    TargetExcluded G := by
  have no : ¬ Special (Fintype.card G) := by
    intro h
    rw [hn] at h
    exact (Nat.not_even_iff_odd.mpr h.1) even
  intro A size
  unfold target at size
  rw [ite_eq_right (fun a => no a.1),hn] at size
  apply er
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [sq,hn,size]
  exact_mod_cast cut

theorem target_double (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (hc : Fintype.card G = 2*p) :
    TargetExcluded G := by
  apply target_even hc (even_two_mul _) _ (both_twice_prime_order p (by omega) hc).1
  by_contra! lt
  have covered : CoveredSize (2*p) (candidate (2*p)+1) := .inl ⟨even_two_mul _,lt⟩
  have := (covered_iff_candidate (by omega)).mp covered
  omega

#print axioms ordinary
#print axioms target_even
#print axioms target_double

end Arxiv.«2612.03591».Exhaust.Orbit
