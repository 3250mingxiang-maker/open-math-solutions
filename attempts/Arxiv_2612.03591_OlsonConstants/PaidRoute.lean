/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PackSeed
public import RouteEnd

/-!
# Returning from a smaller strip with a verified endpoint
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A E C : Finset G} {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ} {m h k L a c B : ℕ}

theorem pack_start (sub : C ⊆ A) (hc : 80 ≤ C.card) (bound : A.card < 300)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (hl : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*C.card)
    (levels : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ k B : ℕ, 80 ≤ k ∧ k ≤ C.card ∧ repaid 141 (Nat.card p.ker) k B = true ∧
      Covers p C f B (weight C f-B) := by
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans sub)
  obtain ⟨g,hg,same⟩ := orient_subset sub align
  have box := make_strip (by omega) hf onto hg hl short
    (fun i hi => by rw [same _ hi]; exact levels _ hi) (headroom hf hg)
  obtain ⟨k,B,minn,le,size,cov⟩ := packs box hc ((card_le_card sub).trans_lt bound) short
  exact ⟨k,B,minn,le,size,covers_congr same cov⟩

theorem price_room (low : 26 ≤ k) (le : k ≤ c)
    (less : a ≤ betterCap h) (test : repaid m h k B = true) :
    ∀ v ≥ c, (ceilingAt v : ℤ) < (v : ℤ)^2-Fee h a c B := by
  simp only [repaid,Bool.and_eq_true,decide_eq_true_eq] at test
  have cost := test.1
  have half := better_half (h := h)

  intro v hv
  have fee := fee_mono less half le B
  have use : 5*ceilingAt v ≤ 3*(v+1)*(v+2) := Nat.mul_div_le _ _
  have use' : 5*(ceilingAt v : ℤ) ≤ 3*((v : ℤ)+1)*(v+2) := by exact_mod_cast use
  have kv : (k : ℤ) ≤ v := by omega
  have gap := mul_nonneg (sub_nonneg.mpr kv)
    (show 0 ≤ 2*((k : ℤ)+v)-9 by omega)
  nlinarith

theorem paid_restore (way : Route C A) (ha : IsZeroSumFree A)
    (onto : Function.Surjective p) (align : Oriented A p f)
    (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (low : 26 ≤ k) (le : k ≤ C.card) (test : repaid m (Nat.card p.ker) k B = true)
    (start : Covers p C f B (weight C f-B)) : Covers p A f B (weight A f-B) := by
  have less := oriented_cap ha align
  have steps := route_path way align
  obtain ⟨hp,nn,_,R,_,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  exact recover steps onto start hp nn inj rfl le_rfl cap.1
    (show Fee (Nat.card p.ker) (zeros A f) C.card B ≤ _ from le_rfl)
    (fun _ hk _ => price_room low le less test _ hk)

#print axioms pack_start
#print axioms price_room
#print axioms paid_restore

end Arxiv.«2612.03591».Threshold
