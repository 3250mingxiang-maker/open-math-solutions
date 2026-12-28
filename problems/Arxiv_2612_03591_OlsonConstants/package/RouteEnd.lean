/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Layout
public import Travel
public import ReturnPath

/-!
# Restoring a progression obtained by the finite descent
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A E C : Finset G} {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ} {h L : ℕ} {B : ℤ}

theorem routed_start (sub : C ⊆ A) (hc : 119 ≤ C.card) (bound : A.card < 500)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (hl : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*C.card)
    (levels : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ B, Works (Nat.card p.ker) C.card B ∧ Covers p C f B (weight C f-B) := by
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans sub)
  obtain ⟨g,hg,same⟩ := orient_subset sub align
  have box := make_strip (by omega) hf onto hg hl short
    (fun i hi => by rw [same _ hi]; exact levels _ hi) (headroom hf hg)
  obtain ⟨B,size,cov⟩ := layout_cover box hc short ((card_le_card sub).trans_lt bound)
  exact ⟨B,size,covers_congr same cov⟩

theorem routed_restore (way : Route C A) (ha : IsZeroSumFree A)
    (onto : Function.Surjective p) (align : Oriented A p f)
    (cap : KernelBounds (Nat.card p.ker) (zeros A f)) (size : Works (Nat.card p.ker) C.card B)
    (start : Covers p C f B (weight C f-B)) : Covers p A f B (weight A f-B) := by
  have steps := route_path way align
  obtain ⟨hp,nn,_,R,_,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  exact recover steps onto start hp nn inj rfl le_rfl cap.1
    (show Fee (Nat.card p.ker) (zeros A f) C.card B ≤ _ from le_rfl)
    (fun _ hk _ => (size _ cap).2 _ hk)

#print axioms routed_start
#print axioms routed_restore

end Arxiv.«2612.03591».Threshold
