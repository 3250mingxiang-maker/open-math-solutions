/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FixedBound
public import RestoreStrip

/-!
# Deleting a movable element with an optional higher bound on the loss
-/

@[expose] public section

namespace Arxiv.«2612.03591».Schedules

open Finset Support Moment Growth Threshold Tariffs Rates

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {C A : Finset G} {m c s v i k b n u d j B N : ℕ} {f : Book} {Y : ℕ → ℕ}


def allowed (f : Book) (c i b N s : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (16*c < s) && fits (f j) c i b N

def extra (f : Book) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (f j).line.rate*c/1000+1

def cost (f : Book) (c i b j : ℕ) : ℕ :=
  raiseTo i (max (tariff c i b) (extra f c j))

theorem optional_price (prefixProof : Prefix 63) (valid : ValidBook f)
    (ha : IsZeroSumFree A) (way : Room s C A) (block : Unfinished s A)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (iv : (involutions C).card = i) (pay : allowed f C.card i b N s j = true)
    (pos : 0 < b) (order : N ≤ Fintype.card G)
    {Z : Finset G} (size : b ≤ Z.card) (side : 2*Z.card ≤ Fintype.card G)
    (quiet : ∀ x ∈ directions C, boundary Z x ≤ d) : extra f C.card j ≤ d := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at pay
    rw [extra]
    by_contra! bad
    obtain ⟨use,step⟩ := quote_forces hf gen iv.le pos size order side quiet (valid j)
      pay.2 (by omega)
    exact exclude_stretch prefixProof ha way block pay.1 use step

set_option maxHeartbeats 1200000

theorem priced_deletion (prefixProof : Prefix 63) (valid : ValidBook f)
    (ha : IsZeroSumFree A) (way : Room s C A) (block : Unfinished s A)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (iv : (involutions C).card = i)
    (room : i+2 ≤ C.card) (high : C.card < 147)
    (pay : allowed f C.card i b N s j = true) (order : N ≤ Fintype.card G)
    (pos : 0 < b) (left : b+2 ≤ (sums C id).card)
    (right : b+(sums C id).card ≤ Fintype.card G+2) :
    ∃ x ∈ C, (involutions (C.erase x)).card = i ∧
      cost f C.card i b j+(sums (C.erase x) id).card ≤ (sums C id).card := by
  have hc : 2 ≤ C.card := by omega
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.sub)
  obtain ⟨x,mem,keep,d,loss,moves⟩ := movable_erasure hf hc (by omega)
  have whole := core_card (show FreeWeights C id from hf) (show C.Nonempty from ⟨x,mem⟩)
  obtain ⟨Z,size,side,eq⟩ := smaller_side (core C id) b (by omega) (by omega)
  have bound (g : G) (hg : g ∈ directions C) : boundary Z g ≤ d :=
    (eq g).trans_le (moves g hg)
  have req := directional_rate hf hc gen iv.le
    (limit_slots proposed_prior hf (by omega) (all_slots hc (by omega)))
    Z pos size side bound
  have pv : 0 < Growth.slope (width C i) (capacityAt C.card) := by
    unfold Growth.slope width
    omega
  have ordinary : tariff C.card i b ≤ d :=
    (charge_required (x := width C i) pos pv).trans req
  have add := optional_price prefixProof valid ha way block hf gen iv pay pos order size side bound
  have debit := raise_to (max_le ordinary add) (rounded_loss hf iv keep loss)
  exact ⟨x,mem,keep.trans iv,(Nat.add_le_add_right debit _).trans_eq loss⟩

#print axioms optional_price
#print axioms priced_deletion

end Arxiv.«2612.03591».Schedules
