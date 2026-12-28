/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Directions

/-!
# The one-step estimate for ordinary deletion

The numerical input a bounds the number of terms in a subgroup of order
less than the set size, and i bounds the number of involutions. The other
two numerical hypotheses bound the sizes of the proper support and of its
complement from below by b. The set itself generates the group.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support Moment
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G}

/-- Loss on erasing a specified term controls the boundary in its direction. -/
theorem erase_step (ha : IsZeroSumFree C) (hc : 2 ≤ C.card) {g : G} (hg : g ∈ C) :
    boundary (core C id) g + (sums (C.erase g) id).card ≤ (sums C id).card := by
  have he : (C.erase g).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hg]; omega)
  have hh : FreeWeights (insert g (C.erase g)) id := by rw [insert_erase hg]; exact ha
  simpa only [insert_erase hg, id_eq] using deletion_loss (notMem_erase _ _) he hh

theorem minimal_erasure (ha : IsZeroSumFree C) (hc : 2 ≤ C.card) :
    ∃ g ∈ C, ∃ d : ℕ, d + (sums (C.erase g) id).card = (sums C id).card ∧
      ∀ x ∈ directions C, boundary (core C id) x ≤ d := by
  obtain ⟨g,hg,small⟩ := exists_min_image C (fun g => (sums (C.erase g) id).card)
    (card_pos.mp (by omega))
  let d := (sums C id).card - (sums (C.erase g) id).card
  have he := erase_step ha hc hg
  have bound (x : G) (hx : x ∈ C) : boundary (core C id) x ≤ d := by
    have := erase_step ha hc hx
    have := small x hx
    unfold d
    omega
  refine ⟨g,hg,d, Nat.sub_add_cancel (by omega), fun x hx => ?_⟩
  rcases mem_directions.mp hx with rfl|h|h
  · simp [boundary,shift]
  · exact bound x h
  · rw [← boundary_neg]
    exact bound _ h

/-- The two ceiling estimates in the rule for a known lower bound b. -/
noncomputable def required (b x v : ℕ) : ℕ :=
  max ⌈rate b x v ⌈(2*(b : ℝ)-x)/v⌉₊⌉₊
    (if 2*b ≤ x then ⌈initialRate b x⌉₊ else 0)

variable [Fintype G]

theorem smaller_side (X : Finset G) (b : ℕ)
    (left : b ≤ X.card) (right : b+X.card ≤ Fintype.card G) :
    ∃ Z : Finset G, b ≤ Z.card ∧ 2*Z.card ≤ Fintype.card G ∧
      ∀ g, boundary Z g = boundary X g := by
  by_cases h : 2*X.card ≤ Fintype.card G
  · exact ⟨X,left,h,fun _ => rfl⟩
  · exact ⟨Xᶜ,by rw [card_compl]; omega,by rw [card_compl]; omega,boundary_compl X⟩

theorem directional_rate (ha : IsZeroSumFree C) (hc : 2 ≤ C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    {i a b d : ℕ} (hi : (involutions C).card ≤ i)
    (cap : ∀ H : Finset G, 0 ∈ H → Subclosed H → H.card < C.card → (C ∩ H).card ≤ a)
    (Z : Finset G) (hb : 1 ≤ b) (hl : b ≤ Z.card) (hr : 2*Z.card ≤ Fintype.card G)
    (step : ∀ g ∈ directions C, boundary Z g ≤ d) :
    required b (width C i) (slope (width C i) a) ≤ d := by
  let x := width C i
  let v := slope x a
  have hx : 3 ≤ x := by unfold x width; omega
  have hv : v+1 ≤ x ∧ 2*x ≤ 3*v ∧ 0 < v := by unfold v slope; omega
  have hD : x ≤ (directions C).card := width_bound ha hi
  have hball (j : ℕ) : min (2*(Z.card : ℝ)) ((x : ℝ)+j*v) ≤ ((j+1) • directions C).card := by
    have h : min (2*Z.card) (x+j*v) ≤ ((j+1) • directions C).card :=
      (min_le_min hr le_rfl).trans (signed_balls ha gen hi cap j)
    exact_mod_cast h
  have hh := rounded_step Z (directions C) (zero_direction C) (b₀ := (b : ℝ))
    (x := (x : ℝ)) (v := (v : ℝ)) d (by exact_mod_cast hb) (by exact_mod_cast hl)
    (by exact_mod_cast hv.1) (by exact_mod_cast hv.2.1) (by exact_mod_cast hv.2.2)
    (by exact_mod_cast hD) step hball
  exact max_le hh.1 (by split; exact hh.2; exact Nat.zero_le _)

/-- One step of the deletion recurrence, including the case in which the
    remaining set generates a proper subgroup. -/
theorem guaranteed_deletion (ha : IsZeroSumFree C) (hc : 2 ≤ C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    {i a b : ℕ} (hi : (involutions C).card ≤ i)
    (cap : ∀ H : Finset G, 0 ∈ H → Subclosed H → H.card < C.card → (C ∩ H).card ≤ a)
    (hb : 1 ≤ b) (hl : b+2 ≤ (sums C id).card)
    (hr : b+(sums C id).card ≤ Fintype.card G + 2) :
    ∃ g ∈ C, required b (width C i) (slope (width C i) a) + (sums (C.erase g) id).card ≤
      (sums C id).card := by
  obtain ⟨g,hg,d,he,step⟩ := minimal_erasure ha hc
  have hf : FreeWeights C id := ha
  have het := core_card hf (show C.Nonempty from ⟨g,hg⟩)
  obtain ⟨Z,hb',hZ,bound⟩ := smaller_side (core C id) b (by omega) (by omega)
  have h := directional_rate ha hc gen hi cap Z hb hb' hZ
    (fun x hx => (bound x).trans_le (step x hx))
  exact ⟨g,hg,by omega⟩

#print axioms erase_step
#print axioms minimal_erasure
#print axioms smaller_side
#print axioms directional_rate
#print axioms guaranteed_deletion

end Arxiv.«2612.03591».Growth
