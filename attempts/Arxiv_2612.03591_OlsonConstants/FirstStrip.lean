/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import StripGrid
public import BroadResponse
public import LinearTrail

/-!
# An interval of cost at most sixteen times the remaining size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A C : Finset G} {f : G → G × ℤ}
  {h L R m B k s u v W : ℕ}


set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem area_room : ∀ i : Fin 233,
    20*(i.val+1) < stripLimit (i.val+1)*stripLimit (i.val+1) := by decide +kernel

theorem strip_room (hp : 0 < h) (hl : 1 ≤ L) (hi : L*h ≤ 233)
    (le : stripLimit (L*h) ≤ m) : 20*h < m*m := by
  have lo : h ≤ L*h := by simpa using Nat.mul_le_mul_right h hl
  have room := area_room ⟨L*h-1,by omega⟩
  change 20*(L*h-1+1) < stripLimit (L*h-1+1)*stripLimit (L*h-1+1) at room
  rw [Nat.sub_add_cancel (show 1 ≤ L*h by omega)] at room
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ lo) (room.trans_le (Nat.mul_le_mul le le))

theorem first_strip (prefixProof : Prefix 63) (sub : C ⊆ A)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (hl : 1 ≤ L) (test : usable R C.card = true)
    (short : 20000*L*Nat.card p.ker < R*C.card)
    (levels : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ (k B : ℕ) (route : ℕ × List (ℕ × ℕ)),
      k ≤ C.card ∧ Fee (Nat.card p.ker) (prefixCap 63 (Nat.card p.ker)) k B ≤ (16*k : ℕ) ∧
      approved (max 96 k) (Nat.card p.ker) (prefixCap 63 (Nat.card p.ker)) route B = true ∧
      Covers p C f B (weight C f-B) := by
  rw [mul_assoc] at short
  obtain ⟨hc,high,prod,hi,le⟩ := use_limit test short
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans sub)
  obtain ⟨g,hg,same⟩ := orient_subset sub align
  have box := make_envelope hc hf onto hg hl prod (strip_room Nat.card_pos hl hi le)
    (fun i hi => by rw [same _ hi]; exact levels _ hi) (headroom hf hg)
  have miss : C.card-(exterior C g).card ≤ prefixCap 63 (Nat.card p.ker) := by
    have := prefixed_cap prefixProof hf hg
    have := exterior_count box.nn
    omega
  obtain ⟨⟨k,plan⟩,go⟩ := checked_strips box.pos hl hi
  simp only [linePlan,Bool.and_eq_true,decide_eq_true_eq] at go
  have small := go.1.trans le
  obtain ⟨B,route,fee,ready,cov⟩ := strip_plan box small miss (by omega) go.2
  exact ⟨k,B,route,small,fee,ready,covers_congr same cov⟩

#print axioms area_room
#print axioms strip_room
#print axioms first_strip

end Arxiv.«2612.03591».Threshold
