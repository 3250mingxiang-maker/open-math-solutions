/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BlockUpdate

/-!
# Both choices of a direction in a simultaneous search step
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def branch (m x : ℕ) (r : Row) :=
  (x &&& lowOnes (288*m)) ||| (update m x (lanesAt m x r.lanes) <<< (288*m))

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}
  {r : Row} {v : G}

theorem branch_skip (x : ℕ) (r : Row) (step : j < m) :
    frame j (branch m x r) = frame j x := by
  rw [branch,frame_or,frame_before step,Nat.or_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < 288
  · rw [bit_in j _ lt,bit_in j _ lt,Nat.testBit_and,ones_bit,
      decide_eq_true (show 288*j+i < 288*m by omega),Bool.and_true]
  simp only [frame_bit,decide_eq_false lt,Bool.false_and]

theorem branch_take (m j x : ℕ) (r : Row) :
    frame (m+j) (branch m x r) = frame j (update m x (lanesAt m x r.lanes)) := by
  rw [branch,frame_or,frame_up]
  suffices frame (m+j) (x &&& lowOnes (288*m)) = 0 by rw [this,Nat.zero_or]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [frame_bit,Nat.testBit_and,ones_bit,show ¬288*(m+j)+i < 288*m by omega]

theorem xor_count {a b : Bool} {l w : ℕ} (p : a = true ↔ 0 < l)
    (q : b = true ↔ 0 < w) : ((l = 1 ∨ w = 1) ∧ (a ^^ b) = true) ↔ l+w = 1 := by
  cases a <;> cases b <;> simp_all
  omega

theorem take_direction (ok : valid f rows = true) (hr : r ∈ rows)
    (key : r.tag = tag h v) (fresh : v ∉ P)
    (step : j < m) (cap : f.prod ≤ 128) (rep : Represents h P (t+1) (frame j x)) :
    Represents h (insert v P) t (frame (m+j) (branch m x r)) := by
  rw [branch_take,update_frame _ _ step]
  change r.tag = h.code (representative h v) at key
  have sup (w : G) := lane_shift h ok hr key step cap (e := 0) (.inl rfl) x w
  simp only [zero_add] at sup
  have un (w : G) := lane_shift h ok hr key step cap (e := 128) (.inr rfl) x w
  refine ⟨fun w => ?_,fun w => ?_,append_left rep.left _⟩
  · rw [append_support _ _ ((h.finite w).trans_le cap),sup,reps_insert fresh]
    simp only [Bool.or_eq_true,rep.sums]
    omega
  rw [append_unique _ _ ((h.finite w).trans_le cap),sup,un,reps_insert fresh]
  simp only [Bool.and_eq_true,Bool.or_eq_true,rep.unique]
  exact xor_count (rep.sums w) (rep.sums _)

#print axioms branch_skip
#print axioms branch_take
#print axioms xor_count
#print axioms take_direction

end Arxiv.«2612.03591».Exhaust.Batch
