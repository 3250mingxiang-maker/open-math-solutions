/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LastWidth
public import RowSeeds
public import Admissible

/-!
# From complete rows to the three endpoint conditions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {f : G → G × ℤ} {h u : ℕ} {q : ℕ} {p : G →+ ZMod q}

theorem trivial_finish (one : Nat.card p.ker = 1) (hp : Compatible p A f)
    (data : FullRows A f h u) (nn : ∀ i ∈ A, 0 ≤ (f i).2) :
    Wide p A f (weight A f) := by
  obtain ⟨S,sub,wt,start⟩ := trivial_start one hp data
  refine restore_ordered (f := f) (fun B => Wide p B f (weight B f)) sub
    (by rwa [wt]) ?_
  intro B sb ba old i next
  have nn' : ∀ j ∈ B, 0 ≤ (f j).2 := fun j hj => nn j (ba hj)
  have large : 10 ≤ weight B f := wt.symm.trans_le (weight_mono nn' sb)
  rw [weight_insert next.2.1]
  exact old.extend next.2.1 (hp i next.1) (room_trivial data nn' next large)

theorem full_finish (many : 2 ≤ h) (hp : Compatible p A f)
    (data : FullRows A f h u) (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (filled : Fills p (ground A f) f 0 0) :
    Complete p A f (weight A f) := by
  obtain ⟨S,sub,wt,start⟩ := two_start hp data many filled
  refine restore_ordered (f := f) (fun B => Complete p B f (weight B f)) sub
    (by rwa [wt]) ?_
  intro B sb ba old i next
  have nn' : ∀ j ∈ B, 0 ≤ (f j).2 := fun j hj => nn j (ba hj)
  have large : 2 ≤ weight B f := wt.symm.trans_le (weight_mono nn' sb)
  rw [weight_insert next.2.1]
  exact old.extend next.2.1 (hp i next.1) (nn i next.1) (room_two data nn' next many large).1

theorem prime_finish [Finite G] (hk : h = Nat.card p.ker) (data : FullRows A f h u)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (sat : h/2 = zeros A f) (kind : h = 3 ∨ h = 5) :
    Covers p A f 1 (weight A f-1) := by
  have hp : h.Prime := by rcases kind with rfl|rfl <;> decide
  obtain ⟨S,sub,wt,start⟩ := middle_start hk data ha align sat hp
  refine restore_ordered (f := f) (fun B => Covers p B f 1 (weight B f-1)) sub
    (by rwa [wt]) ?_
  intro B sb ba old i next
  have nn' : ∀ j ∈ B, 0 ≤ (f j).2 := fun j hj => (align.2.1 j (ba hj)).1
  have large : 3 ≤ weight B f := le_trans (by omega : (3:ℤ) ≤ h)
    (wt.symm.trans_le (weight_mono nn' sb))
  have hi := (room_two data nn' next hp.two_le (by omega)).2 large
  rw [weight_insert next.2.1,add_sub_right_comm]
  exact Coverage.extend old next.2.1 (align.1 i next.1) (by omega)

theorem finish_filled [Fintype G] [NeZero q] (ha : IsZeroSumFree A)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (sat : Nat.card p.ker/2 = zeros A f) {u : ℕ}
    (data : FullRows A f (Nat.card p.ker) u) : Saturated p A f := by
  let h := Nat.card p.ker
  change h/2 = _ at sat
  change FullRows A f h u at data
  have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (align.2.1 i hi).1
  refine ⟨sat,?_⟩
  have test : Growth.smallValue (h/2) ≤ h := by
    rw [sat]
    exact cap.2.2 (le_trans data.top (by decide))
  have choices := saturated_type data.pos data.top test
  by_cases one : h = 1
  · have final := trivial_finish one align.1 data nn
    exact .inl ⟨one,final.all,final.twice⟩
  by_cases prime : h = 3 ∨ h = 5
  · exact .inr (.inl ⟨prime,prime_finish rfl data ha align sat prime⟩)
  have kind : h = 2 ∨ h = 4 ∨ h = 6 ∨ h = 7 ∨ h = 9 := by omega
  have good : Even h ∨ 3 ≤ zeros A f := by
    rcases kind with k|k|k|k|k
    · exact .inl ⟨1,by omega⟩
    · exact .inl ⟨2,by omega⟩
    all_goals right; omega
  have filled := kernel_full ha align sat good
  have final := full_finish (by omega : 2 ≤ h) align.1 data nn filled
  exact .inr (.inr ⟨kind,final.all,final.twice⟩)

theorem row_finish [Fintype G] [NeZero q] {B : ℤ} (hm : 500 ≤ A.card)
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (criteria : Upper A.card (Nat.card p.ker) (zeros A f) (weight A f) B →
      Cheap A.card (Nat.card p.ker) (zeros A f) (weight A f) →
      Nat.card p.ker ≤ 26 ∧ EndpointSize (Nat.card p.ker) A.card B)
    (cover : Covers p A f B (weight A f-B)) : Saturated p A f := by
  let h := Nat.card p.ker
  obtain ⟨sat,u,data⟩ := covered_rows onto ha crit align (h := h) rfl cap hm criteria cover
  exact finish_filled ha align cap sat data

theorem all_endpoints : TightEnds := by
  intro E _ _ _ q _ p A f c B hm lower le ha crit onto align short cap size cover
  exact row_finish (by omega) ha crit onto align cap
    (long_criteria lower le short cap size) cover

#print axioms finish_filled
#print axioms row_finish
#print axioms trivial_finish
#print axioms full_finish
#print axioms prime_finish
#print axioms all_endpoints

end Arxiv.«2612.03591».Threshold
