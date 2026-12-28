/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Anchors

/-!
# Checking the first 39 deletion costs at sizes 500 through 999
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Arxiv.«2612.03591».Bracket

def spent : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | j+1, c, u => spent j (c-1) (u+cost c u)

def Ready (m u : ℕ) : Prop :=
  24*(m-39) ≤ u ∧ 40*m*(m+1)+80*11500 ≤ 47*(m-39)*(m-39+1)+80*u

def startTest (m : ℕ) : Bool :=
  let w := spent 39 m 0
  decide (24*(m-39) ≤ w ∧ 40*m*(m+1)+80*11500 ≤ 47*(m-39)*(m-39+1)+80*w)

set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

theorem starts500 : ∀ i : Fin 50, startTest (i.val+500) = true := by
  decide +kernel

theorem starts550 : ∀ i : Fin 50, startTest (i.val+550) = true := by
  decide +kernel

theorem starts600 : ∀ i : Fin 50, startTest (i.val+600) = true := by
  decide +kernel

theorem starts650 : ∀ i : Fin 50, startTest (i.val+650) = true := by
  decide +kernel

theorem starts700 : ∀ i : Fin 50, startTest (i.val+700) = true := by
  decide +kernel

theorem starts750 : ∀ i : Fin 50, startTest (i.val+750) = true := by
  decide +kernel

theorem starts800 : ∀ i : Fin 50, startTest (i.val+800) = true := by
  decide +kernel

theorem starts850 : ∀ i : Fin 50, startTest (i.val+850) = true := by
  decide +kernel

theorem starts900 : ∀ i : Fin 50, startTest (i.val+900) = true := by
  decide +kernel

theorem starts950 : ∀ i : Fin 50, startTest (i.val+950) = true := by
  decide +kernel

theorem starts {m : ℕ} (hm : 500 ≤ m) (hl : m < 1000) : Ready m (spent 39 m 0) := by
  suffices startTest m = true by
    simpa only [startTest,decide_eq_true_eq,Ready] using this
  by_cases hi500 : m < 550
  · have test := starts500 ⟨m-500,by omega⟩
    change startTest (m-500+500) = true at test
    rwa [Nat.sub_add_cancel (by omega : 500 ≤ m)] at test
  by_cases hi550 : m < 600
  · have test := starts550 ⟨m-550,by omega⟩
    change startTest (m-550+550) = true at test
    rwa [Nat.sub_add_cancel (by omega : 550 ≤ m)] at test
  by_cases hi600 : m < 650
  · have test := starts600 ⟨m-600,by omega⟩
    change startTest (m-600+600) = true at test
    rwa [Nat.sub_add_cancel (by omega : 600 ≤ m)] at test
  by_cases hi650 : m < 700
  · have test := starts650 ⟨m-650,by omega⟩
    change startTest (m-650+650) = true at test
    rwa [Nat.sub_add_cancel (by omega : 650 ≤ m)] at test
  by_cases hi700 : m < 750
  · have test := starts700 ⟨m-700,by omega⟩
    change startTest (m-700+700) = true at test
    rwa [Nat.sub_add_cancel (by omega : 700 ≤ m)] at test
  by_cases hi750 : m < 800
  · have test := starts750 ⟨m-750,by omega⟩
    change startTest (m-750+750) = true at test
    rwa [Nat.sub_add_cancel (by omega : 750 ≤ m)] at test
  by_cases hi800 : m < 850
  · have test := starts800 ⟨m-800,by omega⟩
    change startTest (m-800+800) = true at test
    rwa [Nat.sub_add_cancel (by omega : 800 ≤ m)] at test
  by_cases hi850 : m < 900
  · have test := starts850 ⟨m-850,by omega⟩
    change startTest (m-850+850) = true at test
    rwa [Nat.sub_add_cancel (by omega : 850 ≤ m)] at test
  by_cases hi900 : m < 950
  · have test := starts900 ⟨m-900,by omega⟩
    change startTest (m-900+900) = true at test
    rwa [Nat.sub_add_cancel (by omega : 900 ≤ m)] at test
  by_cases hi950 : m < 1000
  · have test := starts950 ⟨m-950,by omega⟩
    change startTest (m-950+950) = true at test
    rwa [Nat.sub_add_cancel (by omega : 950 ≤ m)] at test
  omega

#print axioms starts500
#print axioms starts550
#print axioms starts600
#print axioms starts650
#print axioms starts700
#print axioms starts750
#print axioms starts800
#print axioms starts850
#print axioms starts900
#print axioms starts950
#print axioms starts

end Arxiv.«2612.03591».Threshold
