/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Anchors

/-!
# A support bound of three tenths of the square from size 200
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Arxiv.«2612.03591».Bracket

set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

theorem bound200 : check 80000000 200 428 = true := by
  decide +kernel

theorem bound205 : check 80000000 205 430 = true := by
  decide +kernel

theorem bound212 : check 80000000 212 433 = true := by
  decide +kernel

theorem bound222 : check 80000000 222 436 = true := by
  decide +kernel

theorem bound231 : check 80000000 231 440 = true := by
  decide +kernel

theorem bound244 : check 80000000 244 445 = true := by
  decide +kernel

theorem bound259 : check 80000000 259 452 = true := by
  decide +kernel

theorem bound278 : check 80000000 278 461 = true := by
  decide +kernel

theorem bound302 : check 80000000 302 472 = true := by
  decide +kernel

theorem bound330 : check 80000000 330 487 = true := by
  decide +kernel

theorem bound365 : check 80000000 365 507 = true := by
  decide +kernel

theorem bound408 : check 80000000 408 533 = true := by
  decide +kernel

theorem bound460 : check 80000000 460 564 = true := by
  decide +kernel

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}
  {lo hi p : ℕ}

theorem at_200 (ha : IsZeroSumFree A) (size : 200 ≤ A.card) :
    12508 ≤ (sums A id).card :=
  bracket_support ha bound200 (by decide) size

theorem coarse_interval (ha : IsZeroSumFree A) (test : check 80000000 lo p = true)
    (lim : lo ≤ 1000) (size : lo ≤ A.card) (high : A.card ≤ hi)
    (h : 3*hi*hi ≤ 10*requirement 80000000 p) :
    3*A.card*A.card ≤ 10*(sums A id).card :=
  (Nat.mul_le_mul (Nat.mul_le_mul_left 3 high) high).trans
    (h.trans (Nat.mul_le_mul_left 10 (bracket_support ha test lim size)))

theorem three_tenths (ha : IsZeroSumFree A) (size : 200 ≤ A.card) :
    3*A.card*A.card ≤ 10*(sums A id).card := by
  by_cases hi200 : A.card ≤ 204
  · exact coarse_interval ha bound200 (by decide) (by omega) hi200 (by decide)
  by_cases hi205 : A.card ≤ 211
  · exact coarse_interval ha bound205 (by decide) (by omega) hi205 (by decide)
  by_cases hi212 : A.card ≤ 221
  · exact coarse_interval ha bound212 (by decide) (by omega) hi212 (by decide)
  by_cases hi222 : A.card ≤ 230
  · exact coarse_interval ha bound222 (by decide) (by omega) hi222 (by decide)
  by_cases hi231 : A.card ≤ 243
  · exact coarse_interval ha bound231 (by decide) (by omega) hi231 (by decide)
  by_cases hi244 : A.card ≤ 258
  · exact coarse_interval ha bound244 (by decide) (by omega) hi244 (by decide)
  by_cases hi259 : A.card ≤ 277
  · exact coarse_interval ha bound259 (by decide) (by omega) hi259 (by decide)
  by_cases hi278 : A.card ≤ 301
  · exact coarse_interval ha bound278 (by decide) (by omega) hi278 (by decide)
  by_cases hi302 : A.card ≤ 329
  · exact coarse_interval ha bound302 (by decide) (by omega) hi302 (by decide)
  by_cases hi330 : A.card ≤ 364
  · exact coarse_interval ha bound330 (by decide) (by omega) hi330 (by decide)
  by_cases hi365 : A.card ≤ 407
  · exact coarse_interval ha bound365 (by decide) (by omega) hi365 (by decide)
  by_cases hi408 : A.card ≤ 459
  · exact coarse_interval ha bound408 (by decide) (by omega) hi408 (by decide)
  by_cases hi460 : A.card ≤ 499
  · exact coarse_interval ha bound460 (by decide) (by omega) hi460 (by decide)
  have := third_at_500 ha (by omega)
  nlinarith

#print axioms bound200
#print axioms bound205
#print axioms bound212
#print axioms bound222
#print axioms bound231
#print axioms bound244
#print axioms bound259
#print axioms bound278
#print axioms bound302
#print axioms bound330
#print axioms bound365
#print axioms bound408
#print axioms bound460
#print axioms at_200
#print axioms coarse_interval
#print axioms three_tenths

end Arxiv.«2612.03591».Threshold
