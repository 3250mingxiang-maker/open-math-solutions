/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SizeRates
public import BroadResponse
public import StripLimit

/-!
# Boundary gains from individually checked rate certificates
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth Threshold Tariffs

structure Quote where
  p : Parameters
  width : ℕ
  line : Line

def checked (q : Quote) : Bool :=
  decide (0 < q.p.L) && Lift.goodSlope q.width q.p.L q.p.K && legal q.p q.line

def fits (q : Quote) (c i b N : ℕ) : Bool :=
  usable q.p.L c && adequate c i q.p.I &&
  decide (q.width*c ≤ 10000*(2*c+1-min c i)) &&
  admissible b N c q.line.rate 0 q.line.cells

abbrev Book := ℕ → Quote

def ValidBook (f : Book) : Prop := ∀ j, checked (f j) = true

theorem get_checked {qs : List Quote} (good : qs.all checked = true) {q : Quote}
    (ok : checked q = true) (i : ℕ) : checked (qs.getD i q) = true := by
  induction qs generalizing i with
  | nil => simpa [List.getD] using ok
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at good
    cases i
    · exact good.1
    · exact ih good.2 _

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {i d b N : ℕ} {q : Quote}

theorem quote_forces (ha : IsZeroSumFree C)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hi : (involutions C).card ≤ i) (pos : 0 < b)
    (size : b ≤ Z.card) (order : N ≤ Fintype.card G) (side : 2*Z.card ≤ Fintype.card G)
    (quiet : ∀ x ∈ directions C, boundary Z x ≤ d)
    (valid : checked q = true) (fit : fits q C.card i b N = true)
    (small : 1000*d ≤ q.line.rate*C.card) :
    usable q.p.L C.card = true ∧ Lift.Stretch q.p.L C := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,legal] at valid
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  obtain ⟨⟨rate,good⟩,⟨active,slow⟩,ok⟩ := valid
  obtain ⟨⟨⟨use,adequateI⟩,wide⟩,accept⟩ := fit
  refine ⟨use,?_⟩
  have range : 26 ≤ C.card ∧ C.card < 147 := by
    simp only [usable,decide_eq_true_eq] at use
    exact ⟨use.1,use.2.1⟩
  have hz := card_pos.mp (pos.trans_le size)
  have cpos : 0 < C.card := by omega
  by_contra bad
  have width := Nat.mul_le_mul_left 10000 (width_bound ha hi)
  have answer := Lift.broad_response rate good cpos hz gen (wide.trans width) bad
  obtain ⟨w,yt,dens,limit,go⟩ :=
    find_cell ok accept size order (by omega) side
  have bound (x : G) (hx : x ∈ directions C) : 1000*boundary Z x ≤ q.line.rate*C.card :=
    (Nat.mul_le_mul_left _ (quiet x hx)).trans small
  obtain ⟨ε,facts⟩ := rate_facts hz cpos active yt dens limit bound
  have balls := initial_balls ha gen hi (by omega) (by omega) adequateI
  exact no_climb answer facts (begin_climb facts balls slow side) go

#print axioms get_checked
#print axioms quote_forces

end Arxiv.«2612.03591».Rates
