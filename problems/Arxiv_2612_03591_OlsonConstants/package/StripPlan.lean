/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import InitialChoice
public import Rebuild

/-!
# A finite list of starting intervals and a repair after restoration
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

abbrev StripPlan := ℕ × List (ℕ × ℕ) × List (ℕ × Drawing)

def drawingFor (b : ℕ) : List (ℕ × Drawing) → Drawing
  | [] => (.basic,[])
  | (stop,s)::tail => if b ≤ stop then s else drawingFor b tail

def checkDrawing (h L a k B : ℕ) (rows : List (ℕ × Drawing)) : Bool :=
  drawAt h L (k-a) 1 B (drawingFor 0 rows) ||
    (List.range (a+1)).all fun b =>
      drawAt h L (k-b) (max (groundLimit b) (Tariffs.proposed b)) B (drawingFor b rows)

def stripPlan (m h L a k W : ℕ) (s : StripPlan) : Bool :=
  decide (Fee h a k s.1 ≤ W) &&
    approved (max m k) h a (s.1,s.2.1) s.1 &&
    checkDrawing h L a k s.1 s.2.2


variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

variable {c W : ℕ}

theorem check_drawing (box : Strip p A E f h L) (start : k ≤ A.card)
    (bound : A.card-E.card ≤ c) (small : A.card ≤ 250)
    {rows : List (ℕ × Drawing)} (test : checkDrawing h L c k B rows = true) :
    Covers p A f B (weight A f-B) := by
  obtain ⟨_,ground,upper⟩ := initial_estimates box
  have free : IsZeroSumFree (A \ E) := fun _ s => box.free _ (s.trans sdiff_subset)
  simp only [checkDrawing,Bool.or_eq_true] at test
  rcases test with quick | nums
  · exact draw_at box (by omega) (by have := linear_support free; omega) upper quick
  have est := Tariffs.proposed_prior G (A \ E)
    ((card_le_card (show A \ E ⊆ A from sdiff_subset)).trans_lt (by omega)) free
  rw [card_sdiff_of_subset box.part] at est
  have pass := List.all_eq_true.mp nums (A.card-E.card) (List.mem_range.mpr (by omega))
  exact draw_at box (by omega) (max_le ground est) upper pass

theorem strip_plan (box : Strip p A E f h L) (start : k ≤ A.card)
    (bound : A.card-E.card ≤ c) (small : A.card ≤ 250)
    {s : StripPlan} (test : stripPlan m h L c k W s = true) :
    ∃ (B : ℕ) (route : ℕ × List (ℕ × ℕ)), Fee h c k B ≤ W ∧
      approved (max m k) h c route B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [stripPlan,Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨_,_,test.1.1,test.1.2,check_drawing box start bound small test.2⟩

#print axioms check_drawing
#print axioms strip_plan

end Arxiv.«2612.03591».Threshold
