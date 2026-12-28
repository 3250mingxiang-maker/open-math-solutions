/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Thicken

/-!
# Reaching full width with a bounded number of pairs
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

theorem climb (box : Strip p A E f h L) (t : ℕ)
    (sub : S ⊆ A) (left : A \ S ⊆ E)
    (seed : Covers p S f l u) (eq : weight S f = l+u)
    (pos : 1 ≤ w) (width : (w : ℤ) ≤ u-l+1) (le : l + (t*(L-1) : ℕ) ≤ B)
    (dense : t = 0 ∨ L*h+4*t < 2*(A \ S).card+4)
    (avail : L ≤ w+t ∨ (L-(w+t))*h+2*t < (A \ S).card) :
    Covers p A f B (weight A f-B) := by
  induction t generalizing S l u w with
  | zero =>
    simp only [zero_mul,Nat.cast_zero,add_zero,mul_zero] at le avail
    exact finish_singles box sub left seed eq pos width le avail
  | succ t ih =>
    have dense' : L*h < 2*(A \ S).card := by omega
    have step : ∀ {T : Finset G} {a b : ℤ}, S ⊆ T → T ⊆ A →
        T.card ≤ S.card+2 → Covers p T f a b → weight T f = a+b →
        u-l+1 ≤ b-a → a ≤ l+(L-1 : ℕ) → Covers p A f B (weight A f-B) := by
      intro T a b st ta size cov wt wide cost
      have less : A \ T ⊆ E := fun _ hx => left (mem_sdiff.mpr
        ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (st h)⟩)
      have room : (A \ S).card ≤ (A \ T).card+2 := by
        rw [card_sdiff_of_subset sub,card_sdiff_of_subset ta]
        omega
      rw [Nat.succ_mul] at le
      exact ih ta less cov wt (show 1 ≤ w+1 by omega) (by omega) (by omega)
        (by omega) (by rw [show w+1+t=w+(t+1) by omega]; omega)
    rcases one_or_pair box left dense' with ⟨i,hi,one⟩ | ⟨i,hi,j,hj,next⟩
    · obtain ⟨ina,xx⟩ := mem_sdiff.mp hi
      have cov := Coverage.extend seed xx (box.diagram _ ina) (by omega)
      exact step (subset_insert _ _) (insert_subset ina sub)
        (by rw [card_insert_of_notMem xx]; omega) cov (by rw [weight_insert xx,eq]; omega)
        (by omega) (by omega)
    · obtain ⟨ina,xx⟩ := mem_sdiff.mp hi
      obtain ⟨ina',yx⟩ := mem_sdiff.mp hj
      have yy : j ∉ insert i S := by
        intro hj
        have same := (mem_insert.mp hj).resolve_right yx
        rw [same] at next
        omega
      have cov := two_choices seed xx yy (box.diagram _ ina) (box.diagram _ ina') (by omega)
      have := box.hi j ina'
      exact step ((subset_insert _ _).trans (subset_insert _ _))
        (insert_subset ina' (insert_subset ina sub))
        (by rw [card_insert_of_notMem yy,card_insert_of_notMem xx]) cov
        (by rw [weight_insert yy,weight_insert xx,eq]; omega) (by omega) (by omega)

def climbTest (h L n g j t : ℕ) : Bool :=
  let d := n-(2*j+2)
  decide (2 ≤ h ∧ 2*j+1+L*(h/2) ≤ n ∧ holes h (h-g) j = 0 ∧
    (t = 0 ∨ L*h+4*t < 2*d+4) ∧ (L ≤ 1+t ∨ (L-(1+t))*h+2*t < d))

theorem climb_seed {t : ℕ} (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : climbTest h L n g j t = true) (start : g ≤ (sums (A \ E) id).card) :
    Covers p A f (((j+1)*L+t*(L-1) : ℕ) : ℤ) (weight A f-(((j+1)*L+t*(L-1) : ℕ) : ℤ)) := by
  simp only [climbTest,decide_eq_true_eq] at test
  obtain ⟨enough,avail,none,dense,room⟩ := test
  obtain ⟨S,sub,u,seed,eq,top,left,number⟩ := level_complete box (empty_subset _) start
    (by simp only [card_empty]; omega) enough none
  exact climb box t (sub.trans sdiff_subset) left seed (by omega) (show 1 ≤ 1 by omega)
    (by omega) (by push_cast; omega) (by omega) (by omega)

#print axioms climb
#print axioms climb_seed

end Arxiv.«2612.03591».Threshold
