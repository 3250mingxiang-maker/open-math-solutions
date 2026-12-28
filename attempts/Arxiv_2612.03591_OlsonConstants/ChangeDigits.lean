/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds

/-!
# Checking a new radix list by its action on labels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

def validConversion (f g : List ℕ) (p : ℕ) : Bool :=
  let X := List.range f.prod
  byteAt p 0 == 0 &&
    X.all fun i =>
      let u := byteAt p i
      decide (u < g.prod ∧ (u = 0 → i = 0)) &&
        X.all fun j => byteAt p (subIndex f i j) == subIndex g u (byteAt p j)
variable {G : Type} [AddCommGroup G] {f g : List ℕ} {p : ℕ}

theorem change_groups (h : Labels f G) (ok : validConversion f g p = true) :
    Nonempty (Labels g G) := by
  simp only [validConversion,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  let c : G → ℕ := byteAt p ∘ h.code
  have sub : ∀ x y, c (x-y) = subIndex g (c x) (c y) := by
    intro x y
    simp only [c,Function.comp_apply,h.sub]
    exact (ok.2 _ (h.finite x)).2 _ (h.finite y)
  have zero : c 0 = 0 := by simp [c,h.zero,ok.1]
  have inj : Function.Injective c := by
    intro x y eq
    have e : c (x-y) = 0 := by rw [sub,eq,←sub,sub_self,zero]
    have := (ok.2 _ (h.finite (x-y))).1.2 e
    rw [← h.zero,h.injective.eq_iff,sub_eq_zero] at this
    exact this
  exact ⟨⟨c,fun x => (ok.2 _ (h.finite x)).1.1,inj,zero,sub⟩⟩

theorem converted {k : ℕ} (test : validConversion f g p = true)
    (equal : f.prod = g.prod) (cover : Eliminated g k) : Eliminated f k := by
  intro G _ _ ord lab
  obtain ⟨t⟩ := change_groups lab test
  exact cover G (equal.symm.trans ord) t

#print axioms change_groups
#print axioms converted

end Arxiv.«2612.03591».Exhaust.Orbit
