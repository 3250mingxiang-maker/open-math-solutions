/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial

/-!
# Completing a partial matching with at most one unmatched point
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {α : Type*} [DecidableEq α] {A : Finset α} {p : α → α}

/-- Fixed points are isolated vertices. All other points belong to edges. -/
def Pairs (A : Finset α) (p : α → α) : Prop :=
  Function.Involutive p ∧ ∀ x ∈ A, p x ∈ A

def isolated (A : Finset α) (p : α → α) := A.filter (fun x => p x = x)

theorem stay_swap {x y z : α} (a : x ∈ A) (b : y ∈ A) (c : z ∈ A) :
    Equiv.swap x y z ∈ A := by
  simp only [Equiv.swap_apply_def]
  split
  · exact b
  split <;> assumption

theorem fix_two (ok : Pairs A p) {x y : α}
    (hx : x ∈ isolated A p) (hy : y ∈ isolated A p) (ne : x ≠ y) :
    ∃ q, Pairs A q ∧ (∀ t, p t ≠ t → q t = p t) ∧
      (isolated A q).card < (isolated A p).card := by
  obtain ⟨a,ax⟩ := mem_filter.mp hx
  obtain ⟨b,by'⟩ := mem_filter.mp hy
  let q := fun z => Equiv.swap x y (p z)
  have first : q x = y := by simp [q,ax]
  have second : q y = x := by simp [q,by']
  have rest {z} (nx : z ≠ x) (ny : z ≠ y) : q z = p z := by
    have n₁ : p z ≠ x := ax ▸ ok.1.injective.ne nx
    have n₂ : p z ≠ y := by' ▸ ok.1.injective.ne ny
    simp [q,Equiv.swap_apply_def,n₁,n₂]
  have keep (z : α) (nz : p z ≠ z) : q z = p z :=
    rest (by rintro rfl; exact nz ax) (by rintro rfl; exact nz by')
  refine ⟨q,⟨?_,fun _ hz => stay_swap a b (ok.2 _ hz)⟩,keep,?_⟩
  · intro z
    by_cases e : z = x
    · rw [e,first,second]
    by_cases f : z = y
    · rw [f,second,first]
    rw [rest e f,rest (by intro h; exact e (ok.1.injective (h.trans ax.symm)))
      (by intro h; exact f (ok.1.injective (h.trans by'.symm))),ok.1]
  · apply card_lt_card
    refine ⟨?_,fun sub => ne ((mem_filter.mp (sub hx)).2.symm.trans first)⟩
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz,?_⟩
    by_contra bad
    exact bad ((keep z bad).symm.trans h)

theorem complete {p : α → α} (ok : Pairs A p) :
    ∃ q, Pairs A q ∧ (∀ t, p t ≠ t → q t = p t) ∧ (isolated A q).card ≤ 1 := by
  by_cases small : (isolated A p).card ≤ 1
  · exact ⟨p,ok,fun _ _ => rfl,small⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨q,hq,kept,less⟩ := fix_two ok hx hy ne
  obtain ⟨r,hr,also,done'⟩ := complete hq
  refine ⟨r,hr,?_,done'⟩
  intro t ht
  exact (also t (by rwa [kept t ht])).trans (kept t ht)
termination_by (isolated A p).card

#print axioms stay_swap
#print axioms fix_two
#print axioms complete

end Arxiv.«2612.03591».Matchings
