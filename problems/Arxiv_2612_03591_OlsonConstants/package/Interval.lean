/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Support

/-!
# Intervals with two representations

Use the group G × ℤ to remember the unreduced height. The indexed
form permits arbitrary signs, and no choice of a splitting of the
cyclic quotient is involved.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {A : Finset ι} {f : ι → G × ℤ} {q : ℕ} {a b : ℤ} {p : G →+ ZMod q}

def Covers (p : G →+ ZMod q) (A : Finset ι) (f : ι → G × ℤ) (a b : ℤ) : Prop :=
  ∀ j : ℤ, a ≤ j → j ≤ b → ∀ x : G, p x = (j : ZMod q) →
    2 ≤ (reps A f (x,j)).card

def Compatible (p : G →+ ZMod q) (A : Finset ι) (f : ι → G × ℤ) : Prop :=
  ∀ i ∈ A, p (f i).1 = ((f i).2 : ZMod q)

omit [DecidableEq ι] in
theorem Covers.restrict (h : Covers p A f a b) {l u : ℤ} (hl : a ≤ l) (hu : u ≤ b) :
    Covers p A f l u :=
  fun j low high => h j (hl.trans low) (high.trans hu)

theorem append (h : Covers p A f a b) {i : ι} (hi : i ∉ A)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) :
    Covers p (insert i A) f a b ∧
    Covers p (insert i A) f (a+(f i).2) (b+(f i).2) := by
  constructor
  · intro j hl hu x hx
    rw [reps_insert hi]
    exact (h j hl hu x hx).trans (Nat.le_add_right _ _)
  · intro j hl hu x hx
    rw [reps_insert hi, Prod.mk_sub_mk]
    have he : p (x-(f i).1) = ((j-(f i).2 : ℤ) : ZMod q) := by
      rw [map_sub,hx,hp,Int.cast_sub]
    exact (h (j-(f i).2) (by omega) (by omega) _ he).trans (Nat.le_add_left _ _)

theorem extend (h : Covers p A f a b) {i : ι} (hi : i ∉ A)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) (hw : (f i).2 ≤ b-a+1) :
    Covers p (insert i A) f a (b+(f i).2) := by
  obtain ⟨old,new⟩ := append h hi hp
  intro j hl hu
  by_cases e : j ≤ b
  · exact old j hl e
  · exact new j (by omega) hu

omit [DecidableEq ι] [DecidableEq G] in
theorem compatible_sum (hp : Compatible p A f) :
    p (∑ i ∈ A, f i).1 = ((∑ i ∈ A, f i).2 : ZMod q) := by
  change p (AddMonoidHom.fst G ℤ (∑ i ∈ A, f i)) =
    ((AddMonoidHom.snd G ℤ (∑ i ∈ A, f i)) : ZMod q)
  rw [map_sum,map_sum,map_sum,Int.cast_sum]
  exact sum_congr rfl hp

theorem complement_count (A : Finset ι) (f : ι → G × ℤ) (z : G × ℤ) :
    (reps A f z).card ≤ (reps A f ((∑ i ∈ A, f i)-z)).card := by
  apply card_le_card_of_injOn (fun S => A \ S)
  · intro S h
    obtain ⟨hs,rfl⟩ := mem_reps.mp h
    exact mem_reps.mpr ⟨sdiff_subset,eq_sub_of_add_eq (sum_sdiff hs)⟩
  · intro S hs T ht eq
    have h := congrArg (fun U => A \ U) eq
    simpa only [Finset.sdiff_sdiff_eq_self (mem_reps.mp hs).1,Finset.sdiff_sdiff_eq_self (mem_reps.mp ht).1]
      using h

theorem reflect (h : Covers p A f a b) (hp : Compatible p A f) :
    Covers p A f ((∑ i ∈ A, f i).2-b) ((∑ i ∈ A, f i).2-a) := by
  intro j hl hu x hx
  let s := ∑ i ∈ A, f i
  have he : p (s.1-x) = ((s.2-j : ℤ) : ZMod q) := by
    rw [map_sub,hx,Int.cast_sub,compatible_sum hp]
  have h₁ := h (s.2-j) (by unfold s; omega) (by unfold s; omega) _ he
  have h₂ : 2 ≤ (reps A f (s-((s: G × ℤ)-(x,j)))).card :=
    h₁.trans (complement_count _ _ (s-(x,j)))
  simpa using h₂

theorem finish_seed (h : Covers p A f a b) (hp : Compatible p A f)
    (mid : (∑ i ∈ A, f i).2 ≤ 2*b+1) : Covers p A f a ((∑ i ∈ A, f i).2-a) := by
  intro j hl hu
  by_cases h' : j ≤ b
  · exact h j hl h'
  · exact reflect h hp j (by omega) hu

omit [DecidableEq ι] in
theorem ordinary_count {x : G} {j : ℤ} (A : Finset ι) (f : ι → G × ℤ) :
    (reps A f (x,j)).card ≤ (reps A (fun i => (f i).1) x).card := by
  apply card_le_card
  intro T ht
  obtain ⟨hs,he⟩ := mem_reps.mp ht
  refine mem_reps.mpr ⟨hs,?_⟩
  change ∑ i ∈ T, AddMonoidHom.fst G ℤ (f i) = x
  rw [← map_sum,he]
  rfl

omit [DecidableEq ι] in
theorem Covers.unique_gap [NeZero q] (h : Covers p A f a b)
    {x : G} (unique : (reps A (fun i => (f i).1) x).card = 1) : b-a+1 < q := by
  by_contra! hw
  let z := p x - (a : ZMod q)
  have hz : (z.val : ℤ) < q := by exact_mod_cast z.val_lt
  have hx : p x = ((a+z.val : ℤ) : ZMod q) := by
    rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
    unfold z
    abel
  have hh := (h _ (by omega) (by omega) x hx).trans (ordinary_count A f)
  omega

#print axioms Covers.restrict
#print axioms append
#print axioms extend
#print axioms compatible_sum
#print axioms complement_count
#print axioms reflect
#print axioms finish_seed
#print axioms ordinary_count
#print axioms Covers.unique_gap

end Arxiv.«2612.03591».Coverage
