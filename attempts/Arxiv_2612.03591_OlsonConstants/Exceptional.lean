/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RowSum
public import Stage

/-!
# The exceptional case forces a cyclic group

There is no need to recover the original signs. A unique representation
must avoid or exhaust the exterior terms. Their sum must therefore be
nonzero, since otherwise toggling all of them would give a second
representation.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support Packing

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] {A E : Finset ι}
  {q : ℕ} {p : G →+ ZMod q} {x : G} {f : ι → G × ℤ}

theorem toggle {g : ι → G} (unique : (reps A g x).card = 1)
    (sub : E ⊆ A) (ne : E.Nonempty)
    (edge : ∀ T ∈ reps A g x, Disjoint T E ∨ E ⊆ T) :
    ∑ i ∈ E, g i ≠ 0 := by
  classical
  intro hz
  obtain ⟨T,he⟩ := card_eq_one.mp unique
  have ht : T ∈ reps A g x := by rw [he]; exact mem_singleton_self _
  obtain ⟨hs,hx⟩ := mem_reps.mp ht
  obtain ⟨a,ha⟩ := ne
  rcases edge T ht with left | right
  · have mem : T ∪ E ∈ reps A g x :=
      mem_reps.mpr ⟨union_subset hs sub,by rw [sum_union left,hz,add_zero,hx]⟩
    rw [he,mem_singleton] at mem
    have : a ∈ T := mem ▸ (show a ∈ T ∪ E from mem_union_right _ ha)
    exact disjoint_left.mp left this ha
  · have mem : T \ E ∈ reps A g x := by
      refine mem_reps.mpr ⟨sdiff_subset.trans hs,?_⟩
      have h := sum_sdiff (f := g) right
      rwa [hz,add_zero,hx] at h
    rw [he,mem_singleton] at mem
    have : a ∈ T \ E := by rw [mem]; exact right ha
    exact (mem_sdiff.mp this).2 ha

def exterior (A : Finset ι) (f : ι → G × ℤ) : Finset ι :=
  A.filter fun i => 0 < (f i).2

theorem at_edge (nn : ∀ i ∈ A, 0 ≤ (f i).2) (hp : Compatible p A f)
    (total : weight A f = q) (cover : Covers p A f 1 ((q:ℤ)-1))
    (unique : (reps A (fun i => (f i).1) x).card = 1)
    (T : Finset ι) (ht : T ∈ reps A (fun i => (f i).1) x) :
    Disjoint T (exterior A f) ∨ exterior A f ⊆ T := by
  classical
  obtain ⟨sub,hx⟩ := mem_reps.mp ht
  have fst : (∑ i ∈ T, f i).1 = x := by
    change AddMonoidHom.fst G ℤ (∑ i ∈ T, f i) = x
    rw [map_sum]
    exact hx
  let w := fun i => (f i).2.toNat
  have wt : weight T f = ((∑ i ∈ T, w i : ℕ) : ℤ) :=
    weight_sum (fun i hi => nn i (sub hi))
  have wa : (∑ i ∈ A, w i) = q := by
    rw [weight_sum nn] at total
    exact_mod_cast total
  have htq := sum_le_sum_of_subset (f := w) sub
  have sides : (∑ i ∈ T, w i) = 0 ∨ (∑ i ∈ T, w i) = q := by
    by_contra! h
    have he : p x = ((weight T f : ℤ) : ZMod q) := by
      rw [← fst]
      exact compatible_sum (fun i hi => hp i (sub hi))
    have hlow := (cover _ (by omega) (by omega) _ he).trans (ordinary_count A f)
    omega
  rcases sides with h|h
  · left
    refine disjoint_left.mpr ?_
    intro i hi he
    have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
    have := (mem_filter.mp he).2
    unfold w at *
    omega
  · right
    intro i hi
    obtain ⟨ha,hp⟩ := mem_filter.mp hi
    by_contra ht
    have h₁ := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ha,ht⟩)
    have h₂ := sum_sdiff (f := w) sub
    unfold w at *
    omega

theorem cyclic_exception [Finite G] [NeZero q]
    (onto : Function.Surjective p) (prime : (Nat.card p.ker).Prime)
    (odd : Odd (Nat.card p.ker)) (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (hp : Compatible p A f) (inj : Set.InjOn (fun i => (f i).1) A)
    {s : ℕ} (num : (exterior A f).card = Nat.card p.ker*s)
    (packed : 2*q = Nat.card p.ker*s*(s+1))
    (total : weight A f = q) (cover : Covers p A f 1 ((q:ℤ)-1))
    (unique : (reps A (fun i => (f i).1) x).card = 1) :
    IsAddCyclic G := by
  let w := fun i => (f i).2.toNat
  have sum : ∑ i ∈ exterior A f, w i = q := by
    unfold exterior
    rw [sum_filter_of_ne]
    · rw [weight_sum nn] at total
      exact_mod_cast total
    · intro i _ hi
      unfold w at hi
      omega
  have pos : ∀ i ∈ exterior A f, 0 < w i := by
    intro i hi
    have := (mem_filter.mp hi).2
    unfold w
    omega
  have he : (exterior A f).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at sum
    exact NeZero.ne q sum.symm
  have sub : exterior A f ⊆ A := filter_subset _ _
  have nz := toggle unique sub he (at_edge nn hp total cover unique)
  obtain ⟨v,hv⟩ := onto 1
  apply cyclic_of_lift onto prime hv
  have aux : ∀ i ∈ exterior A f, p (f i).1 = (w i : ZMod q) := by
    intro i hi
    rw [hp i (sub hi)]
    unfold w
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (nn i (sub hi))]
  have hs := full_sum (inj.mono (by exact_mod_cast sub)) aux pos num
    (by rw [sum,packed]) odd hv
  rwa [hs,sum] at nz

#print axioms toggle
#print axioms at_edge
#print axioms cyclic_exception

end Arxiv.«2612.03591».Coverage
