/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MorePairs

/-!
# Sums of several disjoint pairs and a shorter endpoint
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A D : Finset G} {f : G → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {h s u t z r R P j J k n : ℕ} {a b B : ℤ}

omit [Fintype G] in
theorem return_pair {i j : G} (hi : i ∈ D) (hj : j ∈ D) (ne : i ≠ j)
    (hp : Compatible p D f) (seed : Covers p ((D.erase i).erase j) f a b) :
    Covers p D f (a+((f i).2+(f j).2)) (b+((f i).2+(f j).2)) := by
  have first := (Coverage.append seed (notMem_erase j (D.erase i)) (hp j hj)).2
  rw [insert_erase (mem_erase.mpr ⟨ne.symm,hj⟩)] at first
  have both := (Coverage.append first (notMem_erase i D) (hp i hi)).2
  rw [insert_erase hi] at both
  rw [add_comm (f i).2,← add_assoc,← add_assoc]
  exact both

set_option maxHeartbeats 1400000

theorem several_pairs (chart : Chart A f h R P J) (dense : Dense A f h s z)
    (hk : h = Nat.card p.ker) (onto : Function.Surjective p)
    (hp : Compatible p A f) (inj : Set.InjOn f A)
    (sub : D ⊆ A) (pos : 1 ≤ k) (plenty : z+2*k+A.card ≤ t*h+D.card)
    (start : a = 2*(t : ℤ)+1) (stop : b = 2*(s : ℤ)+1-2*t) (fit : a ≤ b) :
    Covers p D f (k*a) (k*b) := by
  induction k generalizing D with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      simp only [Nat.zero_add,Nat.cast_one,one_mul]
      intro y lo hi x hx
      exact (remaining_pair chart dense hk onto hp inj sub
        (t := t) (by omega) (by omega) (by omega) x hx).1
    intro y lo hi
    rw [Nat.cast_succ,add_mul,one_mul] at lo hi
    let w := max a (y-k*b)
    have ab : (k : ℤ)*a ≤ k*b := mul_le_mul_of_nonneg_left fit (Int.natCast_nonneg k)
    obtain ⟨x,hx⟩ := onto (w : ZMod q)
    obtain ⟨i,hi,j,hj,ne,sum⟩ := (remaining_pair chart dense hk onto hp inj sub
      (t := t) (by omega) (by unfold w; omega) (by unfold w; omega) x hx).2
    have sz := card_erase_of_mem hi
    have sz' := card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ D.erase i)
    have seed := ih ((erase_subset j (D.erase i)).trans ((erase_subset i D).trans sub))
      (by omega) (by omega)
    have e : (f i).2+(f j).2 = w := congrArg Prod.snd sum
    have back := return_pair hi hj ne (fun v hv => hp v (sub hv)) seed
    rw [e] at back
    exact back y (by unfold w; omega) (by unfold w; omega)

omit [Fintype G] in
theorem mend (hp : Compatible p A f) (middle : Covers p A f B (weight A f-B))
    (start : Covers p A f a b) (overlap : B ≤ b+1) :
    Covers p A f a (weight A f-a) := by
  have mirror := Coverage.reflect start hp
  change Covers p A f (weight A f-b) (weight A f-a) at mirror
  intro y le hi
  by_cases left : y ≤ b
  · exact start y le left
  by_cases right : weight A f-b ≤ y
  · exact mirror y right hi
  exact middle y (by omega) (by omega)

#print axioms return_pair
#print axioms several_pairs
#print axioms mend

end Arxiv.«2612.03591».Threshold
