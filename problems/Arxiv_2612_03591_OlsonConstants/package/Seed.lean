/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Extend

/-!
# The seed in the trivial kernel

The first four consecutive positive heights give single coverage
through ten and double coverage from three to seven. In the latter
interval the two end heights come from the two representations of
three using the first three terms.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {A : Finset ι} {f : ι → G × ℤ} {q : ℕ} {p : G →+ ZMod q} {W : ℤ}

structure Wide (p : G →+ ZMod q) (A : Finset ι) (f : ι → G × ℤ) (W : ℤ) : Prop where
  all : Fills p A f 0 W
  twice : Covers p A f 3 (W-3)

omit [DecidableEq ι] in
theorem trivial_filled (f : ι → G × ℤ) (hk : Nat.card p.ker = 1) : Fills p ∅ f 0 0 := by
  intro v hl hu x hx
  have : v = 0 := by omega
  subst v
  rw [Int.cast_zero] at hx
  let _ : Subsingleton p.ker := (Nat.card_eq_one_iff_unique.mp hk).1
  have he : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : p.ker) 0)
  subst x
  exact card_pos.mpr ⟨∅,mem_reps.mpr ⟨Subset.rfl,sum_empty⟩⟩

theorem consecutive_four {i j k l : ι} (hk : Nat.card p.ker = 1)
    (hp : Compatible p {l,k,j,i} f) (fresh : j ∉ ({i} : Finset ι))
    (fresh' : k ∉ ({j,i} : Finset ι)) (fresh'' : l ∉ ({k,j,i} : Finset ι))
    (one : (f i).2 = 1) (two : (f j).2 = 2) (three : (f k).2 = 3) (four : (f l).2 = 4) :
    Wide p {l,k,j,i} f 10 := by
  have h₁ : Fills p {i} f 0 1 := by
    simpa only [one,zero_add,insert_empty_eq] using (trivial_filled f hk).extend
      (notMem_empty i) (hp i (by simp)) (by omega)
  have h₂ : Fills p {j,i} f 0 3 := by
    convert h₁.extend fresh (hp j (by simp)) (by omega) using 1
    omega
  have h₃ : Fills p {k,j,i} f 0 6 := by
    convert h₂.extend fresh' (hp k (by simp)) (by omega) using 1
    omega
  have d₃ : Covers p {k,j,i} f 3 3 := by
    convert overlap h₂ fresh' (hp k (by simp)) (by omega) using 1
    omega
  have h := hp l (by simp)
  constructor
  · convert h₃.extend fresh'' h (by omega) using 1
    omega
  · obtain ⟨before,after⟩ := append d₃ fresh'' h
    have middle := overlap h₃ fresh'' h (by omega)
    intro v hl hu
    by_cases e : v ≤ 3
    · exact before v hl e
    by_cases e' : 7 ≤ v
    · exact after v (by omega) (by omega)
    exact middle v (by omega) (by omega)

theorem Wide.extend (h : Wide p A f W) {i : ι} (hi : i ∉ A)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) (le : (f i).2 ≤ W-5) :
    Wide p (insert i A) f (W+(f i).2) := by
  refine ⟨h.all.extend hi hp (by omega),?_⟩
  rw [add_sub_right_comm]
  exact Coverage.extend h.twice hi hp (by omega)

#print axioms trivial_filled
#print axioms consecutive_four
#print axioms Wide.extend

end Arxiv.«2612.03591».Coverage
