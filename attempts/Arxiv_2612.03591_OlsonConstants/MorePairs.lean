/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SparePairs

/-!
# Disjoint pairs in a height band after earlier positions have been used
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A D : Finset G} {f : G → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {h s u t z r R P j J k n : ℕ} {a b B : ℤ}

omit [AddCommGroup G] [Fintype G] in
theorem remaining_bands (chart : Chart A f h R P J) (dense : Dense A f h s z)
    (sub : D ⊆ A) {d : ℕ} (sep : r+t ≤ d) (up : d+t ≤ s) :
    2*(t*h)+D.card ≤ (band D f r t).card+(band D f d t).card+z+A.card := by
  let V := band A f r t ∪ band A f d t
  let W := band D f r t ∪ band D f d t
  have cnt : V.card = (band A f r t).card+(band A f d t).card :=
    card_union_of_disjoint (separated sep)
  have rem : W.card = (band D f r t).card+(band D f d t).card :=
    card_union_of_disjoint (separated sep)
  have use : V ∩ D ⊆ W := by
    intro i hi
    obtain ⟨mem,hd⟩ := mem_inter.mp hi
    rcases mem_union.mp mem with left|right
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hd,(mem_filter.mp left).2⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hd,(mem_filter.mp right).2⟩))
  have le := card_le_card use
  have union := card_le_card (show V ∪ D ⊆ A from
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) sub)
  have eq := card_inter_add_card_union V D
  have both := joint_count chart dense sep up
  omega

theorem remaining_pair (chart : Chart A f h R P J) (dense : Dense A f h s z)
    (hk : h = Nat.card p.ker) (onto : Function.Surjective p)
    (hp : Compatible p A f) (inj : Set.InjOn f A)
    (sub : D ⊆ A) (plenty : z+2+A.card ≤ t*h+D.card)
    {y : ℤ} (lo : 2*(t : ℤ)+1 ≤ y) (hi : y ≤ 2*(s : ℤ)+1-2*t)
    (x : G) (hx : p x = (y : ZMod q)) :
    2 ≤ (reps D f (x,y)).card ∧ ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ f i + f j = (x,y) := by
  obtain ⟨r,d,sep,up,eq⟩ := choose_bands lo hi
  let I := band D f r t
  let K := band D f d t
  have ii : I ⊆ D := filter_subset _ _
  have kk : K ⊆ D := filter_subset _ _
  have dis : Disjoint I K := separated sep
  have count : 2 ≤ (I.image f ∩ K.image (fun i => (x,y)-f i)).card := by
    refine reflected_count (r := (r : ℤ)) (t := t) onto (x,y) ii kk
      (fun _ h _ h' => inj (sub h) (sub h')) ?_ ?_ ?_
    · intro i h
      obtain ⟨mem,low,high⟩ := band_bounds h
      exact ⟨low,high,hp i (sub mem)⟩
    · intro i h
      obtain ⟨mem,low,high⟩ := band_bounds h
      change (r : ℤ) < y-(f i).2 ∧ y-(f i).2 ≤ (r : ℤ)+t ∧
        p (x-(f i).1) = ((y-(f i).2 : ℤ) : ZMod q)
      refine ⟨by omega,by omega,?_⟩
      rw [map_sub,hx,hp i (sub mem),Int.cast_sub]
    · rw [← hk]
      have both := remaining_bands chart dense sub sep up
      unfold I K
      omega
  refine ⟨count.trans (pair_count _ ii kk dis),?_⟩
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) count)
  obtain ⟨hl,hr⟩ := mem_inter.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  obtain ⟨j,hj,e⟩ := mem_image.mp hr
  exact ⟨i,ii hi,j,kk hj,fun h => disjoint_left.mp dis hi (h.symm ▸ hj),
    eq_sub_iff_add_eq.mp e.symm⟩

#print axioms remaining_bands
#print axioms remaining_pair

end Arxiv.«2612.03591».Threshold
