/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import JoinFibres
public import Middle

/-!
# Attainable sets at each internal count in one row
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u v t : ℤ}

open Matchings

omit [DecidableEq G] in
theorem uniform_weight (row : ∀ i ∈ S, (f i).2 = v) :
    weight S f = S.card*v := by
  rw [weight,Prod.snd_sum,sum_congr rfl row,sum_const,nsmul_eq_mul]

theorem row_attained (box : Strip p A E f h L) (sub : S ⊆ A)
    (row : ∀ i ∈ S, (f i).2 = v) (pos : 1 ≤ k) (small : k < S.card) :
    ∃ X, Attained p S f (k*v) X ∧ S.card-1 ≤ X.card := by
  let g := fun i => (f i).1
  have inj : Set.InjOn g S := fun _ a _ b => box.inj (sub a) (sub b)
  have ct := card_image_of_injOn inj
  refine ⟨picks (S.image g) k,?_,by
    have h' := internal_sums (A := S.image g) pos (by omega)
    rwa [ct] at h'⟩
  intro x hx
  obtain ⟨U,hU,e⟩ := mem_image.mp hx
  obtain ⟨inside,count⟩ := mem_powersetCard.mp hU
  let T := S.filter fun i => g i ∈ U
  have ts : T ⊆ S := filter_subset _ _
  have same : T.image g = U := by
    ext y
    rw [mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (mem_filter.mp ha).2
    intro hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (inside hy)
    exact ⟨_,mem_filter.mpr ⟨hi,hy⟩,rfl⟩
  have it : Set.InjOn g T := fun _ a _ b => inj (ts a) (ts b)
  have card : T.card = k := by rw [← card_image_of_injOn it,same,count]
  rw [← same,sum_image it] at e
  have heights (i : G) (hi : i ∈ T) := row i (ts hi)
  constructor
  · rw [← e,map_sum,← card]
    have eq (i : G) (hi : i ∈ T) : p (g i) = (v : ZMod q) :=
      (box.diagram _ (sub (ts hi))).trans (by rw [heights _ hi])
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    push_cast
    rfl
  apply card_pos.mpr
  refine ⟨T,mem_reps.mpr ⟨ts,Prod.ext ?_ ?_⟩⟩
  · rw [Prod.fst_sum]
    exact e
  · exact (uniform_weight heights).trans (by rw [card])

#print axioms uniform_weight
#print axioms row_attained

end Arxiv.«2612.03591».Threshold
