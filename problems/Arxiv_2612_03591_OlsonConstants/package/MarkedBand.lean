/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Distinguished

/-!
# Representable sums in one coset with a marked count
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

/-- A set of reachable offsets. When α holds the distinguished subset is represented
and we charge the full cost, without truncation at the characteristic. -/
structure Band (j : ZMod p →+ G) (A R : Finset G) (x : G) (d : ℕ) (α : Prop) where
  values : Finset (ZMod p)
  count : min p (d+1) ≤ values.card
  full : α → d+1 ≤ values.card
  chosen : α → ∃ u ∈ values, x + j u = ∑ z ∈ A ∩ R, z
  hit : ∀ u ∈ values, ∃ S ⊆ A, (∑ z ∈ S, z) = x + j u ∧ (S = A ∩ R → α)

theorem Band.nonempty (a : Band j A R x d α) : a.values.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (lt_min (Fact.out : p.Prime).pos (by omega)) a.count)

theorem terminal [Decidable α] (a : Band j A R x d α) (sole : Sole A R)
    (close : ∃ u, x + j u = ∑ z ∈ A ∩ R, z) :
    d + (if α then 1 else 2) ≤ p := by
  have cap := card_le_univ a.values
  rw [ZMod.card] at cap
  split
  · next h => exact (a.full h).trans cap
  · next h =>
    obtain ⟨u,eq⟩ := close
    have missing : u ∉ a.values := by
      intro present
      obtain ⟨S,sub,sum,flag⟩ := a.hit u present
      exact h (flag (sole S sub (sum.trans eq)))
    have strict : a.values.card < p := by
      have hi := card_le_univ (insert u a.values)
      rw [card_insert_of_notMem missing,ZMod.card] at hi
      exact hi
    have := a.count
    omega

theorem one_sum_card (X Y : Finset G) (hx : x ∈ X) (hy : y ∈ Y)
    (hu : ∀ u ∈ X, ∀ v ∈ Y, u+v = x+y → v = y) :
    X.card + Y.card ≤ (X+Y).card + 1 := by
  let P := X.image (· - x)
  let Q := Y.image (· - y)
  have hp : 0 ∈ P := mem_image.mpr ⟨x,hx,sub_self x⟩
  have hq : 0 ∈ Q := mem_image.mpr ⟨y,hy,sub_self y⟩
  have add : ∀ u ∈ P, ∀ v ∈ Q, u+v = 0 → v = 0 := by
    intro u hu' v hv' eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv'
    have ev : i + k = x + y := sub_eq_zero.mp (by
      rw [show i+k-(x+y) = i-x+(k-y) by abel,eq])
    exact sub_eq_zero.mpr (hu _ hi _ hk ev)
  have incl : P+Q ⊆ (X+Y).image (· - (x+y)) := by
    intro u h
    obtain ⟨i,hi,k,hk,rfl⟩ := mem_add.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨a+b,mem_add.mpr ⟨_,ha,_,hb,rfl⟩,by abel⟩
  have lim := (card_le_card incl).trans card_image_le
  have base := zero_sumset_card P Q hp hq add
  have inj (z : G) : Function.Injective (· - z) := fun _ _ h => sub_left_inj.mp h
  rw [show P.card = X.card from card_image_of_injective _ (inj _),
      show Q.card = Y.card from card_image_of_injective _ (inj _)] at base
  omega

#print axioms Band.nonempty
#print axioms terminal
#print axioms one_sum_card

end Arxiv.«2612.03591».Fibres
