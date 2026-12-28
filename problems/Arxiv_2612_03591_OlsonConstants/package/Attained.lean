/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Middle

/-!
# Tracking attainable sums in one unreduced fibre
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} {p : G →+ ZMod q}
  {X S : Finset G} {f : G → G × ℤ} {u : ℤ} {i j k : G}

/-- The first coordinates in X are attainable at height u. -/
def Attained (p : G →+ ZMod q) (S : Finset G) (f : G → G × ℤ) (u : ℤ) (X : Finset G) : Prop :=
  ∀ x ∈ X, p x = (u : ZMod q) ∧ 1 ≤ (reps S f (x,u)).card

theorem attained_le [Fintype G] (hit : Attained p S f u X) :
    X.card ≤ Nat.card p.ker := by
  rw [Nat.card_eq_fintype_card]
  exact (card_le_card (show X ⊆ univ.filter (fun x => p x = (u : ZMod q))
    from fun x hx => mem_filter.mpr ⟨mem_univ _,(hit x hx).1⟩)).trans
      (fibre_le_kernel _ _ _)

theorem attained_fills [Fintype G] (hit : Attained p S f u X) (big : Nat.card p.ker ≤ X.card) :
    Fills p S f u u := by
  have small : X ⊆ univ.filter (fun x => p x = (u : ZMod q)) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,(hit x hx).1⟩
  rw [Nat.card_eq_fintype_card] at big
  have he := eq_of_subset_of_card_le small ((fibre_le_kernel _ _ _).trans big)
  intro y l h x hx
  have same : y = u := by omega
  subst y
  exact (hit x (by rw [he]; exact mem_filter.mpr ⟨mem_univ _,hx⟩)).2

theorem equal_choices (hi : i ∉ S) (hj : j ∉ insert i S) (eq : (f j).2 = (f i).2)
    (x : G) (u : ℤ) :
    (reps S f (x-(f i).1,u)).card + (reps S f (x-(f j).1,u)).card ≤
      (reps (insert j (insert i S)) f (x,u+(f i).2)).card := by
  rw [reps_insert hj,reps_insert hi,reps_insert hi,Prod.mk_sub_mk,Prod.mk_sub_mk,eq,
    add_sub_cancel_right]
  omega

theorem attained_step (hit : Attained p S f u X) (hi : i ∉ S) (hj : j ∉ insert i S)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) (eq : (f j).2 = (f i).2)
    (hk : p k = 0) (move : (f j).1 = k+(f i).1) :
    Attained p (insert j (insert i S)) f (u+(f i).2)
      (shift (X ∪ shift X k) (f i).1) := by
  intro x hx
  have pair := equal_choices hi hj eq x u
  rcases mem_union.mp (mem_shift.mp hx) with h|h
  · obtain ⟨he,more⟩ := hit _ h
    rw [map_sub,hp,sub_eq_iff_eq_add] at he
    exact ⟨by rw [he,Int.cast_add],by omega⟩
  · have h' : x-(f j).1 ∈ X := by rw [move,add_comm,← sub_sub]; exact mem_shift.mp h
    obtain ⟨he,more⟩ := hit _ h'
    rw [move,map_sub,map_add,hk,zero_add,hp,sub_eq_iff_eq_add] at he
    exact ⟨by rw [he,Int.cast_add],by omega⟩

theorem doubled (hit : Fills p S f u u) (hi : i ∉ S) (hj : j ∉ insert i S)
    (pi : p (f i).1 = ((f i).2 : ZMod q)) (pj : p (f j).1 = ((f j).2 : ZMod q))
    (eq : (f j).2 = (f i).2) :
    Covers p (insert j (insert i S)) f (u+(f i).2) (u+(f i).2) := by
  intro y lo up x hx
  have he : y = u+(f i).2 := by omega
  subst y
  apply le_trans _ (equal_choices hi hj eq x u)
  exact Nat.add_le_add
    (hit u le_rfl le_rfl _ (by rw [map_sub,hx,pi,Int.cast_add,add_sub_cancel_right]))
    (hit u le_rfl le_rfl _ (by rw [map_sub,hx,pj,eq,Int.cast_add,add_sub_cancel_right]))

#print axioms attained_le
#print axioms attained_fills
#print axioms equal_choices
#print axioms attained_step
#print axioms doubled

end Arxiv.«2612.03591».Threshold
