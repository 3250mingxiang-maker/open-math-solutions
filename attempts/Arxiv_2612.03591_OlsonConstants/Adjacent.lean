/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SlotReserve

/-!
# Reducing the least selected height by at most one gap
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem earlier_weight (box : Strip p A E f h L) (many : (L-g)*h < E.card)
    (sub : S ⊆ E) (occupied : S.Nonempty) :
    ∃ R ⊆ E, R.card ≤ S.card ∧ weight R f < weight S f ∧
      weight S f ≤ weight R f+g := by
  obtain ⟨i,hi,least⟩ := S.exists_min_image (fun i => (f i).2) occupied
  have top := box.hi i (box.part (sub hi))
  have bot := box.tall _ (sub hi)
  have less := (erase_subset i S).trans sub
  have step := weight_insert (f := f) (notMem_erase i S)
  rw [insert_erase hi] at step
  have sz := card_erase_add_one hi
  by_cases small : (f i).2 ≤ g
  · exact ⟨_,less,by omega,by omega,by omega⟩
  obtain ⟨D,sd,size,rangeD⟩ := strip_band (l := (f i).2.toNat-g)
    (w := (f i).2.toNat-1) (r := 1) box (by
      rw [show L-((f i).2.toNat-1)+((f i).2.toNat-g-1) = L-g by omega]
      omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨lo,up⟩ := rangeD j hj
  have out : j ∉ S := by
    intro h
    have ge : (f i).2 ≤ (f j).2 := least j h
    omega
  have fresh : j ∉ S.erase i := fun h => out (mem_erase.mp h).2
  refine ⟨_,insert_subset (sd hj) less,by rw [card_insert_of_notMem fresh]; omega,?_⟩
  rw [weight_insert fresh]
  constructor <;> omega

theorem span_shifts (box : Strip p A E f h L) (many : (L-g)*h < E.card)
    (gap : (g : ℤ) ≤ b-a+1)
    (all : ∀ R ⊆ E, R.card ≤ r → Covers p A f (a+weight R f) (b+weight R f))
    (sub : S ⊆ E) (size : S.card ≤ r) :
    Covers p A f a (b+weight S f) := by
  intro y lo hi
  let V := E.powerset.filter (fun R => R.card ≤ r ∧ y ≤ b+weight R f)
  have here : S ∈ V := mem_filter.mpr ⟨mem_powerset.mpr sub,size,hi⟩
  obtain ⟨R,hR,minimal⟩ := V.exists_min_image (fun R => weight R f) ⟨S,here⟩
  obtain ⟨hv,cap,stop⟩ := mem_filter.mp hR
  have part := mem_powerset.mp hv
  refine all R part cap y ?_ stop
  by_contra! bad
  have occ : R.Nonempty := by
    by_contra! no
    have : weight R f = 0 := by simp [weight,no]
    omega
  obtain ⟨T,te,le,lt,step⟩ := earlier_weight box many part occ
  exact lt.not_ge (minimal T (mem_filter.mpr ⟨mem_powerset.mpr te,le.trans cap,by omega⟩))

#print axioms earlier_weight
#print axioms span_shifts

end Arxiv.«2612.03591».Threshold
