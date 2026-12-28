/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rectangle
public import SlotReserve

/-!
# Finding prescribed height differences and a crowded row
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] {q : ℕ} {p : G →+ ZMod q}
  {A E D S : Finset G} {f : G → G × ℤ} {h L k : ℕ}

theorem crowded (box : Strip p A E f h L) (sub : D ⊆ E)
    (hd : L*k < D.card) :
    ∃ w : ℤ, 1 ≤ w ∧ w ≤ L ∧ k < (D.filter fun i => (f i).2 = w).card := by
  let I := Ioc 0 (L : ℤ)
  have inside (i : G) (hi : i ∈ D) : (f i).2 ∈ I :=
    mem_Ioc.mpr ⟨box.tall _ (sub hi),box.hi _ (box.part (sub hi))⟩
  have he : I.card = L := by simp [I]
  rw [card_eq_sum_card_fiberwise (f := fun i => (f i).2) inside] at hd
  by_contra! low
  have hs : (∑ i ∈ I, k) = L*k := by rw [sum_const,he,smul_eq_mul]
  apply hd.not_ge
  rw [← hs]
  exact sum_le_sum (fun i hi => low i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)

variable [Fintype G] [DecidableEq G]

theorem count_shift (box : Strip p A E f h L) (sub : D ⊆ E) (sd : S ⊆ D)
    (e : ℤ) (fit : ∀ i ∈ S, 1 ≤ (f i).2+e ∧ (f i).2+e ≤ L)
    (absent : ∀ i ∈ S, ∀ j ∈ D, (f j).2 ≠ (f i).2+e) :
    D.card+S.card ≤ L*h := by
  obtain ⟨a,ha⟩ := box.onto (e : ZMod q)
  let g := fun i => f i+(a,e)
  have inj := rect_inj box (sub.trans box.part)
  have injg : Set.InjOn g S := fun _ hi _ hj he => inj (sd hi) (sd hj) (add_right_cancel he)
  have dis : Disjoint (D.image f) (S.image g) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy'
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    exact absent i hi j hj (congrArg Prod.snd eq)
  rw [← card_image_of_injOn inj,← card_image_of_injOn injg,← card_union_of_disjoint dis,
    box.size]
  apply slot_count (r := 0) box.onto
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have ha := box.part (sub hi)
    exact ⟨box.tall _ (sub hi),by simpa using box.hi i ha,box.diagram i ha⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have ht := fit i hi
    have he : p ((f i).1+a) = (((f i).2+e : ℤ) : ZMod q) := by
      rw [map_add,box.diagram i (box.part (sub (sd hi))),ha,Int.cast_add]
    exact ⟨ht.1,by simpa [g] using ht.2,he⟩

theorem height_difference (box : Strip p A E f h L) (sub : D ⊆ E)
    (density : 2*(L*h) < 3*D.card) {e : ℤ} (lo : 1 ≤ e) (hi : 2*e ≤ L) :
    ∃ i ∈ D, ∃ j ∈ D, (f j).2 = (f i).2+e := by
  by_contra! no
  let P := fun i => (f i).2+e ≤ L
  have up := count_shift box sub (filter_subset P D) e (by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    have := box.tall _ (sub hi)
    exact ⟨by omega,le⟩) (fun i hi => no i (mem_filter.mp hi).1)
  have down := count_shift box sub (filter_subset (fun i => ¬ P i) D) (-e) (by
    intro i hx
    obtain ⟨hx,lt⟩ := mem_filter.mp hx
    unfold P at lt
    have := box.hi _ (box.part (sub hx))
    omega) (by
      intro i hx j hj eq
      apply no j hj i (mem_filter.mp hx).1
      omega)
  have := card_filter_add_card_filter_not (s := D) P
  omega

theorem exact_difference (box : Strip p A E f h L) (sub : D ⊆ E)
    {e : ℤ} (lo : 1 ≤ e) (hi : 2*e ≤ L)
    (density : (L+e.toNat)*h < 2*D.card) :
    ∃ i ∈ D, ∃ j ∈ D, (f j).2 = (f i).2+e := by
  by_contra! no
  let P := fun i => (f i).2+e ≤ L
  have up := count_shift box sub (filter_subset P D) e (by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    have := box.tall _ (sub hi)
    exact ⟨by omega,le⟩) (fun i hi => no i (mem_filter.mp hi).1)
  have down := strip_slots (b := L-e.toNat) (w := L) box
    ((filter_subset (fun i => ¬ P i) D).trans sub) (by
      intro i hi'
      obtain ⟨hi',no⟩ := mem_filter.mp hi'
      unfold P at no
      exact ⟨by omega,box.hi _ (box.part (sub hi'))⟩)
  rw [show L-(L-e.toNat)=e.toNat by omega] at down
  rw [Nat.add_mul] at density
  have := card_filter_add_card_filter_not (s := D) P
  omega

theorem dense_step (box : Strip p A E f h L) (sub : D ⊆ E)
    {r d : ℕ} (limit : d+2*(r+1) ≤ D.card)
    (dense : 2*(L*h) < 3*(d+2) ∨ 4 ≤ h ∧ (L+(r+1))*h < 2*(d+2*(r+1)))
    {e : ℤ} (lo : 1 ≤ e) (hi : 2*e ≤ L) (cost : e.toNat ≤ r+1) :
    (∃ i ∈ D, ∃ j ∈ D, (f j).2 = (f i).2+e) ∧
    (2*(L*h) < 3*(d+2) ∨ 4 ≤ h ∧ (L+r)*h < 2*(d+2*r)) := by
  rcases dense with dense|⟨large,cap⟩
  · exact ⟨height_difference box sub (by omega) lo hi,Or.inl dense⟩
  have le := Nat.mul_le_mul_right h (Nat.add_le_add_left cost L)
  refine ⟨exact_difference box sub lo hi (by omega),Or.inr ⟨large,?_⟩⟩
  rw [← Nat.add_assoc,Nat.succ_mul] at cap
  omega

#print axioms exact_difference
#print axioms dense_step
#print axioms crowded
#print axioms count_shift
#print axioms height_difference

end Arxiv.«2612.03591».Threshold
