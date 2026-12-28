/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Strip

/-!
# Finding a reserve inside a specified height interval
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E D : Finset G} {f : G → G × ℤ} {h L b r l w : ℕ}

theorem strip_slots (box : Strip p A E f h L) (sub : D ⊆ E)
    (rangeD : ∀ i ∈ D, (b : ℤ) < (f i).2 ∧ (f i).2 ≤ (w : ℤ)) :
    D.card ≤ (w-b)*h := by
  have sa := sub.trans box.part
  rw [← card_image_of_injOn (rect_inj box sa),box.size]
  apply slot_count (r := b) box.onto
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have bounds := rangeD _ hi
  exact ⟨bounds.1,by omega,box.diagram _ (sa hi)⟩

theorem strip_band (box : Strip p A E f h L) (large : (L-w+(l-1))*h+r ≤ E.card) :
    ∃ R ⊆ E, R.card = r ∧ ∀ i ∈ R, (l : ℤ) ≤ (f i).2 ∧ (f i).2 ≤ (w : ℤ) := by
  let T := E.filter fun i => (l : ℤ) ≤ (f i).2 ∧ (f i).2 ≤ (w : ℤ)
  let U := E.filter fun i => (w : ℤ) < (f i).2
  let V := E.filter fun i => (f i).2 < (l : ℤ)
  have su : U ⊆ E := filter_subset _ _
  have sv : V ⊆ E := filter_subset _ _
  have st : T ⊆ E := filter_subset _ _
  have high : U.card ≤ (L-w)*h :=
    strip_slots box su fun i hi => ⟨(mem_filter.mp hi).2,box.hi _ (box.part (su hi))⟩
  have low : V.card ≤ (l-1)*h := by
    have test := strip_slots (b := 0) (w := l-1) box sv fun i hi => by
      have h₁ := (mem_filter.mp hi).2
      have h₂ := box.tall i (sv hi)
      omega
    rwa [Nat.sub_zero] at test
  have sub : E ⊆ T ∪ (U ∪ V) := by
    intro i hi
    simp only [T,U,V,mem_union,mem_filter,hi,true_and]
    omega
  have left : r ≤ T.card := by
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le U V
    rw [add_mul] at large
    omega
  obtain ⟨R,sub,size⟩ := exists_subset_card_eq left
  exact ⟨R,sub.trans st,size,fun _ hi => (mem_filter.mp (sub hi)).2⟩

theorem occupied_level (box : Strip p A E f h L) (large : (L-1)*h < E.card)
    (lo : 1 ≤ w) (hi : w ≤ L) : ∃ i ∈ E, (f i).2 = (w : ℤ) := by
  obtain ⟨R,sub,num,rangeR⟩ := strip_band (l := w) (w := w) (r := 1) box
    (by rw [show L-w+(w-1) = L-1 by omega]; omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by omega)
  exact ⟨i,sub hi,le_antisymm (rangeR _ hi).2 (rangeR _ hi).1⟩

#print axioms strip_slots
#print axioms strip_band
#print axioms occupied_level

end Arxiv.«2612.03591».Threshold
