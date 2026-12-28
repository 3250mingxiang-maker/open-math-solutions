/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import JoinFibres
public import TwoMoving

/-!
# Two choices in a third row when the first two fill a fibre
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem single_sum (dis : Disjoint S T)
    (left : Attained p S f u X) (right : Attained p T f v Y)
    (many : Nat.card p.ker+1 ≤ X.card+Y.card) (x : G) (hx : p x = ((u+v : ℤ) : ZMod q)) :
    1 ≤ (reps (S ∪ T) f (x,u+v)).card := by
  let Z := Y.image (x-·)
  have card : Z.card = Y.card := card_image_of_injective _ (fun _ _ h => by simpa using h)
  have bound : (X ∪ Z).card ≤ Nat.card p.ker := by
    rw [Nat.card_eq_fintype_card]
    refine le_trans (card_le_card ?_) (fibre_le_kernel p univ (u : ZMod q))
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp ha with h|h
    · exact (left _ h).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    rw [map_sub,hx,(right _ hb).1,Int.cast_add,add_sub_cancel_right]
  have enough : 0 < (X ∩ Z).card := by
    have := card_union_add_card_inter X Z
    omega
  have get (z : G) (hz : z ∈ X ∩ Z) :
      ∃ U ∈ reps (S ∪ T) f (x,u+v), ∑ i ∈ U ∩ S, f i = (z,u) := by
    obtain ⟨hz,hZ⟩ := mem_inter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hZ
    have h := disjoint_sum dis (left _ hz).2 (right _ ha).2
    rw [show (x-a,u)+(a,v) = (x,u+v) by simp] at h
    exact h
  obtain ⟨z,hz⟩ := card_pos.mp enough
  obtain ⟨U,hU,_⟩ := get z hz
  exact card_pos.mpr ⟨_,hU⟩

theorem third_row (dis : Disjoint S T) (sep : Disjoint R (S ∪ T))
    (left : Attained p S f u X) (right : Attained p T f v Y)
    (extra : Attained p R f t V)
    (many : Nat.card p.ker+1 ≤ X.card+Y.card)
    (two : 2 ≤ V.card) :
    Covers p (R ∪ (S ∪ T)) f (t+(u+v)) (t+(u+v)) := by
  intro j lo hi x hx
  have h : j = t+(u+v) := le_antisymm hi lo
  subst j
  have get (z : G) (hz : z ∈ V) :
      ∃ U ∈ reps (R ∪ (S ∪ T)) f (x,t+(u+v)), ∑ i ∈ U ∩ R, f i = (z,t) := by
    have e : p (x-z) = ((u+v : ℤ) : ZMod q) := by
      rw [map_sub,hx,(extra _ hz).1,Int.cast_add t,add_sub_cancel_left]
    have done := disjoint_sum sep (extra _ hz).2 (single_sum dis left right many (x-z) e)
    rw [show (z,t)+(x-z,u+v) = (x,t+(u+v)) by simp] at done
    exact done
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
  obtain ⟨U,hU,e⟩ := get _ ha
  obtain ⟨V,hV,d⟩ := get _ hb
  refine one_lt_card.mpr ⟨U,hU,V,hV,?_⟩
  rintro rfl
  exact ne (congrArg Prod.fst (e.symm.trans d))

omit [Fintype G] in
theorem attained_row (box : Strip p A E f h L) (part : S ⊆ A)
    (row : ∀ i ∈ S, (f i).2 = u) :
    ∃ X, Attained p S f u X ∧ X.card = S.card := by
  refine ⟨S.image (fun i => (f i).1),?_,card_image_of_injOn
    (fun _ hi _ hj e => box.inj (part hi) (part hj) e)⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨by rw [← row i hi]; exact box.diagram i (part hi),card_pos.mpr ⟨{i},mem_reps.mpr ?_⟩⟩
  exact ⟨singleton_subset_iff.mpr hi,by rw [sum_singleton,← row i hi]⟩

#print axioms single_sum
#print axioms third_row
#print axioms attained_row

end Arxiv.«2612.03591».Threshold
