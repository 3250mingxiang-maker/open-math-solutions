/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RowRange
public import VariableWidth

/-!
# Combining two rows with freely varying counts
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u v t : ℤ}

/-- At every shift determined by X there are at least g distinct sums. -/
structure Moving (p : G →+ ZMod q) (S X : Finset G) (f : G → G × ℤ) (u : ℤ) (g : ℕ) :
    Prop where
  sub : X ⊆ S
  cost : weight S f = 2*u+weight X f
  many : ∀ R ⊆ X, ∃ V, Attained p S f (u+weight R f) V ∧ g ≤ V.card

theorem fixed_moving (hit : Attained p S f u X) (cost : weight S f = 2*u) :
    Moving p S ∅ f u X.card := by
  refine ⟨empty_subset _,by simpa [weight] using cost,?_⟩
  intro R h
  have eq : R = ∅ := eq_empty_of_forall_notMem (fun _ h' => notMem_empty _ (h h'))
  subst R
  have zero : weight (∅ : Finset G) f = 0 := by simp [weight]
  rw [zero,add_zero]
  exact ⟨_,hit,le_rfl⟩

theorem row_moving (box : Strip p A E f h L) (sub : S ⊆ A)
    (row : ∀ i ∈ S, (f i).2 = v) (many : 2 ≤ S.card) :
    ∃ X, Moving p S X f v (S.card-1) ∧ S.card = X.card+2 := by
  obtain ⟨X,inside,ct⟩ := exists_subset_card_eq (show S.card-2 ≤ S.card by omega)
  refine ⟨X,⟨inside,?_,?_⟩,by omega⟩
  · rw [uniform_weight row,uniform_weight (fun i hi => row i (inside hi)),
      show S.card = X.card+2 by omega]
    push_cast
    ring
  intro R hR
  have room := card_le_card hR
  have h := row_attained box sub row (k := R.card+1) (by omega) (by omega)
  rw [uniform_weight (fun i hi => row i (inside (hR hi)))]
  rw [show v+R.card*v = ((R.card+1 : ℕ) : ℤ)*v by push_cast; ring]
  exact h

theorem moving_join [Fintype G] (left : Moving p S X f u n)
    (right : Moving p T Y f v m) (dis : Disjoint S T) (many : Nat.card p.ker+2 ≤ n+m) :
    FreeShift p (S ∪ T) (X ∪ Y) f (u+v) (u+v) := by
  have apart := Disjoint.mono left.sub right.sub dis
  constructor
  · rw [weight_union f dis,weight_union f apart,left.cost,right.cost]
    omega
  intro R hR w lo hi x hx
  have part : R = R ∩ X ∪ R ∩ Y := by rw [← inter_union_distrib_left,inter_eq_left.mpr hR]
  have eq : weight R f = weight (R ∩ X) f + weight (R ∩ Y) f := by
    conv_lhs => rw [part]
    exact weight_union f (Disjoint.mono inter_subset_right inter_subset_right apart)
  obtain ⟨U,hit,size⟩ := left.many (R ∩ X) inter_subset_right
  obtain ⟨V,hit',size'⟩ := right.many (R ∩ Y) inter_subset_right
  have same : w = u + weight (R ∩ X) f + (v + weight (R ∩ Y) f) := by omega
  subst w
  exact add_fibres dis hit hit' (by omega) x hx

#print axioms fixed_moving
#print axioms row_moving
#print axioms moving_join

end Arxiv.«2612.03591».Threshold
