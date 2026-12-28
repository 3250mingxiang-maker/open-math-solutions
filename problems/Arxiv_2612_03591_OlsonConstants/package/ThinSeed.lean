/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TrimFibre

/-!
# An interval from coincident pair sums in a strip of thickness one
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

omit [Fintype G] [DecidableEq G] in
theorem same_first (size : Nat.card p.ker = 1) {x y : G} (eq : p x = p y) :
    x = y := by
  let _ : Subsingleton p.ker := (Nat.card_eq_one_iff_unique.mp size).1
  have hk : x-y ∈ p.ker := by change p (x-y) = 0; rw [map_sub,eq,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (Subsingleton.elim (⟨x-y,hk⟩ : p.ker) 0))

omit [Fintype G] in
theorem thin_seed (box : Strip p A E f h L) (sub : D ⊆ E) (thin : h = 1)
    (many : 2*L-1 < D.card.choose 2) :
    Prepared p D f 1 (2*L) (2*L) := by
  let I := Icc 2 (2*(L : ℤ))
  have card : I.card = 2*L-1 := by simp [I]; omega
  have hit (S : Finset G) (hs : S ∈ D.powersetCard 2) :
      weight S f ∈ I := by
    obtain ⟨part,sz⟩ := mem_powersetCard.mp hs
    have bounds := weight_of_range S f 1 L
      (fun i hi => ⟨box.tall _ (sub (part hi)),box.hi _ (box.part (sub (part hi)))⟩)
    rw [sz] at bounds
    exact mem_Icc.mpr (by simpa using bounds)
  obtain ⟨S,hs,T,ht,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show I.card < (D.powersetCard 2).card by rw [card,card_powersetCard]; exact many)
    (f := fun S => weight S f) (fun _ => hit _)
  have sd := (mem_powersetCard.mp hs).1
  have td := (mem_powersetCard.mp ht).1
  have high := (mem_Icc.mp (hit _ hs)).2
  have nn : ∀ i ∈ D, 0 ≤ (f i).2 := fun _ hi => box.nn _ (box.part (sub hi))
  have room := union_weight sd td nn
  change weight S f = weight T f at eq
  refine ⟨S ∪ T,union_subset sd td,weight S f,weight S f,?_,by omega,high,by omega⟩
  intro y lo hi x hx
  have choice (U : Finset G) (part : U ⊆ D) (size : weight U f = y) :
      ∑ i ∈ U, f i = (x,y) := by
    refine Prod.ext (same_first (box.size.symm.trans thin) ?_) size
    rw [hx,compatible_sum (p := p) (f := f) (A := U)
      (fun i hu => box.diagram i (box.part (sub (part hu))))]
    exact congrArg (fun z : ℤ => (z : ZMod q)) size
  exact one_lt_card.mpr ⟨S,mem_reps.mpr ⟨subset_union_left,choice S sd (by omega)⟩,
    T,mem_reps.mpr ⟨subset_union_right,choice T td (by omega)⟩,ne⟩

#print axioms same_first
#print axioms thin_seed

end Arxiv.«2612.03591».Threshold
