/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import StartingFibre
public import InternalSums

/-!
# Double representation from attainable sums in two fibres
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u v t : ℤ}

theorem disjoint_sum {x y : G × ℤ} (dis : Disjoint S T)
    (hx : 1 ≤ (reps S f x).card) (hy : 1 ≤ (reps T f y).card) :
    ∃ U ∈ reps (S ∪ T) f (x+y), ∑ i ∈ U ∩ S, f i = x := by
  obtain ⟨R,hR⟩ := card_pos.mp hx
  obtain ⟨D,hD⟩ := card_pos.mp hy
  obtain ⟨sr,er⟩ := mem_reps.mp hR
  obtain ⟨sd,ed⟩ := mem_reps.mp hD
  refine ⟨R ∪ D,mem_reps.mpr ⟨union_subset_union sr sd,?_⟩,?_⟩
  · rw [sum_union (Disjoint.mono sr sd dis),er,ed]
  have same : (R ∪ D) ∩ S = R := by
    ext i
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hd => disjoint_left.mp dis h.2 (sd hd)),
      fun hr => ⟨Or.inl hr,sr hr⟩⟩
  rwa [same]

theorem add_fibres [Fintype G] (dis : Disjoint S T)
    (left : Attained p S f u X) (right : Attained p T f v Y)
    (many : Nat.card p.ker+2 ≤ X.card+Y.card) (x : G) (hx : p x = ((u+v : ℤ) : ZMod q)) :
    2 ≤ (reps (S ∪ T) f (x,u+v)).card := by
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
  have enough : 1 < (X ∩ Z).card := by
    have := card_union_add_card_inter X Z
    omega
  have get (z : G) (hz : z ∈ X ∩ Z) :
      ∃ U ∈ reps (S ∪ T) f (x,u+v), ∑ i ∈ U ∩ S, f i = (z,u) := by
    obtain ⟨hz,hZ⟩ := mem_inter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hZ
    have h := disjoint_sum dis (left _ hz).2 (right _ ha).2
    rw [show (x-a,u)+(a,v) = (x,u+v) by simp] at h
    exact h
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp enough
  obtain ⟨U,hU,e⟩ := get a ha
  obtain ⟨V,hV,d⟩ := get b hb
  apply one_lt_card.mpr
  refine ⟨U,hU,V,hV,?_⟩
  rintro rfl
  exact ne (congrArg Prod.fst (e.symm.trans d))

#print axioms disjoint_sum
#print axioms add_fibres

end Arxiv.«2612.03591».Threshold
