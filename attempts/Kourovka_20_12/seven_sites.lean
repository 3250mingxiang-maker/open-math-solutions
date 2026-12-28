/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import shift_cost

/-!
# Kourovka 20.12. Seven cosets suffice for all mixed contacts, including projected ones
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem Aligned.segment_bound (d : Aligned x y u v C) :
    ∃ K : Finset G, RightSegment K (mixedInputs x y u C) v ∧
      #(mixedInputs x y u C) ≤ #K + 7 := by
  obtain ⟨P,n,h⟩ := d.segment
  have ne : v ≠ 1 := by
    intro e
    exact d.rev.ne (by rw [e,mul_one])
  refine ⟨P,⟨ne,?_,?_⟩,n⟩
  · intro i hi
    simpa using h i hi 1 (by simp)
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_band.mp ht
  exact h a ha v (by simp)

theorem Aligned.seven (d : Aligned x y u v C) {J : Subgroup G} (hv : v ∈ J) :
    #(sites J (mixedInputs x y u C)⁻¹) ≤ 7 := by
  obtain ⟨K,k,n⟩ := d.segment_bound
  have b := k.sites d.mixed.up hv
  omega

open scoped Classical in
/-- The whole intersection of the projected products has at most seven
positions, even when distinct products acquire the same position. -/
theorem Aligned.cosets (d : Aligned x y u v C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    {J : Subgroup G} (hv : v ∈ J) (amen : LeftFoelner J) :
    let T := mixedInputs x y u C;
    #(sites J (({1,x⁻¹} : Finset G)*T)⁻¹ ∩ sites J (({u,u*y⁻¹} : Finset G)*T)⁻¹) ≤ 7 := by
  classical
  dsimp only
  rw [mul_inv_rev,mul_inv_rev]
  exact (pr.coset_contacts (MixedRows.parts x y u) d.mixed.disjoint
    (show RightCosets J (position J) from fun _ _ => position_eq) amen _).trans (d.seven hv)

theorem Aligned.contact_sites (d : Aligned x y u v C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    {J : Subgroup G} (hv : v ∈ J) (amen : LeftFoelner J) :
    #(sites J (mixedContacts x y u C)⁻¹) ≤ 7 :=
  (d.mixed.inputs.sites_le pr (MixedRows.parts x y u) d.mixed.disjoint amen).trans (d.seven hv)

theorem Aligned.product (d : Aligned x y u v C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) (ne : V.Nonempty) :
    #(mixedContacts x y u C * V) < 7 * #V + 4 * (#V - #(returns v V)) := by
  obtain ⟨K,k,n⟩ := d.segment_bound
  have le := k.cost d.mixed.up (d.mixed.ten d.size pr).2 n V
  have r := returns_le v V
  have l := d.mixed.inputs.amplify pr (MixedRows.parts x y u) d.mixed.disjoint
    (d.mixed.last.mono d.mixed.anchors) ne
  omega

theorem Aligned.shift (d : Aligned x y u v C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (hit : D ⊆ mixedContacts x y u C) :
    2*#D ≤ #(D ∩ band D v) + 17 := by
  have a := d.mixed.inputs.subset hit
  have c := a.overlap (a.shift v) pr (MixedRows.parts x y u) d.mixed.disjoint
    (d.mixed.last.mono d.mixed.anchors)
  rw [card_band,card_band] at c
  obtain ⟨K,k,n⟩ := d.segment_bound
  have b := k.inter
  have h := (d.mixed.ten d.size pr).2
  omega

#print axioms Aligned.segment_bound
#print axioms Aligned.seven
#print axioms Aligned.cosets
#print axioms Aligned.contact_sites
#print axioms Aligned.product
#print axioms Aligned.shift

end Kourovka.«20.12»
