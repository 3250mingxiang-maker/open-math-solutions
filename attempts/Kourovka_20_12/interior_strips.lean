/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import interior_charge

/-!
# Kourovka 20.12. Three cyclic cosets in a single interior coset
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

variable {J : Subgroup G}

omit [DecidableEq G] in
theorem Beyond.separated_axes (h : Beyond u x) (e : a ∈ Subgroup.zpowers u)
    (g : a ∈ Subgroup.zpowers x) : a = 1 := by
  by_contra ne
  exact h (cyclic_transport e e ne (cyclic_commute (Subgroup.mem_zpowers x) g).eq)

omit [DecidableEq G] in
theorem Beyond.injective_on_slice (h : Beyond u x) (single : #(sites (Subgroup.zpowers u) S) ≤ 1) :
    Set.InjOn (position (Subgroup.zpowers x)) S := by
  intro a ha b hb eq
  have same := card_le_one.mp single _ (at_site _ ha) _ (at_site _ hb)
  exact mul_inv_eq_one.mp (h.separated_axes (position_eq.mp same) (position_eq.mp eq))

/-- In one coset of the translation subgroup, three points cover
all the row cosets occupied by a set supported on at most three. -/
theorem Beyond.full_slice (h : Beyond u x) (single : #(sites (Subgroup.zpowers u) S) ≤ 1)
    (few : #(sites (Subgroup.zpowers x) P) ≤ 3) (hit : 3 ≤ #(S ∩ P)) :
    sites (Subgroup.zpowers x) P ⊆ sites (Subgroup.zpowers x) S := by
  classical
  have eq : sites (Subgroup.zpowers x) (S ∩ P) = sites (Subgroup.zpowers x) P := by
    apply eq_of_subset_of_card_le (sites_mono _ inter_subset_right)
    have inj : Set.InjOn (position (Subgroup.zpowers x)) (S ∩ P : Finset G) :=
      (h.injective_on_slice single).mono (fun _ ha => (mem_inter.mp ha).1)
    exact (few.trans hit).trans (card_image_iff.mpr inj).ge
  exact eq ▸ sites_mono _ (inter_subset_left : S ∩ P ⊆ S)

/-- The intersections with the single coset cannot be disjoint when
the two full sets have a common point. -/
theorem Beyond.slice_intersection (h : Beyond u x) (single : #(sites (Subgroup.zpowers u) S) ≤ 1)
    (l : #(sites (Subgroup.zpowers x) P) ≤ 3) (r : #(sites (Subgroup.zpowers x) Q) ≤ 3)
    (lp : 3 ≤ #(S ∩ P)) (rq : 3 ≤ #(S ∩ Q)) (cross : (P ∩ Q).Nonempty) :
    (S ∩ (P ∩ Q)).Nonempty := by
  have one (T : Finset G) (few : #(sites (Subgroup.zpowers x) T) ≤ 3) (hit : 3 ≤ #(S ∩ T)) :
      sites (Subgroup.zpowers x) T ⊆ sites (Subgroup.zpowers x) (S ∩ T) := by
    apply h.full_slice ((card_le_card (sites_mono _ inter_subset_left)).trans single) few
    rwa [inter_assoc,inter_self]
  obtain ⟨c,hc⟩ := cross
  obtain ⟨cp,cq⟩ := mem_inter.mp hc
  obtain ⟨a,ha,e⟩ := mem_sites.mp (one _ l lp (at_site _ cp))
  obtain ⟨b,hb,k⟩ := mem_sites.mp (one _ r rq (at_site _ cq))
  have v := h.injective_on_slice single (mem_inter.mp ha).1 (mem_inter.mp hb).1 (e.trans k.symm)
  subst b
  exact ⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,
    mem_inter.mpr ⟨(mem_inter.mp ha).2,(mem_inter.mp hb).2⟩⟩⟩

#print axioms Beyond.separated_axes
#print axioms Beyond.injective_on_slice
#print axioms Beyond.full_slice
#print axioms Beyond.slice_intersection

end Kourovka.«20.12»
