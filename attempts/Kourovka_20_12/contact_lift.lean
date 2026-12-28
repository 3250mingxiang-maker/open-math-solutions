/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import contact_union

/-!
# Kourovka 20.12. Lifting simultaneous coset contacts with a single set of corrections
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {Ω : Type*} [DecidableEq Ω] {π : G → Ω} {J : Subgroup G}

/-- Take representatives for the input cosets. -/
theorem contact_reps (π : G → Ω) (V : Finset G) :
    ∃ H ⊆ V, #H ≤ #(V.image π) ∧ V.image π ⊆ H.image π := by
  obtain ⟨f,hf⟩ := choose_reps π V
  refine ⟨(V.image π).image f,?_,card_image_le,?_⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact (hf t ht).1
  intro t ht
  exact mem_image.mpr ⟨f t,mem_image_of_mem _ ht,(hf t ht).2⟩

theorem RightCosets.inputs (f : RightCosets J π) (h : V.image π ⊆ S.image π)
    (L : Finset G) : (V*L⁻¹).image π ⊆ (S*L⁻¹).image π := by
  intro p hp
  obtain ⟨_,hz,rfl⟩ := mem_image.mp hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  obtain ⟨c,hc,e⟩ := mem_image.mp (h (mem_image_of_mem π ha))
  exact mem_image.mpr ⟨_,mul_mem_mul hc hb,(f _ _).mpr
    (by rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right];exact (f _ _).mp e)⟩

theorem RightCosets.contact_lift [DecidablePred (· ∈ J)]
    (f : RightCosets J π) (d : D ⊆ P) (q : Q ⊆ P) (e : D.image π ⊆ Q.image π)
    (Y : Finset G) : Y*D ⊆ Y*corrections J P*Q := by
  intro w hw
  obtain ⟨y,hy,v,hv,rfl⟩ := mem_mul.mp hw
  obtain ⟨t,ht,et⟩ := mem_image.mp (e (mem_image_of_mem π hv))
  have k : v*t⁻¹ ∈ corrections J P :=
    mem_filter.mpr ⟨mul_mem_mul (d hv) (inv_mem_inv (q ht)),(f _ _).mp et.symm⟩
  exact mem_mul.mpr ⟨_,mul_mem_mul hy k,t,ht,by group⟩

theorem RightCosets.common [DecidablePred (· ∈ J)] (f : RightCosets J π)
    (l : D.image π ⊆ (S*L⁻¹).image π) (r : D.image π ⊆ (S*R⁻¹).image π)
    (Y : Finset G) :
    CommonOutputs L R ((Y*corrections J (D ∪ (S*L⁻¹ ∪ S*R⁻¹))*S)⁻¹) ((Y*D)⁻¹) := by
  let P := D ∪ (S*L⁻¹ ∪ S*R⁻¹)
  have one (K : Finset G) (k : S*K⁻¹ ⊆ P) (h : D.image π ⊆ (S*K⁻¹).image π) :
      (Y*D)⁻¹ ⊆ K*(Y*corrections J P*S)⁻¹ := by
    have e := f.contact_lift (subset_union_left : D ⊆ P) k h Y
    rw [← mul_assoc] at e
    have m : (Y*D)⁻¹ ⊆ (Y*corrections J P*S*K⁻¹)⁻¹ := by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_inv.mp ht
      exact inv_mem_inv (e ha)
    rwa [mul_inv_rev _ K⁻¹,inv_inv] at m
  exact ⟨one L (Subset.trans subset_union_left subset_union_right) l,
    one R (Subset.trans subset_union_right subset_union_right) r⟩

#print axioms contact_reps
#print axioms RightCosets.inputs
#print axioms RightCosets.contact_lift
#print axioms RightCosets.common

end Kourovka.«20.12»
