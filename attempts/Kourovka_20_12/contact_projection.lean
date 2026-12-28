/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import contact_lift

/-!
# Kourovka 20.12. The contact inequality survives projection to amenable cosets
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

theorem CommonOutputs.le (d : CommonOutputs L R T D) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) : #D ≤ #T := by
  rcases T.eq_empty_or_nonempty with rfl|h
  · simpa using card_le_card d.left
  exact (d.bound pr eq sep h).le

theorem PrivateBlock.projected (pr : PrivateBlock A L R) (eq : A = L ∪ R)
    (sep : Disjoint L R) (f : RightCosets J π) (amen : LeftFoelner J)
    (l : D.image π ⊆ (V*L⁻¹).image π) (r : D.image π ⊆ (V*R⁻¹).image π) :
    #(D.image π) ≤ #(V.image π) := by
  classical
  obtain ⟨S,_,small,h⟩ := contact_reps π V
  let P := D ∪ (S*L⁻¹ ∪ S*R⁻¹)
  let K := corrections J P
  have into : ∀ a ∈ K, a ∈ J := fun _ ha => (mem_filter.mp ha).2
  obtain ⟨Y,_,sub,bound⟩ := right_sample amen into #(V.image π)
  have m := f.common (l.trans (f.inputs h L)) (r.trans (f.inputs h R)) Y
  have c := m.le pr eq sep
  rw [card_inv,card_inv] at c
  by_contra! gt
  apply bound.not_ge
  calc
    (#(V.image π)+1)*#Y ≤ #(D.image π) * #Y := Nat.mul_le_mul_right _ gt
    _ = #Y * #(D.image π) := mul_comm _ _
    _ ≤ #(Y*D) := f.lower sub D
    _ ≤ #(Y*K*S) := c
    _ ≤ #(Y*K)*#S := card_mul_le
    _ ≤ #(Y*K)*#(V.image π) := Nat.mul_le_mul_left _ small
    _ = #(V.image π)*#(Y*K) := mul_comm _ _

/-- All overlaps in the coset action count, including contacts which
only occur after projection. -/
theorem PrivateBlock.coset_contacts (pr : PrivateBlock A L R) (eq : A = L ∪ R)
    (sep : Disjoint L R) (f : RightCosets J π) (amen : LeftFoelner J) (V : Finset G) :
    #((V*L⁻¹).image π ∩ (V*R⁻¹).image π) ≤ #(V.image π) := by
  let K := (V*L⁻¹).image π ∩ (V*R⁻¹).image π
  obtain ⟨g,hg⟩ := choose_reps π (V*L⁻¹)
  have e : (K.image g).image π = K := by
    ext t
    constructor
    · intro ht
      obtain ⟨_,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      rwa [(hg a (mem_inter.mp ha).1).2]
    intro ht
    exact mem_image.mpr ⟨_,mem_image_of_mem g ht,(hg t (mem_inter.mp ht).1).2⟩
  have m := pr.projected (D := K.image g) (V := V) eq sep f amen
    (by rw [e];exact inter_subset_left) (by rw [e];exact inter_subset_right)
  rwa [e] at m

theorem CommonOutputs.sites_le (d : CommonOutputs L R T D) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) (amen : LeftFoelner J) :
    #(sites J D⁻¹) ≤ #(sites J T⁻¹) := by
  classical
  have f : RightCosets J (position J) := fun _ _ => position_eq
  apply pr.projected eq sep f amen
  · rw [← mul_inv_rev];exact image_subset_image (by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_inv.mp ha
      exact inv_mem_inv (d.left ht))
  rw [← mul_inv_rev];exact image_subset_image (by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp ha
    exact inv_mem_inv (d.right ht))

#print axioms CommonOutputs.le
#print axioms PrivateBlock.projected
#print axioms PrivateBlock.coset_contacts
#print axioms CommonOutputs.sites_le

end Kourovka.«20.12»
