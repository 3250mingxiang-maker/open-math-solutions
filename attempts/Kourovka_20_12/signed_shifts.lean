/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import peak_absorption

/-!
# Kourovka 20.12. Finite right shifts of either sign and a local extreme point
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}


/-- Every point of Z can move in each listed direction, using at least
one of the two signs. -/
def SignedShifts (Z D : Finset G) : Prop :=
  ∀ z ∈ Z, ∀ d ∈ D, z*d ∈ Z ∨ z*d⁻¹ ∈ Z

def SupportsShifts (H : Subgroup G) : Prop :=
  ∀ D : Finset G, (∀ d ∈ D, d ∈ H) →
    ∃ Z : Finset G, Z.Nonempty ∧ (∀ z ∈ Z, z ∈ H) ∧ SignedShifts Z D

/-- The relevant directions for a fixed set form a finite set. -/
noncomputable def peakDirections (P : Finset G) (H : Subgroup G) : Finset G := by
  classical
  exact (P*P⁻¹).filter (· ∈ H)

theorem peakDirections_sub (m : d ∈ peakDirections P H) : d ∈ H := by
  classical
  exact (mem_filter.mp m).2

theorem peakDirections_mem (sub : d ∈ H) (hp : p ∈ P) (up : d*p ∈ P) :
    d ∈ peakDirections P H := by
  classical
  exact mem_filter.mpr ⟨mem_mul.mpr ⟨d*p,up,p⁻¹,by simpa using hp,
    mul_inv_cancel_right _ _⟩,sub⟩

theorem shift_forces_gap (sh : SignedShifts Z (peakDirections P H)) (hz : z ∈ Z)
    (hp : p ∈ P) (only : UniqueMul Z P z p) : LocalPeak H P p := by
  intro d hd ne
  by_contra miss
  unfold Gap at miss
  push Not at miss
  rcases sh z hz d (peakDirections_mem hd hp miss.1) with up|dn
  · have e := (only up miss.2 (by group)).1
    exact ne (mul_left_cancel (e.trans (mul_one _).symm))
  have e := (only dn miss.1 (by group)).1
  exact ne (inv_eq_one.mp (mul_left_cancel (e.trans (mul_one _).symm)))

theorem SupportsShifts.peak (sh : SupportsShifts H)
    (h2 : HasUniqueNProd 2 G) (ne : P.Nonempty) : ∃ p ∈ P, LocalPeak H P p := by
  obtain ⟨Z,hz,_,move⟩ := sh (peakDirections P H) (fun _ m => peakDirections_sub m)
  obtain ⟨z,mz,p,mp,only⟩ := (two_iff.mp h2).uniqueMul_of_nonempty hz ne
  exact ⟨p,mp,shift_forces_gap move mz mp only⟩

/-- A direction at a suffix w corresponds to its conjugate just before w. -/
def conjList (W D : Finset G) : Finset G :=
  (W ×ˢ D).image (fun e => e.1 * e.2 * e.1⁻¹)

theorem mem_conjList (hw : w ∈ W) (hd : d ∈ D) : w*d*w⁻¹ ∈ conjList W D :=
  mem_image.mpr ⟨(w,d),mem_product.mpr ⟨hw,hd⟩,rfl⟩

theorem conjList_inside (sw : ∀ w ∈ W, w ∈ H) (sd : ∀ d ∈ D, d ∈ H) :
    ∀ x ∈ conjList W D, x ∈ H := by
  intro x hx
  obtain ⟨⟨w,d⟩,m,rfl⟩ := mem_image.mp hx
  obtain ⟨hw,hd⟩ := mem_product.mp m
  exact H.mul_mem (H.mul_mem (sw w hw) (sd d hd)) (H.inv_mem (sw w hw))

theorem SignedShifts.product (left : SignedShifts Z (conjList W D))
    (right : SignedShifts W E) : SignedShifts (Z*W) (D ∪ E) := by
  intro x hx d hd
  obtain ⟨z,hz,w,hw,rfl⟩ := mem_mul.mp hx
  rcases mem_union.mp hd with hd|hd
  · rcases left z hz _ (mem_conjList hw hd) with h|h
    · exact Or.inl (mem_mul.mpr ⟨_,h,w,hw,by group⟩)
    exact Or.inr (mem_mul.mpr ⟨_,h,w,hw,by group⟩)
  rw [mul_assoc,mul_assoc]
  exact (right w hw d hd).imp (mul_mem_mul hz) (mul_mem_mul hz)

#print axioms peakDirections_sub
#print axioms peakDirections_mem
#print axioms shift_forces_gap
#print axioms SupportsShifts.peak
#print axioms mem_conjList
#print axioms conjList_inside
#print axioms SignedShifts.product

end Kourovka.«20.12»
