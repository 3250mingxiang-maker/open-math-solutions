/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import signed_shifts

/-!
# Kourovka 20.12. Combining shift conditions for conjugates of individual directions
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


/-- It suffices to handle a finite set of conjugates of one element at a time. -/
theorem shifts_of_orbits (h : ∀ d ∈ H, ∀ W : Finset G, (∀ w ∈ W, w ∈ H) →
    ∃ Z : Finset G, Z.Nonempty ∧ (∀ z ∈ Z, z ∈ H) ∧ SignedShifts Z (conjList W {d})) :
    SupportsShifts H := by
  intro D
  induction D using Finset.induction_on with
  | empty => exact fun _ => ⟨{1},by simp,by simp,by simp [SignedShifts]⟩
  | @insert d D _ ih =>
    intro sub
    obtain ⟨W,ne,sw,right⟩ := ih (fun x hx => sub x (mem_insert_of_mem hx))
    obtain ⟨Z,nz,sz,left⟩ := h d (sub d (mem_insert_self _ _)) W sw
    refine ⟨Z*W,nz.mul ne,?_,by simpa using left.product right⟩
    intro u hu
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_mul.mp hu
    exact H.mul_mem (sz _ hz) (sw _ hw)

theorem AbelianInside.shifts (h : AbelianInside H) : SupportsShifts H := by
  apply shifts_of_orbits
  intro d hd W sub
  refine ⟨{1,d},by simp,by simp [hd],?_⟩
  intro z hz a ha
  obtain ⟨⟨w,b⟩,m,rfl⟩ := mem_image.mp ha
  obtain ⟨hw,hb⟩ := mem_product.mp m
  change b ∈ ({d} : Finset G) at hb
  rw [mem_singleton] at hb
  subst b
  have e : w*d*w⁻¹ = d := by rw [h w (sub w hw) d hd,mul_inv_cancel_right]
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · left
    simp [e]
  right
  simp [e]

theorem shifts_of_cover (h : ∀ d ∈ H, ∃ J : Subgroup G, J ≤ H ∧
    (∀ w ∈ H, w*d*w⁻¹ ∈ J) ∧ SupportsShifts J) : SupportsShifts H := by
  apply shifts_of_orbits
  intro d hd W sw
  obtain ⟨J,le,sub,sh⟩ := h d hd
  have m : ∀ x ∈ conjList W {d}, x ∈ J := by
    intro x hx
    obtain ⟨⟨w,b⟩,p,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,hb⟩ := mem_product.mp p
    change b ∈ ({d} : Finset G) at hb
    rw [mem_singleton] at hb
    subst b
    exact sub w (sw w hw)
  obtain ⟨Z,nz,sz,move⟩ := sh _ m
  exact ⟨Z,nz,fun z hz => le (sz z hz),move⟩

#print axioms shifts_of_orbits
#print axioms AbelianInside.shifts
#print axioms shifts_of_cover

end Kourovka.«20.12»
