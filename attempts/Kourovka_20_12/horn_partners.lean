/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_protection

/-!
# Kourovka 20.12. At least two protected columns on each level
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem TwoLayers.protect_left (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({1,u} : Finset G))
    (one : UniqueMul (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) C i c) :
    ProtectedAt x y u C i (i*c) {c} := by
  intro j hj a ha b hb q hq e
  obtain ⟨l,r⟩ := one (mul_mem_mul (full_row hj ha) hb) hq e
  refine ⟨?_,mem_singleton.mpr r⟩
  have g : a*b ∈ fiveGrid x y := by rw [← five_grid];exact mul_mem_mul ha hb
  exact (d.grid_inj size hj hi g (by simp [fiveGrid] : (1:G) ∈ _)
    (by rw [← mul_assoc,l,mul_one])).1

theorem TwoLayers.not_start (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({1,u} : Finset G)) (hl : l = 1 ∨ l = x) (hc : y⁻¹*l*c ∈ C)
    (one : UniqueMul (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) C i c) : False := by
  have off : l⁻¹*y ∈ fourOuter x y := by
    rcases hl with h|h <;> simp [h,fourOuter]
  obtain ⟨mem,out⟩ := mem_sdiff.mp (d.off_marks size hi off)
  have e : i*(l⁻¹*y)*(y⁻¹*l*c) = i*c := by group
  exact out ((one mem hc e).1.symm ▸ hi)

omit [Group G] [DecidableEq G] in
theorem two_of_three {P : G → Prop} (h : ∃ i, ∃ j, i ≠ j ∧ P i ∧ P j)
    (limit : ∀ i, P i → i = a ∨ i = b ∨ i = c) :
    (P a ∨ P b) ∧ (P a ∨ P c) ∧ (P b ∨ P c) := by
  obtain ⟨i,j,ne,hi,hj⟩ := h
  rcases limit i hi with h|h|h <;> rcases limit j hj with g|g|g <;>
    subst i <;> subst j <;> first | contradiction | tauto

theorem TwoLayers.heads (d : TwoLayers x y u C) (size : #C ≤ 5) (hl : l = 1 ∨ l = x)
    (shape : C = {1,y⁻¹*1,v,y⁻¹*l*v,w}) (hi : i ∈ ({1,u} : Finset G)) :
    let P := fun c => ProtectedAt x y u C i (i*c) {c}
    (P (y⁻¹*1) ∨ P (y⁻¹*l*v)) ∧ (P (y⁻¹*1) ∨ P w) ∧ (P (y⁻¹*l*v) ∨ P w) := by
  let H := fun c => c ∈ C ∧ UniqueMul (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) C i c
  obtain ⟨p,hp,q,hq,ne,j,k⟩ := (d.level_multiple size hi).partners d.up d.bad
    d.full d.size d.last size
  have atMost (c) (hc : H c) : c = y⁻¹*1 ∨ c = y⁻¹*l*v ∨ c = w := by
    obtain ⟨mem,one⟩ := hc
    rw [shape] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with h|h|h|h|h
    · subst c
      exact False.elim (d.not_start size hi (.inl rfl) (by simp [shape]) one)
    · exact .inl h
    · subst c
      exact False.elim (d.not_start size hi hl (by simp [shape]) one)
    · exact .inr (.inl h)
    exact .inr (.inr h)
  have all := two_of_three (P := H) ⟨p,q,ne,⟨hp,j⟩,⟨hq,k⟩⟩ atMost
  have go {a b} (e : H a ∨ H b) :
      ProtectedAt x y u C i (i*a) {a} ∨ ProtectedAt x y u C i (i*b) {b} :=
    e.imp (fun g => d.protect_left size hi g.2) (fun g => d.protect_left size hi g.2)
  exact ⟨go all.1,go all.2.1,go all.2.2⟩

#print axioms TwoLayers.protect_left
#print axioms TwoLayers.not_start
#print axioms two_of_three
#print axioms TwoLayers.heads

end Kourovka.«20.12»
