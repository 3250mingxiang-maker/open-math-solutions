/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import color_cover

/-!
# Kourovka 20.12. The opposite color is forced at both endpoints of the second pair
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f g : G → ℕ}

def ForkColor (x y u : G) (C : Finset G) (f g : G → ℕ) :=
  ContactPartition {1,x⁻¹} {u,u*y⁻¹} (mixedInputs x y u C) (mixedContacts x y u C) 2 f g

theorem Fork.colors (h : Fork x y u v C) (high : 18 ≤ #(fiveGrid y x * C)) :
    ∃ f g, ForkColor x y u C f g := by
  obtain ⟨f,g,c⟩ := h.base.mixed.inputs.partition h.base.privateBlock
    (MixedRows.parts x y u) h.base.mixed.disjoint
  rw [(h.base.exact_inputs high).1,(h.base.extended high).2.2.2.1] at c
  exact ⟨f,g,c⟩

theorem Fork.force_left (h : Fork x y u v C) (wide : #(fiveGrid x y * C) = 17)
    (high : 18 ≤ #(fiveGrid y x * C)) (c : ForkColor x y u C f g)
    (small : #((mixedInputs x y u C).filter fun s => f s = f 1) ≤ 5) : f v ≠ f 1 := by
  intro same
  let U := ({1,x,y} : Finset G)*C
  let T := mixedInputs x y u C
  let Q := T.filter fun s => f s = f 1
  let L : Finset G := {1,x⁻¹}
  have d := h.base.mixed
  have p : f 1 < 2 := ContactPartition.onInput c 1 (d.anchors h.pat.members.1)
  have l : #L = 2 := card_pair (inv_ne_one.mpr d.grid.xne).symm
  have spill : ∀ a ∈ L, ∀ t ∈ U, t ∉ T ∨ UniqueMul {1,x⁻¹,u,u*y⁻¹} U a t →
      a*t ∈ L*Q ∨ a*t ∈ ({x*v} : Finset G) := by
    intro a ha t ht k
    by_cases ht' : t ∈ T
    · have ar : a ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) := by
        rw [MixedRows.parts];exact mem_union_left _ ha
      have r := h.cut high ht' ⟨ar,ht,k.resolve_left (not_not.mpr ht')⟩
      exfalso
      apply disjoint_left.mp d.disjoint ha
      rcases r with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> simp
    have e : t = x*v := by
      by_contra ne
      exact ht' (by unfold T;rw [h.inputs high];exact mem_sdiff.mpr ⟨ht,by simp [ne]⟩)
    rw [e]
    rcases mem_insert.mp ha with m|m
    · exact .inr (by rw [m,one_mul];simp)
    have kv : v ∈ Q := mem_filter.mpr ⟨d.anchors h.pat.members.2.1,same⟩
    exact .inl (mem_mul.mpr ⟨1,by simp [L],v,kv,by rw [mem_singleton.mp m];group⟩)
  have r := ContactPartition.size_cover c h.base.privateBlock (MixedRows.parts x y u)
    d.disjoint l d.sides_big.2 (U := U) (Subset.refl _) p spill
  unfold U at r
  rw [left_grid_eq,wide,(h.base.extended high).2.2.2.1,card_singleton] at r
  omega

theorem Fork.force_right (h : Fork x y u v C) (high : 18 ≤ #(fiveGrid y x * C))
    (c : ForkColor x y u C f g)
    (small : #((mixedInputs x y u C).filter fun s => f s = f 1) ≤ 5) : f (y⁻¹*x*v) ≠ f 1 := by
  intro same
  let U := ({1,x,y} : Finset G)*C
  let T := mixedInputs x y u C
  let Q := T.filter fun s => f s = f 1
  let R : Finset G := {u,u*y⁻¹}
  let E : Finset G := {u*(x*v),u*x}
  have d := h.base.mixed
  have p : f 1 < 2 := ContactPartition.onInput c 1 (d.anchors h.pat.members.1)
  have l : #R = 2 := card_pair (fun e => inv_ne_one.mpr d.grid.yne
    (mul_left_cancel (e.symm.trans (mul_one _).symm)))
  have spill : ∀ a ∈ R, ∀ t ∈ U, t ∉ T ∨ UniqueMul {1,x⁻¹,u,u*y⁻¹} U a t →
      a*t ∈ R*Q ∨ a*t ∈ E := by
    intro a ha t ht k
    by_cases ht' : t ∈ T
    · have ar : a ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) := by
        rw [MixedRows.parts];exact mem_union_right _ ha
      rcases h.cut high ht' ⟨ar,ht,k.resolve_left (not_not.mpr ht')⟩ with ⟨e,s⟩|⟨_,s⟩
      · exact .inr (by rw [e,s];simp [E])
      exact .inl (mul_mem_mul ha (mem_filter.mpr ⟨ht',by rw [s]⟩))
    have e : t = x*v := by
      by_contra ne
      exact ht' (by unfold T;rw [h.inputs high];exact mem_sdiff.mpr ⟨ht,by simp [ne]⟩)
    rw [e]
    rcases mem_insert.mp ha with m|m
    · exact .inr (by rw [m];simp [E])
    have kv : y⁻¹*x*v ∈ Q := mem_filter.mpr ⟨d.anchors h.pat.members.2.2.2,same⟩
    exact .inl (mem_mul.mpr ⟨u,by simp [R],_,kv,by rw [mem_singleton.mp m];group⟩)
  have sub : R*U ∩ (({1,x⁻¹} : Finset G)*U) ⊆ mixedContacts x y u C := by
    rw [inter_comm];exact Subset.refl _
  have r := (ContactPartition.flip c).size_cover h.base.privateBlock.swap
    ((MixedRows.parts x y u).trans (union_comm _ _)) d.disjoint.symm l d.sides_big.1 sub p spill
  unfold U at r
  rw [right_grid_eq,card_image_of_injective _ (fun _ _ => mul_left_cancel),
    (h.base.extended high).2.2.2.1] at r
  have e : #E ≤ 2 := card_le_two
  omega

#print axioms Fork.colors
#print axioms Fork.force_left
#print axioms Fork.force_right

end Kourovka.«20.12»
