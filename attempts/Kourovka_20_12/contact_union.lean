/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import positive_paths

/-!
# Kourovka 20.12. Unions and translates of the common outputs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- A family of outputs with witnesses on both sides of the same input set. -/
structure CommonOutputs (L R T D : Finset G) : Prop where
  left : D ⊆ L*T
  right : D ⊆ R*T

theorem CommonOutputs.basic (L R T : Finset G) :
    CommonOutputs L R T (L*T ∩ (R*T)) :=
  ⟨inter_subset_left,inter_subset_right⟩

theorem CommonOutputs.subset (d : CommonOutputs L R T D) (e : P ⊆ D) :
    CommonOutputs L R T P := ⟨e.trans d.left,e.trans d.right⟩

theorem CommonOutputs.product (d : CommonOutputs L R T D) (V : Finset G) :
    CommonOutputs L R (T*V) (D*V) := by
  constructor <;> rw [← mul_assoc]
  · exact mul_subset_mul d.left (Subset.refl V)
  exact mul_subset_mul d.right (Subset.refl V)

theorem CommonOutputs.shift (d : CommonOutputs L R T D) (v : G) :
    CommonOutputs L R (band T v) (band D v) := by
  constructor <;> rw [mul_band]
  · exact image_subset_image d.left
  exact image_subset_image d.right

theorem CommonOutputs.union (d : CommonOutputs L R T D) (e : CommonOutputs L R S P) :
    CommonOutputs L R (T ∪ S) (D ∪ P) := by
  constructor <;> rw [mul_union]
  · exact union_subset_union d.left e.left
  exact union_subset_union d.right e.right

theorem CommonOutputs.bound (d : CommonOutputs L R T D) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) (ne : T.Nonempty) : #D < #T :=
  pr.bound (by rw [eq];exact subset_union_left) (by rw [eq];exact subset_union_right)
    sep ne d.left d.right

theorem CommonOutputs.amplify (d : CommonOutputs L R T D) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) (ne : T.Nonempty) (v : V.Nonempty) :
    #(D*V) < #(T*V) := (d.product V).bound pr eq sep (ne.mul v)

/-- Unions leave room for at most the indicated number of new outputs. -/
theorem CommonOutputs.joint (d : CommonOutputs L R T D) (e : CommonOutputs L R S P)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R) (ne : T.Nonempty)
    (f : CommonOutputs L R (T ∪ S) Q) :
    #D + #P + #(T ∩ S) + #(Q \ (D ∪ P)) < #T + #S + #(D ∩ P) := by
  have u := d.union e
  have a := u.union f
  rw [union_idempotent] at a
  have c := a.bound pr eq sep (ne.mono subset_union_left)
  have i := card_union_add_card_inter T S
  have j := card_union_add_card_inter D P
  have k : #((D ∪ P) ∪ Q) = #(D ∪ P) + #(Q \ (D ∪ P)) := by
    rw [← card_union_of_disjoint disjoint_sdiff,union_sdiff_self_eq_union]
  omega

theorem CommonOutputs.overlap (d : CommonOutputs L R T D) (e : CommonOutputs L R S P)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R) (ne : T.Nonempty) :
    #D + #P + #(T ∩ S) < #T + #S + #(D ∩ P) := by
  have h := d.joint e pr eq sep ne (d.union e)
  omega

theorem CommonOutputs.tight_shift (d : CommonOutputs L R T D) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) (full : #D + 1 = #T) (v : G) :
    #(T ∩ band T v) ≤ #(D ∩ band D v) + 1 := by
  have h := d.overlap (d.shift v) pr eq sep (card_pos.mp (by omega))
  rw [card_band,card_band] at h
  omega

#print axioms CommonOutputs.basic
#print axioms CommonOutputs.subset
#print axioms CommonOutputs.product
#print axioms CommonOutputs.shift
#print axioms CommonOutputs.union
#print axioms CommonOutputs.bound
#print axioms CommonOutputs.amplify
#print axioms CommonOutputs.joint
#print axioms CommonOutputs.overlap
#print axioms CommonOutputs.tight_shift

end Kourovka.«20.12»
