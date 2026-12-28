/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import coset_nodes

/-!
# Kourovka 20.12. Crossing the two node types when the transfers are different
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


theorem CosetData.left_move (s : CosetData H E F y)
    (ha : a ∈ E) (hb : b ∈ F) (hu : u ∈ E) (ht : t ∈ F)
    (ne : t*a⁻¹ ≠ u*b⁻¹) :
    BalancedMoves (E ∪ F) H (cosetNodes E F y) (1,y⁻¹*u*t) a b := by
  have h := H.mul_mem (s.second t ht) (H.inv_mem (s.first a ha))
  have k : y⁻¹*u*b⁻¹ ∈ H := by
    rw [show y⁻¹*u*b⁻¹ = (y⁻¹*u*y)*(b*y)⁻¹ by group]
    exact H.mul_mem (s.act _ (s.first _ hu)) (H.inv_mem (s.endPair _ hb))
  have neq : y⁻¹*t*a⁻¹ ≠ y⁻¹*u*b⁻¹ := by
    rw [mul_assoc,mul_assoc]
    exact fun e => ne (mul_left_cancel e)
  have bt : b*t ∈ H := by
    rw [show b*t = (b*y)*(y⁻¹*t) by group]
    exact H.mul_mem (s.endPair _ hb) (s.second _ ht)
  refine paired_shift s.comm (right_node ha hb) (s.weights _ (right_node ha hb))
    (mem_union_right E ht) (mem_union_left F hu) h k neq ?_ ?_ ?_
  · dsimp; group
  · dsimp; group
  change a*b*y*(y⁻¹*t*a⁻¹)*(y⁻¹*u*b⁻¹) = _
  rw [show a*b*y*(y⁻¹*t*a⁻¹) = a*(b*t)*a⁻¹ by group,
    s.comm a (s.first _ ha) _ bt,mul_inv_cancel_right,s.comm _ bt _ k]
  dsimp
  group

theorem CosetData.right_move (s : CosetData H E F y)
    (ha : a ∈ E) (hb : b ∈ F) (hu : u ∈ E) (ht : t ∈ F)
    (ne : t*a⁻¹ ≠ u*b⁻¹) :
    BalancedMoves (E ∪ F) H (cosetNodes E F y) (y⁻¹,u*t*y) a b := by
  have h : t*a⁻¹*y ∈ H := by
    rw [show t*a⁻¹*y = (t*y)*(y⁻¹*a⁻¹*y) by group]
    exact H.mul_mem (s.endPair _ ht) (s.act _ (H.inv_mem (s.first _ ha)))
  have k : u*b⁻¹*y ∈ H := by
    rw [show u*b⁻¹*y = u*(y⁻¹*b)⁻¹ by group]
    exact H.mul_mem (s.first _ hu) (H.inv_mem (s.second _ hb))
  have neq : t*a⁻¹*y ≠ u*b⁻¹*y := fun e => ne (mul_right_cancel e)
  have bt : b*t ∈ H := by
    rw [show b*t = (b*y)*(y⁻¹*t) by group]
    exact H.mul_mem (s.endPair _ hb) (s.second _ ht)
  refine paired_shift s.comm (left_node ha hb) (s.weights _ (left_node ha hb))
    (mem_union_right E ht) (mem_union_left F hu) h k neq ?_ ?_ ?_
  · dsimp; group
  · dsimp; group
  change y⁻¹*a*b*(t*a⁻¹*y)*(u*b⁻¹*y) = _
  rw [show y⁻¹*a*b*(t*a⁻¹*y) = y⁻¹*(a*(b*t)*a⁻¹)*y by group,
    s.comm a (s.first _ ha) _ bt,mul_inv_cancel_right,s.comm _ (s.act _ bt) _ k]
  dsimp
  group

#print axioms CosetData.left_move
#print axioms CosetData.right_move

end Kourovka.«20.12»
