/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import coset_nodes

/-!
# Kourovka 20.12. The equal-transfer case and the two central moves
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


omit [DecidableEq G] in
theorem CosetData.central (s : CosetData H E F y)
    (ha : a ∈ E) (hb : b ∈ F)
    (m : g ∈ H) (co : Commute g (b*a⁻¹)) : Commute g b ∧ Commute g y := by
  have ca : Commute g a := s.comm _ m _ (s.first a ha)
  have cb : Commute g b := by simpa using co.mul_right ca
  have cy : Commute g (b*y) := s.comm _ m _ (s.endPair b hb)
  exact ⟨cb,by simpa using cb.inv_right.mul_right cy⟩

omit [DecidableEq G] in
theorem CosetData.transfer (s : CosetData H E F y)
    (ha : a ∈ E) (hb : b ∈ F) (hu : u ∈ E) (ht : t ∈ F)
    (eq : t*a⁻¹ = u*b⁻¹) (co : Commute (t*a⁻¹) (b*a⁻¹)) :
    Commute (u*a⁻¹) y ∧ Commute (t*b⁻¹) y ∧
      a*b*(u*a⁻¹)*(t*b⁻¹) = u*t := by
  have ch : Commute (u*a⁻¹) (b*a⁻¹) := by
    rw [show u*a⁻¹ = (t*a⁻¹)*(b*a⁻¹) by rw [eq]; group]
    exact co.mul_left (Commute.refl _)
  have ck : Commute (t*b⁻¹) (b*a⁻¹) := by
    rw [show t*b⁻¹ = (t*a⁻¹)*(b*a⁻¹)⁻¹ by group]
    exact co.mul_left (Commute.refl _).inv_left
  have mh := H.mul_mem (s.first _ hu) (H.inv_mem (s.first _ ha))
  have mk := s.ratio ht hb
  obtain ⟨bh,yh⟩ := s.central ha hb mh ch
  obtain ⟨bk,yk⟩ := s.central ha hb mk ck
  refine ⟨yh,yk,?_⟩
  rw [mul_assoc a b,← bh.eq,← mul_assoc a (u*a⁻¹) b,s.comm a (s.first _ ha) _ mh,
    inv_mul_cancel_right,mul_assoc u b,← bk.eq]
  group

theorem transfer_ne (h2 : HasUniqueNProd 2 G) (ab : a ≠ b)
    (eq : t*a⁻¹ = u*b⁻¹) : u*a⁻¹ ≠ t*b⁻¹ := by
  intro e
  have h : b*a⁻¹ ≠ 1 := fun g => ab (mul_inv_eq_one.mp g).symm
  apply positive_power_ne h2 h (m := 2) (by decide)
  have first : u = t*a⁻¹*b := by rw [eq,inv_mul_cancel_right]
  rw [first] at e
  calc
    (b*a⁻¹)^2 = b*t⁻¹*(t*a⁻¹*b*a⁻¹) := by rw [pow_two]; group
    _ = _ := by rw [e]; group

theorem CosetData.same_move (s : CosetData H E F y) (h2 : HasUniqueNProd 2 G)
    (ha : a ∈ E) (hb : b ∈ F) (hu : u ∈ E) (ht : t ∈ F)
    (ab : a ≠ b) (eq : t*a⁻¹ = u*b⁻¹) (co : Commute (t*a⁻¹) (b*a⁻¹)) :
    BalancedMoves (E ∪ F) H (cosetNodes E F y) (1,y⁻¹*u*t) a b ∧
    BalancedMoves (E ∪ F) H (cosetNodes E F y) (y⁻¹,u*t*y) a b := by
  obtain ⟨yh,yk,weight⟩ := s.transfer ha hb hu ht eq co
  have h := H.mul_mem (s.first _ hu) (H.inv_mem (s.first _ ha))
  have k := s.ratio ht hb
  have ne := transfer_ne h2 ab eq
  constructor
  · refine paired_shift s.comm (left_node ha hb) (s.weights _ (left_node ha hb))
      (mem_union_left F hu) (mem_union_right E ht) h k ne ?_ ?_ ?_
    · dsimp; group
    · dsimp; group
    change y⁻¹*a*b*(u*a⁻¹)*(t*b⁻¹) = y⁻¹*u*t
    exact (by simpa only [mul_assoc] using congrArg (y⁻¹ * ·) weight)
  refine paired_shift s.comm (right_node ha hb) (s.weights _ (right_node ha hb))
    (mem_union_left F hu) (mem_union_right E ht) h k ne ?_ ?_ ?_
  · change y⁻¹*u = u*a⁻¹*(y⁻¹*a)
    rw [← mul_assoc,yh.inv_right.eq]; group
  · change y⁻¹*t = t*b⁻¹*(y⁻¹*b)
    rw [← mul_assoc,yk.inv_right.eq]; group
  change a*b*y*(u*a⁻¹)*(t*b⁻¹) = u*t*y
  rw [mul_assoc (a*b) y,← yh.eq,← mul_assoc (a*b) (u*a⁻¹) y,
    mul_assoc (a*b*(u*a⁻¹)) y,← yk.eq,← mul_assoc (a*b*(u*a⁻¹)) (t*b⁻¹) y,weight]

#print axioms CosetData.central
#print axioms CosetData.transfer
#print axioms transfer_ne
#print axioms CosetData.same_move

end Kourovka.«20.12»
