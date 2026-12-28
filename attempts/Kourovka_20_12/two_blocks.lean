/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import bothpartners
public import eightlight

/-!
# Kourovka 20.12. Disjoint suffix supports and mandatory partners of both marks
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem Paired.flipped (p : Paired x y a P) : Paired x⁻¹ (x⁻¹*y) a P := by
  simp only [Paired,mul_inv_rev,inv_inv,mul_inv_cancel_right]
  exact p.symm

theorem Paired.suffix_card (p : Paired x y a P) : #(({1,x,y} : Finset G)*P) ≤ 5 := by
  have normal (i j : G) (e : P = {a,j⁻¹*a}) : #(({1,i,j} : Finset G)*P) ≤ 5 := by
    have cover : ({1,i,j} : Finset G)*P ⊆ {a,j⁻¹*a,i*a,i*(j⁻¹*a),j*a} := by
      intro t ht
      obtain ⟨v,hv,b,hb,rfl⟩ := mem_mul.mp ht
      rw [e] at hb
      simp only [mem_insert,mem_singleton] at hv hb
      rcases hv with rfl|rfl|rfl <;> rcases hb with rfl|rfl <;> simp
    apply (card_le_card cover).trans
    apply (card_insert_le _ _).trans
    repeat (apply Nat.add_le_add_right _ 1;apply (card_insert_le _ _).trans)
    simp
  rcases p with e|e
  · exact normal x y e
  have k := normal x⁻¹ (x⁻¹*y) (by rw [e,mul_inv_rev,inv_inv])
  have eq : move x⁻¹ 1 ({1,x,y} : Finset G) = {1,x⁻¹,x⁻¹*y} := by
    ext v
    simp [move]
    tauto
  rw [← eq,show move x⁻¹ 1 ({1,x,y} : Finset G) * P =
    move x⁻¹ 1 (({1,x,y} : Finset G)*P) by
      simpa only [show move 1 1 P = P by simp [move]] using
        (move_mul x⁻¹ 1 1 ({1,x,y} : Finset G) P),move_card] at k
  exact k

structure TwoBlocks (x y u : G) (C P Q : Finset G) (a b : G) : Prop where
  layers : TwoLayers x y u C
  size : #C = 4
  eq : C = P ∪ Q
  left : Paired x y a P
  right : Paired x y b Q

theorem TwoBlocks.swap (d : TwoBlocks x y u C P Q a b) : TwoBlocks x y u C Q P b a :=
  ⟨d.layers,d.size,d.eq.trans (union_comm _ _),d.right,d.left⟩

theorem TwoBlocks.flip (d : TwoBlocks x y u C P Q a b) : TwoBlocks x⁻¹ (x⁻¹*y) u C P Q a b :=
  ⟨d.layers.flip,d.size,d.eq,d.left.flipped,d.right.flipped⟩

theorem TwoBlocks.apart (d : TwoBlocks x y u C P Q a b) : Disjoint P Q := by
  have k := card_union_add_card_inter P Q
  rw [← d.eq,d.size] at k
  have := d.left.le
  have := d.right.le
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem TwoBlocks.suffix_apart (d : TwoBlocks x y u C P Q a b) :
    Disjoint (({1,x,y} : Finset G)*P) (({1,x,y} : Finset G)*Q) := by
  let A : Finset G := {1,x⁻¹,u,u*x⁻¹}
  let B : Finset G := {1,x,y}
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun k => d.layers.bad (reverse_triple k)
  have size : #(B*C) = 10 := by
    have n := (ten_prefixes d.layers.up rev (by rw [card_inv,d.size])
      (by rw [card_inv];exact d.layers.size) (by simp [A])
      (by rw [card_inv];exact d.layers.full.le.trans (by decide))).1
    rwa [← mul_inv_rev,card_inv] at n
  rw [d.eq,mul_union] at size
  have k := card_union_add_card_inter (B*P) (B*Q)
  have l : #(B*P) ≤ 5 := d.left.suffix_card
  have r : #(B*Q) ≤ 5 := d.right.suffix_card
  change Disjoint (B*P) (B*Q)
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem TwoBlocks.beyond (d : TwoBlocks x y u C P Q a b) : Beyond x y := by
  let J := middleGroup x y
  have eq : position J a = position J b := by
    by_contra ne
    have sep := d.left.same.away d.right.same d.left.mem d.right.mem ne
    have all : ∀ c ∈ C, AnchorColumn x y (column J C c) := by
      intro c hc
      rw [d.eq,mem_union] at hc
      rcases hc with h|h
      · rw [d.left.same.is_column sep d.eq h];exact ⟨a,.inr d.left⟩
      rw [d.right.same.is_column sep.symm d.swap.eq h];exact ⟨b,.inr d.right⟩
    obtain ⟨c,hc,no⟩ := d.layers.six_obstruction (middle_x x y) (middle_y x y)
      (d.size.le.trans (by decide))
    exact no (all _ hc)
  have same : SameColumn J C := by
    rw [d.eq]
    exact d.left.same.join d.right.same d.left.mem d.right.mem eq
  have into := d.layers.one_column same (middle_x x y) (middle_y x y)
  exact fun h => d.layers.power_out h (middle_le (powerGroup_self x) h into)

#print axioms Paired.flipped
#print axioms Paired.suffix_card
#print axioms TwoBlocks.swap
#print axioms TwoBlocks.flip
#print axioms TwoBlocks.apart
#print axioms TwoBlocks.suffix_apart
#print axioms TwoBlocks.beyond

end Kourovka.«20.12»
