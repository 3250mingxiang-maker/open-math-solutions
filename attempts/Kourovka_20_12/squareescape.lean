/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import squareloss

/-!
# Kourovka 20.12. Two surviving single products of the square grid
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach


variable {k : ℕ}

theorem survivor_of_cost (low : k + m + 1 ≤ #(singles A B P))
    (first : #(A*B*Q ∩ singles A B P) ≤ k) (other : #(A*B*D ∩ singles A B P) ≤ m) :
    ∃ t ∈ singles A B (P ∪ Q ∪ D), t ∈ A*B*P ∧ t ∉ A*B*Q := by
  have h : ¬ singles A B P ⊆ A*B*Q ∪ A*B*D := by
    intro h
    have sub : singles A B P ⊆ (A*B*Q ∩ singles A B P) ∪ (A*B*D ∩ singles A B P) := by
      intro p hp
      rcases mem_union.mp (h hp) with l|r
      · exact mem_union_left _ (mem_inter.mpr ⟨l,hp⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨r,hp⟩)
    have k := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨t,ht,off⟩ := not_subset.mp h
  rw [mem_union,not_or] at off
  have one := keep_singles A B P Q (mem_sdiff.mpr ⟨ht,off.1⟩)
  exact ⟨t,keep_singles A B (P ∪ Q) D (mem_sdiff.mpr ⟨one,off.2⟩),singles_sub ht,off.1⟩

theorem Directions.two_square_singles (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (sep : Disjoint (ratioPair x y a) (ratioPair x y b))
    (off : w ∉ ratioPair x y a ∪ ratioPair x y b) :
    2 ≤ #(singles (squareA x y) {1,x,y} (ratioPair x y a ∪ ratioPair x y b ∪ {w})) := by
  rw [mem_union,not_or] at off
  obtain ⟨t,ht,_,out⟩ := survivor_of_cost
    (d.square_eight h2 a).ge (d.square_pair h2 sep) (d.square_point h2 off.1)
  obtain ⟨v,hv,hv',_⟩ := survivor_of_cost
    (d.square_eight h2 b).ge (d.square_pair h2 sep.symm) (d.square_point h2 off.2)
  rw [union_comm (ratioPair x y b)] at hv
  exact one_lt_card.mpr ⟨t,ht,v,hv,fun e => out (e ▸ hv')⟩

theorem no_square_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    u ≠ (x⁻¹*y)^2 := by
  intro e
  have size := g.cols
  rw [ratio_union] at size
  have eq : ratioPair x y 1 ∪ ratioPair x y v ∪ {w} =
      insert w (ratioPair x y 1 ∪ ratioPair x y v) := by rw [union_comm,singleton_union]
  obtain ⟨_,_,sep,off⟩ := five_disjoint_pairs size eq
    ((card_insert_le _ _).trans (by simp)) ((card_insert_le _ _).trans (by simp))
  have two := (directions_85 h2 g).two_square_singles h2 sep off
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide : 0 < 2) two)
  have k := mem_singles.mp ht
  have bad := g.bad
  rw [ratio_union,e] at bad
  obtain ⟨a,ha,b,hb,c,hc,rfl,one⟩ := k
  exact bad ⟨a,ha,b,hb,c,hc,one⟩

theorem exact_prefixes_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (hit : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} t) : t = 1 ∨ t = u := by
  by_contra! miss
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  exact no_square_85 h2 g (d.third g.left g.cols.le hit miss.1 miss.2).2.2

#print axioms survivor_of_cost
#print axioms Directions.two_square_singles
#print axioms no_square_85
#print axioms exact_prefixes_85

end Kourovka.«20.12»
