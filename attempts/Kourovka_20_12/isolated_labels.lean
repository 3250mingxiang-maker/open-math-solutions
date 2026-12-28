/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mixed_match

/-!
# Kourovka 20.12. A double with two grouped partners is isolated at four grouped outputs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem row_not_avoided (h : z ∈ rowSet A B p) (c : G) : ¬ avoids B z (p,c) := by
  obtain ⟨_,b,hb,e⟩ := mem_rowSet.mp h
  exact fun k => k b hb e

theorem Active.overlap_once (a : Active A B C p) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (size : #(grouped A B C) ≤ 4)
    (hz : z ∈ rowSet A B p) (kz : z ∈ rowSet A B t) (ne : t ≠ p) :
    AtMostOne A B C t := by
  intro i hi j hj ui uj
  by_contra ij
  obtain ⟨hp,c,hc,un⟩ := a
  obtain ⟨ha,b,hb,ht⟩ := mem_rowSet.mp kz
  have hit := mem_mul.mpr ⟨z,ha,b,hb,ht⟩
  obtain ⟨v,hv,w,hw,vw,va,wa⟩ := two_avoiding h2 bad ⟨b,hb⟩ ⟨c,hc⟩ ha
  let F : Finset (G × G) := {(t,i),(t,j),(p,c)}
  have sub : F ⊆ grouped A B C := by
    simp only [F,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_grouped.mpr ⟨hit,hi,ui⟩,mem_grouped.mpr ⟨hit,hj,uj⟩,
      mem_grouped.mpr ⟨hp,hc,un⟩⟩
  have out (d : G × G) (k : avoids B z d) : d ∉ F := by
    intro f
    simp only [F,mem_insert,mem_singleton] at f
    rcases f with rfl|rfl|rfl
    · exact row_not_avoided kz _ k
    · exact row_not_avoided kz _ k
    exact row_not_avoided hz _ k
  have inc : insert v (insert w F) ⊆ grouped A B C :=
    insert_subset_iff.mpr ⟨hv,insert_subset_iff.mpr ⟨hw,sub⟩⟩
  have count : #F = 3 := by simp [F,ne,ij]
  have le := (card_le_card inc).trans size
  rw [card_insert_of_notMem (by simp [vw,out _ va]),card_insert_of_notMem (out _ wa),count] at le
  omega

theorem Marking.four_grouped (a : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A ≤ 5) (size : #(grouped A B C) ≤ 4)
    (h : t ∈ A*B) (tp : t ≠ p) (tq : t ≠ q) : AtMostOne A B C t := by
  intro i hi j hj ui uj
  by_contra ij
  have k := (multiple_left bad h hi ui).row_card
  have sep : Disjoint (rowSet A B p ∪ rowSet A B q) (rowSet A B t) := by
    apply disjoint_left.mpr
    intro z hz ht
    rcases mem_union.mp hz with l|r
    · exact ij (a.first.overlap_once h2 bad size l ht tp _ hi _ hj ui uj)
    exact ij (a.second.overlap_once h2 bad size r ht tq _ hi _ hj ui uj)
  have le := (card_le_card (union_subset (union_subset rowSet_subset rowSet_subset)
      (rowSet_subset (p := t) (B := B) (A := A)) :
      (rowSet A B p ∪ rowSet A B q) ∪ rowSet A B t ⊆ A)).trans ca
  rw [card_union_of_disjoint sep,card_union_of_disjoint a.disjoint,a.left,a.right] at le
  omega

#print axioms row_not_avoided
#print axioms Active.overlap_once
#print axioms Marking.four_grouped

end Kourovka.«20.12»
