/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import suffixends

/-!
# Kourovka 20.12. Forced tree of four suffix collisions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem PairStarts.common (l : PairStarts A B C i x y U) (r : PairStarts A B C j z y V)
    (hy : y ∈ B) (xy : x ≠ y) (zy : z ≠ y)
    (small : #(Crowded B C x ∪ Crowded B C z) ≤ 3) :
    ∃ a, a ∈ U ∧ a ∈ V := by
  apply not_disjoint_iff.mp
  intro e
  have k := (card_le_card (union_subset_union (l.crowded hy xy) (r.crowded hy zy))).trans small
  rw [card_union_of_disjoint e,l.two,r.two] at k
  omega

theorem PairStarts.four (l : PairStarts A B C i x y U) (r : PairStarts A B C j z y V)
    (sep : Disjoint (pairEnds x y U) (pairEnds z y V))
    (ha : a ∈ U) (hb : a ∈ V) (size : #C ≤ 5) :
    C = insert a (pairEnds x y U ∪ pairEnds z y V) ∧ #C = 5 := by
  have off : a ∉ pairEnds x y U ∪ pairEnds z y V :=
    fun m => (mem_union.mp m).elim (disjoint_left.mp l.avoid · ha)
      (disjoint_left.mp r.avoid · hb)
  have sub := insert_subset_iff.mpr ⟨l.source ha,union_subset l.target r.target⟩
  have count : #(insert a (pairEnds x y U ∪ pairEnds z y V)) = 5 := by
    rw [card_insert_of_notMem off,card_union_of_disjoint sep,l.count,r.count]
  have eq := eq_of_subset_of_card_le sub (size.trans count.ge)
  exact ⟨eq.symm,eq ▸ count⟩

theorem PairStarts.child (l : PairStarts A B C i x y {a,b})
    (e : C = insert a (pairEnds x y {a,b} ∪ pairEnds z y {a,c})) (ab : a ≠ b) :
    b = y⁻¹*z*a ∨ b = y⁻¹*z*c := by
  have hb : b ∈ ({a,b} : Finset G) := by simp
  have m := l.source hb
  rw [e,mem_insert,mem_union] at m
  have f := (m.resolve_left ab.symm).resolve_left (fun h => disjoint_left.mp l.avoid h hb)
  simpa only [pairEnds,image_insert,image_singleton,mem_insert,mem_singleton] using f

/-- The root is the only entry outside both sets of second endpoints. -/
structure SuffixTree (A B C : Finset G) (i j x z y a b c : G) : Prop where
  first : PairStarts A B C i x y {a,b}
  second : PairStarts A B C j z y {a,c}
  cols : C = insert a (pairEnds x y {a,b} ∪ pairEnds z y {a,c})
  left : b = y⁻¹*z*a ∨ b = y⁻¹*z*c
  right : c = y⁻¹*x*a ∨ c = y⁻¹*x*b

theorem SplitRows.tree (d : SplitRows A B C i j)
    (l : PairStarts A B C i x y U) (r : PairStarts A B C j z y V)
    (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y) (zy : z ≠ y)
    (small : #(Crowded B C x ∪ Crowded B C z) ≤ 3) (size : #C ≤ 5) :
    #C = 5 ∧ ∃ a b c, SuffixTree A B C i j x z y a b c := by
  obtain ⟨a,ha,hb⟩ := l.common r hy xy zy small
  obtain ⟨eq,n⟩ := l.four r (d.cross_ends hx l r) ha hb size
  obtain ⟨b,ab,rfl⟩ := pair_from_member l.two ha
  obtain ⟨c,ac,rfl⟩ := pair_from_member r.two hb
  exact ⟨n,a,b,c,l,r,eq,l.child eq ab,r.child (by rw [union_comm];exact eq) ac⟩

#print axioms PairStarts.common
#print axioms PairStarts.four
#print axioms PairStarts.child
#print axioms SplitRows.tree

end Kourovka.«20.12»
