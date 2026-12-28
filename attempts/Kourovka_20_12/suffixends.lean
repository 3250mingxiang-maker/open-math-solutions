/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import suffixmatching

/-!
# Kourovka 20.12. Matchings on the suffix side and the two kinds of endpoints
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

structure PairStarts (A B C : Finset G) (i x y : G) (U : Finset G) : Prop where
  two : #U = 2
  hit : ∀ a ∈ U, PairedAt A B C i x y a
  apart : ∀ a ∈ U, ∀ b ∈ U, y⁻¹*x*a ≠ b

def pairEnds (x y : G) (U : Finset G) := U.image (fun a => y⁻¹*x*a)

theorem Required.starts (h : Required A B C i x) (k : Required A B C i y) (xy : x ≠ y)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (cb : #B = 3)
    (va : Available A B C i) (hb : j ∈ A)
    (only : ∀ z, Available A B C z → z = i ∨ z = j)
    (hj : t ∈ B) (rb : Multiple A B (j*t)) :
    ∃ U, PairStarts A B C i x y U := by
  obtain ⟨c,d,hc,hd,sep⟩ := h.matching k xy h2 bad cb va hb only hj rb
  have off : ∀ a : G, y⁻¹*x*a ≠ a :=
    fun a e => xy.symm (inv_mul_eq_one.mp (mul_right_cancel (e.trans (one_mul _).symm)))
  have ne : c ≠ d :=
    fun e => disjoint_left.mp sep (by simp [ratioPair] : c ∈ _) (by simp [ratioPair,e])
  refine ⟨{c,d},by simp [ne],?_,?_⟩
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  intro a ha b hb'
  simp only [mem_insert,mem_singleton] at ha hb'
  rcases ha with rfl|rfl <;> rcases hb' with rfl|rfl
  · exact off _
  · intro e
    exact disjoint_left.mp sep (by simp [ratioPair,e] : b ∈ _) (by simp [ratioPair])
  · intro e
    exact disjoint_left.mp sep (by simp [ratioPair] : b ∈ _) (by simp [ratioPair,e])
  exact off _

theorem PairStarts.source (h : PairStarts A B C i x y U) : U ⊆ C :=
  fun a ha => (h.hit a ha).1 (by simp [ratioPair])

theorem PairStarts.target (h : PairStarts A B C i x y U) : pairEnds x y U ⊆ C := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact (h.hit a ha).1 (by simp [ratioPair])

theorem PairStarts.count (h : PairStarts A B C i x y U) : #(pairEnds x y U) = 2 :=
  (card_image_of_injective U (show Function.Injective (fun a => y⁻¹*x*a) from
    fun _ _ he => mul_left_cancel he)).trans h.two

theorem PairStarts.avoid (h : PairStarts A B C i x y U) : Disjoint (pairEnds x y U) U := by
  apply disjoint_left.mpr
  intro b hb k
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact h.apart _ ha _ k rfl

theorem PairStarts.crowded (h : PairStarts A B C i x y U) (hy : y ∈ B) (xy : x ≠ y) :
    U ⊆ Crowded B C x := by
  intro a ha
  have tar := (h.hit _ ha).1 (by simp [ratioPair] : y⁻¹*x*a ∈ _)
  exact mem_crowded.mpr ⟨h.source ha,fun f => xy
    (f hy tar (by rw [mul_assoc (y⁻¹),mul_inv_cancel_left])).1.symm⟩

theorem SplitRows.cross_ends (d : SplitRows A B C i j) (hx : x ∈ B)
    (l : PairStarts A B C i x y U) (r : PairStarts A B C j z y V) :
    Disjoint (pairEnds x y U) (pairEnds z y V) := by
  apply disjoint_left.mpr
  intro c hc hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨b,hb,e⟩ := mem_image.mp hk
  rw [mul_assoc,mul_assoc] at e
  have g := mul_left_cancel e
  exact d.apart _ (mul_mem_mul hx (l.source ha)) (l.hit _ ha).2 (g ▸ (r.hit _ hb).2)

#print axioms Required.starts
#print axioms PairStarts.source
#print axioms PairStarts.target
#print axioms PairStarts.count
#print axioms PairStarts.avoid
#print axioms PairStarts.crowded
#print axioms SplitRows.cross_ends

end Kourovka.«20.12»
