/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import coset_moves
public import coset_transfer
public import row_tests

/-!
# Kourovka 20.12. Four distinct entries forced across two abelian cosets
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


theorem CosetData.cross (s : CosetData H E F y) (h2 : HasUniqueNProd 2 G)
    (free : NoSkew E F) (m : e ∈ cosetNodes E F y)
    (ha : a ∈ E) (hb : b ∈ F) (ab : a ≠ b) :
    BalancedMoves (E ∪ F) H (cosetNodes E F y) e a b := by
  obtain ⟨u,hu,t,ht,node⟩ := node_cases m
  by_cases eq : t*a⁻¹ = u*b⁻¹
  · obtain ⟨l,r⟩ := s.same_move h2 ha hb hu ht ab eq (free _ ha _ hb _ hu _ ht eq)
    rcases node with rfl|rfl
    · exact l
    exact r
  rcases node with rfl|rfl
  · exact s.left_move ha hb hu ht eq
  exact s.right_move ha hb hu ht eq

theorem CosetData.weighted (s : CosetData H E F y) (h2 : HasUniqueNProd 2 G)
    (he : E.Nonempty) (hf : F.Nonempty) (free : NoSkew E F) :
    WeightedFront (E ∪ F) H (cosetNodes E F y) := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨t,ht⟩ := hf
  refine ⟨s.comm,⟨_,left_node hu ht⟩,s.weights,?_⟩
  intro e m a ha b hb ab
  rcases mem_union.mp ha with i|i <;> rcases mem_union.mp hb with j|j
  · exact s.internal h2 m ha hb ab (H.mul_mem (s.first _ j) (H.inv_mem (s.first _ i)))
  · exact s.cross h2 free m i j ab
  · exact (s.cross h2 free m j i ab.symm).symm s.comm s.weights
  exact s.internal h2 m ha hb ab (s.ratio j i)

theorem coset_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (eq : P 0 = E ∪ F) (he : E.Nonempty) (hf : F.Nonempty)
    (s : CosetData H E F y) (free : NoSkew E F) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  have w : WeightedFront (P 0) H (cosetNodes E F y) := by
    rw [eq]
    exact s.weighted h2 he hf free
  exact weighted_front h2 h P ne w

omit [DecidableEq G] in
theorem skew_distinct (e : t*a⁻¹ = u*b⁻¹) (ne : ¬ Commute (t*a⁻¹) (b*a⁻¹)) :
    a ≠ u ∧ b ≠ t := by
  constructor
  · rintro rfl
    apply ne
    rw [e,show a*b⁻¹ = (b*a⁻¹)⁻¹ by group]
    exact (Commute.refl _).inv_left
  rintro rfl
  exact ne (Commute.refl _)

theorem coset_rectangle (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple (E ∪ F) B C)
    (he : E.Nonempty) (hf : F.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (s : CosetData H E F y) :
    ∃ a ∈ E, ∃ u ∈ E, ∃ b ∈ F, ∃ t ∈ F, a ≠ u ∧ b ≠ t ∧ t*a⁻¹ = u*b⁻¹ ∧
      ¬ Commute (t*a⁻¹) (b*a⁻¹) := by
  have miss : ¬ NoSkew E F := by
    intro ok
    apply bad
    apply unpack_three
    refine coset_front (n := 1) h2 h2 ![E ∪ F,B,C] ?_ rfl he hf s ok
    intro i
    fin_cases i
    · exact he.mono subset_union_left
    · exact hb
    exact hc
  unfold NoSkew at miss
  push Not at miss
  obtain ⟨a,ha,b,hb,u,hu,t,ht,e,nc⟩ := miss
  obtain ⟨au,bt⟩ := skew_distinct e nc
  exact ⟨a,ha,u,hu,b,hb,t,ht,au,bt,e,nc⟩

#print axioms CosetData.cross
#print axioms CosetData.weighted
#print axioms coset_front
#print axioms skew_distinct
#print axioms coset_rectangle

end Kourovka.«20.12»
