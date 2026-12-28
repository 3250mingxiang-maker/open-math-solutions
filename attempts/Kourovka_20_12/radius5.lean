/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests

/-!
Packing selected outputs with disjoint sets of possible suffixes.
The geometric production of these outputs is a separate argument.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {n : ℕ}

def SuffixCells (A B C : Finset G) (u : G) :=
  (B ×ˢ C).filter fun z => ∃ a ∈ A, a * (z.1*z.2) = u

theorem suffix_cells_two (bad : ¬ Triple A B C) {u : G} (hu : u ∈ A*(B*C)) :
    2 ≤ #(SuffixCells A B C u) := by
  obtain ⟨a,ha,q,hq,rfl⟩ := mem_mul.mp hu
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp hq
  by_contra! lt
  have small : #(SuffixCells A B C (a*(b*c))) ≤ 1 := by omega
  have e : (b,c) ∈ SuffixCells A B C (a*(b*c)) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,a,ha,rfl⟩
  apply bad
  refine ⟨a,ha,b,hb,c,hc,?_⟩
  intro i hi j hj k hk he
  rw [mul_assoc,mul_assoc] at he
  have f : (j,k) ∈ SuffixCells A B C (a*(b*c)) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,i,hi,he⟩
  have pair := card_le_one.mp small _ f _ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  exact ⟨mul_right_cancel he,rfl,rfl⟩

def SuffixSeparated (A B C : Finset G) {ι : Type*} (u : ι → G) : Prop :=
  ∀ i j, i ≠ j → ∀ q ∈ B*C, ∀ a ∈ A, ∀ d ∈ A, a*q = u i → d*q = u j → False

theorem suffix_packing (bad : ¬ Triple A B C) {ι : Type*} [Fintype ι]
    {u : ι → G} (hu : ∀ i, u i ∈ A*(B*C)) (sep : SuffixSeparated A B C u) :
    Fintype.card ι * 2 ≤ #B * #C := by
  classical
  let s := fun i => SuffixCells A B C (u i)
  have dj : (Set.univ : Set ι).PairwiseDisjoint s := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨hx,a,ha,e⟩ := mem_filter.mp hi
    obtain ⟨_,d,hd,f⟩ := mem_filter.mp hj
    obtain ⟨hb,hc⟩ := mem_product.mp hx
    exact sep i j ne _ (mem_mul.mpr ⟨_,hb,_,hc,rfl⟩) a ha d hd e f
  have sub : univ.biUnion s ⊆ B ×ˢ C := by
    intro x h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).1
  have h := card_le_card sub
  rw [card_biUnion (by simpa using dj),card_product] at h
  have g : ∑ _i : ι, 2 ≤ ∑ i : ι, #(s i) :=
    sum_le_sum (fun i _ => suffix_cells_two bad (hu i))
  simpa using g.trans h

theorem suffix_path_nine (bad : ¬ Triple A B C) (hb : #B = 5) (hc : #C = 4)
    {u : Fin (n+1) → G} (hu : ∀ i, u i ∈ A*(B*C)) (sep : SuffixSeparated A B C u) :
    n ≤ 9 := by
  have h := suffix_packing bad hu sep
  rw [Fintype.card_fin,hb,hc] at h
  omega

theorem contact_words (q : ℕ → G)
    (step : ∀ k < n, ∃ a ∈ A, ∃ b ∈ A, a*q (k+1) = b*q k) :
    q n * (q 0)⁻¹ ∈ (A⁻¹*A)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,ha,b,hb,e⟩ := step n (by omega)
    rw [pow_succ']
    refine mem_mul.mpr ⟨_,mem_mul.mpr ⟨_,inv_mem_inv ha,_,hb,rfl⟩,
        _,ih (fun k hk => step k (by omega)),?_⟩
    rw [← mul_assoc, mul_assoc a⁻¹ b, ← e, inv_mul_cancel_left]

theorem suffix_radius_nine (bad : ¬ Triple A B C) (ha : A.Nonempty)
    (hb : #B = 5) (hc : #C = 4)
    {u : Fin (n+1) → G} (hu : ∀ i, u i ∈ A*(B*C)) (sep : SuffixSeparated A B C u)
    (q : ℕ → G) (step : ∀ k < n, ∃ a ∈ A, ∃ b ∈ A, a*q (k+1) = b*q k) :
    q n * (q 0)⁻¹ ∈ (A⁻¹*A)^9 := by
  have h := suffix_path_nine bad hb hc hu sep
  have le : ∀ m ≥ n, q n * (q 0)⁻¹ ∈ (A⁻¹*A)^m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact contact_words q step
    | succ i _ ih =>
      obtain ⟨a,haa⟩ := ha
      rw [pow_succ']
      exact mem_mul.mpr ⟨_,mem_mul.mpr ⟨_,inv_mem_inv haa,_,haa,inv_mul_cancel a⟩,_,ih,one_mul _⟩
  exact le 9 h

#print axioms suffix_cells_two
#print axioms suffix_packing
#print axioms suffix_path_nine
#print axioms contact_words
#print axioms suffix_radius_nine
end Kourovka.«20.12»
