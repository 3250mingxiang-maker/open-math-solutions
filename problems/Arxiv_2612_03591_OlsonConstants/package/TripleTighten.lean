/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Price
public import Triples

/-!
# Starting at height three with the actual number of missing positions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A B S : Finset G}
  {f : G → G × ℤ} {i : G} {m h a r R u z P j J : ℕ}

theorem moved_triple {d w e : ℕ} (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J)
    (space : r+J+e+z ≤ u*h+1) (count : (u+(R-r))*h ≤ e+w+z)
    (height : d ≤ R+j) : d ≤ w+1 := by
  rw [add_mul] at count
  have := Nat.le_mul_of_pos_right (R-r) pos
  omega

theorem early_triple {d w e : ℕ} (pos : 0 < h) (early : e+z+2 ≤ 2*h)
    (tall : 3 ≤ d) (count : (d-1)*h ≤ e+w+z) : d ≤ w+1 := by
  have le := Nat.le_mul_of_pos_right (d-3) pos
  rw [show d-1 = d-3+2 by omega,add_mul] at count
  omega

theorem triple_insert (test : tripleTest m h a r J u z = true)
    (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (sparse : Dense A f h 1 (J/(r-1))) (dense : Dense A f h (u+(R-r)) z)
    (nn : ∀ i ∈ A, 0 ≤ (f i).2) (sb : S ⊆ B) (ba : B ⊆ A)
    (row : ∀ i ∈ S, (f i).2 = 1) (num : S.card = h/2+4)
    (next : Next A B f i) : (f i).2 ≤ weight B f-weight S f+1 := by
  simp only [tripleTest,decide_eq_true_eq] at test
  obtain ⟨first,early,space,_⟩ := test
  let d := ht f i
  let w := (added B f S).card
  have inc : (w : ℤ) ≤ weight B f-weight S f := added_positive nn sb ba row
  have le : (f i).2 ≤ d := by unfold d ht; omega
  suffices d ≤ w+1 by omega
  by_cases tiny : d ≤ 1
  · omega
  by_cases high' : u+(R-r) < d
  · have width : (u+(R-r))*h ≤ h/2+4+w+z := by
      have b : Packing.low (exterior A f) (ht f) (u+(R-r)) ≤ S.card + w := preceding next high'
      unfold Dense at dense
      omega
    exact moved_triple pos low fit space width (show d ≤ R+j from chart_bound chart i next.1)
  by_cases two : d = 2
  · have b : Packing.low (exterior A f) (ht f) 1 ≤ S.card + w := preceding next
      (show 1 < d by omega)
    unfold Dense at sparse
    omega
  have b : Packing.low (exterior A f) (ht f) (d-1) ≤ S.card + w :=
    preceding next (show d-1 < d by omega)
  have count := chart_upto chart dense (show d-1 ≤ u+(R-r) by omega)
  exact early_triple pos early (by omega : 3 ≤ d) (by omega)

variable [Fintype G] {q : ℕ} {p : G →+ ZMod q}

theorem triple_tighten (test : tripleTest m h a r J u z = true)
    (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (sparse : Dense A f h 1 (J/(r-1))) (dense : Dense A f h (u+(R-r)) z)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f) (ha' : zeros A f ≤ a) (le : m ≤ A.card) :
    Covers p A f 3 (weight A f-3) := by
  have pass := test
  simp only [tripleTest,decide_eq_true_eq] at pass
  obtain ⟨first,_,_,enough⟩ := pass
  have enough_first : h/2+4+1 ≤ h := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1) first
  obtain ⟨hp,nn,_,I,hr,eq⟩ := align
  have nn' : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (nn i hi).1
  have inj : Set.InjOn f A := by
    intro i hi j hj e
    apply injective_signs ha I hi hj
    rw [← eq]
    exact congrArg Prod.fst e
  have count := band_count chart sparse (show 0+1 ≤ 1 by decide)
  obtain ⟨S,ss,size⟩ := exists_subset_card_eq
    (show h/2+4 ≤ (band A f 0 1).card by omega)
  have sa : S ⊆ A := ss.trans (filter_subset _ _)
  have row (i : G) (hi : i ∈ S) : (f i).2 = 1 := by
    have h := (band_bounds (ss hi)).2
    omega
  have seed : Covers p S f 3 3 := by
    simpa using triple_cover onto (fun i hi => hp i (sa hi))
      (fun _ hi _ hj => inj (sa hi) (sa hj)) row (by omega)
  let H := fun B => Covers p B f 3 (3+(weight B f-weight S f))
  have init : H S := by simpa [H] using seed
  have result : H A := by
    apply restore_ordered (f := f) H sa init
    intro B sb ba old i next
    have room := triple_insert test pos low fit chart sparse dense nn' sb ba row size next
    have new := Coverage.extend old next.2.1 (hp i next.1) (by omega)
    unfold H
    rw [weight_insert next.2.1,add_sub_right_comm,← add_assoc]
    exact new
  have cost := (weight_of_range S f 1 1 (fun i hi => ⟨(row i hi).ge,(row i hi).le⟩)).2
  have mid : (A.card : ℤ)-zeros A f ≤ weight A f := by
    have low : (exterior A f).card ≤ ∑ i ∈ exterior A f, ht f i := by
      simpa using sum_le_sum (s := exterior A f)
        (fun i hi => (show 1 ≤ ht f i from positive_ht _ hi))
    have top := exterior_count nn'
    rw [weight_exterior nn']
    omega
  exact finish_seed result hp (by change weight A f ≤ _; omega)

#print axioms moved_triple
#print axioms early_triple
#print axioms triple_insert
#print axioms triple_tighten

end Arxiv.«2612.03591».Threshold
