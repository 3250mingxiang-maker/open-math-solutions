/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FullRows
public import ZeroHeight
public import Seed

/-!
# Initial full rows for the three terminal forms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} {A : Finset G} {f : G → G × ℤ} {h u : ℕ}

theorem has_entry (data : FullRows A f h u) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ u) :
    ∃ i ∈ A, (f i).2 = j := by
  obtain ⟨i,hi⟩ := card_pos.mp ((row_size data lo hi).symm ▸ data.pos :
    0 < (row A f j).card)
  exact ⟨i,row_mem hi⟩

variable [AddCommGroup G] [DecidableEq G] {q : ℕ} {p : G →+ ZMod q}

theorem trivial_start (one : Nat.card p.ker = 1) (hp : Compatible p A f)
    (data : FullRows A f h u) :
    ∃ S ⊆ A, weight S f = 10 ∧ Wide p S f 10 := by
  have hu := through_four data
  obtain ⟨i,hi,ei⟩ := has_entry data 1 (by decide) (by omega)
  obtain ⟨j,hj,ej⟩ := has_entry data 2 (by decide) (by omega)
  obtain ⟨k,hk,ek⟩ := has_entry data 3 (by decide) (by omega)
  obtain ⟨l,hl,el⟩ := has_entry data 4 (by decide) (by omega)
  norm_num at ei ej ek el
  have s : ({l,k,j,i} : Finset G) ⊆ A := insert_subset hl (insert_subset hk
    (insert_subset hj (singleton_subset_iff.mpr hi)))
  have h₁ : j ∉ ({i} : Finset G) := by
    intro he
    rw [mem_singleton.mp he] at ej
    omega
  have h₂ : k ∉ ({j,i} : Finset G) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> omega
  have h₃ : l ∉ ({k,j,i} : Finset G) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl) <;> omega
  refine ⟨_,s,?_,consecutive_four one (fun x hx => hp x (s hx)) h₁ h₂ h₃ ei ej ek el⟩
  rw [weight_insert h₃,weight_insert h₂,weight_insert h₁]
  simp [weight,ei,ej,ek,el]

omit [DecidableEq G] in
theorem row_weight (A : Finset G) (f : G → G × ℤ) :
    weight (row A f 1) f = (row A f 1).card := by
  change AddMonoidHom.snd G ℤ (∑ i ∈ row A f 1, f i) = _
  rw [map_sum,sum_congr rfl (show ∀ i ∈ row A f 1, AddMonoidHom.snd G ℤ (f i) = 1 from
    fun i hi => by simpa using (row_mem hi).2),sum_const]
  simp

theorem two_start (hp : Compatible p A f) (data : FullRows A f h u) (many : 2 ≤ h)
    (filled : Fills p (ground A f) f 0 0) :
    ∃ S ⊆ A, weight S f = 2 ∧ Complete p S f 2 := by
  have size := row_size data (v := 1) le_rfl (by have := through_four data; omega)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (row A f 1).card by omega)
  obtain ⟨hai,ei⟩ := row_mem hi
  obtain ⟨haj,ej⟩ := row_mem hj
  norm_num at ei ej
  have fi : i ∉ ground A f := by simp [ground,ei]
  have fj : j ∉ insert i (ground A f) := by simp [ground,ej,ne.symm]
  refine ⟨_,insert_subset haj (insert_subset hai (show ground A f ⊆ A from filter_subset _ _)),
    ?_, two_ones filled fi fj (hp i hai) (hp j haj) ei ej⟩
  rw [weight_insert fj,weight_insert fi,ground_weight,ej,ei]
  decide

theorem middle_start [Finite G] (hk : h = Nat.card p.ker) (data : FullRows A f h u)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (sat : h/2 = zeros A f) (prime : h.Prime) :
    ∃ S ⊆ A, weight S f = h ∧ Covers p S f 1 ((h : ℤ)-1) := by
  have hsize : (row A f 1).card = h :=
    row_size data le_rfl (by have := through_four data; omega)
  have sub : row A f 1 ⊆ A := fun _ hi => (row_mem hi).1
  obtain ⟨hp,_,_,R,_,eq⟩ := align
  have hu : ∀ i ∈ row A f 1, (f i).2 = 1 := fun _ hi => by simpa using (row_mem hi).2
  have inj : Set.InjOn (fun i => (f i).1) (row A f 1) := by
    rw [eq]
    exact fun _ hi _ hj => injective_signs ha R (sub hi) (sub hj)
  have full := prime_level (p := p) (fun i hi => hp i (sub hi)) hu inj (hsize.trans hk)
    (by rwa [hsize])
  rw [hsize] at full
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (ground A f).card by
    rw [ground_card,← sat]; have := prime.two_le; omega)
  obtain ⟨ha,hz⟩ := mem_filter.mp hi
  have fresh : i ∉ row A f 1 := fun h => one_ne_zero ((hu i h).symm.trans hz)
  have zero : p (f i).1 = 0 := by rw [hp i ha,hz,Int.cast_zero]
  exact ⟨_,insert_subset ha sub,by rw [weight_insert fresh,hz,row_weight,hsize,add_zero],
    kernel_shift full fresh zero hz⟩

#print axioms has_entry
#print axioms trivial_start
#print axioms row_weight
#print axioms two_start
#print axioms middle_start

end Arxiv.«2612.03591».Threshold
