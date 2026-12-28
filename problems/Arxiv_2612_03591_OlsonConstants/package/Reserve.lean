/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rectangle
public import Middle

/-!
# A light initial segment extending the width up to the largest height
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E R : Finset G} {f : G → G × ℤ} {h L : ℕ}

theorem reserve_exists (nonzero : 0 < L) (heavy : (L : ℤ) ≤ weight E f) :
    ∃ R ⊆ E, ∃ i ∈ E, weight R f < L ∧ (L : ℤ) ≤ weight R f+(f i).2 ∧
      (∀ j ∈ R, (f j).2 ≤ (f i).2) ∧ (∀ j ∈ E \ R, (f i).2 ≤ (f j).2) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    have ne : E.Nonempty := by
      by_contra h
      have he : weight E f = 0 := by simp [weight,not_nonempty_iff_eq_empty.mp h]
      omega
    obtain ⟨x,hx,maxi⟩ := exists_max_image E (fun j => (f j).2) ne
    by_cases hi : (L : ℤ) ≤ weight (E.erase x) f
    · obtain ⟨R,sub,i,mem,wt,reach,lo,up⟩ := ih _ (erase_ssubset hx) hi
      refine ⟨R,sub.trans (erase_subset _ _),i,mem_of_mem_erase mem,wt,reach,lo,?_⟩
      intro j hj
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
      by_cases he : j = x
      · subst j
        exact maxi i (mem_of_mem_erase mem)
      exact up j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,hm⟩,hn⟩)
    have he : weight E f = weight (E.erase x) f+(f x).2 := by
      simpa only [insert_erase hx] using weight_insert (notMem_erase x E) f
    refine ⟨E.erase x,erase_subset _ _,x,hx,by omega,by omega,?_,?_⟩
    · exact fun j hj => maxi j (mem_of_mem_erase hj)
    · intro j hj
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
      have : j = x := by
        by_contra ne
        exact hn (mem_erase.mpr ⟨ne,hm⟩)
      rw [this]

omit [DecidableEq G] in
theorem reserve_size [Finite G] (box : Strip p A E f h L) (sub : R ⊆ E) :
    (R.card : ℤ)*R.card+h*R.card ≤ 2*h*weight R f := by
  have ha := sub.trans box.part
  have nn : ∀ i ∈ R, 0 ≤ (f i).2 := fun i hi => box.nn i (ha hi)
  have hp : Compatible p R f := fun i hi => box.diagram i (ha hi)
  have inj : Set.InjOn (fun i => (f i).1) R := fun _ h _ h' => box.inj (ha h) (ha h')
  have hz : zeros R f = 0 := by
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr (fun i hi => by have := box.tall _ (sub hi); omega)
  have cost := quadratic hp nn inj box.size rfl rfl
  rw [hz] at cost
  push_cast at cost
  nlinarith

omit [DecidableEq G] in
theorem enough_weight [Finite G] (box : Strip p A E f h L) : (L : ℤ) ≤ weight E f := by
  have pos : 0 < (h : ℤ) := by exact_mod_cast box.pos
  have low := reserve_size box (Subset.refl E)
  have large : (26 : ℤ) ≤ A.card := by exact_mod_cast box.base
  have thick : (A.card : ℤ) ≤ 2*E.card := by exact_mod_cast box.half
  have cap : (L : ℤ)*h < 2*A.card := by exact_mod_cast box.space
  apply le_of_mul_le_mul_left _ pos
  nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℤ) ≤ E.card by omega)
    (Int.natCast_nonneg E.card)]

theorem after_reserve [Finite G] (box : Rectangle p A E f h L) (high : 11 ≤ L ∨ L = 10 ∧ 48 ≤ h)
    (sub : R ⊆ E) (light : weight R f < L) :
    L*h+4*h+7 ≤ 2*(E \ R).card := by
  have ht := reserve_size box.toStrip sub
  have small : 10*R.card*R.card ≤ 26*A.card := by
    have cap : 10*(L : ℤ)*h < 13*A.card := by exact_mod_cast box.short
    have hh : 10*(R.card : ℤ)*R.card ≤ 26*A.card := by
      nlinarith [mul_le_mul_of_nonneg_left light.le (Int.natCast_nonneg h)]
    exact_mod_cast hh
  have large := box.large
  have hu := box.short
  rw [mul_assoc] at hu
  have hn := card_le_card sub
  have hR : R.card < L := by
    have wt := (weight_of_range R f 1 L (fun i hi =>
      ⟨box.tall _ (sub hi),box.hi _ (box.part (sub hi))⟩)).1
    rw [mul_one] at wt
    omega
  rw [card_sdiff_of_subset sub]
  rcases high with hl|⟨rfl,hh⟩
  · have hr := Nat.mul_le_mul_right h hl
    have size : 1000*R.card ≤ 115*A.card := by
      by_contra! drop
      nlinarith [Nat.mul_le_mul drop.le drop.le,Nat.mul_le_mul_right A.card large]
    have steps : 2*(A.card-E.card)+7 ≤ 105*A.card/1000 := by
      by_cases lo : h ≤ 47
      · have hb : 1000*(A.card-E.card) ≤ 35*A.card := by
          by_contra! drop
          nlinarith [box.small lo,Nat.mul_le_mul drop.le drop.le,
            Nat.mul_le_mul_right A.card large]
        omega
      have big : 407 ≤ A.card := by omega
      have hb : 1000*(A.card-E.card) ≤ 40*A.card := by
        by_contra! drop
        nlinarith [box.missing,Nat.mul_le_mul drop.le drop.le,
          Nat.mul_le_mul_right A.card big]
      omega
    by_cases tall : 22 ≤ h
    · have := Nat.mul_le_mul_left L tall
      omega
    by_cases mid : 16 ≤ h
    · have := Nat.mul_le_mul_left L mid
      omega
    omega
  · have rate : 1000*(A.card-E.card) ≤ 323*h := by
      by_contra! drop
      nlinarith [box.missing,Nat.mul_le_mul drop.le drop.le,Nat.mul_le_mul_right h hh]
    omega

#print axioms reserve_exists
#print axioms reserve_size
#print axioms enough_weight
#print axioms after_reserve

end Arxiv.«2612.03591».Threshold
