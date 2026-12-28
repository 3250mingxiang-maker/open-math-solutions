/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PairSeeds

/-!
# Selecting two different heights with a large combined count
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] {q : ℕ} {p : G →+ ZMod q}
  {A E D : Finset G} {f : G → G × ℤ} {h L : ℕ}

theorem two_large_counts (I : Finset ℤ) (g : ℤ → ℕ) (many : 2 ≤ I.card)
    (size : I.card*(h+1) < 2*∑ w ∈ I, g w) :
    ∃ v ∈ I, ∃ w ∈ I, v ≠ w ∧ h+2 ≤ g v+g w := by
  by_contra! fail
  have point (v : ℤ) (hv : v ∈ I) :
      (I.card-2)*g v+(∑ w ∈ I, g w) ≤ (I.card-1)*(h+1) := by
    have le : ∑ w ∈ I.erase v, (g v+g w) ≤ ∑ _w ∈ I.erase v, (h+1) :=
      sum_le_sum (fun w hw => Nat.le_of_lt_succ
        (fail v hv w (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm))
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_erase_of_mem hv] at le
    rw [show I.card-1=I.card-2+1 by omega,add_mul,one_mul] at le
    rw [show I.card-1=I.card-2+1 by omega]
    have := sum_erase_add _ g hv
    omega
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,← mul_sum] at total
  have lt := Nat.mul_lt_mul_of_pos_left size (show 0 < I.card-1 by omega)
  set x := I.card-2 with hx
  rw [show I.card-1 = x+1 by omega,show I.card = x+2 by omega] at total lt
  nlinarith

theorem two_rows (box : Strip p A E f h L) (sub : D ⊆ E)
    (two : 2 ≤ L) (count : L*(h+1) < 2*D.card) :
    ∃ v : ℤ, 1 ≤ v ∧ v ≤ L ∧ ∃ w : ℤ, 1 ≤ w ∧ w ≤ L ∧ v ≠ w ∧
      h+2 ≤ (D.filter (fun i => (f i).2 = v)).card+(D.filter (fun i => (f i).2 = w)).card := by
  let I := Ioc 0 (L : ℤ)
  have inside (i : G) (hi : i ∈ D) : (f i).2 ∈ I :=
    mem_Ioc.mpr ⟨box.tall _ (sub hi),box.hi _ (box.part (sub hi))⟩
  have he : I.card = L := by simp [I]
  rw [card_eq_sum_card_fiberwise (f := fun i => (f i).2) inside] at count
  obtain ⟨v,hv,w,hw,ne,both⟩ := two_large_counts I
    (fun z => (D.filter (fun i => (f i).2 = z)).card)
    (by omega) (h := h) (by rw [he]; exact count)
  exact ⟨v,(mem_Ioc.mp hv).1,(mem_Ioc.mp hv).2,w,(mem_Ioc.mp hw).1,(mem_Ioc.mp hw).2,ne,both⟩

#print axioms two_large_counts
#print axioms two_rows

end Arxiv.«2612.03591».Threshold
