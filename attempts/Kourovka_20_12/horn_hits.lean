/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_watch

/-!
# Kourovka 20.12. Decoding collisions at protected positions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {a b c h p x y u v w : G} {Z : WordBook} {M V : ℕ → ℕ}
variable {i j k l n m r s t : ℕ} {z : Bool}

variable {U E R : Alphabet} {D : Tape}

def pairMatch (U V : Alphabet) (D : Tape) (t : ℕ) : Bool :=
  decide (turnRel (U * V⁻¹) (t%128) = D.word^(t/128+1))

theorem pairMatch_iff (h2 : HasUniqueNProd 2 G) (e : pairMatch U E D t = true) :
    f U = f E ↔ f D.word = 1 := by
  unfold pairMatch at e
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← turnRel_eval _ (t%128),
    of_decide_eq_true e,map_pow]
  constructor
  · exact fun h => by_contra fun ne => positive_power_ne h2 ne (Nat.zero_lt_succ _) h
  intro h
  rw [h,one_pow]

theorem ParallelGrid.level_inj (d : ParallelGrid f z) (hi : i < 2) (hj : j < 2)
    (e : f (levelWord i) = f (levelWord j)) : i=j := by
  have ne := d.data.layers.une
  interval_cases i <;> interval_cases j <;> simp_all [levelWord,ne.symm]

theorem ParallelGrid.watch_hit (d : ParallelGrid f z) (h : Watch f z t) (hi : i < 60)
    (e : f (slotWord z i) = f (watchWord z t)) :
    i/15/2 = t%2 ∧ i%5 ∈ watchCols (t/2) := by
  rw [slotWord,rowLetter,map_mul,map_mul,map_mul] at e
  obtain ⟨r,c⟩ := h _ (levelWord_mem f _) _ (offsetWord_mem f _)
    _ (middleLetter_mem f _) _ (lastLetter_mem f _ _) e
  obtain ⟨j,hj,eq⟩ := mem_image.mp c
  have same := d.col_inj (watchCols_lt hj) (Nat.mod_lt i (by decide)) eq
  exact ⟨d.level_inj (by omega) (by omega) r,same ▸ hj⟩

def blocksWatch (z : Bool) (t i : ℕ) (D : Tape) (s : ℕ) :=
  decide (i < 60 ∧ ¬ (i/15/2 = t%2 ∧ i%5 ∈ watchCols (t/2))) &&
    pairMatch (slotWord z i) (watchWord z t) D s

theorem blocksWatch_sound (d : ParallelGrid f z) (ok : blocksWatch z t i D s = true)
    (e : f D.word = 1) : ¬ Watch f z t := by
  simp only [blocksWatch,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact fun h => ok.1.2 (d.watch_hit h ok.1.1 ((pairMatch_iff d.up ok.2).mpr e))

def colMatch (z : Bool) (i j : ℕ) (D : Tape) (s : ℕ) :=
  decide (i<5 ∧ j<5 ∧ i≠j) && pairMatch (lastLetter z i) (lastLetter z j) D s

theorem colMatch_sound (d : ParallelGrid f z) (ok : colMatch z i j D s = true) :
    f D.word ≠ 1 := by
  simp only [colMatch,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact fun e => ok.1.2.2 (d.col_inj ok.1.1 ok.1.2.1 ((pairMatch_iff d.up ok.2).mpr e))

#print axioms pairMatch_iff
#print axioms ParallelGrid.level_inj
#print axioms ParallelGrid.watch_hit
#print axioms blocksWatch_sound
#print axioms colMatch_sound

end Kourovka.«20.12»
