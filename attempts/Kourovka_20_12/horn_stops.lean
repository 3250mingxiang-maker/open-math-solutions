/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_frames
public import horn_grid
public import single_axis

/-!
# Kourovka 20.12. The excluded relators in the two parallel grids
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {a b c u v p q : Alphabet} {n m i j k l r t x y : ℕ}
variable {A B C : Finset G} {D : Tape}

/-- The hypotheses needed for all four kinds of excluded relator. -/
structure ParallelData (f : Alphabet →* G) (C : Finset G) : Prop where
  layers : TwoLayers (f wx) (f wy) (f wu) C
  bound : #C ≤ 5
  beyond : Beyond (f wx) (f wy)

theorem TwoLayers.normal {x y u : G} (d : TwoLayers x y u C) :
    Normal43 {1,x⁻¹,u,u*x⁻¹} x y u C := by
  refine ⟨d.up,d.bad,d.full,d.size,d.last,by simp,by simp,?_⟩
  rw [← four_ordered]
  apply mul_subset_mul (Subset.refl _)
  simp

def siteWord (i : ℕ) : Alphabet :=
  if i=0 then 1 else if i=1 then wx else if i=2 then wy else if i=3 then wx⁻¹ else wx⁻¹*wy

theorem siteWord_mem (f : Alphabet →* G) (i : ℕ) :
    f (siteWord i) ∈ fiveGrid (f wx) (f wy) := by
  unfold siteWord
  split_ifs <;> simp [fiveGrid]

/-- Low bits prescribe the signs of the last steps. -/
def pathWord : ℕ → ℕ → Alphabet
  | 0,k => signWord k wu
  | n+1,k => pathWord n (k/4) * signWord (k/2) wx * signWord k wu

omit [DecidableEq G] in
theorem signedWord (f : Alphabet →* G) (a : G) (b : Alphabet) (k : ℕ) :
    SignedStep (f b) a (a*f (signWord k b)) := by
  unfold SignedStep signWord
  split
  · exact .inl rfl
  exact .inr (by rw [map_inv])

omit [DecidableEq G] in
theorem pathWord_path (f : Alphabet →* G) (i k : ℕ) :
    AltPath (f wu) (f wx) 1 (f (pathWord i k)) := by
  induction i generalizing k with
  | zero =>
    apply AltPath.first
    simpa only [one_mul,pathWord] using signedWord f 1 wu k
  | succ i ih =>
    rw [pathWord,map_mul,map_mul]
    exact .extend (ih _) (signedWord f _ _ _) (signedWord f _ _ _)

def boundaryRel (t : ℕ) : Alphabet :=
  if t%2 = 0 then wu * siteWord (t/2%8) * (siteWord (t/16%8))⁻¹
  else pathWord (t/2%16) (t/512) * signWord (t/32) (siteWord (t/64%8))

theorem ParallelData.boundary_ne (h : ParallelData f C) (t : ℕ) :
    f (boundaryRel t) ≠ 1 := by
  unfold boundaryRel
  split
  · rw [map_mul,map_mul,map_inv,Ne,mul_inv_eq_one]
    exact (h.layers.grid_ne h.bound (siteWord_mem _ _) (siteWord_mem _ _)).symm
  rw [map_mul]
  have e := h.layers.avoid_end h.bound (pathWord_path f (t/2%16) (t/512))
    (siteWord_mem f (t/64%8))
  unfold signWord
  split
  · exact e.1
  rw [map_inv,Ne,mul_inv_eq_one]
  simpa only [one_mul] using e.2.symm

/-- Low flag for the unconditional rules. For an axial witness, the
remaining fields are the orientation and shape code of the axial test.
The other flag selects a rotated grid or alternating-path relator. -/
def noRel (D : Tape) (k : ℕ) : Bool :=
  let t := k/2
  if k%2=0 then decide (oneBase (t/8192) ∧
    turnRel D.word (t%128) = testShift (banned (t/8192)) (t/128%64))
  else decide (turnRel (boundaryRel (t/128)) (t%128) = D.word)

theorem noRel_sound (h : ParallelData f C) (e : noRel D k = true) : f D.word ≠ 1 := by
  intro u
  unfold noRel at e
  dsimp only at e
  split at e
  · obtain ⟨ok,eq⟩ := of_decide_eq_true e
    have v := (turnRel_eval (f := f) D.word (k/2%128)).mpr u
    rw [eq,testShift_eval] at v
    exact axis_banned h.layers.up h.beyond ok v
  rw [← of_decide_eq_true e,turnRel_eval] at u
  exact h.boundary_ne _ u

def WordBook.stopLine (Z : WordBook) (V : ℕ → ℕ) (i : ℕ) : Bool :=
  bif Nat.beq (Z.scope i) 3 then noRel (Z.stop i) (V i)
  else frameTest (Z.scope i) (Z.stop i) (V i)

theorem WordBook.stop_sound {Z : WordBook} {V : ℕ → ℕ} (h : ParallelData f C)
    (ok : segment (Z.stopLine V) 0 Z.count = true) : Z.valid f := by
  intro i hi
  have e := segment_at ok (Nat.zero_le i) (by simpa using hi)
  rw [WordBook.stopLine] at e
  cases h' : Nat.beq (Z.scope i) 3 <;> rw [h'] at e
  · exact frameTest_sound h.layers.normal e
  exact fun _ => noRel_sound h e

#print axioms TwoLayers.normal
#print axioms siteWord_mem
#print axioms signedWord
#print axioms pathWord_path
#print axioms ParallelData.boundary_ne
#print axioms noRel_sound
#print axioms WordBook.stop_sound

end Kourovka.«20.12»
