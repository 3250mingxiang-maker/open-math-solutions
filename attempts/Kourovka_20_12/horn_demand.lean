/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_initial

/-!
# Kourovka 20.12. Every possible partner for each demanded position
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {a b c h p x y u v w : G} {Z : WordBook} {M V : ℕ → ℕ}
variable {i j k l n m r s t : ℕ} {z : Bool}

variable {U E : Alphabet} {I R : ℕ → ℕ}

def axisApart (U E : Alphabet) (t : ℕ) : Bool :=
  decide (oneBase (t/8192) ∧ turnRel (U * E⁻¹) (t%128) = testShift (banned (t/8192)) (t/128%64))

theorem axisApart_ne (d : ParallelGrid f z) (e : axisApart U E t = true) : f U ≠ f E := by
  intro h
  unfold axisApart at e
  obtain ⟨ok,eq⟩ := of_decide_eq_true e
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← turnRel_eval _ (t%128),eq,testShift_eval] at h
  exact axis_banned d.up d.beyond ok h

/-- For each second position there are four options. It can be the same
position, give a literal of the cover, contradict a checked negative unit,
or violate the single-axis restriction. -/
def mateReason (z : Bool) (Z : WordBook) (M : ℕ → ℕ) (n m i j k s : ℕ) : Bool :=
  let U := slotWord z j
  let E := slotWord z i
  let id := s%4096
  if k=0 then decide (j=i) else if k=1 then
    hasBits (posBit id) m && pairMatch U E (Z.term id) (s/4096)
  else if k=2 then
    knownUnit M 29 n id (s/16777216) && pairMatch U E (Z.term id) (s/4096%4096)
  else axisApart U E s

theorem mateReason_sound (d : ParallelGrid f z) (h : ForbidRange (OffLit (Z.rel f)) M 29 n)
    (ok : mateReason z Z M n m i j k s = true) (ne : j ≠ i)
    (eq : f (slotWord z j) = f (slotWord z i)) : MaskBan (OffLit (Z.rel f)) m := by
  intro bad
  unfold mateReason at ok
  dsimp only at ok
  split at ok
  · exact ne (of_decide_eq_true ok)
  split at ok
  · obtain ⟨has,e⟩ := (Bool.and_eq_true _ _).mp ok
    exact posBit_off (bad.has has) ((pairMatch_iff d.up e).mp eq)
  split at ok
  · obtain ⟨unit,e⟩ := (Bool.and_eq_true _ _).mp ok
    exact knownUnit_neq h unit ((pairMatch_iff d.up e).mp eq)
  exact axisApart_ne d ok eq

def demandLine (z : Bool) (Z : WordBook) (M I R : ℕ → ℕ) (n r : ℕ) : Bool :=
  segment (fun j =>
    let code := R ((r-1)*60+j)
    mateReason z Z M n (M r) (I r) j (code%4) (code/4)) 0 60

theorem demandLine_sound (d : ParallelGrid f z) (h : ForbidRange (OffLit (Z.rel f)) M 29 n)
    (ok : segment (demandLine z Z M I R n) 1 28 = true) :
    ForbidRange (OffLit (Z.rel f)) M 1 28 := by
  intro r lo hi
  have all := segment_at ok lo hi
  rw [demandLine] at all
  obtain ⟨j,hj,ne,eq⟩ := d.mate (I r)
  have e := segment_at all (Nat.zero_le j) hj
  exact mateReason_sound d h e ne eq

theorem seed_sound (d : ParallelGrid f z) (a : anchorTest Z M = true)
    (b : segment (seedLine z Z M V) 29 n = true)
    (c : segment (demandLine z Z M I R n) 1 28 = true) :
    ForbidRange (OffLit (Z.rel f)) M 0 (29+n) := by
  have h := seedLine_sound d b
  exact ((anchorTest_sound f a).chain (demandLine_sound d h c)).chain h

#print axioms axisApart_ne
#print axioms mateReason_sound
#print axioms demandLine_sound
#print axioms seed_sound

end Kourovka.«20.12»
