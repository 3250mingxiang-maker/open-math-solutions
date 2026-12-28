/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import overlap_data

/-!
# Kourovka 20.12. Upper bounds on intersections from disjoint suffix sets
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f : Alphabet →* G} {F : ℕ → Alphabet} {codes : List ℕ} {bins : List Bin}
variable {X Y M N : Finset Alphabet} {S' : Multiset Alphabet}

def SixCheck (X Y M N : Finset Alphabet) (F : ℕ → Alphabet)
    (bins : List Bin) (codes : List ℕ) (removed : Multiset Alphabet) : Prop :=
  crossWords X Y = binWords F bins + removed ∧
  removed.toFinset ⊆ (crossWords M N).toFinset ∧
  (∀ c ∈ codes, oneBase (c/8192%1048576)) ∧
  verifyCaps F (bins.flatMap binPairs) codes = true ∧
  excesses [] 2 bins = []

instance (X Y M N : Finset Alphabet) (F : ℕ → Alphabet)
    (bins : List Bin) (codes : List ℕ) (removed : Multiset Alphabet) :
    Decidable (SixCheck X Y M N F bins codes removed) := by
  unfold SixCheck
  infer_instance

theorem SixCheck.bound (ok : SixCheck X Y M N F bins codes S') (h2 : HasUniqueNProd 2 G)
    (off : Beyond (f wx) (f wy)) (sep : Disjoint (band (M.image f) b) (band (N.image f) a)) :
    #(band (Y.image f) a ∩ band (X.image f) b) ≤ 2 := by
  rw [inter_comm]
  apply (cross_bound f X Y a b).trans
  rw [ok.1,hits_add,disjoint_zero sep ok.2.1,add_zero]
  apply bin_limit (s := []) (by simp [Together])
  · exact axis_conflicts h2 off ok.2.2.1 ok.2.2.2.1
  rw [ok.2.2.2.2]
  simp [Rejects]

def sixSource := sixGrid wx wy
def sixTurn := sixGrid wx⁻¹ (wx⁻¹*wy)
def suffixWord (z : Alphabet) := alphabetB*{1,wy⁻¹*z}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem same_six_check :
    SixCheck sixSource sixSource (suffixWord 1) (suffixWord 1)
      sameSixKey sameSixBins sameSixProofs sameSixRemoved := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem turn_six_check :
    SixCheck sixTurn sixSource (suffixWord wx) (suffixWord 1)
      turnSixKey turnSixBins turnSixProofs turnSixRemoved := by
  decide +kernel

#print axioms SixCheck.bound
#print axioms same_six_check
#print axioms turn_six_check

end Kourovka.«20.12»
