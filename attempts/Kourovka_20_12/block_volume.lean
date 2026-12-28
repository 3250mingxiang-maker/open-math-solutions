/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import internal_losses
public import tone_volume

/-!
# Kourovka 20.12. Splitting a product into two blocks with disjoint suffixes
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {x y u v w : G} {C : Finset G} {A B P Q X Y : Finset Alphabet}
variable {M N : Multiset Alphabet} {m n : ℕ} {S T : List Alphabet} {s t : List ℕ}

def glue (f : Alphabet →* G) (v : G) (P Q : Finset Alphabet) :=
  P.image f ∪ band (Q.image f) v

def suffixApart (f : Alphabet →* G) (v : G) (P Q : Finset Alphabet) : Prop :=
  Disjoint ((alphabetB*P).image f) (band ((alphabetB*Q).image f) v)

def thinCross (P Q A B : Finset Alphabet) :=
  (crossWords B A).filter fun z => z ∉ (alphabetB*Q)⁻¹ * (alphabetB*P)

theorem glue_mul (f : Alphabet →* G) (v : G) (P Q X : Finset Alphabet) :
    X.image f * glue f v P Q = glue f v (X*P) (X*Q) := by
  rw [glue,mul_union,mul_band,glue,image_mul,image_mul]

theorem suffix_separated (h : #(({1,f wx,f wy} : Finset G)*glue f v P Q) = 12)
    (k : #(alphabetB*P) + #(alphabetB*Q) = 12) : suffixApart f v P Q := by
  have e : alphabetB.image f = {1,f wx,f wy} := by simp [alphabetB]
  rw [← e,glue_mul,glue] at h
  have a : #((alphabetB*P).image f) ≤ #(alphabetB*P) := card_image_le
  have b : #((alphabetB*Q).image f) ≤ #(alphabetB*Q) := card_image_le
  have n := card_union_le ((alphabetB*P).image f) (band ((alphabetB*Q).image f) v)
  apply card_union_eq_card_add_card.mp
  rw [card_band] at n ⊢
  omega

theorem suffixApart.cross (d : suffixApart f v P Q) (A B : Finset Alphabet) :
    #(band (B.image f) v ∩ A.image f) ≤ hits f v (thinCross P Q A B) := by
  have a := cross_bound f B A 1 v
  rw [band_one,inv_one,mul_one] at a
  have r : Disjoint (band ((alphabetB*P).image f) 1) (band ((alphabetB*Q).image f) v) := by
    rw [band_one];exact d
  apply a.trans
  apply le_of_eq
  unfold thinCross hits
  rw [Multiset.countP_filter]
  apply Multiset.countP_congr rfl
  intro p _
  exact propext ⟨fun e => ⟨e,avoid_quotients r _ (by rw [e,inv_one,mul_one])⟩,And.left⟩

theorem suffixApart.volume (d : suffixApart f v P Q) (A B : Finset Alphabet) :
    #(A.image f) + #(B.image f) ≤ #(glue f v A B) + hits f v (thinCross P Q A B) := by
  have h := card_union_add_card_inter (A.image f) (band (B.image f) v)
  rw [inter_comm,card_band] at h
  rw [glue,← h]
  exact Nat.add_le_add_left (d.cross A B) _

theorem suffixApart.loss (sep : suffixApart f v P Q) (h2 : HasUniqueNProd 2 G)
    (d : Directions (f wx) (f wy))
    (a : LossCheck A m M S s) (b : LossCheck B n N T t) :
    m+n ≤ #(glue f v A B) + hits f v (thinCross P Q A B) + hits f 1 M + hits f 1 N := by
  have i := a.lower h2 d
  have j := b.lower h2 d
  have k := sep.volume A B
  omega

theorem no_internal (f : Alphabet →* G) : hits f 1 0 = 0 := by simp [hits]

theorem image_five (f : Alphabet →* G) (a b : Alphabet) :
    (fiveGrid a b).image f = fiveGrid (f a) (f b) := by
  simp [fiveGrid]

theorem glue_five (f : Alphabet →* G) (v : G) (P Q : Finset Alphabet) (a b : Alphabet) :
    fiveGrid (f a) (f b) * glue f v P Q =
      glue f v (fiveGrid a b * P) (fiveGrid a b * Q) := by
  rw [← image_five,glue_mul]

#print axioms glue_mul
#print axioms suffix_separated
#print axioms suffixApart.cross
#print axioms suffixApart.volume
#print axioms suffixApart.loss
#print axioms no_internal
#print axioms image_five
#print axioms glue_five

end Kourovka.«20.12»
