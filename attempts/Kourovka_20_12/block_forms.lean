/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import block_volume

/-!
# Kourovka 20.12. The two-block models of the four configurations in the free group
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {x y u v w : G} {C : Finset G} {A B P Q X Y : Finset Alphabet}
variable {M N : Multiset Alphabet} {m n : ℕ} {S T : List Alphabet} {s t : List ℕ}

def dThree : Finset Alphabet := {1,wd,wd*wd}
def dFour : Finset Alphabet := {1,wd,wd*wd,wd*(wd*wd)}
def fThree : Finset Alphabet := {1,wd,wx⁻¹}
def fFour : Finset Alphabet := {1,wd,wx⁻¹*wy*wx⁻¹,wx⁻¹}
def smallPair : Finset Alphabet := {1,wd}
def smallPoint : Finset Alphabet := {1}

theorem glue_d_three (f : Alphabet →* G) (v : G) :
    chainThree (f wx) (f wy) v = glue f v dThree smallPair := by
  ext t
  simp [chainThree,glue,dThree,smallPair,band,wd]
  tauto

theorem glue_d_four (f : Alphabet →* G) (v : G) :
    chainFour (f wx) (f wy) v = glue f v dFour smallPoint := by
  ext t
  simp [chainFour,glue,dFour,smallPoint,band,wd]

theorem glue_f_three (f : Alphabet →* G) (v : G) :
    forkThree (f wx) (f wy) v = glue f v fThree smallPair := by
  ext t
  simp [forkThree,glue,fThree,smallPair,band,wd]
  tauto

theorem glue_f_four (f : Alphabet →* G) (v : G) :
    forkFour (f wx) (f wy) v = glue f v fFour smallPoint := by
  ext t
  simp [forkFour,glue,fFour,smallPoint,band,wd]

def wL := fiveGrid wx wy
def wR := fiveGrid wy wx

def joinWords (P Q X : Finset Alphabet) := thinCross P Q (X*P) (X*Q)

def lightA (z : Alphabet) := tint z (paleBase wx wy) (darkBase wx wy)
def darkA (z : Alphabet) := tint z (darkBase wx wy) (paleBase wx wy)
def lightB (z : Alphabet) := tint z (palePair wx wy) (darkPair wx wy)
def darkB (z : Alphabet) := tint z (darkPair wx wy) (palePair wx wy)

def tintedWords (z : Alphabet) :=
  thinCross fThree smallPair (lightA z) (lightB z) + thinCross fThree smallPair (darkA z) (darkB z)

theorem tint_image (f : Alphabet →* G) (z : Alphabet) (P Q : Finset Alphabet) :
    (tint z P Q).image f = tint (f z) (P.image f) (Q.image f) := by
  rw [tint,image_union,image_mul,image_singleton,map_inv,tint]

theorem tones_glue (f : Alphabet →* G) (z : Alphabet) (v : G) :
    tones (f z) (f wx) (f wy) v =
      #(glue f v (lightA z) (lightB z)) + #(glue f v (darkA z) (darkB z)) := by
  simp only [tones,paleInputs,darkInputs,tint_split,glue,lightA,lightB,darkA,darkB,
    tint_image,paleBase,darkBase,palePair,darkPair,image_insert,image_singleton,
    map_mul,map_one,map_inv]

set_option maxHeartbeats 4000000 in
theorem block_counts :
    #(alphabetB*dThree) + #(alphabetB*smallPair) = 12 ∧
    #(alphabetB*dFour) + #(alphabetB*smallPoint) = 12 ∧
    #(alphabetB*fThree) + #(alphabetB*smallPair) = 12 ∧
    #(alphabetB*fFour) + #(alphabetB*smallPoint) = 12 := by decide +kernel

#print axioms glue_d_three
#print axioms glue_d_four
#print axioms glue_f_three
#print axioms glue_f_four
#print axioms tint_image
#print axioms tones_glue
#print axioms block_counts

end Kourovka.«20.12»
