/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import singlecheck

/-!
# Kourovka 20.12. Four certificates for the three possible trees
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {A B C E : Finset Alphabet} {p q w : Alphabet} {a : G}
variable {T : List (Alphabet × ℕ)}

def treeA : Finset Alphabet := {1,wx⁻¹,wy*wx,wy}
def treeC (b c : Alphabet) : Finset Alphabet := {1,wy⁻¹,wd,wy⁻¹*b,wd*c}

def balancedWords : List (Alphabet × ℕ) :=
  [(1,253953),(wx⁻¹,147459),
   (wx⁻¹*wy⁻¹,8364033),(wx⁻¹*wy⁻¹*wy⁻¹*wx,8216583),
   (wx⁻¹*wy⁻¹*wx,376833),(wx⁻¹*wy⁻¹*wx*wy⁻¹,622593),
   (wx⁻¹*wy,188416),(wy⁻¹,499713),
   (wy⁻¹*wy⁻¹*wx,8634373),(wy⁻¹*wx,163845),
   (wy⁻¹*wx*wy⁻¹,8634371),(wx,172032),
   (wx*wy⁻¹,163843),(wx*wy⁻¹*wy⁻¹*wx,251830272),
   (wx*wy⁻¹*wx,8093697),(wx*wy⁻¹*wx*wy⁻¹,409607),
   (wy,8193),(wy*wx,16389),
   (wy*wx*wy⁻¹,172034),(wy*wx*wy⁻¹*wy⁻¹*wx,8093705),
   (wy*wx*wy⁻¹*wx,262149),(wy*wx*wy⁻¹*wx*wy⁻¹,8093699),
   (wy*wx*wx,180227),(wy*wx*wx*wy⁻¹,114693),
   (wy*wx*wx*wy⁻¹*wy⁻¹*wx,360453),(wy*wx*wx*wy⁻¹*wx,8085506),
   (wy*wx*wx*wy⁻¹*wx*wy⁻¹,385035),(wy*wx*wy,2)]

set_option maxHeartbeats 2000000 in
theorem balanced_table : SingleTest treeA alphabetB (treeC wd wy⁻¹)
    (wy*wy) (1) ∅ balancedWords := by
  decide +kernel

def longRightWords : List (Alphabet × ℕ) :=
  [(1,253953),(wx⁻¹,147459),
   (wx⁻¹*wy⁻¹,8364033),(wx⁻¹*wy⁻¹*wy⁻¹*wx,8216583),
   (wx⁻¹*wy⁻¹*wx,376833),(wx⁻¹*wy,188416),
   (wy⁻¹,499713),(wy⁻¹*wy⁻¹*wx,8634373),
   (wy⁻¹*wx,163845),(wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,15958019),
   (wx,172032),(wx*wy⁻¹,163843),
   (wx*wy⁻¹*wy⁻¹*wx,251830272),(wx*wy⁻¹*wx,8093697),
   (wx*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,8077319),(wy,8193),
   (wy*wx,16389),(wy*wx*wy⁻¹,172034),
   (wy*wx*wy⁻¹*wy⁻¹*wx,8093705),(wy*wx*wy⁻¹*wx,262149),
   (wy*wx*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,8372233),(wy*wx*wx,180227),
   (wy*wx*wx*wy⁻¹,114693),(wy*wx*wx*wy⁻¹*wy⁻¹*wx,360453),
   (wy*wx*wx*wy⁻¹*wx,8085506),(wy*wx*wx*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,8224773),
   (wy*wx*wy,2)]

set_option maxHeartbeats 2000000 in
theorem longRight_table : SingleTest treeA alphabetB (treeC wd (wy⁻¹*wd))
    (wy*wy) (1) {wx⁻¹*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx} longRightWords := by
  decide +kernel

def longRightAgainWords : List (Alphabet × ℕ) :=
  [(1,16385),(wx⁻¹,8195),
   (wx⁻¹*wy⁻¹,253955),(wx⁻¹*wy⁻¹*wy⁻¹*wx,163849),
   (wx⁻¹*wy⁻¹*wx,172036),(wx⁻¹*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,251830276),
   (wy⁻¹,172036),(wy⁻¹*wy⁻¹*wx,8093701),
   (wy⁻¹*wx,262145),(wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,8372229),
   (wx,180229),(wx*wy⁻¹,114689),
   (wx*wy⁻¹*wy⁻¹*wx,360449),(wx*wy⁻¹*wx,8085512),
   (wx*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,8224769),(wy,70411709808643),
   (wy*wx,98310),(wy*wx*wy⁻¹,8290313),
   (wy*wx*wy⁻¹*wy⁻¹*wx,862197512871948),(wy*wx*wy⁻¹*wx,679937),
   (wy*wx*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,1003072440172560),(wy*wx*wx,368642),
   (wy*wx*wx*wy⁻¹,299110120742920),(wy*wx*wx*wy⁻¹*wy⁻¹*wx,862335447261197),
   (wy*wx*wx*wy⁻¹*wx,131496172331666219026),(wy*wx*wx*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx,1003209879371792),
   (wy*wx*wy,155648),(wy*wy,188417)]

set_option maxHeartbeats 2000000 in
theorem longRightAgain_table : SingleTest treeA alphabetB (treeC wd (wy⁻¹*wd))
    (wx⁻¹*wy) (wy*wy*wx⁻¹*wy*wy*wx⁻¹*wy*wx) ∅ longRightAgainWords := by
  decide +kernel

def longLeftWords : List (Alphabet × ℕ) :=
  [(1,253953),(wx⁻¹,147459),
   (wx⁻¹*wy⁻¹,8364033),(wx⁻¹*wy⁻¹*wy⁻¹*wx*wy⁻¹,8486913),
   (wx⁻¹*wy⁻¹*wx,376833),(wx⁻¹*wy⁻¹*wx*wy⁻¹,622593),
   (wx⁻¹*wy,188416),(wy⁻¹,499713),
   (wy⁻¹*wy⁻¹*wx*wy⁻¹,8880133),(wy⁻¹*wx,163845),
   (wy⁻¹*wx*wy⁻¹,8634371),(wx,172032),
   (wx*wy⁻¹,163843),(wx*wy⁻¹*wy⁻¹*wx*wy⁻¹,15958017),
   (wx*wy⁻¹*wx,8093697),(wx*wy⁻¹*wx*wy⁻¹,409607),
   (wy,8193),(wy*wx,16389),
   (wy*wx*wy⁻¹,172034),(wy*wx*wy⁻¹*wy⁻¹*wx*wy⁻¹,251830274),
   (wy*wx*wy⁻¹*wx,262149),(wy*wx*wy⁻¹*wx*wy⁻¹,8093699),
   (wy*wx*wx,180227),(wy*wx*wx*wy⁻¹,114693),
   (wy*wx*wx*wy⁻¹*wy⁻¹*wx*wy⁻¹,571926443237386),(wy*wx*wx*wy⁻¹*wx,8085506),
   (wy*wx*wx*wy⁻¹*wx*wy⁻¹,385035),(wy*wx*wy,2)]

set_option maxHeartbeats 2000000 in
theorem longLeft_table : SingleTest treeA alphabetB (treeC (wd*wy⁻¹) wy⁻¹)
    (wy*wy) (1) ∅ longLeftWords := by
  decide +kernel

#print axioms balanced_table
#print axioms longRight_table
#print axioms longRightAgain_table
#print axioms longLeft_table

end Kourovka.«20.12»
