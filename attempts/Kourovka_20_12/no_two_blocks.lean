/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import overlap_core

/-!
# Kourovka 20.12. Four columns cannot form the two prescribed pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem eval_six (f : Alphabet →* G) (r s : Alphabet) :
    (sixGrid r s).image f = sixGrid (f r) (f s) := by
  simp only [sixGrid,image_insert,image_singleton,map_mul,map_one,map_inv]

theorem eval_suffix (f : Alphabet →* G) (r : Alphabet) (a : G) :
    band ((suffixWord r).image f) a =
      ({1,f wx,f wy} : Finset G)*{a,(f wy)⁻¹*f r*a} := by
  rw [suffixWord,image_mul,← mul_band]
  simp only [alphabetB,image_insert,image_singleton,map_one,map_mul,map_inv,band,one_mul]

theorem same_six_bound (h2 : HasUniqueNProd 2 G) (hy : Beyond x y)
    (sep : Disjoint (({1,x,y} : Finset G)*{a,y⁻¹*a}) (({1,x,y} : Finset G)*{b,y⁻¹*b})) :
    #(band (sixGrid x y) a ∩ band (sixGrid x y) b) ≤ 2 := by
  obtain ⟨f,rfl,rfl,_⟩ := parallel_map x y 1 1
  have h := same_six_check.bound (f := f) (a := a) (b := b) h2 hy
  simp only [eval_suffix,map_one,mul_one,sixSource,eval_six] at h
  exact h sep.symm

theorem turn_six_bound (h2 : HasUniqueNProd 2 G) (hy : Beyond x y)
    (sep : Disjoint (({1,x,y} : Finset G)*{a,y⁻¹*a}) (({1,x,y} : Finset G)*{b,y⁻¹*x*b})) :
    #(band (sixGrid x y) a ∩ band (sixGrid x⁻¹ (x⁻¹*y)) b) ≤ 2 := by
  obtain ⟨f,rfl,rfl,_⟩ := parallel_map x y 1 1
  have h := turn_six_check.bound (f := f) (a := a) (b := b) h2 hy
  simp only [eval_suffix,map_one,mul_one,sixTurn,sixSource,eval_six,map_mul,map_inv] at h
  exact h sep.symm

theorem TwoBlocks.contradiction (d : TwoBlocks x y u C P Q a b) (pa : P = {a,y⁻¹*a}) :
    False := by
  have sep := d.suffix_apart
  rw [pa] at sep
  rcases d.three_contacts pa with ⟨eq,n⟩|⟨eq,n⟩ <;> rw [eq] at sep
  · have := same_six_bound d.layers.up d.beyond sep
    omega
  have := turn_six_bound d.layers.up d.beyond sep
  omega

theorem TwoBlocks.impossible (d : TwoBlocks x y u C P Q a b) : False := by
  rcases d.left with p|p
  · exact d.contradiction p
  exact d.flip.contradiction (by rw [p,mul_inv_rev,inv_inv])

#print axioms eval_six
#print axioms eval_suffix
#print axioms same_six_bound
#print axioms turn_six_bound
#print axioms TwoBlocks.contradiction
#print axioms TwoBlocks.impossible

end Kourovka.«20.12»
