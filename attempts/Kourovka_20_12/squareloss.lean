/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import squarecounts

/-!
# Kourovka 20.12. At most four losses to a pair and three to a singleton
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach


variable {f : Alphabet →* G}

def squareA (x y : G) : Finset G :=
  {1,x⁻¹,(x⁻¹*y)^2,(x⁻¹*y)^2*y⁻¹}

theorem square_local (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) (a : G) :
    LocalChart f (squareA (f wx) (f wy)) {1,f wx,f wy}
      (ratioPair (f wx) (f wy) a) a squareGrid squareOnes := by
  simpa only [squareA,ratioPair,squareU,map_pow,map_mul,map_inv] using square_chart h2 d a

theorem square_singleton (f : Alphabet →* G) (b : G) :
    squareA (f wx) (f wy)*{1,f wx,f wy}*{b} = band (squarePrefix.image f) b := by
  rw [squarePrefix,image_mul]
  simp only [squareA,squareRows,alphabetA,alphabetB,squareU,image_insert,image_singleton,
    map_pow,map_mul,map_inv,map_one]
  ext t
  rw [mem_band,mem_mul]
  simp

theorem Directions.square_eight (d : Directions x y) (h2 : HasUniqueNProd 2 G) (a : G) :
    #(singles (squareA x y) {1,x,y} (ratioPair x y a)) = 8 := by
  obtain ⟨f,rfl,rfl,_⟩ := word_model h2 d
  exact (square_local h2 d a).one_size.trans square_exact.2.1

theorem not_at_pair (h : b ∉ ratioPair (f wx) (f wy) a) :
    b*a⁻¹ ≠ 1 ∧ b*a⁻¹ ≠ f wd := by
  simp only [ratioPair,mem_insert,mem_singleton,not_or] at h
  rw [wd,map_mul,map_inv]
  exact ⟨fun e => h.1 (mul_inv_eq_one.mp e),
    fun e => h.2 (by simpa only [inv_mul_cancel_right] using congrArg (·*a) e)⟩

theorem Directions.square_point (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (off : b ∉ ratioPair x y a) :
    #(squareA x y*{1,x,y}*{b} ∩ singles (squareA x y) {1,x,y} (ratioPair x y a)) ≤ 3 := by
  obtain ⟨f,rfl,rfl,_⟩ := word_model h2 d
  obtain ⟨i,j⟩ := not_at_pair off
  rw [square_singleton,(square_local h2 d a).ones]
  exact (cross_bound _ _ _ _ _).trans (square_point_hits h2 d i j)

theorem Directions.square_pair (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (sep : Disjoint (ratioPair x y a) (ratioPair x y b)) :
    #(squareA x y*{1,x,y}*ratioPair x y b ∩ singles (squareA x y) {1,x,y} (ratioPair x y a))
      ≤ 4 := by
  obtain ⟨f,rfl,rfl,_⟩ := word_model h2 d
  obtain ⟨i,j⟩ := not_at_pair (a := a) (b := b) (f := f)
    (disjoint_left.mp sep.symm (by simp [ratioPair]))
  have k := (not_at_pair (a := b) (b := a) (f := f)
    (disjoint_left.mp sep (by simp [ratioPair]))).2
  have ne : b*a⁻¹ ≠ f (wd⁻¹) := by
    intro e
    apply k
    simpa only [mul_inv_rev,map_inv,inv_inv] using congrArg Inv.inv e
  rw [(square_local h2 d b).products,(square_local h2 d a).ones]
  exact (cross_bound _ _ _ _ _).trans (square_pair_hits h2 d i j ne)

#print axioms square_local
#print axioms square_singleton
#print axioms Directions.square_eight
#print axioms not_at_pair
#print axioms Directions.square_point
#print axioms Directions.square_pair

end Kourovka.«20.12»
