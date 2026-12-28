/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import front_products

/-!
# Kourovka 20.12. A second parallel pairing is impossible in four rows
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}


omit [DecidableEq G] in
theorem conjugate_powers (e : y*x*y⁻¹ ∈ Subgroup.zpowers x)
    (m : a ∈ Subgroup.zpowers x) : y*a*y⁻¹ ∈ Subgroup.zpowers x := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp m
  rw [← MulAut.conj_apply,map_zpow,MulAut.conj_apply]
  exact Subgroup.zpow_mem _ e i

omit [DecidableEq G] in
theorem powers_act (e : y*x*y⁻¹ = x ∨ y*x*y⁻¹ = x⁻¹) :
    ActsInside (Subgroup.zpowers y) (Subgroup.zpowers x) := by
  have f : y⁻¹*x*y = x ∨ y⁻¹*x*y = x⁻¹ := by
    rcases e with e|e
    · left
      exact (show y⁻¹*x*y = y⁻¹*(y*x*y⁻¹)*y from by rw [e]).trans (by group)
    right
    calc
      _ = y⁻¹*(y*x*y⁻¹)⁻¹*y := by rw [e,inv_inv]
      _ = _ := by group
  have aux {t : G} (m : t = x ∨ t = x⁻¹) : t ∈ Subgroup.zpowers x := by
    rcases m with rfl|rfl
    · exact Subgroup.mem_zpowers _
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have yn : y ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro a
    refine ⟨conjugate_powers (aux e),fun h => ?_⟩
    have i : y⁻¹*x*(y⁻¹)⁻¹ ∈ Subgroup.zpowers x := by rw [inv_inv]; exact aux f
    have k := conjugate_powers i h
    rwa [show y⁻¹*(y*a*y⁻¹)*(y⁻¹)⁻¹ = a by group] at k
  intro z hz a ha
  exact (Subgroup.mem_normalizer_iff.mp ((Subgroup.zpowers_le.mpr yn) hz) a).mp ha

theorem pair_product (x y : G) :
    ({1,y} : Finset G)*{1,x} = {1,x,y,y*x} := by
  ext z
  simp only [mem_mul,mem_insert,mem_singleton]
  constructor
  · rintro ⟨a,rfl|rfl,b,rfl|rfl,rfl⟩ <;> simp
  intro m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨1,Or.inl rfl,1,Or.inl rfl,one_mul _⟩
  · exact ⟨1,Or.inl rfl,_,Or.inr rfl,one_mul _⟩
  · exact ⟨_,Or.inr rfl,1,Or.inl rfl,mul_one _⟩
  exact ⟨_,Or.inr rfl,_,Or.inr rfl,rfl⟩

theorem rectangular_triple (h2 : HasUniqueNProd 2 G)
    (hb : B.Nonempty) (hc : C.Nonempty) (e : y*x*y⁻¹ = x ∨ y*x*y⁻¹ = x⁻¹) :
    Triple {1,x,y,y*x} B C := by
  apply unpack_three
  refine rectangular_front (n := 1) h2 h2 ![{1,x,y,y*x},B,C] ?_ (pair_product x y).symm
    (powers_act e)
  intro i
  fin_cases i
  · exact ⟨1,mem_insert_self _ _⟩
  · exact hb
  exact hc

theorem no_parallel_cross (h2 : HasUniqueNProd 2 G)
    (hb : B.Nonempty) (hc : C.Nonempty) (ny : y ≠ 1)
    (bad : ¬ Triple {1,x,y,y*x} B C) :
    x⁻¹*y*x ≠ y ∧ x⁻¹*y*x ≠ y⁻¹ ∧ x⁻¹*y ≠ y*x ∧ x⁻¹*y ≠ (y*x)⁻¹ := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · apply bad (rectangular_triple h2 hb hc (Or.inl ?_))
    calc
      y*x*y⁻¹ = x*(x⁻¹*y*x)*y⁻¹ := by group
      _ = x := by rw [e]; group
  · have m : y*x*y = x := by
      calc
        _ = x*(x⁻¹*y*x)*y := by group
        _ = _ := by rw [e]; group
    have inv : (y*x)*y*(y*x)⁻¹ = y⁻¹ := by rw [m]; group
    have t := rectangular_triple h2 hb hc (Or.inr inv)
    rw [m] at t
    have q : ({1,y,y*x,x} : Finset G) = {1,x,y,y*x} := by
      ext a
      simp only [mem_insert,mem_singleton]
      tauto
    rw [q] at t
    exact bad t
  · apply bad (rectangular_triple h2 hb hc (Or.inr ?_))
    rw [← e,mul_inv_cancel_right]
  · rw [mul_inv_rev] at e
    apply positive_power_ne h2 ny (m := 2) (by decide)
    rw [pow_two]
    exact mul_eq_one_iff_eq_inv.mpr (mul_left_cancel e)

#print axioms conjugate_powers
#print axioms powers_act
#print axioms pair_product
#print axioms rectangular_triple
#print axioms no_parallel_cross

end Kourovka.«20.12»
