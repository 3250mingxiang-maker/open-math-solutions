/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import weighted_moves

/-!
# Kourovka 20.12. From the weighted labels to actual left multipliers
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

theorem subgroup_square_inj (h2 : HasUniqueNProd 2 G) (comm : AbelianInside H)
    (hx : x ∈ H) (hy : y ∈ H) (eq : x^2 = y^2) : x = y := by
  by_contra ne
  have c : Commute x y⁻¹ := comm x hx _ (H.inv_mem hy)
  apply positive_power_ne h2 (show x*y⁻¹ ≠ 1 from fun e => ne (mul_inv_eq_one.mp e))
    (m := 2) (by decide)
  rw [c.mul_pow,eq,inv_pow,mul_inv_cancel]

/-- Realize only those labels which have the required square class.
No root outside the subgroup needs to be adjoined. -/
theorem square_class_padding (h2 : HasUniqueNProd 2 G) (comm : AbelianInside H)
    (M : Finset (G × G)) (Z : Finset G) (l : G) :
    ∃ X : Finset G, ∀ x, x ∈ X ↔
      ∃ e ∈ M, ∃ k ∈ H, (∃ z ∈ Z, l*k^2 = z*e.2) ∧ k*e.1 = x := by
  classical
  let K : Set G := {k | k ∈ H ∧ l*k^2 ∈ Z*(M.image Prod.snd)}
  have fk : K.Finite := by
    refine Set.Finite.of_injOn (f := fun k => l*k^2) ?_ ?_ (Z*(M.image Prod.snd)).finite_toSet
    · exact fun _ h => h.2
    intro x hx y hy e
    exact subgroup_square_inj h2 comm hx.1 hy.1 (mul_left_cancel e)
  let D := (M ×ˢ fk.toFinset).filter fun p => ∃ z ∈ Z, l*p.2^2 = z*p.1.2
  refine ⟨D.image (fun p => p.2*p.1.1),fun x => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨⟨e,k⟩,m,eq⟩ := mem_image.mp h
    obtain ⟨m,r⟩ := mem_filter.mp m
    exact ⟨e,(mem_product.mp m).1,k,(fk.mem_toFinset.mp (mem_product.mp m).2).1,r,eq⟩
  rintro ⟨e,he,k,hk,⟨z,hz,r⟩,eq⟩
  have mem : k ∈ K := ⟨hk,mem_mul.mpr ⟨z,hz,e.2,mem_image.mpr ⟨e,he,rfl⟩,r.symm⟩⟩
  exact mem_image.mpr ⟨(e,k),mem_filter.mpr
    ⟨mem_product.mpr ⟨he,fk.mem_toFinset.mpr mem⟩,z,hz,r⟩,eq⟩

omit [DecidableEq G] in
theorem change_square_class (comm : AbelianInside H) (hk : x ∈ H)
    (hh : t ∈ H) (e : l*x^2 = a) (eq : b*(c*t^2) = a) :
    l*(x*t⁻¹)^2 = b*c := by
  have co : Commute x t⁻¹ := comm x hk _ (H.inv_mem hh)
  rw [co.mul_pow,inv_pow,← mul_assoc,e,← eq,← mul_assoc b c,mul_inv_cancel_right]

/-- For each B, there is a finite nonempty set X such that every
element of X(AB) can be written as x times a single product in AB. -/
theorem WeightedFront.absorbs (h : WeightedFront A H M) (h2 : HasUniqueNProd 2 G)
    (B : Finset G) : ∃ X : Finset G, X.Nonempty ∧ Absorbs X (A*B) (fun p => ¬ Multiple A B p) := by
  classical
  let Y := (M.image Prod.fst)*(A*B)
  obtain ⟨Z,ne,_,cover⟩ := simultaneous_absorption h2 h.comm
    (liftLabels H M (A*B)) (LiftGood A B H M) Y (fun _ _ m => lift_labels_inside h m)
    (lift_midpoint h B)
  obtain ⟨e₀,me₀⟩ := h.nonempty
  obtain ⟨z₀,mz₀⟩ := ne
  let l := z₀*e₀.2
  obtain ⟨X,hX⟩ := square_class_padding h2 h.comm M Z l
  refine ⟨X,⟨1*e₀.1,(hX _).mpr ⟨e₀,me₀,1,H.one_mem,⟨z₀,mz₀,by simp [l]⟩,rfl⟩⟩,?_⟩
  intro x hx p hp
  obtain ⟨e,he,k,hk,⟨z,hz,eq⟩,rfl⟩ := (hX _).mp hx
  let y := e.1*p
  have my : y ∈ Y := mul_mem_mul (mem_image.mpr ⟨e,he,rfl⟩) hp
  have label : e.2 ∈ liftLabels H M (A*B) y := by
    refine mem_liftLabels.mpr ⟨e,he,p,hp,?_,?_⟩ <;> simp [y]
  obtain ⟨w,hw,_,_,⟨f,hf,q,hq,single,ht,rfl⟩,back⟩ := cover y my z hz _ label
  let t := f.1*q*y⁻¹
  have mt : t ∈ H := ht
  have mx : k*t⁻¹*f.1 ∈ X :=
    (hX _).mpr ⟨f,hf,k*t⁻¹,H.mul_mem hk (H.inv_mem mt),
      ⟨w,hw,change_square_class h.comm hk mt eq back⟩,rfl⟩
  exact ⟨_,mx,q,hq,single,by simp only [t,y,mul_inv_rev,inv_inv]; group⟩

#print axioms subgroup_square_inj
#print axioms square_class_padding
#print axioms change_square_class
#print axioms WeightedFront.absorbs

end Kourovka.«20.12»
