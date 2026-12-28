/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import abelian_bounds

/-!
# Kourovka 20.12. A finite abelianization and cyclic quotients
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- An abelian image of a normalized first product has bounded exponent. -/
theorem Normal43.exponent (d : Normal43 A x y u C) {R : Type*} [CommGroup R]
    (f : trio x y u →* R) (a : trio x y u) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 27*(#C-2)^3 ∧ f a^n = 1 := by
  obtain ⟨fi,h⟩ := d.image_bound f.rangeRestrict f.rangeRestrict_surjective
  refine ⟨Nat.card f.range,Nat.card_pos,h,?_⟩
  have t := pow_card_eq_one' (x := f.rangeRestrict a)
  exact congrArg (fun z : f.range => (z : R)) t

/-- A finite-index abelian subgroup cannot contain a nontrivial
central element. The transfer of such an element would be a
nontrivial power, contradicting the finite abelianization. -/
theorem Normal43.no_central (d : Normal43 A x y u C)
    (N : Subgroup (trio x y u)) [N.FiniteIndex] [IsMulCommutative N]
    (g : trio x y u) (hg : g ∈ Subgroup.center (trio x y u)) : g = 1 := by
  classical
  open scoped IsMulCommutative in
    have tf := MonoidHom.transfer_eq_pow (MonoidHom.id N) g (by
      intro k h _
      rw [mul_assoc, (show g^k*h = h*g^k from
        ((Commute.symm (Subgroup.mem_center_iff.mp hg h : Commute h g)).pow_left k).eq),
        inv_mul_cancel_left])
  open scoped IsMulCommutative in
    obtain ⟨m,pos,_,hm⟩ := d.exponent (MonoidHom.transfer (MonoidHom.id N)) g
  rw [tf] at hm
  apply Subtype.ext
  by_contra ne
  apply positive_power_ne d.up (z := (g : G)) ne (Nat.mul_pos (Subgroup.index_pos (H := N)) pos)
  rw [pow_mul]
  exact congrArg (fun t : N => ((t : trio x y u) : G)) hm

/-- A cyclic quotient by an abelian normal subgroup is impossible. -/
theorem Normal43.no_abelian_cyclic (d : Normal43 A x y u C)
    (N : Subgroup (trio x y u)) [N.Normal] [IsMulCommutative N]
    (b : trio x y u) (gen : ∀ h : trio x y u,
      QuotientGroup.mk' N h ∈ Subgroup.zpowers (QuotientGroup.mk' N b)) : False := by
  classical
  let H := trio x y u
  let f := QuotientGroup.mk' N
  have cyclic : IsCyclic (H ⧸ N) := by
    refine ⟨f b,?_⟩
    intro q
    obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N q
    exact Subgroup.mem_zpowers_iff.mp (gen h)
  let := IsCyclic.commGroup (α := H ⧸ N)
  have : Finite (H ⧸ N) := (d.image_bound f (QuotientGroup.mk'_surjective N)).1
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have main (g : H) (hn : g ∈ N) (hb : Commute g b) : g = 1 := by
    apply d.no_central N
    apply Subgroup.mem_center_iff.mpr
    intro a
    obtain ⟨i,e⟩ := Subgroup.mem_zpowers_iff.mp (gen a)
    rw [← map_zpow] at e
    have j := QuotientGroup.eq.mp (show (↑(b^i) : H ⧸ N) = ↑a from e)
    have k : Commute ((b^i)⁻¹*a) g := by
      open scoped IsMulCommutative in
        exact congrArg (fun t : N => (t : H)) (mul_comm (⟨_,j⟩ : N) ⟨_,hn⟩)
    have t := (hb.symm.zpow_left i).mul_left k
    rw [mul_inv_cancel_left] at t
    exact t.eq
  have pos : 0 < N.index := Subgroup.index_pos
  have one := main _ (N.pow_index_mem b) ((Commute.refl b).pow_left _)
  have eb : b = 1 := by
    apply Subtype.ext
    by_contra ne
    exact positive_power_ne d.up (z := (b : G)) ne pos (congrArg (fun t : H => (t : G)) one)
  let X : H := ⟨x,trioX x y u⟩
  have eX := gen X
  rw [eb,map_one,Subgroup.zpowers_one_eq_bot,Subgroup.mem_bot] at eX
  have mem : X ∈ N := (QuotientGroup.eq_one_iff X).mp eX
  have eq := main X mem (by rw [eb];exact Commute.one_right _)
  have xx : x = 1 := congrArg (fun a : H => (a : G)) eq
  exact (three_distinct d.mid rfl).1 xx.symm

#print axioms Normal43.exponent
#print axioms Normal43.no_central
#print axioms Normal43.no_abelian_cyclic

end Kourovka.«20.12»
