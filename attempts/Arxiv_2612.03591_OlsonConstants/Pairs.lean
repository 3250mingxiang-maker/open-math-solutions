/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Support

/-!
# Pairs of directions and integer heights

The two surjective coordinate projections of a subgroup of G × ℤ
determine a cyclic quotient of G. The proof works directly in the
group of pairs and does not choose a splitting of that quotient.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset AddSubgroup

theorem positive_generator (S : AddSubgroup ℤ) (nz : ∃ z ∈ S, z ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ S ∧ ∀ y ∈ S, (d : ℤ) ∣ y := by
  obtain ⟨g,hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp S.isAddCyclic
  have dvd (y : ℤ) (hy : y ∈ S) : (g : ℤ) ∣ y := by
    have ht : (⟨y,hy⟩ : S) ∈ zmultiples g := by rw [hg]; trivial
    obtain ⟨t,ht⟩ := mem_zmultiples_iff.mp ht
    apply Int.mem_zmultiples_iff.mp
    exact mem_zmultiples_iff.mpr ⟨t,congrArg S.subtype ht⟩
  have hg0 : (g : ℤ) ≠ 0 := by
    obtain ⟨z,hz,ne⟩ := nz
    exact fun h => ne (zero_dvd_iff.mp (h ▸ dvd z hz))
  refine ⟨(g : ℤ).natAbs, Int.natAbs_pos.mpr hg0,?_,?_⟩
  · rw [Int.natCast_natAbs]
    rcases abs_choice (g : ℤ) with h|h
    · rw [h]; exact g.property
    · rw [h]; exact S.neg_mem g.property
  · intro y hy
    rw [← Int.mem_zmultiples_iff, Int.zmultiples_natAbs]
    exact Int.mem_zmultiples_iff.mpr (dvd y hy)

variable {G : Type*} [AddCommGroup G]

def pairs (D : Set G) (t : G → ℤ) : AddSubgroup (G × ℤ) :=
  AddSubgroup.closure ((fun x => (x,t x)) '' D)

theorem axis {D : Set G} (t : G → ℤ) {x : G} (hx : x ∈ D) : (x,t x) ∈ pairs D t :=
  AddSubgroup.subset_closure ⟨x,hx,rfl⟩

theorem first_onto {D : Set G} (gen : AddSubgroup.closure D = ⊤) (t : G → ℤ) (x : G) :
    ∃ j : ℤ, (x,j) ∈ pairs D t := by
  have le : AddSubgroup.closure D ≤ (pairs D t).map (AddMonoidHom.fst G ℤ) := by
    refine (AddSubgroup.closure_le _).mpr fun y hy => ?_
    exact ⟨_,axis t hy,rfl⟩
  rw [gen] at le
  obtain ⟨⟨y,z⟩,hy,h⟩ := le (show x ∈ (⊤ : AddSubgroup G) from trivial)
  change y = x at h
  subst y
  exact ⟨z,hy⟩

theorem divide_heights {D : Set G} (t : G → ℤ) (nz : ∃ x ∈ D, t x ≠ 0) :
    ∃ (d : ℕ) (e : G → ℤ), 0 < d ∧ (∀ x ∈ D, (d : ℤ) * e x = t x) ∧
      ∀ j : ℤ, ∃ x : G, (x,j) ∈ pairs D e := by
  let S := AddSubgroup.closure (t '' D)
  have h (x : G) (hx : x ∈ D) : t x ∈ S := AddSubgroup.subset_closure ⟨x,hx,rfl⟩
  obtain ⟨x,hx,ne⟩ := nz
  obtain ⟨d,hd,hdS,divides⟩ := positive_generator S ⟨_,h x hx,ne⟩
  let e := fun y => t y / (d : ℤ)
  have eq (y : G) (hy : y ∈ D) : (d : ℤ) * e y = t y := Int.mul_ediv_cancel' (divides _ (h y hy))
  refine ⟨d,e,hd,eq,?_⟩
  let m : G × ℤ →+ ℤ := (d : ℤ) • (AddMonoidHom.snd G ℤ)
  have le : S ≤ (pairs D e).map m := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨_,axis e hy,?_⟩
    change (d : ℤ) • e y = t y
    simpa [zsmul_eq_mul] using eq y hy
  obtain ⟨⟨a,b⟩,ha,eq'⟩ := le hdS
  have hb : b = 1 := by
    change (d : ℤ) • b = d at eq'
    rw [zsmul_eq_mul] at eq'
    exact mul_left_cancel₀ (show (d : ℤ) ≠ 0 from by omega) (by simpa using eq')
  subst b
  intro j
  refine ⟨j • a,?_⟩
  simpa using (pairs D e).zsmul_mem ha j

#print axioms positive_generator
#print axioms axis
#print axioms first_onto
#print axioms divide_heights

theorem vertical_period [Fintype G] (Γ : AddSubgroup (G × ℤ))
    (onto : ∀ j : ℤ, ∃ x : G, (x,j) ∈ Γ) :
    ∃ q : ℕ, 0 < q ∧ (0,(q : ℤ)) ∈ Γ ∧
      ∀ t : ℤ, (0,t) ∈ Γ → (q : ℤ) ∣ t := by
  let S := Γ.comap (AddMonoidHom.inr G ℤ)
  obtain ⟨x,hx⟩ := onto 1
  have h : (Fintype.card G : ℤ) ∈ S := by
    have hm := Γ.nsmul_mem hx (Fintype.card G)
    change ((0 : G), (Fintype.card G : ℤ)) ∈ Γ
    simpa only [Prod.smul_mk,card_nsmul_eq_zero,nsmul_eq_mul,mul_one] using hm
  exact positive_generator S ⟨_,h,by positivity⟩

theorem pair_map (Γ : AddSubgroup (G × ℤ))
    (onto₁ : ∀ x : G, ∃ j : ℤ, (x,j) ∈ Γ) (onto₂ : ∀ j : ℤ, ∃ x : G, (x,j) ∈ Γ)
    {q : ℕ} (per : (0,(q : ℤ)) ∈ Γ)
    (least : ∀ t : ℤ, (0,t) ∈ Γ → (q : ℤ) ∣ t) :
    ∃ p : G →+ ZMod q, Function.Surjective p ∧
      ∀ x t, (x,t) ∈ Γ ↔ p x = (t : ZMod q) := by
  have same (x : G) (s t : ℤ) (hs : (x,s) ∈ Γ) (ht : (x,t) ∈ Γ) :
      (s : ZMod q) = (t : ZMod q) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub s t q).mpr
    apply least
    simpa only [Prod.mk_sub_mk, sub_self] using Γ.sub_mem ht hs
  choose b hb using onto₁
  have zero : (b 0 : ZMod q) = 0 := by
    rw [same _ _ 0 (hb 0) Γ.zero_mem,Int.cast_zero]
  have add (x y : G) : (b (x+y) : ZMod q) = (b x : ZMod q) + (b y : ZMod q) := by
    rw [← Int.cast_add]
    exact same _ _ _ (hb (x+y)) (Γ.add_mem (hb x) (hb y))
  let p : G →+ ZMod q := ⟨⟨fun x => (b x : ZMod q),zero⟩,add⟩
  refine ⟨p,?_,?_⟩
  · intro z
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨x,hx⟩ := onto₂ t
    exact ⟨x,same _ _ _ (hb x) hx⟩
  · intro x t
    refine ⟨same _ _ _ (hb x),fun h => ?_⟩
    obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (b x) t q).mp h
    have eq : t = b x + j • (q : ℤ) := by
      simp only [zsmul_eq_mul,Int.cast_id]
      rw [mul_comm j,← hj]
      abel
    rw [eq]
    simpa using Γ.add_mem (hb x) (Γ.zsmul_mem per j)

theorem quotient_size [Fintype G] {q : ℕ} [NeZero q] (p : G →+ ZMod q)
    (onto : Function.Surjective p) : Fintype.card G = Nat.card p.ker * q := by
  have h := p.ker.card_eq_card_quotient_mul_card_addSubgroup
  have he : Nat.card (G ⧸ p.ker) = q := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective p onto).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  rwa [Nat.card_eq_fintype_card,he,mul_comm] at h

#print axioms vertical_period
#print axioms pair_map
#print axioms quotient_size

end Arxiv.«2612.03591».Lift
