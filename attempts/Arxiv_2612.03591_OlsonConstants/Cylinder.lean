/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LiftCount
public import Cosets

/-!
# Counting cosets modulo a vector of positive height
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open AddSubgroup

variable {B Q : Type} [AddCommGroup B] [AddCommGroup Q] {w : B →+ ℤ}
  {d : B} {π : B →+ Q} {M : ℕ}

theorem quotient_axis (d : B) (x : B) :
    QuotientAddGroup.mk' (zmultiples d) x = 0 ↔ ∃ k : ℤ, k • d = x :=
  (QuotientAddGroup.eq_zero_iff x).trans mem_zmultiples_iff

theorem unique_short (height : w d = M) (pos : 0 < M)
    (period : ∀ x, π x = 0 ↔ ∃ k : ℤ, k • d = x) {x y : B}
    (he : π x = π y) (small : |w x-w y| < M) : x = y := by
  obtain ⟨k,hk⟩ := (period (x-y)).mp (by rw [map_sub,he,sub_self])
  have eq : k*M = w x-w y := by
    simpa only [map_zsmul,map_sub,zsmul_eq_mul,Int.cast_id,height] using congrArg w hk
  have dv : (M : ℤ) ∣ w x-w y := ⟨k,by rw [mul_comm]; exact eq.symm⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by
    rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)]
    exact small)
  have k0 : k = 0 := (mul_eq_zero.mp (eq.trans hz)).resolve_right (by omega)
  rw [k0,zero_smul] at hk
  exact sub_eq_zero.mp hk.symm

theorem cylinder_equiv (height : w d = M) (pos : 0 < M) (onto : Function.Surjective w)
    (πonto : Function.Surjective π) (period : ∀ x, π x = 0 ↔ ∃ k : ℤ, k • d = x) :
    Nonempty ((w.ker × Fin M) ≃ Q) := by
  choose a ha using onto
  let g := fun s : w.ker × Fin M => (s.1 : B)+a (s.2 : ℕ)
  have value (s : w.ker × Fin M) : w (g s) = (s.2 : ℕ) := by
    unfold g
    rw [map_add,ha,AddMonoidHom.mem_ker.mp s.1.property,zero_add]
  refine ⟨Equiv.ofBijective (π ∘ g) ⟨?_,?_⟩⟩
  · intro x y eq
    have he : g x = g y := unique_short height pos period eq (by
      rw [value,value,abs_lt]
      have := x.2.isLt
      have := y.2.isLt
      omega)
    have hs : x.2 = y.2 := Fin.ext (by
      have := congrArg w he
      rw [value,value] at this
      omega)
    apply Prod.ext _ hs
    apply Subtype.ext
    unfold g at he
    rw [hs] at he
    exact add_right_cancel he
  · intro y
    obtain ⟨x,rfl⟩ := πonto y
    have hp : (0 : ℤ) < M := by omega
    let r := w x % (M : ℤ)
    let k := w x / (M : ℤ)
    have hn : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hl : r < M := Int.emod_lt_of_pos _ hp
    let j : Fin M := ⟨r.toNat,by omega⟩
    have hj : ((j : ℕ) : ℤ) = r := Int.toNat_of_nonneg hn
    have hm : x-k • d-a (j : ℕ) ∈ w.ker := by
      rw [AddMonoidHom.mem_ker,map_sub,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,height,ha,hj]
      have : r+k*M = w x := Int.emod_add_ediv_mul _ _
      omega
    refine ⟨(⟨_,hm⟩,j),?_⟩
    change π (x-k • d-a (j : ℕ)+a (j : ℕ)) = π x
    rw [sub_add_cancel,map_sub,(period _).mpr ⟨k,rfl⟩,sub_zero]

theorem cylinder_order (height : w d = M) (pos : 0 < M) (onto : Function.Surjective w) :
    Nat.card (B ⧸ zmultiples d) = Nat.card w.ker * M := by
  obtain ⟨e⟩ := cylinder_equiv height pos onto (QuotientAddGroup.mk'_surjective _)
    (quotient_axis d)
  rw [← Nat.card_congr e,Nat.card_prod,Nat.card_fin]

#print axioms quotient_axis
#print axioms unique_short
#print axioms cylinder_equiv
#print axioms cylinder_order

end Arxiv.«2612.03591».Lift
