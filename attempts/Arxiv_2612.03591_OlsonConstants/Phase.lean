/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Sine

/-!
# Integral phases with denominator equal to the group order

Represent a complex character by an additive map to the residues
modulo any positive integer annihilating the group. The character need
not have full order. Signed representatives provide integer heights.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Finset Real

variable {G : Type*} [AddCommGroup G] {N : ℕ} [NeZero N]

theorem phase_residue {w : ℂ} (hw : w^N = 1) :
    ∃ x : ZMod N, ZMod.stdAddChar x = w := by
  let f : ZMod N → AddChar (ZMod N) ℂ := fun x => ZMod.stdAddChar.mulShift x
  have inj : Function.Injective f := by
    intro a b h
    apply ZMod.injective_stdAddChar
    simpa [f,AddChar.mulShift_apply] using congrArg (fun φ : AddChar (ZMod N) ℂ => φ 1) h
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,AddChar.card_eq.symm⟩
  obtain ⟨a,ha⟩ := bij.2 (AddChar.zmodChar N hw)
  refine ⟨a,?_⟩
  have he : f a (↑(1 : ℕ)) = w :=
    (congrArg (fun φ : AddChar (ZMod N) ℂ => φ (↑(1 : ℕ))) ha).trans
      ((AddChar.zmodChar_apply' hw 1).trans (pow_one w))
  simpa [f,AddChar.mulShift_apply] using he

theorem phase_map (ψ : AddChar G ℂ) (ann : ∀ g : G, N • g = 0) :
    ∃ p : G →+ ZMod N, ∀ g, ZMod.stdAddChar (p g) = ψ g := by
  have e (g : G) : ψ g ^ N = 1 := by
    rw [← ψ.map_nsmul_eq_pow,ann,ψ.map_zero_eq_one]
  choose r hr using fun g => phase_residue (e g)
  have hz : r 0 = 0 := by
    apply ZMod.injective_stdAddChar
    rw [hr,ψ.map_zero_eq_one,AddChar.map_zero_eq_one]
  have ha (x y : G) : r (x+y) = r x + r y := by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul,hr,hr,hr,ψ.map_add_eq_mul]
  exact ⟨⟨⟨r,hz⟩,ha⟩,hr⟩

def signedPhase (p : G →+ ZMod N) (g : G) : ℤ := (p g).valMinAbs

noncomputable def relative (t : G → ℤ) (N : ℕ) (g : G) : ℝ := (t g : ℝ)/N

omit [NeZero N] in
theorem signed_cast (p : G →+ ZMod N) (g : G) :
    (signedPhase p g : ZMod N) = p g := ZMod.coe_valMinAbs _

theorem signed_range (p : G →+ ZMod N) (g : G) : |relative (signedPhase p) N g| ≤ 1/2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hh : 2*(signedPhase p g).natAbs ≤ N := by
    unfold signedPhase
    have := ZMod.natAbs_valMinAbs_le (p g)
    omega
  have hi : 2*|(signedPhase p g : ℤ)| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  have hr : 2*|(signedPhase p g : ℝ)| ≤ N := by exact_mod_cast hi
  rw [relative,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  linarith

theorem phase_exp (p : G →+ ZMod N) (g : G) :
    ZMod.stdAddChar (p g) =
      Complex.exp (Complex.I * ((2*(π*relative (signedPhase p) N g) : ℝ) : ℂ)) := by
  calc
    _ = ZMod.stdAddChar (signedPhase p g : ZMod N) := by rw [signed_cast]
    _ = _ := by
      rw [ZMod.stdAddChar_coe]
      congr 1
      unfold relative
      push_cast
      ring

theorem phase_nonzero (ψ : AddChar G ℂ) (p : G →+ ZMod N) (hp : ∀ g, ZMod.stdAddChar (p g) = ψ g)
    (hne : ψ ≠ 0) (D : Finset G) (gen : AddSubgroup.closure (D : Set G) = ⊤) :
    ∃ x ∈ D, signedPhase p x ≠ 0 := by
  by_contra! h
  have hz : AddSubgroup.closure (D : Set G) ≤ p.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change p x = 0
    rw [← signed_cast, h x hx,Int.cast_zero]
  rw [gen] at hz
  apply hne
  ext x
  have hx : p x = 0 := hz (show x ∈ (⊤ : AddSubgroup G) from trivial)
  rw [← hp,hx,AddChar.map_zero_eq_one,AddChar.zero_apply]

#print axioms phase_residue
#print axioms phase_map
#print axioms signed_cast
#print axioms signed_range
#print axioms phase_exp
#print axioms phase_nonzero

end Arxiv.«2612.03591».Moment
