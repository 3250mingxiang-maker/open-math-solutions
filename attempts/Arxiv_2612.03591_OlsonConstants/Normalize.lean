/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Pairs
public import Phase

/-!
# Normalizing a character lift

Divide the signed representatives on the generating directions by
their gcd. The normalized period may differ from the original order.
The relative height does not increase.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Moment

variable {G : Type*} [AddCommGroup G] {D : Set G} {e : G → ℤ}

structure Model (D : Set G) (e : G → ℤ) where
  q : ℕ
  pos : 0 < q
  p : G →+ ZMod q
  onto : Function.Surjective p
  exactPairs : ∀ x j, (x,j) ∈ pairs D e ↔ p x = (j : ZMod q)

theorem axis_cast (M : Model D e) {x : G} (hx : x ∈ D) : M.p x = (e x : ZMod M.q) :=
  (M.exactPairs _ _).mp (axis e hx)

theorem order_eq [Fintype G] (M : Model D e) :
    Fintype.card G = Nat.card M.p.ker * M.q := by
  let : NeZero M.q := ⟨M.pos.ne'⟩
  exact quotient_size _ M.onto

theorem propagate {N d : ℕ} (p : G →+ ZMod N)
    (hp : ∀ x ∈ D, p x = ((d : ℤ) * e x : ℤ))
    {z : G × ℤ} (hz : z ∈ pairs D e) :
    p z.1 = ((d : ℤ) * z.2 : ℤ) := by
  unfold pairs at hz
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact hp y hy
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy,mul_add,Int.cast_add]
  | neg x _ hx => simp only [Prod.fst_neg,Prod.snd_neg,map_neg,hx,mul_neg,Int.cast_neg]

theorem period_multiple {N d : ℕ} (p : G →+ ZMod N)
    (hp : ∀ x ∈ D, p x = ((d : ℤ) * e x : ℤ)) (M : Model D e) :
    N ∣ d*M.q := by
  have hz : ((0 : G), (M.q : ℤ)) ∈ pairs D e := by
    rw [M.exactPairs,map_zero,Int.cast_natCast,ZMod.natCast_self]
  have h := propagate p hp hz
  change p 0 = ((d : ℤ) * M.q : ℤ) at h
  rw [map_zero] at h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.symm
  rw [← Int.natCast_mul,Int.natCast_dvd_natCast] at hh
  exact hh

theorem normalize [Fintype G] (gen : AddSubgroup.closure D = ⊤)
    {N : ℕ} [NeZero N] (p : G →+ ZMod N) (t : G → ℤ)
    (ht : ∀ x ∈ D, (t x : ZMod N) = p x) (nz : ∃ x ∈ D, t x ≠ 0) :
    ∃ (e : G → ℤ) (M : Model D e), ∀ x ∈ D,
      |relative e M.q x| ≤ |relative t N x| := by
  obtain ⟨d,e,hd,he,onto₂⟩ := divide_heights t nz
  obtain ⟨q,hq,per,least⟩ := vertical_period _ onto₂
  obtain ⟨ρ,onto,test⟩ := pair_map _ (first_onto gen e) onto₂ per least
  let M : Model D e := ⟨q,hq,ρ,onto,test⟩
  have hp (x : G) (hx : x ∈ D) : p x = ((d : ℤ) * e x : ℤ) := by
    rw [he x hx, ht x hx]
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdiv : N ≤ d*q := Nat.le_of_dvd (Nat.mul_pos hd hq) (period_multiple p hp M)
  have hN : 0 < (N : ℝ) := by positivity
  have hq' : 0 < (q : ℝ) := by positivity
  have hd' : 0 < (d : ℝ) := by positivity
  refine ⟨e,M,fun x hx => ?_⟩
  change |(e x : ℝ)/q| ≤ |(t x : ℝ)/N|
  rw [abs_div,abs_div,abs_of_pos hq',abs_of_pos hN,← he x hx,Int.cast_mul,
      Int.cast_natCast,abs_mul,abs_of_pos hd',div_le_div_iff₀ hq' hN]
  have hr : (N : ℝ) ≤ (d : ℝ)*q := by exact_mod_cast hdiv
  exact (mul_le_mul_of_nonneg_left hr (abs_nonneg (e x : ℝ))).trans_eq (by ring)

theorem normalized_character [Fintype G] (ψ : AddChar G ℂ) (hne : ψ ≠ 0)
    (D : Finset G) (gen : AddSubgroup.closure (D : Set G) = ⊤) :
    ∃ (e : G → ℤ) (M : Model (D : Set G) e) (v : G → ℝ),
      (∀ x ∈ D, |relative e M.q x| ≤ |v x|) ∧
      (∀ x, |v x| ≤ 1/2) ∧
      ∀ x, ψ x = Complex.exp (Complex.I * ((2*(Real.pi*v x) : ℝ) : ℂ)) := by
  let N := Fintype.card G
  let : NeZero N := ⟨Fintype.card_ne_zero⟩
  obtain ⟨p,hp⟩ := phase_map ψ (show ∀ x : G, N • x = 0 from fun _ => card_nsmul_eq_zero)
  have nz := phase_nonzero ψ p hp hne D gen
  obtain ⟨e,M,le⟩ := normalize gen p (signedPhase p) (fun x _ => signed_cast p x) nz
  exact ⟨e,M,relative (signedPhase p) N,le,signed_range p,
    fun x => (hp x).symm.trans (phase_exp p x)⟩

#print axioms axis_cast
#print axioms order_eq
#print axioms propagate
#print axioms period_multiple
#print axioms normalize
#print axioms normalized_character

end Arxiv.«2612.03591».Lift
