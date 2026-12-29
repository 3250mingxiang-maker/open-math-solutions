import FormalConjecturesUtil

/-! Field and Hermitian identities for the rank-one transfer, and the
obstruction to lifting a second eigenvector along a nontrivial Jordan link. -/
namespace Kourovka.«19.12».UnitaryForms

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem transfer_conjugate (β c z : K) (hb : β ≠ 0) (hc : c ≠ 0) :
    (1 - z/β) / (-c/β) = -(β-1)/c - (1-z)/c := by
  field_simp
  ring

theorem norm_identity (β c : K) (hb : β ≠ 0) (_hc : c ≠ 0) :
    c + (-c/β) + c * (-c/β) * ((β-1)/c) = 0 := by
  field_simp
  ring

/-- B is linear on the left and conjugate-linear on the right.
The hypotheses give sesquilinearity and Hermitian symmetry explicitly. -/
theorem isometry (σ : K →+* K) (B : V → V → K) (v x y : V) (c : K)
    (h₁ : ∀ a b u t, B (a + t • b) u = B a u + t * B b u)
    (h₂ : ∀ a b u t, B u (a + t • b) = B u a + σ t * B u b)
    (hs : ∀ u, σ (B u v) = B v u)
    (hc : c + σ c + c * σ c * B v v = 0) :
    B (x + (c * B x v) • v) (y + (c * B y v) • v) = B x y := by
  rw [h₁, h₂, h₂, map_mul, hs]
  linear_combination B x v * B v y * hc

/-- A nondegenerate pairing and a spanning orbit in the second variable
imply that no nonzero vector is invisible to the orbit. -/
theorem observable (K : Type*) [Field K] (W : Type*) [AddCommGroup W] [Module K W]
    (B : W → W → K) (σ : K →+* K)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hz : ∀ x, B x 0 = 0)
    (ha : ∀ x u v, B x (u+v) = B x u + B x v)
    (hs : ∀ x (t : K) v, B x (t • v) = σ t * B x v)
    (S : Set W) (span : Submodule.span K S = ⊤) (w : W)
    (hw : ∀ y ∈ S, B w y = 0) : w = 0 := by
  apply hn w
  intro y
  have hy : y ∈ Submodule.span K S := by rw [span]; trivial
  induction hy using Submodule.span_induction with
  | mem y h => exact hw y h
  | zero => exact hz w
  | add u v _ _ h k => rw [ha, h, k, add_zero]
  | smul t v _ h => rw [hs, h, mul_zero]

/-- A diagonal block M = A_z - λ and the off-diagonal link w f. -/
theorem no_lift (M : V →ₗ[K] V) (f : V →ₗ[K] K) (w a b : V)
    (hw : w ∉ LinearMap.range M)
    (hf : ∀ v, M v = 0 → f v = 0 → v = 0)
    (ha : M a + f b • w = 0) (hb : M b = 0) : b = 0 := by
  apply hf b hb
  by_contra hn
  apply hw
  refine ⟨(f b)⁻¹ • (-a), ?_⟩
  rw [map_smul, map_neg, eq_neg_of_add_eq_zero_left ha, neg_neg, inv_smul_smul₀ hn]

/-- The sign exponent arising from deleting r bottom boxes of the long
column. This avoids arithmetic with truncated natural subtraction. -/
theorem sign_shift (n j r h : ℤ) (hn : n = h+j) :
    n*(n+3) + h*(h-1) - ((n-r)*(n-r+3)+(h-r)*(h-r-1))
       = 2*(r*j+2*r*h-r*(r-1)) := by
  rw [hn]
  ring

#print axioms transfer_conjugate
#print axioms norm_identity
#print axioms isometry
#print axioms observable
#print axioms no_lift
#print axioms sign_shift
end Kourovka.«19.12».UnitaryForms

