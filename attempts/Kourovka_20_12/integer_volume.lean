/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import «partial»

@[expose] public section

/-!
## Squared volume of an integer matrix bounded by its row lengths
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- Hadamard's inequality, in a squared form that simplifies to integers. -/
theorem volume_fin (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → E := fun i => WithLp.toLp 2 (M i)
  let o := b.toBasis.orientation
  let _ : Fact (finrank ℝ E = n) := ⟨by simp [E]⟩
  have mat : b.toBasis.toMatrix v = Mᵀ := by
    ext i j
    rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  have le := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b,Basis.det_apply,mat,det_transpose] at le
  have q := pow_le_pow_left₀ (abs_nonneg _) le 2
  rw [sq_abs,← prod_pow] at q
  refine q.trans_eq (prod_congr rfl (fun i _ => ?_))
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun j _ => by
    change ‖M i j‖ ^ 2 = _
    rw [Real.norm_eq_abs,sq_abs]

theorem volume_real (M : Matrix ι ι ℝ) :
    M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  let e := (Fintype.equivFin ι).symm
  have h := volume_fin (M.submatrix e e)
  rw [det_submatrix_equiv_self] at h
  apply h.trans_eq
  refine Fintype.prod_equiv e _ _ (fun i => ?_)
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

theorem volume_integer (M : Matrix ι ι ℤ) :
    M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  have h := volume_real (M.map (Int.castRingHom ℝ))
  rw [show (M.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) M.det from
    ((Int.castRingHom ℝ).map_det M).symm] at h
  simp only [Matrix.map_apply,Int.coe_castRingHom] at h
  exact_mod_cast h

#print axioms volume_fin
#print axioms volume_real
#print axioms volume_integer

end Kourovka.«20.12»

/-!
## Measuring differences before removing the reference letters
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- Add a block of indicator rows above the signed differences. -/
def extendRows (F : Matrix κ ι ℤ) (M : Matrix ι ι ℤ) :=
  fromBlocks (1 : Matrix κ κ ℤ) F (-(M*Fᵀ)) M

theorem extendRows_det (F : Matrix κ ι ℤ) (M : Matrix ι ι ℤ) :
    (extendRows F M).det = M.det * (1 + F*Fᵀ).det := by
  let _ : Invertible (1 : Matrix κ κ ℤ) := invertibleOne
  rw [extendRows,det_fromBlocks₁₁]
  simp only [det_one,invOf_one,Matrix.mul_one,one_mul,Matrix.neg_mul,sub_neg_eq_add]
  have eq : M + M * (Fᵀ * F) = M * (1 + Fᵀ * F) := by rw [Matrix.mul_add,Matrix.mul_one]
  rw [Matrix.mul_assoc,eq,det_mul,det_one_add_mul_comm]

omit [DecidableEq ι] in
theorem extendRows_top (F : Matrix κ ι ℤ) (M : Matrix ι ι ℤ) (i : κ) :
    ∑ j, extendRows F M (.inl i) j ^ 2 = 1 + ∑ j, F i j ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp [extendRows,Matrix.one_apply]

omit [DecidableEq ι] in
theorem extendRows_base (F : Matrix κ ι ℤ) (M : Matrix ι ι ℤ) (i : ι) :
    ∑ j, extendRows F M (.inr i) j ^ 2 = ∑ j, (M*Fᵀ) i j ^ 2 + ∑ j, M i j ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp [extendRows]

theorem volume_blocks (F : Matrix κ ι ℤ) (M : Matrix ι ι ℤ) (s : κ → ℤ)
    (pos : ∀ i, 0 < s i) (ff : 1 + F*Fᵀ = diagonal s)
    (r : ι → ℤ) (b : ∀ i, ∑ j, (M*Fᵀ) i j ^ 2 + ∑ j, M i j ^ 2 ≤ r i) :
    M.det ^ 2 * ∏ i, s i ≤ ∏ i, r i := by
  have h := volume_integer (extendRows F M)
  have top (i) : 1 + ∑ j, F i j ^ 2 = s i := by
    have d := congrArg (fun N : Matrix κ κ ℤ => N i i) ff
    simpa [Matrix.mul_apply,pow_two] using d
  rw [extendRows_det,ff,det_diagonal,Fintype.prod_sum_type] at h
  simp_rw [extendRows_top,top,extendRows_base] at h
  have p : 0 < ∏ i, s i := prod_pos fun i _ => pos i
  apply le_of_mul_le_mul_left _ p
  have q : (∏ i, ((∑ j, (M*Fᵀ) i j ^ 2) + ∑ j, M i j ^ 2)) ≤ ∏ i, r i :=
    prod_le_prod₀ (fun i _ => by positivity) (fun i _ => b i)
  apply le_trans _ (mul_le_mul_of_nonneg_left q p.le)
  convert h using 1
  ring

#print axioms extendRows_det
#print axioms extendRows_top
#print axioms extendRows_base
#print axioms volume_blocks

end Kourovka.«20.12»

/-!
## Selecting a nonsingular square system of integral differences
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

def rationalRow (r : ι → ℤ) : ι → ℚ := fun j => r j

/-- Separating every nonzero linear functional suffices for a full minor. -/
theorem choose_square_rows (S : Set (ι → ℤ))
    (full : ∀ f : (ι → ℚ) →ₗ[ℚ] ℚ, (∀ r ∈ S, f (rationalRow r) = 0) → f = 0) :
    ∃ M : Matrix ι ι ℤ, (∀ i, M i ∈ S) ∧ M.det ≠ 0 := by
  classical
  let W := rationalRow '' S
  have wide : ⊤ ≤ Submodule.span ℚ W := by
    by_contra e
    obtain ⟨f,ne,hf⟩ := (Submodule.span ℚ W).exists_le_ker_of_lt_top
      (lt_of_le_not_ge le_top e)
    exact ne (full f (fun r hr =>
      LinearMap.mem_ker.mp (hf (Submodule.subset_span ⟨r,hr,rfl⟩))))
  let b := Basis.ofSpan wide
  let e := b.indexEquiv (Pi.basisFun ℚ ι)
  let c := b.reindex e
  have hc (i) : c i ∈ W := Basis.ofSpan_subset wide ⟨e.symm i,(b.reindex_apply e i).symm⟩
  choose v hv ev using fun i => (show ∃ r ∈ S, rationalRow r = c i from hc i)
  let M := Matrix.of v
  refine ⟨M,hv,?_⟩
  let f := Int.castRingHom ℚ
  have eq : (f.mapMatrix M).row = c := by
    funext i
    exact ev i
  have lin : LinearIndependent ℚ (f.mapMatrix M).row := by rw [eq]; exact c.linearIndependent
  have unit := Matrix.linearIndependent_row_iff_isUnit.mp lin
  have nz := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  rw [← RingHom.map_det] at nz
  intro z
  rw [z,map_zero] at nz
  exact nz rfl

#print axioms choose_square_rows

end Kourovka.«20.12»

/-!
## The determinant bounds the order of every quotient killing the rows
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

variable {T : Type*} [AddCommGroup T] {M : Matrix ι ι ℤ}

theorem lattice_index (M : Matrix ι ι ℤ) (nz : M.det ≠ 0) :
    (LinearMap.range M.toLin').toAddSubgroup.index = M.det.natAbs := by
  let f := M.toLin'
  let L := LinearMap.range f
  have inj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero nz
  let e := LinearEquiv.ofInjective f inj
  have h := Submodule.natAbs_det_equiv L e
  have d : LinearMap.det f = M.det := by
    rw [← LinearMap.det_toMatrix']
    simp [f]
  rw [← d]
  exact h.symm

theorem row_index (M : Matrix ι ι ℤ) (nz : M.det ≠ 0)
    (f : (ι → ℤ) →+ T) (surj : Function.Surjective f) (zero : ∀ i, f (M i) = 0) :
    Nat.card T ∣ M.det.natAbs := by
  have sub : (LinearMap.range Mᵀ.toLin').toAddSubgroup ≤ f.ker := by
    rintro _ ⟨v,rfl⟩
    rw [AddMonoidHom.mem_ker,toLin'_apply,mulVec_transpose,vecMul_eq_sum,map_sum]
    exact sum_eq_zero fun i _ => by rw [map_zsmul,zero,smul_zero]
  have dvd := AddSubgroup.index_dvd_of_le sub
  rw [lattice_index _ (by rwa [det_transpose]),det_transpose,AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr surj,Nat.card_congr AddSubgroup.topEquiv.toEquiv] at dvd
  exact dvd

theorem rows_finite (M : Matrix ι ι ℤ) (nz : M.det ≠ 0)
    (f : (ι → ℤ) →+ T) (surj : Function.Surjective f) (zero : ∀ i, f (M i) = 0) :
    Finite T ∧ Nat.card T ≤ M.det.natAbs := by
  have dvd := row_index M nz f surj zero
  have pos : 0 < M.det.natAbs := Int.natAbs_pos.mpr nz
  exact ⟨Nat.finite_of_card_ne_zero (fun e => pos.ne' (zero_dvd_iff.mp (e ▸ dvd))),
    Nat.le_of_dvd pos dvd⟩

#print axioms lattice_index
#print axioms row_index
#print axioms rows_finite

end Kourovka.«20.12»
