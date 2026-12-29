import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! A two-sided alternation and a middle Vandermonde minor test.
    No assumptions on the characteristic or the size of the field. -/
namespace Kourovka.«20.100».Middle
open Matrix Equiv
variable {n : ℕ} {K : Type*} [Field K]

noncomputable def powMat (x : Fin n → K) (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => x i ^ e j)

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : K)

lemma alternation (x b : Fin n → K) (u v : Fin n → ℕ) :
    (∑ σ : Perm (Fin n), ∑ π : Perm (Fin n), ε σ * ε π *
      (∏ i, x (σ i) ^ u i * b (π i) ^ v i) *
      (vandermonde fun i => x (σ i) * b (π i)).det) =
    ∑ τ : Perm (Fin n), ε τ *
      (powMat x (fun i => (τ i).val + u i)).det *
      (powMat b (fun i => (τ i).val + v i)).det := by
  classical
  have expan (z : Fin n → K) : (vandermonde z).det =
      ∑ τ : Perm (Fin n), ε τ * ∏ i, z i ^ (τ i).val := by
    rw [← det_transpose, det_apply']
    simp only [transpose_apply, vandermonde_apply]
  simp only [expan, det_apply', Finset.mul_sum, Finset.sum_mul]

  conv_lhs =>
    arg 2
    ext σ
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [powMat, Matrix.of_apply, mul_pow, pow_add, Finset.prod_mul_distrib]
  ring

def half (n : ℕ) := (n+1)/2
def bit (i : Fin n) := i.val % 2
def place (i : Fin n) : Fin n :=
  ⟨i.val/2 + (if bit i = 0 then 0 else half n), by
    unfold bit half
    split <;> omega⟩

noncomputable def order (n : ℕ) : Perm (Fin n) :=
  Equiv.ofBijective place (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨by
      intro i j h
      have e := congrArg Fin.val h
      simp only [place,bit,half] at e
      apply Fin.ext
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
        simp only [hi,hj,ite_true,ite_false] at e <;> omega, rfl⟩)

lemma ov (i : Fin n) :
    (order n i).val = i.val/2 + (if bit i = 0 then 0 else half n) := rfl

lemma early (i : Fin n) : (order n i).val < half n ↔ bit i = 0 := by
  rw [ov]
  unfold bit half
  split <;> omega

def extra (i : Fin n) := (i.val+1)/2 + (if bit i = 0 then half n else 0)
def hole (n : ℕ) (i : Fin n) := i.val + (if i.val < half n then 0 else 1)

lemma at_order (i : Fin n) :
    (order n i).val + bit i = hole n (order n i) ∧
    (order n i).val + extra i = half n + i.val := by
  unfold hole extra
  rw [if_congr (early i) rfl rfl,ov]
  unfold bit
  split <;> omega

lemma sorted_bits (τ : Perm (Fin n))
    (h : Function.Injective (fun i => (τ i).val + bit i)) :
    ∀ i, bit ((order n).symm (τ i)) = bit i := by
  let f (j : Fin n) := bit (τ.symm j)
  have mono : Monotone f := by
    cases n
    · exact fun i => Fin.elim0 i
    refine Fin.monotone_iff_le_succ.mpr ?_
    intro i
    by_contra! e
    have ne : τ.symm i.castSucc ≠ τ.symm i.succ := by
      apply τ.symm.injective.ne
      exact fun hh => by
        have h' := congrArg Fin.val hh
        simp at h'
    apply ne
    apply h
    simp only [Equiv.apply_symm_apply, Fin.val_castSucc, Fin.val_succ]
    simp only [f,bit] at e ⊢
    omega
  let q := τ.trans (order n).symm
  have tot : ∑ i, bit (q i) = ∑ i : Fin n, bit i := Equiv.sum_comp q bit
  have small (i : Fin n) : (τ i).val < half n ↔ bit (q i) = 0 := by
    simpa [q] using early (q i)
  have bound (i : Fin n) : bit (q i) ≤ bit i := by
    by_contra! bad
    have other : ∃ j, bit (q j) < bit j := by
      by_contra! H
      exact (ne_of_gt (Finset.sum_lt_sum (fun j _ => H j)
        ⟨i,Finset.mem_univ i,bad⟩)) tot
    obtain ⟨j,hj⟩ := other
    have hit := small i
    have hjt := small j
    have le : τ j ≤ τ i := by
      apply Fin.le_def.mpr
      unfold bit at hit hjt bad hj
      omega
    have cmp := mono le
    simp only [f,Equiv.symm_apply_apply] at cmp
    unfold bit at cmp bad hj
    omega
  intro i
  change bit (q i) = bit i
  exact (bound i).eq_of_not_lt (fun lt => (ne_of_lt (Finset.sum_lt_sum
    (fun j _ => bound j) ⟨i,Finset.mem_univ i,lt⟩)) tot)

lemma midpoint (q r : Perm (Fin n)) (h : ∀ i, 2 * (r i).val = i.val + (q i).val) :
    ∀ i, q i = i := by
  let z (i : Fin n) : ℤ := i.val
  have hz (i : Fin n) : 2*z (r i) = z i + z (q i) := by
    unfold z
    exact_mod_cast h i
  have H (i : Fin n) : (z (q i) - z i)^2 =
      2 * (z i)^2 + 2 * (z (q i))^2 - 4 * (z (r i))^2 := by
    nlinarith [congrArg (fun a : ℤ => a^2) (hz i)]
  have eq : (∑ i, (z (q i) - z i)^2) = 0 := by
    simp_rw [H]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp q (fun j => 2 * (z j)^2), Equiv.sum_comp r (fun j => 4 * (z j)^2)]
    simp only [← Finset.mul_sum]
    ring
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z (q j) - z j))).mp
    eq i (Finset.mem_univ i)
  have h0 : z (q i) = z i := sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  unfold z at h0
  exact Fin.ext (by exact_mod_cast h0)

lemma survivor (τ : Perm (Fin n))
    (h : Function.Injective (fun i => (τ i).val + bit i))
    (g : Function.Injective (fun i => (τ i).val + extra i)) : τ = order n := by
  let q := τ.trans (order n).symm
  have bits (i : Fin n) : bit (q i) = bit i := sorted_bits τ h i
  have rel (i : Fin n) : 2 * ((τ i).val + extra i) =
      2 * half n + (i.val + (q i).val) := by
    have e : order n (q i) = τ i := Equiv.apply_symm_apply _ _
    have ev := ov (q i)
    rw [e,bits] at ev
    unfold extra
    have hi := bits i
    unfold bit at hi ev ⊢
    split_ifs at ev ⊢ <;> omega
  let r (i : Fin n) : Fin n := ⟨(τ i).val + extra i - half n, by
    have := rel i
    omega⟩
  have ir : Function.Injective r := by
    intro i j e
    have ee := congrArg Fin.val e
    apply g
    change (τ i).val + extra i = (τ j).val + extra j
    change (τ i).val + extra i - half n = (τ j).val + extra j - half n at ee
    have := rel i
    have := rel j
    omega
  let R : Perm (Fin n) := Equiv.ofBijective r
    ((Fintype.bijective_iff_injective_and_card r).mpr ⟨ir,rfl⟩)
  have mid (i : Fin n) : 2 * (R i).val = i.val + (q i).val := by
    change 2 * ((τ i).val + extra i - half n) = _
    have := rel i
    omega
  ext i
  have e := midpoint q R mid i
  have e' : order n (q i) = τ i := Equiv.apply_symm_apply _ _
  rw [e] at e'
  exact congrArg Fin.val e'.symm

lemma no_repeat (x : Fin n → K) (e : Fin n → ℕ) (h : (powMat x e).det ≠ 0) :
    Function.Injective e := by
  intro i j hij
  by_contra ne
  exact h (det_zero_of_column_eq ne (fun k => by simp [powMat,hij]))

lemma sign_ne (τ : Perm (Fin n)) : (ε τ : K) ≠ 0 := by
  exact (Units.map (Int.castRingHom K).toMonoidHom (Perm.sign τ)).ne_zero

/-- A nonzero Vandermonde minor omitting column ⌈n/2⌉ suffices against every
    list of pairwise distinct nonzero points on the other side. -/
theorem middle_test (x b : Fin n → K) (hb : Function.Injective b) (h0 : ∀ i, b i ≠ 0)
    (hminor : (powMat x (hole n)).det ≠ 0) :
    ∃ σ : Perm (Fin n), Function.Injective (fun i => x i * b (σ i)) := by
  classical
  by_contra! fail
  have bad (σ π : Perm (Fin n)) : (vandermonde (fun i => x (σ i) * b (π i))).det = 0 := by
    by_contra ne
    have hh := det_vandermonde_ne_zero_iff.mp ne
    apply fail (σ.symm.trans π)
    intro i j eq
    apply σ.symm.injective
    apply hh
    simpa [Equiv.trans_apply] using eq
  have eq := alternation x b bit extra
  simp only [bad,mul_zero,Finset.sum_const_zero] at eq
  rw [Finset.sum_eq_single (order n)] at eq
  · have hx : (powMat x (fun i : Fin n => (order n i).val + bit i)).det ≠ 0 := by
      have e : (fun i : Fin n => (order n i).val + bit i) = hole n ∘ order n :=
        funext fun i => (at_order i).1
      rw [e]
      have ed : (powMat x (hole n ∘ order n)).det =
          ε (order n) * (powMat x (hole n)).det :=
        det_permute' (order n) (powMat x (hole n))
      rw [ed]
      exact mul_ne_zero (sign_ne _) hminor
    have hy : (powMat b (fun i : Fin n => (order n i).val + extra i)).det ≠ 0 := by
      have e : powMat b (fun i : Fin n => (order n i).val + extra i) =
          Matrix.of fun i j => b i ^ half n * vandermonde b i j := by
        ext i j
        simp only [powMat,Matrix.of_apply,vandermonde_apply]
        rw [(at_order j).2,pow_add]
      rw [e,det_mul_column]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h0 i))
        (det_vandermonde_ne_zero_iff.mpr hb)
    exact mul_ne_zero (mul_ne_zero (sign_ne _) hx) hy eq.symm
  · intro τ _ ht
    by_contra ne
    exact ht (survivor τ (no_repeat x _ (fun z => ne (by rw [z,mul_zero,zero_mul])))
      (no_repeat b _ (fun z => ne (by rw [z,mul_zero]))))
  · simp

open Polynomial

/-- Coefficients of the polynomial product give the complementary minors. -/
lemma coefficient_minor (x : Fin n → K) (j : Fin (n+1)) :
    (∏ i, (X + C (x i))).coeff j.val * (vandermonde x).det =
      (powMat x (fun i => (j.succAbove i).val)).det := by
  let y : Fin (n+1) → K[X] := Fin.cons (-X) (fun i => C (x i))
  have main : (vandermonde y).det =
      (∏ i, (X + C (x i))) * C (vandermonde x).det := by
    rw [det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero, det_vandermonde]
    simp only [Fin.prod_Ioi_succ, y, Fin.cons_zero, Fin.cons_succ, sub_neg_eq_add,
      map_prod, map_sub]
    simp only [add_comm]
  have minor (k : Fin (n+1)) :
      ((vandermonde y).submatrix Fin.succ k.succAbove).det =
        C (powMat x (fun i => (k.succAbove i).val)).det := by
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i l
    simp only [submatrix_apply, vandermonde_apply, y, Fin.cons_succ]
    change C (x i) ^ (k.succAbove l).val = C (x i ^ (k.succAbove l).val)
    rw [map_pow]
  have entry (k : Fin (n+1)) :
      (-1 : K[X]) ^ k.val * vandermonde y 0 k = X ^ k.val := by
    rw [vandermonde_apply, ← mul_pow]
    simp [y]
  have eq := congrArg (fun P : K[X] => P.coeff j.val) main.symm
  rw [coeff_mul_C, det_succ_row_zero, finsetSum_coeff, Finset.sum_eq_single j] at eq
  · rw [entry, minor, coeff_mul_C, coeff_X_pow, ite_eq_left rfl, one_mul] at eq
    exact eq
  · intro k _ h
    have hne : j.val ≠ k.val := fun e => h (Fin.ext e.symm)
    rw [entry, minor, coeff_mul_C, coeff_X_pow, ite_eq_right hne, zero_mul]
  · simp

/-- The exact product coefficient used by the sieve suffices for matching. -/
theorem coefficient_test (x b : Fin n → K) (hx : Function.Injective x)
    (hb : Function.Injective b) (h0 : ∀ i, b i ≠ 0)
    (hc : (∏ i, (X + C (x i))).coeff (half n) ≠ 0) :
    ∃ σ : Perm (Fin n), Function.Injective (fun i => x i * b (σ i)) := by
  let j : Fin (n+1) := ⟨half n, by unfold half; omega⟩
  have he : (fun i => (j.succAbove i).val) = hole n := by
    funext i
    by_cases h : i.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have hi : i.val < half n := h
      simp only [hole, ite_eq_left hi, Fin.val_castSucc, Nat.add_zero]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
      have hi : ¬i.val < half n := h
      simp only [hole, ite_eq_right hi, Fin.val_succ]
  apply middle_test x b hb h0
  rw [← he, ← coefficient_minor]
  exact mul_ne_zero hc (det_vandermonde_ne_zero_iff.mpr hx)

#print axioms alternation
#print axioms sorted_bits
#print axioms midpoint
#print axioms survivor
#print axioms middle_test
#print axioms coefficient_minor
#print axioms coefficient_test
end Kourovka.«20.100».Middle
