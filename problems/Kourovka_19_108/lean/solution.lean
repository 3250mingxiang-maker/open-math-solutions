/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil

/-!
# A negative answer to Kourovka 19.108

The finite group is the semidirect product of the complex dual of an abelian group
of order 3^57 by a group of order 3^55. A free orbit gives the irreducible character.
A gap in that orbit proves that the support contains an element of order greater than nine.
The last theorem negates the entire universal statement in the source file.
-/


/- ## Free orbits, monomial representations and finite Fourier inversion -/

noncomputable section
namespace WildeExample

open Finset

structure WeightAction (L W : Type) [Group L] [AddCommGroup W] where
  act : L → W →+ W
  id : ∀ w, act 1 w = w
  comp : ∀ g h w, act (g*h) w = act g (act h w)

section Orbit
variable {L W : Type} [Group L] [AddCommGroup W]
variable (T : WeightAction L W)

/-- The contragredient action on the complex characters of the weight group. -/
def dualOp : L →* MulAut (AddChar W ℂ) where
  toFun g := {
    toFun := fun a => a.compAddMonoidHom (T.act g⁻¹)
    invFun := fun a => a.compAddMonoidHom (T.act g)
    left_inv := by
      intro a
      ext w
      simp only [AddChar.compAddMonoidHom_apply, ← T.comp, inv_mul_cancel, T.id]
    right_inv := by
      intro a
      ext w
      simp only [AddChar.compAddMonoidHom_apply, ← T.comp, mul_inv_cancel, T.id]
    map_mul' := by intros; rfl }
  map_one' := by
    ext a w
    change a (T.act (1 : L)⁻¹ w) = a w
    rw [inv_one, T.id]
  map_mul' g h := by
    ext a w
    change a (T.act (g*h)⁻¹ w) = a (T.act h⁻¹ (T.act g⁻¹ w))
    rw [mul_inv_rev, T.comp]

abbrev Whole := SemidirectProduct (AddChar W ℂ) L (dualOp T)

/-- The representation on functions on L. The normal subgroup acts diagonally. -/
def monomial (e : W) : Representation ℂ (Whole T) (L → ℂ) where
  toFun x := {
    toFun := fun v i => x.left (T.act i e) * v (x.right⁻¹ * i)
    map_add' := by
      intro v w
      funext i
      simp only [Pi.add_apply, mul_add]
    map_smul' := by
      intro c v
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm] }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change (1 : AddChar W ℂ) (T.act i e) * v ((1:L)⁻¹ * i) = v i
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    funext i
    change (x.left (T.act i e) * y.left (T.act x.right⁻¹ (T.act i e))) *
      v ((x.right * y.right)⁻¹ * i) =
      x.left (T.act i e) * (y.left (T.act (x.right⁻¹ * i) e) *
        v (y.right⁻¹ * (x.right⁻¹ * i)))
    rw [T.comp, mul_inv_rev, mul_assoc, mul_assoc]

variable [Fintype L]
def orbitRep (e : W) : FDRep ℂ (Whole T) := FDRep.of (monomial T e)

theorem trace_formula [DecidableEq L] (e : W) (x : Whole T) :
    (orbitRep T e).character x =
      if x.right = 1 then ∑ i : L, x.left (T.act i e) else 0 := by
  change LinearMap.trace ℂ (L → ℂ) (monomial T e x) = _
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ L)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply]
  change (∑ i : L, x.left (T.act i e) * (Pi.single i (1:ℂ) : L → ℂ) (x.right⁻¹*i)) = _
  by_cases h : x.right = 1
  · simp [h]
  · have hn (i : L) : x.right⁻¹*i ≠ i := by
      intro hi
      exact h (inv_eq_one.mp (mul_right_cancel (hi.trans (one_mul i).symm)))
    simp [h, hn]

variable [Fintype W]

omit [Group L] in
/-- Fourier inversion at a single point, including the factor |W|. -/
theorem coefficient [DecidableEq W] (b : L → W) (w : W) :
    (∑ a : AddChar W ℂ, (∑ i : L, a (b i)) * a (-w)) =
      ∑ i : L, if b i = w then (Fintype.card W : ℂ) else 0 := by
  simp_rw [Finset.sum_mul, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp only [AddChar.sum_apply_eq_ite, sub_eq_zero]

/-- For a free orbit, orthogonality gives character norm one. -/
theorem simple_orbit (e : W) (inj : Function.Injective fun i => T.act i e) :
    CategoryTheory.Simple (orbitRep T e) := by
  classical
  let : Fintype (Whole T) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  apply (FDRep.simple_iff_char_is_norm_one _).2
  rw [← Equiv.sum_comp (SemidirectProduct.equivProd (φ := dualOp T)).symm,
    Fintype.sum_prod_type]
  have aux (a : AddChar W ℂ) :
      (∑ i : L, (orbitRep T e).character ⟨a,i⟩ *
       (orbitRep T e).character ((⟨a,i⟩ : Whole T)⁻¹)) =
      (∑ i : L, a (T.act i e)) * ∑ j : L, a (-(T.act j e)) := by
    rw [Finset.sum_eq_single (1:L)]
    · simp [trace_formula, AddChar.inv_apply]
    · intro i _ hi
      simp [trace_formula, hi]
    · simp
  change (∑ a : AddChar W ℂ, ∑ i : L, (orbitRep T e).character ⟨a,i⟩ *
       (orbitRep T e).character ((⟨a,i⟩ : Whole T)⁻¹)) = _
  simp_rw [aux, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [coefficient (fun i => T.act i e), inj.eq_iff]
  rw [Whole, SemidirectProduct.card]
  simp [Nat.card_eq_fintype_card, mul_comm]

/-- A missing translate by 9z forces a nonzero Fourier coefficient outside the 9-torsion. -/
theorem fourier_gap (b : L → W) (inj : Function.Injective b) (z : W)
    (miss : ∀ i, b i ≠ b 1 + (9:ℕ) • z) :
    ∃ a : AddChar W ℂ, (∑ i, a (b i)) ≠ 0 ∧ a ^ 9 ≠ 1 := by
  classical
  by_contra! h
  have same : (∑ a : AddChar W ℂ, (∑ i, a (b i)) * a (-(b 1 + (9:ℕ) • z))) =
      ∑ a : AddChar W ℂ, (∑ i, a (b i)) * a (-(b 1)) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : (∑ i, a (b i)) = 0
    · simp [hz]
    · have he : a z ^ 9 = 1 := by rw [← pow_apply, h a hz, one_apply]
      rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, AddChar.map_add_eq_mul,
        AddChar.map_nsmul_eq_pow, he, mul_one]
  rw [coefficient, coefficient] at same
  simp [miss, inj.eq_iff] at same
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card W : ℂ) ≠ 0) same.symm

theorem refute (e z : W) (inj : Function.Injective fun i => T.act i e)
    (miss : ∀ i, T.act i e ≠ e + (9:ℕ) • z)
    (cW : Nat.card W = 3^57) (cL : Nat.card L = 3^55) :
    ¬ (∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P →
      ∀ V : FDRep ℂ P, CategoryTheory.Simple V → ∀ x : P, V.character x ≠ 0 →
        orderOf x ∣ Nat.card P / Module.finrank ℂ V ^ 2) := by
  classical
  intro claim
  let : Fintype (Whole T) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  have cP : Nat.card (Whole T) = 3^112 := by
    rw [Whole, SemidirectProduct.card, cL, Nat.card_eq_fintype_card, AddChar.card_eq,
      ← Nat.card_eq_fintype_card, cW]
    norm_num
  have pgrp : IsPGroup 3 (Whole T) := IsPGroup.of_card_dvd_pow (dvd_of_eq cP)
  have dim : Module.finrank ℂ (orbitRep T e) = 3^55 := by
    change Module.finrank ℂ (L → ℂ) = _
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, cL]
  obtain ⟨a, ha, hb⟩ := fourier_gap (fun i => T.act i e) inj z (by simpa only [T.id] using miss)
  let m : AddChar W ℂ →* Whole T := SemidirectProduct.inl
  have hm : (orbitRep T e).character (m a) ≠ 0 := by
    simpa [m, trace_formula] using ha
  have hd := claim 3 (by decide) (by decide) (Whole T) inferInstance inferInstance pgrp (orbitRep T e)
    (simple_orbit T e inj) (m a) hm
  rw [cP, dim, show (3:ℕ)^112 / (3^55)^2 = 9 by norm_num,
    orderOf_dvd_iff_pow_eq_one] at hd
  apply hb
  apply (show Function.Injective m from SemidirectProduct.inl_injective)
  rw [map_pow, map_one, hd]

end Orbit
end WildeExample

end

/- ## A group of order 729 and a homomorphism to the integers modulo nine -/

namespace WildeExample

abbrev C := ZMod 27
abbrev R := C × C

/-- A principal unit written as its two nonconstant coefficients in the basis t, t²,
where t³ = -3t over ℤ/27ℤ. -/
@[ext] structure U where
  v : R

def compU (x y : R) : R :=
  (x.1 + y.1 - 3 * (x.1*y.2 + x.2*y.1), x.2+y.2+x.1*y.1-3*x.2*y.2)

def recip (b : C) : C := 1 + 3*b + 9*b^2

lemma recip_spec (b : C) : (1-3*b) * recip b = 1 := by
  calc
    _ = 1 - 27*b^3 := by unfold recip; ring
    _ = _ := by rw [show (27:C) = 0 by decide, zero_mul, sub_zero]

def invU (x : R) : R :=
  let d := recip (2*x.2 - 3*x.2^2 - x.1^2)
  (-x.1*d, (x.1^2-(1-3*x.2)*x.2)*d)

lemma invU_spec (x : R) : compU (invU x) x = 0 := by
  let b := 2*x.2 - 3*x.2^2 - x.1^2
  apply Prod.ext
  · change (compU (invU x) x).1 = 0
    calc
      _ = x.1 * (1 - (1-3*b)*recip b) := by unfold invU compU b; dsimp; ring
      _ = _ := by rw [recip_spec, sub_self, mul_zero]
  · change (compU (invU x) x).2 = 0
    calc
      _ = x.2 * (1 - (1-3*b)*recip b) := by unfold invU compU b; dsimp; ring
      _ = _ := by rw [recip_spec, sub_self, mul_zero]

instance : CommGroup U where
  one := ⟨0⟩
  mul x y := ⟨compU x.v y.v⟩
  inv x := ⟨invU x.v⟩
  one_mul x := by apply U.ext; change compU 0 x.v = x.v; simp [compU]
  mul_one x := by apply U.ext; change compU x.v 0 = x.v; simp [compU]
  inv_mul_cancel x := U.ext (invU_spec x.v)
  mul_comm x y := by
    apply U.ext
    change compU x.v y.v = compU y.v x.v
    apply Prod.ext <;> simp only [compU] <;> ring
  mul_assoc x y z := by
    apply U.ext
    change compU (compU x.v y.v) z.v = compU x.v (compU y.v z.v)
    apply Prod.ext <;> simp only [compU] <;> ring

def uvEquiv : U ≃ R := ⟨U.v,U.mk, fun _ => rfl,fun _ => rfl⟩
instance : Fintype U := Fintype.ofEquiv R uvEquiv.symm

@[simp] lemma U_one : (1:U).v = 0 := rfl
lemma U_mul (x y : U) : (x*y).v = compU x.v y.v := rfl

/-- The slope of (a,b) is a/(1-3b) modulo 27. -/
def slope (x : R) : C := x.1 * recip x.2
lemma slope_spec (x : R) : (1-3*x.2)*slope x = x.1 := by
  unfold slope
  rw [mul_left_comm, recip_spec, mul_one]

lemma slope_unique (x : R) (y : C) (h : (1-3*x.2)*y = x.1) : slope x = y := by
  unfold slope
  rw [← h, mul_right_comm, recip_spec, one_mul]

def combine (a b : C) := (a+b) * recip (a*b)

lemma slope_comp (x y : R) :
    slope (compU x y) = combine (slope x) (slope y) := by
  apply slope_unique
  have hr : 1 - 3*(compU x y).2 =
      (1-3*x.2)*(1-3*y.2)*(1-3*(slope x*slope y)) := by
    calc
      _ = (1-3*x.2)*(1-3*y.2) - 3*(x.1*y.1) := by simp only [compU]; ring
      _ = (1-3*x.2)*(1-3*y.2) - 3*((1-3*x.2)*slope x*((1-3*y.2)*slope y)) := by
        rw [slope_spec, slope_spec]
      _ = _ := by ring
  rw [hr, mul_assoc, combine, mul_left_comm (1 - 3 * (slope x * slope y)), recip_spec, mul_one]
  calc
    _ = (1-3*y.2)*((1-3*x.2)*slope x) + (1-3*x.2)*((1-3*y.2)*slope y) := by ring
    _ = _ := by rw [slope_spec, slope_spec]; simp only [compU]; ring

/-- The unique j modulo nine such that the slope is the combination of some
ε in {0,1,-1} with 3j. The kernel checks the addition law for all 729 pairs below. -/
def logSlope (a : C) : ZMod 9 :=
  match a.val with
  | 0 => 0 | 1 => 0 | 2 => 7 | 3 => 1 | 4 => 7 | 5 => 5 | 6 => 2
  | 7 => 5 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 1 | 12 => 4 | 13 => 1
  | 14 => 8 | 15 => 5 | 16 => 8 | 17 => 6 | 18 => 6 | 19 => 6 | 20 => 4
  | 21 => 7 | 22 => 4 | 23 => 2 | 24 => 8 | 25 => 2 | _ => 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma log_add : ∀ a b : C, logSlope (combine a b) = logSlope a + logSlope b := by
  decide +kernel

def phi (x : U) := logSlope (slope x.v)

lemma phi_mul (x y : U) : phi (x*y) = phi x + phi y := by
  simp only [phi, U_mul, slope_comp, log_add]
@[simp] lemma phi_one : phi 1 = 0 := by decide
lemma phi_nine : phi ⟨(9,0)⟩ = 3 := by decide
lemma phi_onto : Function.Surjective phi := by
  have ha : ∀ i : ZMod 9, ∃ a : C, logSlope a = i := by decide +kernel
  intro i
  obtain ⟨a,ha⟩ := ha i
  exact ⟨⟨(a,0)⟩, by simpa [phi,slope,recip] using ha⟩

end WildeExample

/- ## A cocycle on the group of order nine and its lift to nine coordinates -/

namespace WildeExample

abbrev K := ZMod 3 × ZMod 3
abbrev S := ZMod 9 × ZMod 3

/-- Index the affine maps by powers of two commuting generators. -/
def tinyG (x : S) : S :=
  (x.1+1-3*(x.2.val : ZMod 9), x.2+(x.1.val : ZMod 3))
def tinyH (x : S) : S := (-2*x.1, x.2+1)
def tiny (k : K) (x : S) : S := tinyG^[k.1.val] (tinyH^[k.2.val] x)
def shift (k : K) := tiny k 0
def linPart (k : K) (x : S) := tiny k x - shift k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma linPart_add : ∀ k : K, ∀ x y : S,
    linPart k (x+y) = linPart k x + linPart k y := by decide +kernel

def alpha (k : K) : S →+ S where
  toFun := linPart k
  map_add' := linPart_add k
  map_zero' := by simp [linPart, shift]

lemma shift_cocycle : ∀ k j : K, shift (k+j) = shift k + alpha k (shift j) := by
  decide +kernel
lemma shift_inj : Function.Injective shift := by
  have h : ∀ k j : K, shift k = shift j → k = j := by decide +kernel
  exact fun {k j} => h k j
lemma shift_gap : ∀ k, (3,0) ≠ shift k := by decide +kernel
@[simp] lemma shift_zero : shift 0 = 0 := by decide

def weight (j : K) (a : ZMod 9) : S :=
  let w := linPart j (1,0)
  (a * w.1, (a.val : ZMod 3) * w.2)

set_option maxHeartbeats 4000000 in
lemma weight_add : ∀ j : K, ∀ a b, weight j (a+b) = weight j a + weight j b := by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma weight_cov : ∀ k j : K, ∀ a, weight (k+j) a = alpha k (weight j a) := by
  decide +kernel
@[simp] lemma weight_zero (j : K) : weight j 0 = 0 := by simp [weight]
lemma weight_nine : weight 0 3 = (3,0) := by decide
set_option maxHeartbeats 4000000 in
lemma weight_span : ∀ s : S, ∃ a b : ZMod 9, weight 0 a + weight (1,0) b = s := by
  decide +kernel

/-- The equivariant surjection from the nine copies of U to the small additive group. -/
def total (u : K → U) : S := ∑ j : K, weight j (phi (u j))
@[simp] lemma total_one : total 1 = 0 := by simp [total]
lemma total_mul (u v : K → U) : total (u*v) = total u + total v := by
  simp [total, phi_mul, weight_add, Finset.sum_add_distrib]
lemma total_inv (u : K → U) : total (u⁻¹) = -total u := by
  exact eq_neg_of_add_eq_zero_left (by rw [← total_mul, inv_mul_cancel,total_one])
lemma total_cov (k : K) (u : K → U) :
    total (fun j => u (j-k)) = alpha k (total u) := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.addLeft k), map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [add_sub_cancel_left,weight_cov]

lemma total_single (j : K) (x : U) :
    total (fun i => if i = j then x else 1) = weight j (phi x) := by
  unfold total
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

lemma total_surj : Function.Surjective total := by
  intro s
  obtain ⟨a,b,h⟩ := weight_span s
  obtain ⟨x,rfl⟩ := phi_onto a
  obtain ⟨y,rfl⟩ := phi_onto b
  exact ⟨(fun i => if i = (0:K) then x else 1) *
    (fun i => if i = ((1,0):K) then y else 1), by rw [total_mul,total_single,total_single,h]⟩

def totalHom : (K → U) →* Multiplicative S where
  toFun u := Multiplicative.ofAdd (total u)
  map_one' := by rw [total_one]; rfl
  map_mul' u v := by rw [total_mul]; rfl

lemma card_U : Nat.card U = 3^6 := by
  rw [Nat.card_congr uvEquiv, Nat.card_eq_fintype_card]
  simp [R,C,ZMod.card]
lemma card_K : Nat.card K = 9 := by
  simp [Nat.card_eq_fintype_card,K,ZMod.card]
lemma card_kernel : Nat.card totalHom.ker = 3^51 := by
  have hs : Function.Surjective totalHom := fun s => by
    obtain ⟨u,hu⟩ := total_surj s.toAdd
    exact ⟨u, congrArg Multiplicative.ofAdd hu⟩
  have h := Subgroup.card_ker_mul_card_of_surjective hs
  have cS : Nat.card (Multiplicative S) = 27 := by
    simp [Nat.card_eq_fintype_card, S, ZMod.card]
  rw [cS, Nat.card_fun, card_K,card_U] at h
  omega

end WildeExample

/- ## The subgroup defined by the lifted cocycle and its cardinality -/

namespace WildeExample

/-- The preimage of the graph of the small cocycle inside the wreath product. -/
structure H where
  u : K → U
  k : K
  ok : total u = shift k

theorem H.ext {x y : H} (hu : x.u = y.u) (hk : x.k = y.k) : x = y := by
  cases x
  cases y
  congr

def multH (x y : H) : H where
  u := x.u * (fun j => y.u (j-x.k))
  k := x.k + y.k
  ok := by rw [total_mul,total_cov,x.ok,y.ok,shift_cocycle]

def invH (x : H) : H where
  u := fun j => (x.u⁻¹) (j-(-x.k))
  k := -x.k
  ok := by
    rw [total_cov,total_inv,x.ok,map_neg]
    have h := shift_cocycle (-x.k) x.k
    rw [neg_add_cancel,shift_zero] at h
    exact (eq_neg_of_add_eq_zero_left h.symm).symm

instance : Group H where
  one := ⟨1,0,by rw [total_one,shift_zero]⟩
  mul := multH
  inv := invH
  one_mul x := by
    apply H.ext
    · funext j
      change (1:U)*x.u (j-0) = x.u j
      simp
    · exact zero_add _
  mul_one x := by
    apply H.ext
    · funext j
      exact mul_one (x.u j)
    · exact add_zero _
  inv_mul_cancel x := by
    apply H.ext
    · funext j
      exact inv_mul_cancel (x.u (j-(-x.k)))
    · exact neg_add_cancel _
  mul_assoc x y z := by
    apply H.ext
    · funext j
      change x.u j * y.u (j-x.k) * z.u (j-(x.k+y.k)) =
        x.u j * (y.u (j-x.k) * z.u (j-x.k-y.k))
      rw [mul_assoc,sub_sub]
    · exact add_assoc _ _ _

lemma H_u_inj : Function.Injective H.u := by
  intro x y he
  exact H.ext he (shift_inj (x.ok.symm.trans ((congrArg total he).trans y.ok)))

noncomputable def fiberEquiv : H ≃ totalHom.ker × K := by
  choose r hr using (fun k : K => total_surj (shift k))
  exact {
    toFun := fun x => (⟨x.u * (r x.k)⁻¹, by
      change total (x.u*(r x.k)⁻¹) = 0
      rw [total_mul,total_inv,x.ok,hr,add_neg_cancel]⟩,x.k)
    invFun := fun y => ⟨y.1.val * r y.2,y.2,by
      have h : total y.1.val = 0 := y.1.property
      rw [total_mul,h,zero_add,hr]⟩
    left_inv := fun x => H_u_inj (inv_mul_cancel_right _ _)
    right_inv := fun y => Prod.ext (Subtype.ext (mul_inv_cancel_right _ _)) rfl }

noncomputable instance : Fintype H := Fintype.ofEquiv _ fiberEquiv.symm

lemma card_H : Nat.card H = 3^53 := by
  rw [Nat.card_congr fiberEquiv,Nat.card_prod,card_kernel,card_K]
  norm_num

abbrev D := Multiplicative (ZMod 9)
def scalar (d : D) : C := 4^d.toAdd.val
@[simp] lemma scalar_one : scalar 1 = 1 := by decide
lemma scalar_mul : ∀ d f : D, scalar (d*f) = scalar d * scalar f := by decide +kernel
lemma scalar_inj : Function.Injective scalar := by
  have h : ∀ d f : D, scalar d = scalar f → d = f := by decide +kernel
  exact fun {d f} => h d f

abbrev Lg := D × H
abbrev Wt := C × (K → R)

lemma card_Lg : Nat.card Lg = 3^55 := by
  have hd : Nat.card D = 9 := by simp [D,Nat.card_eq_fintype_card,ZMod.card]
  rw [Nat.card_prod,hd,card_H]
  norm_num

lemma card_Wt : Nat.card Wt = 3^57 := by
  have hc : Nat.card C = 27 := by simp [C,Nat.card_eq_fintype_card,ZMod.card]
  rw [Nat.card_prod,Nat.card_fun,card_K,Nat.card_prod,hc]
  norm_num

end WildeExample

/- ## The action on the weight group and the missing translate -/

namespace WildeExample

/-- A single coordinate of the linear action, with an extra homogeneous coordinate c. -/
def stepR (u : U) (c : C) (r : R) : R :=
  (c*u.v.1 + r.1 - 3*(u.v.1*r.2+u.v.2*r.1),
   c*u.v.2 + r.2 + u.v.1*r.1 - 3*u.v.2*r.2)
def scaleR (d : C) (r : R) : R := (d*r.1,d*r.2)

lemma step_comp (u v : U) (c : C) (r : R) :
    stepR (u*v) c r = stepR u c (stepR v c r) := by
  apply Prod.ext <;> simp only [stepR,U_mul,compU] <;> ring

lemma step_scale (u : U) (d c : C) (r : R) :
    stepR u (d*c) (scaleR d r) = scaleR d (stepR u c r) := by
  apply Prod.ext <;> simp only [stepR,scaleR] <;> ring

lemma scale_comp (a b : C) (r : R) :
    scaleR (a*b) r = scaleR a (scaleR b r) := by
  simp [scaleR,mul_assoc]

@[simp] lemma scale_one (r : R) : scaleR 1 r = r := by simp [scaleR]
@[simp] lemma step_one (c : C) (r : R) : stepR 1 c r = r := by simp [stepR]
@[simp] lemma step_base (u : U) : stepR u 1 0 = u.v := by simp [stepR]

lemma scale_inj (d : D) : Function.Injective (scaleR (scalar d)) := by
  intro r s he
  have h := congrArg (scaleR (scalar d⁻¹)) he
  simpa only [← scale_comp, ← scalar_mul, inv_mul_cancel, scalar_one, scale_one] using h

def op (g : Lg) (x : Wt) : Wt :=
  (scalar g.1 * x.1, fun j =>
    scaleR (scalar g.1) (stepR (g.2.u j) x.1 (x.2 (j-g.2.k))))

lemma op_add (g : Lg) (x y : Wt) : op g (x+y) = op g x + op g y := by
  apply Prod.ext
  · exact mul_add _ _ _
  · funext j
    apply Prod.ext <;>
      simp only [op, scaleR, stepR, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring

def action : WeightAction Lg Wt where
  act g := {
    toFun := op g
    map_add' := op_add g
    map_zero' := by
      have h := op_add g 0 0
      rw [zero_add] at h
      exact (add_left_cancel ((add_zero _).trans h)).symm }
  id x := by
    change op 1 x = x
    apply Prod.ext
    · change scalar 1 * x.1 = x.1
      rw [scalar_one,one_mul]
    · funext j
      change scaleR (scalar 1) (stepR 1 x.1 (x.2 (j-0))) = x.2 j
      rw [scalar_one,scale_one,step_one,sub_zero]
  comp g h x := by
    change op (g*h) x = op g (op h x)
    apply Prod.ext
    · change scalar (g.1*h.1)*x.1 = scalar g.1*(scalar h.1*x.1)
      rw [scalar_mul,mul_assoc]
    · funext j
      change scaleR (scalar (g.1*h.1))
          (stepR (g.2.u j * h.2.u (j-g.2.k)) x.1 (x.2 (j-(g.2.k+h.2.k)))) =
        scaleR (scalar g.1) (stepR (g.2.u j) (scalar h.1*x.1)
          (scaleR (scalar h.1) (stepR (h.2.u (j-g.2.k)) x.1 (x.2 (j-g.2.k-h.2.k)))))
      rw [scalar_mul,scale_comp,step_comp,step_scale,sub_sub]

def basePt : Wt := (1,0)
def offset : Wt := (0,fun j => if j = 0 then (1,0) else 0)

lemma orbit_value (g : Lg) :
    action.act g basePt = (scalar g.1,fun j => scaleR (scalar g.1) (g.2.u j).v) := by
  change op g basePt = _
  simp [op,basePt]

lemma orbit_inj : Function.Injective (fun g => action.act g basePt) := by
  intro g h he
  change action.act g basePt = action.act h basePt at he
  rw [orbit_value,orbit_value] at he
  have hd : scalar g.1 = scalar h.1 := congrArg Prod.fst he
  apply Prod.ext (scalar_inj hd)
  apply H_u_inj
  funext j
  apply U.ext
  apply scale_inj h.1
  rw [hd] at he
  exact congrFun (congrArg Prod.snd he) j

lemma orbit_miss (g : Lg) : action.act g basePt ≠ basePt + (9:ℕ) • offset := by
  intro he
  rw [orbit_value] at he
  have hd : scalar g.1 = 1 := by
    simpa [basePt,offset] using congrArg Prod.fst he
  have hu : g.2.u = (fun i => if i = 0 then (⟨(9,0)⟩ : U) else 1) := by
    funext j
    apply U.ext
    have h := congrFun (congrArg Prod.snd he) j
    by_cases hj : j = 0
    · simpa [basePt,offset,hd,hj,show (9:R) * ((1,0):R) = (9,0) by decide] using h
    · simpa [basePt,offset,hd,hj] using h
  have hok := g.2.ok
  rw [hu,total_single,phi_nine,weight_nine] at hok
  exact shift_gap _ hok

end WildeExample

namespace Kourovka.«19.108»

open WildeExample

/-- A 3-group of order 3^112 and a simple representation of degree 3^55 give a counterexample. -/
theorem not_kourovka_19_108 :
    ¬ (∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P →
      ∀ V : FDRep ℂ P, CategoryTheory.Simple V → ∀ x : P, V.character x ≠ 0 →
        orderOf x ∣ Nat.card P / Module.finrank ℂ V ^ 2) :=
  refute action basePt offset orbit_inj orbit_miss card_Wt card_Lg

#print axioms not_kourovka_19_108

end Kourovka.«19.108»
