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

module

public import FormalConjecturesUtil

/-!
# Partial results on the Olson conjectures

The definitions and elementary API below come from the supplied problem.
The final theorems cover explicit families and sufficient conditions.
-/

@[expose] public section

namespace Arxiv.«2612.03591»

/-- A finite subset `A` of an abelian group is zero-sum free if no nonempty subset of `A` has
sum zero. -/
def IsZeroSumFree {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∑ x ∈ S, x ≠ 0

instance {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    Decidable (IsZeroSumFree A) :=
  decidable_of_iff (∀ S ∈ A.powerset, S.Nonempty → ∑ x ∈ S, x ≠ 0) (by simp [IsZeroSumFree])

/-- The Olson constant of an abelian group `G`: the least `k` such that every `k`-element subset
of `G` contains a nonempty zero-sum subset. -/
noncomputable def olsonConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {k : ℕ | ∀ A : Finset G, A.card = k → ¬ IsZeroSumFree A}

/-- The empty subset is vacuously zero-sum free. -/
@[category API, AMS 5 11]
theorem isZeroSumFree_empty {G : Type*} [AddCommGroup G] :
    IsZeroSumFree (∅ : Finset G) := by
  intro S hS hne
  exact (hne.ne_empty (Finset.subset_empty.mp hS)).elim

/-- Any subset containing `0` is not zero-sum free. -/
@[category API, AMS 5 11]
theorem not_isZeroSumFree_of_zero_mem {G : Type*} [AddCommGroup G] {A : Finset G} (h0 : 0 ∈ A) :
    ¬ IsZeroSumFree A := fun h =>
  h {0} (Finset.singleton_subset_iff.mpr h0) (Finset.singleton_nonempty 0) (by simp)

/-- For every finite abelian group `G`, the Olson constant is at most $|G|$ (the whole group
contains `0`). In particular, the defining set of `olsonConstant G` is nonempty. -/
@[category API, AMS 5 11 20]
theorem olsonConstant_le_card (G : Type*) [AddCommGroup G] [Fintype G] :
    olsonConstant G ≤ Fintype.card G :=
  Nat.sInf_le fun A hA =>
    not_isZeroSumFree_of_zero_mem (by rw [Finset.eq_univ_of_card A hA]; exact Finset.mem_univ 0)

/-- Any zero-sum free subset `A` gives a strict lower bound `A.card < olsonConstant G`. -/
@[category API, AMS 5 11 20]
theorem lt_olsonConstant_of_isZeroSumFree {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : IsZeroSumFree A) : A.card < olsonConstant G := by
  by_contra hle
  rw [not_lt] at hle
  have hne : {k : ℕ | ∀ B : Finset G, B.card = k → ¬ IsZeroSumFree B}.Nonempty :=
    ⟨Fintype.card G, fun B hB =>
      not_isZeroSumFree_of_zero_mem (by rw [Finset.eq_univ_of_card B hB]; exact Finset.mem_univ 0)⟩
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hle
  exact Nat.sInf_mem hne B hBcard fun S hS hSne => hA S (hS.trans hBA) hSne

open Finset AddMonoidAlgebra

namespace Bounds

variable {G : Type*} [AddCommGroup G] {ι : Type*}

noncomputable def diff (p : ℕ) (x : G) : AddMonoidAlgebra (ZMod p) G :=
  1 - single x 1

variable (p : ℕ) [hp : Fact p.Prime]

private theorem coeff_at_zero {A : Finset G} (hA : IsZeroSumFree A) :
    (∏ x ∈ A, diff p x).coeff 0 = 1 := by
  classical
  have expand (S : Finset G) :
      (∏ x ∈ S, -single x (1 : ZMod p)) =
        single (∑ x ∈ S, x) ((-1 : ZMod p) ^ S.card) := by
    induction S using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | @insert x S hx ih =>
      rw [prod_insert hx, ih, sum_insert hx, card_insert_of_notMem hx, pow_succ',
        ← AddMonoidAlgebra.single_neg, single_mul_single]
  simp only [diff, sub_eq_add_neg, prod_one_add, coeff_sum, Finsupp.finsetSum_apply]
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  intro S hS hne
  have hs := hA S (mem_powerset.mp hS) (nonempty_iff_ne_empty.mpr hne)
  rw [expand]
  simp [hs]

private theorem diff_power (x : G) (j : ℕ) :
    diff p x ^ (p ^ j) = diff p ((p ^ j) • x) := by
  let : CharP (AddMonoidAlgebra (ZMod p) G) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) G)).injective p
  rw [diff, sub_pow_char_pow _ _ j (p := p), one_pow, single_pow, one_pow, diff]

private theorem replace_one (b : ι → G) (x : G)
    (hx : x ∈ AddSubgroup.closure (Set.range b)) (u : AddMonoidAlgebra (ZMod p) G)
    (hu : u * diff p x ≠ 0) : ∃ i, u * diff p (b i) ≠ 0 := by
  by_contra! hall
  have hfix : ∀ i, u * single (b i) 1 = u := by
    intro i
    have h := hall i
    rw [diff, mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have fixed : u * single x 1 = u := by
    clear hu
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hfix i
    | zero => rw [← AddMonoidAlgebra.one_def, mul_one]
    | add y z _ _ hy hz =>
      rw [show single (y + z) (1 : ZMod p) = single y 1 * single z 1 by
            rw [single_mul_single, one_mul], ← mul_assoc, hy, hz]
    | neg y _ hy =>
      calc
        u * single (-y) 1 = (u * single y 1) * single (-y) 1 := by rw [hy]
        _ = u := by rw [mul_assoc, single_mul_single, add_neg_cancel, one_mul,
                       ← AddMonoidAlgebra.one_def, mul_one]
  exact hu (by rw [diff, mul_sub, mul_one, fixed, sub_self])

variable [Fintype ι]

private theorem replace_all {X : Type*} (b : ι → G) (v : X → G) (w : X → ℕ) (A : Finset X)
    (hgen : ∀ x ∈ A, v x ∈ AddSubgroup.closure (Set.range fun i => p ^ w x • b i))
    (u : AddMonoidAlgebra (ZMod p) G) (hu : u * ∏ x ∈ A, diff p (v x) ≠ 0) :
    ∃ c : ι → ℕ, (∑ i, c i) = (∑ x ∈ A, p ^ w x) ∧
      u * ∏ i, diff p (b i) ^ c i ≠ 0 := by
  classical
  induction A using Finset.induction_on generalizing u with
  | empty => exact ⟨fun _ => 0, by simp, by simpa using hu⟩
  | @insert x A hx ih =>
    have hm : (u * ∏ y ∈ A, diff p (v y)) * diff p (v x) ≠ 0 := by
      rw [prod_insert hx, mul_comm (diff p (v x)), ← mul_assoc] at hu
      exact hu
    obtain ⟨i, hi⟩ := replace_one p _ (v x) (hgen x (mem_insert_self _ _)) _ hm
    rw [← diff_power, mul_right_comm] at hi
    obtain ⟨c, hc, hprod⟩ := ih (fun y hy => hgen y (mem_insert_of_mem hy)) _ hi
    refine ⟨fun j => c j + if j = i then p ^ w x else 0, ?_, ?_⟩
    · rw [sum_add_distrib, hc, sum_insert hx]
      simp [add_comm]
    · have hif (j : ι) : diff p (b j) ^ (if j = i then p ^ w x else 0) =
          if j = i then diff p (b j) ^ (p ^ w x) else 1 := by split <;> simp
      simp only [pow_add, prod_mul_distrib, hif]
      rw [prod_ite_eq' _ i (fun j => diff p (b j) ^ (p ^ w x)), ite_eq_left (mem_univ _),
        mul_comm _ (diff p (b i) ^ (p ^ w x)), ← mul_assoc]
      exact hprod

/-- The product version allows repeated group elements on distinct indices. -/
theorem indexed_weight_bound {X : Type*} (b : ι → G) (a : ι → ℕ) (v : X → G) (w : X → ℕ)
    (hkill : ∀ i, p ^ a i • b i = 0) {A : Finset X} (hn : ∏ x ∈ A, diff p (v x) ≠ 0)
    (hgen : ∀ x ∈ A, v x ∈ AddSubgroup.closure (Set.range fun i => p ^ w x • b i)) :
    (∑ x ∈ A, p ^ w x) ≤ ∑ i, (p ^ a i - 1) := by
  obtain ⟨c, hc, hprod⟩ := replace_all p b v w A hgen 1 (by simpa using hn)
  rw [← hc]
  apply sum_le_sum
  intro i _
  by_contra! h
  have hle : p ^ a i ≤ c i := by omega
  have hzero : diff p (b i) ^ c i = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    rw [ht, pow_add, diff_power, hkill, diff, ← AddMonoidAlgebra.one_def, sub_self, zero_mul]
  exact hprod (by rw [prod_eq_zero (mem_univ i) hzero, mul_zero])

/-- Weighted zero-sum bound for generators killed by powers of one prime. -/
theorem weighted_bound (b : ι → G) (a : ι → ℕ) (w : G → ℕ)
    (hkill : ∀ i, p ^ a i • b i = 0) {A : Finset G} (hA : IsZeroSumFree A)
    (hgen : ∀ x ∈ A, x ∈ AddSubgroup.closure (Set.range fun i => p ^ w x • b i)) :
    (∑ x ∈ A, p ^ w x) ≤ ∑ i, (p ^ a i - 1) := by
  have hn : (1 : AddMonoidAlgebra (ZMod p) G) * ∏ x ∈ A, diff p x ≠ 0 := by
    rw [one_mul]
    intro h
    have h1 := coeff_at_zero p hA
    rw [h] at h1
    simp at h1
  exact indexed_weight_bound p b a id w hkill (by simpa using hn) hgen

/-- The unweighted bound needs no independence of the generators. -/
theorem generated_bound (b : ι → G) (a : ι → ℕ)
    (hkill : ∀ i, p ^ a i • b i = 0)
    (hgen : ∀ x, x ∈ AddSubgroup.closure (Set.range b)) {A : Finset G}
    (hA : IsZeroSumFree A) : A.card ≤ ∑ i, (p ^ a i - 1) := by
  simpa using weighted_bound p b a (fun _ => 0) hkill hA
    (fun x _ => by simpa using hgen x)

/-- The classical interval lower bound, with the strict triangular inequality. -/
theorem cyclic_lower {n k : ℕ} [NeZero n] (hk : k * (k + 1) < 2 * n) :
    k < olsonConstant (ZMod n) := by
  let I := (range (k+1)).erase 0
  have hcard : I.card = k := by simp [I, card_erase_of_mem]
  have hsum : ∑ x ∈ I, x < n := by
    have ht := sum_range_id_mul_two (k+1)
    have hs : ∑ x ∈ I, x ≤ ∑ x ∈ range (k+1), x := sum_le_sum_of_subset (erase_subset _ _)
    rw [Nat.add_sub_cancel, Nat.mul_comm (k+1)] at ht
    omega
  have hv (x : ℕ) (hx : x ∈ I) : (x : ZMod n).val = x := by
    apply ZMod.val_natCast_of_lt
    exact lt_of_le_of_lt (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx) hsum
  let B := I.image (fun x : ℕ => (x : ZMod n))
  have inj : Set.InjOn (fun x : ℕ => (x : ZMod n)) I := by
    intro x hx y hy he
    exact (hv x hx).symm.trans ((congrArg ZMod.val he).trans (hv y hy))
  have hB : B.card = k := (card_image_of_injOn inj).trans hcard
  rw [← hB]
  apply lt_olsonConstant_of_isZeroSumFree
  intro S hS hne hzero
  have hpos : 0 < ∑ z ∈ S, z.val := by
    apply sum_pos _ hne
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hS hz)
    rw [hv x hx]
    exact Nat.pos_of_ne_zero (mem_erase.mp hx).1
  have hlt : ∑ z ∈ S, z.val < n := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset hS) ?_
    unfold B
    rw [sum_image inj, sum_congr rfl (fun x hx => hv x hx)]
    exact hsum
  have hdvd : n ∣ ∑ z ∈ S, z.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simpa only [ZMod.natCast_zmod_val] using hzero
  exact (Nat.not_lt_of_le (Nat.le_of_dvd hpos hdvd)) hlt

/-- A numerical bound on zero-sum free sets sufficient for both original conclusions. -/
theorem both_of_triangle [Fintype G] {k : ℕ}
    (hk : k * (k + 1) < 2 * Fintype.card G)
    (h : ∀ A : Finset G, IsZeroSumFree A → A.card ≤ k) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  constructor
  · intro A hA hf
    have hle : A.card * A.card < 2 * Fintype.card G :=
      lt_of_le_of_lt (Nat.mul_le_mul (h A hf) ((h A hf).trans (Nat.le_succ k))) hk
    have hreal : (A.card : ℝ) * A.card < 2 * (Fintype.card G : ℝ) := by exact_mod_cast hle
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) * Fintype.card G by positivity),
      Real.sqrt_nonneg ((2 : ℝ) * Fintype.card G)]
  · have hle : olsonConstant G ≤ k + 1 := by
      refine Nat.sInf_le fun A ha hf => ?_
      have := h A hf
      omega
    exact hle.trans (cyclic_lower hk)

/-- A sufficient condition for arbitrary prime-power generators, including unequal orders. -/
theorem both_of_generators [Fintype G] (b : ι → G) (a : ι → ℕ)
    (hkill : ∀ i, p ^ a i • b i = 0)
    (hgen : ∀ x, x ∈ AddSubgroup.closure (Set.range b))
    (hnum : (∑ i, (p ^ a i - 1)) * ((∑ i, (p ^ a i - 1)) + 1) < 2 * Fintype.card G) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) :=
  both_of_triangle hnum (fun _ => generated_bound p b a hkill hgen)

private theorem triangle_power {q r : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) :
    r * (q - 1) * (r * (q - 1) + 1) < 2 * q ^ r := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 2 + z - 1 = z + 1 by omega]
  induction r, hr using Nat.le_induction with
  | base =>
    have hh : 0 < 2*z^3 + 3*z^2 + 3*z + 4 := by positivity
    nlinarith
  | succ r hr ih =>
    have ht : 3 * (z+1) ≤ r * (z+1) := Nat.mul_le_mul_right _ hr
    have ha : (r+1)*(z+1)*((r+1)*(z+1)+1) ≤ 2*(r*(z+1)*(r*(z+1)+1)) := by
      have hh := Nat.mul_le_mul_right (r*(z+1)) ht
      have hj := Nat.mul_le_mul_right (z+1) ht
      nlinarith
    rw [pow_succ]
    exact lt_of_le_of_lt ha (by nlinarith [Nat.zero_le (z*(2+z)^r)])

/-- Both conjectures for every direct power of a cyclic prime-power group of rank ≥ 3. -/
theorem both_homocyclic (a r : ℕ) (ha : 0 < a) (hr : 3 ≤ r) :
    (∀ A : Finset (Fin r → ZMod (p ^ a)),
      Real.sqrt (2 * Fintype.card (Fin r → ZMod (p ^ a))) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant (Fin r → ZMod (p ^ a)) ≤
      olsonConstant (ZMod (Fintype.card (Fin r → ZMod (p ^ a)))) := by
  let b : Fin r → Fin r → ZMod (p ^ a) := fun i => Pi.single i 1
  apply both_of_generators p b (fun _ => a)
  · intro i
    funext j
    simp [Pi.smul_apply, nsmul_eq_mul]
  · intro x
    have hx : x = ∑ i, (x i).val • b i := by
      funext j
      rw [Finset.sum_apply]
      simp [b, Pi.single_apply, smul_ite, nsmul_eq_mul]
    rw [hx]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  · have hq : 2 ≤ p ^ a := hp.out.two_le.trans (Nat.le_self_pow ha.ne' _)
    simpa [Fintype.card_fun, ZMod.card] using triangle_power hq hr

/-- Convert an injective list of natural representatives into an Olson lower bound. -/
theorem indexed_lower {n k : ℕ} [NeZero n] (f : ℕ → ℕ)
    (hsmall : ∀ i < k, f i < n)
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hnz : ∀ J ⊆ range k, J.Nonempty → ¬ n ∣ ∑ i ∈ J, f i) :
    k < olsonConstant (ZMod n) := by
  let g := fun i : ℕ => (f i : ZMod n)
  have hg : Set.InjOn g (range k) := by
    intro i hi j hj he
    have h := congrArg ZMod.val he
    dsimp [g] at h
    rw [ZMod.val_natCast_of_lt (hsmall i (mem_range.mp hi)),
        ZMod.val_natCast_of_lt (hsmall j (mem_range.mp hj))] at h
    exact hinj i (mem_range.mp hi) j (mem_range.mp hj) h
  have hc : ((range k).image g).card = k := (card_image_of_injOn hg).trans (card_range k)
  rw [← hc]
  apply lt_olsonConstant_of_isZeroSumFree
  intro S hS hne hs
  let J := (range k).filter (fun i => g i ∈ S)
  have hj : J ⊆ range k := filter_subset _ _
  have he : J.image g = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hi).2
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS hy)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hy⟩, rfl⟩
  have hne' : J.Nonempty := image_nonempty.mp (he.symm ▸ hne)
  apply hnz J hj hne'
  rw [← he, sum_image (hg.mono (show (J : Set ℕ) ⊆ ↑(range k) from hj))] at hs
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  exact hs

private theorem half_sum (k : ℕ) :
    4 * (∑ i ∈ range k, (i+1)/2) + k%2 = k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, show (k+1)*(k+1) = k*k+2*k+1 by ring]
    omega

/-- All even orders have a zero-sum free set at every size below the Erdős threshold. -/
theorem cyclic_even_lower {m k : ℕ} [NeZero (2*m)] (hk : k*k < 2*(2*m)) :
    k < olsonConstant (ZMod (2*m)) := by
  let w := fun i : ℕ => (i+1)/2
  let h := fun i : ℕ => if i%2 = 0 then 1 else 0
  let f := fun i : ℕ => w i + m * h i
  have ht : ∑ i ∈ range k, w i < m := by
    unfold w
    have := half_sum k
    omega
  have hw (i : ℕ) (hi : i < k) : w i < m :=
    lt_of_le_of_lt (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) ht
  apply indexed_lower f
  · intro i hi
    have := hw i hi
    unfold f h
    split <;> simp <;> omega
  · intro i hi j hj hij
    have hi' := hw i hi
    have hj' := hw j hj
    unfold f h at hij
    unfold w at *
    split_ifs at hij <;> simp only [mul_one, mul_zero] at hij <;> omega
  intro J hJ hne hd
  have hm : m ∣ ∑ i ∈ J, f i := dvd_trans (dvd_mul_left m 2) hd
  unfold f at hm
  rw [sum_add_distrib, ← mul_sum] at hm
  have hdw := (Nat.dvd_add_left (dvd_mul_right m (∑ i ∈ J, h i))).mp hm
  have hzero : ∑ i ∈ J, w i = 0 := Nat.eq_zero_of_dvd_of_lt hdw
    (lt_of_le_of_lt (sum_le_sum_of_subset hJ) ht)
  have hs : J = {0} := by
    apply eq_singleton_iff_nonempty_unique_mem.mpr
    refine ⟨hne, fun i hi => ?_⟩
    have hw0 := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
    rw [hzero] at hw0
    unfold w at hw0
    omega
  rw [hs, sum_singleton] at hd
  have h0 : f 0 = m := by simp [f, w, h]
  rw [h0] at hd
  have hm0 : 0 < m := by omega
  have := Nat.le_of_dvd hm0 hd
  omega

/-- At even orders the Erdős assertion for this group suffices for the Subocz comparison. -/
theorem subocz_of_erdos_even [Fintype G] (he : Even (Fintype.card G))
    (h : ∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) :
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  refine Nat.sInf_le fun A hsize hfree => ?_
  have hlt : (A.card : ℝ) < Real.sqrt (2 * Fintype.card G) :=
    lt_of_not_ge fun hc => h A hc hfree
  have hs := pow_lt_pow_left₀ hlt (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  rw [Real.sq_sqrt (by positivity), sq] at hs
  have hnat : A.card * A.card < 2 * Fintype.card G := by exact_mod_cast hs
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
  have hpos := Fintype.card_pos (α := G)
  rw [hm] at hnat hsize hpos
  let : NeZero (2*m) := ⟨hpos.ne'⟩
  exact (cyclic_even_lower hnat).ne hsize

/-- Negating 2 in the interval construction saves two units of positive sum. -/
theorem cyclic_shifted_lower {n k : ℕ} [NeZero n] (hn : 7 ≤ n)
    (hk : k*(k+1) < 2*(n+2)) : k < olsonConstant (ZMod n) := by
  by_cases hsmall : k ≤ 3
  · apply cyclic_lower
    have := Nat.mul_le_mul hsmall (show k+1 ≤ 4 by omega)
    omega
  have hkn : k < n-2 := by
    have h : 4 ≤ k := by omega
    have : k+2 < n := by nlinarith [Nat.mul_le_mul_right k h]
    omega
  let w := fun i : ℕ => if i = 1 then 0 else i+1
  let f := fun i : ℕ => if i = 1 then n-2 else i+1
  have hsum : (∑ i ∈ range k, w i) < n := by
    have h1 : 1 ∈ range k := mem_range.mpr (by omega)
    have ht : (∑ i ∈ range k, (i+1)) * 2 = k*(k+1) := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, add_mul,
        sum_range_id_mul_two]
      have hsub := Nat.sub_add_cancel (show 1 ≤ k by omega)
      nlinarith [congrArg (fun a => k*a) hsub]
    have hw (i : ℕ) : i+1 = w i + if i=1 then 2 else 0 := by
      by_cases hi : i = 1 <;> simp [w, hi]
    have hw' := sum_congr (s₁ := range k) rfl (fun i _ => hw i)
    rw [sum_add_distrib (f := w), sum_ite_eq' _ 1 (fun _ => 2), ite_eq_left h1] at hw'
    omega
  apply indexed_lower f
  · intro i hi
    unfold f
    split <;> omega
  · intro i hi j hj he
    unfold f at he
    split_ifs at he <;> omega
  intro J hJ hne hd
  have hrest (L : Finset ℕ) (hl : L ⊆ J) (h1 : 1 ∉ L) :
      (∑ i ∈ L, f i) < n := by
    have he : ∑ i ∈ L, f i = ∑ i ∈ L, w i := by
      apply sum_congr rfl
      intro i hi
      have hh : i ≠ 1 := by rintro rfl; contradiction
      simp [f, w, hh]
    rw [he]
    exact lt_of_le_of_lt (sum_le_sum_of_subset (hl.trans hJ)) hsum
  by_cases h1 : 1 ∈ J
  · let L := J.erase 1
    have hl : 1 ∉ L := notMem_erase _ _
    have hlt := hrest L (erase_subset _ _) hl
    rw [← add_sum_erase _ _ h1, show f 1 = n-2 by simp [f]] at hd
    change n ∣ n-2 + ∑ i ∈ L, f i at hd
    have hle := Nat.le_of_dvd (show 0 < n-2 + ∑ i ∈ L, f i by omega) hd
    have hd' : n ∣ (∑ i ∈ L, f i) - 2 := by
      rw [show n-2 + (∑ i ∈ L, f i) = n + ((∑ i ∈ L, f i)-2) by omega] at hd
      exact (Nat.dvd_add_right (dvd_refl n)).mp hd
    have he := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
    have hs : L ⊆ {0} := by
      intro i hi
      have hi' := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi
      have hi1 : i ≠ 1 := by rintro rfl; contradiction
      rw [show f i = i+1 by simp [f, hi1]] at hi'
      rw [mem_singleton]
      omega
    have hu := sum_le_sum_of_subset (f := f) hs
    rw [sum_singleton, show f 0 = 1 by simp [f]] at hu
    omega
  · have hpos : 0 < ∑ i ∈ J, f i := by
      apply sum_pos _ hne
      intro i _
      unfold f
      split <;> omega
    exact (Nat.not_lt_of_le (Nat.le_of_dvd hpos hd)) (hrest J Subset.rfl h1)

/-- Any Subocz violation at order at least 7, assuming Erdős for this group, has
an odd order and a witness in a narrow integer interval. -/
theorem gap_if_subocz_fails [Fintype G] (hn : 7 ≤ Fintype.card G)
    (h : ∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A)
    (hfail : ¬ olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G))) :
    Odd (Fintype.card G) ∧ ∃ A : Finset G, IsZeroSumFree A ∧
      A.card = olsonConstant (ZMod (Fintype.card G)) ∧
      A.card * A.card < 2 * Fintype.card G ∧
      2 * (Fintype.card G + 2) ≤ A.card * (A.card + 1) := by
  refine ⟨Nat.not_even_iff_odd.mp (fun he => hfail (subocz_of_erdos_even he h)), ?_⟩
  by_contra! bad
  apply hfail
  refine Nat.sInf_le fun A hsize hfree => ?_
  have hlt : (A.card : ℝ) < Real.sqrt (2 * Fintype.card G) :=
    lt_of_not_ge fun hc => h A hc hfree
  have hs := pow_lt_pow_left₀ hlt (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  rw [Real.sq_sqrt (by positivity), sq] at hs
  have hnat : A.card * A.card < 2 * Fintype.card G := by exact_mod_cast hs
  have htri := bad A hfree hsize hnat
  exact (cyclic_shifted_lower hn htri).ne hsize

#print axioms coeff_at_zero
#print axioms diff_power
#print axioms replace_one
#print axioms replace_all
#print axioms triangle_power
#print axioms half_sum

end Bounds

#print axioms isZeroSumFree_empty
#print axioms not_isZeroSumFree_of_zero_mem
#print axioms olsonConstant_le_card
#print axioms lt_olsonConstant_of_isZeroSumFree
#print axioms Bounds.both_of_triangle
#print axioms Bounds.indexed_lower
#print axioms Bounds.indexed_weight_bound
#print axioms Bounds.weighted_bound
#print axioms Bounds.generated_bound
#print axioms Bounds.cyclic_lower
#print axioms Bounds.both_of_generators
#print axioms Bounds.both_homocyclic
#print axioms Bounds.cyclic_even_lower
#print axioms Bounds.subocz_of_erdos_even
#print axioms Bounds.cyclic_shifted_lower
#print axioms Bounds.gap_if_subocz_fails

end Arxiv.«2612.03591»
