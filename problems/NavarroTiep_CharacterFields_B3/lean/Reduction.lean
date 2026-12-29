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
# Verified field-theoretic reduction for the Navarro–Tiep problem

Definitions and the base cases below are reproduced from the supplied problem.
The final equivalence leaves a representation-theoretic existence assertion.
-/

@[expose] public section

open CategoryTheory

namespace NavarroTiepCharacterFieldsConjecture

/-- The cyclotomic field $\mathbb{Q}_n = \mathbb{Q}(e^{2\pi i/n})$, viewed inside $\mathbb{C}$. -/
noncomputable def cyclotomicSubfield (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / n)}

/-- The field of values $\mathbb{Q}(\chi)$ of the character of a finite-dimensional complex
representation. -/
noncomputable def characterField {G : Type*} [Group G] [Fintype G] (V : FDRep ℂ G) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range V.character)

/-- The conductor of $\chi$: the least positive integer $n$ with
$\mathbb{Q}(\chi) \subseteq \mathbb{Q}_n$. -/
noncomputable def characterConductor {G : Type*} [Group G] [Fintype G] (V : FDRep ℂ G) : ℕ :=
  sInf { n : ℕ | 0 < n ∧ characterField V ≤ cyclotomicSubfield n }

/-- A finite group is quasi-simple when it is perfect and simple modulo its centre. -/
def IsQuasisimple (G : Type*) [Group G] : Prop :=
  commutator G = ⊤ ∧ IsSimpleGroup (G ⧸ Subgroup.center G)

/-- A $p$-element is an element whose order is a power of $p$. -/
def IsPElement {G : Type*} [Group G] (p : ℕ) (g : G) : Prop :=
  ∃ k : ℕ, orderOf g = p ^ k

/-- The identity is a $p$-element for every $p$. -/
@[category test, AMS 20]
theorem isPElement_one {G : Type*} [Group G] (p : ℕ) : IsPElement p (1 : G) :=
  ⟨0, by simp [orderOf_one]⟩

/-- The first cyclotomic field is $\mathbb{Q}$. -/
@[category test, AMS 20]
theorem cyclotomicSubfield_one : cyclotomicSubfield 1 = ⊥ := by
  simp [cyclotomicSubfield, Complex.exp_two_pi_mul_I]

/-- The value $\chi(1)$ is the degree, hence lies in $\mathbb{Q}$. -/
@[category API, AMS 20]
theorem character_one_mem_bot {G : Type*} [Group G] [Fintype G] (V : FDRep ℂ G) :
    V.character 1 ∈ (⊥ : IntermediateField ℚ ℂ) := by
  rw [FDRep.char_one]
  exact natCast_mem _ _

/-- If the $p$-part of the conductor is trivial, then $g = 1$ witnesses the conclusion of
Conjecture B3: $\mathbb{Q}(\chi(1)) = \mathbb{Q} = \mathbb{Q}_1$ and the degree is $1$. -/
@[category test, AMS 20]
theorem navarro_tiep_a_zero {G : Type*} [Group G] [Fintype G] (p : ℕ) (hp : p.Prime)
    (V : FDRep ℂ G) (ha : (characterConductor V).factorization p = 0) :
    ∃ g : G, IsPElement p g ∧
      IntermediateField.adjoin ℚ {V.character g} ≤
        cyclotomicSubfield (p ^ (characterConductor V).factorization p) ∧
      ¬ p ∣ Module.finrank ℚ
          (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
        Module.finrank ℚ (IntermediateField.adjoin ℚ {V.character g}) := by
  refine ⟨1, isPElement_one p, ?_, ?_⟩
  · rw [ha, pow_zero, cyclotomicSubfield_one, FDRep.char_one]
    exact IntermediateField.adjoin_simple_le_iff.mpr (natCast_mem _ _)
  · rw [ha, pow_zero, cyclotomicSubfield_one, FDRep.char_one]
    have hbot : IntermediateField.adjoin ℚ {(Module.finrank ℂ V : ℂ)} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr (natCast_mem _ _)
    rw [hbot]
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ) = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr rfl
    rw [h1, Nat.div_self (by decide : 0 < 1)]
    exact hp.not_dvd_one


open IntermediateField Module

local instance cycExt (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (cyclotomicSubfield n) :=
  (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).intermediateField_adjoin_isCyclotomicExtension ℚ

local instance cycFinite (n : ℕ) [NeZero n] : FiniteDimensional ℚ (cyclotomicSubfield n) :=
  IsCyclotomicExtension.finiteDimensional {n} ℚ _

theorem cyc_rank (n : ℕ) [NeZero n] :
    finrank ℚ (cyclotomicSubfield n) = n.totient :=
  IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

theorem cyc_mono {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    cyclotomicSubfield m ≤ cyclotomicSubfield n :=
  IntermediateField.isCyclotomicExtension_le_of_dvd (n₁ := m) (n₂ := n)
    (K := ℚ) (L := ℂ) (F₁ := _) (F₂ := _) h

theorem cyc_prod {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    cyclotomicSubfield m ⊔ cyclotomicSubfield n = cyclotomicSubfield (m * n) := by
  have he : IsCyclotomicExtension {m*n} ℚ
      ↥(cyclotomicSubfield m ⊔ cyclotomicSubfield n) := by
    rw [← h.lcm_eq_mul]
    exact IntermediateField.isCyclotomicExtension_lcm_sup (n₁ := m) (n₂ := n)
      (K := ℚ) (L := ℂ) (F₁ := _) (F₂ := _)
  exact IntermediateField.isCyclotomicExtension_eq (S := {m*n}) (K := ℚ) (L := ℂ)
    (F₁ := _) (F₂ := _)

theorem cyc_disjoint {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (cyclotomicSubfield m).LinearDisjoint (cyclotomicSubfield n) := by
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  rw [cyc_prod h, cyc_rank, cyc_rank, cyc_rank, Nat.totient_mul h]

theorem cyc_inter {p m : ℕ} [NeZero p] [NeZero m] (h : p.Coprime m)
    {a k : ℕ} (hak : a ≤ k) :
    cyclotomicSubfield (p ^ k) ⊓ cyclotomicSubfield (p ^ a * m) =
      cyclotomicSubfield (p ^ a) := by
  let D := cyclotomicSubfield (p ^ a)
  let A := cyclotomicSubfield (p ^ k)
  let B := cyclotomicSubfield m
  let C := cyclotomicSubfield (p ^ a * m)
  have eq : D ⊔ B = C := cyc_prod (h.pow_left a)
  have h1 : D ≤ A := cyc_mono (pow_dvd_pow p hak)
  have h2 : D ≤ C := eq ▸ le_sup_left
  have h3 : B ≤ C := eq ▸ le_sup_right
  have : FiniteDimensional ℚ ↥(A ⊓ C) :=
    FiniteDimensional.of_injective (inclusion (inf_le_left : A ⊓ C ≤ A)).toLinearMap
      (inclusion (inf_le_left : A ⊓ C ≤ A)).injective
  refine (IntermediateField.eq_of_le_of_finrank_le (le_inf h1 h2) ?_).symm
  have hd := (cyc_disjoint (h.pow_left k)).of_le_left (inf_le_left : A ⊓ C ≤ A)
  have hl : (A ⊓ C) ⊔ B ≤ C := sup_le inf_le_right h3
  have hr := IntermediateField.finrank_le_of_le_right hl
  have he : finrank ℚ C = finrank ℚ D * finrank ℚ B :=
    congrArg (fun F : IntermediateField ℚ ℂ => finrank ℚ F) eq.symm |>.trans
      (cyc_disjoint (h.pow_left a)).finrank_sup
  rw [hd.finrank_sup, he] at hr
  exact le_of_mul_le_mul_right hr (Module.finrank_pos (R := ℚ) (M := B))

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
theorem char_mem_cyc (V : FDRep ℂ G) (g : G) (n : ℕ) [NeZero n] (hg : g ^ n = 1) :
    V.character g ∈ cyclotomicSubfield n := by
  rw [FDRep.character, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IntermediateField.multiset_sum_mem _ _ fun x hx => ?_
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly ..).2
    (Polynomial.isRoot_of_mem_roots hx) |>.exists_hasEigenvector
  have hxn : x ^ n = 1 := smul_left_injective (R := ℂ) hv.2 <| by
    simp [← hv.pow_apply, ← map_pow, hg]
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one hxn
  rw [← hi]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i

theorem conductor_spec (V : FDRep ℂ G) :
    0 < characterConductor V ∧ characterField V ≤ cyclotomicSubfield (characterConductor V) := by
  apply Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ characterField V ≤ cyclotomicSubfield n})
  refine ⟨Fintype.card G, Fintype.card_pos, IntermediateField.adjoin_le_iff.mpr ?_⟩
  rintro _ ⟨g, rfl⟩
  exact char_mem_cyc V g _ pow_card_eq_one

theorem char_mem_p_part (V : FDRep ℂ G) {p : ℕ} (hp : p.Prime) {g : G}
    (hg : IsPElement p g) :
    V.character g ∈ cyclotomicSubfield (p ^ (characterConductor V).factorization p) := by
  let c := characterConductor V
  let a := c.factorization p
  let m := c / p ^ a
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : c ≠ 0 := (conductor_spec V).1.ne'
  have he : p ^ a * m = c := Nat.ordProj_mul_ordCompl_eq_self c p
  have : NeZero m := ⟨fun h0 => hc (he.symm.trans (by rw [h0, mul_zero]))⟩
  obtain ⟨k, hk⟩ := hg
  have h1 : V.character g ∈ cyclotomicSubfield (p ^ k) :=
    char_mem_cyc V g _ (hk ▸ pow_orderOf_eq_one g)
  rcases le_total k a with hl | hl
  · exact cyc_mono (pow_dvd_pow p hl) h1
  · have h2 : V.character g ∈ cyclotomicSubfield (p ^ a * m) := by
      rw [he]
      exact (conductor_spec V).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self g))
    have h3 : p.Coprime m := Nat.coprime_ordCompl hp hc
    change V.character g ∈ cyclotomicSubfield (p ^ a)
    rw [← cyc_inter h3 hl]
    exact ⟨h1, h2⟩

theorem index_as_card {E D : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (h : D ≤ E) :
    finrank ℚ E / finrank ℚ D = Nat.card (IntermediateField.restrict h).fixingSubgroup := by
  rw [IsGalois.card_fixingSubgroup_eq_finrank, (restrictAlgEquiv h).toLinearEquiv.finrank_eq]
  exact Nat.div_eq_of_eq_mul_right Module.finrank_pos
    (Module.finrank_mul_finrank ℚ (IntermediateField.restrict h) E).symm

theorem cyclic_index_iff {E D B : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    [IsGalois ℚ E] [IsCyclic (E ≃ₐ[ℚ] E)] (hd : D ≤ E) (hb : B ≤ E) :
    (finrank ℚ E / finrank ℚ B) ∣ (finrank ℚ E / finrank ℚ D) ↔ D ≤ B := by
  rw [index_as_card hd, index_as_card hb, ← IsCyclic.subgroup_le_iff_card_dvd,
    ← IsGalois.fixedField_le_iff_fixingSubgroup_le, IsGalois.fixedField_fixingSubgroup]
  constructor
  · intro h x hx
    exact (mem_restrict hb ⟨x, hd hx⟩).mp (h ((mem_restrict hd ⟨x, hd hx⟩).mpr hx))
  · intro h x hx
    exact (mem_restrict hb x).mpr (h ((mem_restrict hd x).mp hx))

theorem wild_index_iff {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (b : ℕ)
    {D : IntermediateField ℚ ℂ} (hd : D ≤ cyclotomicSubfield (p ^ (b+2))) :
    p ∣ finrank ℚ (cyclotomicSubfield (p ^ (b+2))) / finrank ℚ D ↔
      D ≤ cyclotomicSubfield (p ^ (b+1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := cyclotomicSubfield (p ^ (b+2))
  let B := cyclotomicSubfield (p ^ (b+1))
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {p^(b+2)} ℚ E
  have : IsCyclic (ZMod (p^(b+2)))ˣ := ZMod.isCyclic_units_of_prime_pow p hp ho _
  let e := IsCyclotomicExtension.autEquivPow E
    (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.pos (b+2)))
  have : IsCyclic (E ≃ₐ[ℚ] E) := isCyclic_of_injective e.toMonoidHom e.injective
  have hb : B ≤ E := cyc_mono (pow_dvd_pow p (Nat.le_succ (b+1)))
  have hx : finrank ℚ E / finrank ℚ B = p := by
    apply Nat.div_eq_of_eq_mul_left Module.finrank_pos
    unfold E B
    rw [cyc_rank, cyc_rank, Nat.totient_prime_pow_succ hp (b+1),
        Nat.totient_prime_pow_succ hp b, pow_succ p b]
    ring
  have hi := cyclic_index_iff hd hb
  change finrank ℚ E / finrank ℚ B ∣ finrank ℚ E / finrank ℚ D ↔ D ≤ B at hi
  rw [hx] at hi
  exact hi

/-- The identity also handles the first nontrivial conductor exponent. -/
theorem navarro_tiep_a_one (p : ℕ) (hp : p.Prime) (V : FDRep ℂ G)
    (ha : (characterConductor V).factorization p = 1) :
    ∃ g : G, IsPElement p g ∧
      IntermediateField.adjoin ℚ {V.character g} ≤
        cyclotomicSubfield (p ^ (characterConductor V).factorization p) ∧
      ¬ p ∣ Module.finrank ℚ
          (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
        Module.finrank ℚ (IntermediateField.adjoin ℚ {V.character g}) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hbot : IntermediateField.adjoin ℚ {V.character 1} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr (character_one_mem_bot V)
  refine ⟨1, isPElement_one p, hbot.le.trans bot_le, ?_⟩
  have h1 : finrank ℚ (⊥ : IntermediateField ℚ ℂ) = 1 :=
    IntermediateField.finrank_eq_one_iff.mpr rfl
  rw [ha, pow_one, hbot, h1, Nat.div_one, cyc_rank, Nat.totient_prime hp]
  exact Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega) (by have := hp.one_lt; omega)

/-- For any representation, the index test at a p-element is precisely failure
of membership in the previous cyclotomic field, when the exponent is at least two. -/
theorem index_test (V : FDRep ℂ G) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (b : ℕ) (ha : (characterConductor V).factorization p = b+2)
    {g : G} (hg : IsPElement p g) :
    (¬ p ∣ finrank ℚ (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
        finrank ℚ (IntermediateField.adjoin ℚ {V.character g})) ↔
      V.character g ∉ cyclotomicSubfield (p ^ (b+1)) := by
  have h := IntermediateField.adjoin_simple_le_iff.mpr (char_mem_p_part V hp hg)
  rw [ha] at h ⊢
  exact not_congr ((wild_index_iff hp ho b h).trans IntermediateField.adjoin_simple_le_iff)

/-- An equivalence for the *entire* quantified statement. The right side is the open step. -/
theorem b3_iff_escape :
    (∀ (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (G : Type) [Group G] [Fintype G], IsQuasisimple G →
        ∀ (V : FDRep ℂ G), Simple V → ¬ p ∣ Module.finrank ℂ V →
          ∃ g : G, IsPElement p g ∧
            IntermediateField.adjoin ℚ {V.character g} ≤
              cyclotomicSubfield (p ^ (characterConductor V).factorization p) ∧
            ¬ p ∣ Module.finrank ℚ
                (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
              Module.finrank ℚ (IntermediateField.adjoin ℚ {V.character g})) ↔
    (∀ (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (G : Type) [Group G] [Fintype G], IsQuasisimple G →
        ∀ (V : FDRep ℂ G), Simple V → ¬ p ∣ Module.finrank ℂ V →
          ∀ b : ℕ, (characterConductor V).factorization p = b+2 →
          ∃ g : G, IsPElement p g ∧ V.character g ∉ cyclotomicSubfield (p ^ (b+1))) := by
  constructor
  · intro H p hp ho G _ _ hG V hV hd b ha
    obtain ⟨g, hg, -, hl⟩ := H p hp ho G hG V hV hd
    exact ⟨g, hg, (index_test V hp ho b ha hg).mp hl⟩
  · intro H p hp ho G _ _ hG V hV hd
    generalize he : (characterConductor V).factorization p = a
    match a with
    | 0 =>
      rw [← he]
      exact navarro_tiep_a_zero p hp V he
    | 1 =>
      rw [← he]
      exact navarro_tiep_a_one p hp V he
    | b+2 =>
      obtain ⟨g, hg, hl⟩ := H p hp ho G hG V hV hd b he
      rw [← he]
      exact ⟨g, hg, IntermediateField.adjoin_simple_le_iff.mpr (char_mem_p_part V hp hg),
        (index_test V hp ho b he hg).mpr hl⟩

section Detection

variable {P : Type*} [Group P]

/-- Among p-power roots of unity, membership in the p^(b+1)-st
cyclotomic field is precisely the order bound. -/
theorem p_root_mem_iff {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (b : ℕ)
    {x : ℂ} {k : ℕ} (hx : x ^ (p ^ k) = 1) :
    x ∈ cyclotomicSubfield (p ^ (b+1)) ↔ x ^ (p ^ (b+1)) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hm
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hx)
    by_cases h : t ≤ b+1
    · exact orderOf_dvd_iff_pow_eq_one.mp (ht ▸ pow_dvd_pow p h)
    have prim : IsPrimitiveRoot x (p ^ t) := IsPrimitiveRoot.iff_orderOf.mpr ht
    have hcycl : IsCyclotomicExtension {p^t} ℚ ↥(IntermediateField.adjoin ℚ {x}) :=
      prim.intermediateField_adjoin_isCyclotomicExtension ℚ
    have hadj : cyclotomicSubfield (p ^ t) = IntermediateField.adjoin ℚ {x} :=
      IntermediateField.isCyclotomicExtension_eq (S := {p^t}) (K := ℚ) (L := ℂ)
        (F₁ := _) (F₂ := _)
    have hl : cyclotomicSubfield (p ^ (b+2)) ≤ cyclotomicSubfield (p ^ (b+1)) := by
      apply le_trans (cyc_mono (pow_dvd_pow p (show b+2 ≤ t by omega)))
      rw [hadj]
      exact IntermediateField.adjoin_simple_le_iff.mpr hm
    have hd := (wild_index_iff hp ho b le_rfl).mpr hl
    rw [Nat.div_self Module.finrank_pos] at hd
    exact (hp.not_dvd_one hd).elim
  · intro h
    obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp (p^(b+1)) (NeZero.ne _)).eq_pow_of_pow_eq_one h
    rw [← hi]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i

/-- On a p-group the predicate in HighCopies is exactly the layer counted
by N_(b+2) in the paper. -/
theorem high_value_iff_order {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (b : ℕ)
    (hP : ∀ x : P, IsPElement p x)
    (μ : P →* (cyclotomicSubfield (p ^ (b+2)))ˣ) :
    (∃ x, ((μ x : cyclotomicSubfield (p ^ (b+2))) : ℂ) ∉ cyclotomicSubfield (p ^ (b+1))) ↔
      orderOf μ = p ^ (b+2) := by
  let E := cyclotomicSubfield (p ^ (b+2))
  have test (i : ℕ) :
      (∀ x, ((μ x : E) : ℂ) ∈ cyclotomicSubfield (p ^ (i+1))) ↔ orderOf μ ∣ p ^ (i+1) := by
    rw [orderOf_dvd_iff_pow_eq_one, MonoidHom.ext_iff]
    apply forall_congr'
    intro x
    obtain ⟨k, hk⟩ := hP x
    have hpow : ((μ x : E) : ℂ) ^ (p ^ k) = 1 := by
      have h : (μ x) ^ (p^k) = 1 := by rw [← map_pow, ← hk, pow_orderOf_eq_one, map_one]
      simpa using congrArg (fun u : Eˣ => ((u : E) : ℂ)) h
    rw [p_root_mem_iff hp ho i hpow, MonoidHom.pow_apply, MonoidHom.one_apply]
    constructor
    · intro h
      apply Units.ext
      apply Subtype.ext
      simpa using h
    · intro h
      simpa using congrArg (fun u : Eˣ => ((u : E) : ℂ)) h
  rw [← not_forall, test b]
  constructor
  · intro h
    exact Nat.eq_prime_pow_of_dvd_least_prime_pow hp h
      ((test (b+1)).mp (fun x => (μ x : E).property))
  · intro he
    rw [he, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega

#print axioms high_value_iff_order

/-- A copy of a linear character with some value outside B.
The second coordinate distinguishes copies with the same character. -/
abbrev HighCopies (E B : IntermediateField ℚ ℂ) (m : (P →* Eˣ) → ℕ) :=
  {z : (P →* Eˣ) × ℕ // z.2 < m z.1 ∧ ∃ x : P, ((z.1 x : E) : ℂ) ∉ B}

variable [Fintype P]

/-- The inner product identities alone give the divisibility test, without
any input about irreducibility of the class function. -/
theorem inner_count_dvd {E B : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] [IsGalois ℚ E] (hb : B ≤ E)
    {p : ℕ} (hp : p.Prime) (hc : Nat.card (IntermediateField.restrict hb).fixingSubgroup = p)
    (f : P → E) (hf : ∀ x, ((f x) : ℂ) ∈ B) (m : (P →* Eˣ) → ℕ)
    (hm : ∀ μ : P →* Eˣ, ∑ x, f x * (μ x⁻¹ : E) = (Fintype.card P : E) * (m μ : E)) :
    p ∣ Nat.card (HighCopies E B m) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let D := IntermediateField.restrict hb
  let A := D.fixingSubgroup
  let X := HighCopies E B m
  have fin : Finite X := by
    let e : X → Σ μ, Fin (m μ) := fun z => ⟨z.val.1, ⟨z.val.2, z.property.1⟩⟩
    apply Finite.of_injective e
    intro z w he
    exact Subtype.ext (congrArg (fun a : Σ μ, Fin (m μ) => (a.1, a.2.val)) he)
  let act (σ : A) (μ : P →* Eˣ) : P →* Eˣ :=
    (Units.map σ.val.toAlgHom.toMonoidHom).comp μ
  have eq (σ : A) (μ : P →* Eˣ) : m (act σ μ) = m μ := by
    have he := congrArg (fun y : E => σ.val y) (hm μ)
    have hfix (x : P) : σ.val (f x) = f x :=
      (IntermediateField.mem_fixingSubgroup_iff D _).mp σ.property _ ((mem_restrict hb _).mpr (hf x))
    simp only [map_sum, map_mul, map_natCast, hfix] at he
    have hn : (Fintype.card P : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have he' : (m (act σ μ) : E) = (m μ : E) :=
      mul_left_cancel₀ hn ((hm (act σ μ)).symm.trans he)
    exact Nat.cast_injective (R := E) he'
  let move (σ : A) (z : X) : X :=
    ⟨(act σ z.val.1, z.val.2), by
      refine ⟨?_, ?_⟩
      · exact (eq σ z.val.1).symm ▸ z.property.1
      · obtain ⟨x, hx⟩ := z.property.2
        refine ⟨x, fun h => hx ?_⟩
        have hm' : σ.val (z.val.1 x : E) ∈ D := (mem_restrict hb _).mpr h
        have hfixed := (IntermediateField.mem_fixingSubgroup_iff D _).mp σ.property _ hm'
        have he := σ.val.injective hfixed
        exact (mem_restrict hb _).mp (he ▸ hm')⟩
  let _ : MulAction A X := {
    smul := move
    one_smul := fun z => by
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      exact MonoidHom.ext fun _ => Units.ext rfl
    mul_smul := fun σ τ z => by
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      exact MonoidHom.ext fun _ => Units.ext rfl }
  have hz : IsEmpty (MulAction.fixedPoints A X) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨x, hx⟩ := z.val.property.2
    apply hx
    apply (mem_restrict hb _).mp
    change (z.val.val.1 x : E) ∈ D
    rw [← IsGalois.fixedField_fixingSubgroup D, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact congrArg (fun a : X => (a.val.1 x : E)) (z.property (⟨σ, hσ⟩ : A))
  have hg : IsPGroup p A := IsPGroup.of_card (n := 1) (hc.trans (pow_one p).symm)
  have h := hg.card_modEq_card_fixedPoints X
  rw [@Nat.card_of_isEmpty _ hz] at h
  exact Nat.modEq_zero_iff_dvd.mp h


/-- A nonzero high-layer multiplicity count for a rationally weighted
restriction suffices for the precise field and index conclusion of B3. -/
theorem witness_of_linear_count (V : FDRep ℂ G) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (b : ℕ) (ha : (characterConductor V).factorization p = b+2)
    (ι : P →* G) (hι : ∀ x : P, IsPElement p (ι x)) (w : P → ℚ)
    (m : (P →* (cyclotomicSubfield (p ^ (b+2)))ˣ) → ℕ)
    (hm : ∀ μ : P →* (cyclotomicSubfield (p ^ (b+2)))ˣ,
      ∑ x, (w x : ℂ) * V.character (ι x) *
          ((μ x⁻¹ : cyclotomicSubfield (p ^ (b+2))) : ℂ) =
        (Fintype.card P : ℂ) * (m μ : ℂ))
    (hn : ¬ p ∣ Nat.card (HighCopies (cyclotomicSubfield (p ^ (b+2)))
        (cyclotomicSubfield (p ^ (b+1))) m)) :
    ∃ g : G, IsPElement p g ∧
      IntermediateField.adjoin ℚ {V.character g} ≤
        cyclotomicSubfield (p ^ (characterConductor V).factorization p) ∧
      ¬ p ∣ Module.finrank ℚ
          (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
        Module.finrank ℚ (IntermediateField.adjoin ℚ {V.character g}) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := cyclotomicSubfield (p ^ (b+2))
  let B := cyclotomicSubfield (p ^ (b+1))
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {p^(b+2)} ℚ E
  have hb : B ≤ E := cyc_mono (pow_dvd_pow p (Nat.le_succ (b+1)))
  have hc : Nat.card (IntermediateField.restrict hb).fixingSubgroup = p := by
    rw [← index_as_card hb]
    apply Nat.div_eq_of_eq_mul_left Module.finrank_pos
    unfold E B
    rw [cyc_rank, cyc_rank, Nat.totient_prime_pow_succ hp (b+1),
        Nat.totient_prime_pow_succ hp b, pow_succ p b]
    ring
  have escaped : ∃ x : P, V.character (ι x) ∉ B := by
    by_contra! h
    let f : P → E := fun x => ⟨(w x : ℂ) * V.character (ι x),
      hb (B.mul_mem (SubfieldClass.ratCast_mem B _) (h x))⟩
    apply hn
    apply inner_count_dvd hb hp hc f (fun x => B.mul_mem (SubfieldClass.ratCast_mem B _) (h x)) m
    intro μ
    apply E.val.injective
    rw [map_sum, map_mul, map_natCast, map_natCast]
    simp only [map_mul]
    exact hm μ
  obtain ⟨x, hx⟩ := escaped
  exact ⟨ι x, hι x, IntermediateField.adjoin_simple_le_iff.mpr (char_mem_p_part V hp (hι x)),
    (index_test V hp ho b ha (hι x)).mpr hx⟩

#print axioms witness_of_linear_count

end Detection

#print axioms inner_count_dvd

#print axioms conductor_spec
#print axioms char_mem_p_part
#print axioms wild_index_iff
#print axioms navarro_tiep_a_one
#print axioms index_test
#print axioms b3_iff_escape

end NavarroTiepCharacterFieldsConjecture
