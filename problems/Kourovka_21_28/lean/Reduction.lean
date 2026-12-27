import FormalConjecturesUtil

/-!
# Reductions for Kourovka 21.28

The last equivalence retains the original assertion on the left. The right side
only tests maximal subgroups of noncommutative simple groups. The equivalence
and the abelian case are theorems here. The right side remains to be proved.
-/

namespace Kourovka.«21.28».Partial

open MulAction

variable {G Ω : Type} [Group G] [MulAction G Ω]

def Misses (H : Subgroup G) (g : G) : Prop := ∀ x : G, x⁻¹ * g * x ∉ H

theorem misses_iff [IsPretransitive G Ω] (w : Ω) (g : G) :
    Misses (stabilizer G w) g ↔ ∀ y : Ω, g • y ≠ y := by
  constructor
  · intro hm y hy
    obtain ⟨x, rfl⟩ := exists_smul_eq G w y
    apply hm x
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hy, inv_smul_smul]
  · intro hd x hx
    rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at hx
    exact hd _ hx

theorem nontrivial_space (G Ω : Type) [Group G] [MulAction G Ω]
    [Nontrivial G] [FaithfulSMul G Ω] : Nontrivial Ω := by
  by_contra! h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  exact hxy (eq_of_smul_eq_smul fun _ : Ω => Subsingleton.elim ..)

theorem finite_space (G Ω : Type) [Group G] [MulAction G Ω] [Finite G]
    [Nontrivial G] [FaithfulSMul G Ω] [IsPretransitive G Ω] : Finite Ω := by
  have := nontrivial_space G Ω
  exact Finite.of_surjective _ (surjective_smul G (Classical.arbitrary Ω))

theorem coset_faithful [IsSimpleGroup G] (H : Subgroup G) (hp : H ≠ ⊤) :
    FaithfulSMul G (G ⧸ H) := by
  have hcore : H.normalCore = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top H.normalCore).resolve_right fun ht =>
      hp (top_unique (ht ▸ H.normalCore_le))
  rw [faithfulSMul_iff]
  intro g hg
  have hmem : g ∈ H.normalCore := by
    intro x
    have hx := (QuotientGroup.eq (s := H) (a := x⁻¹) (b := g * x⁻¹)).mp
      (hg (↑(x⁻¹) : G ⧸ H)).symm
    simpa only [inv_inv, mul_assoc] using hx
  rwa [hcore, Subgroup.mem_bot] at hmem

theorem integer_iff [Finite G] (P : G → Prop) :
    (89 / 325 : ℚ) ≤ (Nat.card {g // P g} : ℚ) / Nat.card G ↔
      89 * Nat.card G ≤ 325 * Nat.card {g // P g} := by
  have hp : 0 < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  rw [div_le_div_iff₀ (by norm_num) hp, mul_comm _ (325 : ℚ)]
  norm_cast

theorem abelian_case (G Ω : Type) [Group G] [MulAction G Ω] [Finite G] [Nontrivial G]
    [FaithfulSMul G Ω] [IsPretransitive G Ω] (hc : ∀ x y : G, x * y = y * x) :
    (89 / 325 : ℚ) ≤ (Nat.card {g : G // ∀ w : Ω, g • w ≠ w} : ℚ) / Nat.card G := by
  have := nontrivial_space G Ω
  have he : ∀ g : G, (∀ w : Ω, g • w ≠ w) ↔ g ∈ ({1} : Set G)ᶜ := by
    intro g
    change _ ↔ g ≠ 1
    constructor
    · intro hd hg
      subst g
      exact hd (Classical.arbitrary Ω) (one_smul _ _)
    · intro hg w hw
      apply hg
      apply (faithfulSMul_iff (α := Ω)).mp inferInstance
      intro z
      obtain ⟨x, rfl⟩ := exists_smul_eq G w z
      rw [← mul_smul, hc, mul_smul, hw]
  rw [integer_iff, Nat.card_congr (Equiv.subtypeEquivRight he)]
  change _ ≤ 325 * Nat.card (↑(({1} : Set G)ᶜ) : Type)
  rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
  have h := Finite.one_lt_card (α := G)
  omega

theorem reduction :
    (∀ (G : Type) (_ : Group G) (Ω : Type) (_ : MulAction G Ω), Finite G → IsSimpleGroup G →
      FaithfulSMul G Ω → MulAction.IsPretransitive G Ω →
        (89 / 325 : ℚ) ≤ (Nat.card {g : G // ∀ ω : Ω, g • ω ≠ ω} : ℚ) / Nat.card G) ↔
    ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], (∃ x y : G, x * y ≠ y * x) →
      ∀ H : Subgroup G, IsCoatom H →
        89 * Nat.card G ≤ 325 * Nat.card {g : G // Misses H g} := by
  constructor
  · intro hall G _ _ _ _ H hH
    have hf := coset_faithful H hH.1
    have h := hall G inferInstance (G ⧸ H) inferInstance inferInstance inferInstance hf inferInstance
    rw [integer_iff] at h
    have he := misses_iff (G := G) (↑(1 : G) : G ⧸ H)
    rw [stabilizer_quotient] at he
    rwa [Nat.card_congr (Equiv.subtypeEquivRight he)]
  · intro hm G _ Ω _ hfin hs hf ht
    by_cases hc : ∀ x y : G, x * y = y * x
    · exact abelian_case G Ω hc
    push Not at hc
    have := nontrivial_space G Ω
    let w := Classical.arbitrary Ω
    have hp : stabilizer G w ≠ ⊤ := by
      intro h
      obtain ⟨z, hz⟩ := exists_ne w
      obtain ⟨x, rfl⟩ := exists_smul_eq G w z
      exact hz (mem_stabilizer_iff.mp (h.symm ▸ Subgroup.mem_top x : x ∈ stabilizer G w))
    obtain ⟨H, hH, hin⟩ := (eq_top_or_exists_le_coatom (stabilizer G w)).resolve_left hp
    rw [integer_iff]
    apply (hm G hc H hH).trans
    apply Nat.mul_le_mul_left
    let f : {g : G // Misses H g} → {g : G // ∀ y : Ω, g • y ≠ y} := fun g =>
      ⟨g.val, (misses_iff w g.val).mp (fun x hx => g.property x (hin hx))⟩
    apply Nat.card_le_card_of_injective f
    intro a b h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'

theorem class_mass [Finite G] (g : G) :
    (Nat.card (ConjClasses.mk g).carrier : ℚ) / Nat.card G =
      1 / (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℚ) := by
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup (ConjAct G) g)
  rw [Nat.card_prod, ConjAct.orbit_eq_carrier_conjClasses,
    ← Subgroup.nat_card_centralizer_nat_card_stabilizer,
    Nat.card_congr (ConjAct.toConjAct (G := G)).toEquiv.symm] at h
  have hp : 0 < (Nat.card G : ℚ) := by exact_mod_cast (Nat.card_pos (α := G))
  have hc : 0 < (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℚ) := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.centralizer ({g} : Set G)))
  apply (div_eq_div_iff hp.ne' hc.ne').mpr
  rw [one_mul]
  exact_mod_cast h

/-- A list of distinct classes missed by a stabilizer certifies a lower bound. -/
theorem class_certificate [Finite G] {ι : Type} [Fintype ι]
    (H : Subgroup G) (r : ι → G)
    (hd : Function.Injective (fun i => ConjClasses.mk (r i)))
    (hm : ∀ i, Misses H (r i)) :
    (∑ i, 1 / (Nat.card (Subgroup.centralizer ({r i} : Set G)) : ℚ)) ≤
      (Nat.card {g : G // Misses H g} : ℚ) / Nat.card G := by
  let f : (Σ i, (ConjClasses.mk (r i)).carrier) → {g : G // Misses H g} :=
    fun ⟨i, g, hg⟩ => ⟨g, by
      have hc := ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp hg).symm
      obtain ⟨x, hx⟩ := isConj_iff.mp hc
      intro y hy
      apply hm i (x⁻¹ * y)
      rw [← hx] at hy
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using hy⟩
  have hi : Function.Injective f := by
    rintro ⟨i, g, hg⟩ ⟨j, k, hk⟩ he
    have h : g = k := congrArg Subtype.val he
    subst k
    have hij : i = j := hd ((ConjClasses.mem_carrier_iff_mk_eq.mp hg).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hk))
    subst j
    rfl
  have hcard := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma] at hcard
  simp_rw [← class_mass]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- The four numerical centralizer orders in the sharp example suffice.
This conditional check does not construct the Tits group or its classes. -/
theorem four_class_bound [Finite G] (H : Subgroup G) (r : Fin 4 → G)
    (hd : Function.Injective (fun i => ConjClasses.mk (r i)))
    (hm : ∀ i, Misses H (r i))
    (hc : ∀ i, Nat.card (Subgroup.centralizer ({r i} : Set G)) =
      ![50, 10, 13, 13] i) :
    (89 / 325 : ℚ) ≤ (Nat.card {g : G // Misses H g} : ℚ) / Nat.card G := by
  apply le_trans _ (class_certificate H r hd hm)
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ]

/-- If every member of H is killed by one of a list of powers, all elements
    surviving every power are derangements. Powers can first be taken on an
    arbitrary power of the group element (e.g. its semisimple part). -/
theorem power_sieve [Finite G] (H : Subgroup G) (M : Finset ℕ) (k : G → ℕ)
    (hM : ∀ h ∈ H, ∃ m ∈ M, (h : G) ^ m = 1) :
    (Nat.card {g : G // ∀ m ∈ M, (g ^ k g) ^ m ≠ 1} : ℚ) / Nat.card G ≤
    (Nat.card {g : G // Misses H g} : ℚ) / Nat.card G := by
  have hmiss (g : G) (hg : ∀ m ∈ M, (g ^ k g) ^ m ≠ 1) : Misses H g := by
    intro y hy
    obtain ⟨m, hm, he⟩ := hM _ (H.pow_mem hy (k g))
    apply hg m hm
    apply (MulAut.conj y⁻¹).injective
    rw [map_one, map_pow, map_pow]
    simpa only [MulAut.conj_apply, inv_inv] using he
  let f : {g : G // ∀ m ∈ M, (g ^ k g) ^ m ≠ 1} → {g : G // Misses H g} :=
    fun g => ⟨g.val, hmiss _ g.property⟩
  have hi : Function.Injective f := by
    intro a b he
    have hab : (f a).val = (f b).val := congrArg Subtype.val he
    exact Subtype.ext hab
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective f hi

#print axioms power_sieve
#print axioms four_class_bound
#print axioms class_mass
#print axioms class_certificate
#print axioms abelian_case
#print axioms finite_space
#print axioms reduction

end Kourovka.«21.28».Partial
