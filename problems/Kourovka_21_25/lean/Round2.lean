import FormalConjecturesUtil

/-!
Counting and passage to overgroups in Round 2 of Kourovka 21.25.
These are independent of any group classification or asymptotic estimates.
-/
namespace SylowUniform
open Subgroup
noncomputable section
open scoped Classical

variable {G K : Type} [Group G] [Finite G] [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

/-- On extensions with unchanged p-part, a given Sylow remains a Sylow. -/
theorem retain (i : G →* K) (hi : Function.Injective i)
    (h : (Nat.card G).factorization p = (Nat.card K).factorization p)
    (P : Sylow p G) :
    ∃ Q : Sylow p K, (Q : Subgroup K) = (P : Subgroup G).map i := by
  have he : Nat.card ((P : Subgroup G).map i) =
      p ^ (Nat.card K).factorization p := by
    rw [card_map_of_injective hi, P.card_eq_multiplicity, h]
  exact ⟨Sylow.ofCard _ he, rfl⟩

abbrev Contained (p : ℕ) (M : Subgroup G) :=
  {R : Sylow p G // (R : Subgroup G) ≤ M}

/-- Upper bound for the number of ambient Sylows lying in M. -/
theorem contained_bound (M : Subgroup G) (P : Sylow p G) :
    Nat.card (Contained p M) * Nat.card P ≤ Nat.card M := by
  let f : Contained p M → Sylow p M := fun R => R.val.subtype R.property
  have hf : Function.Injective f := by
    intro R T he
    exact Subtype.ext (Sylow.subtype_injective he)
  by_cases h : Nonempty (Contained p M)
  · let R := Classical.choice h
    let Q := f R
    have hQ : Nat.card Q = Nat.card P := by
      calc Nat.card Q = Nat.card R.val :=
              Nat.card_congr (subgroupOfEquivOfLe R.property).toEquiv
           _ = _ := by rw [R.val.card_eq_multiplicity, P.card_eq_multiplicity]
    have hn : Nat.card Q ≤ Nat.card (normalizer (Q : Set M)) :=
      Nat.le_of_dvd Nat.card_pos (card_dvd_of_le le_normalizer)
    calc
      _ ≤ Nat.card (Sylow p M) * Nat.card (normalizer (Q : Set M)) :=
        Nat.mul_le_mul (Nat.card_le_card_of_injective f hf) (hQ ▸ hn)
      _ = Nat.card M := by rw [Q.card_eq_index_normalizer, index_mul_card]
  · let : IsEmpty (Contained p M) := not_nonempty_iff.mp h
    simp

/-- Keep the local Sylow normalizer, even when M contains no full Sylow. -/
theorem local_normalizer_bound (M : Subgroup G) (P : Sylow p G) (Q : Sylow p M) :
    M.index * Nat.card (Contained p M) * Nat.card (normalizer (Q : Set M)) ≤
      Nat.card (Sylow p G) * Nat.card (normalizer (P : Set G)) := by
  let f : Contained p M → Sylow p M := fun R => R.val.subtype R.property
  have hf : Function.Injective f := by
    intro R T he
    exact Subtype.ext (Sylow.subtype_injective he)
  have h := Nat.mul_le_mul_right (Nat.card (normalizer (Q : Set M)))
    (Nat.card_le_card_of_injective f hf)
  rw [Q.card_eq_index_normalizer, index_mul_card] at h
  rw [P.card_eq_index_normalizer, index_mul_card, mul_assoc]
  simpa only [index_mul_card] using Nat.mul_le_mul_left M.index h

/-- Integral version of the first of the two fixed point estimates. -/
theorem normalizer_bound (M : Subgroup G) (P : Sylow p G) :
    M.index * Nat.card (Contained p M) * Nat.card P ≤
      Nat.card (Sylow p G) * Nat.card (normalizer (P : Set G)) := by
  rw [P.card_eq_index_normalizer, index_mul_card, mul_assoc]
  simpa only [index_mul_card] using Nat.mul_le_mul_left M.index (contained_bound M P)

/-- Any upper bound b on the probability for one element can be used as hb.
The variable f is the fraction of full Sylows contained in M. -/
theorem hybrid (M : Subgroup G) (P : Sylow p G) (b : ℚ)
    (hb : (Nat.card (Contained p M) : ℚ) / Nat.card (Sylow p G) ≤ b) :
    (M.index : ℚ) * ((Nat.card (Contained p M) : ℚ) / Nat.card (Sylow p G)) ^ 2 ≤
      (Nat.card (normalizer (P : Set G)) : ℚ) / Nat.card P * b := by
  have h1 : (0 : ℚ) < Nat.card (Sylow p G) := by exact_mod_cast Nat.card_pos
  have h2 : (0 : ℚ) < Nat.card P := by exact_mod_cast Nat.card_pos
  have ht : (M.index : ℚ) * ((Nat.card (Contained p M) : ℚ) / Nat.card (Sylow p G)) ≤
      (Nat.card (normalizer (P : Set G)) : ℚ) / Nat.card P := by
    rw [← mul_div_assoc, div_le_div_iff₀ h1 h2, mul_comm (Nat.card (normalizer (P : Set G)) : ℚ)]
    exact_mod_cast normalizer_bound M P
  rw [sq, ← mul_assoc]
  exact mul_le_mul ht hb (by positivity) (by positivity)

/-- A sufficient condition using only orders of covering subgroups and Sylow
normalizers. The sum here is over actual subgroups, including all their conjugates
when using a conjugacy-invariant family. -/
theorem generate_of_orders {r : ℕ} [Fact r.Prime] (P : Sylow p G) (R : Sylow r G)
    (ms : Finset (Subgroup G))
    (covers : ∀ K : Subgroup G, K ≠ ⊤ → ∃ M ∈ ms, K ≤ M)
    (h : (∑ M ∈ ms, Nat.card M ^ 2) *
        (Nat.card (normalizer (P : Set G)) * Nat.card (normalizer (R : Set G))) <
      Nat.card G ^ 2 * (Nat.card P * Nat.card R)) :
    ∃ (A : Sylow p G) (B : Sylow r G), (A : Subgroup G) ⊔ (B : Subgroup G) = ⊤ := by
  classical
  by_contra! hn
  let := Fintype.ofFinite (Sylow p G)
  let := Fintype.ofFinite (Sylow r G)
  let box (M : Subgroup G) := (Finset.univ : Finset (Sylow p G × Sylow r G)).filter
    fun t => (t.1 : Subgroup G) ≤ M ∧ (t.2 : Subgroup G) ≤ M
  have sub : Finset.univ ⊆ ms.biUnion box := by
    rintro ⟨A,B⟩ _
    obtain ⟨M,hm,hle⟩ := covers _ (hn A B)
    exact Finset.mem_biUnion.mpr ⟨M,hm,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,le_sup_left.trans hle,le_sup_right.trans hle⟩⟩
  have hc := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hc
  have hs : Nat.card (Sylow p G) * Nat.card (Sylow r G) * (Nat.card P * Nat.card R) ≤
      ∑ M ∈ ms, Nat.card M ^ 2 := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro M _
    let f : ↥(box M) → Contained p M × Contained r M := fun t =>
      ⟨⟨t.val.1,(Finset.mem_filter.mp t.property).2.1⟩,
       ⟨t.val.2,(Finset.mem_filter.mp t.property).2.2⟩⟩
    have hf : Function.Injective f := by
      intro x y he
      exact Subtype.ext (Prod.ext (congrArg (fun t => t.1.val) he)
        (congrArg (fun t => t.2.val) he))
    have hb := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe] at hb
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [mul_mul_mul_comm, sq]
    exact Nat.mul_le_mul (contained_bound M P) (contained_bound M R)
  have hp : Nat.card (Sylow p G) * Nat.card (normalizer (P : Set G)) = Nat.card G := by
    rw [P.card_eq_index_normalizer, index_mul_card]
  have hr : Nat.card (Sylow r G) * Nat.card (normalizer (R : Set G)) = Nat.card G := by
    rw [R.card_eq_index_normalizer, index_mul_card]
  apply h.not_ge
  refine le_trans ?_ (Nat.mul_le_mul_right _ hs)
  have hprod : Nat.card G ^ 2 =
      (Nat.card (Sylow p G) * Nat.card (normalizer (P : Set G))) *
      (Nat.card (Sylow r G) * Nat.card (normalizer (R : Set G))) := by rw [hp,hr,sq]
  rw [hprod]
  exact le_of_eq (by ring)

/-- Three moments of the intersection dimension over the binary field. -/
theorem frames (w : ℕ) :
    let z : ℤ := 2^w - 1
    (if 0 < w then 21 else 0 : ℤ) + 7*z*(z-1) ≤ 21*z + z*(z-1)*(z-3) := by
  dsimp
  by_cases hw : w < 3
  · interval_cases w <;> norm_num
  · rw [ite_eq_left (by omega : 0 < w)]
    have h : (2:ℤ)^3 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
    have h' : (0:ℤ) ≤ (2^w-1-1)*(2^w-1-3)*(2^w-1-7) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith

/-- Exponent arithmetic in the large-rank estimate, after multiplication by b. -/
theorem exponent (n b : ℚ) (hn : 96 ≤ n) (hb : b ≤ 2) :
    n^2/4 + 2*n + 2*b - 19/40 * (2*n^2/3 - 2*n - 8*b) ≤ -n^2/32 := by
  nlinarith [sq_nonneg (n-96)]

/-- Two points in the same centralizer double coset give conjugate joins. -/
theorem same_double_coset {X : Type} [Group X] (P R : Subgroup X) (g a b : X)
    (ha : P.map (MulAut.conj a).toMonoidHom = P)
    (hb : R.map (MulAut.conj b).toMonoidHom = R) :
    P ⊔ R.map (MulAut.conj (a*g*b)).toMonoidHom =
      (P ⊔ R.map (MulAut.conj g).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  have h : (MulAut.conj (a*g*b)).toMonoidHom =
      (MulAut.conj a).toMonoidHom.comp
        ((MulAut.conj g).toMonoidHom.comp (MulAut.conj b).toMonoidHom) := by
    ext x
    simp [MulAut.conj_apply, mul_assoc]
  rw [Subgroup.map_sup, ha, h, ← Subgroup.map_map, ← Subgroup.map_map, hb]

end
end SylowUniform
#print axioms SylowUniform.retain
#print axioms SylowUniform.contained_bound
#print axioms SylowUniform.local_normalizer_bound
#print axioms SylowUniform.normalizer_bound
#print axioms SylowUniform.hybrid
#print axioms SylowUniform.generate_of_orders
#print axioms SylowUniform.frames
#print axioms SylowUniform.exponent
#print axioms SylowUniform.same_double_coset
