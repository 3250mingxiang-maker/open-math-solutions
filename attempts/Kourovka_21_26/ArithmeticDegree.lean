import OnceDegree
import ActionSeries

/-!
# Rank tests for synchronization in odd characteristic

Numerical conditions on the linear degree suffice for the abelian
subgroup test. In particular this handles arbitrarily many layers
of prime rank, as well as unbounded families of composite ranks.
-/

namespace SylowFailure

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd

/- ## A test from the dimension in prime characteristic -/

section ArithmeticRanks

variable {p r e d : ℕ} [Fact p.Prime] [Fact r.Prime]
  {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod r) V] [Finite V]
  {χ : Linear (ZMod r) G V}

def primeTest (r p d : ℕ) :=
  (¬p ∣ d ∨ ¬p ∣ r^d-1) ∧ (∀ e : ℕ, 2^e = p+1 → ¬dimensionCases p e d)

def rankTest (r d : ℕ) :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ r → primeTest r p d

theorem arithmetic_active [Group.IsSolvable (active p G)]
    (hp : Odd p) (hr : r ≠ 2) (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (h : primeTest r p (Module.finrank (ZMod r) V)) : commInside (active p G) := by
  have ht : IsPGroup p (active p G) := by
    obtain ⟨e,he⟩ := exists_period (by decide : 1 < 2) (odd_avoids_two hp)
    by_contra hn
    obtain ⟨hm,hd⟩ := once_active hp he hr hf hi hn
    exact h.2 e hm hd
  rcases h.1 with h|h
  · exact degree_primary hf hi h ht
  have he : active p G = ⊥ := by
    by_contra hn
    have hd := normal_divisor hi hf _ ht hn
    rw [Module.natCard_eq_pow_finrank (K:=ZMod r),Nat.card_eq_fintype_card,ZMod.card] at hd
    exact h hd
  intro x hx y _
  rw [mem_bot.mp (he.le hx)]
  exact Commute.one_left _

def smallFiveRank (d : ℕ) :=
  (¬8 ∣ d) ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ d →
    (¬p^2 ∣ d) ∧ (¬p ∣ 5^d-1)

theorem power_eight (hp : Odd p) (hm : 2^e = p+1) (hd : 2^(e*p) ∣ d^2) : 8 ∣ d := by
  have he := period_large (mersenne_period hp hm)
  have hp' : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    obtain ⟨j,hj⟩ := hp
    omega
  have ht : 2^6 ∣ d^2 := (Nat.pow_dvd_pow 2 (show 2*3 ≤ e*p from
    Nat.mul_le_mul he hp')).trans hd
  exact square_twos.mp ht

theorem low_power (m a : ℕ) (ha : a ≤ 2) (hm : ¬2 ∣ m) : ¬8 ∣ 2^a*m := by
  intro h
  have hc : Nat.Coprime 8 m := (Nat.prime_two.coprime_iff_not_dvd.mpr hm).pow_left 3
  have h2 := Nat.le_of_dvd (pow_pos (by decide : 0 < 2) a) (hc.dvd_of_dvd_mul_right h)
  have : 2^a ≤ 2^2 := Nat.pow_le_pow_right (by decide) ha
  omega

def easyRank (r d : ℕ) :=
  (¬8 ∣ d) ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ r → p ∣ d →
    (¬p^2 ∣ d) ∧ (¬p ∣ r^d-1)

theorem three_divides (hr : r ≠ 3) (hd : 2 ∣ d) : 3 ∣ r^d-1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : ¬3 ∣ r := mt (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) Fact.out).mp
    (Ne.symm hr)
  obtain ⟨a,h⟩ := exists_period (p:=3) (Fact.out : r.Prime).one_lt hn
  apply (h.2 d).mpr
  refine Dvd.dvd.trans ((h.2 2).mp ?_) hd
  have h0 : (r : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff r 3).mp hn
  have h2 := FiniteField.pow_card_sub_one_eq_one _ h0
  rw [ZMod.card] at h2
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow 2 r (Fact.out : r.Prime).pos),
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow]
  exact h2.symm

theorem easy_rank_pass (h : easyRank r d) : rankTest r d := by
  intro p hp h2 hr
  have : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two h2
  refine ⟨or_iff_not_imp_left.mpr (fun hd => (h.2 _ hp h2 hr (by_contra hd)).2),?_⟩
  intro e he hc
  rcases hc with hc|hc|hc
  · exact (h.2 _ hp h2 hr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hc)).1 hc
  · exact h.1 (power_eight ho he hc)
  have hd := (dvd_mul_right p (p+1)).trans hc
  have hj := (dvd_mul_left (p+1) p).trans hc
  rw [← he] at hj
  have he' : e < 3 := by
    by_contra! hn
    exact h.1 ((Nat.pow_dvd_pow 2 hn).trans hj)
  have hlow := period_large (mersenne_period ho he)
  have he2 : e = 2 := by omega
  rw [he2] at he hj
  have he3 : p = 3 := by omega
  exact (h.2 _ hp h2 hr hd).2 (he3.symm ▸ three_divides (by omega) ((by decide : 2 ∣ 2^2).trans hj))

theorem fermat_exponent (n : ℕ) : p ∣ r^(n*p)-1 ↔ p ∣ r^n-1 := by
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ r^(n*p) from Nat.one_le_pow _ _ (Fact.out : r.Prime).pos),
    ← Nat.modEq_iff_dvd' (show 1 ≤ r^n from Nat.one_le_pow _ _ (Fact.out : r.Prime).pos),
    ← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,
    pow_mul,Nat.cast_pow,ZMod.pow_card]

theorem char_power_pass {a : ℕ} (hr : r ≠ 2) (ha : a ≤ 2) (b : ℕ) : rankTest r (2^a*r^b) := by
  apply easy_rank_pass
  refine ⟨low_power _ a ha (fun h => hr (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two Fact.out h).symm),?_⟩
  intro l hl h2 hr hd
  exact ((hl.dvd_mul.mp hd).elim
    (fun h => h2 (Nat.prime_eq_prime_of_dvd_pow hl Nat.prime_two h))
    (fun h => hr (Nat.prime_eq_prime_of_dvd_pow hl (Fact.out : r.Prime) h))).elim

theorem odd_multiple_pass {a : ℕ} (ha : a ≤ 2) (hp : Odd p)
    (hn : ¬p ∣ r^(2^a)-1) : rankTest r (2^a*p) := by
  apply easy_rank_pass
  refine ⟨low_power _ a ha (by obtain ⟨k,hk⟩ := hp; omega),?_⟩
  intro l hl h2 _ hd
  have he := (Nat.prime_dvd_prime_iff_eq hl Fact.out).mp
    ((hl.dvd_mul.mp hd).resolve_left
      (fun h => h2 (Nat.prime_eq_prime_of_dvd_pow hl Nat.prime_two h)))
  subst l
  refine ⟨?_,mt (fermat_exponent _).mp hn⟩
  intro h
  rw [pow_two,mul_comm (2^a)] at h
  exact odd_avoids_two hp ((Fact.out : p.Prime).dvd_of_dvd_pow
    (Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos h))

attribute [local instance] primeFive

theorem three_even (hd : 2 ∣ d) : 3 ∣ 5^d-1 := three_divides (by decide) hd

theorem small_rank_pass (h : smallFiveRank d) : rankTest 5 d := easy_rank_pass h

theorem fermat_rank (n : ℕ) : p ∣ 5^(n*p)-1 ↔ p ∣ 5^n-1 := fermat_exponent _

theorem five_power_pass {a : ℕ} (ha : a ≤ 2) (b : ℕ) : rankTest 5 (2^a*5^b) :=
  char_power_pass (by decide) ha b

theorem prime_multiple_pass {a : ℕ} (ha : a ≤ 2) (hp : Odd p)
    (hn : ¬p ∣ 5^(2^a)-1) : rankTest 5 (2^a*p) := odd_multiple_pass ha hp hn

omit [Fact p.Prime] in
theorem prime_rank (hp : p.Prime) : rankTest 5 p := by
  by_cases h : p = 2
  · rw [h]
    exact five_power_pass (a:=1) (by decide) 0
  have ho := hp.odd_of_ne_two h
  have : Fact p.Prime := ⟨hp⟩
  have hr := prime_multiple_pass (a:=0) (by decide) ho (fun h =>
    odd_avoids_two ho (hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)))
  rwa [pow_zero,one_mul] at hr

variable {W : Type} [AddCommGroup W] [Module (ZMod 5) W] [Finite W]
  {ρ : Linear (ZMod 5) G W} {I : Type} [Finite I] {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

theorem arithmetic_five (hf : Function.Injective ρ) (hi : irreducibleOn ρ)
    (hip : Function.Injective pr) (h2 : ∀ i, pr i ≠ 2)
    (hs : ∀ i, pr i ≠ 5 → Group.IsSolvable (active (pr i) G))
    (hd : ∀ i, pr i ≠ 5 → primeTest 5 (pr i) (Module.finrank (ZMod 5) W)) :
    flexible ρ (prependTwo pr) := by
  apply SylowAbelian.abelian_five hi hf hip h2
  intro i h5
  have := hs i h5
  exact arithmetic_active ((Fact.out : (pr i).Prime).odd_of_ne_two (h2 i))
    (by decide : 5 ≠ 2) hf hi (hd i h5)

theorem degree_five [Group.IsSolvable G] (hf : Function.Injective ρ) (hi : irreducibleOn ρ)
    (hip : Function.Injective pr) (h2 : ∀ i, pr i ≠ 2)
    (hd : Module.finrank (ZMod 5) W = 8 ∨ rankTest 5 (Module.finrank (ZMod 5) W)) :
    flexible ρ (prependTwo pr) := by
  rcases hd with h|h
  · exact solvable_eight hf hi h hip h2
  exact arithmetic_five hf hi hip h2 (fun _ _ => inferInstance)
    (fun i h5 => h _ Fact.out (h2 i) h5)

end ArithmeticRanks

/- ## Chief factors of prescribed ranks -/

section RankLift

attribute [local instance] primeFive

variable {G Q : Type} [Group G] [Group Q] [Finite G] {N : Subgroup G}
  {d : ℕ}

def arithmeticFactors (G : Type) [Group G] :=
  ∀ (H : Type) [Group H] (f : G →* H), Function.Surjective f →
    ∀ N : Subgroup H, chief N → IsPGroup 2 N ∨ IsCyclic N ∨
      (∃ d : ℕ, Nat.card N = 5^d ∧ (d = 8 ∨ rankTest 5 d))

theorem conditional_action {r : ℕ} [Fact r.Prime] [Group.IsSolvable G]
    (hr2 : r ≠ 2) (hn : chief N) (hc : Nat.card N = r^d)
    (hd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ r → abelianSylows p G ∨ primeTest r p d) : primeAction r N := by
  have hpN : IsPGroup r N := IsPGroup.iff_card.mpr ⟨d,hc⟩
  refine ⟨hpN,?_⟩
  have : N.Normal := hn.1.1
  obtain ⟨L⟩ := module_exists (prime_chief hpN hn)
  have hr : Module.finrank (ZMod r) L.V = d := by
    rw [← Nat.card_congr L.e,Module.natCard_eq_pow_finrank (K:=ZMod r),
      Nat.card_eq_fintype_card,ZMod.card] at hc
    exact Nat.pow_right_injective (Fact.out : r.Prime).one_lt hc
  have : Finite L.ρ.range := Finite.of_surjective _ L.ρ.rangeRestrict_surjective
  have : Group.IsSolvable L.ρ.range := Group.isSolvable_of_surjective L.ρ.rangeRestrict_surjective
  have hir : irreducibleOn L.ρ.range.subtype := by
    obtain ⟨hne,hU⟩ := kernel_simple L hn
    exact ⟨hne,fun U hU' => hU U (fun g => hU' (L.ρ.rangeRestrict g))⟩
  intro K _ π hπ hk p hp h2 hq
  have : Fact p.Prime := ⟨hp⟩
  have : Finite K := Finite.of_surjective _ hπ
  rcases hd p hp h2 hq with h|h
  · have hb := abelian_image hπ h
    let P : Sylow p K := default
    have ht := (active_core hb).le_sylow_of_normal P
    exact fun a hx b hy => hb P a (ht hx) b (ht hy)
  have h := arithmetic_active (hp.odd_of_ne_two h2) hr2
    L.ρ.range.subtype_injective hir (by rw [hr]; exact h)
  let a := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let b := QuotientGroup.quotientMulEquivOfEq (hk.trans (module_centralizer L).symm)
  let c := QuotientGroup.quotientKerEquivOfSurjective _ L.ρ.rangeRestrict_surjective
  let E : K ≃* L.ρ.range := (a.symm.trans b).trans c
  have hm := map_active_le (p:=p) E.toMonoidHom E.surjective
  intro x hx y hy
  apply E.injective
  rw [map_mul,map_mul]
  exact h _ (hm ⟨x,hx,rfl⟩) _ (hm ⟨y,hy,rfl⟩)

theorem arithmetic_action [Group.IsSolvable G] (hn : chief N) (hc : Nat.card N = 5^d)
    (hd : rankTest 5 d) : fiveAction N :=
  conditional_action (by decide) hn hc (fun p hp h2 h5 => Or.inr (hd p hp h2 h5))

theorem arithmetic_usable [Group.IsSolvable G] (h : arithmeticFactors G) : usableFactors G := by
  intro H _ f hf N hn
  have : Finite H := Finite.of_surjective _ hf
  have : Group.IsSolvable H := Group.isSolvable_of_surjective hf
  have : N.Normal := hn.1.1
  rcases h H f hf N hn with h|h|⟨d,hc,hd⟩
  · exact Or.inl (binary_action h hn.1.2)
  · exact Or.inl cyclic_factor
  rcases hd with rfl|hd
  · exact Or.inl (size_eight hc)
  exact Or.inr ⟨5,by decide,by decide,arithmetic_action hn hc hd⟩

theorem arithmetic_series [Group.IsSolvable G] (h : arithmeticFactors G) : ActionSeries G :=
  usable_series G (arithmetic_usable h)

variable {I : Type} [Finite I] {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

theorem arithmetic_guide [Group.IsSolvable G] (h : arithmeticFactors G)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) :
    Guide G (prependTwo pr) :=
  series_guide hi hn (arithmetic_series h)

theorem arithmetic_at [Group.IsSolvable G] [Group.IsNilpotent Q] (h : arithmeticFactors G)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    {f : G →* Q} (hf : Function.Surjective f) :
    GuideAt G (prependTwo pr) (f.ker : Set G) :=
  usable_at hi hn G (arithmetic_usable h) f hf

end RankLift

/- ## Prime by prime tests for a solvable extension -/

section MixedRanks

variable {p r e d a b : ℕ} [Fact p.Prime] [Fact r.Prime]
  {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod r) V] [Finite V]
  {χ : Linear (ZMod r) G V} {I : Type} [Finite I] {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

theorem binary_limit (hp : Odd p) (hm : 2^e = p+1) (ha : a ≤ 77)
    (h3 : p = 3 → a ≤ 2) (h7 : p = 7 → a ≤ 10) : 2*a < e*p := by
  have hlow := period_large (mersenne_period hp hm)
  by_cases h : e < 5
  · interval_cases e <;> norm_num at hm
    · rw [show p = 3 by omega]
      have := h3 (by omega)
      omega
    · rw [show p = 7 by omega]
      have := h7 (by omega)
      omega
    have hn := (Fact.out : p.Prime)
    rw [show p = 15 by omega] at hn
    exact absurd hn (by decide)
  have hl : 2^5 ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_lt_of_le (show 2*a < 5*31 by omega)
    (Nat.mul_le_mul (by omega) (by omega))

omit [Fact p.Prime] in
theorem two_depth {n m : ℕ} (h : ¬2 ∣ m) (hd : 2^n ∣ 2^a*m) : n ≤ a := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left n
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (by positivity) (hc.dvd_of_dvd_mul_right hd))

theorem binary_pass (hr : r ≠ 2) (hp : Odd p) (hne : p ≠ r) (ha : a ≤ 77)
    (h3 : p = 3 → a ≤ 2) (h7 : p = 7 → a ≤ 10) (b : ℕ) :
    primeTest r p (2^a*r^b) := by
  have np : ¬p ∣ 2^a*r^b := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim
    (fun h => odd_avoids_two hp ((Fact.out : p.Prime).dvd_of_dvd_pow h))
    (fun h => hne (Nat.prime_eq_prime_of_dvd_pow Fact.out Fact.out h))
  refine ⟨Or.inl np,?_⟩
  intro e he hc
  rcases hc with hc|hc|hc
  · exact np ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hc)
  · have h2 : ¬2 ∣ r^b := fun h =>
      hr (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two Fact.out h).symm
    have := two_depth h2 (square_twos.mp hc)
    have := binary_limit hp he ha h3 h7
    omega
  exact np ((dvd_mul_right _ _).trans hc)

theorem rank_three {a : ℕ} (ha : a ≤ 10) (b : ℕ) : rankTest 3 (2^a*3^b) := by
  intro l hl h2 h3
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact l.Prime := ⟨hl⟩
  exact binary_pass (by decide) (hl.odd_of_ne_two h2) h3 (by omega)
    (fun h => (h3 h).elim) (fun _ => ha) b

theorem fermat_field (hr : r ≠ 2) (hs : ∃ n : ℕ, r-1 = 2^n) (hp : p.Prime) :
    rankTest r p := by
  by_cases h : p = 2
  · rw [h]
    exact char_power_pass (a:=1) hr (by decide) 0
  obtain ⟨n,hn⟩ := hs
  have ho := hp.odd_of_ne_two h
  have hn' : ¬p ∣ r^(2^0)-1 := by
    rw [pow_zero,pow_one,hn]
    exact fun hd => odd_avoids_two ho (hp.dvd_of_dvd_pow hd)
  have ht := odd_multiple_pass (a:=0) (by decide) ho hn'
  rwa [pow_zero,one_mul] at ht

theorem arithmetic_any (hr : r ≠ 2) (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hip : Function.Injective pr) (h2 : ∀ i, pr i ≠ 2)
    (hs : ∀ i, pr i ≠ r → Group.IsSolvable (active (pr i) G))
    (hd : ∀ i, pr i ≠ r → primeTest r (pr i) (Module.finrank (ZMod r) V)) :
    flexible χ (prependTwo pr) := by
  apply SylowWeights.abelian_all hi hf hr hip h2
  intro i h
  have := hs i h
  exact arithmetic_active ((Fact.out : (pr i).Prime).odd_of_ne_two (h2 i)) hr hf hi (hd i h)

def ranked (G : Type) [Group G] (r d : ℕ) :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ r → abelianSylows p G ∨ primeTest r p d

def rankedFactors (G : Type) [Group G] :=
  ∀ (H : Type) [Group H] (f : G →* H), Function.Surjective f →
    ∀ N : Subgroup H, chief N → ∀ r d : ℕ, r.Prime → r ≠ 2 → Nat.card N = r^d →
      IsCyclic N ∨ Nat.card N = 5^8 ∨ ranked G r d

omit [Finite G] in
theorem binary_ranked (hr : r ≠ 2) (ha : a ≤ 77)
    (h3 : r ≠ 3 → 2 < a → abelianSylows 3 G)
    (h7 : r ≠ 7 → 10 < a → abelianSylows 7 G) (b : ℕ) : ranked G r (2^a*r^b) := by
  intro l hl h2 hn
  have : Fact l.Prime := ⟨hl⟩
  by_cases hs : abelianSylows l G
  · exact Or.inl hs
  refine Or.inr (binary_pass hr (hl.odd_of_ne_two h2) hn ha ?_ ?_ b)
  · rintro rfl
    exact le_of_not_gt fun h => hs (h3 hn.symm h)
  rintro rfl
  exact le_of_not_gt fun h => hs (h7 hn.symm h)

omit [Finite G] in
theorem all_ranks (ha : ∀ p : ℕ, p.Prime → p ≠ 2 → abelianSylows p G) :
    rankedFactors G := by
  intro H _ f hf N hn r d hr hr' hc
  exact Or.inr (Or.inr fun p hp h2 _ => Or.inl (ha _ hp h2))

theorem ranks_usable [Group.IsSolvable G] (h : rankedFactors G) : usableFactors G := by
  intro H _ f hf N hn
  have : Finite H := Finite.of_surjective _ hf
  have : Group.IsSolvable H := Group.isSolvable_of_surjective hf
  have : N.Normal := hn.1.1
  obtain ⟨q,hq,he⟩ := elementary_chief hn
  have : Fact q.Prime := ⟨hq⟩
  by_cases heq : q = 2
  · subst q
    exact Or.inl (binary_action (element_group he) hn.1.2)
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp (element_group he)
  rcases h _ f hf N hn q m hq heq hm with hcyc|h8|hs
  · exact Or.inl cyclic_factor
  · exact Or.inl (size_eight h8)
  refine Or.inr ⟨q,hq,heq,conditional_action heq hn hm ?_⟩
  intro l hl h2 hq'
  have : Fact l.Prime := ⟨hl⟩
  exact (hs _ hl h2 hq').imp_left (abelian_image hf)

theorem ranks_series [Group.IsSolvable G] (h : rankedFactors G) : ActionSeries G :=
  usable_series G (ranks_usable h)

theorem odd_abelian_series [Group.IsSolvable G]
    (ha : ∀ p : ℕ, p.Prime → p ≠ 2 → abelianSylows p G) : ActionSeries G :=
  ranks_series (all_ranks ha)

theorem ranks_at [Group.IsSolvable G] {Q : Type} [Group Q] [Group.IsNilpotent Q]
    (h : rankedFactors G) (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    {f : G →* Q} (hf : Function.Surjective f) :
    GuideAt G (prependTwo pr) (f.ker : Set G) :=
  usable_at hi hn G (ranks_usable h) f hf

end MixedRanks

end SylowFailure

#print axioms SylowFailure.arithmetic_active
#print axioms SylowFailure.power_eight
#print axioms SylowFailure.low_power
#print axioms SylowFailure.three_divides
#print axioms SylowFailure.easy_rank_pass
#print axioms SylowFailure.fermat_exponent
#print axioms SylowFailure.char_power_pass
#print axioms SylowFailure.odd_multiple_pass
#print axioms SylowFailure.three_even
#print axioms SylowFailure.small_rank_pass
#print axioms SylowFailure.fermat_rank
#print axioms SylowFailure.five_power_pass
#print axioms SylowFailure.prime_multiple_pass
#print axioms SylowFailure.prime_rank
#print axioms SylowFailure.arithmetic_five
#print axioms SylowFailure.degree_five
#print axioms SylowFailure.conditional_action
#print axioms SylowFailure.arithmetic_action
#print axioms SylowFailure.arithmetic_usable
#print axioms SylowFailure.arithmetic_series
#print axioms SylowFailure.arithmetic_guide
#print axioms SylowFailure.arithmetic_at
#print axioms SylowFailure.binary_limit
#print axioms SylowFailure.two_depth
#print axioms SylowFailure.binary_pass
#print axioms SylowFailure.rank_three
#print axioms SylowFailure.fermat_field
#print axioms SylowFailure.arithmetic_any
#print axioms SylowFailure.binary_ranked
#print axioms SylowFailure.all_ranks
#print axioms SylowFailure.ranks_usable
#print axioms SylowFailure.ranks_series
#print axioms SylowFailure.odd_abelian_series
#print axioms SylowFailure.ranks_at
