import MatrixSpace

/-!
# The faithful irreducible solvable test in degree eight over the field of order five

The noncore argument gives at least 75000 simultaneous regular vectors
after arbitrary translations and conjugations of the favorable choices.
The theorem solvable_eight combines this with the core proof.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Small intersections and the kernel in degree eight -/

section BinaryData

open SylowOdd
attribute [local instance] SylowBinary.three primeFive
variable {G H V : Type} [Group G] [Group H] [Finite G]
  [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {q : G →* H} {N : Subgroup H} {χ : Linear (ZMod 5) G V}
open SylowBinary
attribute [local instance] binaryGL

def boundedThree (G : Type) [Group G] :=
  ∀ P R : Sylow 3 G, ∃ z, Nat.card (hit P R z) ≤ 3

omit [Finite G] in
theorem from_binary_image {X : Type} [Group X] {f : G →* X}
    (hk : IsPGroup 2 f.ker) (hs : smallPull f) : boundedThree G := by
  intro P R
  obtain ⟨z,hz⟩ := hs P R
  have ht : Disjoint (hit P R z) f.ker :=
    IsPGroup.disjoint_of_ne 3 2 (by decide) _ _ P.isPGroup.to_inf_left hk
  refine ⟨z,?_⟩
  rwa [card_on_image f,disjoint_iff.mp ht,Subgroup.card_bot,one_mul]

theorem binary_absent {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (hd : Module.finrank (ZMod 2) W = 6) (r : G →* Lin2 W) (hk : IsPGroup 2 r.ker)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (he : p = 13 ∨ p = 313) : ¬ p ∣ Nat.card G := by
  let e : W ≃ₗ[ZMod 2] B := LinearEquiv.ofFinrankEq _ _ (hd.trans binary_dim.symm)
  have ht := r.range.card_subgroup_dvd_card
  rw [Nat.card_congr (SylowPower.coordinateChange e).toEquiv,binary_order] at ht
  rw [← Subgroup.card_ker_mul_card_range r,(Fact.out : p.Prime).dvd_mul]
  rintro (h | h)
  · obtain ⟨n,hn⟩ := hk.exists_card_eq
    rw [hn] at h
    exact hp (Nat.prime_eq_prime_of_dvd_pow Fact.out Nat.prime_two h)
  rcases he with rfl|rfl <;> exact absurd (h.trans ht) (by decide)

theorem section_effects [Finite H] (hq : Function.Surjective q)
    (N : Subgroup H) [N.Normal] :
    ∀ (_ : elemSection 2 N) (_ : chief N) (F : KernelModule H 2 N),
    Nat.card N ≤ 64 → ¬active 3 G ≤ (F.ρ.comp q).ker →
    Nat.card N = 64 ∧ active 2 G ≤ (F.ρ.comp q).ker ∧ smallPull (F.ρ.comp q) := by
  let f := QuotientGroup.mk' N
  have he : f.ker = N := QuotientGroup.ker_mk' N
  rw [← he]
  intro h hm F hd hn
  exact binary_chief hq (QuotientGroup.mk'_surjective N) h hm F hd hn

structure eightKernel (χ : Linear (ZMod 5) G V) (L : Subgroup G) : Prop where
  act : active 2 G ≤ L
  size : Nat.card L ≤ 256
  fixed : ∀ g ∈ L, g ≠ 1 → Nat.card (fixedSet χ g) ≤ 625
  threeSmall : boundedThree G
  other : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → active p G = ⊥

theorem data_from_chief (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (c : centralChief q N 2) : ∃ L : Subgroup G, eightKernel χ L := by
  have : Finite H := Finite.of_surjective _ c.onto
  have : N.Normal := c.minimal.1.1
  obtain ⟨F⟩ := module_exists c.elem
  obtain ⟨hbound,hfull⟩ := chief_bound hf hi hd hn c
  obtain ⟨h64,ha,hs⟩ := section_effects c.onto N c.elem c.minimal F hbound
    (nontrivial_motion c F)
  have hm := hfull h64
  obtain ⟨hc,hk⟩ := map_limited hf hi hd hn c hm F
  have h6 : Module.finrank (ZMod 2) F.V = 6 := by
    rw [← Nat.card_congr F.e,Module.natCard_eq_pow_finrank (K:=ZMod 2),
      Nat.card_eq_fintype_card,ZMod.card] at h64
    exact Nat.pow_right_injective (by decide : 1 < 2) h64
  refine ⟨_,ha,hc.trans (by rw [h64]),fun _ => kernel_count hf hi hd hn c hm F,
    from_binary_image hk hs,?_⟩
  intro p hp h2 h3 h5
  have : Fact p.Prime := ⟨hp⟩
  by_contra h
  have h' := eight_divisors hf hi hd h2 h3 h5 h
  exact h (absent_active (binary_absent h6 _ hk h2 h'))

theorem noncore_data [Group.IsSolvable G] (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G)) :
    ∃ L : Subgroup G, eightKernel χ L := by
  let Z := insideCenter (active 3 G)
  obtain ⟨p,hp,N,c⟩ := find_inner (QuotientGroup.mk'_surjective Z) (QuotientGroup.ker_mk' Z) hn
  have : Fact p.Prime := ⟨hp⟩
  have he := forced_binary hf hi hd hn c
  subst p
  exact data_from_chief hf hi hd hn c

end BinaryData

/- ## A lower bound on the number of vectors left after two translations -/

section TranslatedCount

open SylowOdd
attribute [local instance] primeFive SylowBinary.three
variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {χ : Linear (ZMod 5) G V} {T : Subgroup G}

def badVectors (χ : Linear (ZMod 5) G V) (L : Subgroup G) (t : V) :=
  {v : V | ∃ g ∈ L, g ≠ 1 ∧ χ g (v+t) = v+t}

theorem bad_count (t : V) {n : ℕ}
    (h : ∀ g ∈ T, g ≠ 1 → Nat.card (fixedSet χ g) ≤ n) :
    (badVectors χ T t).ncard ≤ (Nat.card T - 1)*n := by
  classical
  let S : Set G := (T : Set G) \ {1}
  let := Fintype.ofFinite S
  let D := Σ g : S, fixedSet χ g.val
  let u : D → V := fun x => x.2.val - t
  have he : badVectors χ T t ⊆ Set.range u := by
    rintro v ⟨g,hg,hn,hv⟩
    exact ⟨⟨⟨g,hg,hn⟩,⟨_,hv⟩⟩,add_sub_cancel_right _ _⟩
  have hc : Nat.card S = Nat.card T - 1 := by
    unfold S
    rw [Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem T.one_mem,← Nat.card_coe_set_eq]
    rfl
  have hb := Nat.card_le_card_of_surjective (Set.rangeFactorization u)
    Set.rangeFactorization_surjective
  rw [← hc]
  refine (Set.ncard_le_ncard he).trans ?_
  rw [← Nat.card_coe_set_eq]
  apply le_trans hb
  rw [show Nat.card D = _ from Nat.card_sigma]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun (g : S) _ => h g.val g.property.1 g.property.2))

omit [Finite G] in
theorem proper_count (hf : Function.Injective χ) (hd : Module.finrank (ZMod 5) V = 8)
    {g : G} (hg : g ≠ 1) : Nat.card (fixedSet χ g) ≤ 78125 := by
  have h : χ g ≠ 1 := by rwa [← map_one χ,Ne,hf.eq_iff]
  obtain ⟨j,hj,he⟩ := SylowBinary.fixed_power h
  rw [hd] at hj
  rw [he,ZMod.card]
  exact Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : j ≤ 7)

/-- The union bound is uniform over two independent translations and
allows the entire kernel in the first test. -/
theorem reserve (hf : Function.Injective χ) (hd : Module.finrank (ZMod 5) V = 8)
    (hk : eightKernel χ T) {U : Subgroup G} (hu : Nat.card U ≤ 3) (s t : V) :
    75000 ≤ ((badVectors χ T s ∪ badVectors χ U t)ᶜ).ncard := by
  have hv : Nat.card V = 390625 := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 5),Nat.card_eq_fintype_card,ZMod.card,hd]
    decide
  have h1 := bad_count s hk.fixed
  have h2 := bad_count (T:=U) t (fun g _ hg => proper_count hf hd hg)
  have h3 := Set.ncard_union_le (badVectors χ T s) (badVectors χ U t)
  rw [Set.ncard_compl,hv]
  have := hk.size
  omega

variable {I : Type} {pr : I → ℕ}

omit [Finite G] [Finite V] [Module (ZMod 5) V] in
theorem two_shifts (hin : Function.Injective pr) (D : I → Subgroup G) (t : I → V)
    (h3 : ∀ i, pr i = 3 → Nat.card (D i) ≤ 3) :
    ∃ (s w : V) (U : Subgroup G), Nat.card U ≤ 3 ∧ (∀ i, pr i = 2 → t i = s) ∧
      ∀ i, pr i = 3 → t i = w ∧ D i = U := by
  have ht : ∃ s : V, ∀ i, pr i = 2 → t i = s := by
    by_cases h : ∃ j, pr j = 2
    · obtain ⟨j,hj⟩ := h
      exact ⟨t j,fun _ hi => congrArg t (hin (hi.trans hj.symm))⟩
    exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨s,hs⟩ := ht
  by_cases h : ∃ j, pr j = 3
  · obtain ⟨j,hj⟩ := h
    refine ⟨s,t j,D j,h3 _ hj,hs,fun i hi => ?_⟩
    rw [hin (hi.trans hj.symm)]
    exact ⟨rfl,rfl⟩
  exact ⟨s,0,⊥,by rw [Subgroup.card_bot]; decide,hs,fun i hi => (h ⟨i,hi⟩).elim⟩

def allFree (χ : Linear (ZMod 5) G V) (pr : I → ℕ) (D : I → Subgroup G) (t : I → V) :=
  {v : V | ∀ i, pr i ≠ 5 → ∀ g ∈ D i, χ g (v+t i) = v+t i → g = 1}

theorem joint_reserve (hf : Function.Injective χ) (hd : Module.finrank (ZMod 5) V = 8)
    (hk : eightKernel χ T) (hin : Function.Injective pr) (D : I → Subgroup G)
    (h2 : ∀ i, pr i = 2 → D i ≤ T) (h3 : ∀ i, pr i = 3 → Nat.card (D i) ≤ 3)
    (h0 : ∀ i, pr i ≠ 2 → pr i ≠ 3 → pr i ≠ 5 → D i = ⊥) (t : I → V) :
    75000 ≤ (allFree χ pr D t).ncard := by
  obtain ⟨s,w,U,hU,hs,hw⟩ := two_shifts hin D t h3
  apply (reserve hf hd hk hU s w).trans
  refine Set.ncard_le_ncard ?_
  intro v hv i hi g hg hfix
  by_contra he
  by_cases h : pr i = 2
  · rw [hs _ h] at hfix
    exact hv (Or.inl ⟨g,h2 _ h hg,he,hfix⟩)
  by_cases h' : pr i = 3
  · rw [(hw _ h').1] at hfix
    rw [(hw _ h').2] at hg
    exact hv (Or.inr ⟨g,hg,he,hfix⟩)
  exact he (mem_bot.mp ((h0 _ h h' hi).le hg))

omit [Finite V] in
theorem small_choices (hk : eightKernel χ T) {p : ℕ} [Fact p.Prime] (P R : Sylow p G) :
    ∃ z : G, ∀ h, (p = 2 → conjSub h (hit P R z) ≤ T) ∧
      (p = 3 → Nat.card (conjSub h (hit P R z)) ≤ 3) ∧
      (p ≠ 2 → p ≠ 3 → p ≠ 5 → conjSub h (hit P R z) = ⊥) := by
  by_cases hp : p = 3
  · subst p
    obtain ⟨z,hz⟩ := hk.threeSmall P R
    exact ⟨z,fun h => ⟨fun he => absurd he (by decide),fun _ => by rwa [card_conjSub],
      fun _ h3 => (h3 rfl).elim⟩⟩
  obtain ⟨M,-,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (hit P R)) (hit P R 1) ⟨1,rfl⟩
  obtain ⟨z,rfl⟩ := hm.1
  refine ⟨z,fun h => ?_⟩
  have ha : conjSub h (hit P R z) ≤ active p G := by
    rintro _ ⟨x,hx,rfl⟩
    exact Subgroup.Normal.conj_mem _ (minimal_le_active P R hm hx) _
  refine ⟨fun h2 => ?_,fun h3 => (hp h3).elim,fun h2 h3 h5 => ?_⟩
  · subst p
    exact ha.trans hk.act
  exact le_bot_iff.mp (ha.trans (hk.other p Fact.out h2 h3 h5).le)

variable [∀ i, Fact (pr i).Prime]

/-- The regularity conclusion in the noncore case holds with this
uniform lower bound, including for arbitrary conjugates of the choices. -/
theorem many_vectors (hf : Function.Injective χ) (hd : Module.finrank (ZMod 5) V = 8)
    (hk : eightKernel χ T) (hin : Function.Injective pr)
    (P R : (i : I) → Sylow (pr i) G) :
    ∃ y : I → G, ∀ (h : I → G) (t : I → V), 75000 ≤
      (allFree χ pr (fun i => conjSub (h i) (hit (P i) (R i) (y i))) t).ncard := by
  choose y hy using fun i => small_choices hk (P i) (R i)
  exact ⟨y,fun h t => joint_reserve hf hd hk hin _
    (fun i => (hy i (h i)).1) (fun i => (hy i (h i)).2.1)
      (fun i => (hy i (h i)).2.2) t⟩

theorem noncore_eight [Group.IsSolvable G] (hf : Function.Injective χ)
    (hi : irreducibleOn χ) (hd : Module.finrank (ZMod 5) V = 8)
    (hn : ¬IsPGroup 3 (active 3 G)) (hin : Function.Injective pr) :
    imageTest χ pr (fun _ => True) := by
  obtain ⟨T,hk⟩ := noncore_data hf hi hd hn
  intro P R
  obtain ⟨y,hy⟩ := many_vectors hf hd hk hin P R
  refine ⟨y,fun h D hD _ t u => ?_⟩
  have he : D = fun i => conjSub (h i) (hit (P i) (R i) (y i)) :=
    funext fun i => hD i trivial
  have hv : 75000 ≤ (allFree χ pr D t).ncard := by rw [he]; exact hy h t
  obtain ⟨v,hv'⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt (lt_of_lt_of_le (by decide) hv))
  exact ⟨v,fun i hp => ⟨fun _ => hv' i hp,fun hh => (hh trivial).elim⟩⟩

/-- The mixed test in dimension eight over the field of order five,
including arbitrary three-cores and the noncore case. -/
theorem solvable_eight [Finite I] [Group.IsSolvable G] (hf : Function.Injective χ)
    (hi : irreducibleOn χ) (hd : Module.finrank (ZMod 5) V = 8)
    (hin : Function.Injective pr) (hne : ∀ i, pr i ≠ 2) :
    flexible χ (prependTwo pr) := by
  by_cases h : IsPGroup 3 (active 3 G)
  · exact eight_cores hf hi hd hin hne h
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  exact ⟨_,noncore_eight hf hi hd h (prepend_injective hin hne)⟩

end TranslatedCount

end SylowAssembly

#print axioms SylowAssembly.from_binary_image
#print axioms SylowAssembly.binary_absent
#print axioms SylowAssembly.section_effects
#print axioms SylowAssembly.data_from_chief
#print axioms SylowAssembly.noncore_data
#print axioms SylowAssembly.bad_count
#print axioms SylowAssembly.proper_count
#print axioms SylowAssembly.reserve
#print axioms SylowAssembly.two_shifts
#print axioms SylowAssembly.joint_reserve
#print axioms SylowAssembly.small_choices
#print axioms SylowAssembly.many_vectors
#print axioms SylowAssembly.noncore_eight
#print axioms SylowAssembly.solvable_eight
