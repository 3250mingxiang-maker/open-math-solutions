import AbelianFields

/-!
# Passing from the degree-eight and abelian tests to finite groups

Full prescriptions hold for the indicated series, with no bound on the
group order. The conditional reduction for general finite groups no
longer requires either case of the faithful linear input.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## The action of a group on an abelian minimal normal subgroup -/

section ActionRule

attribute [local instance] primeFive
variable {G Q I : Type} [Group G] [Group Q] [Finite G] [Finite I]
  {r : ℕ} [Fact r.Prime] {N : Subgroup G} {f : G →* Q} {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

/-- A condition just on the conjugation image and the order of the
chief factor. The image may be presented by any epimorphism with the
given kernel. -/
def factorAction (N : Subgroup G) : Prop :=
  ∀ (K : Type) [Group K] (π : G →* K), Function.Surjective π →
    π.ker = centralizer (N : Set G) → Group.IsSolvable K ∧
      (∀ r p : ℕ, r.Prime → p.Prime → r ≠ 2 → p ≠ 2 → p ≠ r → IsPGroup r N →
        contact K p → Nat.card N = 5^8)

/-- Arbitrary dimension in characteristic r. This permits nonsolvable
conjugation images. -/
def primeAction (r : ℕ) (N : Subgroup G) : Prop :=
  IsPGroup r N ∧ ∀ (K : Type) [Group K] (π : G →* K), Function.Surjective π →
    π.ker = centralizer (N : Set G) → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ r →
      commInside (active p K)

abbrev fiveAction (N : Subgroup G) := primeAction 5 N

def usableAction (N : Subgroup G) : Prop :=
  factorAction N ∨ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ primeAction r N

omit [Finite G] [Fact r.Prime] in
theorem module_centralizer (F : KernelModule G r N) :
    F.ρ.rangeRestrict.ker = centralizer (N : Set G) := by
  ext g
  rw [MonoidHom.mem_ker,mem_centralizer_iff]
  constructor
  · intro h a ha
    have he : F.ρ g = 1 := congrArg Subtype.val h
    obtain ⟨v,hv⟩ := F.e.surjective ⟨a,ha⟩
    have ht := (module_fixed F g v).mp (by rw [he]; rfl)
    rw [hv] at ht
    exact ht.symm.eq
  intro h
  apply Subtype.ext
  exact LinearEquiv.ext fun v => (module_fixed F g v).mpr
    (h _ (F.e v).property).symm

omit [Finite G] in
theorem eight_rank (F : KernelModule G r N)
    (hc : Nat.card N = 5^8) : r = 5 ∧ Module.finrank (ZMod r) F.V = 8 := by
  rw [← Nat.card_congr F.e,Module.natCard_eq_pow_finrank (K:=ZMod r),
    Nat.card_eq_fintype_card,ZMod.card] at hc
  have hn : Module.finrank (ZMod r) F.V ≠ 0 := fun e => absurd (e ▸ hc : r^0 = 5^8)
    (by rw [pow_zero]; decide)
  have hh := Nat.prime_eq_prime_of_dvd_pow (Fact.out : r.Prime) (by decide : Nat.Prime 5)
    (show r ∣ 5^8 by rw [← hc]; exact dvd_pow_self r hn)
  refine ⟨hh,?_⟩
  exact Nat.pow_right_injective (Fact.out : r.Prime).one_lt (hc.trans (by rw [hh]))

theorem tested_action (F : KernelModule G r N) (hc : chief N) (he : elemSection r N)
    (h : usableAction N) (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) :
    flexible F.ρ.range.subtype (prependTwo pr) := by
  have : Finite F.ρ.range := Finite.of_surjective _ F.ρ.rangeRestrict_surjective
  have hir : irreducibleOn F.ρ.range.subtype := by
    obtain ⟨hne,hU⟩ := kernel_simple F hc
    exact ⟨hne,fun U hU' => hU U (fun g => hU' (F.ρ.rangeRestrict g))⟩
  rcases h with h | ⟨q,hq,h2,hqN,h⟩
  case inr =>
    have : Fact q.Prime := ⟨hq⟩
    have hchar : r = q := by
      by_contra hr
      exact hc.1.2 (disjoint_self.mp
        (IsPGroup.disjoint_of_ne r q hr N N (element_group he) hqN))
    subst q
    exact SylowWeights.abelian_all hir F.ρ.range.subtype_injective h2 hi hn
      (fun i hp => h _ F.ρ.rangeRestrict F.ρ.rangeRestrict_surjective
        (module_centralizer F) _ Fact.out (hn i) hp)
  obtain ⟨hsol,hs⟩ := h _ F.ρ.rangeRestrict F.ρ.rangeRestrict_surjective (module_centralizer F)
  by_cases ht : r ≠ 2 ∧ ∃ i, pr i ≠ r ∧ contact F.ρ.range (pr i)
  · obtain ⟨h2,i,hp,hc'⟩ := ht
    have hh := hs r (pr i) Fact.out Fact.out h2 (hn i) hp (element_group he) hc'
    obtain ⟨h5,hd⟩ := eight_rank F hh
    subst r
    exact solvable_eight F.ρ.range.subtype_injective hir hd hi hn
  exact flexible_no_contact hi hn (fun h2 i hp hc' => ht ⟨h2,i,hp,hc'⟩)

theorem action_lift [Group.IsSolvable f.ker] (hf : Function.Surjective f)
    (hc : chief f.ker) (h : usableAction f.ker)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    {W : Set Q} (top : GuideAt Q (prependTwo pr) W) :
    GuideAt G (prependTwo pr) (f ⁻¹' W) := by
  obtain ⟨p,hp,he⟩ := elementary_chief hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨F⟩ := module_exists he
  obtain ⟨π,hπ,hρ,-⟩ := kernel_image F he hc hf
  obtain ⟨reg,hreg⟩ := tested_action F hc he h hi hn
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  refine guideAt_of_mixed f hf (element_group he) π ?_ top
    (mixed_of_image F F.ρ.range.subtype hf hπ hρ he hreg)
  intro z hz a ha
  obtain ⟨v,hv⟩ := F.e.surjective (⟨a,ha⟩ : f.ker)
  rw [← show (F.e v).val = a from congrArg Subtype.val hv,← module_fixed,← hρ,hz]
  rfl

end ActionRule

/- ## Useful sufficient conditions for the action hypothesis -/

section ChiefRules

attribute [local instance] primeFive
variable {G Q I : Type} [Group G] [Group Q] [Finite G] [Finite I]
  {r : ℕ} [Fact r.Prime] {N : Subgroup G} {f : G →* Q} {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

omit [Finite G] in
theorem size_eight [Group.IsSolvable G] (h : Nat.card N = 5^8) : factorAction N :=
  fun _ _ _ hs _ => ⟨Group.isSolvable_of_surjective hs,fun _ _ _ _ _ _ _ _ _ => h⟩

omit [Finite G] in
theorem binary_action [Group.IsSolvable G] (hb : IsPGroup 2 N) (hs : N ≠ ⊥) :
    factorAction N := by
  intro K _ π hπ _
  refine ⟨Group.isSolvable_of_surjective hπ,?_⟩
  intro r p hr _ h2 _ _ h _
  have : Fact r.Prime := ⟨hr⟩
  have hd := IsPGroup.disjoint_of_ne r 2 h2 N N h hb
  exact (hs (disjoint_self.mp hd)).elim

omit [Finite G] in
theorem commutative_factor
    (h : ∀ g h : G, g*h*(h*g)⁻¹ ∈ centralizer (N : Set G)) : factorAction N := by
  intro K _ π hπ hk
  have hc : ∀ a b : K, a*b=b*a := by
    intro a b
    obtain ⟨x,rfl⟩ := hπ a
    obtain ⟨y,rfl⟩ := hπ b
    have ht : x*y*(y*x)⁻¹ ∈ π.ker := hk.ge (h x y)
    rwa [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one] at ht
  refine ⟨Group.isSolvable_of_comm hc,?_⟩
  rintro _ _ _ _ _ _ _ _ ⟨X,Y,-,-,x,-,y,-,hne⟩
  exact (hne (hc x y)).elim

omit [Finite G] in
theorem cyclic_factor [N.Normal] [IsCyclic N] : factorAction N := by
  let ρ : G →* MulAut N := MulAut.conjNormal
  obtain ⟨a,ha⟩ := exists_zpow_surjective N
  have hcomm (x y : G) : ρ x * ρ y = ρ y * ρ x := by
    apply MulEquiv.ext
    intro b
    obtain ⟨n,rfl⟩ := ha b
    obtain ⟨i,hi⟩ := ha (ρ x a)
    obtain ⟨j,hj⟩ := ha (ρ y a)
    rw [map_zpow,map_zpow]
    congr 1
    change ρ x (ρ y a) = ρ y (ρ x a)
    rw [← hj,← hi,map_zpow,map_zpow,← hi,← hj,← zpow_mul,← zpow_mul,mul_comm]
  apply commutative_factor
  intro x y
  let z := x*y*(y*x)⁻¹
  have hz : ρ z = 1 := by
    unfold z
    rw [map_mul,map_inv,map_mul,map_mul,hcomm,mul_inv_cancel]
  apply mem_centralizer_iff.mpr
  intro a ha
  have he : z*a*z⁻¹ = a := congrArg (fun b : MulAut N => (b ⟨a,ha⟩).val) hz
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

def awayFromFive (G : Type) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → abelianSylows p G

theorem away_image (hf : Function.Surjective f) (ha : awayFromFive G) : awayFromFive Q := by
  intro p hp h2 h5
  have : Fact p.Prime := ⟨hp⟩
  exact abelian_image hf (ha _ hp h2 h5)

theorem action_from_sylows (ha : awayFromFive G) (h5 : IsPGroup 5 N) : fiveAction N := by
  refine ⟨h5,?_⟩
  intro K _ π hπ _ p hp h2 he
  have : Finite K := Finite.of_surjective π hπ
  have : Fact p.Prime := ⟨hp⟩
  have hb := away_image hπ ha _ hp h2 he
  let P : Sylow p K := default
  have ht := (active_core hb).le_sylow_of_normal P
  exact fun a hx b hy => hb P a (ht hx) b (ht hy)

end ChiefRules

/- ## Full prescriptions along a series -/

section ActionChain

variable {G Q I : Type} [Group G] [Group Q] {pr : I → ℕ}

/-- At each extension the displayed kernel is an abelian chief factor.
No bound is imposed on the length of the series or the resulting order. -/
inductive ActionSeries : ∀ (H : Type) [Group H], Prop
  | coprime {H : Type} [Group H] (hc : countsCoprime H) : ActionSeries H
  | nil {H : Type} [Group H] [Group.IsNilpotent H] : ActionSeries H
  | odd {H : Type} [Group H] [Group.IsSolvable H] (h : ¬2 ∣ Nat.card H) : ActionSeries H
  | cores {H : Type} [Group H] [Group.IsSolvable H] (h : coreQuotients H) : ActionSeries H
  | step {H K : Type} [Group H] [Group K] (f : H →* K) (hf : Function.Surjective f)
      [Group.IsSolvable f.ker] (hc : chief f.ker) (ht : usableAction f.ker)
      (h : ActionSeries K) : ActionSeries H

variable [hG : Finite G] [Finite I] [∀ i, Fact (pr i).Prime]

theorem series_guide (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (h : ActionSeries G) : Guide G (prependTwo pr) := by
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  revert hG
  induction h <;> intro hG
  case coprime h => exact guide_coprime h (prepend_injective hi hn)
  case nil => exact guide_of_subset (guideAt_nilpotent 1)
  case odd H _ _ h =>
    apply guide_exact
    intro P R t
    obtain ⟨x,hx⟩ := exact_odd_solvable hi hn H (fun i => P (some i)) (fun i => R (some i))
      (fun i => t (some i))
    refine ⟨x,fun i => ?_⟩
    cases i with
    | some i => exact hx i
    | none =>
      have hz : (P none).toSubgroup = ⊥ := sylow_absent (p:=2) h _
      simp [hit,hz]
  case cores H _ _ h =>
    have ht : all_cores H (prependTwo pr) := fun K _ g hg i => h K g hg _ Fact.out
    exact guide_exact (exact_cores (prepend_injective hi hn) ht)
  case step f hf _ hc ht _ ih =>
    exact guide_of_subset (action_lift hf hc ht hi hn
      (guide_univ.mpr (@ih (Finite.of_surjective f hf))))

theorem action_joint [Group.IsSolvable G] (hi : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) (h : ActionSeries G) : OpenJoint pr G :=
  joint_of_guide (odd_comm_solvable hi hn G) (series_guide hi hn h)

theorem action_translated (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (ht : ActionSeries G) (P R : Sylow 2 G) (X Y : (i : I) → Sylow (pr i) G) :
    ∃ x : G, Minimal (· ∈ Set.range (hit P R)) (hit P R x) ∧
      ∀ i, Minimal (· ∈ Set.range (hit (X i) (Y i))) (hit (X i) (Y i) x) := by
  let S : (i : Option I) → Sylow (prependTwo pr i) G
    | none => P
    | some i => X i
  let T : (i : Option I) → Sylow (prependTwo pr i) G
    | none => R
    | some i => Y i
  obtain ⟨x,hx⟩ := translated_of_guide (series_guide hi hn ht) S T
  exact ⟨x,hx none,fun i => hx (some i)⟩

theorem action_diagonal :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G → ActionSeries G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  intro G _ _ _ ht H
  let pr := fun i : OddIndex G => (i.val : ℕ)
  let X : (i : OddIndex G) → Sylow (pr i) G := fun i => H i.val
  let P : Sylow 2 G := if h : 2 ∈ (Nat.card G).primeFactors then H ⟨2,h⟩
    else Sylow.nonempty.some
  have hp (i : OddIndex G) : (pr i).Prime := Nat.prime_of_mem_primeFactors i.val.property
  have hi : Function.Injective pr := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hF : ∀ i, Fact (pr i).Prime := fun i => ⟨hp i⟩
  obtain ⟨x,hx,ho⟩ := action_translated hi (fun i => i.property) ht P P X X
  refine ⟨x,fun p => ?_⟩
  by_cases he : (p : ℕ) = 2
  · have h2 : 2 ∈ (Nat.card G).primeFactors := he ▸ p.property
    rw [show p = ⟨2,h2⟩ from Subtype.ext he]
    rw [show P = H ⟨2,h2⟩ by simp [P,h2]] at hx
    exact hx
  exact ho ⟨p,he⟩

end ActionChain

/- ## A criterion stated only in terms of chief factors -/

section ChiefSizes

variable {G Q I : Type} [Group G] [Group Q] {f : G →* Q} {pr : I → ℕ}

/-- Every chief factor, viewed as a minimal normal subgroup of a
quotient, is binary, cyclic, or of order 5^8. -/
def factorSizes (G : Type) [Group G] :=
  ∀ (H : Type) [Group H] (f : G →* H), Function.Surjective f →
    ∀ N : Subgroup H, chief N → IsPGroup 2 N ∨ IsCyclic N ∨ Nat.card N = 5^8

theorem sizes_image (hs : factorSizes G) (hf : Function.Surjective f) : factorSizes Q :=
  fun H _ u hu => hs H (u.comp f) (hu.comp hf)

theorem action_of_sizes [Group.IsSolvable G] {N : Subgroup G}
    (hs : factorSizes G) (hn : chief N) : factorAction N := by
  have : N.Normal := hn.1.1
  rcases hs G (MonoidHom.id G) Function.surjective_id N hn with h | h | h
  · exact binary_action h hn.1.2
  · exact cyclic_factor
  exact size_eight h

def usableFactors (G : Type) [Group G] :=
  ∀ (H : Type) [Group H] (f : G →* H), Function.Surjective f →
    ∀ N : Subgroup H, chief N → usableAction N

theorem usable_image (hs : usableFactors G) (hf : Function.Surjective f) : usableFactors Q :=
  fun H _ u hu => hs H (u.comp f) (hu.comp hf)

theorem sized_factors [Group.IsSolvable G] (hs : factorSizes G) : usableFactors G := by
  intro H _ f hf N hn
  have : Group.IsSolvable H := Group.isSolvable_of_surjective hf
  exact Or.inl (action_of_sizes (sizes_image hs hf) hn)

def binaryCyclicFive (G : Type) [Group G] :=
  ∀ (H : Type) [Group H] (f : G →* H), Function.Surjective f →
    ∀ N : Subgroup H, chief N → IsPGroup 2 N ∨ IsCyclic N ∨ IsPGroup 5 N

theorem abelian_factors [Finite G] [Group.IsSolvable G]
    (hs : binaryCyclicFive G) (ha : awayFromFive G) : usableFactors G := by
  intro H _ f hf N hn
  have : Group.IsSolvable H := Group.isSolvable_of_surjective hf
  have : Finite H := Finite.of_surjective _ hf
  have : N.Normal := hn.1.1
  rcases hs _ f hf N hn with h|h|h
  · exact Or.inl (binary_action h hn.1.2)
  · exact Or.inl cyclic_factor
  exact Or.inr ⟨5,by decide,by decide,action_from_sylows (away_image hf ha) h⟩

theorem usable_series (A : Type) [Group A] [Finite A] [Group.IsSolvable A]
    (hs : usableFactors A) : ActionSeries A := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    have : Group.IsNilpotent A := inferInstance
    exact .nil
  | inr h =>
    obtain ⟨N,-,hn⟩ := exists_minimal_le_of_wellFoundedLT
      (fun M : Subgroup A => M.Normal ∧ M ≠ ⊥) ⊤ ⟨inferInstance,top_ne_bot⟩
    have : N.Normal := hn.1.1
    let q := QuotientGroup.mk' N
    have hq := QuotientGroup.mk'_surjective N
    have hker : chief q.ker := by rwa [show q.ker = N from QuotientGroup.ker_mk' _]
    have hcard : Nat.card (A ⧸ N) < Nat.card A := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hn.1.2)
    exact .step q hq hker (hs A (MonoidHom.id A) Function.surjective_id _ hker)
      (usable_series (A ⧸ N) (usable_image hs hq))
termination_by Nat.card A
decreasing_by exact hcard

variable [Finite I] [∀ i, Fact (pr i).Prime]

theorem sizes_series (A : Type) [Group A] [Finite A] [Group.IsSolvable A]
    (hs : factorSizes A) : ActionSeries A :=
  usable_series A (sized_factors hs)

theorem sizes_guide [Finite G] [Group.IsSolvable G] (hs : factorSizes G)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) :
    Guide G (prependTwo pr) := series_guide hi hn (sizes_series G hs)

/-- The extra constraint in the radical argument. The simultaneous
witness may be required to project to 1 in any nilpotent quotient. -/
theorem usable_at [Group.IsNilpotent Q] (hi : Function.Injective pr) (hne : ∀ i, pr i ≠ 2)
    (A : Type) [Group A] [Finite A] [Group.IsSolvable A] (hs : usableFactors A)
    (f : A →* Q) (hf : Function.Surjective f) : GuideAt A (prependTwo pr) (f.ker : Set A) := by
  by_cases hb : f.ker = ⊥
  · have : Group.IsNilpotent A := Group.nilpotent_of_mulEquiv
      (MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hb, hf⟩).symm
    have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
    rw [hb, Subgroup.coe_bot]
    exact guideAt_nilpotent 1
  obtain ⟨N, hn, hN⟩ := exists_minimal_le_of_wellFoundedLT
    (fun K : Subgroup A => K.Normal ∧ K ≠ ⊥) f.ker ⟨inferInstance,hb⟩
  have : N.Normal := hN.1.1
  have hcard : Nat.card (A ⧸ N) < Nat.card A := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN.1.2)
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  have hc : chief q.ker := by rw [show q.ker = N from QuotientGroup.ker_mk' _]; exact hN
  let g := QuotientGroup.lift N f hn
  have top := usable_at hi hne (A ⧸ N) (usable_image hs hq) g
    (QuotientGroup.lift_surjective_of_surjective N f hf hn)
  exact action_lift hq hc (hs A (MonoidHom.id A) Function.surjective_id _ hc) hi hne top
termination_by Nat.card A
decreasing_by exact hcard

theorem sizes_at [Group.IsNilpotent Q] (hi : Function.Injective pr) (hne : ∀ i, pr i ≠ 2)
    (A : Type) [Group A] [Finite A] [Group.IsSolvable A] (hs : factorSizes A)
    (f : A →* Q) (hf : Function.Surjective f) : GuideAt A (prependTwo pr) (f.ker : Set A) :=
  usable_at hi hne A (sized_factors hs) f hf

theorem abelian_series [Finite G] [Group.IsSolvable G]
    (hs : binaryCyclicFive G) (ha : awayFromFive G) : ActionSeries G :=
  usable_series G (abelian_factors hs ha)

end ChiefSizes

/- ## Link to the conditional reduction for all finite groups -/

section Residual

attribute [local instance] primeFive
variable {I : Type} {pr : I → ℕ} [Finite I] [∀ i, Fact (pr i).Prime]

/-- The faithful linear cases left after removing dimension eight and
the cases with abelian active odd subgroups in all odd characteristics. -/
def remainingLinear (pr : I → ℕ) : Prop :=
  ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
    ∀ (K : Type) [Group K] [Finite K] [Group.IsSolvable K]
      (V : Type) [AddCommGroup V] [Module (ZMod r) V] [Finite V]
      (χ : K →* V ≃ₗ[ZMod r] V),
      (r = 5 → Module.finrank (ZMod r) V ≠ 8) → ¬SylowAbelian.abelianActive K pr r →
      Function.Injective χ → irreducibleOn χ →
      (∀ D : Subgroup K, D.Normal → IsPGroup r D → D = ⊥) →
      (∃ i, pr i ≠ r ∧ contact K (pr i)) → flexible χ (prependTwo pr)

theorem complete_linear (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (h : remainingLinear pr) : LinearCases pr := by
  intro r _ hr K _ _ _ V _ _ _ χ hf hir hc hs
  by_cases hd : r = 5 ∧ Module.finrank (ZMod r) V = 8
  · obtain ⟨rfl,hd⟩ := hd
    exact solvable_eight hf hir hd hi hn
  by_cases ha : SylowAbelian.abelianActive K pr r
  · exact SylowWeights.abelian_all hir hf hr hi hn ha
  exact h r hr K V χ (fun h5 he => hd ⟨h5,he⟩) ha hf hir hc hs

theorem outside_diagonal {T : Type} [Group T] [IsSimpleGroup T] (odd : OddOrderTheorem)
    (ht : ¬ Group.IsSolvable T) (ht' : 60 < Nat.card T)
    (cell : ∀ p : ℕ, p.Prime → p ≠ 2 → OtherTests T p)
    (body : ∀ (ι : Type) [Finite ι] (pr : ι → ℕ), Function.Injective pr →
      (∀ j, (pr j).Prime) → (∀ j, pr j ≠ 2) →
      OtherLayers T pr ∧ remainingLinear pr) :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  apply faithful_diagonal odd ht ht' cell
  intro ι _ pr hi hp hn
  have : ∀ j, Fact (pr j).Prime := fun j => ⟨hp j⟩
  obtain ⟨htest,h⟩ := body ι pr hi hp hn
  exact ⟨htest,complete_linear hi hn h⟩

end Residual

end SylowAssembly

#print axioms SylowAssembly.module_centralizer
#print axioms SylowAssembly.eight_rank
#print axioms SylowAssembly.tested_action
#print axioms SylowAssembly.action_lift
#print axioms SylowAssembly.size_eight
#print axioms SylowAssembly.binary_action
#print axioms SylowAssembly.commutative_factor
#print axioms SylowAssembly.cyclic_factor
#print axioms SylowAssembly.away_image
#print axioms SylowAssembly.action_from_sylows
#print axioms SylowAssembly.series_guide
#print axioms SylowAssembly.action_joint
#print axioms SylowAssembly.action_translated
#print axioms SylowAssembly.action_diagonal
#print axioms SylowAssembly.sizes_image
#print axioms SylowAssembly.action_of_sizes
#print axioms SylowAssembly.usable_image
#print axioms SylowAssembly.sized_factors
#print axioms SylowAssembly.abelian_factors
#print axioms SylowAssembly.usable_series
#print axioms SylowAssembly.sizes_series
#print axioms SylowAssembly.sizes_guide
#print axioms SylowAssembly.usable_at
#print axioms SylowAssembly.sizes_at
#print axioms SylowAssembly.abelian_series
#print axioms SylowAssembly.complete_linear
#print axioms SylowAssembly.outside_diagonal
