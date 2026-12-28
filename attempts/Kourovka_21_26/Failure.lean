import Eight

/-!
# The first loss of an attainable normal Sylow intersection

At an odd prime in a finite solvable group this requires a Mersenne
prime, a binary chief factor with the divisibility in §30 and at least
the order in that section. At three the threshold is 5184.
-/

namespace SylowFailure

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd

/- ## A first loss of an attainable normal intersection -/

section LoseCore

variable {G Q : Type} [Group G] [Group Q] [Finite G] {f : G →* Q}
  {p : ℕ} [Fact p.Prime]

/-- If the kernel in D is central and the image is primary, then
the Sylow at the same prime is normal in D. -/
theorem central_map {D : Subgroup G} (hc : D ≤ centralizer (f.ker : Set G))
    (h : IsPGroup p (D.map f)) (P : Sylow p D) :
    P.toSubgroup.Normal := by
  let r := (f.comp D.subtype).codRestrict (D.map f) (fun g => ⟨_,g.property,rfl⟩)
  have hr : Function.Surjective r := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let W := P.mapSurjective hr
  have ht : W.toSubgroup = ⊤ :=
    (W.maximal_isPGroup.eq_of_ge (h.to_subgroup ⊤) le_top).symm
  constructor
  intro x hx g
  obtain ⟨u,hu,he⟩ : ∃ u ∈ P.toSubgroup, r u = r g := ht.ge (Subgroup.mem_top _)
  have hk : u.val⁻¹*g.val ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show f u.val = f g.val from congrArg Subtype.val he,
      inv_mul_cancel]
  have he' : Commute (u⁻¹*g) x := Subtype.ext (mem_centralizer_iff.mp (hc x.property) _ hk)
  have hh : g*x*g⁻¹ = u*x*u⁻¹ := by
    calc
      _ = u*((u⁻¹*g)*x)*g⁻¹ := by group
      _ = u*x*u⁻¹ := by rw [he'.eq]; group
  rw [hh]
  exact P.toSubgroup.mul_mem (P.toSubgroup.mul_mem hu hx) (P.toSubgroup.inv_mem hu)

theorem p_if_normal {P : Sylow p (active p G)} (hn : P.toSubgroup.Normal) :
    IsPGroup p (active p G) := by
  let D := active p G
  apply (P.isPGroup.map D.subtype).to_le
  apply active_of_primary
  intro x hx n he
  let a : D := ⟨x,hx⟩
  have h : IsPGroup p (zpowers a) := cyclic_powers (n:=n) (Subtype.ext he)
  obtain ⟨R,hR⟩ := h.exists_le_sylow
  let := P.unique_of_normal hn
  rw [Subsingleton.elim R P] at hR
  exact ⟨a,hR (mem_zpowers _),rfl⟩

theorem moves_kernel (hf : Function.Surjective f) (ha : IsPGroup p (active p Q))
    (hn : ¬IsPGroup p (active p G)) : ¬active p G ≤ centralizer (f.ker : Set G) := by
  intro hc
  let P : Sylow p (active p G) := default
  exact hn (p_if_normal (central_map hc (ha.to_le (map_active_le f hf)) P))

theorem binary_first (hf : Function.Surjective f) (hp : Odd p)
    (ha : IsPGroup p (active p Q)) (hn : ¬IsPGroup p (active p G))
    (hc : chief f.ker) [Group.IsSolvable f.ker] :
    elemSection 2 f.ker := by
  obtain ⟨r,hr,he⟩ := elementary_chief hc
  have : Fact r.Prime := ⟨hr⟩
  by_cases hb : r = 2
  · rwa [hb] at he
  by_cases h : p = r
  · subst r
    exact (hn ((ha.comap_of_ker_isPGroup f (element_group he)).to_le
      (Subgroup.map_le_iff_le_comap.mp (map_active_le f hf)))).elim
  exfalso
  apply moves_kernel hf ha hn
  apply normalClosure_le_normal
  rintro x ⟨P,R,M,hm,hx⟩
  exact mem_centralizer_iff.mpr fun z hz =>
    (odd_kernel hf he hp (hr.odd_of_ne_two hb) h P R hm x hx z hz).symm.eq

theorem first_quotient (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] (hn : ¬IsPGroup p (active p G)) :
    ∃ (Q : Type) (_ : Group Q) (u : G →* Q), Function.Surjective u ∧
      ¬IsPGroup p (active p Q) ∧ ∃ (A : Subgroup Q) (_ : A.Normal), chief A ∧
        IsPGroup p (active p (Q ⧸ A)) := by
  have : Nontrivial G := by
    by_contra! hs
    exact hn (by intro g; exact ⟨0,Subsingleton.elim _ _⟩)
  obtain ⟨N,-,hN⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) ⊤ ⟨inferInstance,top_ne_bot⟩
  have : N.Normal := hN.1.1
  by_cases hq : IsPGroup p (active p (G ⧸ N))
  · exact ⟨G,_,MonoidHom.id _,Function.surjective_id,hn,N,_,hN,hq⟩
  have hcard : Nat.card (G ⧸ N) < Nat.card G := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN.1.2)
  obtain ⟨H,hH,u,hu,hu',hs⟩ := first_quotient p (G ⧸ N) hq
  exact ⟨H,hH,u.comp (QuotientGroup.mk' N),hu.comp (QuotientGroup.mk'_surjective N),hu',hs⟩
termination_by Nat.card G
decreasing_by exact hcard

end LoseCore

/- ## Binary obstruction at the first failure -/

section FirstImage

variable {G Q : Type} [Group G] [Group Q] [Finite G] {f : G →* Q}
  {p : ℕ} [Fact p.Prime]

/-- Universal failure of a regular orbit. -/
def obstructs {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (χ : Linear (ZMod 2) Q V) (D : Subgroup Q) :=
  ¬ ∃ v : V, ∀ d ∈ D, χ d v = v → d = 1

omit [Finite G] in
theorem order_epimorphism (hf : Function.Surjective f) :
    Nat.card f.ker * Nat.card Q = Nat.card G := by
  have h := Subgroup.card_ker_mul_card_range f
  rwa [MonoidHom.range_eq_top.mpr hf,Subgroup.card_top] at h

theorem first_image (hf : Function.Surjective f) (hp : Odd p)
    (ha : IsPGroup p (active p Q)) (hn : ¬IsPGroup p (active p G))
    (hc : chief f.ker) (h : elemSection 2 f.ker) (F : KernelModule G 2 f.ker) :
    irreducibleOn F.ρ.range.subtype ∧
    ∃ D : Subgroup F.ρ.range, D.Normal ∧ IsPGroup p D ∧
      obstructs F.ρ.range.subtype D ∧ Nat.card F.V * Nat.card D ∣ Nat.card G := by
  have : Finite Q := Finite.of_surjective _ hf
  obtain ⟨π,hπ,hρ,hi⟩ := kernel_image F h hc hf
  let D := (active p Q).map π
  refine ⟨hi,D,Subgroup.Normal.map inferInstance _ hπ,ha.map _,?_,?_⟩
  · rintro ⟨v,hv⟩
    have hne : p ≠ 2 := by rintro rfl; exact absurd hp (by decide)
    apply moves_kernel hf ha hn
    apply normalClosure_le_normal
    rintro x ⟨P,R,M,hm,hx⟩
    suffices F.ρ x = 1 by
      refine mem_centralizer_iff.mpr fun z hz => ?_
      obtain ⟨u,hu⟩ := F.e.surjective ⟨z,hz⟩
      have hu' := (module_fixed F x u).mp (by rw [this]; rfl)
      rw [hu] at hu'
      exact hu'.symm.eq
    refine minimal_clear hf h F hne P R hm (C := fun s => F.ρ s = 1) ?_ x hx
    intro w
    refine ⟨v,fun s hs he => ?_⟩
    have hs' := hv (π (f s)) ⟨f s,hs.2,rfl⟩ (by
      change (π (f s)).val v = v
      rwa [hρ])
    have hk : F.ρ s = 1 := (hρ s).symm.trans (congrArg Subtype.val hs')
    exact ⟨by rw [hk]; rfl,hk⟩
  rw [← order_epimorphism hf,Nat.card_congr F.e]
  apply Nat.mul_dvd_mul_left
  apply D.card_subgroup_dvd_card.trans
  exact Dvd.intro_left _ (order_epimorphism hπ)

theorem solvable_image (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hp : Odd p) (hn : ¬IsPGroup p (active p G)) :
    ∃ (X : Type) (_ : Group X) (_ : Finite X) (V : Type) (_ : AddCommGroup V)
      (_ : Module (ZMod 2) V) (_ : Finite V) (χ : Linear (ZMod 2) X V) (D : Subgroup X),
        Function.Injective χ ∧ irreducibleOn χ ∧ D.Normal ∧ IsPGroup p D ∧
          obstructs χ D ∧ Nat.card V * Nat.card D ∣ Nat.card G := by
  obtain ⟨H,hH,u,hu,hn',A,hA,hc,ha⟩ := first_quotient p G hn
  have : Finite H := Finite.of_surjective _ hu
  have : Group.IsSolvable H := Group.isSolvable_of_surjective hu
  let q := QuotientGroup.mk' A
  have hq := QuotientGroup.mk'_surjective A
  have hq' : chief q.ker := by rwa [show q.ker = A from QuotientGroup.ker_mk' A]
  have he := binary_first hq hp ha hn' hq'
  obtain ⟨F⟩ := module_exists he
  obtain ⟨hi,D,hd,hd',ho,hsize⟩ := first_image hq hp ha hn' hq' he F
  exact ⟨F.ρ.range,_,Finite.of_surjective _ F.ρ.rangeRestrict_surjective,F.V,_,_,inferInstance,F.ρ.range.subtype,D,Subtype.val_injective,hi,hd,hd',ho,
    hsize.trans (Dvd.intro_left _ (order_epimorphism hu))⟩

end FirstImage

/- ## A first failure requires a Mersenne prime -/

section Mersenne

variable {p e : ℕ} [Fact p.Prime]

theorem odd_avoids_two (hp : Odd p) : ¬ p ∣ 2 := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h
  rw [he] at hp
  exact absurd hp (by decide)

theorem period_large (he : isPeriod p 2 e) : 2 ≤ e := by
  have hv := (he.2 e).mpr (dvd_refl e)
  by_contra! h
  rw [show e = 1 by have := he.1; omega] at hv
  exact (Fact.out : p.Prime).not_dvd_one hv

omit [Fact p.Prime] in
theorem mersenne_power (hp : Odd p) (he : 2 ≤ e) {b : ℕ} (h : 2^e - 1 = p^b) :
    2^e = p+1 := by
  have ht : 2^e = p^b + 1 := by
    have : 0 < 2^e := by positivity
    omega
  have hs : p^2 ≡ 1 [MOD 2*(p+1)] := by
    obtain ⟨u,hu⟩ := hp
    symm
    rw [Nat.modEq_iff_dvd' (by rw [hu]; exact Nat.one_le_pow _ _ (by omega))]
    refine ⟨u,?_⟩
    rw [hu,Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]
    ring
  have hb : Odd b := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨l,rfl⟩
    rw [← two_mul,pow_mul] at ht
    have h4 : 4 ∣ 2*(p+1) := by obtain ⟨u,hu⟩ := hp; omega
    have hz : 4 ∣ 2^e := pow_dvd_pow 2 he
    have h2 := ((hs.pow l).add_right 1).dvd_iff h4
    rw [← ht,one_pow] at h2
    exact absurd (h2.mp hz) (by decide)
  obtain ⟨b,hb⟩ := hb
  rw [hb,pow_succ,pow_mul] at ht
  have h2 := ((hs.pow b).mul_right p).add_right 1
  rw [← ht,one_pow,one_mul] at h2
  have hd : p+1 ∣ 2^e := (h2.dvd_iff (dvd_mul_left _ _)).mpr (dvd_refl _)
  obtain ⟨t,h1,h2'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rcases h1.eq_or_lt with rfl | hlt
  · exact h2'.symm
  have ht' : 2*(p+1) ∣ 2^e := by
    rw [h2',← pow_succ']
    exact pow_dvd_pow 2 hlt
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (show p+1 < 2*(p+1) by omega)
    ((h2.dvd_iff (dvd_refl _)).mp ht')).elim

theorem many_orbits (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e ≠ p+1) :
    twoBlocks p (ZMod 2) e := by
  classical
  have : NeZero e := ⟨he.1.ne'⟩
  let E := Piece (ZMod 2) e
  intro R
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  obtain ⟨y,hy,hxy⟩ : ∃ y : E, y ≠ 0 ∧ y ∉ orbit R.toSubgroup x := by
    by_contra! ht
    have hs : orbit R.toSubgroup x = ({0} : Set E)ᶜ := by
      ext y
      refine ⟨?_,ht y⟩
      rintro ⟨g,rfl⟩ hg
      exact hx (g.val.injective ((show g.val x = 0 from hg).trans (map_zero g.val).symm))
    obtain ⟨b,hb⟩ := R.isPGroup.card_orbit x
    change (orbit R.toSubgroup x).ncard = _ at hb
    rw [hs,Set.ncard_compl,Set.ncard_singleton,Nat.card_eq_fintype_card] at hb
    simp only [E,Piece,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hb
    exact hm (mersenne_power hp (period_large he) hb)
  refine ⟨fun b => if b then y else x,?_,?_⟩
  · rintro (_|_) <;> assumption
  intro g hg b d
  cases b <;> cases d <;> intro hh
  · rfl
  · exact (hxy ⟨⟨g,hg⟩,hh⟩).elim
  · change g y = x at hh
    exact (hxy ⟨⟨g⁻¹,inv_mem hg⟩,(congrArg g.symm hh.symm).trans
      (g.symm_apply_apply _)⟩).elim
  rfl

theorem only_mersenne {Q V : Type} [Group Q] [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] {χ : Linear (ZMod 2) Q V} {D : Subgroup Q}
    (hf : Function.Injective χ) (hp : Odd p) (hd : IsPGroup p D)
    (ho : obstructs χ D) (he : isPeriod p 2 e) : 2^e = p+1 := by
  by_contra hn
  have he' : isPeriod p (Fintype.card (ZMod 2)) e := by rwa [ZMod.card]
  have hq : ¬p ∣ Fintype.card (ZMod 2) := by rw [ZMod.card]; exact odd_avoids_two hp
  obtain ⟨v,hv⟩ := regular_from_labels hp hq he' (many_orbits hp he hn) hd (χ.comp D.subtype)
  exact ho ⟨v,fun d ht h => hf ((hv ⟨d,ht⟩ h).trans (map_one χ).symm)⟩

end Mersenne

/- ## Induction by singular commuting maps, without splitting fields -/

section SchurStep

variable {p : ℕ} [Fact p.Prime] {G k V : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [Finite V]

def scalarTest (ρ : Linear k G V) :=
  ∀ b : Module.End k V, respects ρ b → b ≠ 0 → Function.Injective b

theorem commuting_induction
    (P : ∀ (W : Type) [AddCommGroup W] [Module k W] [Finite W], Linear k G W → Prop)
    (simple : ∀ (W : Type) [AddCommGroup W] [Module k W] [Finite W] (ρ : Linear k G W),
      scalarTest ρ → P W ρ)
    (step : ∀ (W : Type) [AddCommGroup W] [Module k W] [Finite W] (ρ : Linear k G W)
      (b : Module.End k W), respects ρ b →
      ∀ (hU : ∀ g, ∀ v ∈ LinearMap.ker b, ρ g v ∈ LinearMap.ker b)
        (hR : ∀ g, ∀ v ∈ LinearMap.range b, ρ g v ∈ LinearMap.range b),
        P _ (motion ρ _ hU) → P _ (motion ρ _ hR) → P W ρ)
    (ρ : Linear k G V) : P V ρ := by
  classical
  generalize hsize : Nat.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases h : scalarTest ρ
    · exact simple V ρ h
    unfold scalarTest at h
    push Not at h
    obtain ⟨b,hm,hb,hi⟩ := h
    have hU : LinearMap.ker b ≠ ⊤ := by
      intro he
      apply hb
      exact LinearMap.ext fun v => LinearMap.mem_ker.mp (he.ge (Submodule.mem_top : v ∈ ⊤))
    have hR : LinearMap.range b ≠ ⊤ := fun he =>
      hi (Finite.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp he))
    apply step V ρ b hm
      (fun g v hv => LinearMap.mem_ker.mpr (by rw [hm,LinearMap.mem_ker.mp hv,map_zero]))
      (by rintro g _ ⟨u,rfl⟩; exact ⟨_,hm g u⟩)
    · exact ih _ ((smaller _ hU).trans_eq hsize) _ rfl
    exact ih _ ((smaller _ hR).trans_eq hsize) _ rfl

omit [Finite V] in
theorem central_operator (ρ : Linear k G V) {z : G} (hz : z ∈ center G) :
    respects ρ (ρ z).toLinearMap := by
  intro g v
  change (ρ z * ρ g) v = (ρ g * ρ z) v
  rw [← map_mul,← map_mul,mem_center_iff.mp hz g]

theorem abelian_vector (hG : IsPGroup p G) (ha : IsMulCommutative G)
    (hk : ¬p ∣ Nat.card k) (ρ : Linear k G V) : ∃ v, regular ρ v := by
  refine commuting_induction (fun _ _ _ _ π => ∃ v, regular π v) ?_ ?_ ρ
  · intro W _ _ _ π h
    rcases subsingleton_or_nontrivial W with hs|hs
    · exact ⟨0,fun _ _ _ => Subsingleton.elim _ _⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : W)
    refine ⟨x,fun g hg y => ?_⟩
    let b : Module.End k W := (π g).toLinearMap - 1
    have hm : respects π b := by
      intro u v
      change π g (π u v) - π u v = π u (π g v - v)
      rw [map_sub]
      exact congrArg (· - π u v) (central_operator π (mem_center_iff.mpr (fun t => mul_comm' t g)) u v)
    have hb : b = 0 := by
      by_contra hn
      exact hx (h b hm hn (by rw [map_zero]; exact sub_eq_zero.mpr hg))
    exact sub_eq_zero.mp (DFunLike.congr_fun hb y)
  intro W _ _ _ π b hm hU hR hk' hr
  apply regular_combine hk hG π hm
  · obtain ⟨x,hx⟩ := hk'
    exact ⟨x.val,x.property,fun g hg w hw =>
      congrArg Subtype.val (hx g (Subtype.ext hg) ⟨w,hw⟩)⟩
  obtain ⟨x,hx⟩ := hr
  exact ⟨x.val,x.property,fun g hg w hw =>
    congrArg Subtype.val (hx g (Subtype.ext hg) ⟨w,hw⟩)⟩

abbrev derivedCenter (G : Type) [Group G] : Subgroup G := center G ⊓ _root_.commutator G

theorem central_part [Finite G] (h : IsPGroup p G) (ha : ¬IsMulCommutative G) :
    derivedCenter G ≠ ⊥ := by
  let L := _root_.commutator G
  have hn : L ≠ ⊥ := fun e => ha ((commutator_eq_bot_iff _).mp e)
  have hd := ((h.to_subgroup L).card_eq_or_dvd).resolve_left (fun e =>
    hn (Subgroup.card_eq_one.mp e))
  let act : MulAction G L := {
    smul g x := ⟨g*x.val*g⁻¹,Subgroup.Normal.conj_mem _ x.property g⟩
    one_smul x := Subtype.ext (by change 1*x.val*1⁻¹ = _; simp)
    mul_smul g t x := Subtype.ext (by
      change (g*t)*x.val*(g*t)⁻¹ = g*(t*x.val*t⁻¹)*g⁻¹
      group) }
  have he : (1 : L) ∈ fixedPoints G L := fun g => Subtype.ext (by
    change g*1*g⁻¹ = (1 : G); simp)
  obtain ⟨x,hx,hx'⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point L hd he
  have hh : x.val ∈ center G := mem_center_iff.mpr fun g =>
    mul_inv_eq_iff_eq_mul.mp (show g*x.val*g⁻¹ = x.val from congrArg Subtype.val (hx g))
  intro e
  exact hx' (Subtype.ext (Subgroup.mem_bot.mp (e.le ⟨hh,x.property⟩)).symm)

def hasNoFixed (ρ : Linear k G V) :=
  ∀ v, (∀ g ∈ derivedCenter G, ρ g v = v) → v = 0

theorem normal_motion {r : ℕ} [Fact r.Prime] {X W : Type} [Group X] [AddCommGroup W]
    [Module (ZMod r) W] {χ : Linear (ZMod r) X W} {D : Subgroup X} [D.Normal] [Finite D]
    (hf : Function.Injective χ) (hi : irreducibleOn χ) (hd : IsPGroup p D)
    (ha : ¬IsMulCommutative D) : hasNoFixed (χ.comp D.subtype) := by
  intro v hv
  by_contra h
  apply central_part hd ha
  have hz := fixed_normal hi hf ((derivedCenter D).map D.subtype) (Ne.symm h)
    (by rintro ⟨_,d,hd,rfl⟩; exact hv _ hd)
  exact (Subgroup.map_injective D.subtype_injective) (hz.trans (Subgroup.map_bot D.subtype).symm)

theorem must_move {X W : Type} [Group X] [AddCommGroup W] [Module (ZMod 2) W]
    [Finite W] {χ : Linear (ZMod 2) X W} {D : Subgroup X} [D.Normal] [Finite D]
    (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hp : Odd p) (hd : IsPGroup p D) (ho : obstructs χ D) :
    hasNoFixed (χ.comp D.subtype) := by
  have ha : ¬ IsMulCommutative D := by
    intro h
    have ht : ¬p ∣ Nat.card (ZMod 2) := by rw [Nat.card_eq_fintype_card,ZMod.card]; exact odd_avoids_two hp
    obtain ⟨v,hv⟩ := abelian_vector hd h ht (χ.comp D.subtype)
    exact ho ⟨v,fun d h he => hf ((LinearEquiv.ext fun w => hv ⟨d,h⟩ he w).trans (map_one χ).symm)⟩
  exact normal_motion hf hi hd ha

end SchurStep

/- ## Divisibility of the dimension via a central commutator and determinant -/

section RankLoss

variable {p e : ℕ} [Fact p.Prime] {G : Type} [Group G]

theorem primary_order {L : Type} [Field L] {s : L} (hn : s ≠ 1) {m : ℕ}
    (hm : s^(p^m) = 1) : p ∣ orderOf s := by
  obtain ⟨b,-,hb⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (orderOf_dvd_iff_pow_eq_one.mpr hm)
  rw [hb]
  apply dvd_pow_self
  rintro rfl
  exact hn (orderOf_eq_one_iff.mp (by rwa [pow_zero] at hb))

omit [Fact p.Prime] in
theorem derived_determinant {L W : Type} [Field L] [AddCommGroup W] [Module L W]
    (ρ : Linear L G W) {g : G} (hg : g ∈ _root_.commutator G)
    {s : L} (hs : ∀ v, ρ g v = s • v) : s ^ Module.finrank L W = 1 := by
  have h := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker (LinearEquiv.det.comp ρ) hg)
  have he : ((LinearEquiv.det (ρ g)) : L) = 1 := congrArg Units.val h
  have hl : (ρ g).toLinearMap = s • (1 : Module.End L W) := LinearMap.ext hs
  rwa [LinearEquiv.coe_det,hl,LinearMap.det_smul,map_one,mul_one] at he

attribute [local instance] SylowOdd.finiteEnd

section GeneralRank

variable {r : ℕ} [Fact r.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod r) V] [Finite V]

theorem scalar_rank [Nontrivial V] (hG : IsPGroup p G) (he : isPeriod p r e)
    (ρ : Linear (ZMod r) G V) (hs : scalarTest ρ) (h : hasNoFixed ρ) :
    e*p ∣ Module.finrank (ZMod r) V := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have ht : ¬∀ g ∈ derivedCenter G, ρ g v = v := fun hm => hv (h v hm)
  push Not at ht
  obtain ⟨z,hz,hv'⟩ := ht
  let a := (ρ z).toLinearMap
  have hm : respects ρ a := central_operator ρ hz.1
  have hf : IsField (joined a) := joined_field (fun b hb => hs _ (joined_commutes hm b)
    (fun h1 => hb (Subtype.ext h1)))
  let := hf.toField
  let L := joined a
  let := Fintype.ofFinite (joined a)
  let s : L := ⟨a,Algebra.subset_adjoin (Set.mem_singleton a)⟩
  let ρ' : Linear L G V := {
    toFun g :=
      { toFun := ρ g
        invFun := (ρ g).symm
        left_inv := (ρ g).symm_apply_apply
        right_inv := (ρ g).apply_symm_apply
        map_add' := map_add (ρ g)
        map_smul' b u := (joined_commutes hm b g u).symm }
    map_one' := LinearEquiv.ext fun u =>
      (congrArg (fun c : V ≃ₗ[ZMod r] V => c u) (map_one ρ))
    map_mul' g t := LinearEquiv.ext fun u =>
      congrArg (fun c : V ≃ₗ[ZMod r] V => c u) (map_mul ρ g t) }
  have hz' (u : V) : ρ' z u = s • u := rfl
  have hn : s ≠ 1 := by
    intro ht
    apply hv'
    change ρ' z v = v
    rw [hz',ht,one_smul]
  have hn' : s ≠ 0 := by
    intro ht
    apply hv
    apply (ρ' z).injective
    rw [hz',ht,zero_smul,map_zero]
  obtain ⟨m,hm'⟩ := hG z
  have hy (i : ℕ) : ρ' (z^i) v = s^i • v := by
    induction i with
    | zero => rw [pow_zero,pow_zero,map_one,one_smul]; rfl
    | succ i ih =>
      rw [pow_succ',map_mul,mul_apply_eq_comp,ih,hz',pow_succ',mul_smul]
  have h1 : s^(p^m) = 1 := smul_left_injective L hv (by
    change s^(p^m) • v = (1 : L) • v
    rw [← hy,hm',map_one,one_smul]; rfl)
  have hs' := primary_order hn h1
  have hd := hs'.trans (orderOf_dvd_iff_pow_eq_one.mpr (derived_determinant ρ' hz.2 hz'))
  have hq := hs'.trans (orderOf_dvd_iff_pow_eq_one.mpr
    (FiniteField.pow_card_sub_one_eq_one s hn'))
  rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=ZMod r),
    Nat.card_eq_fintype_card,ZMod.card] at hq
  rw [← Module.finrank_mul_finrank (ZMod r) L V]
  exact Nat.mul_dvd_mul ((he.2 _).mp hq) hd

theorem moving_rank (hG : IsPGroup p G) (he : isPeriod p r e)
    (ρ : Linear (ZMod r) G V) (h : hasNoFixed ρ) :
    e*p ∣ Module.finrank (ZMod r) V := by
  revert h
  refine commuting_induction (k:=ZMod r) (G:=G)
    (fun W _ _ _ π => hasNoFixed π → e*p ∣ Module.finrank (ZMod r) W) ?_ ?_ ρ
  · intro W _ _ _ π hs hπ
    rcases subsingleton_or_nontrivial W with h0|h0
    · rw [Module.finrank_zero_of_subsingleton]; exact dvd_zero _
    exact scalar_rank hG he π hs hπ
  intro W _ _ _ π b _ hu hr iu ir hπ
  have hg (U : Submodule (ZMod r) W) (hm : ∀ g, ∀ v ∈ U, π g v ∈ U) :
      hasNoFixed (motion π U hm) := fun v hv => Subtype.ext (hπ v.val (fun g hg =>
        congrArg Subtype.val (hv g hg)))
  rw [← b.finrank_range_add_finrank_ker]
  exact dvd_add (ir (hg _ hr)) (iu (hg _ hu))

/-- In a faithful irreducible representation a nonabelian normal
p-subgroup forces the product of the order of r modulo p and p
to divide the dimension. -/
theorem normal_rank {χ : Linear (ZMod r) G V} {D : Subgroup G}
    [D.Normal] [Finite D] (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : IsPGroup p D) (ha : ¬IsMulCommutative D) (he : isPeriod p r e) :
    e*p ∣ Module.finrank (ZMod r) V :=
  moving_rank hd he _ (normal_motion hf hi hd ha)

end GeneralRank

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

theorem obstruction_rank {X : Type} [Group X] {χ : Linear (ZMod 2) X V} {D : Subgroup X}
    [D.Normal] [Finite D] (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hp : Odd p) (hd : IsPGroup p D) (ho : obstructs χ D) (he : isPeriod p 2 e) :
    e*p ∣ Module.finrank (ZMod 2) V :=
  moving_rank hd he _ (must_move hf hi hp hd ho)

end RankLoss

/- ## The smallest possible number of blocks -/

section TightBlocks

variable {p e : ℕ} [Fact p.Prime]
attribute [local instance] SylowOdd.finiteTransform

abbrev bin (e : ℕ) := Piece (ZMod 2) e
abbrev circle (p : ℕ) := Equiv.Perm (Fin p)
abbrev autom (W : Type) [AddCommGroup W] [Module (ZMod 2) W] := W ≃ₗ[ZMod 2] W

theorem once_sylow {G : Type} [Group G] [Finite G] (P : Sylow p G)
    (h : multiplicity p (Nat.card G) = 1) : Nat.card P = p := by
  obtain ⟨n,hn⟩ := P.isPGroup.exists_card_eq
  have he := at_sylow P
  rw [hn,Nat.multiplicity_pow,Nat.multiplicity_self (Fact.out : p.Prime).one_lt,mul_one,h] at he
  rw [hn,he,pow_one]

theorem block_card (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (R : Sylow p (autom (bin e))) : Nat.card R = p := by
  have hdim : Module.finrank (ZMod 2) (bin e) = e := by
    rw [Module.finrank_pi,Fintype.card_fin]
  apply once_sylow
  rw [linear_card (ZMod 2) (bin e) hdim,ZMod.card,
    first_block hp (by decide : 1 < 2) (odd_avoids_two hp) he,hm,Nat.add_sub_cancel,
    Nat.multiplicity_self (Fact.out : p.Prime).one_lt]

theorem circle_eq (p : ℕ) [Fact p.Prime] : Nat.card (circle p) = p*(p-1).factorial := by
  rw [Nat.card_perm,Nat.card_fin]
  have h := Nat.factorial_succ (p-1)
  rwa [Nat.sub_add_cancel (Fact.out : p.Prime).pos] at h

theorem circle_prime (Y : Sylow p (circle p)) : Nat.card Y = p := by
  have h := (Fact.out : p.Prime)
  apply once_sylow
  rw [circle_eq,Nat.multiplicity_mul h.ne_zero (Nat.factorial_pos _).ne',
    Nat.multiplicity_self h.one_lt,multiplicity_eq_zero_of_not_dvd (mt h.dvd_factorial.mp
      (Nat.not_le.mpr (Nat.sub_lt h.pos (by decide : 0 < 1)))),add_zero]

theorem circle_free (Y : Sylow p (circle p)) (i : Fin p) {σ : circle p} (hσ : σ ∈ Y.toSubgroup)
    (he : σ i = i) : σ = 1 := by
  let H := stabilizer (circle p) i
  have h := (Fact.out : p.Prime)
  have hc : Nat.card H = (p-1).factorial := by
    have hk := H.index_mul_card
    rw [show H.index = Nat.card (Fin p) from index_stabilizer_of_transitive _ _,Nat.card_fin,
      circle_eq] at hk
    exact Nat.eq_of_mul_eq_mul_left h.pos hk
  have ht : ¬p ∣ Nat.card H := by
    rw [hc,h.dvd_factorial]
    exact Nat.not_le.mpr (Nat.sub_lt h.pos (by decide))
  have hn := (Y.isPGroup.to_inf_left (K:=H)).card_eq_or_dvd.resolve_right
    (fun hd => ht (hd.trans (Subgroup.card_dvd_of_le inf_le_right)))
  exact (eq_bot_iff_forall _).mp (Subgroup.card_eq_one.mp hn) σ ⟨hσ,he⟩

theorem block_free (hp : Odd p) (he : isPeriod p 2 e)
    (R : Sylow p (autom (bin e))) {g : autom (bin e)} {v : bin e} (hv : v ≠ 0)
    (hg : g ∈ R.toSubgroup) (hh : g v = v) : g = 1 :=
  free_block hp (by rw [ZMod.card]; exact odd_avoids_two hp)
    (by rw [Module.finrank_pi,Fintype.card_fin,ZMod.card]; exact he) R hv hg hh

abbrev space (e p : ℕ) := Fin p → bin e

def put (i : Fin p) : autom (bin e) →* autom (space e p) where
  toFun u := byBlocks 1 (fun j => if j = i then u else 1)
  map_one' := by
    apply LinearEquiv.ext
    intro w
    funext j
    change (if j = i then (1 : autom (bin e)) else 1) (w j) = w j
    rw [ite_self]
    rfl
  map_mul' u v := by
    apply LinearEquiv.ext
    intro w
    funext j
    change (if j = i then u*v else 1) (w j) =
      (if j = i then u else 1) ((if j = i then v else 1) (w j))
    split <;> rfl

/-- A nonidentity element fixing a word with exactly one zero must be
a multiplier supported at that coordinate. -/
theorem deleted_word (hp : Odd p) (he : isPeriod p 2 e)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) {i : Fin p}
    {v : space e p} (hv : ∀ j, v j = 0 ↔ j = i) {u : autom (space e p)}
    (hu : u ∈ planeGroup Y.toSubgroup R.toSubgroup) (hf : u v = v) :
    ∃ g ∈ R.toSubgroup, u = put i g := by
  obtain ⟨σ,hσ,g,hg,rfl⟩ := hu
  have ht (j : Fin p) : g j (v (σ.symm j)) = v j := congrFun hf j
  have hh := ht (σ i)
  rw [σ.symm_apply_apply,(hv i).mpr rfl,map_zero] at hh
  have := circle_free Y i hσ ((hv _).mp hh.symm)
  subst σ
  refine ⟨g i,hg i,?_⟩
  have ht' : g = fun j => if j = i then g i else 1 := by
    funext j
    by_cases heq : j = i
    · rw [heq,ite_eq_left rfl]
    rw [ite_eq_right heq]
    exact block_free hp he R (mt (hv j).mp heq) (hg j) (ht j)
  exact congrArg (byBlocks 1) ht'

theorem each_coordinate (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) {D : Subgroup (autom (space e p))}
    (hd : D ≤ planeGroup Y.toSubgroup R.toSubgroup)
    (hn : ∀ v : space e p, ∃ d ∈ D, d v = v ∧ d ≠ 1) (i : Fin p) :
    R.toSubgroup ≤ D.comap (put i) := by
  have : NeZero e := ⟨he.1.ne'⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : bin e)
  let v : space e p := fun j => if j = i then 0 else x
  obtain ⟨d,hh,hf,hd'⟩ := hn v
  obtain ⟨g,hg,hg'⟩ := deleted_word hp he Y R (i:=i) (fun j => by simp [v,hx]) (hd hh) hf
  let L := R.toSubgroup ⊓ D.comap (put i)
  have hl : L ≠ ⊥ := by
    intro e'
    have ht : g ∈ L := ⟨hg,show put i g ∈ D from hg' ▸ hh⟩
    exact hd' (by rw [hg',Subgroup.mem_bot.mp (e'.le ht),map_one])
  have hc : p ∣ Nat.card L := R.isPGroup.to_inf_left.card_eq_or_dvd.resolve_left
    (fun h => hl (Subgroup.card_eq_one.mp h))
  have hh' : L = R.toSubgroup := Subgroup.eq_of_le_of_card_ge inf_le_left
    (by rw [block_card hp he hm R]; exact Nat.le_of_dvd Nat.card_pos hc)
  exact hh'.ge.trans inf_le_right

omit [Fact p.Prime] in
theorem generate_base {R : Subgroup (autom (bin e))} {D : Subgroup (autom (space e p))}
    (hk : ∀ i : Fin p, R ≤ D.comap (put i)) :
    planeGroup (⊥ : Subgroup (circle p)) R ≤ D := by
  rintro _ ⟨σ,hσ,g,hg,rfl⟩
  have := Subgroup.mem_bot.mp hσ
  subst σ
  have hs (s : Finset (Fin p)) :
      byBlocks 1 (fun j => if j ∈ s then g j else 1) ∈ D := by
    induction s using Finset.induction_on with
    | empty =>
      convert D.one_mem using 1
      apply LinearEquiv.ext
      intro x
      funext j
      change (if j ∈ (∅ : Finset (Fin p)) then g j else 1) (x j) = x j
      simp
    | insert i s hi ih =>
      have hh : put i (g i) ∈ D := hk i (hg i)
      convert D.mul_mem hh ih using 1
      apply LinearEquiv.ext
      intro x
      funext j
      change (if j ∈ insert i s then g j else 1) (x j) =
        (if j = i then g i else 1) ((if j ∈ s then g j else 1) (x j))
      by_cases he : j = i
      · subst j; simp [hi]
      simp [he]
  simpa only [Finset.mem_univ,ite_true] using hs Finset.univ

theorem full_monomial (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) {D : Subgroup (autom (space e p))}
    (hd : D ≤ planeGroup Y.toSubgroup R.toSubgroup) (hD : IsPGroup p D)
    (hn : ∀ v : space e p, ∃ d ∈ D, d v = v ∧ d ≠ 1) :
    D = planeGroup Y.toSubgroup R.toSubgroup := by
  have : NeZero e := ⟨he.1.ne'⟩
  have hbase := generate_base (each_coordinate hp he hm Y R hd hn)
  have hlt : planeGroup (⊥ : Subgroup (circle p)) R.toSubgroup < D := by
    refine hbase.lt_of_not_ge ?_
    intro ht
    obtain ⟨x,hx⟩ := exists_ne (0 : bin e)
    obtain ⟨u,hu,hv,hw⟩ := hn (fun _ => x)
    obtain ⟨σ,hσ,g,hg,rfl⟩ := ht hu
    rw [Subgroup.mem_bot] at hσ
    subst σ
    apply hw
    apply LinearEquiv.ext
    intro v
    funext i
    change g i (v i) = v i
    rw [block_free hp he R hx (hg i) (congrFun hv i)]
    rfl
  have hc := Subgroup.card_lt_of_lt hlt
  rw [plane_card,Subgroup.card_bot,one_mul,Nat.card_fin,block_card hp he hm R] at hc
  apply Subgroup.eq_of_le_of_card_ge hd
  obtain ⟨m,hsize⟩ := hD.exists_card_eq
  rw [plane_card,Nat.card_fin,circle_prime Y,block_card hp he hm R,← pow_succ',hsize]
  rw [hsize] at hc
  have h := (Fact.out : p.Prime).one_lt
  exact Nat.pow_le_pow_right h.le ((Nat.pow_lt_pow_iff_right h).mp hc)

end TightBlocks

/- ## The order threshold at every odd prime -/

section LossSize

variable {p e : ℕ} [Fact p.Prime] {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
attribute [local instance] SylowOdd.finiteTransform

theorem exact_range (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (hG : IsPGroup p G) (hd : Module.finrank (ZMod 2) V = e*p)
    (ρ : Linear (ZMod 2) G V) (hf : Function.Injective ρ)
    (hn : ∀ v, ∃ g : G, ρ g v = v ∧ g ≠ 1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) :
    ∃ a : V ≃ₗ[ZMod 2] space e p,
      ((coordinateChange a).toMonoidHom.comp ρ).range = planeGroup Y.toSubgroup R.toSubgroup := by
  let b : V ≃ₗ[ZMod 2] space e p := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd,Module.finrank_pi_fintype]
    simp [bin,Piece,mul_comm])
  let r := (coordinateChange b).toMonoidHom.comp ρ
  have hh := piece_index (k:=ZMod 2) hp (by rw [ZMod.card]; exact odd_avoids_two hp)
    (by rwa [ZMod.card]) Y R
  obtain ⟨t,ht⟩ := group_inside hG r _ hh
  let a := b.trans t.symm
  let s := (coordinateChange a).toMonoidHom.comp ρ
  refine ⟨a,full_monomial hp he hm Y R ?_ (hG.of_surjective _ s.rangeRestrict_surjective) ?_⟩
  · rintro _ ⟨g,rfl⟩
    exact ht g
  intro v
  obtain ⟨g,hg,hg'⟩ := hn (a.symm v)
  refine ⟨s g,⟨g,rfl⟩,?_,fun h => hg' ((coordinateChange a).injective.comp hf
    (h.trans (map_one s).symm))⟩
  change a (ρ g (a.symm v)) = v
  rw [hg,a.apply_symm_apply]

theorem exact_card (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (hG : IsPGroup p G) (hd : Module.finrank (ZMod 2) V = e*p)
    (ρ : Linear (ZMod 2) G V) (hf : Function.Injective ρ)
    (hn : ∀ v, ∃ g : G, ρ g v = v ∧ g ≠ 1) : Nat.card G = p^(p+1) := by
  have : NeZero e := ⟨he.1.ne'⟩
  let R : Sylow p (autom (bin e)) := default
  let Y : Sylow p (circle p) := default
  obtain ⟨a,ha⟩ := exact_range hp he hm hG hd ρ hf hn Y R
  let s := (coordinateChange a).toMonoidHom.comp ρ
  have hs : Function.Injective s := (coordinateChange a).injective.comp hf
  rw [← Subgroup.card_top (G:=G),← Subgroup.card_map_of_injective hs,Subgroup.map_top,
    show s.range = _ from ha,plane_card,Nat.card_fin,block_card hp he hm R,circle_prime Y,pow_succ']

/-- The lower bound in §30. -/
def threshold (e p : ℕ) := 2^(e*p) * p^(p+1)

omit [Fact p.Prime] in
theorem large_rank {d D : ℕ} (hm : 2^e = p+1) (hd : 2*(e*p) ≤ d)
    (h : p ≤ D) : threshold e p ≤ 2^d * D := by
  have he : p^p ≤ 2^(e*p) := by
    rw [pow_mul,hm]
    exact Nat.pow_le_pow_left (Nat.le_succ p) p
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [two_mul,pow_add] at ht
  rw [threshold,pow_succ,← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ he).trans ht) h

theorem loss_size {χ : Linear (ZMod 2) G V} {D : Subgroup G}
    [D.Normal] [Finite D] (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hp : Odd p) (hd : IsPGroup p D) (ho : obstructs χ D) (he : isPeriod p 2 e) :
    2^e = p+1 ∧ e*p ∣ Module.finrank (ZMod 2) V ∧ threshold e p ≤ Nat.card V * Nat.card D := by
  have hm := only_mersenne hf hp hd ho he
  have hr := obstruction_rank hf hi hp hd ho he
  refine ⟨hm,hr,?_⟩
  have hn : ∀ v, ∃ d : D, χ d.val v = v ∧ d ≠ 1 := by
    intro v
    by_contra! ht
    exact ho ⟨v,fun d h he => congrArg Subtype.val (ht ⟨d,h⟩ he)⟩
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_eq_fintype_card,ZMod.card]
  have : Nontrivial V := hi.1
  by_cases hx : Module.finrank (ZMod 2) V = e*p
  · rw [exact_card hp he hm hd hx (χ.comp D.subtype) (hf.comp D.subtype_injective) hn,hx]
    exact le_rfl
  apply large_rank hm
  · have hz := Module.finrank_pos (R:=ZMod 2) (M:=V)
    obtain ⟨b,hb⟩ := hr
    have hb0 : b ≠ 0 := fun h => hz.ne' (by rw [hb,h,mul_zero])
    have hb1 : b ≠ 1 := fun h => hx (by rw [hb,h,mul_one])
    rw [hb,mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hz := (hd.card_eq_or_dvd).resolve_left (fun h => by
    obtain ⟨x,-,hx⟩ := hn 0
    exact hx (Subtype.ext ((eq_bot_iff_forall _).mp (Subgroup.card_eq_one.mp h) x.val x.property)))
  exact Nat.le_of_dvd Nat.card_pos hz

theorem first_loss [Finite G] {Q : Type} [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) (hp : Odd p)
    (ha : IsPGroup p (active p Q)) (hn : ¬IsPGroup p (active p G))
    (hc : chief f.ker) [Group.IsSolvable f.ker] (he : isPeriod p 2 e) :
    2^e = p+1 ∧ elemSection 2 f.ker ∧
      (∃ b : ℕ, 0 < b ∧ Nat.card f.ker = 2^(e*p*b)) ∧ threshold e p ≤ Nat.card G := by
  have hb := binary_first hf hp ha hn hc
  obtain ⟨F⟩ := module_exists hb
  obtain ⟨hi,D,hD,hd,ho,hs⟩ := first_image hf hp ha hn hc hb F
  have : Finite F.ρ.range := Finite.of_surjective _ F.ρ.rangeRestrict_surjective
  obtain ⟨hm,hr,hs'⟩ := loss_size F.ρ.range.subtype_injective hi hp hd ho he
  obtain ⟨b,hb'⟩ := hr
  refine ⟨hm,hb,⟨b,?_,?_⟩,hs'.trans (Nat.le_of_dvd Nat.card_pos hs)⟩
  · have : Nontrivial F.V := hi.1
    exact Nat.pos_of_ne_zero (fun h => (Module.finrank_pos (R:=ZMod 2) (M:=F.V)).ne'
      (by rw [hb',h,mul_zero]))
  rw [← Nat.card_congr F.e,Module.natCard_eq_pow_finrank (K:=ZMod 2),
    Nat.card_eq_fintype_card,ZMod.card,hb']

theorem sharp_order (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hp : Odd p) (hn : ¬∃ P R : Sylow p G, (hit P R 1).Normal) (he : isPeriod p 2 e) :
    2^e = p+1 ∧ threshold e p ≤ Nat.card G := by
  obtain ⟨X,hX,hXF,W,hW,hWM,hWF,χ,D,hf,hi,hD,hd,ho,hs⟩ :=
    solvable_image G hp (mt core_iff.mp hn)
  obtain ⟨hm,-,hl⟩ := loss_size hf hi hp hd ho he
  exact ⟨hm,hl.trans (Nat.le_of_dvd Nat.card_pos hs)⟩

theorem below_limit (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hp : Odd p) (hl : ∀ e : ℕ, 2^e = p+1 → Nat.card G < threshold e p) :
    IsPGroup p (active p G) := by
  apply core_iff.mpr
  by_contra hn
  obtain ⟨e,he⟩ := exists_period (by decide : 1 < 2) (odd_avoids_two hp)
  obtain ⟨hm,hsize⟩ := sharp_order G hp hn he
  exact (hl e hm).not_ge hsize

theorem three_core (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (h : Nat.card G < 5184) : ∃ P R : Sylow 3 G, (hit P R 1).Normal := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine core_iff.mp (below_limit G (by decide) ?_)
  intro e he
  have he' : e = 2 := Nat.pow_right_injective (by decide : 1 < 2) he
  rw [he']
  exact h

end LossSize

end SylowFailure

#print axioms SylowFailure.central_map
#print axioms SylowFailure.p_if_normal
#print axioms SylowFailure.moves_kernel
#print axioms SylowFailure.binary_first
#print axioms SylowFailure.first_quotient
#print axioms SylowFailure.order_epimorphism
#print axioms SylowFailure.first_image
#print axioms SylowFailure.solvable_image
#print axioms SylowFailure.odd_avoids_two
#print axioms SylowFailure.period_large
#print axioms SylowFailure.mersenne_power
#print axioms SylowFailure.many_orbits
#print axioms SylowFailure.only_mersenne
#print axioms SylowFailure.commuting_induction
#print axioms SylowFailure.central_operator
#print axioms SylowFailure.abelian_vector
#print axioms SylowFailure.central_part
#print axioms SylowFailure.normal_motion
#print axioms SylowFailure.must_move
#print axioms SylowFailure.primary_order
#print axioms SylowFailure.derived_determinant
#print axioms SylowFailure.scalar_rank
#print axioms SylowFailure.moving_rank
#print axioms SylowFailure.normal_rank
#print axioms SylowFailure.obstruction_rank
#print axioms SylowFailure.once_sylow
#print axioms SylowFailure.block_card
#print axioms SylowFailure.circle_eq
#print axioms SylowFailure.circle_prime
#print axioms SylowFailure.circle_free
#print axioms SylowFailure.block_free
#print axioms SylowFailure.deleted_word
#print axioms SylowFailure.each_coordinate
#print axioms SylowFailure.generate_base
#print axioms SylowFailure.full_monomial
#print axioms SylowFailure.exact_range
#print axioms SylowFailure.exact_card
#print axioms SylowFailure.large_rank
#print axioms SylowFailure.loss_size
#print axioms SylowFailure.first_loss
#print axioms SylowFailure.sharp_order
#print axioms SylowFailure.below_limit
#print axioms SylowFailure.three_core
