import Core

/-!
# The core case in degree eight over the field of five elements

This file verifies the mixed test unconditionally when some 3-intersection
is normal, without using solvability or an order bound.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## A small orbit forces normal p-subgroups to be elementary abelian -/

section SmallOrbit

variable {G Z : Type} [Group G] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem small_orbit (G : Type) [Group G] [MulAction G Z] [Finite Z] {m : ℕ}
    (h : ¬m ∣ Nat.card Z) : ∃ z : Z, ¬ m ∣ (stabilizer G z).index := by
  classical
  let := Fintype.ofFinite Z
  by_contra! ht
  apply h
  rw [Nat.card_eq_fintype_card,Fintype.card_congr
    (Equiv.sigmaFiberEquiv (@Quotient.mk'' _ (orbitRel G Z))).symm,Fintype.card_sigma]
  apply Finset.dvd_sum
  intro y _
  induction y using Quotient.inductionOn' with
  | h z =>
    have hs : Fintype.card {w // (Quotient.mk'' w : Quotient (orbitRel G Z)) = Quotient.mk'' z}
        = Fintype.card (orbit G z) := by
      simp only [Quotient.eq'']
      congr
    rw [hs,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,← index_stabilizer]
    exact ht z

theorem small_index [Finite G] (hp : IsPGroup p G) (D : Subgroup G)
    (h : ¬p^2 ∣ D.index) (x y : G) :
    x^p ∈ D ∧ (x*y)⁻¹ * (y*x) ∈ D := by
  obtain ⟨n,hn⟩ := hp.index D
  have h2 : n < 2 := by
    by_contra! ht
    exact h (hn.symm ▸ Nat.pow_dvd_pow p ht)
  interval_cases n
  · rw [pow_zero] at hn
    rw [index_eq_one.mp hn]
    exact ⟨mem_top _,mem_top _⟩
  rw [pow_one] at hn
  have hprime : p.Prime := Fact.out
  have : D.Normal := by
    apply normal_of_index_eq_minFac_card
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
    have hk' : k ≠ 0 := by
      intro e
      have ht := D.index_dvd_card
      rw [hn,hk,e,pow_zero] at ht
      exact hprime.ne_one (Nat.eq_one_of_dvd_one ht)
    rw [hn,hk,hprime.pow_minFac hk']
  let f := QuotientGroup.mk' D
  have hc : Nat.card (G ⧸ D) = p := D.index_eq_card.symm.trans hn
  have : IsMulCommutative (G ⧸ D) := (isCyclic_of_prime_card hc).isMulCommutative
  have hd (a : G) : a ∈ D ↔ f a = 1 := (QuotientGroup.eq_one_iff _).symm
  rw [hd,hd,map_pow,map_mul,map_inv,map_mul,map_mul]
  exact ⟨by rw [← hc]; exact pow_card_eq_one', inv_mul_eq_one.mpr
    (isMulCommutative_iff.mp this _ _)⟩

variable {V : Type} [Finite G] {r : ℕ} [Fact r.Prime] [AddCommGroup V]
  [Module (ZMod r) V] [Finite V] {χ : G →* V ≃ₗ[ZMod r] V} {T : Subgroup G} [T.Normal]

/-- No regularity of the representation restricted to the normal subgroup
is assumed. A small orbit is enough. -/
theorem little_primary (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hp : IsPGroup p T) (h : ¬p^2 ∣ Nat.card V - 1) : elemSection p T := by
  let := MulAction.compHom V χ
  let W : SubMulAction T V := {
    carrier := {x | x ≠ 0}
    smul_mem' := by
      intro t v hv he
      exact hv ((χ t.val).injective (he.trans (map_zero _).symm)) }
  have hc : Nat.card W = Nat.card V - 1 := by
    change Nat.card (↑(({0} : Set V)ᶜ)) = _
    rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton]
  obtain ⟨v,hv⟩ := small_orbit (Z:=W) T (by rw [hc]; exact h : ¬p^2 ∣ Nat.card W)
  let D := stabilizer T v
  let U := stabilizer G v.val
  have hz : U.normalCore = ⊥ := fixed_normal hi hf U.normalCore
    (show 0 ≠ v.val from Ne.symm v.property) (fun a => U.normalCore_le a.property)
  have ha (t : T) (ht : t ∈ D) : t.val ∈ U := congrArg Subtype.val (show t • v = v from ht)
  have hall (g : G) (hg : ∀ k, k*g*k⁻¹ ∈ U) : g = 1 := mem_bot.mp (hz.le hg)
  constructor
  · intro a ha' b hb'
    have he : (a*b)⁻¹*(b*a) = 1 := by
      apply hall
      intro k
      have ht := ha _ (small_index hp D hv
        (⟨_,Subgroup.Normal.conj_mem _ ha' k⟩ : T)
        (⟨_,Subgroup.Normal.conj_mem _ hb' k⟩ : T)).2
      change ((k*a*k⁻¹)*(k*b*k⁻¹))⁻¹*((k*b*k⁻¹)*(k*a*k⁻¹)) ∈ U at ht
      convert ht using 1
      group
    exact inv_mul_eq_one.mp he
  intro a ha'
  apply hall
  intro k
  rw [← conj_pow]
  exact ha _ (small_index hp D hv (⟨_,Subgroup.Normal.conj_mem _ ha' k⟩ : T) 1).1

end SmallOrbit

/- ## Choosing the two-intersection via two vectors on a normal elementary abelian subgroup -/

section Favorable

variable {G : Type} [Group G] {T S L : Subgroup G} {p : ℕ}

def favorable (T : Subgroup G) : Prop :=
  ∀ P R : Sylow 2 G, ∃ z, Minimal (· ∈ Set.range (hit P R)) (hit P R z) ∧
    detectsAt T (hit P R z)

theorem detects_image [T.Normal] (hd : detectsAt T L) (g : G) :
    detectsAt T (conjSub g L) := by
  obtain ⟨y,hy,he⟩ := hd
  refine ⟨_,Subgroup.Normal.conj_mem y hy g,?_⟩
  intro b hb hc a ha
  have he' : Commute (g⁻¹*b*g) y := by
    have h := hc.map (MulAut.conj g⁻¹).toMonoidHom
    change Commute (g⁻¹*b*(g⁻¹)⁻¹) (g⁻¹*(g*y*g⁻¹)*(g⁻¹)⁻¹) at h
    rwa [inv_inv,show g⁻¹*(g*y*g⁻¹)*g = y by group] at h
  have ha' : g⁻¹*a*g ∈ T := by simpa only [inv_inv] using Subgroup.Normal.conj_mem _ ha g⁻¹
  have h := (he _ (mem_conjSub.mp hb) he' _ ha').map (MulAut.conj g).toMonoidHom
  change Commute (g*(g⁻¹*b*g)*g⁻¹) (g*(g⁻¹*a*g)*g⁻¹) at h
  rwa [show g*(g⁻¹*b*g)*g⁻¹ = b by group,show g*(g⁻¹*a*g)*g⁻¹ = a by group] at h

variable [Fact p.Prime] [T.Normal]

theorem split_hit (hp : p ≠ 2) (ht : IsPGroup p T) (P : Sylow 2 G)
    {z : G} (hz : z ∈ T) {x : G} (hx : x ∈ hit P P z) : Commute x z := by
  have hi : z⁻¹*x*z ∈ P.toSubgroup := (mem_conjSub (C:=P.toSubgroup)).mp hx.2
  have hh : (z⁻¹*x*z)*x⁻¹ = 1 := by
    apply Subgroup.disjoint_def.mp (IsPGroup.disjoint_of_ne p 2 hp _ _ ht P.isPGroup)
    · rw [mul_assoc,mul_assoc,← mul_assoc x z x⁻¹]
      exact T.mul_mem (T.inv_mem hz) (Subgroup.Normal.conj_mem _ hz _)
    exact P.toSubgroup.mul_mem hi (P.toSubgroup.inv_mem hx.1)
  have he := mul_inv_eq_one.mp hh
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at he
  exact he

theorem elementary_favorable [Finite G] (hp : p ≠ 2) (ht : elemSection p T) :
    favorable T := by
  intro P R
  obtain ⟨F⟩ := module_exists ht
  have h2 : ¬2 ∣ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h).symm
  let ρ := F.ρ.comp P.toSubgroup.subtype
  obtain ⟨z,y,hy⟩ := SylowPower.linear_pair h2 P.isPGroup ρ
  obtain ⟨g,hg⟩ := exists_smul_eq G R P
  let b := (F.e z).val
  have hi : hit P R (b*g) = hit P P b := by rw [hit,hit,mul_smul,hg]
  obtain ⟨M,hl,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (hit P R)) (hit P R (b*g)) ⟨_,rfl⟩
  obtain ⟨d,rfl⟩ := hm.1
  rw [hi] at hl
  refine ⟨d,hm,_,(F.e y).property,?_⟩
  intro a ha hya w hw
  have hz := split_hit hp (element_group ht) P (F.e z).property (hl ha)
  have he : F.ρ a = 1 := hy ⟨a,(hl ha).1⟩ ((module_fixed F a z).mpr hz)
    ((module_fixed F a y).mpr hya)
  obtain ⟨u,hu⟩ := F.e.surjective (⟨w,hw⟩ : T)
  rw [← show (F.e u).val = w from congrArg Subtype.val hu,← module_fixed,he]
  rfl

omit [T.Normal] in
theorem favorable_join [Finite G] [S.Normal] (h : favorable T)
    (hs : linePrime p) (hS : IsPGroup p S) : favorable (T ⊔ S) := by
  intro P R
  obtain ⟨z,hm,y,hy,he⟩ := h P R
  refine ⟨z,hm,y,(show T ≤ T ⊔ S from le_sup_left) hy,?_⟩
  intro g hg hgy a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup_of_normal_right.mp ha
  exact (he _ hg hgy _ hb).mul_right (line_normal hs G S hS _ ⟨P,R,_,hm,le_rfl⟩ g hg _ hc)

omit [Fact p.Prime] in
theorem exponent_join [S.Normal] {m n : ℕ} (ht : elemSection m T) (hs : elemSection n S)
    (h : m.Coprime n) : elemSection (m*n) (T ⊔ S) := by
  have hd : Disjoint T S := by
    apply Subgroup.disjoint_def.mpr
    intro x hx hy
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes h (orderOf_dvd_iff_pow_eq_one.mpr (ht.2 _ hx))
      (orderOf_dvd_iff_pow_eq_one.mpr (hs.2 _ hy))
  have hc := Subgroup.commute_of_normal_of_disjoint T S inferInstance inferInstance hd
  constructor
  · intro x hx y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hx
    obtain ⟨c,hc',d,hd',rfl⟩ := mem_sup_of_normal_right.mp hy
    exact ((ht.1 _ ha _ hc').mul_right (hc a d ha hd')).mul_left
      ((hc c b hc' hb).symm.mul_right (hs.1 _ hb _ hd'))
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hx
  rw [(hc a b ha hb).mul_pow,pow_mul,ht.2 _ ha,one_pow,one_mul,mul_comm m n,
    pow_mul,hs.2 _ hb,one_pow]

omit [T.Normal] in
theorem no_prime_exp [Finite G] {m : ℕ} (h : elemSection m T) (hn : ¬p ∣ m) :
    ¬p ∣ Nat.card T := by
  intro hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  exact hn (hx ▸ orderOf_dvd_iff_pow_eq_one.mpr (show x^m = 1 from Subtype.ext (h.2 _ x.property)))

end Favorable

/- ## The mixed test for at most three nontrivial odd images in a common abelian group -/

section AbelianTest

open SylowOdd
attribute [local instance] primeFive

variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V]
  {χ : Linear (ZMod 5) G V} {T D B L : Subgroup G}
variable {I : Type} [Finite I] {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

abbrev liveIndices (G : Type) [Group G] (pr : I → ℕ) :=
  {i : I // pr i ≠ 5 ∧ active (pr i) G ≠ ⊥}

omit [Finite G] [Finite I] [∀ i, Fact (pr i).Prime] in
theorem empty_odd (ht : ∀ i, pr i ≠ 5 → active (pr i) G = ⊥) :
    flexible χ (prependTwo pr) := by
  refine ⟨fun _ => False,fun P R => ⟨fun _ => 1,?_⟩⟩
  intro h D _ hm t u
  refine ⟨u none - t none,fun i hp => ⟨False.elim,fun _ => ⟨1,one_mem _,?_⟩⟩⟩
  intro g hg he
  rw [map_one]
  cases i with
  | none => rwa [sub_add_cancel] at he
  | some i =>
    have e : g = 1 := mem_bot.mp ((ht _ hp).le (subminimum_active (hm (some i) id) hg))
    rw [e,map_one]
    rfl

variable [Finite V] [T.Normal]

omit [∀ i, Fact (pr i).Prime] in
theorem few_active (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ha : commInside T) (ho : ¬2 ∣ Nat.card T) (hc : ¬5 ∣ Nat.card T)
    (h : favorable T) (ht : ∀ i, pr i ≠ 5 → active (pr i) G ≤ T)
    (hn : Nat.card (liveIndices G pr) < 4) : flexible χ (prependTwo pr) := by
  by_cases he : T = ⊥
  · exact empty_odd (fun i hp => le_bot_iff.mp ((ht i hp).trans he.le))
  refine ⟨fun i => i = none,?_⟩
  intro P R
  obtain ⟨z,_,hz⟩ := h (P none) (R none)
  refine ⟨fun _ => z,?_⟩
  intro g D hd hs t u
  have hl : detectsAt T (D none) := by
    rw [hd none rfl]
    exact detects_image hz (g none)
  have hp : IsPGroup 2 (D none) := by
    rw [hd none rfl]
    exact ((P none).isPGroup.to_le (show hit (P none) (R none) z ≤ _ from inf_le_left)).map _
  obtain ⟨v,hv,hw⟩ := core_vectors hi hf he ha ho hc hp hl hn
    (fun i => t (some i.val) - t none)
  have hfree (i : Option I) (hs' : prependTwo pr i ≠ 5) :
      ∀ a ∈ D i, χ a (v - t none + t i) = v - t none + t i → a = 1 := by
    intro a hD heq
    cases i with
    | none =>
      rw [sub_add_cancel] at heq
      exact hv a hD heq
    | some j =>
      have ha' : a ∈ active (pr j) G := subminimum_active (hs (some j) (by simp)) hD
      by_cases hz' : active (pr j) G = ⊥
      · exact mem_bot.mp (hz'.le ha')
      apply hw ⟨j,hs',hz'⟩ _ (ht j hs' ha')
      rwa [show v - t none + t (some j) = v + (t (some j) - t none) by abel] at heq
  refine ⟨v-t none,fun i h' => ⟨fun _ => hfree i h',fun _ => ⟨1,one_mem _,?_⟩⟩⟩
  intro a hD heq
  rw [hfree i h' a hD heq,map_one]
  rfl

omit [Finite I] in
theorem possible_odd (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ∀ i, pr i ≠ 2)
    (i : liveIndices G pr) :
    pr i.val = 3 ∨ pr i.val = 13 ∨ pr i.val = 313 := by
  by_cases h : pr i.val = 3
  · exact Or.inl h
  exact Or.inr (eight_divisors hf hi hd (hn _) h i.property.1 i.property.2)

omit [Finite I] in
theorem few_eight (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hin : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) : Nat.card (liveIndices G pr) < 4 := by
  let S : Finset ℕ := {3,13,313}
  let f : liveIndices G pr → S := fun i =>
    ⟨pr i.val,by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using
      possible_odd hf hi hd hn i⟩
  have h : Function.Injective f := fun _ _ e =>
    Subtype.ext (hin (congrArg Subtype.val e))
  apply lt_of_le_of_lt (Nat.card_le_card_of_injective f h)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (by decide : ({3,13,313} : Finset ℕ).card < 4)

local instance factThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance factThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance factLarge : Fact (Nat.Prime 313) := ⟨by norm_num⟩

/-- Arbitrary rank and no solvability hypothesis. At three the only
assumption is that some Sylow intersection is normal. -/
theorem eight_cores (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hin : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) (h3 : IsPGroup 3 (active 3 G)) :
    flexible χ (prependTwo pr) := by
  have hv : Nat.card V = 5^8 := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 5),Nat.card_eq_fintype_card,ZMod.card,hd]
  have h13 : IsPGroup 13 (active 13 G) :=
    active_core (eight_abelian hf hd (by decide) (by decide) (by decide))
  have h313 : IsPGroup 313 (active 313 G) :=
    active_core (eight_abelian hf hd (by decide) (by decide) (by decide))
  have e3 := little_primary hi hf h3 (by rw [hv]; decide)
  have e13 := little_primary hi hf h13 (by rw [hv]; decide)
  have e313 := little_primary hi hf h313 (by rw [hv]; decide)
  have e := exponent_join (exponent_join e3 e13 (by decide)) e313 (by decide)
  have f3 := elementary_favorable (by decide) e3
  have f13 := favorable_join f3
    ⟨by decide,by decide,3,by decide,by decide,by decide⟩ h13
  have f := favorable_join f13
    ⟨by decide,by decide,3,by decide,by decide,by decide⟩ h313
  refine few_active hi hf e.1 (no_prime_exp e (by decide)) (no_prime_exp e (by decide))
    f ?_ (few_eight hf hi hd hin hn)
  intro i hp
  by_cases ha : active (pr i) G = ⊥
  · exact ha.le.trans bot_le
  have hx : pr i = 3 ∨ pr i = 13 ∨ pr i = 313 := possible_odd hf hi hd hn ⟨i,hp,ha⟩
  rcases hx with h | h | h
  · rw [h]
    exact le_sup_left.trans le_sup_left
  · rw [h]
    exact le_sup_right.trans le_sup_left
  rw [h]
  exact le_sup_right

theorem normal_eight (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hin : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) (P R : Sylow 3 G) (h : (hit P R 1).Normal) :
    flexible χ (prependTwo pr) :=
  eight_cores hf hi hd hin hn (core_iff.mpr ⟨P,R,h⟩)

end AbelianTest

end SylowAssembly

#print axioms SylowAssembly.small_orbit
#print axioms SylowAssembly.small_index
#print axioms SylowAssembly.little_primary
#print axioms SylowAssembly.detects_image
#print axioms SylowAssembly.split_hit
#print axioms SylowAssembly.elementary_favorable
#print axioms SylowAssembly.favorable_join
#print axioms SylowAssembly.exponent_join
#print axioms SylowAssembly.no_prime_exp
#print axioms SylowAssembly.empty_odd
#print axioms SylowAssembly.few_active
#print axioms SylowAssembly.possible_odd
#print axioms SylowAssembly.few_eight
#print axioms SylowAssembly.eight_cores
#print axioms SylowAssembly.normal_eight
