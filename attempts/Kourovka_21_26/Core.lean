import Degree

/-!
# Encoding a regular vector on a normal abelian subgroup

Over the field of five elements, transfer a regular orbit for a two-group
on an abelian odd normal subgroup to a regular linear vector, retaining
three independent translated regularity conditions for the odd subgroup.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## A commuting fixed-point-free odd symmetry over the field of five elements -/

section FieldStep

open SylowOdd

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem four_scalar {q : ℕ} (h : 4 ∣ q-1) : scalarCase 2 q := by
  rintro L _ _ ⟨d,hd⟩ h2 ⟨b,hb,hb0,m,hm,hb1⟩ H _ hH U _ _ _ σ
  have h4 : 4 ∣ Fintype.card L - 1 := by
    rw [hd]
    exact h.trans (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 d)
  have hd' : orderOf b ∣ Fintype.card L - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (FiniteField.pow_card_sub_one_eq_one b hb0)
  have hc : (orderOf b).Coprime 2 :=
    Nat.Coprime.of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hb1) hm
  have h3 : 3 ≤ orderOf b := by
    have h1 : orderOf b ≠ 1 := mt orderOf_eq_one_iff.mp hb
    have hh : ¬2 ∣ orderOf b := Nat.prime_two.coprime_iff_not_dvd.mp hc.symm
    omega
  exact line_vector h2 h4 h3 hc hd' hH σ

theorem fixed_free_scalar {L G V : Type} [Field L] [Finite L] [Group G] [AddCommGroup V]
    [Module L V] [Finite V] (h2 : ¬2 ∣ Nat.card L) (h4 : 4 ∣ Nat.card L - 1)
    (hp : IsPGroup 2 G) (ρ : Linear L G V) (a : Module.End L V)
    (h : respects ρ a) (h0 : fixedFree a) (he : periodPrime 2 a) :
    ∃ v, regular ρ v :=
  operator_case (four_scalar h4) h2 hp ρ a h h0 he

abbrev scalars5 := (ZMod 5)ˣ

theorem card_scalars : Nat.card scalars5 = 4 := by
  rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]

variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V]

theorem with_scalars (hp : IsPGroup 2 G) : IsPGroup 2 (G × scalars5) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hp
  apply IsPGroup.iff_card.mpr
  exact ⟨n+2,by rw [Nat.card_prod,hn,pow_add,card_scalars,show (2:ℕ)^2 = 4 by decide]⟩

def scalarAction (ρ : Linear (ZMod 5) G V) : Linear (ZMod 5) (G × scalars5) V where
  toFun g := (ρ g.1).trans (LinearEquiv.smulOfUnit (M:=V) g.2)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change ((1 : scalars5) : ZMod 5) • ρ 1 x = x
    rw [map_one,Units.val_one,one_smul]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change ((g.2*h.2 : scalars5) : ZMod 5) • ρ (g.1*h.1) x =
      (g.2 : ZMod 5) • ρ g.1 ((h.2 : ZMod 5) • ρ h.1 x)
    rw [map_mul,Units.val_mul,mul_smul,_root_.map_smul]
    rfl

omit [Finite G] in
theorem scalar_apply (ρ : Linear (ZMod 5) G V) (g : G × scalars5) (v : V) :
    scalarAction ρ g v = (g.2 : ZMod 5) • ρ g.1 v := rfl

omit [Finite G] in
theorem scalar_move [Nontrivial V] (ρ : Linear (ZMod 5) G V)
    (h : regular (scalarAction ρ) 0) : False := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let b : scalars5 := -1
  have he := h (1,b) (map_zero _) v
  rw [scalar_apply] at he
  change (b : ZMod 5) • ρ 1 v = v at he
  rw [map_one] at he
  exact (by decide : (b : ZMod 5) ≠ 1) (smul_left_injective (ZMod 5) hv
    (he.trans (one_smul _ v).symm))

theorem five_regular [Finite V] [Nontrivial V] (hp : IsPGroup 2 G)
    (ρ : Linear (ZMod 5) G V) (a : Module.End (ZMod 5) V)
    (h : respects ρ a) (h0 : fixedFree a) (he : periodPrime 2 a) :
    ∃ v : V, v ≠ 0 ∧ regular ρ v := by
  have hn : Nat.card (ZMod 5) = 5 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have hs : respects (scalarAction ρ) a := by
    intro g v
    rw [scalar_apply,scalar_apply,_root_.map_smul,h]
  obtain ⟨v,hv⟩ := fixed_free_scalar (by rw [hn]; decide) (by rw [hn])
    (with_scalars hp) (scalarAction ρ) a hs h0 he
  refine ⟨v,fun e => scalar_move ρ (e ▸ hv),fun g hg w => ?_⟩
  have ht (x) : scalarAction ρ (g,1) x = ρ g x := by
    rw [scalar_apply]
    exact one_smul (ZMod 5) _
  exact (ht w).symm.trans (hv (g,1) ((ht v).trans hg) w)

end FieldStep

/- ## A choice of representatives equivariant under a 2-group -/

section OddChoice

open scoped Pointwise
variable {Z G : Type} [Group G] [MulAction G Z]

theorem odd_invariant (hp : IsPGroup 2 G) (s : Set Z) (hs : ¬2 ∣ Nat.card s) :
    ∃ v ∈ s, ∀ g : G, g • s = s → g • v = v := by
  let U : SubMulAction (stabilizer G s) Z := {
    carrier := s
    smul_mem' := by
      intro g v hv
      change g.val • v ∈ s
      have : g.val • v ∈ g.val • s := ⟨v,hv,rfl⟩
      rwa [mem_stabilizer_iff.mp g.property] at this }
  have hn : ¬2 ∣ Nat.card U := hs
  obtain ⟨v,hv⟩ := (hp.to_subgroup (stabilizer G s)).nonempty_fixed_point_of_prime_not_dvd_card U hn
  exact ⟨v.val,v.property,fun g hg => congrArg Subtype.val (hv ⟨g,hg⟩)⟩

theorem odd_sets [Nonempty Z] (hp : IsPGroup 2 G) :
    ∃ f : Set Z → Z, ∀ s : Set Z, ¬2 ∣ Nat.card s →
    f s ∈ s ∧ ∀ g : G, g • f s = f (g • s) := by
  classical
  choose! v hv hstab using odd_invariant (Z:=Z) hp
  let rep := fun S : Set (Set Z) => if hs : S.Nonempty then hs.some else ∅
  have hr (s : Set Z) : rep (orbit G s) ∈ orbit G s := by
    have h' : (orbit G s).Nonempty := ⟨s,mem_orbit_self _⟩
    unfold rep
    rw [dite_eq_left h']
    exact h'.some_mem
  choose u hu using fun s => show ∃ g : G, g • s = _ from hr s
  refine ⟨fun s => (u s)⁻¹ • v (rep (orbit G s)),fun s hs => ?_⟩
  have hn : ¬2 ∣ Nat.card (rep (orbit G s)) := by
    rw [← hu,Nat.card_coe_set_eq,Set.ncard_smul_set]
    exact hs
  have hv' := hv _ hn
  have hf := hstab _ hn
  constructor
  · rw [← Set.mem_smul_set_iff_inv_smul_mem,hu]
    exact hv'
  intro g
  dsimp only
  rw [orbit_smul,← mul_smul]
  have hg : (u (g • s) * (g * (u s)⁻¹)) • rep (orbit G s) = rep (orbit G s) := by
    rw [mul_smul,mul_smul,← hu s,inv_smul_smul,hu (g • s),orbit_smul,hu s]
  apply MulAction.injective (u (g • s))
  dsimp only
  rw [smul_inv_smul,← mul_smul]
  exact hf _ hg

end OddChoice

/- ## Maximal stabilizers of nonzero vectors in an abelian normal subgroup -/

section KernelBlocks

open SylowOdd
section ArbitraryField

variable {r : ℕ} [Fact r.Prime]
variable {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod r) V]
  (χ : Linear (ZMod r) G V) (T : Subgroup G)

def still (D : Subgroup G) : Submodule (ZMod r) V where
  carrier := {v | ∀ g ∈ D, χ g v = v}
  zero_mem' := fun g _ => map_zero (χ g)
  add_mem' := fun {v w} hv hw g hg => by
    rw [map_add,hv g hg,hw g hg]
  smul_mem' := fun a _ hv g hg => by
    rw [_root_.map_smul,hv g hg]

structure maximalFix (D : Subgroup G) : Prop where
  sub : D ≤ T
  nz : ∃ x ∈ still χ D, x ≠ 0
  exactAt : ∀ v ∈ still χ D, v ≠ 0 → ∀ a ∈ T, χ a v = v → a ∈ D

abbrev fixedSpectrum := {D : Subgroup G // maximalFix χ T D}

variable {χ T} {D B : Subgroup G}

theorem has_maximal [Finite G] [Nontrivial V] (χ : Linear (ZMod r) G V) (T : Subgroup G) :
    Nonempty (fixedSpectrum χ T) := by
  let := MulAction.compHom V χ
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  obtain ⟨D,-,hm⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun D : Subgroup G => ∃ v : V, v ≠ 0 ∧ D = T ⊓ stabilizer G v)
    (T ⊓ stabilizer G u) ⟨u,hu,rfl⟩
  obtain ⟨v,hv,rfl⟩ := hm.1
  refine ⟨⟨T ⊓ stabilizer G v,inf_le_left,⟨v,fun a ha => ha.2,hv⟩,?_⟩⟩
  intro w hw hn a ha he
  exact hm.2 ⟨w,hn,rfl⟩ (fun b hb => ⟨hb.1,hw b hb⟩) ⟨ha,he⟩

theorem blocks_agree (hD : maximalFix χ T D) (hB : maximalFix χ T B)
    (h : D ≤ B) : D = B := by
  obtain ⟨x,hx,hne⟩ := hB.nz
  exact le_antisymm h (fun g hg =>
    hD.exactAt x (fun k hk => hx k (h hk)) hne g (hB.sub hg) (hx g hg))

theorem carried {x : V} (g : G) (hx : x ∈ still χ D) :
    χ g x ∈ still χ (conjSub g D) := by
  intro a ha
  change (χ a * χ g) x = χ g x
  rw [← map_mul,show a*g = g*(g⁻¹*a*g) by group,map_mul]
  exact congrArg (χ g) (hx _ (mem_conjSub.mp ha))

theorem conj_back (g : G) (D : Subgroup G) : conjSub g⁻¹ (conjSub g D) = D := by
  ext x
  rw [mem_conjSub,mem_conjSub,show g⁻¹ * ((g⁻¹)⁻¹*x*g⁻¹) * g = x by group]

theorem pulled {x : V} {g : G} (hx : x ∈ still χ (conjSub g D)) : χ g⁻¹ x ∈ still χ D := by
  simpa only [conj_back] using carried g⁻¹ hx

theorem maximal_transport [T.Normal] (hD : maximalFix χ T D) (g : G) :
    maximalFix χ T (conjSub g D) := by
  obtain ⟨v,hv,hn⟩ := hD.nz
  refine ⟨?_,⟨_,carried g hv,fun he => hn ((χ g).injective (he.trans (map_zero _).symm))⟩,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact Subgroup.Normal.conj_mem _ (hD.sub ha) g
  intro x hx hn' a ha he
  apply mem_conjSub.mpr
  apply hD.exactAt _ (pulled hx) (fun hf => hn' ((χ g⁻¹).injective (hf.trans (map_zero _).symm)))
  · simpa only [inv_inv] using Subgroup.Normal.conj_mem a ha g⁻¹
  change (χ (g⁻¹*a*g) * χ g⁻¹) x = _
  rw [← map_mul,show g⁻¹*a*g*g⁻¹ = g⁻¹*a by group,map_mul]
  exact congrArg (χ g⁻¹) he

variable [T.Normal]

theorem seen_on_blocks [Finite G] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    {g : G} (hg : ∀ D : fixedSpectrum χ T, ∀ v ∈ still χ D.val, χ g v = v) : g = 1 := by
  have : Nontrivial V := hi.1
  obtain ⟨D⟩ := has_maximal χ T
  obtain ⟨v,hv,hn⟩ := D.property.nz
  let W : AddSubgroup V := {
    carrier := {w | ∀ a, χ g (χ a w) = χ a w}
    zero_mem' := fun a => by simp only [map_zero]
    add_mem' := fun {x y} hx hy a => by rw [map_add,map_add,hx a,hy a]
    neg_mem' := fun {x} hx a => by rw [map_neg,map_neg,hx a] }
  have hv' : v ∈ W := fun a => hg ⟨_,maximal_transport D.property a⟩ _ (carried a hv)
  have hn' : W ≠ ⊥ := fun e => hn (AddSubgroup.mem_bot.mp (e.le hv'))
  have ht : W = ⊤ := by
    refine (hi.2 W ?_).resolve_left hn'
    intro b x hx a
    have hs := hx (a*b)
    rw [map_mul] at hs
    exact hs
  apply hf
  rw [map_one]
  apply LinearEquiv.ext
  intro x
  have hx : x ∈ W := ht.ge (AddSubgroup.mem_top _)
  have he := hx 1
  rw [map_one] at he
  exact he

theorem not_all_block (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ht : T ≠ ⊥) (hD : maximalFix χ T D) : ∃ x ∈ T, x ∉ D := by
  obtain ⟨v,hv,hn⟩ := hD.nz
  by_contra! h
  exact ht (fixed_normal hi hf T (Ne.symm hn) (fun x => hv _ (h _ x.property)))

def commInside (T : Subgroup G) := ∀ a ∈ T, ∀ b ∈ T, Commute a b

omit [T.Normal] in
theorem transport_comm {a : G} {v : V} (ha : ∀ b ∈ D, Commute a b) (hv : v ∈ still χ D) :
    χ a v ∈ still χ D := by
  intro b hb
  change (χ b * χ a) v = χ a v
  rw [← map_mul,← (ha b hb).eq,map_mul]
  exact congrArg (χ a) (hv b hb)

omit [T.Normal] in
theorem stay_on (ha : commInside T) (hD : maximalFix χ T D)
    {a : G} (ht : a ∈ T) {v : V} (hv : v ∈ still χ D) :
    χ a v ∈ still χ D :=
  transport_comm (fun _ hb => ha _ ht _ (hD.sub hb)) hv

end ArbitraryField

attribute [local instance] primeFive
variable {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod 5) V]
  {χ : Linear (ZMod 5) G V} {T D : Subgroup G} [T.Normal]
variable [Finite G] [Finite V] {L : Subgroup G}

def blockBase (χ : Linear (ZMod 5) G V) (T L D : Subgroup G) (v : V) :=
  v ∈ still χ D ∧ v ≠ 0 ∧ ∀ g ∈ L, (∀ a ∈ T, Commute g a) →
    χ g v = v → ∀ w ∈ still χ D, χ g w = w

theorem regular_component (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ht : T ≠ ⊥) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hD : maximalFix χ T D) :
    ∃ v, blockBase χ T L D v := by
  let W := still χ D
  let C := L ⊓ centralizer (T : Set G)
  have hc (g : C) (a : G) (h : a ∈ T) : Commute a g.val :=
    mem_centralizer_iff.mp g.property.2 _ h
  obtain ⟨w,hw,hw'⟩ := hD.nz
  have : Nontrivial W := ⟨⟨⟨w,hw⟩,0,fun e => hw' (congrArg Subtype.val e)⟩⟩
  obtain ⟨a,hat,had⟩ := not_all_block hi hf ht hD
  let ρ := motion (χ.comp C.subtype) W
    (fun g _ hu => transport_comm (fun _ h => (hc g _ (hD.sub h)).symm) hu)
  let e : G →* Module.End (ZMod 5) V := {
    toFun x := (χ x).toLinearMap
    map_one' := by rw [map_one]; exact LinearMap.ext fun _ => rfl
    map_mul' x y := by rw [map_mul]; exact LinearMap.ext fun _ => rfl }
  have hs : ∀ v ∈ W, e a v ∈ W := fun _ hv => stay_on ha hD hat hv
  have he : periodPrime 2 (e a) := by
    have hpow : a^Nat.card T = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x:=(⟨a,hat⟩ : T)))
    exact ⟨Nat.card T,(Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm,
      by rw [← map_pow,hpow,map_one]⟩
  have hz : fixedFree ((e a).restrict hs) := by
    intro v hv
    apply Subtype.ext
    exact by_contra fun hn => had (hD.exactAt _ v.property hn a hat (congrArg Subtype.val hv))
  have hr : respects ρ ((e a).restrict hs) := by
    intro g v
    apply Subtype.ext
    exact congrArg (fun u : V ≃ₗ[ZMod 5] V => u v.val) ((hc g a hat).map χ).eq
  obtain ⟨v,hv,hv'⟩ := five_regular (hL.to_le inf_le_left) ρ _
    hr hz (restricted_period W (e a) hs he)
  refine ⟨v.val,v.property,fun e => hv (Subtype.ext e),?_⟩
  intro g hg hg' he' z hz'
  let g' : C := ⟨g,hg,mem_centralizer_iff.mpr (fun a h => (hg' a h).symm.eq)⟩
  exact congrArg Subtype.val (hv' g' (Subtype.ext he') ⟨z,hz'⟩)

end KernelBlocks

/- ## Separating the blocks by sums over their stabilizers -/

section Probe

open SylowOdd
section Averaging

variable {r : ℕ} [Fact r.Prime]

variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod r) V]
  {χ : Linear (ZMod r) G V} {T D B L : Subgroup G}

noncomputable def probe (χ : Linear (ZMod r) G V) (D : Subgroup G) :
    Module.End (ZMod r) V :=
  let := Fintype.ofFinite D
  (Nat.card D : ZMod r)⁻¹ • ∑ d : D, (χ d.val).toLinearMap

theorem probe_eval (χ : Linear (ZMod r) G V) (D : Subgroup G) [Fintype D] (x : V) :
    probe χ D x = (Nat.card D : ZMod r)⁻¹ • ∑ d : D, χ d.val x := by
  unfold probe
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearEquiv.coe_coe]
  congr 1
  apply Finset.sum_congr
  · ext
    simp
  intro d _
  rfl

theorem probe_range (χ : Linear (ZMod r) G V) (D : Subgroup G) (x : V) :
    probe χ D x ∈ still χ D := by
  let := Fintype.ofFinite D
  intro a ha
  rw [probe_eval,_root_.map_smul,map_sum]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (⟨a,ha⟩ : D)) (fun d : D => χ d.val x))
  ·
    refine Finset.sum_congr rfl fun d _ => ?_
    change χ a (χ d.val x) = χ (a*d.val) x
    rw [map_mul]
    rfl

theorem probe_comm {a : G} (ha : ∀ d ∈ D, Commute a d) (x : V) :
    χ a (probe χ D x) = probe χ D (χ a x) := by
  let := Fintype.ofFinite D
  rw [probe_eval,probe_eval,_root_.map_smul,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun d _ => congrArg (fun f : V ≃ₗ[ZMod r] V => f x)
    ((ha d.val d.property).map χ).eq

theorem probe_kept (hc : ¬r ∣ Nat.card T) (hD : maximalFix χ T D) {v : V}
    (hv : v ∈ still χ D) : probe χ D v = v := by
  let := Fintype.ofFinite D
  have hd : (Nat.card D : ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hc (h.trans (Subgroup.card_dvd_of_le hD.sub))
  have he (d : D) : χ d.val v = v := hv _ d.property
  rw [probe_eval]
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul (R:=ZMod r),inv_smul_smul₀ hd]

theorem probe_other (ha : commInside T) (hD : maximalFix χ T D) (hB : maximalFix χ T B)
    (he : D ≠ B) {v : V} (hv : v ∈ still χ B) : probe χ D v = 0 := by
  by_contra hn
  apply he
  have hm : probe χ D v ∈ still χ B := by
    intro b hb
    rw [probe_comm (fun d hd => ha b (hB.sub hb) d (hD.sub hd)),hv _ hb]
  exact blocks_agree hD hB fun d hd =>
    hB.exactAt _ hm hn d (hD.sub hd) (probe_range χ D v _ hd)

variable [Fintype (fixedSpectrum χ T)]

theorem extract_sum (ha : commInside T) (hc : ¬r ∣ Nat.card T)
    (v : fixedSpectrum χ T → V) (hv : ∀ D, v D ∈ still χ D.val) (D : fixedSpectrum χ T) :
    probe χ D.val (∑ i, v i) = v D := by
  classical
  rw [map_sum,Finset.sum_eq_single D]
  · exact probe_kept hc D.property (hv D)
  · exact fun j _ he => probe_other ha D.property j.property
      (fun h => he (Subtype.ext h.symm)) (hv j)
  exact fun h => (h (Finset.mem_univ D)).elim

def transportBlock [T.Normal] (g : G) (D : fixedSpectrum χ T) : fixedSpectrum χ T :=
  ⟨_,maximal_transport D.property g⟩

theorem carry_sum [T.Normal] (ha : commInside T) (hc : ¬r ∣ Nat.card T)
    (v : fixedSpectrum χ T → V) (hv : ∀ D, v D ∈ still χ D.val)
    {g : G} (hg : χ g (∑ i, v i) = ∑ i, v i) (D : fixedSpectrum χ T) :
    χ g (v D) = v (transportBlock g D) := by
  classical
  let B := transportBlock g D
  have hB : probe χ B.val (χ g (∑ i, v i)) = χ g (v D) := by
    rw [map_sum,map_sum,Finset.sum_eq_single D]
    · exact probe_kept hc B.property (carried g (hv D))
    · intro j _ he
      apply probe_other ha B.property (maximal_transport j.property g) _ (carried g (hv j))
      intro e
      apply he
      apply Subtype.ext
      rw [← conj_back g j.val,← e]
      exact conj_back g D.val
    exact fun h => (h (Finset.mem_univ D)).elim
  rw [hg,extract_sum ha hc _ hv] at hB
  exact hB.symm

end Averaging

attribute [local instance] primeFive
variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V]
  {χ : Linear (ZMod 5) G V} {T : Subgroup G} [Fintype (fixedSpectrum χ T)]

omit [Finite G] in
theorem four_choices {I : Type} [Finite I] (hi : Nat.card I < 4) {v : V} (hv : v ≠ 0)
    (t : I → V) : ∃ c : scalars5, ∀ i, (c : ZMod 5) • v + t i ≠ 0 := by
  by_contra! h
  choose f hf using h
  have hinj : Function.Injective f := by
    intro a b e
    apply Units.ext
    apply smul_left_injective (ZMod 5) hv
    have ha := hf a
    rw [e] at ha
    exact add_right_cancel (ha.trans (hf b).symm)
  exact hi.not_ge (card_scalars ▸ Nat.card_le_card_of_injective f hinj)

theorem translated_test [T.Normal] (ha : commInside T) (hc : ¬5 ∣ Nat.card T)
    (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (v : fixedSpectrum χ T → V) (hv : ∀ D, v D ∈ still χ D.val)
    {t : V} (ht : ∀ D, v D + probe χ D.val t ≠ 0)
    {a : G} (ha' : a ∈ T) (he : χ a ((∑ i, v i) + t) = (∑ i, v i) + t) :
    a = 1 := by
  refine seen_on_blocks (T:=T) hi hf fun D x hx => ?_
  have hfix := congrArg (probe χ D.val) he
  rw [← probe_comm (fun d hd => ha a ha' d (D.property.sub hd)),
    map_add,extract_sum ha hc _ hv] at hfix
  have hmem := D.property.exactAt _ ((still χ D.val).add_mem (hv D) (probe_range χ D.val t))
    (ht D) _ ha' hfix
  exact hx a hmem

end Probe

/- ## Encoding an element of the odd normal subgroup -/

section Representatives

open scoped Pointwise
open SylowOdd
attribute [local instance] primeFive

variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V]
  {χ : Linear (ZMod 5) G V} {T D B L : Subgroup G}

def layerOrbit (χ : Linear (ZMod 5) G V) (T : Subgroup G) (v : V) : Set V :=
  {w | ∃ t ∈ T, χ t v = w}

omit [Finite G] in
theorem odd_layerOrbit (χ : Linear (ZMod 5) G V) (v : V) (ho : ¬2 ∣ Nat.card T) :
    ¬2 ∣ Nat.card (layerOrbit χ T v) := by
  let := MulAction.compHom V (χ.comp T.subtype)
  have he : layerOrbit χ T v = orbit T v := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,t.property,rfl⟩
  rw [he,Nat.card_coe_set_eq,← index_stabilizer]
  exact fun h => ho (h.trans (index_dvd_card _))

omit [Finite G] in
theorem in_layerOrbit {v w : V} (h : w ∈ layerOrbit χ T v) :
    layerOrbit χ T w = layerOrbit χ T v := by
  obtain ⟨t,ht,rfl⟩ := h
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,T.mul_mem ha ht,by rw [map_mul]; rfl⟩
  rintro ⟨b,hb,rfl⟩
  refine ⟨_,T.mul_mem hb (T.inv_mem ht),?_⟩
  change (χ (b*t⁻¹) * χ t) v = _
  rw [← map_mul,inv_mul_cancel_right]

omit [Finite G] in
theorem carry_layerOrbit [T.Normal] (χ : Linear (ZMod 5) G V) (g : G) (c : scalars5) (v : V) :
    (fun x => (c : ZMod 5) • χ g x) '' layerOrbit χ T v =
      layerOrbit χ T ((c : ZMod 5) • χ g v) := by
  ext w
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    refine ⟨_,Subgroup.Normal.conj_mem _ ha g,?_⟩
    rw [_root_.map_smul]
    change (c : ZMod 5) • (χ (g*a*g⁻¹) * χ g) v = _
    rw [← map_mul,inv_mul_cancel_right,map_mul]
    rfl
  rintro ⟨b,hb,rfl⟩
  refine ⟨_,⟨_,Subgroup.Normal.conj_mem _ hb g⁻¹,rfl⟩,?_⟩
  rw [_root_.map_smul,inv_inv]
  change (c : ZMod 5) • (χ g * χ (g⁻¹*b*g)) v = _
  rw [← map_mul,show g * (g⁻¹*b*g) = b*g by group,map_mul]
  rfl

def coherent (χ : Linear (ZMod 5) G V) (T L : Subgroup G) (u : V → V) :=
  (∀ v, u v ∈ layerOrbit χ T v) ∧
  (∀ v w, w ∈ layerOrbit χ T v → u w = u v) ∧
  ∀ g ∈ L, ∀ (c : scalars5) (v : V),
    u ((c : ZMod 5) • χ g v) = (c : ZMod 5) • χ g (u v)

theorem coherent_choice [T.Normal] (χ : Linear (ZMod 5) G V)
    (ho : ¬2 ∣ Nat.card T) (hL : IsPGroup 2 L) :
    ∃ u, coherent χ T L u := by
  let ρ := scalarAction (χ.comp L.subtype)
  let := MulAction.compHom V ρ
  obtain ⟨f,hf⟩ := odd_sets (Z:=V) (with_scalars hL)
  refine ⟨fun v => f (layerOrbit χ T v),fun v => (hf _ (odd_layerOrbit χ v ho)).1,
    fun _ _ h => congrArg f (in_layerOrbit h),?_⟩
  intro g hg c v
  have ht := (hf _ (odd_layerOrbit χ v ho)).2 ((⟨g,hg⟩,c) : L × scalars5)
  exact (congrArg f (carry_layerOrbit (T:=T) χ g c v)).symm.trans ht.symm

omit [Finite G] in
theorem changed_base (ha : commInside T) (hD : maximalFix χ T D)
    {v w : V} (hv : blockBase χ T L D v) (hw : w ∈ layerOrbit χ T v) (c : scalars5) :
    blockBase χ T L D ((c : ZMod 5) • w) := by
  obtain ⟨a,hat,rfl⟩ := hw
  have hi := smul_right_injective (M:=V) c.ne_zero
  refine ⟨(still χ D).smul_mem _ (stay_on ha hD hat hv.1),?_,?_⟩
  · intro he
    exact hv.2.1 ((χ a).injective ((hi (he.trans (smul_zero _).symm)).trans
      (map_zero _).symm))
  intro g hg hgt he
  rw [_root_.map_smul] at he
  have ht := hi he
  change (χ g * χ a) v = χ a v at ht
  rw [(hgt a hat).map χ |>.eq] at ht
  exact hv.2.2 _ hg hgt ((χ a).injective ht)

variable [T.Normal] {u : V → V} {y : G}

theorem mark_block [Finite V] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ht : T ≠ ⊥) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hu : coherent χ T L u) (hy : y ∈ T)
    {I : Type} [Finite I] (hn : Nat.card I < 4) (t : I → V)
    (D : fixedSpectrum χ T) :
    ∃ w, blockBase χ T L D.val w ∧ χ y (u w) = w ∧
      ∀ i, w + probe χ D.val (t i) ≠ 0 := by
  obtain ⟨v,hv⟩ := regular_component hi hf ht ha ho hL D.property
  let b := χ y (u v)
  have hb : b ∈ layerOrbit χ T v := by
    rw [← in_layerOrbit (hu.1 v)]
    exact ⟨_,hy,rfl⟩
  have hnz : b ≠ 0 := by
    obtain ⟨a,_,he⟩ := hb
    exact fun h => hv.2.1 ((χ a).injective ((he.trans h).trans (map_zero _).symm))
  obtain ⟨c,hc⟩ := four_choices hn hnz (fun i => probe χ D.val (t i))
  refine ⟨_,changed_base ha D.property hv hb c,?_,hc⟩
  have he := hu.2.2 1 L.one_mem c b
  rw [map_one] at he
  change u ((c : ZMod 5) • b) = (c : ZMod 5) • u b at he
  rw [he,hu.2.1 v b hb,_root_.map_smul]

variable [Fintype (fixedSpectrum χ T)]

theorem reads_element (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ha : commInside T) (hc : ¬5 ∣ Nat.card T)
    (hu : coherent χ T L u) (hy : y ∈ T)
    (w : fixedSpectrum χ T → V) (hw : ∀ D, blockBase χ T L D.val (w D))
    (he : ∀ D, χ y (u (w D)) = w D)
    {g : G} (hg : g ∈ L) (h : χ g (∑ i, w i) = ∑ i, w i) : Commute g y := by
  have hmov := carry_sum ha hc w (fun D => (hw D).1) h
  have hu' (D : fixedSpectrum χ T) : χ g (u (w D)) = u (w (transportBlock g D)) := by
    have ht := hu.2.2 g hg 1 (w D)
    rw [Units.val_one,one_smul,one_smul,hmov] at ht
    exact ht.symm
  let d := (g*y)⁻¹*(y*g)
  have hd : d ∈ T := by
    have ht := T.mul_mem (T.inv_mem hy) (Subgroup.Normal.conj_mem y hy g⁻¹)
    rwa [inv_inv,← mul_assoc,← mul_assoc,← mul_inv_rev,mul_assoc] at ht
  have he' : d = 1 := by
    refine seen_on_blocks (T:=T) hi hf (fun D x hx => hx _ (D.property.exactAt (u (w D)) ?_
      ?_ _ hd ?_))
    · obtain ⟨a,hat,hv⟩ := hu.1 (w D)
      rw [← hv]
      exact stay_on ha D.property hat (hw D).1
    · intro hn
      have hx' := he D
      rw [hn,map_zero] at hx'
      exact (hw D).2.1 hx'.symm
    · apply (χ (g*y)).injective
      change (χ (g*y) * χ d) (u (w D)) = _
      rw [← map_mul,show g*y*d = y*g by unfold d; group,map_mul,map_mul]
      change χ y (χ g (u (w D))) = χ g (χ y (u (w D)))
      rw [hu',he,he,hmov]
  exact (inv_mul_eq_one.mp he')

theorem base_regular (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ha : commInside T) (hc : ¬5 ∣ Nat.card T)
    (w : fixedSpectrum χ T → V) (hw : ∀ D, blockBase χ T L D.val (w D))
    {g : G} (hg : g ∈ L) (h : χ g (∑ i, w i) = ∑ i, w i)
    (ht : ∀ a ∈ T, Commute g a) : g = 1 := by
  have hmov := carry_sum ha hc w (fun D => (hw D).1) h
  apply seen_on_blocks (T:=T) hi hf
  intro D
  have hd : transportBlock g D = D := by
    refine Subtype.ext (blocks_agree (maximal_transport D.property g) D.property ?_)
    rintro _ ⟨a,hD,rfl⟩
    change g*a*g⁻¹ ∈ D.val
    rwa [(ht _ (D.property.sub hD)).eq,mul_inv_cancel_right]
  exact (hw D).2.2 g hg ht ((hmov D).trans (congrArg w hd))

def detectsAt (T L : Subgroup G) :=
  ∃ y ∈ T, ∀ g ∈ L, Commute g y → ∀ a ∈ T, Commute g a

omit [Fintype (fixedSpectrum χ T)] in
/-- The two-group acts with a regular orbit on the normal subgroup,
modulo its kernel there. Obtain a regular vector on the linear space with
three independent translations simultaneously excluding odd stabilizers. -/
theorem core_vectors [Finite V] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ht : T ≠ ⊥) (ha : commInside T) (ho : ¬2 ∣ Nat.card T) (hc : ¬5 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hd : detectsAt T L)
    {I : Type} [Finite I] (hn : Nat.card I < 4) (t : I → V) :
    ∃ v : V, (∀ g ∈ L, χ g v = v → g = 1) ∧
      ∀ i, ∀ g ∈ T, χ g (v + t i) = v + t i → g = 1 := by
  classical
  let := Fintype.ofFinite (fixedSpectrum χ T)
  obtain ⟨y,hy,hd⟩ := hd
  obtain ⟨u,hu⟩ := coherent_choice χ ho hL
  choose w hw htag hs using mark_block hi hf ht ha ho hL hu hy hn t
  refine ⟨∑ i, w i,fun g hg h => base_regular hi hf ha hc w hw hg h
    (hd _ hg (reads_element hi hf ha hc hu hy w hw htag hg h)),?_⟩
  exact fun i g hg he => translated_test ha hc hi hf w (fun D => (hw D).1)
    (fun D => hs D i) hg he

end Representatives

end SylowAssembly

#print axioms SylowAssembly.four_scalar
#print axioms SylowAssembly.fixed_free_scalar
#print axioms SylowAssembly.card_scalars
#print axioms SylowAssembly.with_scalars
#print axioms SylowAssembly.scalar_apply
#print axioms SylowAssembly.scalar_move
#print axioms SylowAssembly.five_regular
#print axioms SylowAssembly.odd_invariant
#print axioms SylowAssembly.odd_sets
#print axioms SylowAssembly.has_maximal
#print axioms SylowAssembly.blocks_agree
#print axioms SylowAssembly.carried
#print axioms SylowAssembly.conj_back
#print axioms SylowAssembly.pulled
#print axioms SylowAssembly.maximal_transport
#print axioms SylowAssembly.seen_on_blocks
#print axioms SylowAssembly.not_all_block
#print axioms SylowAssembly.transport_comm
#print axioms SylowAssembly.stay_on
#print axioms SylowAssembly.regular_component
#print axioms SylowAssembly.probe_eval
#print axioms SylowAssembly.probe_range
#print axioms SylowAssembly.probe_comm
#print axioms SylowAssembly.probe_kept
#print axioms SylowAssembly.probe_other
#print axioms SylowAssembly.extract_sum
#print axioms SylowAssembly.carry_sum
#print axioms SylowAssembly.four_choices
#print axioms SylowAssembly.translated_test
#print axioms SylowAssembly.odd_layerOrbit
#print axioms SylowAssembly.in_layerOrbit
#print axioms SylowAssembly.carry_layerOrbit
#print axioms SylowAssembly.coherent_choice
#print axioms SylowAssembly.changed_base
#print axioms SylowAssembly.mark_block
#print axioms SylowAssembly.reads_element
#print axioms SylowAssembly.base_regular
#print axioms SylowAssembly.core_vectors
