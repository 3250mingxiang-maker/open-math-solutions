import Ternary

/-!
# The mixed test over every odd prime field

There is no solvability or order restriction. Each relevant odd prime
needs an attainable normal abelian intersection.
-/

namespace SylowWeights

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd SylowFailure

/- ## Choosing distinct orbits on all the weight spaces -/

section MarkedWeights

attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]
open SylowAbelian
variable {L : Subgroup G} {I : Type} [Finite I] [Finite V] [Finite G]

def test (χ : Linear (ZMod r) G V) (T L : Subgroup G) (t : I → V) (Q : G → Prop) :=
  ∃ v : V, (∀ g ∈ L, χ g v = v → Q g) ∧
     ∀ i, ∀ g ∈ T, χ g (v + t i) = v + t i → g = 1

def atHere (L : Subgroup G) (D : Weight χ T) {g : G} (hl : g ∈ L) (hd : g • D = D) :
    (here L D).range := (here L D).rangeRestrict ⟨g,hl,hd⟩

omit [Finite V] [Finite G] in
theorem different_letters {D : Weight χ T} (w : Fin 3 → room D) (hw : ∀ i, w i ≠ 0)
    (h : ∀ i j (g : (here L D).range), g.val (w i) = w j → i = j)
    {g : G} (hg : g ∈ L) {i j : Fin 3} (he : χ g (w i).val = (w j).val) :
    i = j := by
  have hd : g • D = D := equal_room (v:=(w j).val)
    (show (w j).val ∈ room (g • D) by rw [← he]; exact shifted_room g (w i).property)
    (w j).property (fun e => hw j (Subtype.ext e))
  exact h i j (atHere L D hg hd) (Subtype.ext he)

theorem paint (hL : IsPGroup 2 L) (w : ∀ D : Weight χ T, Fin 3 → room D)
    (hw : ∀ D i, w D i ≠ 0)
    (h : ∀ D i j (g : (here L D).range), g.val (w D i) = w D j → i = j) :
    ∃ c : Weight χ T → Fin 3, ∀ g ∈ L,
      (∀ D, χ g (w D (c D)).val = (w (g • D) (c (g • D))).val) →
        ∀ D : Weight χ T, g • D = D := by
  let := MulAction.compHom V (χ.comp L.subtype)
  let f (D : Weight χ T) (i : Fin 3) := orbit L (w D i).val
  have hi (D) : Function.Injective (f D) := by
    intro a b hab
    obtain ⟨g,hg⟩ := orbit_eq_iff.mp hab.symm
    exact different_letters _ (hw D) (h D) g.property hg
  have hh (D) : hasThree (Set.range (f D)) :=
    ⟨_,⟨0,rfl⟩,_,⟨1,rfl⟩,_,⟨2,rfl⟩,(hi D).ne (by decide),(hi D).ne (by decide),
      (hi D).ne (by decide)⟩
  obtain ⟨a,ha,he⟩ := ternary_lists hL _ hh
  choose c hc using ha
  refine ⟨c,fun g hg eh => he ⟨g,hg⟩ fun D => ?_⟩
  rw [← hc,← hc]
  exact orbit_eq_iff.mpr ⟨⟨g,hg⟩,eh D⟩

variable [Fintype (Weight χ T)]

omit [Finite G] in
theorem avoid_zeros (hi : irreducibleOn χ) (hf : Function.Injective χ) (ha : commInside T)
    (w : Weight χ T → V) (hw : ∀ D, w D ∈ room D)
    {t : V} (x : Weight χ T → V) (hx : ∀ D, x D ∈ room D)
    (he : ∑ D, x D = t) (hn : ∀ D, w D ≠ -(x D))
    {g : G} (ht : g ∈ T) (hg : χ g ((∑ D, w D) + t) = (∑ D, w D) + t) :
    g = 1 := by
  rw [← he,← Finset.sum_add_distrib] at hg
  exact free_sum hi hf ha _ (fun D => (room D).add_mem (hw D) (hx D))
    (fun D h => hn D (eq_neg_of_add_eq_zero_left h)) ht hg

omit [Finite I] in
theorem from_options (hi : irreducibleOn χ) (hf : Function.Injective χ) (ha : commInside T)
    (hL : IsPGroup 2 L) (t : I → V) (Q : G → Prop)
    (U : ∀ D : Weight χ T, (here L D).range → Prop)
    (ho : ∀ D (f : I → room D), options (here L D).range f (U D))
    (hq : ∀ g (hl : g ∈ L),
      (∀ D, ∃ hd : g • D = D, U D (atHere L D hl hd)) → Q g) :
    test χ T L t Q := by
  choose x hx he using fun i => decompose (T:=T) hi (t i)
  let f (D : Weight χ T) (i : I) : room D := ⟨-(x i D),(room D).neg_mem (hx i D)⟩
  choose w hw hne hd hu using fun D => ho D (f D)
  obtain ⟨c,hc⟩ := paint hL w hw hd
  let v (D) := (w D (c D)).val
  have hv (D) : v D ∈ room D := (w D (c D)).property
  refine ⟨∑ D, v D,?_,fun i g ht hg => avoid_zeros hi hf ha v hv (x i) (hx i) (he i)
    (fun D e => hne D (c D) i (Subtype.ext e)) ht hg⟩
  intro g hl hg
  have hem := moved_sum ha v hv hg
  have hfix := hc g hl hem
  exact hq _ hl fun D => ⟨hfix D,hu D _ _ (Subtype.ext
    ((hem D).trans (congrArg v (hfix D))))⟩

omit [Fintype (Weight χ T)] in
theorem short_test (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hr : r ≠ 2) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (t : I → V) (hk : 0 < Nat.card I)
    (hs : ∀ D : Weight χ T, sizeInfo (Nat.card (onWeight ha D).range) (Nat.card I))
    (h4 : ∀ D : Weight χ T, ¬4 ∣ Nat.card (fieldAt ha D) - 1) (z : V) :
    test χ T L t (fun g => χ g z = z) := by
  classical
  let := Fintype.ofFinite (Weight χ T)
  obtain ⟨u,hu,he⟩ := decompose (T:=T) hi z
  let b (D) : room D := ⟨u D,hu D⟩
  refine from_options hi hf ha hL t _ (fun D m => m.val (b D) = b D) ?_ ?_
  · intro D f
    have : Nontrivial (room D) := room_nontrivial D
    have hm := here_two hL D
    exact central_options hr (free_on_weight ha D) (weight_odd ho ha D) hm
      (odd_degree_central (field_at ha D) hr (h4 D) (here_normal ha L D) hm) hk (hs D) f (b D)
  intro g hl h
  rw [← he,map_sum]
  apply Finset.sum_congr rfl
  intro D _
  obtain ⟨hd,hh⟩ := h D
  exact congrArg Subtype.val hh

omit [Fintype (Weight χ T)] in
theorem small_test (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hr : r ≠ 2) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (t : I → V)
    (hs : ∀ D : Weight χ T, sizeInfo (Nat.card (onWeight ha D).range) (Nat.card I))
    (h4 : ∀ D : Weight χ T, 4 ∣ Nat.card (fieldAt ha D) - 1)
    (hw : ∀ D : Weight χ T,
      Nat.card (room D) ≤ Nat.card I * Nat.card (onWeight ha D).range + 1) :
    test χ T L t (fun g => g = 1) := by
  classical
  let := Fintype.ofFinite (Weight χ T)
  refine from_options hi hf ha hL t _ (fun _ m => m = 1) ?_ ?_
  · intro D f
    have : Nontrivial (room D) := room_nontrivial D
    exact regular_options f (scalar_palettes (field_at ha D) hr (free_on_weight ha D)
      (weight_odd ho ha D) (h4 D) (here_normal ha L D) (here_two hL D) (hs D) (hw D))
  intro g hl h
  refine seen hi hf fun D : Weight χ T => ?_
  obtain ⟨hd,he⟩ := h D
  exact fun v hv => congrArg Subtype.val
    (DFunLike.congr_fun (congrArg Subtype.val he) (⟨v,hv⟩ : room D))

end MarkedWeights

/- ## Encoding the odd element on large weight spaces -/

section TaggedWeights

attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]
open SylowAbelian
variable {L : Subgroup G} {I : Type} [Finite I] [Finite V] [Finite G]
open scoped Pointwise

def arranged (χ : Linear (ZMod r) G V) (T L : Subgroup G) (u : V → V) :=
  (∀ v, ∃ a ∈ T, χ a v = u v) ∧
  (∀ v a, a ∈ T → u (χ a v) = u v) ∧ ∀ g ∈ L, ∀ v, χ g (u v) = u (χ g v)

omit [Finite G] [Finite V] in
theorem arrange (χ : Linear (ZMod r) G V) (ho : ¬2 ∣ Nat.card T) (hL : IsPGroup 2 L) :
    ∃ u, arranged χ T L u := by
  let := MulAction.compHom V χ
  obtain ⟨f,hf⟩ := odd_sets (Z:=V) hL
  have hn (v : V) : ¬2 ∣ Nat.card (orbit T v) := by
    rw [Nat.card_coe_set_eq,← index_stabilizer]
    exact fun h => ho (h.trans (index_dvd_card _))
  refine ⟨fun v => f (orbit T v),?_,?_,?_⟩
  · intro v
    obtain ⟨a,ha⟩ := (hf _ (hn v)).1
    exact ⟨_,a.property,ha⟩
  · intro v a ha
    exact congrArg f (orbit_smul (⟨a,ha⟩ : T) v)
  intro g hg v
  have he := (hf _ (hn v)).2 ⟨g,hg⟩
  exact he.trans (congrArg f (smul_orbit_eq_orbit_smul T v g))

variable {u : V → V} {y : G}

omit [Finite G] [Finite V] [T.Normal] in
theorem tag_in_orbit (hu : arranged χ T L u) (hy : y ∈ T) (v : V) :
    ∃ a ∈ T, χ a v = χ y (u v) := by
  obtain ⟨a,ha,h⟩ := hu.1 v
  exact ⟨_,T.mul_mem hy ha,by rw [map_mul,← h]; rfl⟩

omit [Finite G] [Finite V] in
theorem reg_scalar {D : Weight χ T} {v : room D} (ha : commInside T)
    (hv : regPoint (here (centralPart L T) D).range v) (a : (onWeight ha D).range) :
    regPoint (here (centralPart L T) D).range (a.val v) :=
  ⟨fun h => hv.1 (a.val.injective (h.trans (map_zero _).symm)),
   fun g hg => hv.2 g (a.val.injective ((commute_apply (here_center ha L D) a g v).trans hg))⟩

theorem regular_tag (hr : r ≠ 2) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hu : arranged χ T L u) (hy : y ∈ T)
    (hk : 0 < Nat.card I) (D : Weight χ T) (f : I → room D)
    (hs : sizeInfo (Nat.card (onWeight ha D).range) (Nat.card I))
    (h4 : 4 ∣ Nat.card (fieldAt ha D) - 1)
    (hw : Nat.card I * Nat.card (onWeight ha D).range + 1 < Nat.card (room D)) :
    ∃ v : room D, regPoint (here (centralPart L T) D).range v ∧
      χ y (u v.val) = v.val ∧ ∀ i, v ≠ f i := by
  have : Nontrivial (room D) := room_nontrivial D
  have hc := here_center ha L D
  have hm := here_two (hL.to_le (show centralPart L T ≤ L from inf_le_left)) D
  have hq := weight_odd ho ha D
  have hn := (shift_count hk).trans_le hs.1
  obtain ⟨v,hv⟩ := scalar_regular (field_at ha D) hr h4 hm hc (by omega) hq
  obtain ⟨w,hb,he⟩ := many_orbits (free_on_weight ha D) hv hq hm hc hn hw I rfl f
  obtain ⟨a,hA,ea⟩ := tag_in_orbit hu hy w.val
  let b : (onWeight ha D).range := ⟨_,⟨a,hA⟩,rfl⟩
  refine ⟨_,reg_scalar ha hb b,?_,fun i => he i b⟩
  change χ y (u (χ a w.val)) = χ a w.val
  rw [hu.2.1 _ _ hA,ea]

omit [Finite G] in
theorem detected [Fintype (Weight χ T)] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ha : commInside T) (hu : arranged χ T L u) (hy : y ∈ T)
    (w : Weight χ T → V) (hw : ∀ D, w D ∈ room D) (hn : ∀ D, w D ≠ 0)
    (he : ∀ D, χ y (u (w D)) = w D)
    {g : G} (hg : g ∈ L) (h : χ g (∑ D, w D) = ∑ D, w D) : Commute g y := by
  have hmov := moved_sum ha w hw h
  let d := (g*y)⁻¹*(y*g)
  have hd : d ∈ T := by
    have ht := T.mul_mem (T.inv_mem hy) (Subgroup.Normal.conj_mem y hy g⁻¹)
    rwa [inv_inv,← mul_assoc,← mul_assoc,← mul_inv_rev,mul_assoc] at ht
  have he' : d = 1 := by
    refine seen hi hf fun D : Weight χ T => scalar_detect D hd (x:=u (w D)) ?_ ?_ ?_
    · obtain ⟨a,hat,hv⟩ := hu.1 (w D)
      rw [← hv]
      exact room_stable ha D (from_group hat) (hw D)
    · intro h0
      have hx := he D
      rw [h0,map_zero] at hx
      exact hn D hx.symm
    · apply (χ (g*y)).injective
      change (χ (g*y) * χ d) (u (w D)) = _
      rw [← map_mul,show g*y*d = y*g by unfold d; group,map_mul,map_mul]
      change χ y (χ g (u (w D))) = χ g (χ y (u (w D)))
      rw [hu.2.2 _ hg,hmov,he,he,hmov]
  exact inv_mul_eq_one.mp he'

theorem large_test (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hr : r ≠ 2) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hd : detectsAt T L) (t : I → V) (hk : 0 < Nat.card I)
    (hs : ∀ D : Weight χ T, sizeInfo (Nat.card (onWeight ha D).range) (Nat.card I))
    (h4 : ∀ D : Weight χ T, 4 ∣ Nat.card (fieldAt ha D) - 1)
    (hw : ∀ D : Weight χ T,
      Nat.card I * Nat.card (onWeight ha D).range + 1 < Nat.card (room D)) :
    test χ T L t (fun g => g = 1) := by
  classical
  let := Fintype.ofFinite (Weight χ T)
  obtain ⟨y,hy,hy'⟩ := hd
  obtain ⟨u,hu⟩ := arrange χ ho hL
  choose x hx he using fun i => decompose (T:=T) hi (t i)
  let f (D : Weight χ T) (i : I) : room D := ⟨-(x i D),(room D).neg_mem (hx i D)⟩
  choose v hv ht hne using fun D => regular_tag hr ha ho hL hu hy hk D (f D)
    (hs D) (h4 D) (hw D)
  let w D := (v D).val
  have hm (D) : w D ∈ room D := (v D).property
  have hn (D) : w D ≠ 0 := fun e => (hv D).1 (Subtype.ext e)
  refine ⟨∑ D, w D,?_,fun i g hg he' => avoid_zeros hi hf ha w hm (x i) (hx i) (he i)
    (fun D e => hne D i (Subtype.ext e)) hg he'⟩
  intro g hg e
  have hc := hy' g hg (detected hi hf ha hu hy w hm hn ht hg e)
  have hmem : g ∈ centralPart L T :=
    ⟨hg,mem_centralizer_iff.mpr (fun a h => (hc a h).eq.symm)⟩
  refine seen hi hf fun D => regular_here (hv D) hmem (fixed_weights hc D) ?_
  exact (moved_sum ha w hm e D).trans (congrArg w (fixed_weights hc D))

theorem long_test (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hr : r ≠ 2) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hd : detectsAt T L) (t : I → V) (hk : 0 < Nat.card I)
    (hs : ∀ D : Weight χ T, sizeInfo (Nat.card (onWeight ha D).range) (Nat.card I))
    (h4 : ∀ D : Weight χ T, 4 ∣ Nat.card (fieldAt ha D) - 1) :
    test χ T L t (fun g => g = 1) := by
  by_cases hw : ∀ D : Weight χ T,
      Nat.card (room D) ≤ Nat.card I * Nat.card (onWeight ha D).range + 1
  · exact small_test hi hf hr ha ho hL t hs h4 hw
  push Not at hw
  obtain ⟨D,hD⟩ := hw
  refine large_test hi hf hr ha ho hL hd t hk hs h4 fun B => ?_
  obtain ⟨he,_,he'⟩ := same_sizes hi ha B D
  rwa [he,he']

end TaggedWeights

/- ## All odd characteristics with normal abelian odd minima -/

section AllWeights

attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]
open SylowAbelian
variable {L : Subgroup G} {I : Type} [Finite I] [Finite V] [Finite G]
variable {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

omit [Finite G] [Finite V] [Finite I] [∀ i, Fact (pr i).Prime] in
theorem all_inactive (ht : ∀ i, pr i ≠ r → active (pr i) G = ⊥) :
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

abbrev alive (r : ℕ) (G : Type) [Group G] (pr : I → ℕ) :=
  {i : I // pr i ≠ r ∧ active (pr i) G ≠ ⊥}

theorem abelian_all (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hr : r ≠ 2) (hip : Function.Injective pr) (h2 : ∀ i, pr i ≠ 2)
    (hactive : abelianActive G pr r) : flexible χ (prependTwo pr) := by
  classical
  by_cases hk : Nonempty (alive r G pr)
  swap
  · exact all_inactive (fun i he => by_contra fun h => hk ⟨i,he,h⟩)
  have hk' : 0 < Nat.card (alive r G pr) := Nat.card_pos
  obtain ⟨T,hT,ha,ho,_,ht⟩ := odd_product hactive h2
  have hs (D : Weight χ T) :
      sizeInfo (Nat.card (onWeight ha D).range) (Nat.card (alive r G pr)) :=
    prime_info (q:=fun i : alive r G pr => pr i.val) (fun i => Fact.out)
      (fun i => h2 _) (hip.comp Subtype.val_injective) Nat.card_pos
      (fun i => prime_weight hi hf ha D i.property.2 (ht _ i.property.1))
  let A := ∀ D : Weight χ T, 4 ∣ Nat.card (fieldAt ha D) - 1
  refine ⟨fun i => i = none ∧ A,?_⟩
  intro P R
  obtain ⟨z,_,hz⟩ := abelian_favorable ha ho (P none) (R none)
  refine ⟨fun _ => z,?_⟩
  intro g D hd hm t u
  let s := fun i : alive r G pr => t (some i.val) - t none
  have H : test χ T (D none) s (fun a => (A → a = 1) ∧ (¬A → χ a (u none) = u none)) := by
    by_cases h : A
    · have hl : detectsAt T (D none) := by
        rw [hd none ⟨rfl,h⟩]
        exact detects_image hz (g none)
      have hp : IsPGroup 2 (D none) := by
        rw [hd none ⟨rfl,h⟩]
        exact ((P none).isPGroup.to_le (show hit (P none) (R none) z ≤ _ from inf_le_left)).map _
      obtain ⟨v,hv,hw⟩ := long_test hi hf hr ha ho hp hl s hk' hs h
      exact ⟨v,fun a ha' he => ⟨fun _ => hv a ha' he,fun h' => (h' h).elim⟩,hw⟩
    have hp : IsPGroup 2 (D none) := subminimum_p (hm none (fun e => h e.2))
    have h4 (B : Weight χ T) : ¬4 ∣ Nat.card (fieldAt ha B) - 1 := by
      intro e
      exact h fun C => by rwa [(same_sizes hi ha C B).2.1]
    obtain ⟨v,hv,hw⟩ := short_test hi hf hr ha ho hp s hk' hs h4 (u none)
    exact ⟨v,fun a ha' he => ⟨fun h' => (h h').elim,fun _ => hv a ha' he⟩,hw⟩
  obtain ⟨v,hv,hw⟩ := H
  refine ⟨v - t none,?_⟩
  intro i hi'
  cases i with
  | none =>
    rw [sub_add_cancel]
    exact ⟨fun h a ha' e => (hv a ha' e).1 h.2,fun h =>
      ⟨1,one_mem _,fun a ha' e => by rw [map_one]; exact (hv a ha' e).2 (fun b => h ⟨rfl,b⟩)⟩⟩
  | some j =>
    refine ⟨fun h => (Option.some_ne_none j h.1).elim,fun nh => ⟨1,one_mem _,?_⟩⟩
    intro a hD e
    have ha' : a ∈ active (pr j) G := subminimum_active (hm _ nh) hD
    have h1 : a = 1 := by
      by_cases h : active (pr j) G = ⊥
      · exact mem_bot.mp (h.le ha')
      apply hw ⟨j,hi',h⟩ _ (ht j hi' ha')
      rwa [show v - t none + t (some j) = v + (t (some j) - t none) by abel] at e
    rw [h1,map_one]
    rfl

theorem normal_all (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hr : r ≠ 2) (hip : Function.Injective pr) (h2 : ∀ i, pr i ≠ 2)
    (h : ∀ i, pr i ≠ r → ∃ P R : Sylow (pr i) G,
      (hit P R 1).Normal ∧ commInside (hit P R 1)) : flexible χ (prependTwo pr) :=
  abelian_all hi hf hr hip h2 (fun i he => (abelian_core_iff _).mpr (h i he))

end AllWeights

end SylowWeights

#print axioms SylowWeights.different_letters
#print axioms SylowWeights.paint
#print axioms SylowWeights.avoid_zeros
#print axioms SylowWeights.from_options
#print axioms SylowWeights.short_test
#print axioms SylowWeights.small_test
#print axioms SylowWeights.arrange
#print axioms SylowWeights.tag_in_orbit
#print axioms SylowWeights.reg_scalar
#print axioms SylowWeights.regular_tag
#print axioms SylowWeights.detected
#print axioms SylowWeights.large_test
#print axioms SylowWeights.long_test
#print axioms SylowWeights.all_inactive
#print axioms SylowWeights.abelian_all
#print axioms SylowWeights.normal_all
