import LocalFields

/-!
# Free colorings with different lists on the weight spaces
-/

namespace SylowWeights

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd SylowFailure

/- ## Arbitrary ternary lists for permutation two-groups -/

section ListsTwo

def hasThree {C : Type} (S : Set C) :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem triple_nonempty {C : Type} {S : Set C} (h : hasThree S) : S.Nonempty :=
  h.elim fun x hx => ⟨x,hx.1⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem shifted_three {y z d : V} {S : Set V} (hy : y ∈ S) (hz : z ∈ S)
    (hd : d ∈ S) (h : y+d ∈ S) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hd0 : d ≠ 0)
    (hne : y ≠ z) (hyd : y ≠ d) : hasThree (S \ {0}) := by
  by_cases hz' : z = d
  · subst z
    have h2 : d+d = 0 := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide,zero_smul]
    exact ⟨_,⟨hy,hy0⟩,_,⟨hz,hd0⟩,_,⟨h,fun e => hyd (add_right_cancel (e.trans h2.symm))⟩,
      hyd,fun e => hd0 (by simpa using e.symm),fun e => hy0 (by simpa using e.symm)⟩
  exact ⟨_,⟨hy,hy0⟩,_,⟨hz,hz0⟩,_,⟨hd,hd0⟩,hne,hyd,hz'⟩

theorem shift_zero {y z d : V} {S : Set V} (hy : y ∈ S) (hz : z ∈ S)
    (hd : 0+d ∈ S) (hy' : y+d ∈ S) (hz' : z+d ∈ S)
    (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hne : y ≠ z) (hd0 : d ≠ 0) :
    hasThree (S \ {0}) := by
  rw [zero_add] at hd
  by_cases he : y = d
  · exact shifted_three hz hy hd hz' hz0 hy0 hd0 hne.symm (he ▸ hne.symm)
  exact shifted_three hy hz hd hy' hy0 hz0 hd0 hne he

theorem six_sums {x y z d : V} {S : Set V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hx' : x+d ∈ S) (hy' : y+d ∈ S) (hz' : z+d ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hd : d ≠ 0) :
    hasThree (S \ {0}) := by
  by_cases hx0 : x = 0
  · subst x
    exact shift_zero hy hz hx' hy' hz' hxy.symm hxz.symm hyz hd
  by_cases hy0 : y = 0
  · subst y
    exact shift_zero hx hz hy' hx' hz' hx0 hyz.symm hxz hd
  by_cases hz0 : z = 0
  · subst z
    exact shift_zero hx hy hz' hx' hy' hx0 hy0 hxy hd
  exact ⟨_,⟨hx,hx0⟩,_,⟨hy,hy0⟩,_,⟨hz,hz0⟩,hxy,hxz,hyz⟩

variable {I C : Type}

theorem triple_pair (s : Finset I) (A : I → Set C)
    (ha : ∀ i, hasThree (A i)) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    hasThree (choices 2 s A) := by
  classical
  choose f hf using fun i => triple_nonempty (ha i)
  let t := (s.erase i).erase j
  let z := histogram 2 t f
  let S := {v | ∃ u : I → C, (∀ k ∈ s, u k ∈ A k) ∧ histogram 2 s u = v}
  have hm (a : C) (ha : a ∈ A i) (b : C) (hb : b ∈ A j) :
      unitColor 2 a + (unitColor 2 b + z) ∈ S := by
    let u (k : I) := if k = i then a else if k = j then b else f k
    refine ⟨u,fun k _ => ?_,?_⟩
    · by_cases hk : k = i
      · simp [u,hk,ha]
      by_cases h' : k = j
      · simp [u,h',Ne.symm hne,hb]
      simp [u,hk,h',hf]
    rw [histogram,← Finset.add_sum_erase _ _ hi,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩)]
    rw [show u i = a by simp [u],show u j = b by simp [u,Ne.symm hne]]
    apply congrArg (_ + ·)
    apply congrArg (_ + ·)
    exact Finset.sum_congr rfl fun k hk => by
      rw [show u k = f k by simp [u,(Finset.mem_erase.mp hk).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]]
  obtain ⟨a,ha₁,b,hb,c,hc,hab,hac,hbc⟩ := ha i
  obtain ⟨d,hd,e,he,_,_,hde,_⟩ := ha j
  let u := unitColor (C:=C) 2
  have hs (q : C) (hq : q ∈ A i) :
      u q + (u d + z) + (u e - u d) ∈ S := by
    rw [show u q + (u d + z) + (u e - u d) = u q + (u e + z) by abel]
    exact hm q hq e he
  exact six_sums (hm a ha₁ d hd) (hm b hb d hd) (hm c hc d hd)
    (hs a ha₁) (hs b hb) (hs c hc)
    (fun e => unitColor_inj.ne hab (add_right_cancel e))
    (fun e => unitColor_inj.ne hac (add_right_cancel e))
    (fun e => unitColor_inj.ne hbc (add_right_cancel e))
    (sub_ne_zero.mpr (unitColor_inj.ne hde.symm))

variable {G : Type} [Group G] [MulAction G I]

theorem triple_block [Finite I] (A : I → Set C) (ha : ∀ i, hasThree (A i))
    (b : CentralOrbits G I) : hasThree (choices 2 (centerBlock b) A) := by
  have hi : b.out ∈ centerBlock b := mem_centerBlock.mpr (Quotient.out_eq b)
  by_cases h : ∀ j ∈ centerBlock b, j = b.out
  · rw [show centerBlock b = {b.out} from Finset.ext fun i => ⟨fun hc =>
      Finset.mem_singleton.mpr (h i hc), fun hc => (Finset.mem_singleton.mp hc).symm ▸ hi⟩]
    obtain ⟨a,ha₁,c,hc,d,hd,hac,had,hcd⟩ := ha b.out
    exact ⟨_,histogram_one A a ha₁,_,histogram_one A c hc,_,histogram_one A d hd,
      unitColor_inj.ne hac,unitColor_inj.ne had,unitColor_inj.ne hcd⟩
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  exact triple_pair _ _ ha hj hi hne

theorem ternary_lists [Finite G] [Finite I] (hG : IsPGroup 2 G)
    (A : I → Set C) (ha : ∀ i, hasThree (A i)) :
    ∃ f : I → C, (∀ i, f i ∈ A i) ∧ ∀ g : G, (∀ i, f (g • i) = f i) → ∀ i : I, g • i = i := by
  classical
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G I C with
  | ind n ih =>
    rcases subsingleton_or_nontrivial G with h0|h0
    · choose f hf using fun i => triple_nonempty (ha i)
      exact ⟨f,hf,fun g _ i => by rw [Subsingleton.elim g 1,one_smul]⟩
    have := hG.center_nontrivial
    have lt : Nat.card (G ⧸ center G) < n := by
      rw [← hn,← index_eq_card]
      calc
        _ < (center G).index * Nat.card (center G) := by
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
            (Finite.one_lt_card (α:=center G)) (center G).index_pos
        _ = _ := (center G).index_mul_card
    let := centralAction G I
    exact histogram_lift hG A
      (ih _ lt (hG.to_quotient (center G)) _ (triple_block A ha) rfl)

end ListsTwo

/- ## Three local orbits avoiding forbidden values -/

section LocalChoice

open SylowAbelian
attribute [local instance] SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {V : Type} [AddCommGroup V] [Module (ZMod r) V]
   {I : Type} [Finite I] {A M : Subgroup (V ≃ₗ[ZMod r] V)}

def options (M : Subgroup (V ≃ₗ[ZMod r] V)) (f : I → V) (U : M → Prop) :=
  ∃ v : Fin 3 → V, (∀ i, v i ≠ 0) ∧ (∀ i j, v i ≠ f j) ∧
    (∀ i j (g : M), g.val (v i) = v j → i = j) ∧
    ∀ i (g : M), g.val (v i) = v i → U g

theorem option_count {X : Type} [Finite X] (v : X → V) (f : I → V) (U : M → Prop)
    (hn : ∀ i, v i ≠ 0) (hi : ∀ i j (g : M), g.val (v i) = v j → i = j)
    (hu : ∀ i (g : M), g.val (v i) = v i → U g)
    (h : Nat.card I + 3 ≤ Nat.card X ∨ (3 ≤ Nat.card X ∧ ∀ i j, v i ≠ f j)) :
    options M f U := by
  classical
  let B := {x : X | ∃ i, v x = f i}
  have hb : B.ncard + 3 ≤ Nat.card X := by
    rcases h with hh|⟨hh,he⟩
    · choose i e using fun x : B => x.property
      have hin : Function.Injective i := by
        intro x y h'
        exact Subtype.ext (hi _ _ 1 ((e x).trans ((congrArg f h').trans (e y).symm)))
      rw [← Nat.card_coe_set_eq]
      exact (Nat.add_le_add_right (Nat.card_le_card_of_injective _ hin) _).trans hh
    have hz : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨i,hx⟩ => he _ i hx
    simpa only [hz,Set.ncard_empty,zero_add] using hh
  let := Fintype.ofFinite ↥(Bᶜ)
  have hc : Fintype.card (Fin 3) ≤ Fintype.card ↥(Bᶜ) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_compl]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun i => v (e i).val,fun i => hn _,fun i j h => (e i).property ⟨j,h⟩,
    fun i j g h => e.injective (Subtype.ext (hi _ _ g h)),fun i => hu _⟩

theorem regular_options (f : I → V) (h : palettes M (Nat.card I)) :
    options M f (fun m => m = 1) := by
  obtain ⟨v,hv,hi⟩ := h
  refine option_count v f _ (fun i => (hv i).1) hi (fun i => (hv i).2) (.inl ?_)
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]
  omega

theorem distinct_central (ha : separates A) (ho : ¬2 ∣ Nat.card A)
    (hm : IsPGroup 2 M) (h : centralizes A M) {w : V} (hw : w ≠ 0)
    (a b : A) (g : M) (he : g.val (a.val w) = b.val w) : a = b := by
  let x := a⁻¹*b
  have hx : x.val w = g.val w := by
    change a.val.symm (b.val w) = _
    rw [← he,← commute_apply h,LinearEquiv.symm_apply_apply]
  have hs (m : ℕ) : (x^m).val w = (g^m).val w := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ]
      change x.val ((x^m).val w) = (g^m).val (g.val w)
      rw [ih,← hx,commute_apply h]
  obtain ⟨n,hn⟩ := hm g
  have hpow := hs (2^n)
  rw [hn] at hpow
  exact inv_mul_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left n)
    (orderOf_dvd_iff_pow_eq_one.mpr (ha _ w hw hpow)) (orderOf_dvd_natCard x)))

theorem positive_negative (hr : r ≠ 2) (ha : separates A) (ho : ¬2 ∣ Nat.card A)
    {w : V} (hw : w ≠ 0) (a b : A) : a.val (-w) ≠ b.val w := by
  intro he
  let x := b⁻¹*a
  have hx : x.val (-w) = w := by
    change b.val.symm (a.val (-w)) = w
    rw [he,LinearEquiv.symm_apply_apply]
  have h : x^2 = 1 := by
    apply ha _ _ hw
    rw [sq]
    change x.val (x.val w) = w
    have he' : x.val w = -w := by rw [map_neg] at hx; exact (neg_neg _).symm.trans (congrArg Neg.neg hx)
    rw [he',hx]
  have h1 : x = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho)
    (orderOf_dvd_iff_pow_eq_one.mpr h) (orderOf_dvd_natCard x))
  have hn : (2 : ZMod r) ≠ 0 := by
    have hv : ¬r ∣ 2 := (Nat.dvd_prime Nat.prime_two).not.mpr
      (not_or.mpr ⟨(Fact.out : r.Prime).ne_one,hr⟩)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 r).mp hv
  apply (smul_ne_zero hn hw)
  rw [h1] at hx
  change -w = w at hx
  rw [two_smul]
  exact (congrArg (· + w) hx.symm).trans (neg_add_cancel w)

theorem central_options [Finite V] [Nontrivial V] (hr : r ≠ 2) (ha : separates A)
    (ho : ¬2 ∣ Nat.card A) (hm : IsPGroup 2 M) (h : centralizes A M)
    (hk : 0 < Nat.card I) (hs : sizeInfo (Nat.card A) (Nat.card I)) (f : I → V) (t : V) :
    options M f (fun g => g.val t = t) := by
  have size := (shift_count hk).trans_le hs.1
  have small : 3 ≤ Nat.card A := by omega
  obtain ⟨w,hw,ht⟩ : ∃ w : V, w ≠ 0 ∧ ∀ g : M, g.val w = w → g.val t = t := by
    by_cases h0 : t = 0
    · obtain ⟨w,hw⟩ := exists_ne (0 : V)
      exact ⟨_,hw,fun g _ => by rw [h0,map_zero]⟩
    exact ⟨_,h0,fun _ => id⟩
  have use (u : V) (hu : u ≠ 0) (hu' : ∀ g : M, g.val u = u → g.val t = t)
      (hn : Nat.card I + 3 ≤ Nat.card A ∨ ∀ (a : A) (i : I), a.val u ≠ f i) :
      options M f (fun g => g.val t = t) := by
    refine option_count (fun a : A => a.val u) f _ (fun a => ?_)
      (distinct_central ha ho hm h hu) (fun a g eg => ?_) (hn.imp_right fun hz => ⟨small,hz⟩)
    · exact fun e => hu (a.val.injective (e.trans (map_zero _).symm))
    exact hu' g (a.val.injective ((commute_apply h a g u).trans eg))
  rcases subsingleton_or_nontrivial I with h₀|h₀
  · by_cases he : ∀ (a : A) (i : I), a.val w ≠ f i
    · exact use w hw ht (Or.inr he)
    push Not at he
    obtain ⟨b,i,he⟩ := he
    refine use (-w) (neg_ne_zero.mpr hw) (fun g h' => ht g (by simpa using h')) (.inr ?_)
    intro a j
    rw [Subsingleton.elim j i,← he]
    exact positive_negative hr ha ho hw a b
  have := Finite.one_lt_card (α:=I)
  exact use w hw ht (Or.inl (by omega))

end LocalChoice

/- ## Local stabilizers on a weight -/

section LocalAction

attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]
open SylowAbelian
variable {L : Subgroup G}

omit [T.Normal] in
theorem central_algebra {g : G} (hc : ∀ t ∈ T, Commute g t)
    {a : Module.End (ZMod r) V} (ha : a ∈ generated χ T) : conjugate χ g a = a := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨t,rfl⟩
    change conjugate χ g (operatorMap χ t.val) = _
    rw [conjugate_generator,(hc _ t.property).eq,mul_inv_cancel_right]
    rfl
  · exact fun _ => AlgEquiv.commutes _ _
  · intro x y _ _ h k
    rw [map_add,h,k]
  intro x y _ _ h k
  rw [map_mul,h,k]

theorem fixed_weights {g : G} (hc : ∀ t ∈ T, Commute g t) (D : Weight χ T) : g • D = D := by
  have hs : D.val ⊆ (g • D).val := by
    intro a ha
    change conjugate χ g⁻¹ a ∈ D.val
    rwa [central_algebra (χ:=χ) (fun t ht => (hc t ht).inv_left) (room_bound D ha)]
  exact Subtype.ext (Set.Subset.antisymm (D.property.2 (g • D).property.1 hs) hs)

abbrev hereGroup (L : Subgroup G) (D : Weight χ T) := L ⊓ stabilizer G D

def here (L : Subgroup G) (D : Weight χ T) :
    Linear (ZMod r) (hereGroup L D) (room D) where
  toFun g := shiftBetween (g:=g.val) (D:=D) (B:=D) g.property.2
  map_one' := LinearEquiv.ext fun x => Subtype.ext (show χ 1 x.val = _ by rw [map_one]; rfl)
  map_mul' g h := LinearEquiv.ext fun x => Subtype.ext
    (show χ (g.val*h.val) x.val = _ by rw [map_mul]; rfl)

theorem here_normal (ha : commInside T) (L : Subgroup G) (D : Weight χ T) :
    respectsGroup (onWeight ha D).range (here L D).range := by
  rintro ⟨_,g,rfl⟩ ⟨_,a,rfl⟩
  refine ⟨⟨_,Subgroup.Normal.conj_mem _ a.property g.val⟩,?_⟩
  apply LinearEquiv.ext
  intro w
  apply Subtype.ext
  change χ (g.val*a.val*g.val⁻¹) w.val =
    χ g.val (χ a.val (χ g.val⁻¹ w.val))
  rw [map_mul,map_mul]
  rfl

theorem here_center (ha : commInside T) (L : Subgroup G) (D : Weight χ T) :
    centralizes (onWeight ha D).range (here (centralPart L T) D).range := by
  rintro ⟨_,a,rfl⟩ ⟨_,g,rfl⟩
  apply LinearEquiv.ext
  intro w
  apply Subtype.ext
  change (χ a.val * χ g.val) w.val = (χ g.val * χ a.val) w.val
  rw [← map_mul,← map_mul,mem_centralizer_iff.mp g.property.1.2 _ a.property]

theorem here_two (hL : IsPGroup 2 L) (D : Weight χ T) : IsPGroup 2 (here L D).range :=
  (hL.to_le (show hereGroup L D ≤ L from inf_le_left)).of_surjective _
    (here L D).rangeRestrict_surjective

theorem regular_here {D : Weight χ T} {v : room D}
    (hv : regPoint (here L D).range v) {g : G} (hl : g ∈ L) (hd : g • D = D)
    (he : χ g v.val = v.val) : ∀ w ∈ room D, χ g w = w := by
  let x : hereGroup L D := ⟨g,hl,hd⟩
  have h : here L D x = 1 := congrArg Subtype.val (hv.2 ⟨_,x,rfl⟩ (Subtype.ext he))
  exact fun w hw => congrArg Subtype.val (DFunLike.congr_fun h (⟨w,hw⟩ : room D))

end LocalAction

end SylowWeights

#print axioms SylowWeights.triple_nonempty
#print axioms SylowWeights.shifted_three
#print axioms SylowWeights.shift_zero
#print axioms SylowWeights.six_sums
#print axioms SylowWeights.triple_pair
#print axioms SylowWeights.triple_block
#print axioms SylowWeights.ternary_lists
#print axioms SylowWeights.option_count
#print axioms SylowWeights.regular_options
#print axioms SylowWeights.distinct_central
#print axioms SylowWeights.positive_negative
#print axioms SylowWeights.central_options
#print axioms SylowWeights.central_algebra
#print axioms SylowWeights.fixed_weights
#print axioms SylowWeights.here_normal
#print axioms SylowWeights.here_center
#print axioms SylowWeights.here_two
#print axioms SylowWeights.regular_here
