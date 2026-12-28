import PairTorsion

/-!
# The unbounded abelian-core case in characteristic five

A second proof, avoiding semilinear classification. Cover all numbers
of relevant primes, ranks, exponents and degrees. The acting group can
be nonsolvable.
-/

namespace SylowAbelian

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd

/- ## A lower bound for regular choices modulo a fixed-point-free group -/

abbrev GL5 (W : Type) [AddCommGroup W] [Module (ZMod 5) W] := W ≃ₗ[ZMod 5] W

section ManyOrbits

attribute [local instance] SylowOdd.finiteTransform
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Finite W]

def separates (A : Subgroup (W ≃ₗ[K] W)) :=
  ∀ a : A, ∀ w : W, w ≠ 0 → a.val w = w → a = 1

def regPoint (C : Subgroup (W ≃ₗ[K] W)) (w : W) :=
  w ≠ 0 ∧ ∀ c : C, c.val w = w → c = 1

def centralizes (A C : Subgroup (W ≃ₗ[K] W)) :=
  ∀ (a : A) (c : C), Commute a.val c.val

def plentiful (A C : Subgroup (W ≃ₗ[K] W)) (k : ℕ) :=
  ∀ (I : Type) [Finite I], Nat.card I = k → ∀ f : I → W,
    ∃ v : W, regPoint C v ∧ ∀ i (a : A), a.val v ≠ f i

variable {A C : Subgroup (W ≃ₗ[K] W)} {v w : W} {k : ℕ}

omit [Finite W] in
theorem separates_eq (ha : separates A) (hw : w ≠ 0)
    {a b : A} (he : a.val w = b.val w) : a = b := by
  apply inv_mul_eq_one.mp
  apply ha _ w hw
  change a.val.symm (b.val w) = w
  rw [← he,LinearEquiv.symm_apply_apply]

omit [Finite W] in
theorem reg_move (hv : regPoint C v) (c : C) : regPoint C (c.val v) := by
  refine ⟨fun h => hv.1 (c.val.injective (h.trans (map_zero _).symm)),fun d hd => ?_⟩
  have h := hv.2 (c⁻¹*(d*c)) (show c.val.symm (d.val (c.val v)) = v by
    rw [hd,LinearEquiv.symm_apply_apply])
  exact mul_right_cancel ((inv_mul_eq_one.mp h).symm.trans (one_mul _).symm)

omit [Finite W] in
theorem independent_orbits (hv : regPoint C v) (ho : ¬2 ∣ Nat.card A)
    (hc : IsPGroup 2 C) (h : centralizes A C)
    {a b : A} {c d : C} (he : a.val (c.val v) = b.val (d.val v)) : c = d := by
  let x := b⁻¹*a
  let g := d*c⁻¹
  have ht : x.val (c.val v) = g.val (c.val v) := by
    change b.val.symm (a.val (c.val v)) = d.val (c.val.symm (c.val v))
    rw [he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  have hs (m : ℕ) : (x^m).val (c.val v) = (g^m).val (c.val v) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ]
      change x.val ((x^m).val (c.val v)) = (g^m).val (g.val (c.val v))
      rw [ih,← ht]
      exact congrArg (fun u : (W ≃ₗ[K] W) => u (c.val v)) (h x (g^m)).eq
  have hs' := hs (Nat.card A)
  rw [pow_card_eq_one'] at hs'
  have hh : g^Nat.card A = 1 := (reg_move hv c).2 _ hs'.symm
  obtain ⟨n,hn⟩ := hc g
  have hz : g = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left n)
    (orderOf_dvd_iff_pow_eq_one.mpr hn) (orderOf_dvd_iff_pow_eq_one.mpr hh))
  exact (mul_inv_eq_one.mp hz).symm

omit [Finite W] in
theorem few_symmetries (hv : regPoint C v) (ho : ¬2 ∣ Nat.card A)
    (hc : IsPGroup 2 C) (h : centralizes A C)
    {I : Type} [Finite I] {f : I → W}
    (ht : ∀ u : W, regPoint C u → ∃ i, ∃ a : A, a.val u = f i) : Nat.card C ≤ Nat.card I := by
  choose i a hi using fun c => ht _ (reg_move hv c)
  apply Nat.card_le_card_of_injective i
  exact fun c d e => independent_orbits hv ho hc h ((hi c).trans ((congrArg f e).trans (hi d).symm))

omit [Finite W] in
theorem commute_apply (h : centralizes A C) (a : A) (c : C) (w : W) :
    a.val (c.val w) = c.val (a.val w) :=
  congrArg (fun u : (W ≃ₗ[K] W) => u w) (h a c).eq

omit [Finite W] in
theorem one_fixed_sum (ha : separates A) (h : centralizes A C) (hv : regPoint C v)
    {g : C} (hg : g ≠ 1) {a b : A}
    (h1 : g.val (v + a.val w) = v + a.val w)
    (h2 : g.val (v + b.val w) = v + b.val w) : a = b := by
  have ht (x : A) (hx : g.val (v + x.val w) = v + x.val w) :
      x.val (g.val w - w) = v - g.val v := by
    rw [map_add,← commute_apply h] at hx
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using hx)
  have hne : g.val w - w ≠ 0 := by
    intro he
    have h1' := ht a h1
    rw [he,map_zero] at h1'
    exact hg (hv.2 _ (sub_eq_zero.mp h1'.symm).symm)
  exact separates_eq ha hne ((ht a h1).trans (ht b h2).symm)

omit [Finite W] in
theorem different_orbits (ha : separates A) (h : centralizes A C) (hv : regPoint C v)
    (hw : w ≠ 0) {c : C} (hc : c ≠ 1) (hcw : c.val w = w)
    {a b x y : A} (he : x.val (v + a.val w) = y.val (v + b.val w)) : a = b := by
  have ht (t : A) : c.val (v + t.val w) - (v + t.val w) = c.val v - v := by
    rw [map_add,← commute_apply h,hcw]
    abel
  have hxy : x = y := by
    refine separates_eq ha (show c.val v - v ≠ 0 from fun he => hc (hv.2 _ (sub_eq_zero.mp he))) ?_
    calc
      _ = c.val (x.val (v + a.val w)) - x.val (v + a.val w) := by
        rw [← ht a,map_sub,commute_apply h]
      _ = _ := by rw [he,← ht b,map_sub,commute_apply h]
  subst y
  exact separates_eq ha hw (add_left_cancel (x.val.injective he))

theorem all_regular_if_few (ha : separates A) (hv : regPoint C v) (ho : ¬2 ∣ Nat.card A)
    (hc : IsPGroup 2 C) (h : centralizes A C)
    {I : Type} [Finite I] {f : I → W} (hk : 2 * Nat.card I < Nat.card A)
    (ht : ∀ u : W, regPoint C u → ∃ i, ∃ a : A, a.val u = f i)
    (hw : w ≠ 0) : regPoint C w := by
  classical
  refine ⟨hw,fun c hcw => ?_⟩
  by_contra hne
  have hm := few_symmetries hv ho hc h ht
  let test (a : A) (u : C ⊕ I) : Prop := match u with
    | .inl g => g ≠ 1 ∧ g.val (v+a.val w) = v+a.val w
    | .inr i => ∃ x : A, x.val (v+a.val w) = f i
  have step (a : A) : ∃ u, test a u := by
    by_cases h0 : v+a.val w = 0
    · exact ⟨Sum.inl c,hne,by rw [h0,map_zero]⟩
    by_cases hr : regPoint C (v+a.val w)
    · obtain ⟨i,hi⟩ := ht _ hr
      exact ⟨Sum.inr i,hi⟩
    obtain ⟨g,hg,hg'⟩ := not_forall.mp (fun e => hr ⟨h0,e⟩) |>.imp
      (fun g e => not_imp.mp e)
    exact ⟨Sum.inl g,hg',hg⟩
  choose u hu using step
  have inj : Function.Injective u := by
    intro a b he
    have h1 := hu a
    have h2 := hu b
    rw [he] at h1
    generalize u b = z at h1 h2
    cases z with
    | inl g => exact one_fixed_sum ha h hv h1.1 h1.2 h2.2
    | inr i =>
      obtain ⟨x,hx⟩ := h1
      obtain ⟨y,hy⟩ := h2
      exact different_orbits ha h hv hw hne hcw (hx.trans hy.symm)
  have hcard := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_sum] at hcard
  omega

/-- Unless the odd action fills the space to within k orbits, one
can prescribe k forbidden orbits and still find a regular vector. -/
theorem many_orbits (ha : separates A) (hv : regPoint C v) (ho : ¬2 ∣ Nat.card A)
    (hc : IsPGroup 2 C) (h : centralizes A C)
    (hk : 2*k < Nat.card A) (hw : k * Nat.card A + 1 < Nat.card W) :
    plentiful A C k := by
  classical
  intro I _ hi f
  by_contra! ht
  have hu : ∀ u : W, regPoint C u → ∃ i, ∃ a : A, a.val u = f i := ht
  rw [← hi] at hk hw
  let t : (I × A) ⊕ Unit → W := fun z => match z with
    | Sum.inr _ => 0
    | Sum.inl (i,a) => a.val.symm (f i)
  have hs : Function.Surjective t := by
    intro w
    by_cases h0 : w = 0
    · exact ⟨Sum.inr (),h0.symm⟩
    obtain ⟨i,a,ha'⟩ := hu w (all_regular_if_few ha hv ho hc h hk hu h0)
    exact ⟨Sum.inl (i,a),(congrArg a.val.symm ha'.symm).trans (a.val.symm_apply_apply _)⟩
  have hd := Nat.card_le_card_of_surjective _ hs
  rw [Nat.card_sum,Nat.card_prod,show Nat.card Unit = 1 from Nat.card_unique] at hd
  exact hw.not_ge hd

end ManyOrbits

/- ## Independence of maps with distinct induced automorphisms -/

section Twists

attribute [local instance] SylowOdd.finiteTransform
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Finite W]
variable {A M : Subgroup (W ≃ₗ[K] W)} {I : Type}

omit [Finite W] in
/-- The terms transform by different automorphisms of an abelian
group acting freely off zero. They need not be linear or invertible. -/
theorem twist_sum (ha : separates A) (hc : centralizes A A)
    {σ : I → A → A} (hi : Function.Injective σ) (s : Finset I)
    (u : I → W → W) (ht : ∀ i (a : A) w, u i (a.val w) = (σ i a).val (u i w))
    (hs : ∀ w, ∑ i ∈ s, u i w = 0) : ∀ i ∈ s, ∀ w, u i w = 0 := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert j s hj ih =>
    have vanish (i : I) (h : i ∈ s) (w : W) : u i w = 0 := by
      have hne : i ≠ j := fun he => hj (he ▸ h)
      obtain ⟨a,hd⟩ := Function.ne_iff.mp (hi.ne hne)
      let r (l : I) (v : W) := (σ l a).val (u l v) - (σ j a).val (u l v)
      have h1 (l : I) (b : A) (v : W) : r l (b.val v) = (σ l b).val (r l v) := by
        unfold r
        rw [ht,map_sub,commute_apply hc (σ l a),commute_apply hc (σ j a)]
      have h2 (v : W) : ∑ l ∈ s, r l v = 0 := by
        have h3 : ∑ l ∈ insert j s, r l v = 0 := by
          calc
            _ = (∑ l ∈ insert j s, u l (a.val v)) - (σ j a).val (∑ l ∈ insert j s, u l v) := by
              rw [map_sum,← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun l _ => by rw [ht]
            _ = 0 := by rw [hs,hs,map_zero,sub_zero]
        rwa [Finset.sum_insert hj,show r j v = 0 from sub_self _,zero_add] at h3
      by_contra hw
      exact hd (separates_eq ha hw (sub_eq_zero.mp (ih r h1 h2 i h w)))
    intro i h w
    rcases Finset.mem_insert.mp h with rfl|h
    · have he := hs w
      rwa [Finset.sum_insert hj,Finset.sum_eq_zero (fun l hl => vanish l hl w),add_zero] at he
    exact vanish i h w

attribute [local instance] SylowOdd.finiteEnd

theorem twist_bound [Finite I] (ha : separates A) (hc : centralizes A A)
    {σ : I → A → A} (hi : Function.Injective σ)
    (g : I → (W ≃ₗ[K] W)) (hg : ∀ i (a : A) w, g i (a.val w) = (σ i a).val (g i w)) :
    Nat.card A ^ Nat.card I ≤ Nat.card W ^ Module.finrank K W := by
  classical
  let := Fintype.ofFinite I
  let code (c : I → A) : Module.End K W :=
    ∑ i, (c i).val.toLinearMap * (g i).toLinearMap
  have hf : Function.Injective code := by
    intro c d he
    let u (i : I) (w : W) := (c i).val (g i w) - (d i).val (g i w)
    have ht (i : I) (a : A) (w : W) : u i (a.val w) = (σ i a).val (u i w) := by
      unfold u
      rw [hg,map_sub,commute_apply hc (c i),commute_apply hc (d i)]
    have hh (w : W) : ∑ i, u i w = 0 := by
      have h := DFunLike.congr_fun he w
      unfold code at h
      rw [LinearMap.sum_apply,LinearMap.sum_apply] at h
      exact (Finset.sum_sub_distrib ..).trans (sub_eq_zero.mpr h)
    funext i
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨w,rfl⟩ := (g i).surjective x
    exact sub_eq_zero.mp (twist_sum ha hc hi _ u ht hh i (Finset.mem_univ _) w)
  have hb := Nat.card_le_card_of_injective code hf
  rw [Nat.card_fun,Module.natCard_eq_pow_finrank (K:=K) (V:=Module.End K W),
    Module.finrank_linearMap,pow_mul] at hb
  rwa [Module.natCard_eq_pow_finrank (K:=K) (V:=W)]

def respectsGroup (A M : Subgroup (W ≃ₗ[K] W)) :=
  ∀ (m : M) (a : A), m.val * a.val * m.val⁻¹ ∈ A

def conjugation (h : respectsGroup A M) : M →* Equiv.Perm A where
  toFun m := {
    toFun a := ⟨_,h m a⟩
    invFun a := ⟨_,h m⁻¹ a⟩
    left_inv a := Subtype.ext (by
      change m.val⁻¹ * (m.val * a.val * m.val⁻¹) * m.val⁻¹⁻¹ = a.val
      group)
    right_inv a := Subtype.ext (by
      change m.val * (m.val⁻¹ * a.val * m.val⁻¹⁻¹) * m.val⁻¹ = a.val
      group) }
  map_one' := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change 1*a.val*1⁻¹ = a.val
    group
  map_mul' u v := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change u.val*v.val*a.val*(u.val*v.val)⁻¹ = u.val*(v.val*a.val*v.val⁻¹)*u.val⁻¹
    group

omit [Finite W] in
theorem conjugates_apply (h : respectsGroup A M) (m : M) (a : A) (w : W) :
    m.val (a.val w) = ((conjugation h m) a).val (m.val w) := by
  change (m.val * a.val) w = (m.val * a.val * m.val⁻¹ * m.val) w
  rw [inv_mul_cancel_right]

theorem action_count (ha : separates A) (hc : centralizes A A) (h : respectsGroup A M)
    (hn : 1 < Nat.card A) (hw : Nat.card W < Nat.card A ^ 2) :
    Nat.card (conjugation h).range ≤ 2 * Module.finrank K W := by
  let β := conjugation h
  choose g hg using fun y : β.range => y.property
  let σ : β.range → A → A := fun y => y.val
  have hi : Function.Injective σ :=
    fun x y he => Subtype.ext (Equiv.ext (congrFun he))
  have hr (y : β.range) (a : A) (w : W) : (g y).val (a.val w) = (σ y a).val ((g y).val w) := by
    rw [conjugates_apply h,show conjugation h (g y) = y.val from hg y]
  have ht := (twist_bound ha hc hi (fun i => (g i).val) hr).trans (Nat.pow_le_pow_left hw.le _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right hn] at ht
  exact ht

theorem central_free (ha : separates A) (hw : Nat.card W < Nat.card A ^ 2)
    {g : (W ≃ₗ[K] W)} (hc : ∀ a : A, Commute a.val g)
    {v : W} (hv : v ≠ 0) (hg : g v = v) : g = 1 := by
  by_contra hn
  have hm : ¬∀ w, g w = w := fun h => hn (LinearEquiv.ext h)
  obtain ⟨w,h⟩ := not_forall.mp hm
  let u : A × A → W := fun z => z.1.val w + z.2.val v
  have he (z) : g (u z) - u z = z.1.val (g w - w) := by
    have hc' (a : A) (x) : g (a.val x) = a.val (g x) :=
      congrArg (fun t : (W ≃ₗ[K] W) => t x) (hc a).symm.eq
    unfold u
    rw [map_add,hc',hc',hg,map_sub]
    abel
  have hi : Function.Injective u := by
    intro a b e
    have h1 : a.1 = b.1 := separates_eq ha (sub_ne_zero.mpr h)
      (by rw [← he,← he,e])
    refine Prod.ext h1 (separates_eq ha hv ?_)
    unfold u at e
    rw [h1] at e
    exact add_left_cancel e
  have hsize := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,← sq] at hsize
  exact hw.not_ge hsize

theorem kernel_bound [Nontrivial W] (ha : separates A) (ho : ¬2 ∣ Nat.card A)
    (h : respectsGroup A M) (hm : IsPGroup 2 M)
    (hw : Nat.card W < Nat.card A ^ 2) {k : ℕ} (hk : Nat.card W ≤ k*Nat.card A + 1) :
    Nat.card (conjugation h).ker ≤ k := by
  classical
  let C := (conjugation h).ker.map M.subtype
  have hc : IsPGroup 2 C := (hm.to_subgroup _).map _
  have ht : centralizes A C := by
    rintro a ⟨_,m,hm',rfl⟩
    have h1 : (conjugation h m) a = a := DFunLike.congr_fun (MonoidHom.mem_ker.mp hm') a
    exact (mul_inv_eq_iff_eq_mul.mp
      (show m.val*a.val*m.val⁻¹ = a.val from congrArg Subtype.val h1)).symm
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have hv' : regPoint C v := ⟨hv,fun c hc =>
    Subtype.ext (central_free ha hw (fun a => ht a c) hv hc)⟩
  let E := ({0} : Set W)ᶜ
  let u : C × A → E := fun z => ⟨z.2.val (z.1.val v),fun h' =>
    (reg_move hv' z.1).1 (z.2.val.injective ((show z.2.val (z.1.val v) = 0 from h').trans
      (map_zero _).symm))⟩
  have hi : Function.Injective u := by
    intro x y e
    have he : x.2.val (x.1.val v) = y.2.val (y.1.val v) := congrArg Subtype.val e
    have h1 := independent_orbits hv' ho hc ht he
    refine Prod.ext h1 (separates_eq ha (reg_move hv' y.1).1 ?_)
    rwa [h1] at he
  have he := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,show Nat.card C = _ from Subgroup.card_map_of_injective
    (K:=(conjugation h).ker) M.subtype_injective,Nat.card_coe_set_eq,
    Set.ncard_compl,Set.ncard_singleton] at he
  exact Nat.le_of_mul_le_mul_right (he.trans (by omega)) Nat.card_pos

theorem normalizer_size [Nontrivial W] (ha : separates A) (hc : centralizes A A)
    (ho : ¬2 ∣ Nat.card A) (h : respectsGroup A M) (hm : IsPGroup 2 M)
    (hn : 1 < Nat.card A) (hw : Nat.card W < Nat.card A ^ 2)
    {k : ℕ} (hk : Nat.card W ≤ k*Nat.card A + 1) :
    Nat.card M ≤ k*(2*Module.finrank K W) := by
  rw [← Subgroup.card_ker_mul_card_range (conjugation h)]
  exact Nat.mul_le_mul (kernel_bound ha ho h hm hw hk) (action_count ha hc h hn hw)

theorem fixed_square (ha : separates A) (h : respectsGroup A M)
    (hw : Nat.card W < Nat.card A ^ 2) (g : (W ≃ₗ[K] W)) (hg : g ∈ M) (hn : g ≠ 1) :
    Nat.card {x : W | g x = x} ^ 2 ≤ Nat.card W := by
  let X := {x : W | g x = x}
  suffices hh : ∃ a : A, Function.Injective (fun z : X × X => z.1.val + a.val z.2.val) by
    obtain ⟨a,ha⟩ := hh
    rw [sq,← Nat.card_prod]
    exact Nat.card_le_card_of_injective _ ha
  by_cases hc : ∀ a : A, Commute a.val g
  · have hz (v : X) : v.val = 0 := by
      by_contra he
      exact hn (central_free ha hw hc he v.property)
    exact ⟨1,fun x y _ => Prod.ext (Subtype.ext ((hz _).trans (hz _).symm))
      (Subtype.ext ((hz _).trans (hz _).symm))⟩
  obtain ⟨a,he⟩ := not_forall.mp hc
  let m : M := ⟨g,hg⟩
  let b := (conjugation h m) a
  have hne : a ≠ b := by
    intro e
    exact he (mul_inv_eq_iff_eq_mul.mp
      (show g*a.val*g⁻¹ = a.val from congrArg Subtype.val e.symm)).symm
  refine ⟨a,?_⟩
  intro x y hx
  have hs : a.val (x.2.val-y.2.val) = y.1.val-x.1.val := by
    rw [map_sub,sub_eq_sub_iff_add_eq_add,add_comm]
    exact hx
  have hx' : x.2 = y.2 := by
    apply Subtype.ext
    by_contra ht
    refine hne (separates_eq ha (sub_ne_zero.mpr ht) ?_)
    have hu : g (x.2.val - y.2.val) = x.2.val - y.2.val := by
      rw [map_sub,show g _ = _ from x.2.property,show g _ = _ from y.2.property]
    have hu' := conjugates_apply h m a (x.2.val-y.2.val)
    change g (a.val _) = b.val (g _) at hu'
    rw [hs,hu,map_sub,show g _ = _ from y.1.property,show g _ = _ from x.1.property] at hu'
    exact hs.trans hu'
  change x.1.val + a.val x.2.val = y.1.val + a.val y.2.val at hx
  rw [hx'] at hx
  exact Prod.ext (Subtype.ext (add_right_cancel hx)) hx'

end Twists

/- ## Regular vectors on a small block in three disjoint collections -/

section ManyColors

attribute [local instance] SylowOdd.finiteTransform
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Finite W]
variable {A M : Subgroup (W ≃ₗ[K] W)} {I : Type}

theorem square_room (n : ℕ) (hn : 5 ≤ n) :
    9*n ≤ Nat.sqrt (5^n) ∧ 8*(n*(n-1)) < 3*Nat.sqrt (5^n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have : 55 ≤ Nat.sqrt (5^5) := Nat.le_sqrt.mpr (by decide)
    omega
  | succ n hn ih =>
    have hs : 2 * Nat.sqrt (5^n) ≤ Nat.sqrt (5^(n+1)) := by
      rw [Nat.le_sqrt,pow_succ]
      nlinarith [Nat.sqrt_le (5^n)]
    have ht := Nat.mul_le_mul_left n (show n+1 ≤ 2*(n-1) by omega)
    rw [Nat.add_sub_cancel]
    constructor
    · omega
    nlinarith [ih.2]

theorem enough_room {k n m : ℕ} (hk : 4 ≤ k) (hn : k < n) (hm : m ≤ k*(2*n)) :
    m*(Nat.sqrt (5^n) + 3*(k+1)) < 5^n := by
  obtain ⟨h1,h2⟩ := square_room n (by omega)
  have h3 := Nat.mul_le_mul_right (2*n) (show k ≤ n-1 by omega)
  have hs : 4*m < 3 * Nat.sqrt (5^n) := by nlinarith
  have ht : 3*(Nat.sqrt (5^n) + 3*(k+1)) ≤ 4 * Nat.sqrt (5^n) := by omega
  have hu := Nat.mul_lt_mul_of_pos_right hs (show 0 < Nat.sqrt (5^n) + 3*(k+1) by omega)
  nlinarith [Nat.mul_le_mul_left (Nat.sqrt (5^n)) ht,Nat.sqrt_le (5^n)]

def palettes (M : Subgroup (W ≃ₗ[K] W)) (k : ℕ) :=
  ∃ f : Fin 3 × Fin (k+1) → W, (∀ i, regPoint M (f i)) ∧
    ∀ i j (g : M), g.val (f i) = f j → i = j

omit [Finite W] in
theorem orbit_classes (M : Subgroup (W ≃ₗ[K] W)) {X : Set W} [Finite X]
    (hx : ∀ x ∈ X, regPoint M x) {k : ℕ}
    (h : 3*(k+1) * Nat.card M ≤ Nat.card X) [Finite M] : palettes M k := by
  classical
  let f : X → Set W := fun x => orbit M x.val
  let R := Set.range f
  choose w hw using fun y : R => y.property
  have move (x : X) : ∃ g : M, g.val (w (Set.rangeFactorization f x)).val = x.val := by
    change x.val ∈ orbit M (w (Set.rangeFactorization f x)).val
    change x.val ∈ f (w (Set.rangeFactorization f x))
    rw [hw]
    exact mem_orbit_self _
  choose g hg using move
  let u : X → R × M := fun x => (Set.rangeFactorization f x,g x)
  have hu : Function.Injective u := by
    intro x y e
    have h1 : Set.rangeFactorization f x = Set.rangeFactorization f y := congrArg Prod.fst e
    have h2 : g x = g y := congrArg Prod.snd e
    apply Subtype.ext
    rw [← hg x,h1,h2,hg]
  have hh := Nat.card_le_card_of_injective _ hu
  rw [Nat.card_prod] at hh
  let := Fintype.ofFinite R
  have he : Fintype.card (Fin 3 × Fin (k+1)) ≤ Fintype.card R := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact Nat.le_of_mul_le_mul_right (h.trans hh) Nat.card_pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨fun i => (w (e i)).val,fun i => hx _ (w (e i)).property,?_⟩
  intro i j t ht
  have h1 : f (w (e j)) = f (w (e i)) := orbit_eq_iff.mpr ⟨t,ht⟩
  rw [hw,hw] at h1
  exact e.injective (Subtype.ext h1.symm)

end ManyColors

section FiveColors

attribute [local instance] primeFive SylowOdd.finiteTransform
variable {W : Type} [AddCommGroup W] [Module (ZMod 5) W] [Finite W]
variable {A M : Subgroup (W ≃ₗ[ZMod 5] W)}

theorem large_power {k : ℕ} (hk : 4 ≤ k) : 2*k + 1 < 5^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem space_bound [Nontrivial W] (ha : separates A) : Nat.card A < Nat.card W := by
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  let u : A → W := fun a => a.val v
  have hi : Function.Injective u := fun _ _ e => separates_eq ha hv e
  have hs : ¬Function.Surjective u := by
    intro h
    obtain ⟨a,h⟩ := h 0
    exact hv (a.val.injective (h.trans (map_zero _).symm))
  exact (Nat.card_le_card_of_injective u hi).lt_of_ne (fun h =>
    hs ((Nat.bijective_iff_injective_and_card u).mpr ⟨hi,h⟩).2)

theorem small_palettes [Nontrivial W] (ha : separates A) (hc : centralizes A A)
    (ho : ¬2 ∣ Nat.card A) (h : respectsGroup A M) (hm : IsPGroup 2 M)
    {k : ℕ} (hk : 4 ≤ k) (hn : 5^k ≤ Nat.card A) (hs : Nat.card W ≤ k * Nat.card A + 1) :
    palettes M k := by
  let n := Module.finrank (ZMod 5) W
  have hdim : Nat.card W = 5^n := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 5),Nat.card_eq_fintype_card,ZMod.card]
  have hlt : k < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    (by rw [← hdim]; exact hn.trans_lt (space_bound ha))
  have ha' := (large_power hk).trans_le hn
  have hw : Nat.card W < Nat.card A ^ 2 := by
    have ht := Nat.mul_le_mul_right (Nat.card A) (show k+1 ≤ Nat.card A by omega)
    nlinarith
  have h2 := normalizer_size ha hc ho h hm (by omega) hw hs
  have h3 := enough_room hk hlt h2
  let χ := MonoidHom.id (W ≃ₗ[ZMod 5] W)
  let B := badVectors χ M 0
  have hu : B.ncard ≤ (Nat.card M-1) * Nat.sqrt (5^n) := by
    apply bad_count
    intro g hg hne
    apply Nat.le_sqrt.mpr
    rw [← sq,← hdim]
    exact fixed_square ha h hw g hg hne
  let X := (B ∪ {0})ᶜ
  refine orbit_classes M (X:=X) ?_ ?_
  · intro v hv
    refine ⟨fun he => hv (Or.inr he),fun g he => ?_⟩
    by_contra hn'
    apply hv
    exact Or.inl ⟨g.val,g.property,fun h' => hn' (Subtype.ext h'),by
      rw [add_zero]; exact he⟩
  have h4 := Set.ncard_union_le B ({0} : Set W)
  rw [Set.ncard_singleton] at h4
  rw [Nat.card_coe_set_eq,Set.ncard_compl,hdim]
  have h5 := Nat.mul_le_mul_right (Nat.sqrt (5^n)) (Nat.sub_le (Nat.card M) 1)
  rw [mul_add,mul_comm (Nat.card M) (3*_)] at h3
  omega

end FiveColors

/- ## Size from distinct odd primes -/

section PrimeProduct

variable {I : Type} [Finite I] {pr : I → ℕ}

theorem seven_power {n : ℕ} (hn : 3 ≤ n) : 5^n ≤ 3 * 7^(n-1) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h7 : 7^n = 7^(n-1)*7 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [pow_succ,Nat.add_sub_cancel,h7]
    omega

theorem factor_product [Fintype I] (hp : ∀ i, (pr i).Prime)
    (h2 : ∀ i, pr i ≠ 2) (h5 : ∀ i, pr i ≠ 5) (hi : Function.Injective pr)
    (hk : 4 ≤ Nat.card I) : 5^Nat.card I ≤ ∏ i, pr i := by
  classical
  have : Nonempty I := Finite.card_pos_iff.mp (by omega)
  obtain ⟨i0,h0⟩ : ∃ i0, ∀ j, j ≠ i0 → pr j ≠ 3 := by
    by_cases e : ∃ i, pr i = 3
    · obtain ⟨i,he⟩ := e
      exact ⟨i,fun j h h' => h (hi (h'.trans he.symm))⟩
    exact ⟨Classical.arbitrary _,fun j _ h => e ⟨j,h⟩⟩
  have h1 (i : I) : 3 ≤ pr i := by have := (hp i).two_le; have := h2 i; omega
  have h7 (j : I) (hj : j ∈ Finset.univ.erase i0) : 7 ≤ pr j := by
    have h3 := h0 _ (Finset.mem_erase.mp hj).1
    have h4 : pr j ≠ 4 := fun e => (by have := hp j; rw [e] at this; contradiction)
    have h6 : pr j ≠ 6 := fun e => (by have := hp j; rw [e] at this; contradiction)
    have := h1 j
    have := h5 j
    omega
  apply (seven_power (by omega : 3 ≤ Nat.card I)).trans
  rw [← Finset.mul_prod_erase Finset.univ pr (Finset.mem_univ i0)]
  refine Nat.mul_le_mul (h1 _) ?_
  have ht := Finset.prod_le_prod h7
  simpa only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i0),Finset.card_univ,
    Nat.card_eq_fintype_card] using ht

theorem product_lower {m : ℕ} (hm : 0 < m) (hp : ∀ i, (pr i).Prime)
    (h2 : ∀ i, pr i ≠ 2) (h5 : ∀ i, pr i ≠ 5) (hi : Function.Injective pr)
    (hk : 4 ≤ Nat.card I) (hd : ∀ i, pr i ∣ m) : 5^Nat.card I ≤ m := by
  let := Fintype.ofFinite I
  refine (factor_product hp h2 h5 hi hk).trans (Nat.le_of_dvd hm ?_)
  exact Fintype.prod_dvd_of_isRelPrime
    (fun i j h => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h))) hd

end PrimeProduct

/- ## The local odd image on a maximal fixed space -/

section BlockAction

attribute [local instance] primeFive SylowOdd.finiteTransform
variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {χ : Linear (ZMod 5) G V} {T L : Subgroup G} [T.Normal]

abbrev slice (D : fixedSpectrum χ T) := still χ D.val

def onSlice (ha : commInside T) (D : fixedSpectrum χ T) :
    Linear (ZMod 5) T (slice D) :=
  motion (k:=ZMod 5) (χ.comp T.subtype) (slice D)
    (fun g _ hw => stay_on ha D.property g.property hw)

abbrev imageOn (ha : commInside T) (D : fixedSpectrum χ T) := (onSlice ha D).range

omit [Finite G] [Finite V] [T.Normal] in
theorem slice_nontrivial (D : fixedSpectrum χ T) : Nontrivial (slice D) := by
  obtain ⟨w,hw,hn⟩ := D.property.nz
  exact ⟨⟨⟨w,hw⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩

omit [Finite G] [Finite V] [T.Normal] in
theorem slice_kernel (ha : commInside T) (D : fixedSpectrum χ T) :
    (onSlice ha D).ker.map T.subtype = D.val := by
  apply le_antisymm
  · rintro _ ⟨a,ha',rfl⟩
    obtain ⟨w,hw,hn⟩ := D.property.nz
    exact D.property.exactAt w hw hn a.val a.property (congrArg Subtype.val
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp ha') (⟨w,hw⟩ : slice D)))
  intro g hg
  exact ⟨⟨g,D.property.sub hg⟩,MonoidHom.mem_ker.mpr
    (LinearEquiv.ext fun x => Subtype.ext (x.property g hg)),rfl⟩

omit [Finite G] [Finite V] [T.Normal] in
theorem slice_size (ha : commInside T) (D : fixedSpectrum χ T) :
    Nat.card D.val * Nat.card (imageOn ha D) = Nat.card T := by
  rw [← slice_kernel ha D,Subgroup.card_map_of_injective T.subtype_injective]
  exact Subgroup.card_ker_mul_card_range _

omit [Finite G] [Finite V] [T.Normal] in
theorem slice_separates (ha : commInside T) (D : fixedSpectrum χ T) :
    separates (imageOn ha D) := by
  rintro ⟨_,a,rfl⟩ v hv he
  have h : a.val ∈ D.val := D.property.exactAt v.val v.property
    (fun he => hv (Subtype.ext he)) a.val a.property (congrArg Subtype.val he)
  exact Subtype.ext (LinearEquiv.ext fun w => Subtype.ext (w.property a.val h))

omit [Finite G] [Finite V] [T.Normal] in
theorem slice_abelian (ha : commInside T) (D : fixedSpectrum χ T) :
    centralizes (imageOn ha D) (imageOn ha D) := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  exact (show Commute a b from Subtype.ext (ha _ a.property _ b.property).eq).map _

omit [Finite G] [Finite V] [T.Normal] in
theorem slice_odd (ha : commInside T) (D : fixedSpectrum χ T) (ho : ¬2 ∣ Nat.card T) :
    ¬2 ∣ Nat.card (imageOn ha D) := by
  rw [← slice_size ha D] at ho
  exact fun h => ho (dvd_mul_of_dvd_right h _)

theorem same_size (hi : irreducibleOn χ) (ha : commInside T) (hc : ¬5 ∣ Nat.card T)
    (B D : fixedSpectrum χ T) :
    Nat.card (slice B) = Nat.card (slice D) ∧
    Nat.card (imageOn ha B) = Nat.card (imageOn ha D) := by
  obtain ⟨g,rfl⟩ := block_reach hi ha hc B D
  constructor
  · rw [Module.natCard_eq_pow_finrank (K:=ZMod 5),Module.natCard_eq_pow_finrank
      (K:=ZMod 5) (V:=slice (transportBlock g B)),fixed_rank]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=B.val))
  have he := slice_size ha (transportBlock g B)
  rw [show (transportBlock g B).val = conjSub g B.val from rfl,card_conjSub] at he
  exact (slice_size ha B).trans he.symm

omit [T.Normal] [Finite V] [Finite G] in
theorem part_divides (hi : irreducibleOn χ) (hf : Function.Injective χ) (ha : commInside T)
    (D : fixedSpectrum χ T) {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal]
    (hn : N ≠ ⊥) (ht : N ≤ T) (hp : IsPGroup p N) : p ∣ Nat.card (imageOn ha D) := by
  let ρ := (onSlice ha D).comp (Subgroup.inclusion ht)
  have hs : ρ.range ≤ imageOn ha D := by
    rintro _ ⟨g,rfl⟩
    exact ⟨Subgroup.inclusion ht g,rfl⟩
  by_contra h
  have he := (hp.of_surjective _ ρ.rangeRestrict_surjective).card_eq_or_dvd.resolve_right
    (fun hd => h (hd.trans (Subgroup.card_dvd_of_le hs)))
  have hk := Subgroup.card_eq_one.mp he
  obtain ⟨v,hv,hv'⟩ := D.property.nz
  refine hn (fixed_normal hi hf N hv'.symm (fun g => ?_))
  have hg : ρ g = 1 := Subgroup.mem_bot.mp (hk.le ⟨_,rfl⟩)
  exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨v,hv⟩ : slice D))

omit [T.Normal] [Finite V] in
theorem prime_visible (hi : irreducibleOn χ) (hf : Function.Injective χ) (ha : commInside T)
    (D : fixedSpectrum χ T) {p : ℕ} [Fact p.Prime]
    (hn : active p G ≠ ⊥) (ht : active p G ≤ T) : p ∣ Nat.card (imageOn ha D) :=
  part_divides hi hf ha D hn ht (abelian_active fun _ h _ h' => ha _ (ht h) _ (ht h'))

end BlockAction

/- ## Avoiding translated zeros on a block with many odd orbits -/

section LargeMark

attribute [local instance] primeFive SylowOdd.finiteTransform
variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {χ : Linear (ZMod 5) G V} {T L : Subgroup G} [T.Normal]

abbrev centralPart (L T : Subgroup G) := L ⊓ centralizer (T : Set G)

def centralOn (L : Subgroup G) (D : fixedSpectrum χ T) :
    centralPart L T →* GL5 (slice D) :=
  motion (χ.comp (centralPart L T).subtype) (slice D) (fun g _ hx =>
    transport_comm (fun _ ha => (mem_centralizer_iff.mp g.property.2 _ (D.property.sub ha)).symm) hx)

omit [Finite G] [Finite V] [T.Normal] in
theorem regular_iff (L : Subgroup G) (D : fixedSpectrum χ T) (v : slice D) :
    regPoint (centralOn L D).range v ↔ blockBase χ T L D.val v.val := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨v.property,fun he => hn (Subtype.ext he),?_⟩
    intro g hg hc he w hw
    let t : centralPart L T :=
      ⟨g,hg,mem_centralizer_iff.mpr (fun a ha => (hc _ ha).symm.eq)⟩
    have ht : centralOn L D t = 1 :=
      congrArg Subtype.val (h ⟨_,t,rfl⟩ (Subtype.ext he))
    exact congrArg Subtype.val (DFunLike.congr_fun ht (⟨w,hw⟩ : slice D))
  rintro ⟨-,hn,h⟩
  refine ⟨fun he => hn (congrArg Subtype.val he),?_⟩
  rintro ⟨_,g,rfl⟩ he
  refine Subtype.ext (LinearEquiv.ext fun w => Subtype.ext ?_)
  exact h _ g.property.1 (fun a ha => (mem_centralizer_iff.mp g.property.2 a ha).symm)
    (congrArg Subtype.val he) w.val w.property

omit [Finite G] [Finite V] [T.Normal] in
theorem odd_commutes (ha : commInside T) (L : Subgroup G) (D : fixedSpectrum χ T) :
    centralizes (imageOn ha D) (centralOn L D).range := by
  rintro ⟨_,a,rfl⟩ ⟨_,g,rfl⟩
  apply LinearEquiv.ext
  intro w
  apply Subtype.ext
  change (χ a.val * χ g.val) w.val = (χ g.val * χ a.val) w.val
  rw [← map_mul,← map_mul,mem_centralizer_iff.mp g.property.2 _ a.property]

theorem large_mark (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ht : T ≠ ⊥) (ha : commInside T) (ho : ¬2 ∣ Nat.card T)
    (hL : IsPGroup 2 L) {u : V → V} {y : G} (hu : coherent χ T L u) (hy : y ∈ T)
    {I : Type} [Finite I] (hk : 4 ≤ Nat.card I) (t : I → V)
    (D : fixedSpectrum χ T) (hn : 5^Nat.card I ≤ Nat.card (imageOn ha D))
    (hw : Nat.card I * Nat.card (imageOn ha D) + 1 < Nat.card (slice D)) :
    ∃ w, blockBase χ T L D.val w ∧ χ y (u w) = w ∧
      ∀ i, w + probe χ D.val (t i) ≠ 0 := by
  obtain ⟨w,hw'⟩ := regular_component hi hf ht ha ho hL D.property
  let v : slice D := ⟨w,hw'.1⟩
  have hv := (regular_iff L D v).mpr hw'
  have hC : IsPGroup 2 (centralOn L D).range :=
    (hL.to_le (show centralPart L T ≤ L from inf_le_left)).of_surjective _
      (centralOn L D).rangeRestrict_surjective
  let f : I → slice D := fun i => ⟨-(probe χ D.val (t i)),
    (slice D).neg_mem (probe_range χ D.val (t i))⟩
  obtain ⟨b,hb,hs⟩ := many_orbits (slice_separates ha D) hv (slice_odd ha D ho) hC
    (odd_commutes ha L D) ((Nat.lt_succ_self _).trans ((large_power hk).trans_le hn)) hw I rfl f
  have hbase := (regular_iff L D b).mp hb
  let z := χ y (u b.val)
  have hz : z ∈ layerOrbit χ T b.val := by
    rw [← in_layerOrbit (hu.1 b.val)]
    exact ⟨_,hy,rfl⟩
  refine ⟨z,?_,?_,?_⟩
  · simpa only [Units.val_one,one_smul] using changed_base ha D.property hbase hz 1
  · rw [hu.2.1 b.val z hz]
  intro i hh
  obtain ⟨a,hA,he⟩ := hz
  let r : T := ⟨a,hA⟩
  exact hs i ⟨_,r,rfl⟩ (Subtype.ext (he.trans (eq_neg_of_add_eq_zero_left hh)))

def freeTests (χ : Linear (ZMod 5) G V) (T L : Subgroup G) {I : Type} (t : I → V) :=
  ∃ v : V, (∀ g ∈ L, χ g v = v → g = 1) ∧
      ∀ i, ∀ g ∈ T, χ g (v + t i) = v + t i → g = 1

theorem many_case (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ht : T ≠ ⊥) (ha : commInside T) (ho : ¬2 ∣ Nat.card T) (hc : ¬5 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hd : detectsAt T L)
    {I : Type} [Finite I] (hk : 4 ≤ Nat.card I) (t : I → V)
    (hn : ∀ D : fixedSpectrum χ T, 5^Nat.card I ≤ Nat.card (imageOn ha D))
    (hw : ∀ D : fixedSpectrum χ T, Nat.card I * Nat.card (imageOn ha D) + 1 < Nat.card (slice D)) :
    freeTests χ T L t := by
  classical
  let := Fintype.ofFinite (fixedSpectrum χ T)
  obtain ⟨y,hy,hd⟩ := hd
  obtain ⟨u,hu⟩ := coherent_choice χ ho hL
  choose w hbase he hshift using fun D =>
    large_mark hi hf ht ha ho hL hu hy hk t D (hn D) (hw D)
  refine ⟨∑ D, w D,fun g hg h => base_regular hi hf ha hc w hbase hg h
    (hd _ hg (reads_element hi hf ha hc hu hy w hbase he hg h)),?_⟩
  exact fun i _ hg he => translated_test ha hc hi hf w (fun D => (hbase D).1)
    (fun D => hshift D i) hg he

end LargeMark

/- ## Regular choices for the stabilizer of a block -/

section SmallBlock

attribute [local instance] primeFive SylowOdd.finiteTransform
variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {χ : Linear (ZMod 5) G V} {T L : Subgroup G} [T.Normal]

abbrev indices (k : ℕ) := Fin 3 × Fin (k+1)

def markers (L : Subgroup G) (D : fixedSpectrum χ T) (k : ℕ) :=
  ∃ f : indices k → V, (∀ j, f j ∈ slice D ∧ f j ≠ 0) ∧
    ∀ g ∈ L, transportBlock g D = D → ∀ i j, χ g (f i) = f j →
      i = j ∧ ∀ w ∈ slice D, χ g w = w

def preserving (L : Subgroup G) (D : fixedSpectrum χ T) : Subgroup G :=
  L ⊓ (stabilizer (Equiv.Perm (fixedSpectrum χ T)) D).comap (blockMovement χ T)

omit [Finite G] [Finite V] in
theorem stays {g : G} {D : fixedSpectrum χ T} (hg : transportBlock g D = D)
    {v : V} (hv : v ∈ slice D) : χ g v ∈ slice D := by
  have ht : χ g v ∈ slice (transportBlock g D) := carried g hv
  rwa [hg] at ht

def localRep (L : Subgroup G) (D : fixedSpectrum χ T) :
    preserving L D →* GL5 (slice D) :=
  motion (χ.comp (preserving L D).subtype) (slice D) (fun g _ hv => stays g.property.2 hv)

omit [Finite G] [Finite V] in
theorem preserves_odd (ha : commInside T) (L : Subgroup G) (D : fixedSpectrum χ T) :
    respectsGroup (imageOn ha D) (localRep L D).range := by
  rintro ⟨_,g,rfl⟩ ⟨_,a,rfl⟩
  refine ⟨⟨_,Subgroup.Normal.conj_mem _ a.property g.val⟩,?_⟩
  apply LinearEquiv.ext
  intro w
  apply Subtype.ext
  change χ (g.val*a.val*g.val⁻¹) w.val =
    χ g.val (χ a.val (χ g.val⁻¹ w.val))
  rw [map_mul,map_mul]
  rfl

omit [Finite G] in
theorem marker_exists (ha : commInside T) (ho : ¬2 ∣ Nat.card T) (hL : IsPGroup 2 L)
    {k : ℕ} (hk : 4 ≤ k) (D : fixedSpectrum χ T) (hn : 5^k ≤ Nat.card (imageOn ha D))
    (hw : Nat.card (slice D) ≤ k * Nat.card (imageOn ha D) + 1) : markers L D k := by
  have : Nontrivial (slice D) := slice_nontrivial D
  have hm : IsPGroup 2 (localRep L D).range :=
    (hL.to_le (show preserving L D ≤ L from inf_le_left)).of_surjective _
      (localRep L D).rangeRestrict_surjective
  obtain ⟨f,hf,ht⟩ := small_palettes (slice_separates ha D) (slice_abelian ha D)
    (slice_odd ha D ho) (preserves_odd ha L D) hm hk hn hw
  refine ⟨fun j => (f j).val,fun j =>
    ⟨(f j).property,fun he => (hf j).1 (Subtype.ext he)⟩,?_⟩
  intro g hg hd i j he
  let x : preserving L D := ⟨g,hg,hd⟩
  let u := (localRep L D).rangeRestrict x
  have hh := ht i j u (Subtype.ext he)
  refine ⟨hh,?_⟩
  subst j
  have h : localRep L D x = 1 := congrArg Subtype.val ((hf i).2 u (Subtype.ext he))
  exact fun w hw => congrArg Subtype.val (DFunLike.congr_fun h (⟨w,hw⟩ : slice D))

omit [Finite G] [Finite V] in
theorem across_blocks {g : G} {D B : fixedSpectrum χ T} (hg : transportBlock g D = B)
    {v : V} (hv : v ∈ slice D) : χ g v ∈ slice B := by
  subst B
  exact carried _ hv

omit [Finite G] [Finite V] in
theorem move_markers {k : ℕ} (hm : ∀ D : fixedSpectrum χ T, markers L D k) :
    ∃ w : fixedSpectrum χ T → indices k → V, (∀ D i, w D i ∈ slice D ∧ w D i ≠ 0) ∧
      ∀ g ∈ L, ∀ D B, transportBlock g D = B → ∀ i j, χ g (w D i) = w B j →
        i = j ∧ (D = B → ∀ v ∈ slice D, χ g v = v) := by
  classical
  let X := fixedSpectrum χ T
  let α := (blockMovement χ T).comp L.subtype
  let := MulAction.compHom X α
  choose f hf ht using hm
  obtain ⟨u,r,hu,hr⟩ := orbit_choice L X
  let w (D : X) (i : indices k) := χ (u D).val⁻¹ (f (r D) i)
  have hprev (D : X) : transportBlock (u D).val⁻¹ (r D) = D := by
    change (u D)⁻¹ • r D = D
    rw [← hu,inv_smul_smul]
  have hw (D : X) (i : indices k) : χ (u D).val (w D i) = f (r D) i := by
    change (χ (u D).val * χ (u D).val⁻¹) (f (r D) i) = _
    rw [map_inv,mul_inv_cancel]; rfl
  refine ⟨w,fun D i => ⟨across_blocks (hprev D) (hf _ i).1,?_⟩,?_⟩
  · intro e
    exact (hf (r D) i).2 ((hw D i).symm.trans (by rw [e,map_zero]))
  intro g hg D B hDB i j he
  let t : L := ⟨g,hg⟩
  have h1 : t • D = B := hDB
  have h2 : r B = r D := by rw [← h1,hr]
  let x := u B * t * (u D)⁻¹
  have h3 : transportBlock x.val (r D) = r D := by
    change (u B * t * (u D)⁻¹) • r D = r D
    rw [mul_smul,← hu,inv_smul_smul,mul_smul,h1,hu,h2,hu]
  have h4 : χ x.val (f (r D) i) = f (r D) j := by
    change χ ((u B).val*g*(u D).val⁻¹) _ = _
    rw [map_mul,map_mul]
    change χ (u B).val (χ g (w D i)) = _
    rw [he,hw,h2]
  obtain ⟨heq,hfix⟩ := ht (r D) x.val x.property h3 i j h4
  refine ⟨heq,?_⟩
  rintro rfl v hv
  have hx := hfix _ (across_blocks (show transportBlock (u D).val D = r D from hu D) hv)
  change χ ((u D).val*g*(u D).val⁻¹) (χ (u D).val v) = _ at hx
  change (χ _ * χ _) v = _ at hx
  rw [← map_mul,inv_mul_cancel_right,map_mul] at hx
  exact (χ (u D).val).injective hx

omit [Finite V] in
theorem colored_tests (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ha : commInside T) (hc : ¬5 ∣ Nat.card T) (hL : IsPGroup 2 L)
    {I : Type} [Finite I] (t : I → V)
    (hm : ∀ D : fixedSpectrum χ T, markers L D (Nat.card I)) : freeTests χ T L t := by
  classical
  let X := fixedSpectrum χ T
  let := Fintype.ofFinite X
  let := MulAction.compHom X ((blockMovement χ T).comp L.subtype)
  obtain ⟨c,hc'⟩ := ternary_color (X:=X) hL
  obtain ⟨w,hw,hs⟩ := move_markers hm
  have inj (D : X) : Function.Injective (w D) := by
    intro i j he
    have hD : transportBlock 1 D = D := one_smul L D
    exact (hs 1 L.one_mem D D hD i j (by rw [map_one]; exact he)).1
  have choice (D : X) : ∃ j : Fin (Nat.card I + 1), ∀ i,
      w D (c D,j) + probe χ D.val (t i) ≠ 0 := by
    by_contra! h
    choose f h' using h
    have hf : Function.Injective f := by
      intro a b e
      have h1 := h' a
      rw [e] at h1
      exact congrArg Prod.snd (inj D (add_right_cancel (h1.trans (h' b).symm)))
    have hd := Nat.card_le_card_of_injective _ hf
    rw [Nat.card_fin] at hd
    omega
  choose j hj using choice
  let v (D : X) := w D (c D,j D)
  have hv (D : X) : v D ∈ slice D := (hw _ _).1
  refine ⟨∑ D, v D,?_,fun i _ hg he =>
    translated_test ha hc hi hf v hv (fun D => hj D i) hg he⟩
  intro g hg he
  have ht := carry_sum ha hc v hv he
  have hl (D : X) := hs g hg D (transportBlock g D) rfl (c D,j D)
    (c _,j _) (ht D)
  have heq : ∀ D : X, transportBlock g D = D :=
    hc' ⟨g,hg⟩ fun D => congrArg Prod.fst (hl D).1.symm
  exact seen_on_blocks hi hf (fun D => (hl D).2 (heq D).symm)

theorem arbitrary_tests (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ht : T ≠ ⊥) (ha : commInside T) (ho : ¬2 ∣ Nat.card T) (hc : ¬5 ∣ Nat.card T)
    (hL : IsPGroup 2 L) (hd : detectsAt T L)
    {I : Type} [Finite I] (t : I → V)
    (hn : 4 ≤ Nat.card I → ∀ D : fixedSpectrum χ T, 5^Nat.card I ≤ Nat.card (imageOn ha D)) :
    freeTests χ T L t := by
  by_cases hk : 4 ≤ Nat.card I
  · specialize hn hk
    by_cases hw : ∀ D : fixedSpectrum χ T, Nat.card I * Nat.card (imageOn ha D) + 1 < Nat.card (slice D)
    · exact many_case hi hf ht ha ho hc hL hd hk t hn hw
    push Not at hw
    obtain ⟨B,hB⟩ := hw
    apply colored_tests hi hf ha hc hL t
    intro D
    obtain ⟨h1,h2⟩ := same_size hi ha hc B D
    apply marker_exists ha ho hL hk D (hn D)
    rwa [← h1,← h2]
  exact core_vectors hi hf ht ha ho hc hL hd (Nat.lt_of_not_ge hk) t

end SmallBlock

/- ## Product of the abelian active odd parts -/

section OddProduct

attribute [local instance] primeFive SylowOdd.finiteTransform
variable {G : Type} [Group G] [Finite G] {T S : Subgroup G} {p : ℕ}
  {I : Type} [Finite I] {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

def abelianActive (G : Type) [Group G] (pr : I → ℕ) (r : ℕ := 5) :=
  ∀ i, pr i ≠ r → commInside (active (pr i) G)

variable {r : ℕ} [Fact r.Prime]

omit [Finite I] [Fact r.Prime] in
theorem pairwise_odd (h : abelianActive G pr r) (i j : I)
    (hi : pr i ≠ r) (hj : pr j ≠ r) :
    ∀ a ∈ active (pr i) G, ∀ b ∈ active (pr j) G, Commute a b := by
  by_cases he : pr i = pr j
  · rw [he]
    exact h _ hj
  have hd := IsPGroup.disjoint_of_ne _ _ he _ _
    (abelian_active (h _ hi)) (abelian_active (h _ hj))
  exact fun a ha b hb =>
    Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance hd a b ha hb

omit [Finite G] in
theorem commuting_join [S.Normal] {m n : ℕ} (ht : elemSection m T) (hs : elemSection n S)
    (hc : ∀ a ∈ T, ∀ b ∈ S, Commute a b) : elemSection (m*n) (T ⊔ S) := by
  constructor
  · intro x hx y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hx
    obtain ⟨c,hc',d,hd',rfl⟩ := mem_sup_of_normal_right.mp hy
    exact ((ht.1 _ ha _ hc').mul_right (hc a ha d hd')).mul_left
      ((hc c hc' b hb).symm.mul_right (hs.1 _ hb _ hd'))
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hx
  rw [(hc a ha b hb).mul_pow,pow_mul,ht.2 _ ha,one_pow,one_mul,mul_comm m n,
    pow_mul,hs.2 _ hb,one_pow]

omit [Finite I] in
theorem gather (h : abelianActive G pr r) (h2 : ∀ i, pr i ≠ 2) (s : Finset I) :
    ∃ (T : Subgroup G) (m : ℕ), T.Normal ∧ elemSection m T ∧ ¬2 ∣ m ∧ ¬r ∣ m ∧
      (∀ i ∈ s, pr i ≠ r → active (pr i) G ≤ T) ∧
      ∀ j, pr j ≠ r → ∀ a ∈ T, ∀ b ∈ active (pr j) G, Commute a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥,1,inferInstance,?_,by decide,(Fact.out : Nat.Prime r).not_dvd_one,by simp,?_⟩
    · simp [elemSection]
    simp
  | @insert i s _ ih =>
    obtain ⟨T,m,hT,ht,h2',h5',hsub,hc⟩ := ih
    by_cases hi : pr i = r
    · refine ⟨T,m,hT,ht,h2',h5',?_,hc⟩
      intro j hj he
      exact hsub _ ((Finset.mem_insert.mp hj).resolve_left
        (fun e => he (e.symm ▸ hi))) he
    let S := active (pr i) G
    obtain ⟨n,hn⟩ := (abelian_active (h _ hi)).exists_card_eq
    have hsn : elemSection (pr i ^ n) S :=
      ⟨h _ hi,fun a ha => by
        rw [← hn]
        exact congrArg Subtype.val (pow_card_eq_one' (x:=(⟨a,ha⟩ : S)))⟩
    refine ⟨T ⊔ S,_,inferInstance,commuting_join ht hsn (hc i hi),
      Nat.prime_two.not_dvd_mul h2' (fun hd => (h2 i)
        (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two Fact.out hd).symm),
      (Fact.out : Nat.Prime r).not_dvd_mul h5' (fun hd => hi
        (Nat.prime_eq_prime_of_dvd_pow Fact.out Fact.out hd).symm),?_,?_⟩
    · intro j hj he
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_sup_right
      exact (hsub j hj he).trans le_sup_left
    intro j hj a ha b hb
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_right.mp ha
    exact (hc j hj x hx b hb).mul_left (pairwise_odd h i j hi hj y hy b hb)

theorem odd_product (h : abelianActive G pr r) (h2 : ∀ i, pr i ≠ 2) :
    ∃ T : Subgroup G, T.Normal ∧ commInside T ∧ ¬2 ∣ Nat.card T ∧ ¬r ∣ Nat.card T ∧
      ∀ i, pr i ≠ r → active (pr i) G ≤ T := by
  let := Fintype.ofFinite I
  obtain ⟨T,m,hT,he,ho,hc,ht,-⟩ := gather h h2 Finset.univ
  exact ⟨T,hT,he.1,no_prime_exp he ho,no_prime_exp he hc,fun i => ht _ (Finset.mem_univ i)⟩

theorem abelian_core_iff (p : ℕ) [Fact p.Prime] :
    commInside (active p G) ↔
    ∃ P R : Sylow p G, (hit P R 1).Normal ∧ commInside (hit P R 1) := by
  constructor
  · intro ha
    have h := abelian_active ha
    obtain ⟨P,R,hn⟩ := core_iff.mp h
    refine ⟨P,R,hn,?_⟩
    have hM : Minimal (· ∈ Set.range (hit P R)) (hit P R 1) := by
      refine ⟨⟨_,rfl⟩,?_⟩
      rintro _ ⟨x,rfl⟩ -
      have ht : IsPGroup p (hit P R 1) := P.isPGroup.to_inf_left
      exact le_inf inf_le_left (ht.le_sylow_of_normal (x • R))
    exact fun _ hx _ hy => ha _ (minimal_le_active P R hM hx) _ (minimal_le_active P R hM hy)
  rintro ⟨P,R,hn,hc⟩
  have h := core_iff.mpr ⟨P,R,hn⟩
  have hs : active p G ≤ hit P R 1 :=
    le_inf (h.le_sylow_of_normal P) (h.le_sylow_of_normal (1 • R))
  exact fun _ hx _ hy => hc _ (hs hx) _ (hs hy)

variable {V : Type} [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {χ : Linear (ZMod 5) G V}

theorem abelian_five (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hip : Function.Injective pr) (h2 : ∀ i, pr i ≠ 2)
    (hactive : abelianActive G pr) : flexible χ (prependTwo pr) := by
  obtain ⟨T,hT,ha,ho,hc,ht⟩ := odd_product hactive h2
  by_cases he : T = ⊥
  · exact empty_odd (fun i hp => le_bot_iff.mp ((ht i hp).trans he.le))
  have hsize (hk : 4 ≤ Nat.card (liveIndices G pr)) (D : fixedSpectrum χ T) :
      5^Nat.card (liveIndices G pr) ≤ Nat.card (imageOn ha D) :=
    product_lower (pr:=fun i : liveIndices G pr => pr i.val) Nat.card_pos
      (fun i => Fact.out) (fun i => h2 i.val) (fun i => i.property.1)
      (hip.comp Subtype.val_injective) hk
      (fun i => prime_visible hi hf ha D i.property.2 (ht _ i.property.1))
  refine ⟨fun i => i = none,?_⟩
  intro P R
  obtain ⟨z,_,hz⟩ := abelian_favorable ha ho (P none) (R none)
  refine ⟨fun _ => z,?_⟩
  intro g D hd hs t u
  have hl : detectsAt T (D none) := by
    rw [hd none rfl]
    exact detects_image hz (g none)
  have hp : IsPGroup 2 (D none) := by
    rw [hd none rfl]
    exact ((P none).isPGroup.to_le (show hit (P none) (R none) z ≤ _ from inf_le_left)).map _
  obtain ⟨v,hv,hw⟩ := arbitrary_tests hi hf he ha ho hc hp hl
    (fun i : liveIndices G pr => t (some i.val) - t none) hsize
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

theorem five_normal (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (hip : Function.Injective pr) (h2 : ∀ i, pr i ≠ 2)
    (h : ∀ i, pr i ≠ 5 → ∃ P R : Sylow (pr i) G,
      (hit P R 1).Normal ∧ commInside (hit P R 1)) : flexible χ (prependTwo pr) :=
  abelian_five hi hf hip h2 (fun i he => (abelian_core_iff _).mpr (h i he))

end OddProduct

end SylowAbelian

#print axioms SylowAbelian.separates_eq
#print axioms SylowAbelian.reg_move
#print axioms SylowAbelian.independent_orbits
#print axioms SylowAbelian.few_symmetries
#print axioms SylowAbelian.commute_apply
#print axioms SylowAbelian.one_fixed_sum
#print axioms SylowAbelian.different_orbits
#print axioms SylowAbelian.all_regular_if_few
#print axioms SylowAbelian.many_orbits
#print axioms SylowAbelian.twist_sum
#print axioms SylowAbelian.twist_bound
#print axioms SylowAbelian.conjugates_apply
#print axioms SylowAbelian.action_count
#print axioms SylowAbelian.central_free
#print axioms SylowAbelian.kernel_bound
#print axioms SylowAbelian.normalizer_size
#print axioms SylowAbelian.fixed_square
#print axioms SylowAbelian.square_room
#print axioms SylowAbelian.enough_room
#print axioms SylowAbelian.orbit_classes
#print axioms SylowAbelian.large_power
#print axioms SylowAbelian.space_bound
#print axioms SylowAbelian.small_palettes
#print axioms SylowAbelian.seven_power
#print axioms SylowAbelian.factor_product
#print axioms SylowAbelian.product_lower
#print axioms SylowAbelian.slice_nontrivial
#print axioms SylowAbelian.slice_kernel
#print axioms SylowAbelian.slice_size
#print axioms SylowAbelian.slice_separates
#print axioms SylowAbelian.slice_abelian
#print axioms SylowAbelian.slice_odd
#print axioms SylowAbelian.same_size
#print axioms SylowAbelian.part_divides
#print axioms SylowAbelian.prime_visible
#print axioms SylowAbelian.regular_iff
#print axioms SylowAbelian.odd_commutes
#print axioms SylowAbelian.large_mark
#print axioms SylowAbelian.many_case
#print axioms SylowAbelian.stays
#print axioms SylowAbelian.preserves_odd
#print axioms SylowAbelian.marker_exists
#print axioms SylowAbelian.across_blocks
#print axioms SylowAbelian.move_markers
#print axioms SylowAbelian.colored_tests
#print axioms SylowAbelian.arbitrary_tests
#print axioms SylowAbelian.pairwise_odd
#print axioms SylowAbelian.commuting_join
#print axioms SylowAbelian.gather
#print axioms SylowAbelian.odd_product
#print axioms SylowAbelian.abelian_core_iff
#print axioms SylowAbelian.abelian_five
#print axioms SylowAbelian.five_normal
