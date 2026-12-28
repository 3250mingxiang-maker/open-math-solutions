import Weights
import Abelian

/-!
# Scalar fields and regular orbits on a weight space
-/

namespace SylowWeights

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd SylowFailure

/- ## The local field action of a two-group -/

section FieldPerm

open SylowAbelian
attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
  [Module (ZMod r) V] {ρ : Linear (ZMod r) G V} {M : Subgroup (V ≃ₗ[ZMod r] V)}

theorem local_invariant (h : respectsGroup ρ.range M) (g : M) {a : Module.End (ZMod r) V}
    (ha : a ∈ operators ρ) : conjugate M.subtype g a ∈ operators ρ := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨t,rfl⟩
    obtain ⟨x,hx⟩ := h g (⟨_,t,rfl⟩ : ρ.range)
    apply Algebra.subset_adjoin
    refine ⟨x,LinearMap.ext fun v => ?_⟩
    rw [conjugate_apply]
    exact DFunLike.congr_fun hx v
  · intro t
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ _
  · intro x y _ _ h k
    rw [map_add]
    exact add_mem h k
  intro x y _ _ h k
  rw [map_mul]
  exact mul_mem h k

def actOnField (h : respectsGroup ρ.range M) (g : M) :
    operators ρ ≃ₐ[ZMod r] operators ρ where
  toFun a := ⟨_,local_invariant h g a.property⟩
  invFun a := ⟨_,local_invariant h g⁻¹ a.property⟩
  left_inv a := Subtype.ext (by
    simpa only [inv_inv] using conjugate_cancel (χ:=M.subtype) g⁻¹ a.val)
  right_inv a := Subtype.ext (conjugate_cancel (χ:=M.subtype) g a.val)
  map_mul' a b := Subtype.ext (map_mul (conjugate M.subtype g) a.val b.val)
  map_add' a b := Subtype.ext (map_add (conjugate M.subtype g) a.val b.val)
  commutes' t := Subtype.ext ((conjugate M.subtype g).commutes t)

def fieldAction (h : respectsGroup ρ.range M) :
    M →* (operators ρ ≃ₐ[ZMod r] operators ρ) where
  toFun := actOnField h
  map_one' := by
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change conjugate M.subtype 1 a.val v = a.val v
    rw [conjugate_apply,inv_one,map_one]
    rfl
  map_mul' x y := by
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change conjugate M.subtype (x*y) a.val v =
      conjugate M.subtype x (conjugate M.subtype y a.val) v
    rw [conjugate_apply,conjugate_apply,conjugate_apply,mul_inv_rev,map_mul,map_mul]
    rfl

theorem field_kernel (h : respectsGroup ρ.range M) :
    (fieldAction h).ker ≤ (conjugation h).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  apply Equiv.ext
  rintro ⟨_,x,rfl⟩
  apply Subtype.ext
  let a : operators ρ := ⟨operatorMap ρ x,Algebra.subset_adjoin ⟨x,rfl⟩⟩
  have he : conjugate M.subtype g a.val = a.val :=
    congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) a)
  exact LinearEquiv.ext fun v => DFunLike.congr_fun he v

variable [Finite V]

theorem field_divides (hF : IsField (operators ρ)) (h : respectsGroup ρ.range M) :
    Nat.card (conjugation h).range ∣ Module.finrank (ZMod r) (operators ρ) := by
  let := hF.toField
  have hc : Nat.card (operators ρ ≃ₐ[ZMod r] operators ρ) =
      Module.finrank (ZMod r) (operators ρ) := IsGalois.card_aut_eq_finrank _ _
  have h' : Nat.card (conjugation h).range ∣ Nat.card (fieldAction h).range := by
    rw [← Subgroup.index_ker,← Subgroup.index_ker]
    exact index_dvd_of_le (field_kernel h)
  exact h'.trans ((fieldAction h).range.card_subgroup_dvd_card.trans (dvd_of_eq hc))

theorem weight_card (ρ : Linear (ZMod r) G V) :
    Nat.card (operators ρ) = r^Module.finrank (ZMod r) (operators ρ) := by
  rw [Module.natCard_eq_pow_finrank (K:=ZMod r),Nat.card_eq_fintype_card,ZMod.card]

theorem four_or_odd (hr : r ≠ 2) (hn : ¬4 ∣ Nat.card (operators ρ)-1) :
    ¬2 ∣ Module.finrank (ZMod r) (operators ρ) := by
  rintro ⟨a,ha⟩
  apply hn
  rw [weight_card,ha,pow_mul]
  obtain ⟨k,hk⟩ := (Fact.out : r.Prime).odd_of_ne_two hr
  have h : 4 ∣ r^2-1 := by
    rw [hk]
    exact ⟨k^2+k,by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring⟩
  exact h.trans (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (r^2) 1 a)

theorem odd_degree_central (hF : IsField (operators ρ)) (hr : r ≠ 2)
    (hn : ¬4 ∣ Nat.card (operators ρ)-1)
    (h : respectsGroup ρ.range M) (hm : IsPGroup 2 M) : centralizes ρ.range M := by
  have hs := (hm.of_surjective _ (conjugation h).rangeRestrict_surjective).card_eq_or_dvd
  have h1 := Subgroup.card_eq_one.mp (hs.resolve_right fun hd =>
    four_or_odd hr hn (hd.trans (field_divides hF h)))
  intro a m
  have he : conjugation h m = 1 := mem_bot.mp (h1.le ⟨_,rfl⟩)
  exact (mul_inv_eq_iff_eq_mul.mp
    (show m.val*a.val*m.val⁻¹ = a.val from congrArg Subtype.val
      (DFunLike.congr_fun he a))).symm

omit [Finite V] in
theorem aut_operator {x : V ≃ₗ[ZMod r] V} (hx : x ∈ ρ.range) :
    x.toLinearMap ∈ operators ρ := by
  obtain ⟨g,rfl⟩ := hx
  exact Algebra.subset_adjoin ⟨g,rfl⟩

def asScalars (ρ : Linear (ZMod r) G V) : ρ.range →* (operators ρ)ˣ where
  toFun x := {
    val := ⟨_,aut_operator x.property⟩
    inv := ⟨_,aut_operator (ρ.range.inv_mem x.property)⟩
    val_inv := Subtype.ext (LinearMap.ext fun v => x.val.apply_symm_apply v)
    inv_val := Subtype.ext (LinearMap.ext fun v => x.val.symm_apply_apply v) }
  map_one' := Units.ext (Subtype.ext (LinearMap.ext fun _ => rfl))
  map_mul' _ _ := Units.ext (Subtype.ext (LinearMap.ext fun _ => rfl))

omit [Finite V] in
theorem scalar_divides (hF : IsField (operators ρ)) :
    Nat.card ρ.range ∣ Nat.card (operators ρ)-1 := by
  let := hF.toField
  rw [← Nat.card_units]
  apply Subgroup.card_dvd_of_injective (asScalars ρ)
  intro x y e
  have he : x.val.toLinearMap = y.val.toLinearMap :=
    congrArg (fun t : (operators ρ)ˣ => t.val.val) e
  exact Subtype.ext (LinearEquiv.ext fun v => DFunLike.congr_fun he v)

omit [Finite V] in
theorem commutes_field (h : centralizes ρ.range M) (m : M) (a : operators ρ) (x : V) :
    m.val (a.val x) = a.val (m.val x) := by
  have hc : Commute m.val.toLinearMap a.val := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ a.property
    · rintro _ ⟨g,rfl⟩
      exact LinearMap.ext fun v =>
        DFunLike.congr_fun (h (⟨_,g,rfl⟩ : ρ.range) m).symm.eq v
    · exact fun _ => (Algebra.commutes _ _).symm
    · exact fun _ _ _ _ x y => x.add_right y
    exact fun _ _ _ _ x y => x.mul_right y
  exact DFunLike.congr_fun hc.eq x

theorem scalar_regular [Nontrivial V] (hF : IsField (operators ρ))
    (hr : r ≠ 2) (h4 : 4 ∣ Nat.card (operators ρ)-1)
    (hm : IsPGroup 2 M) (hc : centralizes ρ.range M)
    (ha : 3 ≤ Nat.card ρ.range) (ho : ¬2 ∣ Nat.card ρ.range) :
    ∃ v : V, regPoint M v := by
  let E := operators ρ
  let := hF.toField
  let := Fintype.ofFinite E
  let π : Linear E M V := {
    toFun m := {
      toFun := m.val
      invFun := m.val.symm
      left_inv := m.val.symm_apply_apply
      right_inv := m.val.apply_symm_apply
      map_add' := map_add m.val
      map_smul' := commutes_field hc m }
    map_one' := LinearEquiv.ext fun _ => rfl
    map_mul' _ _ := LinearEquiv.ext fun _ => rfl }
  have h2 : ¬2 ∣ Fintype.card E := by
    rw [← Nat.card_eq_fintype_card,weight_card]
    exact fun h => hr (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two Fact.out h).symm
  have h4' : 4 ∣ Fintype.card E-1 := by rwa [← Nat.card_eq_fintype_card]
  have hq : Nat.card ρ.range ∣ Fintype.card E-1 := by
    rw [← Nat.card_eq_fintype_card]
    exact scalar_divides hF
  obtain ⟨v,hv⟩ := line_vector h2 h4' ha (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm
    hq hm π
  have H (m : M) (h : m.val v = v) : m = 1 :=
    Subtype.ext (LinearEquiv.ext fun w => DFunLike.congr_fun (hv m h) w)
  by_cases h : v = 0
  · obtain ⟨w,hw⟩ := exists_ne (0 : V)
    exact ⟨w,hw,fun m _ => H m (by rw [h,map_zero])⟩
  exact ⟨v,⟨h,H⟩⟩

end FieldPerm

/- ## Uniform integer bounds for the available scalar choices -/

section RoomBounds

variable {k n w m : ℕ}

theorem small_exponent (hk : 4 ≤ k) :
    (2*k^2 + 3*(k+1))^2 < 4*5^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h : 2*(k+1)^2 + 3*(k+1+1) ≤ 2*(2*k^2 + 3*(k+1)) := by nlinarith
    rw [pow_succ 5]
    refine (Nat.pow_le_pow_left h 2).trans_lt ?_
    rw [mul_pow]
    omega

theorem large_exponent (hn : 9 ≤ n) : (n^2 + 2*n)^2 < 3^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 2*((n+1)^2 + 2*(n+1)) ≤ 3*(n^2 + 2*n) := by nlinarith
    have h' := Nat.pow_le_pow_left h 2
    rw [mul_pow,mul_pow] at h'
    rw [pow_succ 3]
    omega

theorem room_estimate (hk : 4 ≤ k) (h1 : 4*5^k < w) (h2 : 3^n ≤ w)
    (hm : m ≤ k*n) : m*(Nat.sqrt w + 3*(k+1)) < w := by
  have hsq : (m + 3*(k+1))^2 < w := by
    by_cases h : n ≤ 2*k
    · refine (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ _) 2).trans_lt
        ((small_exponent hk).trans h1)
      exact hm.trans (by rw [show 2*k^2 = k*(2*k) by ring]; exact Nat.mul_le_mul_left _ h)
    have hn : 9 ≤ n := by omega
    apply lt_of_lt_of_le _ h2
    refine (Nat.pow_le_pow_left ?_ 2).trans_lt (large_exponent hn)
    exact Nat.add_le_add (hm.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)))
      (by omega)
  have hs : m + 3*(k+1) ≤ Nat.sqrt w := Nat.le_sqrt.mpr (by rw [← sq]; exact hsq.le)
  have hl := Nat.mul_le_mul_left (Nat.sqrt w + 3*(k+1)) hs
  nlinarith [Nat.sqrt_le w]

theorem product_seven (hk : 4 ≤ k) : 5^k ≤ 15*7^(k-2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-2 = k-2+1 by omega,pow_succ,pow_succ]
    omega

theorem shift_count (hk : 0 < k) : 2*k < 3^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem prime_sizes {I : Type} [Fintype I] {q : I → ℕ}
    (hp : ∀ i, (q i).Prime) (ho : ∀ i, q i ≠ 2) (hi : Function.Injective q)
    (hk : 4 ≤ Nat.card I) : 5^Nat.card I ≤ ∏ i, q i := by
  classical
  have h1 (i : I) : 3 ≤ q i := by have := (hp i).two_le; have := ho i; omega
  have : Nonempty I := Finite.card_pos_iff.mp (by omega)
  obtain ⟨a,ha⟩ : ∃ a, ∀ j, j ≠ a → q j ≠ 3 := by
    by_cases h : ∃ a, q a = 3
    · obtain ⟨a,h⟩ := h
      exact ⟨a,fun j h' h'' => h' (hi (h''.trans h.symm))⟩
    exact ⟨Classical.arbitrary _,fun j _ e => h ⟨j,e⟩⟩
  let S := Finset.univ.erase a
  have hs : S.card = Nat.card I - 1 := by
    simp only [S,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨b,hb,hb'⟩ : ∃ b ∈ S, ∀ j ∈ S, j ≠ b → q j ≠ 5 := by
    by_cases h : ∃ b ∈ S, q b = 5
    · obtain ⟨b,hb,h⟩ := h
      exact ⟨b,hb,fun j _ h' h'' => h' (hi (h''.trans h.symm))⟩
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨b,hb, fun j hj _ e => h ⟨j,hj,e⟩⟩
  have h5 (i : I) (h : i ∈ S) : 5 ≤ q i := by
    have := ha i (Finset.mem_erase.mp h).1
    have h4 : q i ≠ 4 := fun e => (by have := hp i; rw [e] at this; contradiction)
    have := h1 i
    omega
  have h7 (i : I) (h : i ∈ S.erase b) : 7 ≤ q i := by
    obtain ⟨h',hs'⟩ := Finset.mem_erase.mp h
    have := hb' i hs' h'
    have h6 : q i ≠ 6 := fun e => (by have := hp i; rw [e] at this; contradiction)
    have := h5 i hs'
    omega
  apply (product_seven hk).trans
  rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ a),
    ← Finset.mul_prod_erase S q hb,← mul_assoc]
  refine Nat.mul_le_mul (Nat.mul_le_mul (h1 a) (h5 b hb)) ?_
  have h := Finset.prod_le_prod h7
  rwa [Finset.prod_const,Finset.card_erase_of_mem hb,hs,Nat.sub_sub] at h

def sizeInfo (m k : ℕ) := 3^k ≤ m ∧ (4 ≤ k → 5^k ≤ m)

theorem prime_info {I : Type} [Finite I] {q : I → ℕ}
    (hp : ∀ i, (q i).Prime) (ho : ∀ i, q i ≠ 2) (hi : Function.Injective q)
    (hm : 0 < m) (hd : ∀ i, q i ∣ m) : sizeInfo m (Nat.card I) := by
  classical
  let := Fintype.ofFinite I
  have h0 : ∏ i, q i ≤ m := Nat.le_of_dvd hm (Fintype.prod_dvd_of_isRelPrime
    (fun i j h => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h))) hd)
  refine ⟨le_trans ?_ h0, fun hk => (prime_sizes hp ho hi hk).trans h0⟩
  have h1 (i : I) (_ : i ∈ Finset.univ) : 3 ≤ q i := by
    have := (hp i).two_le
    have := ho i
    omega
  simpa only [Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card]
    using Finset.prod_le_prod h1

theorem tight_sizes (hs : sizeInfo m k) (h1 : 4*m < w) (h2 : w ≤ k*m+1) :
    4 ≤ k ∧ w < m^2 ∧ 4*5^k < w := by
  have hk : 4 ≤ k := by
    by_contra! h
    have h' := Nat.mul_le_mul_right m (show k ≤ 3 from by omega)
    have hm := Nat.lt_of_lt_of_le (show 0 < 3^k by positivity) hs.1
    omega
  have hm := hs.2 hk
  have h : 2*k+1 < m := (SylowAbelian.large_power hk).trans_le hm
  exact ⟨hk,by nlinarith [Nat.mul_le_mul_right m (show k+1 ≤ m by omega)],
    (Nat.mul_le_mul_left _ hm).trans_lt h1⟩

end RoomBounds

/- ## Three collections of regular orbits on dense blocks -/

section SpaceLabels

open SylowAbelian
attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
  [Module (ZMod r) V] {ρ : Linear (ZMod r) G V} {M : Subgroup (V ≃ₗ[ZMod r] V)}
  [Finite V] [Nontrivial V] {k : ℕ}

theorem field_size_le (hF : IsField (operators ρ)) :
    Nat.card (operators ρ) ≤ Nat.card V := by
  let E := operators ρ
  let := hF.toField
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact Nat.card_le_card_of_injective (fun e : E => e • v) (smul_left_injective E hv)

theorem field_lower (hF : IsField (operators ρ)) (hr : r ≠ 2) :
    3^Module.finrank (ZMod r) (operators ρ) ≤ Nat.card V := by
  have h : 3 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  apply le_trans _ (field_size_le hF)
  rw [weight_card]
  exact Nat.pow_le_pow_left h _

theorem four_lower (hF : IsField (operators ρ))
    (ho : ¬2 ∣ Nat.card ρ.range) (h4 : 4 ∣ Nat.card (operators ρ)-1) :
    4*Nat.card ρ.range < Nat.card V := by
  have h1 : Nat.Coprime 4 (Nat.card ρ.range) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 2
  have h2 := h1.mul_dvd_of_dvd_of_dvd h4 (scalar_divides hF)
  have hs := field_size_le hF
  let := hF.toField
  have hq : 1 < Nat.card (operators ρ) := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  exact (Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hq) h2)
    (Nat.sub_lt (by omega) (by decide))).trans_le hs

omit [Nontrivial V] in
theorem free_count {s : ℕ} (hs : 0 < s)
    (hf : ∀ g ∈ M, g ≠ 1 → Nat.card {x : V | g x = x} ≤ s) :
    Nat.card V ≤ Nat.card {v : V | regPoint M v} + Nat.card M * s := by
  classical
  let := Fintype.ofFinite M
  let B (g : M) : Set V := if g = 1 then {0} else {v : V | g.val v = v}
  have hb (g : M) : Nat.card (B g) ≤ s := by
    unfold B
    split_ifs with h
    · rw [Nat.card_coe_set_eq,Set.ncard_singleton]
      exact hs
    exact hf g.val g.property (fun h' => h (Subtype.ext h'))
  let Γ := {v : V | regPoint M v} ⊕ (Σ g : M, B g)
  let u : Γ → V := fun x => match x with
    | .inl v => v.val
    | .inr y => y.2.val
  have h : Function.Surjective u := by
    intro v
    by_cases he : v = 0
    · exact ⟨Sum.inr ⟨1,⟨v,by simp [B,he]⟩⟩,rfl⟩
    by_cases h : regPoint M v
    · exact ⟨Sum.inl ⟨v,h⟩,rfl⟩
    obtain ⟨g,hg,hg'⟩ := not_forall.mp (fun e => h ⟨he,e⟩) |>.imp
      (fun g e => not_imp.mp e)
    exact ⟨Sum.inr ⟨g,⟨v,by simp only [B,hg',↓reduceIte]; exact hg⟩⟩,rfl⟩
  have hc := Nat.card_le_card_of_surjective _ h
  unfold Γ at hc
  rw [Nat.card_sum,Nat.card_sigma] at hc
  apply hc.trans
  apply Nat.add_le_add_left
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun (g : M) _ => hb g))

theorem scalar_palettes (hF : IsField (operators ρ)) (hr : r ≠ 2)
    (ha : separates ρ.range) (ho : ¬2 ∣ Nat.card ρ.range)
    (h4 : 4 ∣ Nat.card (operators ρ)-1)
    (h : respectsGroup ρ.range M) (hm : IsPGroup 2 M)
    (hn : sizeInfo (Nat.card ρ.range) k)
    (hw : Nat.card V ≤ k * Nat.card ρ.range + 1) : palettes M k := by
  obtain ⟨hk,hw',hs⟩ := tight_sizes hn (four_lower hF ho h4) hw
  have h2 : Nat.card M ≤ k * Module.finrank (ZMod r) (operators ρ) := by
    let := hF.toField
    rw [← Subgroup.card_ker_mul_card_range (conjugation h)]
    exact Nat.mul_le_mul (kernel_bound ha ho h hm hw' hw)
      (Nat.le_of_dvd (Module.finrank_pos (R:=ZMod r) (M:=operators ρ)) (field_divides hF h))
  have h3 := room_estimate hk hs (field_lower hF hr) h2
  have h4' : 0 < Nat.sqrt (Nat.card V) := Nat.sqrt_pos.mpr Nat.card_pos
  have h5 := free_count (M:=M) h4' (fun g hg h' =>
    Nat.le_sqrt.mpr (by rw [← sq]; exact fixed_square ha h hw' g hg h'))
  refine orbit_classes M (X:={v : V | regPoint M v}) (fun _ hv => hv) ?_
  rw [mul_add,mul_comm (Nat.card M) (3*_)] at h3
  omega

end SpaceLabels

end SylowWeights

#print axioms SylowWeights.local_invariant
#print axioms SylowWeights.field_kernel
#print axioms SylowWeights.field_divides
#print axioms SylowWeights.weight_card
#print axioms SylowWeights.four_or_odd
#print axioms SylowWeights.odd_degree_central
#print axioms SylowWeights.aut_operator
#print axioms SylowWeights.scalar_divides
#print axioms SylowWeights.commutes_field
#print axioms SylowWeights.scalar_regular
#print axioms SylowWeights.small_exponent
#print axioms SylowWeights.large_exponent
#print axioms SylowWeights.room_estimate
#print axioms SylowWeights.product_seven
#print axioms SylowWeights.shift_count
#print axioms SylowWeights.prime_sizes
#print axioms SylowWeights.prime_info
#print axioms SylowWeights.tight_sizes
#print axioms SylowWeights.field_size_le
#print axioms SylowWeights.field_lower
#print axioms SylowWeights.four_lower
#print axioms SylowWeights.free_count
#print axioms SylowWeights.scalar_palettes
