import Power

/-!
# Regular vectors for odd p-groups with extra commuting automorphisms

The degree and the field are arbitrary. First use the exact prime
divisors of the linear group orders and the binary coloring theorem.
Then adjoin the commuting automorphism and argue on the kernel and
range of a singular operator, whenever there is one.
-/

namespace SylowOdd

open MulAction Subgroup SylowPower

/- ## Odd prime parts of the orders of the linear groups -/

section Valuation

variable {p q e : ℕ} [Fact p.Prime]

def isPeriod (p q e : ℕ) := 0 < e ∧ ∀ n, p ∣ q^n - 1 ↔ e ∣ n

theorem exists_period (hq : 1 < q) (h : ¬p ∣ q) : ∃ e, isPeriod p q e := by
  let u := Units.mk0 (q : ZMod p) (mt (ZMod.natCast_eq_zero_iff q p).mp h)
  refine ⟨orderOf u,orderOf_pos u,fun n => ?_⟩
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ q^n from Nat.one_le_pow _ _ (by omega)),
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,orderOf_dvd_iff_pow_eq_one,
    ← Units.val_inj,Units.val_pow_eq_pow_val,Units.val_one]
  exact eq_comm

theorem order_step (hq : 1 < q) (h : ¬p ∣ q) (n : ℕ) :
    multiplicity p (linearOrder q (n+1)) =
      multiplicity p (q ^ (n+1) - 1) + multiplicity p (linearOrder q n) := by
  have hn := Nat.one_lt_pow (Nat.succ_ne_zero n) hq
  have hp : q ^ n ≠ 0 := by positivity
  have hd := (linearOrder_pos hq n).ne'
  rw [linearOrder_succ, Nat.multiplicity_mul (show q^(n+1)-1 ≠ 0 from (Nat.sub_pos_of_lt hn).ne')
    (mul_ne_zero hp hd),Nat.multiplicity_mul hp hd,Nat.multiplicity_pow,
    multiplicity_eq_zero_of_not_dvd h,mul_zero,zero_add]

theorem order_between (hq : 1 < q) (h : ¬p ∣ q) (he : isPeriod p q e)
    (m : ℕ) {i : ℕ} (hi : i < e) :
    multiplicity p (linearOrder q (e*m+i)) = multiplicity p (linearOrder q (e*m)) := by
  induction i with
  | zero => rw [add_zero]
  | succ i ih =>
    have hne : ¬p ∣ q^(e*m+(i+1)) - 1 := by
      rw [he.2,Nat.dvd_add_right (dvd_mul_right e m)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hi
    rw [← add_assoc,order_step hq h,add_assoc,multiplicity_eq_zero_of_not_dvd hne,
      zero_add,ih (by omega)]

theorem block_step (hp : Odd p) (hq : 1 < q) (h : ¬p ∣ q) (he : isPeriod p q e) (m : ℕ) :
    multiplicity p (linearOrder q (e*(m+1))) =
      multiplicity p (q^e-1) + multiplicity p (m+1) +
        multiplicity p (linearOrder q (e*m)) := by
  have heq : e*(m+1) = e*m + (e-1) + 1 := by
    have he' := he.1
    rw [mul_add,mul_one]
    omega
  have hp' : ¬ p ∣ q^e := fun hd => h ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  have hz := Nat.multiplicity_pow_sub_pow hp (Nat.one_lt_pow he.1.ne' hq)
    ((he.2 e).mpr dvd_rfl) hp' (Nat.succ_ne_zero m)
  rw [one_pow,← pow_mul] at hz
  rw [heq,order_step hq h,← heq,hz,order_between hq h he _ (Nat.sub_lt he.1 (by decide))]

theorem first_block (hp : Odd p) (hq : 1 < q) (h : ¬p ∣ q) (he : isPeriod p q e) :
    multiplicity p (linearOrder q e) = multiplicity p (q^e-1) := by
  have heq := block_step hp hq h he 0
  simpa only [mul_zero,zero_add,mul_one,show linearOrder q 0 = 1 by simp [linearOrder],
    multiplicity_eq_zero_of_not_dvd (Nat.Prime.not_dvd_one (Fact.out : p.Prime)),add_zero] using heq

theorem block_order (hp : Odd p) (hq : 1 < q) (h : ¬p ∣ q) (he : isPeriod p q e) (m : ℕ) :
    multiplicity p (linearOrder q (e*m)) =
      m * multiplicity p (linearOrder q e) + multiplicity p m.factorial := by
  induction m with
  | zero => simp [linearOrder]
  | succ m ih =>
    rw [block_step hp hq h he,ih,Nat.factorial_succ,
      Nat.multiplicity_mul (Nat.succ_ne_zero _) (Nat.factorial_pos _).ne',
      ← first_block hp hq h he,add_mul,one_mul,Nat.succ_eq_add_one]
    omega

variable {G : Type} [Group G] [Finite G]

theorem at_sylow (P : Sylow p G) :
    multiplicity p (Nat.card P) = multiplicity p (Nat.card G) := by
  rw [← P.toSubgroup.index_mul_card,
    Nat.multiplicity_mul P.toSubgroup.index_pos.ne' Nat.card_pos.ne',
    multiplicity_eq_zero_of_not_dvd P.not_dvd_index,zero_add]

theorem index_prime (H : Subgroup G)
    (he : multiplicity p (Nat.card H) = multiplicity p (Nat.card G)) :
    ¬p ∣ H.index := by
  rw [← H.index_mul_card, Nat.multiplicity_mul H.index_pos.ne' Nat.card_pos.ne'] at he
  have hn := Nat.multiplicity_eq_zero_iff.mp (show multiplicity p H.index = 0 by omega)
  exact (hn.resolve_left (Fact.out : p.Prime).ne_one).resolve_left H.index_pos.ne'

omit [Finite G] in
theorem group_inside {L : Type} [Group L] [Finite L] (hG : IsPGroup p G)
    (ρ : G →* L) (H : Subgroup L) (hi : ¬p ∣ H.index) :
    ∃ t : L, ∀ g : G, t⁻¹ * (ρ g * t) ∈ H := by
  let := MulAction.compHom (L ⧸ H) ρ
  rw [index_eq_card] at hi
  obtain ⟨a,ha⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card (L ⧸ H) hi
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨t,fun g => QuotientGroup.eq.mp (ha g).symm⟩

end Valuation

/- ## Regular vectors and two orbits at the first block size -/

section Orbits

variable {p e : ℕ} [Fact p.Prime] {k W : Type} [Field k] [Fintype k] [AddCommGroup W]
    [Module k W] [Module.Finite k W]

local instance finiteTransform [Finite W] : Finite (W ≃ₗ[k] W) :=
  Finite.of_injective _ LinearEquiv.coe_injective

theorem orbit_nonzero (k : Type) [Field k] [Module k W] [Module.Finite k W] {x : W}
    (hx : x ≠ 0) : orbit (W ≃ₗ[k] W) x = {z | z ≠ 0} := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact fun hz => hx (g.injective ((show g x = 0 from hz).trans (map_zero g).symm))
  intro hy
  let f := LinearEquiv.toSpanNonzeroSingleton k W x hx
  let u := LinearEquiv.toSpanNonzeroSingleton k W y hy
  obtain ⟨a,ha⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans u)
  refine ⟨a,?_⟩
  have h := ha (f 1)
  rw [LinearEquiv.trans_apply,f.symm_apply_apply] at h
  change a x = y
  simpa only [u,f,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using h.symm

theorem nonzero_index [Finite W] {x : W} (hx : x ≠ 0) :
    (stabilizer (W ≃ₗ[k] W) x).index = Fintype.card k ^ Module.finrank k W - 1 := by
  classical
  let := Fintype.ofFinite W
  rw [index_stabilizer, orbit_nonzero k hx,show {z : W | z ≠ 0} = ({0} : Set W)ᶜ from rfl,
    Set.ncard_compl,Set.ncard_singleton,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k)]

theorem free_block [Finite W] (hp : Odd p) (hq : ¬ p ∣ Fintype.card k)
    (he : isPeriod p (Fintype.card k) (Module.finrank k W))
    (R : Sylow p (W ≃ₗ[k] W)) {x : W} (hx : x ≠ 0)
    {g : W ≃ₗ[k] W} (hg : g ∈ R.toSubgroup) (hf : g x = x) : g = 1 := by
  let H := stabilizer (W ≃ₗ[k] W) x
  have h : multiplicity p (Nat.card H) = 0 := by
    have ht := congrArg (multiplicity p) H.index_mul_card
    rw [Nat.multiplicity_mul H.index_pos.ne' Nat.card_pos.ne',linear_card k W rfl,
      first_block hp Fintype.one_lt_card hq he,show H.index = _ from nonzero_index (k:=k) hx] at ht
    omega
  have hn := ((Nat.multiplicity_eq_zero_iff.mp h).resolve_left (Fact.out : p.Prime).ne_one
    ).resolve_left Nat.card_pos.ne'
  have hcard : Nat.card (R.toSubgroup ⊓ H : Subgroup _) = 1 :=
    IsPGroup.card_eq_or_dvd R.isPGroup.to_inf_left |>.resolve_right
      fun hd => hn (hd.trans (Subgroup.card_dvd_of_le inf_le_right))
  exact (eq_bot_iff_forall _).mp (Subgroup.card_eq_one.mp hcard) g ⟨hg,hf⟩

/-- A nontrivial scalar of order prime to p suffices. -/
def extraScalar (p : ℕ) (k : Type) [Field k] : Prop :=
  ∃ a : k, a ≠ 1 ∧ a ≠ 0 ∧ ∃ m : ℕ, m.Coprime p ∧ a^m = 1

omit [Fintype k] [Module.Finite k W] [Fact p.Prime] in
theorem no_scalar {g : W ≃ₗ[k] W} {z : W} (hz : z ≠ 0) {a : k} (h : g z = a • z)
    {m n : ℕ} (hm : a^m = 1) (hn : g^n = 1) (he : m.Coprime n) : a = 1 := by
  have hp (i : ℕ) : (g^i) z = a^i • z := by
    induction i with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,pow_succ,mul_smul]
  have hy := hp n
  rw [hn] at hy
  have hh : a^n = 1 := smul_left_injective k hz (hy.symm.trans (one_smul k z).symm)
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes he (orderOf_dvd_iff_pow_eq_one.mpr hm)
    (orderOf_dvd_iff_pow_eq_one.mpr hh)

omit [Fintype k] [Module.Finite k W] [Fact p.Prime] in
theorem two_labels [Nontrivial W] (hs : extraScalar p k) (R : Sylow p (W ≃ₗ[k] W)) :
    ∃ z : Bool → W, (∀ b, z b ≠ 0) ∧
      ∀ g ∈ R.toSubgroup, ∀ b d, g (z b) = z d → d = b := by
  obtain ⟨a,ha,ha0,m,hc,hm⟩ := hs
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have h (g : W ≃ₗ[k] W) (hg : g ∈ R.toSubgroup) (he : g x = a • x) : False := by
    obtain ⟨r,hr⟩ := R.isPGroup (⟨g,hg⟩ : R.toSubgroup)
    exact ha (no_scalar hx he hm (show g^(p^r) = 1 from congrArg Subtype.val hr) (hc.pow_right r))
  refine ⟨fun b => if b then a • x else x,?_,?_⟩
  · rintro (_|_)
    · exact hx
    exact smul_ne_zero ha0 hx
  intro g hg b d
  cases b <;> cases d <;> intro he
  · rfl
  · exact (h g hg he).elim
  · apply (h g⁻¹ (inv_mem hg) ?_).elim
    change g (a • x) = x at he
    change g.symm x = _
    exact (congrArg g.symm he.symm).trans (g.symm_apply_apply _)
  rfl

abbrev Piece (k : Type) (e : ℕ) := Fin e → k

theorem piece_index {n : ℕ} (hp : Odd p) (hq : ¬ p ∣ Fintype.card k)
    (he : isPeriod p (Fintype.card k) e)
    (Y : Sylow p (Equiv.Perm (Fin n))) (R : Sylow p (Piece k e ≃ₗ[k] Piece k e)) :
    ¬p ∣ (planeGroup Y.toSubgroup R.toSubgroup).index := by
  have : NeZero e := ⟨he.1.ne'⟩
  have d : Module.finrank k (Piece k e) = e := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have f : Module.finrank k (Fin n → Piece k e) = e*n := by
    rw [Module.finrank_pi_fintype]
    simp [d,mul_comm]
  apply index_prime
  rw [plane_card, Nat.card_fin, Nat.multiplicity_mul Nat.card_pos.ne'
    (pow_ne_zero _ Nat.card_pos.ne'),Nat.multiplicity_pow,at_sylow Y,at_sylow R,
    Nat.card_perm,Nat.card_fin,linear_card k (Piece k e) d,linear_card k _ f,
    block_order hp Fintype.one_lt_card hq he,add_comm]

def twoBlocks (p : ℕ) (k : Type) [Field k] (e : ℕ) :=
  ∀ R : Sylow p (Piece k e ≃ₗ[k] Piece k e), ∃ z : Bool → Piece k e, (∀ b, z b ≠ 0) ∧
    ∀ g ∈ R.toSubgroup, ∀ b d, g (z b) = z d → d = b

theorem piece_free {I : Type} [Finite I] (hp : Odd p) (hq : ¬ p ∣ Fintype.card k)
    (he : isPeriod p (Fintype.card k) e) (hs : twoBlocks p k e)
    (Y : Sylow p (Equiv.Perm I)) (R : Sylow p (Piece k e ≃ₗ[k] Piece k e)) :
    ∃ x : I → Piece k e, ∀ u ∈ planeGroup Y.toSubgroup R.toSubgroup, u x = x → u = 1 := by
  have : NeZero e := ⟨he.1.ne'⟩
  obtain ⟨z,hz,hd⟩ := hs R
  obtain ⟨c,hc⟩ := binary_color (X:=I) hp Y.isPGroup
  refine ⟨fun i => z (c i),?_⟩
  rintro _ ⟨σ,hσ,g,hg,rfl⟩ h
  have heq (i : I) : g i (z (c (σ.symm i))) = z (c i) := congrFun h i
  have hσ' : σ = 1 := by
    apply Equiv.Perm.ext
    apply hc ⟨σ,hσ⟩
    intro j
    exact (hd _ (hg (σ j)) _ _ (heq (σ j))).trans (congrArg c (σ.symm_apply_apply j))
  subst σ
  apply LinearEquiv.ext
  intro x
  funext i
  have hd' : isPeriod p (Fintype.card k) (Module.finrank k (Piece k e)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact he
  have hg' : g i = 1 := free_block hp hq hd' R (hz _) (hg i) (heq i)
  change g i (x i) = x i
  rw [hg']
  rfl

variable {G : Type} [Group G]

theorem vector_on_pieces {n : ℕ} (hp : Odd p) (hq : ¬ p ∣ Fintype.card k)
    (he : isPeriod p (Fintype.card k) e) (hs : twoBlocks p k e) (hG : IsPGroup p G)
    (ρ : G →* (Fin n → Piece k e) ≃ₗ[k] (Fin n → Piece k e)) :
    ∃ x, ∀ g, ρ g x = x → ρ g = 1 := by
  obtain ⟨Y⟩ := (inferInstance : Nonempty (Sylow p (Equiv.Perm (Fin n))))
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow p (Piece k e ≃ₗ[k] Piece k e)))
  obtain ⟨x,hx⟩ := piece_free hp hq he hs Y R
  obtain ⟨t,ht⟩ := group_inside hG ρ _ (piece_index hp hq he Y R)
  refine ⟨t x,fun g hg => ?_⟩
  have e : (t⁻¹ * (ρ g * t)) x = x := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hg]
    exact t.symm_apply_apply x
  have h := hx _ (ht g) e
  exact mul_right_cancel ((inv_mul_eq_one.mp h).symm.trans (one_mul _).symm)

theorem multiple_dim {n : ℕ} (hd : Module.finrank k W = e*n)
    (hp : Odd p) (hq : ¬ p ∣ Fintype.card k) (he : isPeriod p (Fintype.card k) e)
    (hs : twoBlocks p k e) (hG : IsPGroup p G) (ρ : G →* W ≃ₗ[k] W) :
    ∃ x, ∀ g, ρ g x = x → ρ g = 1 := by
  let a : W ≃ₗ[k] (Fin n → Piece k e) := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd,Module.finrank_pi_fintype]
    simp [Piece,mul_comm])
  let r := (coordinateChange a).toMonoidHom.comp ρ
  obtain ⟨x,hx⟩ := vector_on_pieces hp hq he hs hG r
  refine ⟨a.symm x,fun g hg => ?_⟩
  apply (coordinateChange a).injective
  rw [map_one]
  apply hx
  change a (ρ g (a.symm x)) = x
  rw [hg,a.apply_symm_apply]

theorem regular_from_labels (hp : Odd p) (hq : ¬ p ∣ Fintype.card k)
    (he : isPeriod p (Fintype.card k) e) (hs : twoBlocks p k e)
    (hG : IsPGroup p G) (ρ : G →* W ≃ₗ[k] W) :
    ∃ x, ∀ g, ρ g x = x → ρ g = 1 := by
  let n := Module.finrank k W
  let V := Fin ((e-1)*n) → k
  let r : G →* (W × V) ≃ₗ[k] (W × V) := {
    toFun g := (ρ g).prodCongr (LinearEquiv.refl k V)
    map_one' := by rw [map_one]; exact LinearEquiv.ext fun _ => rfl
    map_mul' g h := by rw [map_mul]; exact LinearEquiv.ext fun _ => rfl }
  have hd : Module.finrank k (W × V) = e*n := by
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    exact calc
      _ = (1 + (e-1))*n := by rw [add_mul,one_mul]
      _ = _ := by rw [show 1+(e-1) = e by have := he.1; omega]
  obtain ⟨x,hx⟩ := multiple_dim hd hp hq he hs hG r
  refine ⟨x.1,fun g hg => LinearEquiv.ext fun w => ?_⟩
  have h := hx g (Prod.ext hg rfl)
  exact congrArg (fun u : (W × V) ≃ₗ[k] (W × V) => (u (w,0)).1) h

/-- A scalar different from 1 with order prime to p guarantees a regular
vector for the image of any odd p-group over the field. -/
theorem regular_vector (hp : Odd p) (hq : ¬ p ∣ Fintype.card k)
    (hs : extraScalar p k) (hG : IsPGroup p G) (ρ : G →* W ≃ₗ[k] W) :
    ∃ x, ∀ g, ρ g x = x → ρ g = 1 := by
  obtain ⟨e,he⟩ := exists_period Fintype.one_lt_card hq
  have : NeZero e := ⟨he.1.ne'⟩
  exact regular_from_labels hp hq he (fun R => two_labels hs R) hG ρ

end Orbits

/- ## Adjoining an automorphism that commutes with the action -/

section Adjoin

variable {p : ℕ} {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]

abbrev Linear (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] :=
  G →* V ≃ₗ[k] V

def regular (ρ : Linear k G V) (v : V) := ∀ g, ρ g v = v → ∀ w, ρ g w = w

def respects (ρ : Linear k G V) (a : Module.End k V) :=
  ∀ g v, a (ρ g v) = ρ g (a v)

def fixedFree (a : Module.End k V) := ∀ v, a v = v → v = 0

def periodPrime (p : ℕ) (a : Module.End k V) := ∃ m : ℕ, m.Coprime p ∧ a^m = 1

abbrev joined (a : Module.End k V) := Algebra.adjoin k ({a} : Set (Module.End k V))

theorem joined_commutes {ρ : Linear k G V} {a : Module.End k V} (h : respects ρ a)
    (b : joined a) : respects ρ b.val := by
  intro g v
  have he : Commute (ρ g).toLinearMap a := LinearMap.ext fun x => (h g x).symm
  have ht := Algebra.commute_of_mem_adjoin_singleton_of_commute b.property he
  exact DFunLike.congr_fun ht.symm.eq v

local instance finiteEnd [Finite V] : Finite (Module.End k V) :=
  Finite.of_injective _ DFunLike.coe_injective

theorem joined_field [Finite V] [Nontrivial V] {a : Module.End k V}
    (h : ∀ b : joined a, b ≠ 0 → Function.Injective b.val) : IsField (joined a) := by
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro b hb
  have hi : Function.Injective (fun c : joined a => b*c) := by
    intro x y e
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact h b hb (DFunLike.congr_fun (congrArg Subtype.val e) v)
  exact Finite.surjective_of_injective hi 1

theorem scalar_over [Fact p.Prime] [Nontrivial V] {a : Module.End k V} (h : fixedFree a)
    (he : periodPrime p a) (hf : IsField (joined a)) :
    let := hf.toField
    extraScalar p (joined a) := by
  let := hf.toField
  let b : joined a := ⟨a,Algebra.subset_adjoin (Set.mem_singleton a)⟩
  obtain ⟨m,hm,hp⟩ := he
  have hm' : b^m = 1 := Subtype.ext hp
  have hn : b ≠ 1 := by
    intro e
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact hv (h v (DFunLike.congr_fun (congrArg Subtype.val e) v))
  have hne : m ≠ 0 := by
    intro ha
    subst m
    have := (Nat.coprime_zero_left _).mp hm
    exact (Fact.out : p.Prime).ne_one this
  refine ⟨b,hn,fun e => ?_,m,hm,hm'⟩
  rw [e,zero_pow hne] at hm'
  exact zero_ne_one hm'

def scalarCase (p q : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Fintype L], (∃ d : ℕ, Fintype.card L = q^d) →
    ¬p ∣ Fintype.card L → extraScalar p L →
    ∀ (H : Type) [Group H], IsPGroup p H →
      ∀ (U : Type) [AddCommGroup U] [Module L U] [Finite U] (σ : Linear L H U),
        ∃ x, ∀ g, σ g x = x → σ g = 1

theorem odd_scalar [Fact p.Prime] (hp : Odd p) (q : ℕ) : scalarCase p q := by
  intro L _ _ _ hl hs H _ hH U _ _ _ σ
  exact regular_vector hp hl hs hH σ

theorem joined_regular [Fact p.Prime] [Finite k] [Finite V] [Nontrivial V]
    (hp : scalarCase p (Nat.card k)) (hk : ¬p ∣ Nat.card k) (hG : IsPGroup p G)
    (ρ : Linear k G V) (a : Module.End k V)
    (h : respects ρ a) (h0 : fixedFree a) (he : periodPrime p a)
    (hf : IsField (joined a)) : ∃ v, regular ρ v := by
  let := hf.toField
  let := Fintype.ofFinite (joined a)
  have hq : ¬p ∣ Fintype.card (joined a) := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=k)]
    exact fun hd => hk ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  let ρ' : Linear (joined a) G V := {
    toFun g :=
      { toFun := ρ g
        invFun := (ρ g).symm
        left_inv := (ρ g).symm_apply_apply
        right_inv := (ρ g).apply_symm_apply
        map_add' := map_add (ρ g)
        map_smul' b v := (joined_commutes h b g v).symm }
    map_one' := LinearEquiv.ext fun v => (congrArg (fun e : V ≃ₗ[k] V => e v) (map_one ρ))
    map_mul' g t := LinearEquiv.ext fun v =>
      congrArg (fun e : V ≃ₗ[k] V => e v) (map_mul ρ g t) }
  have heq : ∃ d : ℕ, Fintype.card (joined a) = Nat.card k ^ d :=
    ⟨_,by rw [← Nat.card_eq_fintype_card]; exact Module.natCard_eq_pow_finrank (K:=k)⟩
  obtain ⟨v,hv⟩ := hp _ heq hq (scalar_over h0 he hf) G hG V ρ'
  exact ⟨v,fun g hg w => congrArg (fun e : V ≃ₗ[joined a] V => e w) (hv g hg)⟩

end Adjoin

/- ## Combining regular choices in the kernel and range -/

section Fibers

variable {p : ℕ} {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]

def motion (ρ : Linear k G V) (U : Submodule k V)
    (h : ∀ g, ∀ v ∈ U, ρ g v ∈ U) : Linear k G U where
  toFun g :=
    { toFun x := ⟨ρ g x.val,h g _ x.property⟩
      invFun x := ⟨ρ g⁻¹ x.val,h _ _ x.property⟩
      left_inv x := Subtype.ext (by
        change ρ g⁻¹ (ρ g x.val) = _
        rw [map_inv]
        exact (ρ g).symm_apply_apply _)
      right_inv x := Subtype.ext (by
        change ρ g (ρ g⁻¹ x.val) = _
        rw [map_inv]
        exact (ρ g).apply_symm_apply _)
      map_add' x y := Subtype.ext (map_add _ x.val y.val)
      map_smul' a x := Subtype.ext (map_smul (ρ g) a x.val) }
  map_one' := LinearEquiv.ext fun v => Subtype.ext
    (congrArg (fun e : V ≃ₗ[k] V => e v.val) (map_one ρ))
  map_mul' g h := LinearEquiv.ext fun v => Subtype.ext
    (congrArg (fun e : V ≃ₗ[k] V => e v.val) (map_mul ρ g h))

theorem restricted_period (U : Submodule k V) (a : Module.End k V)
    (ha : ∀ v ∈ U, a v ∈ U) (he : periodPrime p a) :
    periodPrime p (a.restrict ha) := by
  obtain ⟨m,hc,hm⟩ := he
  refine ⟨m,hc,LinearMap.ext fun v => Subtype.ext ?_⟩
  have h (n : ℕ) : (((a.restrict ha : Module.End k U)^n) v).val = (a^n) v.val := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact congrArg a ih
  rw [h,hm]
  rfl

theorem fiber_count (b : Module.End k V) {y : V} (hy : y ∈ LinearMap.range b) :
    Nat.card {v // b v = y} = Nat.card (LinearMap.ker b) := by
  obtain ⟨x,rfl⟩ := hy
  let e : {v // b v = b x} ≃ LinearMap.ker b := {
    toFun v := ⟨v.val - x,LinearMap.mem_ker.mpr (by rw [map_sub,v.property,sub_self])⟩
    invFun u := ⟨u.val + x,by rw [map_add,LinearMap.mem_ker.mp u.property,zero_add]⟩
    left_inv v := Subtype.ext (sub_add_cancel v.val x)
    right_inv u := Subtype.ext (add_sub_cancel_right u.val x) }
  exact Nat.card_congr e

/-- In every nonempty fiber choose a point fixed by the full stabilizer of its image. -/
theorem invariant_lift [Fact p.Prime] [Finite V] (hk : ¬p ∣ Nat.card k) (hG : IsPGroup p G)
    (ρ : Linear k G V) {b : Module.End k V} (hb : respects ρ b)
    {y : V} (hy : y ∈ LinearMap.range b) :
    ∃ x, b x = y ∧ ∀ g, ρ g y = y → ρ g x = x := by
  let := MulAction.compHom V ρ
  let H := stabilizer G y
  let W := {v // b v = y}
  let action : MulAction H W := {
    smul g v := ⟨ρ g.val v.val,by rw [hb,v.property]; exact g.property⟩
    one_smul v := Subtype.ext (one_smul G v.val)
    mul_smul g t v := Subtype.ext (mul_smul g.val t.val v.val) }
  have hcard : ¬ p ∣ Nat.card W := by
    rw [show Nat.card W = _ from fiber_count b hy,Module.natCard_eq_pow_finrank (K:=k)]
    exact fun hd => hk ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  obtain ⟨x,hx⟩ := (hG.to_subgroup H).nonempty_fixed_point_of_prime_not_dvd_card W hcard
  exact ⟨x.val,x.property,fun g hg => congrArg Subtype.val (hx ⟨g,hg⟩)⟩

def regularIn (ρ : Linear k G V) (U : Submodule k V) :=
  ∃ x ∈ U, ∀ g, ρ g x = x → ∀ w ∈ U, ρ g w = w

theorem regular_combine [Fact p.Prime] [Finite V] (hk : ¬p ∣ Nat.card k)
    (hG : IsPGroup p G) (ρ : Linear k G V) {b : Module.End k V} (hb : respects ρ b)
    (hU : regularIn ρ (LinearMap.ker b)) (hR : regularIn ρ (LinearMap.range b)) :
    ∃ v, regular ρ v := by
  obtain ⟨x,hx,hu⟩ := hU
  obtain ⟨y,hy,hr⟩ := hR
  obtain ⟨z,hz,hz'⟩ := invariant_lift hk hG ρ hb hy
  refine ⟨z+x,fun g hg w => ?_⟩
  have he : b (z+x) = y := by rw [map_add,hz,LinearMap.mem_ker.mp hx,add_zero]
  have hgy : ρ g y = y := by rw [← he,← hb,hg]
  have hgz := hz' g hgy
  rw [map_add,hgz] at hg
  obtain ⟨v,hv,hv'⟩ := invariant_lift hk hG ρ hb (LinearMap.mem_range_self b w)
  have hgv := hv' g (hr g hgy (b w) (LinearMap.mem_range_self b w))
  have hc := hu g (add_left_cancel hg) (w-v)
    (LinearMap.mem_ker.mpr (by rw [map_sub,hv,sub_self]))
  rw [map_sub,hgv] at hc
  simpa only [sub_add_cancel] using congrArg (· + v) hc

theorem smaller [Finite V] (U : Submodule k V) (hu : U ≠ ⊤) :
    Nat.card U < Nat.card V := by
  have h := Nat.card_le_card_of_injective (fun x : U => x.val) Subtype.val_injective
  apply h.lt_of_ne
  intro he
  have hs := ((Nat.bijective_iff_injective_and_card (fun x : U => x.val)).mpr
    ⟨Subtype.val_injective,he⟩).2
  apply hu
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := hs v
  exact x.property

/-- Extra commuting symmetries give a regular vector even when the
ground field itself has too few nonzero elements. -/
theorem operator_case [Fact p.Prime] [Finite k] [Finite V]
    (hp : scalarCase p (Nat.card k))
    (hk : ¬p ∣ Nat.card k) (hG : IsPGroup p G) (ρ : Linear k G V)
    (a : Module.End k V) (h : respects ρ a) (h0 : fixedFree a) (he : periodPrime p a) :
    ∃ v, regular ρ v := by
  classical
  generalize hsize : Nat.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases subsingleton_or_nontrivial V with hz|hz
    · exact ⟨0,fun _ _ _ => Subsingleton.elim _ _⟩
    by_cases hinj : ∀ b : joined a, b ≠ 0 → Function.Injective b.val
    · exact joined_regular hp hk hG ρ a h h0 he (joined_field hinj)
    have go (U : Submodule k V) (hu : U ≠ ⊤)
        (ha : ∀ v ∈ U, a v ∈ U) (hg : ∀ g, ∀ v ∈ U, ρ g v ∈ U) : regularIn ρ U := by
      have hs : Nat.card U < n := (smaller U hu).trans_eq hsize
      obtain ⟨v,hv⟩ := ih _ hs (motion ρ U hg) (a.restrict ha)
        (fun g u => Subtype.ext (h g u.val))
        (fun u e => Subtype.ext (h0 _ (congrArg Subtype.val e))) (restricted_period U a ha he) rfl
      exact ⟨v.val,v.property,fun g hfix w hw =>
        congrArg Subtype.val (hv g (Subtype.ext hfix) ⟨w,hw⟩)⟩
    push Not at hinj
    obtain ⟨b,hb,hi⟩ := hinj
    have hm := joined_commutes h b
    have hba : ∀ x, b.val (a x) = a (b.val x) := fun x =>
      DFunLike.congr_fun (Algebra.commute_of_mem_adjoin_self b.property).symm.eq x
    have hker : LinearMap.ker b.val ≠ ⊤ := by
      intro e
      apply hb
      exact Subtype.ext (LinearMap.ext fun x => LinearMap.mem_ker.mp
        (show x ∈ LinearMap.ker b.val from e.symm ▸ Submodule.mem_top))
    have hrange : LinearMap.range b.val ≠ ⊤ := by
      intro e
      exact hi (Finite.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp e))
    apply regular_combine hk hG ρ hm
    · apply go _ hker
      · intro v hv
        rw [LinearMap.mem_ker,hba,LinearMap.mem_ker.mp hv,map_zero]
      intro g v hv
      rw [LinearMap.mem_ker,hm,LinearMap.mem_ker.mp hv,map_zero]
    apply go _ hrange
    · rintro _ ⟨u,rfl⟩
      exact ⟨_,hba u⟩
    rintro g _ ⟨u,rfl⟩
    exact ⟨_,hm g u⟩

theorem regular_from_operator [Fact p.Prime] [Finite k] [Finite V] (hp : Odd p)
    (hk : ¬p ∣ Nat.card k) (hG : IsPGroup p G) (ρ : Linear k G V)
    (a : Module.End k V) (h : respects ρ a) (h0 : fixedFree a) (he : periodPrime p a) :
    ∃ v, regular ρ v :=
  operator_case (odd_scalar hp _) hk hG ρ a h h0 he

theorem odd_field_vector [Fact p.Prime] {r : ℕ} [Fact r.Prime] [Finite V]
    [Module (ZMod r) V] (hp : Odd p) (hr : Odd r) (hne : p ≠ r)
    (hG : IsPGroup p G) (ρ : Linear (ZMod r) G V) : ∃ v, regular ρ v := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => (show r ≠ 2 by rintro rfl; exact absurd hr (by decide))
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) (by decide)).mp hd)
  have hs : extraScalar p (ZMod r) := by
    refine ⟨-1,fun h => h2 ?_,neg_ne_zero.mpr one_ne_zero,2,?_,by simp⟩
    · rw [← one_add_one_eq_two]
      exact (congrArg (· + (1 : ZMod r)) h.symm).trans (neg_add_cancel _)
    exact Nat.coprime_two_left.mpr hp
  have hq : ¬p ∣ Fintype.card (ZMod r) := by
    rw [ZMod.card]
    exact mt (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : r.Prime)).mp hne
  obtain ⟨v,hv⟩ := regular_vector hp hq hs hG ρ
  exact ⟨v,fun g hg w => congrArg (fun d : V ≃ₗ[ZMod r] V => d w) (hv g hg)⟩

end Fibers

/- ## The kernel action moved by a commuting prime-power element -/

section Difference

variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod r) V]

def diffSpace (a : Module.End (ZMod r) V) := LinearMap.range (a-1)

theorem diff_mem (a : Module.End (ZMod r) V) (x : V) :
    a x - x ∈ diffSpace a := ⟨x,rfl⟩

theorem diff_stable (a : Module.End (ZMod r) V) : ∀ x ∈ diffSpace a, a x ∈ diffSpace a := by
  rintro _ ⟨v,rfl⟩
  change a (a v - v) ∈ diffSpace a
  rw [map_sub]
  exact diff_mem _ _

theorem diff_action {ρ : Linear (ZMod r) G V} {a : Module.End (ZMod r) V}
    (h : respects ρ a) : ∀ g, ∀ x ∈ diffSpace a, ρ g x ∈ diffSpace a := by
  rintro g _ ⟨v,rfl⟩
  change ρ g (a v - v) ∈ diffSpace a
  rw [map_sub,← h]
  exact diff_mem _ _

theorem diff_free {a : Module.End (ZMod r) V} {n : ℕ} (hn : a^n = 1)
    (hr : ¬r ∣ n) : fixedFree (a.restrict (diff_stable a)) := by
  intro z hz
  have he : a z.val = z.val := congrArg Subtype.val hz
  obtain ⟨x,hx⟩ := z.property
  change a x - x = z.val at hx
  have h (m : ℕ) : (a^m) x = m • z.val + x := by
    induction m with
    | zero => rw [pow_zero,zero_smul,zero_add]; rfl
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_nsmul,he,
        sub_eq_iff_eq_add.mp hx,succ_nsmul,add_assoc]
  have hh := h n
  rw [hn] at hh
  have hc : (n : ZMod r) • z.val = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact add_right_cancel ((show x = n • z.val + x from hh).symm.trans (zero_add _).symm)
  exact Subtype.ext ((smul_eq_zero.mp hc).resolve_left (mt (ZMod.natCast_eq_zero_iff _ _).mp hr))

theorem adjustment [Finite V] {a : Module.End (ZMod r) V}
    (hf : fixedFree (a.restrict (diff_stable a))) (v : diffSpace a) (x : V) :
    ∃ w, a w - w = v.val ∧ w - x ∈ diffSpace a := by
  let b : Module.End (ZMod r) (diffSpace a) := a.restrict (diff_stable a) - 1
  have hi : Function.Injective b := by
    intro u t he
    have h : b (u-t) = 0 := by rw [map_sub,he,sub_self]
    change (a.restrict (diff_stable a)) (u-t) - (u-t) = 0 at h
    exact sub_eq_zero.mp (hf _ (sub_eq_zero.mp h))
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi (v - ⟨_,diff_mem a x⟩)
  have hh : a u.val - u.val = v.val - (a x - x) := congrArg Subtype.val hu
  refine ⟨u.val+x,?_,?_⟩
  · rw [map_add,add_sub_add_comm,hh,sub_add_cancel]
  rw [add_sub_cancel_right]
  exact u.property

/-- Shrink the stabilizer of a prescribed point and clear its action
on the image of a-1. No assumption of semisimplicity is needed here. -/
theorem move_stabilizer [Finite V] (hp : Odd p) (hpr : p ≠ r) (hG : IsPGroup p G)
    (ρ : Linear (ZMod r) G V) {a : Module.End (ZMod r) V} (h : respects ρ a)
    {n : ℕ} (hn : a^n = 1) (hr : ¬r ∣ n) (hc : n.Coprime p) (x : V) :
    ∃ w, ∀ g, ρ g w = w → ρ g x = x ∧ ∀ z, ρ g (a z - z) = a z - z := by
  have hk : ¬p ∣ Nat.card (ZMod r) := by
    rw [Nat.card_eq_fintype_card,ZMod.card]
    exact mt (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : r.Prime)).mp hpr
  have hf := diff_free hn hr
  let u := motion ρ (diffSpace a) (diff_action h)
  obtain ⟨v,hv⟩ := regular_from_operator hp hk hG u _ (fun g z => Subtype.ext (h g z.val))
    hf (restricted_period _ _ _ ⟨n,hc,hn⟩)
  obtain ⟨w,hw,hx⟩ := adjustment hf v x
  refine ⟨w,fun g hg => ?_⟩
  have hg' : u g v = v := by
    apply Subtype.ext
    change ρ g v.val = v.val
    rw [← hw,map_sub,← h,hg]
  have fix (z : V) (hz : z ∈ diffSpace a) : ρ g z = z :=
    congrArg Subtype.val (hv g hg' ⟨z,hz⟩)
  refine ⟨?_,fun z => fix _ (diff_mem _ _)⟩
  have he := fix _ hx
  rw [map_sub,hg] at he
  exact sub_right_injective he

end Difference

end SylowOdd

#print axioms SylowOdd.exists_period
#print axioms SylowOdd.order_step
#print axioms SylowOdd.order_between
#print axioms SylowOdd.block_step
#print axioms SylowOdd.first_block
#print axioms SylowOdd.block_order
#print axioms SylowOdd.at_sylow
#print axioms SylowOdd.index_prime
#print axioms SylowOdd.group_inside
#print axioms SylowOdd.orbit_nonzero
#print axioms SylowOdd.nonzero_index
#print axioms SylowOdd.free_block
#print axioms SylowOdd.no_scalar
#print axioms SylowOdd.two_labels
#print axioms SylowOdd.piece_index
#print axioms SylowOdd.piece_free
#print axioms SylowOdd.vector_on_pieces
#print axioms SylowOdd.multiple_dim
#print axioms SylowOdd.regular_from_labels
#print axioms SylowOdd.regular_vector
#print axioms SylowOdd.joined_commutes
#print axioms SylowOdd.joined_field
#print axioms SylowOdd.scalar_over
#print axioms SylowOdd.odd_scalar
#print axioms SylowOdd.joined_regular
#print axioms SylowOdd.restricted_period
#print axioms SylowOdd.fiber_count
#print axioms SylowOdd.invariant_lift
#print axioms SylowOdd.regular_combine
#print axioms SylowOdd.smaller
#print axioms SylowOdd.operator_case
#print axioms SylowOdd.regular_from_operator
#print axioms SylowOdd.odd_field_vector
#print axioms SylowOdd.diff_mem
#print axioms SylowOdd.diff_stable
#print axioms SylowOdd.diff_action
#print axioms SylowOdd.diff_free
#print axioms SylowOdd.adjustment
#print axioms SylowOdd.move_stabilizer
