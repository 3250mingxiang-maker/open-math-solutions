import Faithful

/-!
# The primes in degree eight over the field of five elements

The two-minima centralize normal p-subgroups for a class of odd primes.
The numerical reduction to p = 3 in degree eight does not need solvability.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## The two part of the linear order over fields of cardinality one modulo four -/

section LineVal

open SylowPower

theorem line_step {q n : ℕ} (hq : 1 < q) (h : ¬2 ∣ q) (h4 : 4 ∣ q-1) (hn : n ≠ 0) :
    multiplicity 2 (q^n - 1) = multiplicity 2 (q-1) + multiplicity 2 n := by
  rcases Nat.even_or_odd n with he | ⟨i,rfl⟩
  · have ht := Nat.multiplicity_pow_two_sub_one hq h hn he
    have hq1 : multiplicity 2 (q+1) = 1 := by
      obtain ⟨a,ha⟩ := h4
      have ha' : ¬2 ∣ 2*a+1 := Nat.not_two_dvd_bit1 _
      rw [show q+1 = 2*(2*a+1) by omega,
        Nat.multiplicity_mul (by decide : (2:ℕ) ≠ 0) (by omega : 2*a+1 ≠ 0),
        multiplicity_eq_zero_of_not_dvd ha',Nat.multiplicity_self (by decide : 1 < (2:ℕ)),
        add_zero]
    omega
  · rw [odd_exponent hq h,multiplicity_eq_zero_of_not_dvd (Nat.not_two_dvd_bit1 i),
      add_zero]

theorem line_order {q : ℕ} (hq : 1 < q) (h : ¬2 ∣ q) (h4 : 4 ∣ q-1) (n : ℕ) :
    multiplicity 2 (linearOrder q n) =
      n * multiplicity 2 (q-1) + multiplicity 2 n.factorial := by
  induction n with
  | zero => simp [linearOrder]
  | succ n ih =>
    rw [linearOrder_step hq h,line_step hq h h4 (by omega : n+1 ≠ 0),ih,Nat.factorial_succ,
      Nat.multiplicity_mul (by omega : n+1 ≠ 0) (Nat.factorial_pos n).ne',add_mul,one_mul]
    omega

variable {k V : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V]

local instance finiteLinear [Finite V] : Finite (V ≃ₗ[k] V) :=
  Finite.of_injective _ LinearEquiv.coe_injective

theorem line_card : Nat.card (k ≃ₗ[k] k) = Fintype.card k - 1 := by
  rw [linear_card k k (Module.finrank_self k),linearOrder_succ]
  simp [linearOrder]

theorem line_index {n : ℕ} (h : ¬2 ∣ Fintype.card k) (h4 : 4 ∣ Fintype.card k - 1)
    (Y : Sylow 2 (Equiv.Perm (Fin n))) (R : Sylow 2 (k ≃ₗ[k] k)) :
    ¬2 ∣ (planeGroup Y.toSubgroup R.toSubgroup).index := by
  have f : Module.finrank k (Fin n → k) = n := by
    rw [Module.finrank_pi,Fintype.card_fin]
  apply odd_index
  rw [plane_card,Nat.card_fin,Nat.multiplicity_mul Nat.card_pos.ne'
    (pow_ne_zero _ Nat.card_pos.ne'),Nat.multiplicity_pow,sylow_val Y,sylow_val R,
    Nat.card_perm,Nat.card_fin,line_card,linear_card k _ f,
    line_order Fintype.one_lt_card h h4,add_comm]

theorem line_min_index (R : Sylow 2 (k ≃ₗ[k] k))
    {a : ℕ} (ha : 3 ≤ a) (hc : a.Coprime 2) (hd : a ∣ Fintype.card k - 1) :
    3 ≤ R.toSubgroup.index := by
  rw [← line_card,← R.toSubgroup.card_mul_index] at hd
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp R.isPGroup
  rw [hn] at hd
  exact ha.trans (Nat.le_of_dvd R.toSubgroup.index_pos ((hc.pow_right n).dvd_of_dvd_mul_left hd))

theorem line_free {I : Type} [Finite I] (Y : Sylow 2 (Equiv.Perm I))
    (R : Sylow 2 (k ≃ₗ[k] k)) (hi : 3 ≤ R.toSubgroup.index) :
    ∃ v : I → k, ∀ u ∈ planeGroup Y.toSubgroup R.toSubgroup, u v = v → u = 1 := by
  obtain ⟨b,hb⟩ := three_cosets R.toSubgroup hi
  obtain ⟨c,hc⟩ := ternary_color (X:=I) Y.isPGroup
  let v := fun i => b (c i) 1
  refine ⟨v,?_⟩
  rintro _ ⟨σ,hσ,g,hg,rfl⟩ hx
  have he (i : I) : g i * b (c (σ.symm i)) = b (c i) := by
    apply LinearEquiv.ext
    intro a
    rw [show a = a • (1 : k) from (mul_one _).symm, _root_.map_smul, _root_.map_smul]
    exact congrArg (fun z : k => a • z) (congrFun hx i)
  have es : σ = 1 := by
    apply Equiv.Perm.ext
    apply hc ⟨σ,hσ⟩
    intro j
    exact (hb _ _ _ (hg (σ j)) (he (σ j))).trans
      (congrArg c (σ.symm_apply_apply j))
  subst σ
  apply LinearEquiv.ext
  intro x
  funext i
  have eg : g i = 1 := mul_right_cancel ((he i).trans (one_mul _).symm)
  change g i (x i) = x i
  rw [eg]
  rfl

variable {G : Type} [Group G]

theorem vector_on_lines {n : ℕ} (h : ¬2 ∣ Fintype.card k)
    (h4 : 4 ∣ Fintype.card k - 1) {a : ℕ} (ha : 3 ≤ a) (hc : a.Coprime 2)
    (hd : a ∣ Fintype.card k - 1) (hG : IsPGroup 2 G)
    (ρ : G →* (Fin n → k) ≃ₗ[k] (Fin n → k)) :
    ∃ x, ∀ g, ρ g x = x → ρ g = 1 := by
  obtain ⟨Y⟩ := (inferInstance : Nonempty (Sylow 2 (Equiv.Perm (Fin n))))
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 2 (k ≃ₗ[k] k)))
  obtain ⟨x,hp⟩ := line_free Y R (line_min_index R ha hc hd)
  obtain ⟨t,ht⟩ := SylowOdd.group_inside hG ρ _ (line_index h h4 Y R)
  refine ⟨t x,fun g hx => ?_⟩
  have e : (t⁻¹ * (ρ g * t)) x = x := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hx]
    exact t.symm_apply_apply x
  have he := hp _ (ht g) e
  exact mul_right_cancel ((inv_mul_eq_one.mp he).symm.trans (one_mul _).symm)

theorem line_vector [Module.Finite k V] (h : ¬2 ∣ Fintype.card k)
    (h4 : 4 ∣ Fintype.card k - 1) {a : ℕ} (ha : 3 ≤ a) (hc : a.Coprime 2)
    (hd : a ∣ Fintype.card k - 1) (hG : IsPGroup 2 G)
    (ρ : G →* V ≃ₗ[k] V) : ∃ x, ∀ g, ρ g x = x → ρ g = 1 := by
  let e := Module.finBasis k V |>.equivFun
  let r := (coordinateChange e).toMonoidHom.comp ρ
  obtain ⟨x,hp⟩ := vector_on_lines h h4 ha hc hd hG r
  refine ⟨e.symm x,fun g hx => ?_⟩
  apply (coordinateChange e).injective
  rw [map_one]
  apply hp
  change e (ρ g (e.symm x)) = x
  rw [hx,e.apply_symm_apply]

end LineVal

/- ## Centralizing normal odd subgroups by passing to the chief factors -/

section NormalActive

variable {G Q : Type} [Group G] [Group Q] [Finite G] {p : ℕ} [Fact p.Prime]

def linePrime (p : ℕ) := ¬2 ∣ p ∧ 4 ∣ p-1 ∧ ∃ a, 3 ≤ a ∧ Nat.Coprime a 2 ∧ a ∣ p-1

theorem line_kernel {f : G →* Q} (hf : Function.Surjective f) (h : elemSection p f.ker)
    (hp : linePrime p) (P R : Sylow 2 G) {M : Subgroup G}
    (hm : Minimal (· ∈ Set.range (hit P R)) M) :
    ∀ s ∈ M, ∀ z ∈ f.ker, Commute s z := by
  obtain ⟨F⟩ := module_exists h
  obtain ⟨h2,h4,a,ha,hc,hd⟩ := hp
  have hne : 2 ≠ p := fun e => h2 (dvd_of_eq e)
  rw [← ZMod.card p] at h2 h4 hd
  obtain ⟨v,hv⟩ := line_vector h2 h4 ha hc hd (lifting_p f P)
    (F.ρ.comp (lifting f P).subtype)
  refine minimal_clear hf h F hne P R hm (C := fun s => ∀ z ∈ f.ker, Commute s z) ?_
  intro w
  refine ⟨v,fun s hs he => ⟨?_,?_⟩⟩
  · have hm : F.ρ s = 1 := hv ⟨s,hs⟩ he
    rw [hm]
    rfl
  intro z hz
  obtain ⟨u,hu⟩ := F.e.surjective ⟨z,hz⟩
  have he' : F.ρ s = 1 := hv ⟨s,hs⟩ he
  have hc := (module_fixed F s u).mp (by rw [he']; rfl)
  rwa [hu] at hc

omit [Fact p.Prime] in
theorem subminimum_image {l : ℕ} [Fact l.Prime] {f : G →* Q} (hf : Function.Surjective f)
    {X : Subgroup G} (h : subminimum l X) : subminimum l (X.map f) := by
  obtain ⟨P,R,M,hm,hM⟩ := h
  obtain ⟨x,rfl⟩ := hm.1
  obtain ⟨U,hu,hl,-⟩ := project_minimal _ hf P R hm
  exact ⟨_,_,_,hu,(map_mono hM).trans hl⟩

/-- A minimal 2-intersection centralizes every normal p-subgroup for
the indicated primes, with no solvability hypothesis on the ambient group. -/
theorem line_normal (hp : linePrime p) (H : Type) [Group H] [Finite H] (T : Subgroup H)
    [T.Normal] (ht : IsPGroup p T) (X : Subgroup H) (hx : subminimum 2 X) :
    ∀ x ∈ X, ∀ y ∈ T, Commute x y := by
  intro x hx' y hy
  by_cases hb : T = ⊥
  · have : y = 1 := mem_bot.mp (hb.le hy)
    rw [this]
    exact Commute.one_right _
  obtain ⟨N,hl,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Subgroup H => M.Normal ∧ M ≠ ⊥) T ⟨inferInstance,hb⟩
  have : N.Normal := hm.1.1
  have hcard : Nat.card (H ⧸ N) < Nat.card H := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hm.1.2)
  let f := QuotientGroup.mk' N
  have hf := QuotientGroup.mk'_surjective N
  have : (T.map f).Normal := Normal.map inferInstance f hf
  have ih := line_normal hp (H ⧸ N) (T.map f) (ht.map f) (X.map f) (subminimum_image hf hx)
  have hxy := (ih _ ⟨x,hx',rfl⟩ _ ⟨y,hy,rfl⟩).symm
  have he : elemSection p f.ker := by
    rw [show f.ker = N from QuotientGroup.ker_mk' N]
    exact prime_chief (ht.to_le hl) hm
  obtain ⟨P,R,M,hmin,hM⟩ := hx
  obtain ⟨n,hn⟩ := primary_minimum P R hmin (hM hx')
  have hc : (2^n).Coprime p := (Nat.prime_two.coprime_iff_not_dvd.mpr hp.1).pow_left _
  apply commute_of_error he hxy hn hc
  apply line_kernel hf he hp P R hmin _ (hM hx')
  change f (x⁻¹ * y * x * y⁻¹) = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_assoc _ (f y),hxy.eq]
  group
termination_by Nat.card H

theorem no_line_contact (hp : linePrime p) (ha : IsPGroup p (active p G)) : ¬contact G p := by
  rintro ⟨X,Y,hX,hY,x,hx,y,hy,hxy⟩
  exact hxy (line_normal hp G (active p G) ha X hX x hx y (subminimum_active hY hy))

end NormalActive

/- ## The order-free prime reduction for degree eight in characteristic five -/

section Eight

open SylowPower
variable {K V : Type} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

theorem gl_eight : linearOrder 5 8 = 412177498341354683437500000000000000000000000 := by
  norm_num [linearOrder,Fin.prod_univ_succ]

theorem gl_no_cube (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : ¬ p^3 ∣ linearOrder 5 8 := by
  rw [gl_eight]
  intro hd
  have hp : p.Prime := Fact.out
  have h := (dvd_pow_self p (by decide : (3 : ℕ) ≠ 0)).trans hd
  rw [show 412177498341354683437500000000000000000000000 = 2^23*3^5*5^28*7*11*13^2*31^2*71*313*19531 by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with ((((((((d | d) | d) | d) | d) | d) | d) | d) | d) | d
  · have he := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num : Nat.Prime 2) d
    exact h2 he
  · have he := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num : Nat.Prime 3) d
    exact h3 he
  · have he := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num : Nat.Prime 5) d
    exact h5 he
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp d
    subst p
    exact absurd hd (by decide)
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp d
    subst p
    exact absurd hd (by decide)
  · have he := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num : Nat.Prime 13) d
    subst p
    exact absurd hd (by decide)
  · have he := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num : Nat.Prime 31) d
    subst p
    exact absurd hd (by decide)
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 71)).mp d
    subst p
    exact absurd hd (by decide)
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 313)).mp d
    subst p
    exact absurd hd (by decide)
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19531)).mp d
    subst p
    exact absurd hd (by decide)

theorem gl_nonzero (h2 : p ≠ 2) (h3 : p ≠ 3) (h : p ∣ 5^8-1) :
    p = 13 ∨ p = 313 := by
  have hp : p.Prime := Fact.out
  rw [show 5^8-1 = 2^5*3*13*313 by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with ((d | d) | d) | d
  · have he := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num : Nat.Prime 2) d
    exact (h2 he).elim
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp d
    exact (h3 he).elim
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).mp d
    exact .inl he
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 313)).mp d
    exact .inr he

theorem cube_bound (h : ¬ p^3 ∣ Nat.card K) : abelianSylows p K := by
  intro P
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp P.isPGroup
  have ht : n < 3 := by
    by_contra! he
    exact h ((Nat.pow_dvd_pow p he).trans (hn ▸ P.toSubgroup.card_subgroup_dvd_card))
  have hc : IsMulCommutative P := by
    interval_cases n
    · rw [pow_zero] at hn
      have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hn).1
      exact isMulCommutative_iff.mpr fun _ _ => Subsingleton.elim _ _
    · rw [pow_one] at hn
      exact (isCyclic_of_prime_card hn).isMulCommutative
    exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hn
  intro x hx y hy
  exact congrArg Subtype.val (isMulCommutative_iff.mp hc ⟨x,hx⟩ ⟨y,hy⟩)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {χ : K →* V ≃ₗ[ZMod 5] V}

theorem eight_abelian (hχ : Function.Injective χ) (hd : Module.finrank (ZMod 5) V = 8)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : abelianSylows p K := by
  apply cube_bound
  intro h
  have : Finite (V ≃ₗ[ZMod 5] V) := Finite.of_injective _ LinearEquiv.coe_injective
  have ht := h.trans (Subgroup.card_dvd_of_injective χ hχ)
  rw [linear_card (ZMod 5) V hd,ZMod.card] at ht
  exact gl_no_cube h2 h3 h5 ht

theorem eight_divisors (hχ : Function.Injective χ) (hir : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h : active p K ≠ ⊥) :
    p = 13 ∨ p = 313 := by
  have ha := active_core (eight_abelian hχ hd h2 h3 h5)
  have hv := normal_divisor hir hχ _ ha h
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 5) (V:=V),Nat.card_eq_fintype_card,
    ZMod.card,hd] at hv
  exact gl_nonzero h2 h3 hv

/-- This restriction on a noncommutation witness does not require
solvability or any order bound, and puts no hypothesis on 3-minima. -/
theorem eight_contact (hχ : Function.Injective χ) (hir : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (h : contact K p) : p = 3 := by
  by_contra h3
  have ha := active_core (eight_abelian hχ hd h2 h3 h5)
  have hh : active p K ≠ ⊥ := by
    obtain ⟨X,Y,hX,hY,x,hx,y,hy,hxy⟩ := h
    intro e
    have : y = 1 := mem_bot.mp (e.le (subminimum_active hY hy))
    apply hxy
    rw [this]
    exact Commute.one_right _
  refine no_line_contact ?_ ha h
  rcases eight_divisors hχ hir hd h2 h3 h5 hh with rfl | rfl
  · exact ⟨by decide,by decide,3,by decide,by decide,by decide⟩
  exact ⟨by decide,by decide,3,by decide,by decide,by decide⟩

theorem eight_selection [Group.IsSolvable K] {I : Type} [Finite I] {pr : I → ℕ}
    [∀ i, Fact (pr i).Prime] (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (hχ : Function.Injective χ) (hir : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8)
    (h : 3 ∈ Set.range pr → ¬contact K 3) : flexible χ (prependTwo pr) := by
  refine flexible_no_contact hi hn (fun _ i hp hc => ?_)
  have he := eight_contact hχ hir hd (hn i) hp hc
  exact h ⟨i,he⟩ (he ▸ hc)

end Eight

end SylowAssembly

#print axioms SylowAssembly.line_step
#print axioms SylowAssembly.line_order
#print axioms SylowAssembly.line_card
#print axioms SylowAssembly.line_index
#print axioms SylowAssembly.line_min_index
#print axioms SylowAssembly.line_free
#print axioms SylowAssembly.vector_on_lines
#print axioms SylowAssembly.line_vector
#print axioms SylowAssembly.line_kernel
#print axioms SylowAssembly.subminimum_image
#print axioms SylowAssembly.line_normal
#print axioms SylowAssembly.no_line_contact
#print axioms SylowAssembly.gl_eight
#print axioms SylowAssembly.gl_no_cube
#print axioms SylowAssembly.gl_nonzero
#print axioms SylowAssembly.cube_bound
#print axioms SylowAssembly.eight_abelian
#print axioms SylowAssembly.eight_divisors
#print axioms SylowAssembly.eight_contact
#print axioms SylowAssembly.eight_selection
