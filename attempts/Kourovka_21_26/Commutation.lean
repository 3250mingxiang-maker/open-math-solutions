import Structure
import OddAction

/-!
# Lifting commutation of odd minima

This verifies the abelian-chief-factor step uniformly, including binary
kernels where odd intersections need not be cores. The solvable case of
odd commutation is unconditional. The general reduction uses only the
single-prime hypothesis at nonsolvable minimal normal subgroups.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Solvable minimal normal subgroups and their conjugation modules -/

section Elementary

open scoped commutatorElement

variable {G Q V : Type} [Group G] [Group Q] {r : ℕ}

def elemSection (r : ℕ) (N : Subgroup G) :=
  (∀ x ∈ N, ∀ y ∈ N, Commute x y) ∧ ∀ x ∈ N, x^r = 1

theorem chief_commutes {N : Subgroup G} (hn : chief N) [Group.IsSolvable N] :
    ∀ x ∈ N, ∀ y ∈ N, Commute x y := by
  have : N.Normal := hn.1.1
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hn.1.2
  have hlt : ⁅N,N⁆ < N := by
    rw [← Subgroup.map_subtype_commutator N]
    have h := Group.IsSolvable.commutator_lt_top_of_nontrivial N
    refine lt_of_le_of_ne (by rintro _ ⟨x,_,rfl⟩; exact x.property) ?_
    intro h'
    apply h.not_ge
    intro x _
    obtain ⟨y,hy,he⟩ := (show x.val ∈ (_root_.commutator N).map N.subtype from
      h'.symm ▸ x.property)
    exact (Subtype.ext he : y = x) ▸ hy
  have h : ⁅N,N⁆ = ⊥ := by
    by_contra he
    exact hlt.not_ge (hn.2 ⟨inferInstance,he⟩ hlt.le)
  intro x hx y hy
  exact mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp h hy) x hx

theorem elementary_chief [Finite G] {N : Subgroup G} (hn : chief N) [Group.IsSolvable N] :
    ∃ r, r.Prime ∧ elemSection r N := by
  have : N.Normal := hn.1.1
  have hc := chief_commutes hn
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.card_eq_one.mp hn.1.2)
  have : Fact r.Prime := ⟨hr⟩
  let K : Subgroup G := {
    carrier := {x | x ∈ N ∧ x^r = 1}
    one_mem' := ⟨N.one_mem,one_pow r⟩
    mul_mem' := by
      rintro x y ⟨hx,he⟩ ⟨hy,hf⟩
      exact ⟨N.mul_mem hx hy,by rw [(hc _ hx _ hy).mul_pow,he,hf,one_mul]⟩
    inv_mem' := by
      rintro x ⟨hx,he⟩
      exact ⟨N.inv_mem hx,by rw [inv_pow,he,inv_one]⟩ }
  have hk : K.Normal := by
    constructor
    rintro x ⟨hx,he⟩ g
    exact ⟨Subgroup.Normal.conj_mem x hx g,by rw [conj_pow,he,mul_one,mul_inv_cancel]⟩
  have hne : K ≠ ⊥ := by
    intro h
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' r hd
    have hh : x.val ∈ K :=
      ⟨x.property,congrArg Subtype.val (show x^r = 1 by rw [← hx,pow_orderOf_eq_one])⟩
    have he : x = 1 := Subtype.ext ((eq_bot_iff_forall _).mp h _ hh)
    rw [he,orderOf_one] at hx
    exact hr.ne_one hx.symm
  have hl : N ≤ K := hn.2 ⟨hk,hne⟩ (fun _ h => h.1)
  exact ⟨r,hr,hc,fun x hx => (hl hx).2⟩

theorem element_group {N : Subgroup G} (h : elemSection r N) : IsPGroup r N :=
  fun x => ⟨1,Subtype.ext (by rw [pow_one]; exact h.2 x.val x.property)⟩

/-- The additive kernel, with the actual conjugation action of G. -/
structure KernelModule (G : Type) [Group G] (r : ℕ) (N : Subgroup G) where
  V : Type
  [finite : Finite V]
  [add : AddCommGroup V]
  [space : Module (ZMod r) V]
  e : V ≃ N
  sub : ∀ v w, (e (v-w)).val = (e v).val * (e w).val⁻¹
  ρ : G →* V ≃ₗ[ZMod r] V
  action : ∀ g v, (e (ρ g v)).val = g * (e v).val * g⁻¹

attribute [instance] KernelModule.finite KernelModule.add KernelModule.space

theorem linear_action [Fact r.Prime] {A : Type} [AddCommGroup A] [Module (ZMod r) A]
    (R : G → A ≃ₗ[ZMod r] A) (u : A → G) (hu : Function.Injective u)
    (h : ∀ g x, u (R g x) = g * u x * g⁻¹) :
    ∃ ρ : G →* A ≃ₗ[ZMod r] A, ∀ g x, u (ρ g x) = g * u x * g⁻¹ := by
  have he (g t : G) : R (g*t) = R g * R t := by
    apply LinearEquiv.ext
    intro x
    apply hu
    change u (R (g*t) x) = u (R g (R t x))
    rw [h,h,h]
    group
  exact ⟨MonoidHom.mk' R he,h⟩

theorem module_exists [Finite G] [Fact r.Prime] {N : Subgroup G} [N.Normal]
    (h : elemSection r N) : Nonempty (KernelModule G r N) := by
  let commN := { (inferInstance : Group N) with
    mul_comm := fun x y => Subtype.ext (h.1 _ x.property _ y.property).eq : CommGroup N }
  let A := Additive N
  let spaceA : Module (ZMod r) A := AddCommGroup.zmodModule (fun x : A => by
    apply Additive.toMul.injective
    change x.toMul ^ r = 1
    exact Subtype.ext (h.2 _ x.toMul.property))
  let c (g : G) : A ≃+ A := {
    toFun x := Additive.ofMul (MulAut.conjNormal g x.toMul)
    invFun x := Additive.ofMul ((MulAut.conjNormal g).symm x.toMul)
    left_inv x := congrArg Additive.ofMul ((MulAut.conjNormal g).symm_apply_apply x.toMul)
    right_inv x := congrArg Additive.ofMul ((MulAut.conjNormal g).apply_symm_apply x.toMul)
    map_add' x y := congrArg Additive.ofMul (map_mul (MulAut.conjNormal g) x.toMul y.toMul) }
  let R (g : G) : A ≃ₗ[ZMod r] A := {
      toFun := fun x => Additive.ofMul (MulAut.conjNormal g x.toMul)
      invFun := fun x => Additive.ofMul ((MulAut.conjNormal g).symm x.toMul)
      left_inv := (c g).left_inv
      right_inv := (c g).right_inv
      map_add' := map_add (c g)
      map_smul' := fun b v => SylowPower.add_linear (c g) b v }
  have hr (g : G) (x : A) : ((R g).toFun x).toMul.val = g * x.toMul.val * g⁻¹ := rfl
  obtain ⟨ρ,hρ⟩ := linear_action R (fun x : A => x.toMul.val)
    (fun _ _ he => Additive.toMul.injective (Subtype.ext he)) hr
  exact ⟨{V:=A,e:=Additive.toMul,sub:=fun _ _ => by rw [sub_eq_add_neg]; rfl,ρ:=ρ,action:=hρ}⟩

variable {N : Subgroup G} (F : KernelModule G r N)

theorem module_fixed (g : G) (v : F.V) :
    F.ρ g v = v ↔ Commute g (F.e v).val := by
  rw [← F.e.injective.eq_iff,← Subtype.val_injective.eq_iff,F.action,mul_inv_eq_iff_eq_mul]
  rfl

theorem module_inner (h : elemSection r N) (x : G) (hx : x ∈ N) : F.ρ x = 1 :=
  LinearEquiv.ext fun v => (module_fixed F x v).mpr (h.1 _ hx _ (F.e v).property)

theorem module_images {f : G →* Q} (F : KernelModule G r f.ker) (h : elemSection r f.ker)
    {x y : G} (he : f x = f y) : F.ρ x = F.ρ y := by
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul]
  apply module_inner F h
  rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]

end Elementary

/- ## Testing a minimal intersection on a conjugation module -/

section Select

variable {G Q : Type} [Group G] [Group Q] [Finite G]
variable {f : G →* Q} {p r : ℕ} [Fact p.Prime] [Fact r.Prime]

def lifting (f : G →* Q) (P : Sylow p G) := P.toSubgroup ⊓ (active p Q).comap f

omit [Finite G] [Fact p.Prime] in
theorem lifting_p (f : G →* Q) (P : Sylow p G) : IsPGroup p (lifting f P) :=
  P.isPGroup.to_le inf_le_left


/-- Any refinement that can be made to the linear stabilizer is
automatic for a minimal intersection. -/
theorem minimal_clear (hf : Function.Surjective f) (h : elemSection r f.ker)
    (F : KernelModule G r f.ker) (hne : p ≠ r) (P R : Sylow p G) {M : Subgroup G}
    (hm : Minimal (· ∈ Set.range (hit P R)) M) {C : G → Prop}
    (step : ∀ w : F.V, ∃ v, ∀ s ∈ lifting f P, F.ρ s v = v → F.ρ s w = w ∧ C s) :
    ∀ s ∈ M, C s := by
  have : Finite Q := Finite.of_surjective f hf
  obtain ⟨x,rfl⟩ := hm.1
  obtain ⟨y,hy,-,hl⟩ := minimal_shadow_lift f P R x
  obtain ⟨u,hu⟩ := shifted_hit f (element_group h) hne P R y
  obtain ⟨w,hw⟩ := F.e.surjective u
  obtain ⟨v,hv⟩ := step w
  let b := (F.e v).val * u.val⁻¹
  have hb : b ∈ f.ker := f.ker.mul_mem (F.e v).property (f.ker.inv_mem u.property)
  have go {s : G} (hs : s ∈ hit P R (b*y)) : s ∈ hit P R y ∧ C s := by
    obtain ⟨hp,hf',hc⟩ := (hu b hb s).mp hs
    have ha := SylowPower.shadow_active hf P R y hy hf'
    rw [show b * u.val = (F.e v).val by unfold b; rw [inv_mul_cancel_right]] at hc
    obtain ⟨hfix,hs'⟩ := hv s ⟨hp,ha⟩ ((module_fixed F s v).mpr hc)
    have hcen := (module_fixed F s w).mp hfix
    rw [hw] at hcen
    have ht := (hu 1 f.ker.one_mem s).mpr ⟨hp,hf',by rwa [one_mul]⟩
    rw [one_mul] at ht
    exact ⟨ht,hs'⟩
  have hm' : hit P R x ≤ hit P R (b*y) :=
    hm.2 ⟨b*y,rfl⟩ (fun _ hs => hl (go hs).1)
  exact fun _ hs => (go (hm' hs)).2

theorem odd_kernel (hf : Function.Surjective f) (h : elemSection r f.ker)
    (hp : Odd p) (hr : Odd r) (hne : p ≠ r) (P R : Sylow p G) {M : Subgroup G}
    (hm : Minimal (· ∈ Set.range (hit P R)) M) :
    ∀ s ∈ M, ∀ z ∈ f.ker, Commute s z := by
  obtain ⟨F⟩ := module_exists h
  obtain ⟨v,hv⟩ := SylowOdd.odd_field_vector hp hr hne (lifting_p f P)
    (F.ρ.comp (lifting f P).subtype)
  refine minimal_clear hf h F hne P R hm (C := fun s => ∀ z ∈ f.ker, Commute s z) ?_
  intro w
  refine ⟨v,fun s hs he => ⟨hv ⟨s,hs⟩ he w,?_⟩⟩
  intro z hz
  obtain ⟨u,hu⟩ := F.e.surjective ⟨z,hz⟩
  have hc := (module_fixed F s u).mp (hv ⟨s,hs⟩ he u)
  rwa [hu] at hc

/-- If the images commute, clear the action of the first minimal
intersection on all differences moved by the second element. -/
theorem difference_kernel (hf : Function.Surjective f) (h : elemSection r f.ker)
    (hp : Odd p) (hne : p ≠ r) (P R : Sylow p G) {M : Subgroup G}
    (hm : Minimal (· ∈ Set.range (hit P R)) M) (y : G)
    (hy : ∀ g ∈ active p Q, Commute (f y) g)
    {n : ℕ} (hn : y^n = 1) (hr : ¬r ∣ n) (hc : n.Coprime p) :
    ∀ s ∈ M, ∀ z ∈ f.ker, Commute s (y * z * y⁻¹ * z⁻¹) := by
  obtain ⟨F⟩ := module_exists h
  let L := lifting f P
  let a : G →* Module.End (ZMod r) F.V := {
    toFun g := (F.ρ g).toLinearMap
    map_one' := by rw [map_one]; exact LinearMap.ext fun _ => rfl
    map_mul' g t := by rw [map_mul]; exact LinearMap.ext fun _ => rfl }
  have hn' : a y ^ n = 1 := by rw [← map_pow,hn,map_one]
  have hd : SylowOdd.respects (F.ρ.comp L.subtype) (a y) := by
    intro g v
    have he : F.ρ y * F.ρ g.val = F.ρ g.val * F.ρ y := by
      rw [← map_mul,← map_mul]
      exact module_images F h (by rw [map_mul,map_mul,(hy _ g.property.2).eq])
    exact congrArg (fun t : F.V ≃ₗ[ZMod r] F.V => t v) he
  refine minimal_clear hf h F hne P R hm
    (C := fun s => ∀ z ∈ f.ker, Commute s (y * z * y⁻¹ * z⁻¹)) ?_
  intro w
  obtain ⟨v,hv⟩ := SylowOdd.move_stabilizer hp hne (lifting_p f P) _ hd hn' hr hc w
  refine ⟨v,fun s hs he => ⟨(hv ⟨s,hs⟩ he).1,?_⟩⟩
  intro z hz
  obtain ⟨u,hu⟩ := F.e.surjective ⟨z,hz⟩
  have ht := (module_fixed F s (F.ρ y u - u)).mp ((hv ⟨s,hs⟩ he).2 u)
  rwa [F.sub,F.action,hu] at ht

end Select

/- ## Commutation across an elementary abelian kernel -/

section Residue

variable {G Q : Type} [Group G] [Group Q] {f : G →* Q} {p q r : ℕ}

theorem commute_of_error (h : elemSection r f.ker) {x y : G}
    (hy : Commute (f y) (f x)) {m : ℕ} (hm : x^m = 1) (hc : m.Coprime r)
    (he : Commute x (x⁻¹ * y * x * y⁻¹)) : Commute x y := by
  let c := x⁻¹ * y * x * y⁻¹
  have hd : c ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    unfold c
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_assoc _ (f y),hy.eq]
    group
  have hxc : x * c = y * x * y⁻¹ := by unfold c; group
  have hc' : c ^ m = 1 := by
    have hpow := (show Commute x c from he).mul_pow m
    rw [hxc,conj_pow,hm,one_mul,mul_one,mul_inv_cancel] at hpow
    exact hpow.symm
  have h1 : c = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_iff_pow_eq_one.mpr hc')
      (orderOf_dvd_iff_pow_eq_one.mpr (h.2 _ hd)))
  rw [h1,mul_one] at hxc
  exact (show Commute y x from mul_inv_eq_iff_eq_mul.mp hxc.symm).symm

variable [Finite G] [Fact r.Prime] [Fact q.Prime]

theorem commute_from_difference (h : elemSection r f.ker) {x y : G}
    (hy : Commute (f y) (f x)) {m : ℕ} (hm : x^m = 1) (hc : m.Coprime r)
    {n : ℕ} (hn : y^(q^n) = 1) (hne : q ≠ r)
    (he : ∀ z ∈ f.ker, Commute x (y * z * y⁻¹ * z⁻¹)) : Commute x y := by
  have hk : IsPGroup q (zpowers y) := by
    apply isPGroup_iff_card_dvd_pow.mpr
    exact ⟨n,by rw [Nat.card_zpowers]; exact orderOf_dvd_iff_pow_eq_one.mpr hn⟩
  have hd : ¬q ∣ Nat.card {z : G // f z = f x} := by
    obtain ⟨a,ha⟩ := (element_group h).exists_card_eq
    rw [card_fiber,ha]
    exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp
      (((Nat.coprime_primes Fact.out Fact.out).mpr hne).pow_right a)
  obtain ⟨w,hw,hw'⟩ := centralized_rep (zpowers y) hk {z | f z = f x} hd
    (fun k hk z hz => by
      obtain ⟨l,rfl⟩ := mem_zpowers_iff.mp hk
      change f z = f x at hz
      change f (y^l * z * (y^l)⁻¹) = f x
      rw [map_mul,map_mul,map_inv,map_zpow,hz,(hy.zpow_left l).eq,mul_inv_cancel_right])
  have hwc := hw' y (mem_zpowers y)
  let d := x⁻¹ * w
  have hd' : d ∈ f.ker := by
    change f w = f x at hw
    rw [MonoidHom.mem_ker,map_mul,map_inv,hw,inv_mul_cancel]
  apply commute_of_error h hy hm hc
  have hcalc : x⁻¹ * y * x * y⁻¹ = (y * d * y⁻¹ * d⁻¹)⁻¹ := by
    calc
      _ = x⁻¹ * (y * w) * (x⁻¹ * w)⁻¹ * y⁻¹ := by group
      _ = _ := by rw [hwc.eq]; unfold d; group
  rw [hcalc]
  exact (he _ hd').inv_right

variable [Fact p.Prime]

omit [Finite G] [Fact p.Prime] in
theorem primary_minimum (P R : Sylow p G) {M : Subgroup G}
    (hm : Minimal (· ∈ Set.range (hit P R)) M) {s : G} (hs : s ∈ M) :
    ∃ n : ℕ, s^(p^n) = 1 := by
  obtain ⟨x,rfl⟩ := hm.1
  obtain ⟨n,hn⟩ := P.isPGroup ⟨s,hs.1⟩
  exact ⟨n,congrArg Subtype.val hn⟩

omit [Finite G] [Fact q.Prime] in
theorem active_of_primary {H : Subgroup G}
    (test : ∀ y ∈ active q G, ∀ n : ℕ, y^(q^n) = 1 → y ∈ H) : active q G ≤ H := by
  rw [active,Subgroup.normalClosure,Subgroup.closure_le]
  intro y hy
  obtain ⟨z,⟨P,R,M,hm,hz⟩,he⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨n,hn⟩ := primary_minimum P R hm hz
  apply test y (Subgroup.conjugatesOfSet_subset_normalClosure hy) n
  obtain ⟨t,rfl⟩ := isConj_iff.mp he
  rw [conj_pow,hn,mul_one,mul_inv_cancel]

/-- Orient the pair so p is different from the kernel prime. -/
theorem commute_lift (hf : Function.Surjective f) (h : elemSection r f.ker)
    (hp : Odd p) (hq : Odd q) (hne : p ≠ r) (hpq : p ≠ q)
    (hyp : ∀ s ∈ active p Q, ∀ t ∈ active q Q, Commute s t) :
    ∀ x ∈ active p G, ∀ y ∈ active q G, Commute x y := by
  have hl : active p G ≤ centralizer (active q G : Set G) := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨P,R,M,hm,hx⟩
    obtain ⟨m,hmp⟩ := primary_minimum P R hm hx
    have hc : (p^m).Coprime r :=
      ((Nat.coprime_primes Fact.out Fact.out).mpr hne).pow_left _
    have hx' : f x ∈ active p Q :=
      map_active_le f hf ⟨x,minimal_le_active P R hm hx,rfl⟩
    have hy : active q G ≤ centralizer ({x} : Set G) := by
      apply active_of_primary
      intro y hy n hn
      have hy' : f y ∈ active q Q := map_active_le f hf ⟨y,hy,rfl⟩
      have hfxy := (hyp _ hx' _ hy').symm
      apply mem_centralizer_iff.mpr
      intro s hs
      obtain rfl : s = x := hs
      by_cases hr : r = 2
      · have hqr : q ≠ r := by rintro rfl; subst q; exact absurd hq (by decide)
        have hc' := (Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr hpq.symm
        have hn' : ¬r ∣ q^n := (Fact.out : r.Prime).coprime_iff_not_dvd.mp
          (((Nat.coprime_primes Fact.out Fact.out).mpr hqr.symm).pow_right _)
        exact commute_from_difference h hfxy hmp hc hn hqr
          (difference_kernel hf h hp hne P R hm y (fun _ ha => (hyp _ ha _ hy').symm)
            hn hn' (hc'.pow_left _) _ hx)
      apply commute_of_error h hfxy hmp hc
      apply odd_kernel hf h hp ((Fact.out : r.Prime).odd_of_ne_two hr) hne P R hm _ hx
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,
        mul_assoc _ (f y),hfxy.eq]
      group
    exact mem_centralizer_iff.mpr fun y h' => (mem_centralizer_iff.mp (hy h') x rfl).symm
  exact fun x hx y hy => (mem_centralizer_iff.mp (hl hx) y hy).symm

theorem pass_commutation {ι : Type} {pr : ι → ℕ} [∀ j, Fact (pr j).Prime]
    (hi : Function.Injective pr) (hne : ∀ j, pr j ≠ 2) : abelianCommStep pr := by
  intro H _ _ N _ hc hs hq i j hij
  obtain ⟨l,hl,he⟩ := elementary_chief hc
  have : Fact l.Prime := ⟨hl⟩
  let d := QuotientGroup.mk' N
  have hd : elemSection l d.ker := by rwa [show d.ker = N from QuotientGroup.ker_mk' N]
  have ho : ∀ k, Odd (pr k) :=
    fun k => (Fact.out : (pr k).Prime).odd_of_ne_two (hne k)
  by_cases h : pr i = l
  · have hj : pr j ≠ l := fun he => hij (hi (h.trans he.symm))
    have go := commute_lift (QuotientGroup.mk'_surjective N) hd (ho j) (ho i) hj
      (hi.ne hij.symm) (hq hij.symm)
    exact fun x hx y hy => (go y hy x hx).symm
  exact commute_lift (QuotientGroup.mk'_surjective N) hd (ho i) (ho j) h (hi.ne hij) (hq hij)

theorem odd_comm_solvable {ι : Type} {pr : ι → ℕ} [∀ j, Fact (pr j).Prime]
    (hi : Function.Injective pr) (hne : ∀ j, pr j ≠ 2)
    (H : Type) [Group H] [Finite H] [Group.IsSolvable H] : OddComm pr H := by
  cases subsingleton_or_nontrivial H with
  | inl h => exact fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
  | inr h =>
    obtain ⟨N,-,hn⟩ := exists_minimal_le_of_wellFoundedLT
      (fun M : Subgroup H => M.Normal ∧ M ≠ ⊥) ⊤ ⟨inferInstance,top_ne_bot⟩
    have : N.Normal := hn.1.1
    apply pass_commutation hi hne H N hn inferInstance
    have hcard : Nat.card (H ⧸ N) < Nat.card H := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hn.1.2)
    exact odd_comm_solvable hi hne (H ⧸ N)
termination_by Nat.card H

theorem odd_comm_from_layers {ι T : Type} [Group T] {pr : ι → ℕ} [∀ j, Fact (pr j).Prime]
    (hi : Function.Injective pr) (hne : ∀ j, pr j ≠ 2) (ho : OddLayers T pr)
    (H : Type) [Group H] [Finite H] : OddComm pr H :=
  odd_commutation hi (pass_commutation hi hne) ho H

theorem reduced_diagonal {T : Type} [Group T] [IsSimpleGroup T] (odd : OddOrderTheorem)
    (ht : ¬ Group.IsSolvable T) (ht' : 60 < Nat.card T)
    (body : ∀ (ι : Type) [Finite ι] (pr : ι → ℕ), Function.Injective pr →
      (∀ j, (pr j).Prime) → (∀ j, pr j ≠ 2) →
      OddLayers T pr ∧ OtherLayers T pr ∧ SolvableTests (prependTwo pr)) :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  apply structural_diagonal odd ht ht'
  intro ι _ pr hi hp hn
  have : ∀ j, Fact (pr j).Prime := fun j => ⟨hp j⟩
  exact ⟨pass_commutation hi hn,body ι pr hi hp hn⟩

end Residue

end SylowAssembly

#print axioms SylowAssembly.chief_commutes
#print axioms SylowAssembly.elementary_chief
#print axioms SylowAssembly.element_group
#print axioms SylowAssembly.linear_action
#print axioms SylowAssembly.module_exists
#print axioms SylowAssembly.module_fixed
#print axioms SylowAssembly.module_inner
#print axioms SylowAssembly.module_images
#print axioms SylowAssembly.lifting_p
#print axioms SylowAssembly.minimal_clear
#print axioms SylowAssembly.odd_kernel
#print axioms SylowAssembly.difference_kernel
#print axioms SylowAssembly.commute_of_error
#print axioms SylowAssembly.commute_from_difference
#print axioms SylowAssembly.primary_minimum
#print axioms SylowAssembly.active_of_primary
#print axioms SylowAssembly.commute_lift
#print axioms SylowAssembly.pass_commutation
#print axioms SylowAssembly.odd_comm_solvable
#print axioms SylowAssembly.odd_comm_from_layers
#print axioms SylowAssembly.reduced_diagonal
