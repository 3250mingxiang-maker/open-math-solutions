import Binary

/-!
# Abelian normal subgroups in degree eight in the absence of a core minimum

The argument also applies to nonsolvable groups. A splitting into several
blocks would give an attainable normal Sylow three-intersection.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## One orbit on maximal fixed spaces -/

section Transitive

open SylowOdd
variable {r : ℕ} [Fact r.Prime]
variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod r) V] [Finite V]
  {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]

omit [Finite G] [Finite V] in
theorem orbit_test (hi : irreducibleOn χ) {U : AddSubgroup V}
    {v : V} (hv : v ≠ 0) (h : ∀ g, χ g v ∈ U) : U = ⊤ := by
  let L : AddSubgroup V := {
    carrier := {x | ∀ a, χ a x ∈ U}
    zero_mem' := fun a => by rw [map_zero]; exact U.zero_mem
    add_mem' := fun {x y} hx hy a => by rw [map_add]; exact U.add_mem (hx a) (hy a)
    neg_mem' := fun {x} hx a => by rw [map_neg]; exact U.neg_mem (hx a) }
  have hn' : L ≠ ⊥ := fun e => hv (AddSubgroup.mem_bot.mp (e.le h))
  have ht : L = ⊤ := by
    refine (hi.2 L ?_).resolve_left hn'
    intro b x hx a
    have hs := hx (a*b)
    rw [map_mul] at hs
    exact hs
  apply top_le_iff.mp
  intro x hx
  have hl : x ∈ L := ht.ge hx
  have hh := hl 1
  rwa [map_one] at hh

omit [Finite V] in
theorem block_reach (hi : irreducibleOn χ) (ha : commInside T) (hc : ¬r ∣ Nat.card T)
    (D L : fixedSpectrum χ T) : ∃ g, transportBlock g D = L := by
  obtain ⟨v,hv,hn⟩ := D.property.nz
  obtain ⟨w,hw,hw'⟩ := L.property.nz
  by_contra! he
  let U := (LinearMap.ker (probe χ L.val)).toAddSubgroup
  have ht : U = ⊤ := by
    apply orbit_test hi hn
    intro g
    exact probe_other ha L.property (maximal_transport D.property g)
      (fun h => he g (Subtype.ext h.symm)) (carried g hv)
  have hh : probe χ L.val w = 0 := show w ∈ U from ht.ge (AddSubgroup.mem_top _)
  exact hw' ((probe_kept hc L.property hw).symm.trans hh)

def blockMovement (χ : Linear (ZMod r) G V) (T : Subgroup G) [T.Normal] :
    G →* Equiv.Perm (fixedSpectrum χ T) where
  toFun g := {
    toFun := transportBlock g
    invFun := transportBlock g⁻¹
    left_inv := fun D => Subtype.ext (conj_back g D.val)
    right_inv := fun D => Subtype.ext (by simpa only [transportBlock,inv_inv] using conj_back g⁻¹ D.val) }
  map_one' := by
    apply Equiv.ext
    intro D
    apply Subtype.ext
    change conjSub 1 D.val = D.val
    ext x
    simp [mem_conjSub]
  map_mul' := by
    intro a b
    apply Equiv.ext
    intro D
    apply Subtype.ext
    change conjSub (a*b) D.val = conjSub a (conjSub b D.val)
    ext x
    rw [mem_conjSub,mem_conjSub,mem_conjSub,mul_inv_rev,mul_assoc,mul_assoc]
    group

omit [Finite G] [Finite V] in
theorem fixed_rank (D : fixedSpectrum χ T) (g : G) :
    Module.finrank (ZMod r) (still χ (transportBlock g D).val) =
      Module.finrank (ZMod r) (still χ D.val) := by
  let e : still χ D.val ≃ₗ[ZMod r] still χ (transportBlock g D).val := {
    toFun x := ⟨_,carried g x.property⟩
    invFun x := ⟨_,pulled (g:=g) x.property⟩
    left_inv x := Subtype.ext <| by
      change (χ g⁻¹ * χ g) x.val = _
      rw [map_inv,inv_mul_cancel]
      rfl
    right_inv x := Subtype.ext <| by
      change (χ g * χ g⁻¹) x.val = _
      rw [map_inv,mul_inv_cancel]
      rfl
    map_add' x y := Subtype.ext (map_add (χ g) x.val y.val)
    map_smul' a x := Subtype.ext (_root_.map_smul (χ g) a x.val) }
  exact e.finrank_eq.symm

variable [Fintype (fixedSpectrum χ T)]

def assemble (χ : Linear (ZMod r) G V) (T : Subgroup G) [Fintype (fixedSpectrum χ T)] :
    ((D : fixedSpectrum χ T) → still χ D.val) →ₗ[ZMod r] V where
  toFun u := ∑ D, (u D).val
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.smul_sum]

omit [Finite G] [Finite V] [T.Normal] in
theorem one_term {D : fixedSpectrum χ T} {x : V} (hx : x ∈ still χ D.val) :
    x ∈ LinearMap.range (assemble χ T) := by
  classical
  refine ⟨Pi.single D ⟨x,hx⟩,?_⟩
  change ∑ L, ((Pi.single D (⟨x,hx⟩ : still χ D.val) :
      (L : fixedSpectrum χ T) → still χ L.val) L).val = _
  rw [Finset.sum_eq_single D]
  · rw [Pi.single_eq_same]
  · intro L _ he
    rw [Pi.single_eq_of_ne he]
    rfl
  exact fun h => (h (Finset.mem_univ D)).elim

omit [Finite V] in
theorem block_sum (hi : irreducibleOn χ) (ha : commInside T) (hc : ¬r ∣ Nat.card T) :
    Function.Bijective (assemble χ T) := by
  constructor
  · intro u v he
    have hh (w : (D : fixedSpectrum χ T) → still χ D.val) (A : fixedSpectrum χ T) :
        probe χ A.val (assemble χ T w) = (w A).val :=
      extract_sum ha hc _ (fun D => (w D).property) A
    exact funext fun D => Subtype.ext ((hh u D).symm.trans (by rw [he,hh]))
  have : Nontrivial V := hi.1
  obtain ⟨D⟩ := has_maximal χ T
  obtain ⟨x,hx,hx'⟩ := D.property.nz
  have h : (LinearMap.range (assemble χ T)).toAddSubgroup = ⊤ :=
    orbit_test hi hx' fun g => one_term (D:=transportBlock g D) (carried g hx)
  exact fun v => h.ge (AddSubgroup.mem_top v)

theorem rank_multiple (hi : irreducibleOn χ) (ha : commInside T) (hc : ¬r ∣ Nat.card T)
    (D : fixedSpectrum χ T) :
    Module.finrank (ZMod r) V =
      Nat.card (fixedSpectrum χ T) * Module.finrank (ZMod r) (still χ D.val) := by
  let e := LinearEquiv.ofBijective (assemble χ T) (block_sum hi ha hc)
  have hs (L : fixedSpectrum χ T) :
      Module.finrank (ZMod r) (still χ L.val) =
        Module.finrank (ZMod r) (still χ D.val) := by
    obtain ⟨g,rfl⟩ := block_reach hi ha hc D L
    exact fixed_rank D g
  rw [← e.finrank_eq,Module.finrank_pi_fintype]
  simp only [hs,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

end Transitive

/- ## Passing through a permutation action on at most eight blocks -/

section PermutationCore

attribute [local instance] SylowBinary.three
variable {G Q I : Type} [Group G] [Group Q] [Finite G] {p : ℕ} [Fact p.Prime]
  {f : G →* Q}

theorem restrict_kernel (f : G →* Q) (P : Sylow p G) :
    ∃ L : Sylow p f.ker, L.toSubgroup = P.toSubgroup.comap f.ker.subtype := by
  apply local_sylow f P _ le_rfl
  intro w
  rw [show f w.val = 1 from w.property]
  exact one_mem _

theorem core_from_kernel (hf : Function.Surjective f)
    (ha : abelianSylows p f.ker) (ht : active p Q = ⊥) : IsPGroup p (active p G) := by
  have : Finite Q := Finite.of_surjective _ hf
  let P : Sylow p G := default
  let Y := P.mapSurjective hf
  obtain ⟨M,-,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (hit Y Y)) (hit Y Y 1) ⟨1,rfl⟩
  obtain ⟨w,rfl⟩ := hm.1
  obtain ⟨x,rfl⟩ := hf w
  let R := x • P
  have he (g : f.ker) : hit P R g.val ≤ f.ker := by
    intro z hz
    have h0 : z ∈ hit P P (g.val*x) := by rwa [hit,mul_smul]
    have hs := hit_maps_le f P P (g.val*x) ⟨z,h0,rfl⟩
    rw [shadow_eq_hit f hf,map_mul,show f g.val = 1 from g.property,one_mul] at hs
    exact mem_bot.mp (ht.le (minimal_le_active Y Y hm hs))
  obtain ⟨L,hl⟩ := restrict_kernel f P
  obtain ⟨T,ht'⟩ := restrict_kernel f R
  obtain ⟨N,-,hn⟩ := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (hit L T)) (hit L T 1) ⟨1,rfl⟩
  obtain ⟨y,rfl⟩ := hn.1
  have hi : ∀ U : Sylow p G, hit P R y.val ≤ U.toSubgroup := by
    intro U
    obtain ⟨A,hA⟩ := restrict_kernel f U
    have hr := hit_on_subgroup f.ker P R L T hl ht' y
    rw [inf_eq_left.mpr (he y)] at hr
    rw [← hr,Subgroup.map_le_iff_le_comap,← hA]
    exact minimal_in_every ha L T hn A
  apply core_iff.mpr
  refine ⟨P,y.val • R,?_⟩
  rw [hit,one_smul]
  constructor
  intro z hz g
  have hb (U : Sylow p G) : g*z*g⁻¹ ∈ U.toSubgroup := by
    have hh : g*z*g⁻¹ ∈ (g • (g⁻¹ • U)).toSubgroup := ⟨z,hi _ hz,rfl⟩
    rwa [smul_inv_smul] at hh
  exact ⟨hb _,hb _⟩

variable [Finite I]

theorem perm_active (Y : Subgroup (Equiv.Perm I))
    (ht : ∀ i j : I, ∃ g : Y, g.val i = j) (hd : Nat.card I ∣ 8) :
    active 3 Y = ⊥ := by
  have hn : ¬3 ∣ Nat.card I := fun h => absurd (h.trans hd) (by decide)
  have hl : Nat.card I ≤ 8 := Nat.le_of_dvd (by decide) hd
  have ha : abelianSylows 3 Y := by
    apply cube_bound
    intro h
    have hc := h.trans Y.card_subgroup_dvd_card
    rw [Nat.card_perm] at hc
    exact absurd (hc.trans (Nat.factorial_dvd_factorial hl)) (by decide)
  obtain ⟨i,hi⟩ := (active_core ha).nonempty_fixed_point_of_prime_not_dvd_card I hn
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  apply Subtype.ext
  apply Equiv.ext
  intro j
  obtain ⟨k,rfl⟩ := ht i j
  have h := Subgroup.Normal.conj_mem _ hg k⁻¹
  rw [inv_inv] at h
  have he : (k.val)⁻¹ (g.val (k.val i)) = i :=
    hi (⟨k⁻¹*g*k,h⟩ : active 3 Y)
  exact (k.val.symm_apply_eq.mp he)

theorem core_from_perm (χ : G →* Equiv.Perm I)
    (ht : ∀ i j : I, ∃ g : G, χ g i = j) (hd : Nat.card I ∣ 8)
    (ha : abelianSylows 3 χ.ker) : IsPGroup 3 (active 3 G) := by
  have ht' (i j : I) : ∃ g : χ.range, g.val i = j := by
    obtain ⟨g,hg⟩ := ht i j
    exact ⟨χ.rangeRestrict g,hg⟩
  refine core_from_kernel χ.rangeRestrict_surjective ?_ (perm_active χ.range ht' hd)
  rwa [MonoidHom.ker_rangeRestrict]

end PermutationCore

/- ## Sylow subgroups in the kernel on the fixed spaces -/

section BlockAction

open SylowOdd
attribute [local instance] primeFive SylowBinary.three
variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {χ : Linear (ZMod 5) G V} {T : Subgroup G} [T.Normal]

theorem four_abelian (hd : Module.finrank (ZMod 5) V ≤ 4) :
    abelianSylows 3 (V ≃ₗ[ZMod 5] V) := by
  have : Finite (V ≃ₗ[ZMod 5] V) := Finite.of_injective _ LinearEquiv.coe_injective
  apply cube_bound
  intro h
  rw [SylowPower.linear_card (ZMod 5) V rfl,ZMod.card] at h
  generalize Module.finrank (ZMod 5) V = n at hd h
  interval_cases n <;> norm_num [SylowPower.linearOrder,Fin.prod_univ_succ] at h

omit [Finite G] [Finite V] in
theorem keep_block (g : (blockMovement χ T).ker) (D : fixedSpectrum χ T) {v : V}
    (hv : v ∈ still χ D.val) : χ g.val v ∈ still χ D.val := by
  have he : conjSub g.val D.val = D.val :=
    congrArg (fun σ : Equiv.Perm (fixedSpectrum χ T) => (σ D).val)
      (show blockMovement χ T g.val = 1 from g.property)
  exact he ▸ carried g.val hv

theorem abelian_block_kernel (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : ∀ D : fixedSpectrum χ T, Module.finrank (ZMod 5) (still χ D.val) ≤ 4) :
    abelianSylows 3 (blockMovement χ T).ker := by
  intro P a ha b hb
  apply inv_mul_eq_one.mp
  apply Subtype.ext
  apply seen_on_blocks (T:=T) hi hf
  intro D v hv
  let H := (blockMovement χ T).ker
  let r := motion (χ.comp H.subtype) (still χ D.val)
    (fun g _ h => keep_block g D h)
  have : Finite (still χ D.val ≃ₗ[ZMod 5] still χ D.val) :=
    Finite.of_injective _ LinearEquiv.coe_injective
  obtain ⟨R,hr⟩ := (P.isPGroup.map r).exists_le_sylow
  have hs := four_abelian (hd D) R (r a) (hr ⟨_,ha,rfl⟩) (r b) (hr ⟨_,hb,rfl⟩)
  have he : r ((a*b)⁻¹*(b*a)) = 1 := by
    rw [map_mul,map_inv,map_mul,map_mul,hs.eq,inv_mul_cancel]
  exact congrArg (fun u : still χ D.val ≃ₗ[ZMod 5] still χ D.val =>
    (u ⟨v,hv⟩).val) he

theorem single_block (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (ha : commInside T) (hc : ¬5 ∣ Nat.card T) : Subsingleton (fixedSpectrum χ T) := by
  let := Fintype.ofFinite (fixedSpectrum χ T)
  by_contra hh
  have : Nontrivial (fixedSpectrum χ T) := not_subsingleton_iff_nontrivial.mp hh
  have ht := Finite.one_lt_card (α:=fixedSpectrum χ T)
  obtain ⟨D⟩ := (inferInstance : Nonempty (fixedSpectrum χ T))
  apply hn
  refine core_from_perm (blockMovement χ T) (block_reach hi ha hc) ?_ ?_
  · exact ⟨_,hd.symm.trans (rank_multiple hi ha hc D)⟩
  apply abelian_block_kernel hf hi
  intro L
  have he := rank_multiple hi ha hc L
  rw [hd] at he
  nlinarith

theorem no_five_abelian (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (ha : commInside T) : ¬5 ∣ Nat.card T := by
  let P : Sylow 5 T := default
  have hp : P.toSubgroup.Normal := by
    constructor
    intro x hx g
    have he : g*x = x*g := Subtype.ext (ha _ g.property _ x.property).eq
    rwa [he,mul_inv_cancel_right]
  have := P.characteristic_of_normal hp
  have h := no_normal_char hi hf _ (P.isPGroup.map T.subtype)
  have hc : Nat.card P = 1 := by
    rw [← Subgroup.card_map_of_injective (K:=P.toSubgroup) T.subtype_injective,h,
      Subgroup.card_bot]
  rw [← P.toSubgroup.index_mul_card,hc,mul_one]
  exact P.not_dvd_index

theorem free_normal (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (ha : commInside T) {g : G} (hg : g ∈ T) {v : V} (hv : v ≠ 0)
    (he : χ g v = v) : g = 1 := by
  have : Nontrivial V := hi.1
  obtain ⟨D⟩ := has_maximal χ T
  have := single_block hf hi hd hn ha (no_five_abelian hf hi ha)
  have hs : (still χ D.val).toAddSubgroup = ⊤ := by
    obtain ⟨x,hx,hx'⟩ := D.property.nz
    apply orbit_test hi hx'
    intro y
    have ht : χ y x ∈ still χ (transportBlock y D).val := carried y hx
    rw [Subsingleton.elim (transportBlock y D) D] at ht
    exact ht
  have hall (w : V) : w ∈ still χ D.val := hs.ge (AddSubgroup.mem_top w)
  have hm := D.property.exactAt v (hall v) hv g hg he
  exact hf (by rw [map_one]; exact LinearEquiv.ext fun w => hall w g hm)

theorem normal_order (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (ha : commInside T) : Nat.card T ∣ 5^8 - 1 := by
  let := MulAction.compHom V χ
  let W : SubMulAction T V := {
    carrier := {x | x ≠ 0}
    smul_mem' := by
      intro t v hv he
      exact hv ((χ t.val).injective (he.trans (map_zero _).symm)) }
  have hc : Nat.card W = 5^8 - 1 := by
    change Nat.card (↑(({0} : Set V)ᶜ)) = _
    rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton,
      Module.natCard_eq_pow_finrank (K:=ZMod 5),Nat.card_eq_fintype_card,ZMod.card,hd]
  rw [← hc]
  exact SylowBinary.card_dvd_free T W (fun g x he =>
    Subtype.ext (free_normal hf hi hd hn ha g.property x.property (congrArg Subtype.val he)))

theorem normal_involution (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (ha : commInside T) {g : G} (hg : g ∈ T) (he : g^2 = 1) (hg' : g ≠ 1)
    (v : V) : χ g v = -v := by
  apply eq_neg_of_add_eq_zero_left
  by_contra h
  apply hg'
  refine free_normal hf hi hd hn ha hg h ?_
  rw [map_add,add_comm]
  have hx : χ g (χ g v) = v := by
    change (χ g * χ g) v = v
    rw [← map_mul,← pow_two,he,map_one]
    rfl
  rw [hx]

theorem primary_odd_card {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (ht : IsPGroup p T) (hne : T ≠ ⊥) : Nat.card T = p := by
  have hdv := normal_divisor hi hf T ht hne
  have hc : Nat.card V = 5^8 := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 5),Nat.card_eq_fintype_card,ZMod.card,hd]
  rw [hc] at hdv
  have he : ¬p^2 ∣ 5^8 - 1 := by
    by_cases h3 : p = 3
    · rw [h3]; decide
    rcases gl_nonzero hp h3 hdv with rfl|rfl <;> decide
  have hs := little_primary hi hf ht (by rw [hc]; exact he)
  have ht' := normal_order hf hi hd hn hs.1
  obtain ⟨n,h⟩ := ht.exists_card_eq
  have hi' : n < 2 := by
    by_contra! ht''
    exact he ((Nat.pow_dvd_pow _ ht'').trans (h ▸ ht'))
  interval_cases n
  · rw [pow_zero] at h
    exact (hne (Subgroup.card_eq_one.mp h)).elim
  rwa [pow_one] at h

end BlockAction

end SylowAssembly

#print axioms SylowAssembly.orbit_test
#print axioms SylowAssembly.block_reach
#print axioms SylowAssembly.fixed_rank
#print axioms SylowAssembly.one_term
#print axioms SylowAssembly.block_sum
#print axioms SylowAssembly.rank_multiple
#print axioms SylowAssembly.restrict_kernel
#print axioms SylowAssembly.core_from_kernel
#print axioms SylowAssembly.perm_active
#print axioms SylowAssembly.core_from_perm
#print axioms SylowAssembly.four_abelian
#print axioms SylowAssembly.keep_block
#print axioms SylowAssembly.abelian_block_kernel
#print axioms SylowAssembly.single_block
#print axioms SylowAssembly.no_five_abelian
#print axioms SylowAssembly.free_normal
#print axioms SylowAssembly.normal_order
#print axioms SylowAssembly.normal_involution
#print axioms SylowAssembly.primary_odd_card
