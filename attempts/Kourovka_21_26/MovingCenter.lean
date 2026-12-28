import ShortOrbits

/-!
# The first normal p-subgroup moved by a two-element

If the multiplicity of p in the dimension is at most one and the
binary divisibility test fails, one faithful constituent on this
subgroup suffices. Two centralizers then bound the size of the
chief factor modulo its center by p squared.
-/

namespace SylowFailure

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd

/- ## The first normal p-group moved by a two-element -/

section FirstMoving

open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    {F K : Subgroup G} [F.Normal]

def firstMoving (F : Subgroup G) :=
  Minimal (fun L => L.Normal ∧ ¬centralizedByTwo L) F

omit [Fact p.Prime] [Finite G] [F.Normal] in
theorem earlier_fixed (hm : firstMoving F) [K.Normal] (hk : K < F) : centralizedByTwo K :=
  by_contra fun h => hk.not_ge (hm.2 ⟨inferInstance,h⟩ hk.le)

omit [Fact p.Prime] [Finite G] [F.Normal] in
theorem invert_difference (hm : firstMoving F) :
    ∃ x : G, ∃ n : ℕ, x^(2^n) = 1 ∧ x ∉ centralizer (F : Set G) ∧
      x^2 ∈ centralizer (F : Set G) := by
  have he := hm.1.2
  unfold centralizedByTwo at he
  push Not at he
  obtain ⟨x,n,hx,h⟩ := he
  induction n generalizing x with
  | zero =>
    rw [pow_zero,pow_one] at hx
    exact (h (hx ▸ (centralizer (F : Set G)).one_mem)).elim
  | succ n ih =>
    by_cases h2 : x^2 ∈ centralizer (F : Set G)
    · exact ⟨x,n+1,hx,h,h2⟩
    rw [pow_succ',pow_mul] at hx
    exact ih _ hx h2

omit [Fact p.Prime] [Finite G] in
theorem commutator_coprime (hp : Odd p) (ht : IsPGroup p F)
    {x y : G} {n : ℕ} (hx : x^(2^n) = 1) (hy : y ∈ F) (hc : Commute x ⁅x,y⁆) :
    Commute x y := by
  have hu : ⁅x,y⁆ ∈ F := F.mul_mem (Subgroup.Normal.conj_mem _ hy x) (F.inv_mem hy)
  obtain ⟨k,hk⟩ := ht ⟨_,hu⟩
  have h1 : ⁅x,y⁆^(2^n) = 1 := by
    rw [hc.commutatorElement_pow_left,hx,commutatorElement_one_left]
  have h2 : (2^n).Coprime (p^k) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨j,hj⟩ := hp; omega)).pow_right k).pow_left n
  exact commutatorElement_eq_one_iff_commute.mp
    (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h2
      (orderOf_dvd_iff_pow_eq_one.mpr h1) (orderOf_dvd_iff_pow_eq_one.mpr
        (congrArg Subtype.val hk))))

omit [Fact p.Prime] [Finite G] in
theorem earlier_central (hp : Odd p) (ht : IsPGroup p F) (hm : firstMoving F)
    [K.Normal] (hk : K < F) : K ≤ insideCenter F := by
  let C := F ⊓ centralizer (K : Set G)
  have : C.Normal := by unfold C; infer_instance
  have hc : F ≤ C := by
    by_contra h
    have hh : centralizedByTwo C := earlier_fixed hm (lt_of_le_not_ge inf_le_left h)
    apply hm.1.2
    intro x n hx
    have hK := earlier_fixed hm hk x n hx
    apply mem_centralizer_iff.mpr
    intro y hy
    apply Eq.symm
    apply commutator_coprime hp ht hx hy
    apply Eq.symm
    apply mem_centralizer_iff.mp (hh x n hx)
    refine ⟨F.mul_mem (Subgroup.Normal.conj_mem _ hy x) (F.inv_mem hy),?_⟩
    rw [commutatorElement_def,mul_assoc x y,mul_assoc x]
    exact mul_mem hK (Subgroup.Normal.conj_mem _ (inv_mem hK) _)
  intro z hz
  exact ⟨hk.le hz,mem_centralizer_iff.mpr fun y hy =>
    (mem_centralizer_iff.mp (hc hy).2 _ hz).symm⟩

omit [Fact p.Prime] [Finite G] [F.Normal] in
theorem proper_center (hna : ¬commInside F) : insideCenter F < F := by
  apply lt_of_le_not_ge inf_le_left
  intro h
  exact hna (fun x hx y hy => mem_centralizer_iff.mp (h hy).2 _ hx)

omit [Fact p.Prime] [Finite G] in
theorem first_chief (hp : Odd p) (ht : IsPGroup p F) (hm : firstMoving F)
    (hna : ¬commInside F) {H : Type} [Group H] {q : G →* H}
    (hq : Function.Surjective q) (hk : q.ker = insideCenter F) : chief (F.map q) := by
  refine ⟨⟨Subgroup.Normal.map inferInstance _ hq,
      fun e => (proper_center hna).not_ge ((F.map_eq_bot_iff.mp e).trans hk.le)⟩,?_⟩
  rintro L ⟨hL,hn⟩ hl
  have hs : L.comap q ≤ F := by
    apply (Subgroup.comap_mono hl).trans
    rw [comap_map_eq,hk,sup_eq_left.mpr (proper_center hna).le]
  have hh : F ≤ L.comap q := by
    by_contra h
    have hu := earlier_central hp ht hm (lt_of_le_not_ge hs h)
    exact hn ((Subgroup.map_comap_eq_self_of_surjective hq L).symm.trans
      ((L.comap q).map_eq_bot_iff.mpr (hu.trans hk.ge)))
  exact Subgroup.map_le_iff_le_comap.mpr hh

theorem first_elementary (hp : Odd p) (ht : IsPGroup p F) (hm : firstMoving F)
    (hna : ¬commInside F) {H : Type} [Group H] {q : G →* H}
    (hq : Function.Surjective q) (hk : q.ker = insideCenter F) : elemSection p (F.map q) := by
  have : Finite H := Finite.of_surjective _ hq
  exact prime_chief (ht.map q) (first_chief hp ht hm hna hq hk)

omit [Fact p.Prime] [Finite G] in
theorem first_noncentral (hp : Odd p) (ht : IsPGroup p F) (hm : firstMoving F)
    (hna : ¬commInside F) (he : ∀ t ∈ F, t^p ∈ insideCenter F) :
    ∃ u ∈ F, u^p = 1 ∧ u ∉ insideCenter F := by
  have hfix := earlier_fixed hm (proper_center hna)
  obtain ⟨x,n,hx,hx',h2⟩ := invert_difference hm
  rw [mem_centralizer_iff] at hx'
  push Not at hx'
  obtain ⟨y,hy,hne⟩ := hx'
  let u := ⁅x,y⁆
  have hu : u ∈ F := F.mul_mem (Subgroup.Normal.conj_mem _ hy x) (F.inv_mem hy)
  have hn : u ∉ insideCenter F := fun h =>
    hne (commutator_coprime hp ht hx hy
      (mem_centralizer_iff.mp (hfix x n hx) _ h).symm).symm.eq
  have hinv : x*u*x⁻¹ = u⁻¹ := by
    have h : x^2*y = y*x^2 := (mem_centralizer_iff.mp h2 _ hy).symm
    unfold u
    rw [commutatorElement_def]
    calc
      _ = (x^2*y)*(x⁻¹*y⁻¹*x⁻¹) := by rw [pow_two]; group
      _ = _ := by rw [h]; group
  have hinv' : (u^p)⁻¹ = u^p := by
    rw [← inv_pow,← hinv,conj_pow,← mem_centralizer_iff.mp (hfix x n hx) _ (he u hu),
      mul_inv_cancel_right]
  obtain ⟨k,hk⟩ := ht ⟨_,(he u hu).1⟩
  have he' : (u^p)^2 = 1 := by
    rw [pow_two]
    exact inv_eq_iff_mul_eq_one.mp hinv'
  have hc : Nat.Coprime 2 (p^k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨j,hj⟩ := hp; omega)).pow_right _
  exact ⟨u,hu,orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_iff_pow_eq_one.mpr he') (orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val hk))),hn⟩

end FirstMoving

/- ## Faithfulness on one constituent of a normal subgroup of class two -/

section CentralSlice

open scoped commutatorElement

variable {p e r a : ℕ} [Fact p.Prime] [Fact r.Prime] {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module (ZMod r) V] [Finite V]
  {χ : Linear (ZMod r) G V} {F T : Subgroup G} [F.Normal] [T.Normal]

omit [Fact p.Prime] [Finite G] [Finite V] [T.Normal] [F.Normal] in
theorem central_still (hc : F ≤ centralizer (T : Set G)) (D : fixedSpectrum χ T) :
    stablePart χ F (still χ D.val) :=
  fun g _ hv => transport_comm
    (fun _ h => (mem_centralizer_iff.mp (hc g.property) _ (D.property.sub h)).symm) hv

omit [T.Normal] in
theorem central_rank (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (ht : IsPGroup p F) (hn : ¬commInside F) (he : isPeriod p r a)
    (hc : F ≤ centralizer (T : Set G)) (D : fixedSpectrum χ T) :
    p ∣ Module.finrank (ZMod r) (still χ D.val) := by
  have h : ¬IsMulCommutative F := fun h => hn fun x hx y hy =>
    congrArg Subtype.val (isMulCommutative_iff.mp h ⟨x,hx⟩ ⟨y,hy⟩)
  have hm := normal_motion hf hi ht h
  refine (dvd_mul_left p a).trans (moving_rank ht he
    (motion (χ.comp F.subtype) _ (central_still hc D)) ?_)
  exact fun v hv => Subtype.ext (hm v.val fun g hg => congrArg Subtype.val (hv g hg))

omit [T.Normal] in
theorem primary_coprime (ht : IsPGroup p T) (hne : p ≠ r) : ¬r ∣ Nat.card T := by
  obtain ⟨n,h⟩ := IsPGroup.iff_card.mp ht
  rw [h]
  exact fun d => hne (Nat.prime_eq_prime_of_dvd_pow Fact.out Fact.out d).symm

omit [Finite G] in
theorem inside_comm (F : Subgroup G) : commInside (insideCenter F) :=
  fun _ hx _ hy => mem_centralizer_iff.mp hy.2 _ hx.1

theorem free_center [Group.IsSolvable G] (ha : active p G = ⊤) (hp : Odd p)
    (he : isPeriod p 2 e) (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : onceDegree p e (Module.finrank (ZMod r) V))
    (ht : IsPGroup p F) (hn : ¬commInside F) (hne : p ≠ r) :
    freeOffZero (χ.comp (insideCenter F).subtype) := by
  let T := insideCenter F
  have hr : ¬r ∣ Nat.card T := primary_coprime ht.to_inf_left hne
  have : Nontrivial V := hi.1
  let := Fintype.ofFinite (fixedSpectrum χ T)
  obtain ⟨D⟩ := has_maximal χ T
  let := MulAction.compHom (fixedSpectrum χ T) (blockMovement χ T)
  let B := stabilizer G D
  have hall : orbit G D = Set.univ := by
    apply Set.eq_univ_of_forall
    intro L
    obtain ⟨g,hg⟩ := block_reach hi (inside_comm F) hr D L
    exact ⟨g,hg⟩
  have hrank : Module.finrank (ZMod r) V =
      B.index * Module.finrank (ZMod r) (still χ D.val) := by
    unfold B
    rw [index_stabilizer,hall,Set.ncard_univ]
    exact rank_multiple hi (inside_comm F) hr D
  have h1 : ¬p ∣ B.index := by
    obtain ⟨k,hk⟩ := exists_period (p:=p) (Fact.out : r.Prime).one_lt
      (fun d => hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp d))
    have h2 := central_rank hf hi ht hn hk (T:=T) (fun x hx =>
      mem_centralizer_iff.mpr fun y hy => (mem_centralizer_iff.mp hy.2 x hx).symm) D
    intro h
    apply hd.1
    rw [hrank,pow_two]
    exact Nat.mul_dvd_mul h h2
  have hB := active_index G ha hp he B h1 (fun h => hd.2 (by
    rw [hrank]
    exact ((Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_right e (Fact.out : p.Prime).pos)).trans h).trans
      (dvd_mul_right _ _)))
  have hs : (still χ D.val).toAddSubgroup = ⊤ := by
    obtain ⟨x,hx,hx'⟩ := D.property.nz
    apply orbit_test hi hx'
    intro y
    have hy : transportBlock y D = D := hB.ge (mem_top y)
    have h : χ y x ∈ still χ (transportBlock y D).val := carried y hx
    rw [hy] at h
    exact h
  have hx (x : V) : x ∈ still χ D.val := hs.ge (AddSubgroup.mem_top x)
  intro g v hv h
  have hm := D.property.exactAt v (hx v) hv g.val g.property h
  apply Subtype.ext
  change g.val = 1
  exact hf (by rw [map_one]; exact LinearEquiv.ext fun w => hx w g.val hm)

omit [Finite G] [Finite V] [F.Normal] in
theorem faithful_slice {U : Submodule (ZMod r) V} (hu : constituent χ F U)
    (hfree : freeOffZero (χ.comp (insideCenter F).subtype))
    (hc : ∀ x y : F, ⁅x,y⁆.val ∈ insideCenter F) :
    Function.Injective (onPart hu) := by
  obtain ⟨v,hv,hv'⟩ := (Submodule.ne_bot_iff U).mp hu.1.2
  have h : ∀ x ∈ (onPart hu).ker, x.val ∈ insideCenter F → x = 1 := by
    intro x hx hz
    have hh := congrArg (fun l : U ≃ₗ[ZMod r] U => l ⟨v,hv⟩) (MonoidHom.mem_ker.mp hx)
    have he := congrArg Subtype.val (hfree ⟨x.val,hz⟩ v hv' (congrArg Subtype.val hh))
    exact Subtype.ext he
  have h0 : ∀ x ∈ (onPart hu).ker, x = 1 := by
    intro x hx
    apply h x hx
    refine ⟨x.property,mem_centralizer_iff.mpr ?_⟩
    intro y hy
    let z : F := ⟨y,hy⟩
    have hh : ⁅z,x⁆ ∈ (onPart hu).ker := by
      rw [MonoidHom.mem_ker,map_commutatorElement,MonoidHom.mem_ker.mp hx,
        commutatorElement_one_right]
    exact congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.mp (h _ hh (hc z x)))
  intro x y hxy
  exact mul_inv_eq_one.mp (h0 _ (by rw [MonoidHom.mem_ker,map_mul,map_inv,hxy,mul_inv_cancel]))

end CentralSlice

/- ## Centralizers of noncentral elements of order p -/

section Plane

open scoped commutatorElement

variable {G : Type} [Group G] {p r e : ℕ} [Fact p.Prime] [Fact r.Prime]
  {T : Subgroup G} [T.Normal] {u : G}

def commCentral (G : Type) [Group G] :=
  ∀ x y : G, ⁅x,y⁆ ∈ center G

omit [Fact p.Prime] in
theorem elementary_centralizer (hc : commCentral G) (hu : u^p = 1) :
    ∃ A : Subgroup G, A.Normal ∧ elemSection p A ∧
      centralizer (A : Set G) = centralizer {u} := by
  let B := zpowers u ⊔ center G
  have hn : B.Normal := by
    constructor
    intro x hx g
    have h : ⁅g,x⁆ ∈ B := (le_sup_right : center G ≤ B) (hc g x)
    rw [show g*x*g⁻¹ = ⁅g,x⁆*x by rw [commutatorElement_def,inv_mul_cancel_right]]
    exact B.mul_mem h hx
  have hC : centralizer {u} ≤ centralizer (B : Set G) := by
    intro g hg
    apply mem_centralizer_iff.mpr
    intro x hx
    obtain ⟨a,ha,z,hz,rfl⟩ := mem_sup_of_normal_right.mp hx
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp ha
    exact (((mem_centralizer_singleton_iff.mp hg).symm.zpow_left k).mul_left
      (show Commute z g from (mem_center_iff.mp hz g).symm)).eq
  have hb : commInside B := by
    intro x hx y hy
    have h : B ≤ centralizer {u} := sup_le (zpowers_le_centralizer_singleton _) (center_le_centralizer _)
    exact mem_centralizer_iff.mp (hC (h hy)) _ hx
  let A := killedBy hb p
  refine ⟨A,killed_normal hb _,⟨fun _ h _ h' => hb _ h.1 _ h'.1,fun _ h => h.2⟩,
    le_antisymm ?_ (hC.trans (centralizer_le (fun _ h => h.1)))⟩
  exact centralizer_le (Set.singleton_subset_iff.mpr
    (show u ∈ A from ⟨(le_sup_left : zpowers u ≤ B) (mem_zpowers _),hu⟩))

variable {V : Type} [AddCommGroup V] [Module (ZMod r) V] {χ : Linear (ZMod r) G V}

theorem centralizer_kernel :
    centralizer (T : Set G) ≤ (blockMovement χ T).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  apply Equiv.ext
  intro D
  apply Subtype.ext
  change conjSub g D.val = D.val
  have h : ∀ x ∈ D.val, g*x*g⁻¹ = x := fun x hx =>
    mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hg x (D.property.sub hx)).symm
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change g*x*g⁻¹ ∈ D.val
    rwa [h x hx]
  intro x hx
  exact ⟨x,hx,h x hx⟩

theorem abelian_movement (hc : commCentral G) (x y : G) :
    Commute (blockMovement χ T x) (blockMovement χ T y) := by
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
  exact centralizer_kernel (center_le_centralizer _ (hc x y))

variable [Finite G] [Finite V]

theorem centralizer_rank (hc : commCentral G) (hG : IsPGroup p G)
    (hf : Function.Injective χ) (hi : irreducibleOn χ) (hne : p ≠ r)
    (ht : elemSection p T) (D : fixedSpectrum χ T) :
    Module.finrank (ZMod r) V =
      (centralizer (T : Set G)).index * Module.finrank (ZMod r) (still χ D.val) := by
  let := Fintype.ofFinite (fixedSpectrum χ T)
  let π := blockMovement χ T
  let := MulAction.compHom (fixedSpectrum χ T) π
  have hr := primary_coprime (element_group ht) hne
  have hall : orbit G D = Set.univ := by
    apply Set.eq_univ_of_forall
    intro L
    obtain ⟨g,hg⟩ := block_reach hi ht.1 hr D L
    exact ⟨g,hg⟩
  have hs : stabilizer G D = centralizer (T : Set G) := by
    apply le_antisymm
    · have hh : p.Prime := Fact.out
      have hn : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt
        (Nat.sub_pos_of_lt hh.one_lt) (Nat.sub_lt hh.pos (by decide))
      apply kernel_central hf hi ht hn _ (hG.to_subgroup _)
      intro x hx
      rw [MonoidHom.mem_ker]
      apply Equiv.ext
      intro L
      obtain ⟨y,hy⟩ := block_reach hi ht.1 hr D L
      have hy' : π y D = L := hy
      rw [← hy']
      exact (DFunLike.congr_fun (abelian_movement (χ:=χ) (T:=T) hc x y).eq D).trans
        (congrArg (π y) (show π x D = D from hx))
    intro x hx
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp (centralizer_kernel (χ:=χ) hx)) D
  rw [← hs,index_stabilizer,hall,Set.ncard_univ]
  exact rank_multiple hi ht.1 hr D

theorem prime_centralizer (hc : commCentral G) (hG : IsPGroup p G)
    (hf : Function.Injective χ) (hi : irreducibleOn χ) (hne : p ≠ r)
    (hd : ¬p^2 ∣ Module.finrank (ZMod r) V) (hu : u^p = 1) (hz : u ∉ center G) :
    (centralizer ({u} : Set G)).index = p ∧ commInside (centralizer ({u} : Set G)) := by
  obtain ⟨A,hA,he,hh⟩ := elementary_centralizer hc hu
  let C := centralizer (A : Set G)
  have : Nontrivial V := hi.1
  obtain ⟨D⟩ := has_maximal χ A
  have hr := centralizer_rank hc hG hf hi hne he D
  have hx : C ≠ ⊤ := by
    intro h
    have h1 : centralizer ({u} : Set G) = ⊤ := hh.symm.trans h
    exact hz (centralizer_eq_top_iff_subset.mp h1 (Set.mem_singleton u))
  have hp : C.index = p := by
    obtain ⟨n,hn⟩ := hG.index C
    have h2 : n < 2 := by
      by_contra! ht
      apply hd
      rw [hr]
      exact (Nat.pow_dvd_pow p ht).trans
        (hn ▸ (dvd_mul_right C.index (Module.finrank (ZMod r) (still χ D.val))))
    interval_cases n
    · rw [pow_zero] at hn
      exact (hx (index_eq_one.mp hn)).elim
    rwa [pow_one] at hn
  rw [← hh]
  refine ⟨hp,?_⟩
  by_contra ha
  obtain ⟨k,hk⟩ := exists_period (p:=p) (Fact.out : r.Prime).one_lt
    (fun d => hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp d))
  have h1 := central_rank hf hi (hG.to_subgroup C) ha hk le_rfl D
  apply hd
  rw [hr,pow_two]
  exact Nat.mul_dvd_mul (dvd_of_eq hp.symm) h1

theorem two_centralizers (hc : commCentral G) (hG : IsPGroup p G)
    (hf : Function.Injective χ) (hi : irreducibleOn χ) (hne : p ≠ r)
    (hd : ¬p^2 ∣ Module.finrank (ZMod r) V) {v : G}
    (hu : u^p = 1) (hv : v^p = 1) (hn : ¬Commute u v) :
    (center G).index ≤ p^2 := by
  obtain ⟨h1,h2⟩ := prime_centralizer hc hG hf hi hne hd hu
    (fun hz => hn (mem_center_iff.mp hz v).symm)
  have h3 := (prime_centralizer hc hG hf hi hne hd hv (fun hz => hn (mem_center_iff.mp hz u))).1
  let C := centralizer ({u} : Set G)
  let D := centralizer ({v} : Set G)
  have hm := isCoatom_of_index_prime (show C.index.Prime by rw [show C.index = p from h1]; exact Fact.out)
  have hz : C ⊓ D ≤ center G := by
    rintro x ⟨hx,hy⟩
    have h : C < centralizer ({x} : Set G) :=
      lt_of_le_not_ge (fun y hy => mem_centralizer_singleton_iff.mpr (h2 _ hy _ hx))
        (fun e => hn (mem_centralizer_singleton_iff.mp
          (e (mem_centralizer_singleton_iff.mpr
            (mem_centralizer_singleton_iff.mp hy).symm))).symm)
    exact centralizer_eq_top_iff_subset.mp (hm.2 _ h) (Set.mem_singleton x)
  apply (Subgroup.index_antitone hz).trans
  apply Subgroup.index_inf_le.trans
  rw [show C.index = p from h1,show D.index = p from h3,pow_two]

variable {F : Subgroup G} [F.Normal] {H : Type} [Group H] {q : G →* H}

omit [Finite G] [Fact p.Prime] in
theorem moving_pair (hp : Odd p) (ht : IsPGroup p F) (hm : firstMoving F)
    (hu : u ∈ F) (he : u^p = 1) (hz : u ∉ insideCenter F) :
    ∃ v ∈ F, v^p = 1 ∧ ¬Commute u v := by
  let Y : Set G := {u}
  have h : normalClosure Y = F := by
    have hl : normalClosure Y ≤ F := normalClosure_le_normal (Set.singleton_subset_iff.mpr hu)
    exact le_antisymm hl (by
      by_contra h
      exact hz (earlier_central hp ht hm (lt_of_le_not_ge hl h)
        (Subgroup.subset_normalClosure (Set.mem_singleton u))))
  by_contra! hh
  have hc : normalClosure Y ≤ centralizer ({u} : Set G) := by
    rw [Subgroup.normalClosure,Subgroup.closure_le]
    intro z h'
    have hz' := h.le (Subgroup.conjugatesOfSet_subset_normalClosure h')
    obtain ⟨x,hx,ha⟩ := Group.mem_conjugatesOfSet_iff.mp h'
    apply mem_centralizer_singleton_iff.mpr
    apply Commute.symm
    apply hh z hz'
    obtain ⟨g,rfl⟩ := isConj_iff.mp ha
    rw [conj_pow,show x = u from hx,he,mul_one,mul_inv_cancel]
  rw [h] at hc
  exact hz ⟨hu,mem_centralizer_iff.mpr fun y hy =>
    (mem_centralizer_singleton_iff.mp (hc hy)).eq⟩

omit [Finite G] [F.Normal] in
theorem center_map_order (hk : q.ker = insideCenter F) :
    Nat.card (F.map q) = (center F).index := by
  let π := q.comp F.subtype
  have hq : π.range = F.map q := by
    ext g
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  rw [← hq,← Subgroup.index_ker]
  suffices h : π.ker = center F by rw [h]
  ext x
  change x.val ∈ q.ker ↔ _
  rw [hk]
  constructor
  · intro h
    exact mem_center_iff.mpr fun y =>
      Subtype.ext (mem_centralizer_iff.mp h.2 _ y.property)
  intro h
  exact ⟨x.property,mem_centralizer_iff.mpr fun y hy =>
    congrArg Subtype.val (mem_center_iff.mp h ⟨y,hy⟩)⟩

theorem first_plane [Group.IsSolvable G] (ha : active p G = ⊤) (hp : Odd p)
    (he : isPeriod p 2 e) (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : onceDegree p e (Module.finrank (ZMod r) V))
    (ht : IsPGroup p F) (hm : firstMoving F) (hn : ¬commInside F) (hne : p ≠ r)
    (hq : Function.Surjective q) (hk : q.ker = insideCenter F) :
    Nat.card (F.map q) ≤ p^2 := by
  have ht' := first_elementary hp ht hm hn hq hk
  have hc : ∀ x y : F, ⁅x,y⁆.val ∈ insideCenter F := by
    intro x y
    rw [← hk,MonoidHom.mem_ker,← Subgroup.subtype_apply,map_commutatorElement,
      map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact ht'.1 _ ⟨x.val,x.property,rfl⟩ _ ⟨y.val,y.property,rfl⟩
  have he' : ∀ x ∈ F, x^p ∈ insideCenter F := by
    intro x hx
    rw [← hk,MonoidHom.mem_ker,map_pow]
    exact ht'.2 _ ⟨x,hx,rfl⟩
  have hC : commCentral F := fun x y => mem_center_iff.mpr fun z =>
    Subtype.ext (mem_centralizer_iff.mp (hc x y).2 _ z.property)
  obtain ⟨u,hu,hu',hz⟩ := first_noncentral hp ht hm hn he'
  obtain ⟨v,hv,hv',huv⟩ := moving_pair hp ht hm hu hu' hz
  obtain ⟨U,hU⟩ := choose_part hi F
  have hir := simple_part hU
  have hinj := faithful_slice hU (free_center ha hp he hf hi hd ht hn hne) hc
  rw [center_map_order hk]
  exact two_centralizers hC ht hinj hir hne (fun h => hd.1 (h.trans (part_divides hi hU)))
    (show (⟨u,hu⟩ : F)^p = 1 from Subtype.ext hu')
    (show (⟨v,hv⟩ : F)^p = 1 from Subtype.ext hv') (fun h => huv (congrArg Subtype.val h.eq))

end Plane

end SylowFailure

#print axioms SylowFailure.earlier_fixed
#print axioms SylowFailure.invert_difference
#print axioms SylowFailure.commutator_coprime
#print axioms SylowFailure.earlier_central
#print axioms SylowFailure.proper_center
#print axioms SylowFailure.first_chief
#print axioms SylowFailure.first_elementary
#print axioms SylowFailure.first_noncentral
#print axioms SylowFailure.central_still
#print axioms SylowFailure.central_rank
#print axioms SylowFailure.primary_coprime
#print axioms SylowFailure.inside_comm
#print axioms SylowFailure.free_center
#print axioms SylowFailure.faithful_slice
#print axioms SylowFailure.elementary_centralizer
#print axioms SylowFailure.centralizer_kernel
#print axioms SylowFailure.abelian_movement
#print axioms SylowFailure.centralizer_rank
#print axioms SylowFailure.prime_centralizer
#print axioms SylowFailure.two_centralizers
#print axioms SylowFailure.moving_pair
#print axioms SylowFailure.center_map_order
#print axioms SylowFailure.first_plane
