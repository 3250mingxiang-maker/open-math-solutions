import Failure

/-!
# Sharpness and the exact number of minimal intersections

Explicit split extensions for every odd Mersenne prime. The least orders
are thresholds for failing to attain the core. These groups have at most
two prime divisors and satisfy synchronization by sync_of_two_primes.
-/

namespace SylowFailure

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd

/- ## A normal Sylow intersection in a split linear extension -/

section SplitModel

open SemidirectProduct
variable {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

def autAction (ρ : Linear (ZMod 2) G V) : G →* MulAut (Multiplicative V) where
  toFun g := AddEquiv.toMultiplicative (ρ g).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g t := by rw [map_mul]; rfl

abbrev extension (ρ : Linear (ZMod 2) G V) :=
  SemidirectProduct (Multiplicative V) G (autAction ρ)

local instance splitFinite {ρ : Linear (ZMod 2) G V} : Finite (extension ρ) :=
  Finite.of_equiv _ equivProd.symm

omit [Finite G] [Finite V] in
theorem split_count (ρ : Linear (ZMod 2) G V) : Nat.card (extension ρ) = Nat.card V * Nat.card G := by
  rw [Nat.card_congr equivProd,Nat.card_prod,Nat.card_congr Multiplicative.toAdd]

omit [Finite V] in
theorem split_solvable (hG : IsPGroup p G) (ρ : Linear (ZMod 2) G V) :
    Group.IsSolvable (extension ρ) := by
  have := hG.isNilpotent
  exact Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

omit [Finite G] [Finite V] in
theorem right_card (ρ : Linear (ZMod 2) G V) :
    Nat.card (inr : G →* extension ρ).range = Nat.card G := by
  rw [← Subgroup.map_top,Subgroup.card_map_of_injective inr_injective,Subgroup.card_top]

theorem complement_sylow (hp : Odd p) (hG : IsPGroup p G) (ρ : Linear (ZMod 2) G V) :
    ∃ P : Sylow p (extension ρ), P.toSubgroup = (inr : G →* extension ρ).range := by
  let i := (inr : G →* extension ρ)
  have h := hG.of_surjective _ i.rangeRestrict_surjective
  have hv : i.range.index = Nat.card V := by
    have hm := i.range.index_mul_card
    rw [split_count,right_card] at hm
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hm
  have ht : ¬p ∣ i.range.index := by
    rw [hv,Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_eq_fintype_card,ZMod.card]
    exact fun hd => odd_avoids_two hp ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  exact ⟨h.toSylow ht,rfl⟩

omit [Finite G] [Finite V] [Fact p.Prime] in
theorem split_hits {ρ : Linear (ZMod 2) G V} {P : Sylow p (extension ρ)}
    (hP : P.toSubgroup = (inr : G →* extension ρ).range) {x : extension ρ} {g : G} :
    inr g ∈ hit P P x ↔ ρ g x.left.toAdd = x.left.toAdd := by
  constructor
  · rintro ⟨-,y,hy,he⟩
    obtain ⟨u,rfl⟩ := hP.le hy
    have h : x * inr u = inr g * x := mul_inv_eq_iff_eq_mul.mp he
    have hl := congrArg SemidirectProduct.left h
    rw [mul_left,left_inr,map_one,mul_one,mul_left,left_inr,one_mul,right_inr] at hl
    exact congrArg Multiplicative.toAdd hl.symm
  intro he
  refine ⟨hP.ge ⟨g,rfl⟩,inr (x.right⁻¹*g*x.right),hP.ge ⟨_,rfl⟩,?_⟩
  change x * inr (x.right⁻¹*g*x.right) * x⁻¹ = inr g
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · rw [mul_left,left_inr,map_one,mul_one,mul_left,left_inr,one_mul,right_inr]
    exact congrArg Multiplicative.ofAdd he.symm
  rw [mul_right,mul_right,right_inr,right_inr]
  group

/-- For a faithful action of an odd p-group, attaining the p-core in
the affine extension is equivalent to a regular vector. -/
theorem split_core_iff (hp : Odd p) (hG : IsPGroup p G) (ρ : Linear (ZMod 2) G V)
    (hf : Function.Injective ρ) :
    (∃ P R : Sylow p (extension ρ), (hit P R 1).Normal) ↔
    ∃ v, ∀ g : G, ρ g v = v → g = 1 := by
  obtain ⟨P,hP⟩ := complement_sylow hp hG ρ
  constructor
  · intro hn
    have ha := core_iff.mpr hn
    obtain ⟨M,-,hm⟩ := exists_minimal_le_of_wellFoundedLT
      (· ∈ Set.range (hit P P)) (hit P P 1) ⟨1,rfl⟩
    obtain ⟨x,rfl⟩ := hm.1
    refine ⟨x.left.toAdd,fun g hg => hf ?_⟩
    have h : inr g ∈ active p (extension ρ) := minimal_le_active P P hm ((split_hits hP).mpr hg)
    rw [map_one]
    apply LinearEquiv.ext
    intro v
    let y : extension ρ := inl (Multiplicative.ofAdd v)
    exact (split_hits (x:=y) hP).mp ⟨ha.le_sylow_of_normal P h,ha.le_sylow_of_normal (y • P) h⟩
  rintro ⟨v,hv⟩
  let y : extension ρ := inl (Multiplicative.ofAdd v)
  refine ⟨P,y • P,?_⟩
  have ht : hit P (y • P) 1 = ⊥ := by
    rw [show hit P (y • P) 1 = hit P P y by simp [hit]]
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    obtain ⟨g,rfl⟩ := hP.le hx.1
    rw [hv g ((split_hits hP).mp hx),map_one]
  rw [ht]
  infer_instance

omit [Finite G] [Finite V] [Fact p.Prime] in
theorem split_card_hit {ρ : Linear (ZMod 2) G V} {P : Sylow p (extension ρ)}
    (hP : P.toSubgroup = (inr : G →* extension ρ).range) (x : extension ρ) :
    Nat.card (hit P P x) = Nat.card ((stabilizer (autom V) x.left.toAdd).comap ρ) := by
  have hh : hit P P x = ((stabilizer (autom V) x.left.toAdd).comap ρ).map inr := by
    apply le_antisymm
    · intro g hg
      obtain ⟨t,rfl⟩ := hP.le hg.1
      exact ⟨t,(split_hits hP).mp hg,rfl⟩
    rintro _ ⟨g,hg,rfl⟩
    exact (split_hits hP).mpr hg
  rw [hh,Subgroup.card_map_of_injective inr_injective]

end SplitModel

/- ## Every word has a nontrivial stabilizer -/

section SharpWords

variable {p e : ℕ} [Fact p.Prime]
attribute [local instance] SylowOdd.finiteTransform

theorem bin_size (e : ℕ) : Nat.card (bin e) = 2^e := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

theorem transit (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (R : Sylow p (autom (bin e))) {x y : bin e} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g ∈ R.toSubgroup, g x = y := by
  classical
  have hs : stabilizer R.toSubgroup x = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr (fun g hg =>
      Subtype.ext (block_free hp he R hx g.property hg))
  have ht : orbit R.toSubgroup x = ({0} : Set (bin e))ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨g,rfl⟩ hy
      exact hx (g.val.injective ((show g.val x = 0 from hy).trans (map_zero _).symm))
    rw [Set.ncard_compl,Set.ncard_singleton,bin_size,← index_stabilizer,hs,index_bot,
      block_card hp he hm R,hm,Nat.add_sub_cancel]
  obtain ⟨g,hg⟩ := ht.ge (show y ∈ ({0} : Set (bin e))ᶜ from hy)
  exact ⟨g.val,g.property,hg⟩

abbrev blockWreath (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) :=
  planeGroup Y.toSubgroup R.toSubgroup

theorem wreath_size (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) :
    Nat.card (blockWreath Y R) = p^(p+1) := by
  have : NeZero e := ⟨he.1.ne'⟩
  rw [blockWreath,plane_card,circle_prime Y,block_card hp he hm R,Nat.card_fin,pow_succ']

omit [Fact p.Prime] in
theorem put_fixed (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e)))
    {v : space e p} {i : Fin p} (h : v i = 0) {g : autom (bin e)} (hg : g ∈ R.toSubgroup) :
    put i g ∈ blockWreath Y R ∧ put i g v = v := by
  refine ⟨⟨1,Y.toSubgroup.one_mem,fun j => if j = i then g else 1,
    fun j => by dsimp only; split; exact hg; exact one_mem _,rfl⟩,?_⟩
  funext j
  change (if j = i then g else 1) (v j) = v j
  by_cases he : j = i
  · simp [he,h]
  rw [ite_eq_right he]
  rfl

omit [Fact p.Prime] in
theorem put_inj (i : Fin p) : Function.Injective (put (e:=e) i) := by
  intro u w h
  apply LinearEquiv.ext
  intro v
  have h' := congrFun (congrArg (fun m : autom (space e p) => m (fun _ => v)) h) i
  change (if i = i then u else 1) v = (if i = i then w else 1) v at h'
  simpa using h'

theorem full_moves (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (R : Sylow p (autom (bin e))) {v : space e p} (h : ∀ i, v i ≠ 0)
    (σ : circle p) :
    ∃ g : Fin p → autom (bin e), (∀ j, g j ∈ R.toSubgroup) ∧ byBlocks σ g v = v := by
  choose g hg ht using fun j => transit hp he hm R (h (σ.symm j)) (h j)
  exact ⟨g,hg,funext ht⟩

theorem wreath_blocks (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (v : space e p) :
    ∃ d ∈ blockWreath Y R, d v = v ∧ d ≠ 1 := by
  have : NeZero e := ⟨he.1.ne'⟩
  have ht := (Fact.out : p.Prime).one_lt
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := hv
    have : Nontrivial R.toSubgroup := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [block_card hp he hm R]; exact ht)
    obtain ⟨g,hg⟩ := exists_ne (1 : R.toSubgroup)
    obtain ⟨hd,hf⟩ := put_fixed Y R hi g.property
    exact ⟨_,hd,hf,fun h => hg (Subtype.ext (put_inj i (h.trans (map_one (put i)).symm)))⟩
  push Not at hv
  have : Nontrivial Y.toSubgroup := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [circle_prime Y]; exact ht)
  obtain ⟨σ,hσ⟩ := exists_ne (1 : Y.toSubgroup)
  obtain ⟨g,hg,heq⟩ := full_moves hp he hm R hv σ.val
  refine ⟨byBlocks σ.val g,⟨σ.val,σ.property,g,hg,rfl⟩,heq,fun h => hσ ?_⟩
  have h' : byBlocks 1 (fun _ : Fin p => (1 : autom (bin e))) = 1 := LinearEquiv.ext fun _ => rfl
  exact Subtype.ext (blocks_inj (h.trans h'.symm)).1

theorem mersenne_period (hp : Odd p) (hm : 2^e = p+1) : isPeriod p 2 e := by
  obtain ⟨d,hd⟩ := exists_period (by decide : 1 < 2) (odd_avoids_two hp)
  have hd' : d ∣ e := (hd.2 e).mp (by rw [hm,Nat.add_sub_cancel])
  have hh : p ≤ 2^d-1 := Nat.le_of_dvd
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hd.1.ne' (by decide))) ((hd.2 d).mpr dvd_rfl)
  have h0 : 0 < e := Nat.pos_of_ne_zero (fun h => by
    rw [h,pow_zero] at hm
    have := (Fact.out : p.Prime).pos
    omega)
  have ht : e ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by rw [hm]; have := (Fact.out : p.Prime).pos; omega)
  rwa [Nat.le_antisymm ht (Nat.le_of_dvd h0 hd')]

def realizes (p n : ℕ) := ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
  Nat.card G = n ∧ ¬∃ P R : Sylow p G, (hit P R 1).Normal

end SharpWords

/- ## Orders and supports of the minimal point stabilizers -/

section WordStab

variable {p e : ℕ} [Fact p.Prime]
attribute [local instance] SylowOdd.finiteTransform

def wordGroup (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (v : space e p) :=
  blockWreath Y R ⊓ stabilizer (autom (space e p)) v

variable {Y : Sylow p (circle p)} {R : Sylow p (autom (bin e))}
  {v w : space e p}

theorem full_unique (hp : Odd p) (he : isPeriod p 2 e) (R : Sylow p (autom (bin e)))
    (hv : ∀ i, v i ≠ 0) (σ : circle p) {g h : Fin p → autom (bin e)}
    (hg : ∀ i, g i ∈ R.toSubgroup) (hh : ∀ i, h i ∈ R.toSubgroup)
    (h1 : byBlocks σ g v = v) (h2 : byBlocks σ h v = v) : g = h := by
  funext i
  apply inv_mul_eq_one.mp
  apply block_free hp he R (hv (σ.symm i)) (R.toSubgroup.mul_mem (inv_mem (hg i)) (hh i))
  rw [mul_apply_eq_comp,show h i (v (σ.symm i)) = v i from congrFun h2 i,
    ← show g i (v (σ.symm i)) = v i from congrFun h1 i]
  exact (g i).symm_apply_apply _

theorem full_size (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (hv : ∀ i, v i ≠ 0) :
    Nat.card (wordGroup Y R v) = p := by
  have : NeZero e := ⟨he.1.ne'⟩
  choose g hg hfix using fun σ : Y.toSubgroup => full_moves hp he hm R hv σ.val
  let f : Y.toSubgroup → wordGroup Y R v := fun σ =>
    ⟨byBlocks σ.val (g σ),⟨σ.val,σ.property,g σ,hg σ,rfl⟩,hfix σ⟩
  have hb : Function.Bijective f := by
    constructor
    · intro σ τ hh
      exact Subtype.ext (blocks_inj (show byBlocks σ.val (g σ) = byBlocks τ.val (g τ)
        from congrArg Subtype.val hh)).1
    rintro ⟨_,⟨σ,hσ,h,hh,rfl⟩,hs⟩
    let τ : Y.toSubgroup := ⟨σ,hσ⟩
    refine ⟨τ,Subtype.ext ?_⟩
    exact congrArg (byBlocks σ) (full_unique hp he R hv σ (hg τ) hh (hfix τ) hs)
  rw [← Nat.card_congr (Equiv.ofBijective f hb),circle_prime Y]

theorem single_size (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) {i : Fin p}
    (hv : ∀ j, v j = 0 ↔ j = i) : Nat.card (wordGroup Y R v) = p := by
  let f : R.toSubgroup → wordGroup Y R v := fun g =>
    ⟨put i g.val,put_fixed Y R ((hv i).mpr rfl) g.property⟩
  have hb : Function.Bijective f := by
    refine ⟨fun a b hh => Subtype.ext (put_inj i (congrArg Subtype.val hh)),?_⟩
    rintro ⟨d,hd,hf⟩
    obtain ⟨g,hg,hh⟩ := deleted_word hp he Y R hv hd hf
    exact ⟨⟨g,hg⟩,Subtype.ext hh.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb),block_card hp he hm R]

theorem above_minimum (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (v : space e p) :
    p ≤ Nat.card (wordGroup Y R v) := by
  have h := (IsPGroup.of_card (wreath_size hp he hm Y R)).to_inf_left
    (K:=stabilizer (autom (space e p)) v)
  obtain ⟨d,hd,hf,hn⟩ := wreath_blocks hp he hm Y R v
  have ht : wordGroup Y R v ≠ ⊥ := fun h' => hn (Subgroup.mem_bot.mp (h'.le ⟨hd,hf⟩))
  exact Nat.le_of_dvd Nat.card_pos (h.card_eq_or_dvd.resolve_left
    (fun h' => ht (Subgroup.card_eq_one.mp h')))

theorem zero_le (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) {i : Fin p}
    (hv : ∀ j, v j = 0 ↔ j = i) :
    wordGroup Y R v ≤ wordGroup Y R w ↔ w i = 0 := by
  constructor
  · intro hl
    have : Nontrivial R.toSubgroup := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [block_card hp he hm R]; exact (Fact.out : p.Prime).one_lt)
    obtain ⟨g,hg⟩ := exists_ne (1 : R.toSubgroup)
    have h : put i g.val w = w := (hl (show put i g.val ∈ wordGroup Y R v from
      put_fixed Y R ((hv i).mpr rfl) g.property)).2
    have hh : g.val (w i) = w i := by
      have hh := congrFun h i
      change (if i = i then g.val else 1) (w i) = w i at hh
      simpa using hh
    by_contra hn
    exact hg (Subtype.ext (block_free hp he R hn g.property hh))
  rintro hw d ⟨hd,hf⟩
  obtain ⟨g,hg,rfl⟩ := deleted_word hp he Y R hv hd hf
  exact put_fixed Y R hw hg

theorem circle_transit (Y : Sylow p (circle p)) (i j : Fin p) :
    ∃ σ ∈ Y.toSubgroup, σ i = j := by
  have hf : Function.Injective (fun σ : Y.toSubgroup => σ.val i) := by
    intro σ τ h
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply circle_free Y i (Y.toSubgroup.mul_mem (inv_mem σ.property) τ.property)
    change σ.val.symm (τ.val i) = i
    rw [← show σ.val i = τ.val i from h,Equiv.symm_apply_apply]
  have ht : Nat.card Y = Nat.card (Fin p) := (circle_prime Y).trans (Nat.card_fin _).symm
  obtain ⟨σ,hσ⟩ := ((Nat.bijective_iff_injective_and_card _).mpr ⟨hf,ht⟩).2 j
  exact ⟨σ.val,σ.property,hσ⟩

theorem full_agree (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (hv : ∀ i, v i ≠ 0) (hl : wordGroup Y R v ≤ wordGroup Y R w)
    {i : Fin p} (hi : v i = w i) : v = w := by
  funext j
  obtain ⟨σ,hσ,hj⟩ := circle_transit Y i j
  obtain ⟨g,hg,hfix⟩ := full_moves hp he hm R hv σ
  have hw : byBlocks σ g w = w := (hl ⟨⟨σ,hσ,g,hg,rfl⟩,hfix⟩).2
  have heq : σ.symm j = i := σ.symm_apply_eq.mpr hj.symm
  calc
    _ = g j (v (σ.symm j)) := (congrFun hfix j).symm
    _ = g j (w (σ.symm j)) := by rw [heq,hi]
    _ = w j := congrFun hw j

theorem normalize_full (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (hv : ∀ i, v i ≠ 0)
    (i : Fin p) {x : bin e} (hx : x ≠ 0) :
    ∃ w : space e p, (∀ j, w j ≠ 0) ∧ w i = x ∧ wordGroup Y R w ≤ wordGroup Y R v := by
  obtain ⟨s,hs,hs'⟩ := transit hp he hm R (hv i) hx
  have := isCyclic_of_prime_card (block_card hp he hm R)
  refine ⟨fun j => s (v j),fun j h => hv j (s.injective (h.trans (map_zero s).symm)),hs',?_⟩
  rintro d ⟨hd,hf⟩
  refine ⟨hd,?_⟩
  obtain ⟨σ,hσ,g,hg,rfl⟩ := hd
  apply mem_stabilizer_iff.mpr
  funext j
  apply s.injective
  have hh : s * g j = g j * s := congrArg Subtype.val
    (mul_comm' (⟨s,hs⟩ : R.toSubgroup) (⟨g j,hg j⟩ : R.toSubgroup))
  change (s * g j) (v (σ.symm j)) = s (v j)
  rw [hh]
  exact congrFun (mem_stabilizer_iff.mp hf) j

end WordStab

/- ## Counting distinct minimal stabilizers by normalization -/

section WordIndex

variable {p e : ℕ} [Fact p.Prime]
attribute [local instance] SylowOdd.finiteTransform

abbrev Other (i : Fin p) := ↥(({i} : Set (Fin p))ᶜ)
abbrev NZ (e : ℕ) := ↥(({0} : Set (bin e))ᶜ)
abbrev WordIndex (e : ℕ) (i : Fin p) := Fin p ⊕ (Other i → NZ e)

omit [Fact p.Prime] in
theorem index_count (hm : 2^e = p+1) (i : Fin p) :
    Nat.card (WordIndex e i) = p + p^(p-1) := by
  rw [Nat.card_sum,Nat.card_fin,Nat.card_fun]
  unfold Other NZ
  rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton,bin_size,hm,Nat.add_sub_cancel,
    Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton,Nat.card_fin]

def marked (i : Fin p) (x : bin e) (f : Other i → NZ e) : space e p :=
  fun j => if h : j = i then x else (f ⟨j,h⟩).val

def missing (x : bin e) (a : Fin p) : space e p := fun j => if j = a then 0 else x

def word (i : Fin p) (x : bin e) : WordIndex e i → space e p :=
  Sum.elim (missing x) (marked i x)

variable {i : Fin p} {x : bin e}

omit [Fact p.Prime] in
theorem marked_full (hx : x ≠ 0) (f : Other i → NZ e) (j : Fin p) : marked i x f j ≠ 0 := by
  unfold marked
  split
  · exact hx
  exact (f _).property

omit [Fact p.Prime] in
theorem missing_one (hx : x ≠ 0) (a j : Fin p) : missing x a j = 0 ↔ j = a := by
  simp [missing,hx]

theorem word_card (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (hx : x ≠ 0)
    (c : WordIndex e i) : Nat.card (wordGroup Y R (word i x c)) = p := by
  rcases c with a|f
  · exact single_size hp he hm Y R (missing_one hx a)
  exact full_size hp he hm Y R (marked_full hx f)

theorem word_inj (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (i : Fin p) (hx : x ≠ 0) :
    Function.Injective (fun c => wordGroup Y R (word i x c)) := by
  rintro (a|f) (b|g) h
  · have h1 : missing x b a = 0 := (zero_le hp he hm Y R (missing_one hx a)).mp h.le
    exact congrArg Sum.inl ((missing_one hx b a).mp h1)
  · exact absurd ((zero_le hp he hm Y R (missing_one hx a)).mp h.le) (marked_full hx g a)
  · exact absurd ((zero_le hp he hm Y R (missing_one hx b)).mp h.ge) (marked_full hx f b)
  have hv : marked i x f = marked i x g :=
    full_agree hp he hm (marked_full hx f) h.le (i:=i) (by simp [marked])
  apply congrArg Sum.inr
  funext j
  apply Subtype.ext
  have hj : j.val ≠ i := j.property
  simpa [marked,hj] using congrFun hv j.val

theorem word_below (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) (i : Fin p) (hx : x ≠ 0)
    (v : space e p) : ∃ c, wordGroup Y R (word i x c) ≤ wordGroup Y R v := by
  by_cases h : ∃ j, v j = 0
  · obtain ⟨j,hj⟩ := h
    exact ⟨Sum.inl j,(zero_le hp he hm Y R (missing_one hx j)).mpr hj⟩
  push Not at h
  obtain ⟨w,hw,hi,hl⟩ := normalize_full hp he hm Y R h i hx
  let f : Other i → NZ e := fun j => ⟨w j.val,hw _⟩
  have ha : word i x (Sum.inr f) = w := by
    funext j
    change marked i x f j = w j
    unfold marked
    split
    · subst j; exact hi.symm
    rfl
  exact ⟨Sum.inr f,by rw [ha]; exact hl⟩

end WordIndex

/- ## Actual minimal Sylow intersections in the sharp example -/

section SharpMinima

variable {p e : ℕ} [Fact p.Prime]
attribute [local instance] SylowOdd.finiteTransform
open SemidirectProduct
variable {Y : Sylow p (circle p)} {R : Sylow p (autom (bin e))}

abbrev affine (Y : Sylow p (circle p)) (R : Sylow p (autom (bin e))) :=
  extension (blockWreath Y R).subtype

variable {P : Sylow p (affine Y R)}
attribute [local instance] splitFinite

omit [Fact p.Prime] in
theorem order_words (hP : P.toSubgroup = (inr : blockWreath Y R →* affine Y R).range)
    (x y : affine Y R) :
    hit P P x ≤ hit P P y ↔ wordGroup Y R x.left.toAdd ≤ wordGroup Y R y.left.toAdd := by
  constructor
  · rintro h u ⟨hu,hfix⟩
    let d : blockWreath Y R := ⟨u,hu⟩
    exact ⟨hu,(split_hits (g:=d) hP).mp (h ((split_hits hP).mpr hfix))⟩
  intro h z hz
  obtain ⟨d,rfl⟩ := hP.le hz.1
  exact (split_hits hP).mpr (h ⟨d.property,(split_hits hP).mp hz⟩).2

omit [Fact p.Prime] in
theorem compare_words (hP : P.toSubgroup = (inr : blockWreath Y R →* affine Y R).range)
    (x : affine Y R) :
    Nat.card (hit P P x) = Nat.card (wordGroup Y R x.left.toAdd) := by
  rw [split_card_hit hP]
  let D := blockWreath Y R
  let T := stabilizer (autom (space e p)) x.left.toAdd
  change Nat.card (T.subgroupOf D) = Nat.card (D ⊓ T : Subgroup _)
  rw [← Subgroup.card_map_of_injective (K:=T.subgroupOf D) D.subtype_injective,
    Subgroup.subgroupOf_map_subtype,inf_comm]

def minimumSet {G : Type} [Group G] (P : Sylow p G) :=
  {M : Subgroup G | Minimal (· ∈ Set.range (hit P P)) M}

theorem aff_minima (hp : Odd p) (he : isPeriod p 2 e) (hm : 2^e = p+1)
    (hP : P.toSubgroup = (inr : blockWreath Y R →* affine Y R).range) :
    (minimumSet P).ncard = p + p^(p-1) ∧ ∀ M ∈ minimumSet P, Nat.card M = p := by
  have : NeZero e := ⟨he.1.ne'⟩
  let i : Fin p := ⟨0,(Fact.out : p.Prime).pos⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : bin e)
  let v : WordIndex e i → affine Y R :=
    fun c => inl (Multiplicative.ofAdd (word i x c))
  have hc (c) : Nat.card (hit P P (v c)) = p := by
    rw [compare_words hP]
    exact word_card hp he hm Y R hx c
  have hsub (c) : hit P P (v c) ∈ minimumSet P := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩ hl
    refine (Subgroup.eq_of_le_of_card_ge hl ?_).ge
    rw [hc,compare_words hP]
    exact above_minimum hp he hm Y R _
  let f : WordIndex e i → minimumSet P := fun c => ⟨_,hsub c⟩
  have hs : Function.Surjective f := by
    rintro ⟨M,hM⟩
    obtain ⟨y,rfl⟩ := hM.1
    obtain ⟨c,hc'⟩ := word_below hp he hm Y R i hx y.left.toAdd
    have hl := (order_words hP (v c) y).mpr hc'
    exact ⟨c,Subtype.ext (le_antisymm hl (hM.2 ⟨_,rfl⟩ hl))⟩
  have hi : Function.Injective f := by
    intro c d hh
    have hh' : hit P P (v c) = hit P P (v d) := congrArg Subtype.val hh
    exact word_inj hp he hm Y R i hx
      (le_antisymm ((order_words hP _ _).mp hh'.le) ((order_words hP _ _).mp hh'.ge))
  refine ⟨?_,?_⟩
  · rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),index_count hm]
  intro M hM
  obtain ⟨c,he⟩ := hs ⟨M,hM⟩
  have he' : hit P P (v c) = M := congrArg Subtype.val he
  exact he' ▸ hc c

theorem threshold_primes (e : ℕ) : (threshold e p).primeFactors.card ≤ 2 := by
  have hh : (threshold e p).primeFactors ⊆ ({2,p} : Finset ℕ) := by
    intro t ht
    have h := Nat.prime_of_mem_primeFactors ht
    have hd := Nat.dvd_of_mem_primeFactors ht
    rw [threshold,h.dvd_mul] at hd
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact hd.imp (Nat.prime_eq_prime_of_dvd_pow h Nat.prime_two)
      (Nat.prime_eq_prime_of_dvd_pow h Fact.out)
  apply (Finset.card_le_card hh).trans
  by_cases hn : p = 2
  · simp [hn]
  simp [Ne.symm hn]

theorem exact_example (hp : Odd p) (hm : 2^e = p+1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
      Nat.card G = threshold e p ∧ (Nat.card G).primeFactors.card ≤ 2 ∧
      (¬∃ P R : Sylow p G, (hit P R 1).Normal) ∧
      ∃ P : Sylow p G, (minimumSet P).ncard = p+p^(p-1) ∧
        ∀ M ∈ minimumSet P, Nat.card M = p := by
  have he := mersenne_period hp hm
  let Y : Sylow p (circle p) := default
  let R : Sylow p (autom (bin e)) := default
  let D := blockWreath Y R
  have hd : IsPGroup p D := IsPGroup.of_card (wreath_size hp he hm Y R)
  let ρ := D.subtype
  have ht : Nat.card (extension ρ) = threshold e p := by
    rw [split_count,Nat.card_fun,Nat.card_fin,bin_size,← pow_mul,
      show Nat.card D = _ from wreath_size hp he hm Y R]
    rfl
  obtain ⟨P,hP⟩ := complement_sylow hp hd ρ
  refine ⟨extension ρ,_,inferInstance,split_solvable hd ρ,ht,by rw [ht]; exact threshold_primes e,
    ?_,P,aff_minima hp he hm (Y:=Y) (R:=R) hP⟩
  rw [split_core_iff hp hd ρ D.subtype_injective]
  rintro ⟨v,hv⟩
  obtain ⟨d,hd',he',hne⟩ := wreath_blocks hp he hm Y R v
  exact hne (congrArg Subtype.val (hv ⟨d,hd'⟩ he'))

theorem sharp_example (hp : Odd p) (hm : 2^e = p+1) : realizes p (threshold e p) := by
  obtain ⟨G,hG,hF,hS,hc,-,hn,-⟩ := exact_example hp hm
  exact ⟨G,hG,hF,hS,hc,hn⟩

theorem threshold_least (hp : Odd p) (hm : 2^e = p+1) :
    IsLeast {n | realizes p n} (threshold e p) := by
  refine ⟨sharp_example hp hm,?_⟩
  rintro n ⟨G,hG,hF,hS,rfl,hn⟩
  exact (sharp_order G hp hn (mersenne_period hp hm)).2

theorem three_least : IsLeast {n | realizes 3 n} 5184 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact threshold_least (p:=3) (e:=2) (by decide) (by decide)

theorem seven_least : IsLeast {n | realizes 7 n} 12089663946752 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact threshold_least (p:=7) (e:=3) (by decide) (by decide)

end SharpMinima

end SylowFailure

#print axioms SylowFailure.split_count
#print axioms SylowFailure.split_solvable
#print axioms SylowFailure.right_card
#print axioms SylowFailure.complement_sylow
#print axioms SylowFailure.split_hits
#print axioms SylowFailure.split_core_iff
#print axioms SylowFailure.split_card_hit
#print axioms SylowFailure.bin_size
#print axioms SylowFailure.transit
#print axioms SylowFailure.wreath_size
#print axioms SylowFailure.put_fixed
#print axioms SylowFailure.put_inj
#print axioms SylowFailure.full_moves
#print axioms SylowFailure.wreath_blocks
#print axioms SylowFailure.mersenne_period
#print axioms SylowFailure.full_unique
#print axioms SylowFailure.full_size
#print axioms SylowFailure.single_size
#print axioms SylowFailure.above_minimum
#print axioms SylowFailure.zero_le
#print axioms SylowFailure.circle_transit
#print axioms SylowFailure.full_agree
#print axioms SylowFailure.normalize_full
#print axioms SylowFailure.index_count
#print axioms SylowFailure.marked_full
#print axioms SylowFailure.missing_one
#print axioms SylowFailure.word_card
#print axioms SylowFailure.word_inj
#print axioms SylowFailure.word_below
#print axioms SylowFailure.order_words
#print axioms SylowFailure.compare_words
#print axioms SylowFailure.aff_minima
#print axioms SylowFailure.threshold_primes
#print axioms SylowFailure.exact_example
#print axioms SylowFailure.sharp_example
#print axioms SylowFailure.threshold_least
#print axioms SylowFailure.three_least
#print axioms SylowFailure.seven_least
