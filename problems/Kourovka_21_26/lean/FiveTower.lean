import OddLifting
import Partial

/-!
# Unbounded towers with alternating layers

The original conclusion for FiveSeries is unconditional. Neither the odd-order theorem
nor classification is among its hypotheses. We also allow
different left and right Sylow families in the translated statement.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Solvable cover kernels at a power of the alternating group -/

section Control

open SylowPower

variable {G S Q I : Type} [Group G] [Group S] [Group Q]

theorem solvable_coordinates [Finite I] {H : I → Type} [∀ i, Group (H i)]
    (t : ∀ i, G →* H i) (hs : ∀ i, Group.IsSolvable (H i))
    (hi : ∀ x, (∀ i, t i x = 1) → x = 1) : Group.IsSolvable G := by
  classical
  let := Fintype.ofFinite I
  choose n hn using fun i => (hs i).solvable
  let m := Finset.univ.sup n
  refine ⟨m,(Subgroup.eq_bot_iff_forall _).mpr (fun x hx => hi x (fun i => ?_))⟩
  have hl : Subgroup.derivedSeries (H i) m ≤ Subgroup.derivedSeries (H i) (n i) :=
    Subgroup.derivedSeries_antitone _ (Finset.le_sup (f:=n) (Finset.mem_univ i))
  have he := hl (Subgroup.map_derivedSeries_le_derivedSeries (t i) m ⟨x,hx,rfl⟩)
  exact (Subgroup.eq_bot_iff_forall _).mp (hn i) _ he

theorem control_power [Finite G] [Finite I] (f : G →* Q)
    (e : (I → S) ≃* f.ker)
    (hs : ∀ U : Sylow 2 S, Group.IsSolvable (normalizer (U.toSubgroup : Set S))) :
    control f := by
  intro P
  obtain ⟨L,hL⟩ := local_sylow f P f.ker le_rfl (fun w => by
    rw [show f w = 1 from w.property]; exact Subgroup.one_mem _)
  let r (i : I) := (Pi.evalMonoidHom (fun _ : I => S) i).comp e.symm.toMonoidHom
  have hr (i : I) : Function.Surjective (r i) := by
    intro z
    exact ⟨e (fun _ => z),congrFun (e.symm_apply_apply _) i⟩
  let U (i : I) := L.mapSurjective (hr i)
  let K := smallNormalizer f P
  let d : K →* f.ker := Subgroup.inclusion inf_le_left
  have hn (x : K) : d x ∈ normalizer (L.toSubgroup : Set f.ker) := by
    rw [hL,Subgroup.mem_normalizer_iff]
    intro y
    have he := Subgroup.mem_normalizer_iff.mp x.property.2 y.val
    exact ⟨fun h => (he.mp ⟨h,y.property⟩).1,fun h => (he.mpr ⟨h,
      f.ker.mul_mem (f.ker.mul_mem x.property.1 y.property)
        (f.ker.inv_mem x.property.1)⟩).1⟩
  let t (i : I) := ((r i).comp d).codRestrict
    (normalizer ((U i).toSubgroup : Set S)) (fun x =>
      Subgroup.le_normalizer_map (r i) ⟨d x,hn x,rfl⟩)
  apply solvable_coordinates t (fun i => hs (U i))
  intro x hx
  apply Subgroup.inclusion_injective (show K ≤ f.ker from inf_le_left)
  apply e.symm.injective
  rw [map_one,map_one]
  funext i
  exact congrArg (fun s : normalizer ((U i).toSubgroup : Set S) => s.val) (hx i)


theorem five_normalizer (U : Sylow 2 AltFive) :
    Group.IsSolvable (normalizer (U.toSubgroup : Set AltFive)) := by
  let H := normalizer (U.toSubgroup : Set AltFive)
  let i := fixedFive U
  have hfix (g : H) : g.val.val i = i := by
    unfold i
    rw [← fixedFive_move,Sylow.smul_eq_iff_mem_normalizer.mpr g.property]
  let X := {j : Five // j ≠ i}
  let a : MulAction H X := {
    smul g j := ⟨g.val.val j.val,fun he =>
      j.property (g.val.val.injective (he.trans (hfix g).symm))⟩
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have ht : Function.Injective (toPermHom H X) := by
    intro g h he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro j
    by_cases hj : j = i
    · rw [hj,hfix,hfix]
    exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp he (⟨j,hj⟩ : X))
  have : Group.IsSolvable (Equiv.Perm X) := Equiv.Perm.isSolvable (by
    change Nat.card {j : Five // j ≠ i} ≤ 4
    simp)
  exact Group.isSolvable_of_isSolvable_injective ht

theorem control_five [Finite G] [Finite I] {f : G →* Q}
    (e : (I → AltFive) ≃* f.ker) : control f :=
  control_power f e five_normalizer

theorem clear_with_solvable [Finite I] (f : G →* Q)
    (e : (I → AltFive) ≃* f.ker) : SylowTransfer.ClearPoint f .solvable := by
  classical
  intro P J _ H E _ _ π hs ho L hL C a v
  change ¬2 ∣ Nat.card π.ker ∧ Group.IsSolvable π.ker at ho
  have : Group.IsSolvable π.ker := ho.2
  apply clear_normal π hs ho.1 P L hL _ e (H:=H) inf_le_left _ C a v
  rintro x ⟨hx,hf⟩
  exact ⟨hx,show f x ∈ J from (show f x = 1 from hf).symm ▸ J.one_mem⟩

end Control

/- ## Passing both assertions through an arbitrary power of the alternating group -/

section FiveLayer

open SylowPower

variable {G Q I ι : Type} [Group G] [Group Q] {f : G →* Q} {pr : ι → ℕ}

theorem five_frame [Finite I] {N : Subgroup G} [N.Normal]
    (e : (I → AltFive) ≃* N) : ∃ _ : MulAction G I, Nonempty (Frame AltFive N I) := by
  classical
  obtain ⟨_,w,h⟩ := initial_frame (MonoidHom.id G) N e
  refine ⟨inferInstance,⟨e.symm,fun g i => MulAut.conjNormal (w g i),?_⟩⟩
  intro g x i
  let a := (Pi.evalMonoidHom (fun _ : I => AltFive) (g • i)).comp
    (actsOn (MonoidHom.id G) N e g).toMonoidHom
  let b := (MulAut.conjNormal (w g i) : MulAut AltFive).toMonoidHom.comp
    (Pi.evalMonoidHom (fun _ : I => AltFive) i)
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [MulEquiv.symm_apply_apply]
  change y ∈ MonoidHom.eqLocus a b
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro j
  change actsOn (MonoidHom.id G) N e g (putFive j (y j)) (g • i) =
    MulAut.conjNormal (w g i) (putFive j (y j) i)
  rw [h]
  by_cases he : i = j
  · simp [he,putFive]
  simp [putFive,Pi.mulSingle_eq_of_ne he,Pi.mulSingle_eq_of_ne ((MulAction.injective g).ne he)]

theorem five_center {N : Subgroup G} (e : (I → AltFive) ≃* N) {x : G}
    (hx : x ∈ N) (hc : x ∈ centralizer (N : Set G)) : x = 1 := by
  let u : N := ⟨x,hx⟩
  suffices h : e.symm u = 1 from congrArg Subtype.val (e.symm.injective
    (h.trans (map_one e.symm).symm) : u = 1)
  funext i
  apply Subtype.ext
  apply coefficient_unique
  intro t
  let v := e (fun _ => t)
  have he : u*v = v*u := Subtype.ext (mem_centralizer_iff.mp hc _ v.property).symm
  have h := congrArg e.symm he
  rw [map_mul,map_mul,show e.symm v = _ from e.symm_apply_apply _] at h
  have hi : (e.symm u i).val * t.val = t.val * (e.symm u i).val :=
    congrArg Subtype.val (congrFun h i)
  change (e.symm u i).val * t.val * (e.symm u i).val⁻¹ =
    (1 : SymFive) * t.val * (1 : SymFive)⁻¹
  rw [hi,mul_inv_cancel_right,one_mul,inv_one,mul_one]


variable [Finite I] [Finite G] [∀ i, Fact (pr i).Prime]

theorem five_active {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (e : (I → AltFive) ≃* f.ker) : active p G ≤ centralizer (f.ker : Set G) := by
  have : IsSimpleGroup AltFive := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨_,⟨E⟩⟩ := five_frame e
  obtain ⟨V,hV⟩ := five_single_test (MulEquiv.refl AltFive) hp
  exact clear_with_frame E ((Fact.out : p.Prime).odd_of_ne_two hp) hV

theorem five_commutation (hf : Function.Surjective f) (e : (I → AltFive) ≃* f.ker)
    (hn : ∀ i, pr i ≠ 2) (ho : OddComm pr Q) : OddComm pr G := by
  intro i j hij x hx y hy
  have hx' := five_active (hn i) e hx
  have hy' := five_active (hn j) e hy
  have hc := ho hij _ (map_active_le f hf ⟨x,hx,rfl⟩) _ (map_active_le f hf ⟨y,hy,rfl⟩)
  apply mul_inv_eq_one.mp
  apply five_center e
  · rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,hc.eq,mul_inv_cancel]
  exact mul_mem (mul_mem hx' hy') (inv_mem (mul_mem hy' hx'))

def OpenJoint (pr : ι → ℕ) (G : Type) [Group G] : Prop :=
  OddComm pr G ∧ ∃ A : Subgroup G → Prop, Hereditary A ∧
    Joint pr A (fun _ => True) .solvable

theorem five_step (hf : Function.Surjective f) (e : (I → AltFive) ≃* f.ker)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) (h : OpenJoint pr Q) :
    OpenJoint pr G := by
  obtain ⟨hc,A,ha,hj⟩ := h
  have fill : FillRegular pr f (fun _ => True) (fun _ => True) :=
    fill_at_five hf e hi hn (regular_palette hi hn) (fun _ _ _ _ _ => trivial) hc
  obtain ⟨hd,hs⟩ := tested_of_clear (clear_with_solvable f e) fill
  exact ⟨five_commutation hf e hn hc,_,hereditary_pass f True ha,
    joint_lift f hf ha hj True (fun _ => hd) (control_five e) hs⟩

end FiveLayer

/- ## Top quotients admitting simultaneous prescriptions -/

section Terminal

variable {G ι : Type} [Group G] [Finite G] {pr : ι → ℕ}

theorem joint_of_guide (ho : OddComm pr G) (h : Guide G (prependTwo pr)) :
    OpenJoint pr G := by
  have ha : Hereditary (G:=G) (fun _ => True) := fun _ _ _ => trivial
  refine ⟨ho,fun _ => True,ha,?_⟩
  intro P R E _ _ π _ _ L hL C X Y t
  obtain ⟨r,v,hm⟩ := exists_optimum (A:=fun _ => True) (d:=tested π L C P R) ⟨1,1,trivial⟩
  let Z : (i : Option ι) → Sylow (prependTwo pr i) G := fun
    | none => P
    | some i => X i
  let W : (i : Option ι) → Sylow (prependTwo pr i) G := fun
    | none => R
    | some i => Y i
  let s : Option ι → G := fun
    | none => r
    | some i => t i
  obtain ⟨x,hx⟩ := h Z W s
  obtain ⟨k,hk,he⟩ := hx none
  obtain ⟨v',hv⟩ := tested_move P R π L hL C x r k hk v he
  exact ⟨x,v',fun i => hx (some i),optimum_below ha hm k hv,trivial⟩

def countsCoprime (G : Type) [Group G] := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  Nat.Coprime (Nat.card (Sylow p G)) (Nat.card (Sylow q G))

def oneOddDivisor (G : Type) [Group G] := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 →
  p ∣ Nat.card G → q ∣ Nat.card G → p = q

theorem sylow_absent {p : ℕ} [Fact p.Prime] (h : ¬p ∣ Nat.card G) (P : Sylow p G) :
    P.toSubgroup = ⊥ := by
  have hc := Sylow.card_eq_multiplicity P
  rw [Nat.factorization_eq_zero_of_not_dvd h,pow_zero] at hc
  exact Subgroup.card_eq_one.mp hc

theorem absent_count {p : ℕ} [Fact p.Prime] (h : ¬p ∣ Nat.card G) :
    Nat.card (Sylow p G) = 1 := by
  have : Subsingleton (Sylow p G) := ⟨fun P R => Sylow.ext
    ((sylow_absent h P).trans (sylow_absent h R).symm)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

theorem absent_active {p : ℕ} [Fact p.Prime] (h : ¬p ∣ Nat.card G) :
    active p G = ⊥ := by
  apply eq_bot_iff.mpr
  apply normalClosure_le_normal
  rintro x ⟨P,R,M,hm,hx⟩
  obtain ⟨y,rfl⟩ := hm.1
  exact (sylow_absent h P).le hx.1

theorem one_coprime (h : oneOddDivisor G) : countsCoprime G := by
  intro p q hp hq hpq
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases hpG : p ∣ Nat.card G
  case neg => rw [absent_count hpG]; exact Nat.coprime_one_left _
  by_cases hqG : q ∣ Nat.card G
  case neg => rw [absent_count hqG]; exact Nat.coprime_one_right _
  by_contra he
  obtain ⟨r,hr,hrp,hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  let P : Sylow p G := default
  have hrG := hrp.trans (P.card_dvd_index.trans P.toSubgroup.index_dvd_card)
  have hpr : p ≠ r := fun e => not_dvd_card_sylow p G (e.symm ▸ hrp)
  have hqr : q ≠ r := fun e => not_dvd_card_sylow q G (e.symm ▸ hrq)
  by_cases hr2 : r = 2
  · exact hpq (h p q hp hq (hr2 ▸ hpr) (hr2 ▸ hqr) hpG hqG)
  by_cases hp2 : p = 2
  · exact hqr (h q r hq hr (by omega) hr2 hqG hrG)
  exact hpr (h p r hp hr hp2 hr2 hpG hrG)


variable [∀ i, Fact (pr i).Prime]

theorem one_commutes (h : oneOddDivisor G) (hi : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) : OddComm pr G := by
  intro i j hij x hx y hy
  by_cases hd : pr i ∣ Nat.card G
  · have he : ¬pr j ∣ Nat.card G :=
      fun he => hij (hi (h _ _ Fact.out Fact.out (hn i) (hn j) hd he))
    rw [absent_active he,mem_bot] at hy
    rw [hy]
    exact Commute.one_right _
  rw [absent_active hd,mem_bot] at hx
  rw [hx]
  exact Commute.one_left _

theorem guide_coprime [Finite ι] (h : countsCoprime G) (hi : Function.Injective pr) :
    Guide G pr := by
  let := Fintype.ofFinite ι
  intro P R t
  have hc : Pairwise fun i j => Nat.Coprime
      (Nat.card (Sylow (pr i) G)) (Nat.card (Sylow (pr j) G)) :=
    fun _ _ e => h _ _ Fact.out Fact.out (hi.ne e)
  obtain ⟨x,hx⟩ := Synchronization.diagonal_transitive (G:=G) (fun i => Sylow (pr i) G)
    hc R (fun i => t i • R i)
  refine ⟨x,fun i => ⟨1,Subgroup.one_mem _,?_⟩⟩
  rw [one_mul,hit,hit,show x • R i = t i • R i from congrFun hx i]

omit [∀ i, Fact (pr i).Prime] in
theorem prepend_injective (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) :
    Function.Injective (prependTwo pr) := by
  rintro (_ | i) (_ | j) he
  · rfl
  · exact (hn j he.symm).elim
  · exact (hn i he).elim
  · rw [hi (show pr i = pr j from he)]

theorem prepend_primes (i : Option ι) : Fact (prependTwo pr i).Prime := by
  cases i with
  | none => exact (inferInstance : Fact (Nat.Prime 2))
  | some i => exact (inferInstance : Fact (pr i).Prime)

theorem one_top [Finite ι] (h : oneOddDivisor G) (hi : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) : OpenJoint pr G := by
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  exact joint_of_guide (one_commutes h hi hn)
    (guide_coprime (one_coprime h) (prepend_injective hi hn))

theorem nilpotent_top [Group.IsNilpotent G] (hi : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) : OpenJoint pr G := by
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  exact joint_of_guide (odd_comm_solvable hi hn G) (guide_of_subset (guideAt_nilpotent 1))

theorem solvable_top [Finite ι] [Group.IsSolvable G] (h : countsCoprime G)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) : OpenJoint pr G := by
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  exact joint_of_guide (odd_comm_solvable hi hn G)
    (guide_coprime h (prepend_injective hi hn))

end Terminal

/- ## Extensions with invariant lifts of odd minima -/

section StableExtension

variable {G Q ι : Type} [Group G] [Group Q] {pr : ι → ℕ} {f : G →* Q}

/-- Odd commutation ascends through an arbitrary solvable normal subgroup. -/
theorem commute_solvable_kernel [∀ j, Fact (pr j).Prime]
    (hi : Function.Injective pr) (hne : ∀ j, pr j ≠ 2) (ho : OddComm pr Q)
    (H : Type) [Group H] [Finite H] (d : H →* Q) (hd : Function.Surjective d)
    [Group.IsSolvable d.ker] : OddComm pr H := by
  by_cases hb : d.ker = ⊥
  · intro i j hij x hx y hy
    apply (MonoidHom.ker_eq_bot_iff d).mp hb
    rw [map_mul,map_mul]
    exact ho hij _ (map_active_le d hd ⟨x,hx,rfl⟩) _ (map_active_le d hd ⟨y,hy,rfl⟩)
  obtain ⟨N,hle,hn⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Subgroup H => M.Normal ∧ M ≠ ⊥) d.ker ⟨inferInstance,hb⟩
  have : N.Normal := hn.1.1
  have hsol : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  apply pass_commutation hi hne H N hn hsol
  let q := QuotientGroup.mk' N
  let e := QuotientGroup.lift N d hle
  have : Group.IsSolvable e.ker := by
    rw [show e.ker = d.ker.map q from QuotientGroup.ker_lift N d hle]
    let u := (q.comp d.ker.subtype).codRestrict (d.ker.map q) (fun x => ⟨x.val,x.property,rfl⟩)
    apply Group.isSolvable_of_surjective (f:=u)
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hcard : Nat.card (H ⧸ N) < Nat.card H := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hn.1.2)
  exact commute_solvable_kernel hi hne ho (H ⧸ N) e
    (QuotientGroup.lift_surjective_of_surjective N d hd hle)
termination_by Nat.card H

def stableOver (f : G →* Q) (p : ℕ) : Prop :=
  ∀ (Z : Sylow p G) (t : G), t ∈ Z.toSubgroup → f t ∈ active p Q →
    ∀ n ∈ f.ker, n * t * n⁻¹ ∈ Z.toSubgroup

theorem control_solvable [Group.IsSolvable f.ker] : control f :=
  fun _ => Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (show smallNormalizer f _ ≤ f.ker from inf_le_left))

variable [Finite G] [∀ j, Fact (pr j).Prime]

theorem stable_full (hf : Function.Surjective f) (hs : ∀ i, stableOver f (pr i)) :
    FullStep pr f (fun _ => True) (fun _ => True) := by
  intro P R X Y x _ hm a b
  refine ⟨a,1,one_mem _,trivial,by rw [one_mul],fun i => ⟨1,one_mem _,?_⟩⟩
  rw [one_mul]
  let u := a.val * x
  let v := (b i).val * x
  let z := v * u⁻¹
  have hxu : f u = f x := by
    simp only [u,map_mul,show f a.val = 1 from a.property,one_mul]
  have hz : z ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hxu,show f v = f x by
      simp only [v,map_mul,show f (b i).val = 1 from (b i).property,one_mul],mul_inv_cancel]
  intro t ht
  have ht' : f t ∈ shadow f (X i) (Y i) x := by
    rw [← shadow_eq_of_map_eq _ _ _ hxu]
    exact hit_maps_le _ _ _ u ⟨t,ht,rfl⟩
  have hy := hs i (u • Y i) t ht.2 (SylowPower.shadow_active hf _ _ _ (hm i) ht')
    z⁻¹ (f.ker.inv_mem hz)
  refine ⟨ht.1,?_⟩
  change t ∈ (v • Y i).toSubgroup
  rw [show v = z * u from (inv_mul_cancel_right v u).symm, mul_smul]
  refine ⟨z⁻¹ * t * (z⁻¹)⁻¹,hy,?_⟩
  change z * _ * z⁻¹ = t
  group

theorem stable_step [Group.IsSolvable f.ker] (hf : Function.Surjective f)
    (hs : ∀ i, stableOver f (pr i)) (hi : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) (h : OpenJoint pr Q) : OpenJoint pr G := by
  obtain ⟨ho,A,ha,hj⟩ := h
  exact ⟨commute_solvable_kernel hi hn ho G f hf,_,hereditary_pass f False ha,
    joint_lift f hf ha hj False False.elim control_solvable
      (tested_of_full f False (stable_full hf hs))⟩

omit [Finite G] in
theorem stable_central {p : ℕ} (hc : f.ker ≤ center G) : stableOver f p := by
  intro Z t ht _ n hn
  rwa [← Subgroup.mem_center_iff.mp (hc hn) t,mul_inv_cancel_right]

theorem stable_unique {p : ℕ} [Fact p.Prime] (hc : active p Q = ⊥)
    [Subsingleton (Sylow p f.ker)] : stableOver f p := by
  intro Z t ht hm n hn
  rw [hc,mem_bot] at hm
  obtain ⟨L,hL⟩ := local_sylow f Z f.ker le_rfl (fun w => by
    rw [show f w = 1 from w.property]; exact Subgroup.one_mem _)
  let v : f.ker := ⟨n,hn⟩
  let s : f.ker := ⟨t,hm⟩
  have hs : s ∈ L.toSubgroup := by rw [hL]; exact ht
  have h : v * s * v⁻¹ ∈ (v • L).toSubgroup := ⟨s,hs,rfl⟩
  rw [Subsingleton.elim (v • L) L,hL] at h
  exact h

theorem stable_nilpotent {p : ℕ} [Fact p.Prime] [Group.IsNilpotent f.ker]
    (hc : active p Q = ⊥) : stableOver f p := by
  let L : Sylow p f.ker := default
  let := L.unique_of_normal
    (Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent L)
  exact stable_unique hc

/-- The p-elements over the activated subgroup of the quotient
act by inner automorphisms on the kernel. -/
def innerOver (f : G →* Q) (p : ℕ) : Prop :=
  ∀ (Z : Sylow p G) (t : G), t ∈ Z.toSubgroup → f t ∈ active p Q →
    MulAut.conjNormal t ∈ (MulAut.conj : f.ker →* MulAut f.ker).range

theorem stable_inner {p : ℕ} [Fact p.Prime] (hi : innerOver f p)
    (hn : ∀ L : Sylow p f.ker, L.toSubgroup.Normal) : stableOver f p := by
  intro Z t ht hm n ha
  obtain ⟨L,hL⟩ := local_sylow f Z f.ker le_rfl (fun w => by
    rw [show f w = 1 from w.property]; exact Subgroup.one_mem _)
  let d : f.ker →* MulAut f.ker := MulAut.conj
  let M := L.mapSurjective d.rangeRestrict_surjective
  have hM : M.toSubgroup.Normal := (hn L).map _ d.rangeRestrict_surjective
  let k : lifting f Z →* d.range := (MulAut.conjNormal.comp (lifting f Z).subtype).codRestrict
    d.range (fun y => hi Z y.val y.property.1 y.property.2)
  have hP : IsPGroup p k.range :=
    (lifting_p f Z).of_surjective k.rangeRestrict k.rangeRestrict_surjective
  obtain ⟨D,hD⟩ := hP.exists_le_sylow
  let := M.unique_of_normal hM
  rw [Subsingleton.elim D M] at hD
  let a : lifting f Z := ⟨t,ht,hm⟩
  obtain ⟨b,hb,he⟩ := hD (show k a ∈ k.range from ⟨a,rfl⟩)
  have he' : b.val * n⁻¹ * b.val⁻¹ = t * n⁻¹ * t⁻¹ :=
    congrArg (fun z : d.range => (z.val (⟨n⁻¹,f.ker.inv_mem ha⟩ : f.ker)).val) he
  have hb' := (hn L).conj_mem b hb (⟨n,ha⟩ : f.ker)
  rw [hL] at hb hb'
  rw [show n*t*n⁻¹ = (n*b.val*n⁻¹) * b.val⁻¹ * t from by
    calc _ = n*(t*n⁻¹*t⁻¹)*t := by group
         _ = _ := by rw [← he']; group]
  exact Z.toSubgroup.mul_mem (Z.toSubgroup.mul_mem hb' (Z.toSubgroup.inv_mem hb)) ht

theorem nilpotent_inner {p : ℕ} [Fact p.Prime] [Group.IsNilpotent f.ker]
    (hi : innerOver f p) : stableOver f p := stable_inner hi (fun _ => inferInstance)

end StableExtension

/- ## Passage through arbitrary 2-groups -/

section BinaryKernel

variable {G Q I : Type} [Group G] [Group Q] {r p : ℕ}
  {pr : I → ℕ} {f : G →* Q} [Finite G] [Finite I] [∀ i, Fact (pr i).Prime]

theorem binary_step (hf : Function.Surjective f) (h : elemSection 2 f.ker)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) (top : OpenJoint pr Q) :
    OpenJoint pr G := by
  obtain ⟨ho,A,ha,hj⟩ := top
  have : Group.IsNilpotent f.ker := (element_group h).isNilpotent
  exact ⟨commute_solvable_kernel hi hn ho G f hf,_,hereditary_pass f False ha,
    joint_lift f hf ha hj False False.elim control_solvable
      (tested_of_full f False (full_binary hf h hi ho))⟩

theorem binary_pass (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (top : OpenJoint pr Q)
    (H : Type) [Group H] [Finite H] (d : H →* Q)
    (hd : Function.Surjective d) (hs : IsPGroup 2 d.ker) : OpenJoint pr H := by
  by_cases hb : d.ker = ⊥
  · have : Group.IsNilpotent d.ker := hs.isNilpotent
    have hc : d.ker ≤ center H := hb.le.trans bot_le
    exact stable_step hd (fun _ => stable_central hc) hi hn top
  obtain ⟨N,hle,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Subgroup H => M.Normal ∧ M ≠ ⊥) d.ker ⟨inferInstance,hb⟩
  have : N.Normal := hm.1.1
  let e := QuotientGroup.lift N d hle
  have hp : IsPGroup 2 e.ker := by
    rw [show e.ker = _ from QuotientGroup.ker_lift N d hle]
    exact hs.map _
  have hcard : Nat.card (H ⧸ N) < Nat.card H := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hm.1.2)
  refine binary_step (QuotientGroup.mk'_surjective N) ?_ hi hn
    (binary_pass hi hn top (H ⧸ N) e (QuotientGroup.lift_surjective_of_surjective N d hd hle) hp)
  rw [QuotientGroup.ker_mk']
  exact prime_chief (hs.to_le hle) hm
termination_by Nat.card H

end BinaryKernel

/- ## Additional solvable starting groups -/

section MoreTop

variable {G I : Type} [Group G] [Finite G] {pr : I → ℕ} [Finite I]
  [∀ i, Fact (pr i).Prime]

def coreQuotients (G : Type) [Group G] : Prop :=
  ∀ (K : Type) [Group K] (g : G →* K), Function.Surjective g →
    ∀ p : ℕ, p.Prime → IsPGroup p (active p K)

theorem abelian_cores (h : ∀ p : ℕ, p.Prime → abelianSylows p G) : coreQuotients G := by
  intro K _ g hg p hp
  have : Finite K := Finite.of_surjective _ hg
  have : Fact p.Prime := ⟨hp⟩
  exact active_core (abelian_image hg (h p hp))

theorem core_top [Group.IsSolvable G] (h : coreQuotients G)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) : OpenJoint pr G := by
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  have ht : all_cores G (prependTwo pr) := fun K _ g hg i => h K g hg _ Fact.out
  have hx := exact_cores (prepend_injective hi hn) ht
  exact joint_of_guide (odd_comm_solvable hi hn G) (guide_exact hx)

theorem odd_top [Group.IsSolvable G] (h : ¬2 ∣ Nat.card G)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) : OpenJoint pr G := by
  apply joint_of_guide (odd_comm_solvable hi hn G)
  apply guide_exact
  intro P R t
  obtain ⟨x,hx⟩ := exact_odd_solvable hi hn G (fun i => P (some i)) (fun i => R (some i))
    (fun i => t (some i))
  refine ⟨x,fun i => ?_⟩
  cases i with
  | some i => exact hx i
  | none =>
    have hz : (P none).toSubgroup = ⊥ := sylow_absent (p:=2) h _
    simp [hit,hz]

omit [Finite I] [∀ i, Fact (pr i).Prime] in
/-- Exact targets up to the action of the left Sylow in the odd components. -/
theorem joint_prescribed (h : OpenJoint pr G) (P R : Sylow 2 G)
    (X Y : (i : I) → Sylow (pr i) G) (t : I → G) :
    ∃ x : G, Minimal (· ∈ Set.range (hit P R)) (hit P R x) ∧ OddTargets pr X Y t x := by
  obtain ⟨_,A,ha,hj⟩ := h
  obtain ⟨x,ho,hx,hc,_⟩ := joint_one hj P R X Y t
  refine ⟨x,⟨⟨x,rfl⟩,?_⟩,ho⟩
  rintro _ ⟨y,rfl⟩ hy
  exact (Subgroup.eq_of_le_of_card_ge hy (hc y (under_hereditary ha hy hx))).ge

end MoreTop

/- ## Solvable and alternating layers with exact prescriptions at the odd primes -/

section SharpFive

open SylowPower

variable {G Q I ι : Type} [Group G] [Group Q] {f : G →* Q} {pr : ι → ℕ}
  [hG : Finite G] [Finite I] [∀ i, Fact (pr i).Prime]

theorem exact_at_five (hf : Function.Surjective f) (iso : (I → AltFive) ≃* f.ker)
    (hi : Function.Injective pr) (hn : ∀ j, pr j ≠ 2)
    (hc : OddComm pr Q) : exactStep f pr := by
  classical
  intro X Y x hm b
  let P : Sylow 2 G := default
  obtain ⟨a,ha,ha'⟩ := avoid_of_clear (clear_with_solvable f iso) P
  obtain ⟨_,e,w,h,hw⟩ :=
    normalized_coordinates (MonoidHom.id G) f.ker iso _ P.isPGroup
  have hh := four_contained h P _ (Subgroup.map_id _) hw
  obtain ⟨v,hv⟩ := e.surjective ⟨a,ha⟩
  have hreg : ∀ i, freeCell baseSylow (v i) := by
    apply kernel_regular e P hh v ⊤
    rw [Subgroup.comap_top,inf_top_eq,show productMap e v = a from congrArg Subtype.val hv]
    exact ha'
  choose k hk using fun j => aligned_word f (X j) (Y j) x e
  obtain ⟨t,-,ht⟩ := regular_coordinates h hi hn (regular_palette hi hn) hc X k v hreg
  refine ⟨e t,fun j => ?_⟩
  obtain ⟨r,hr⟩ := e.surjective (b j)
  change hit (X j) (Y j) (productMap e t * x) ≤ hit (X j) (Y j) ((b j).val * x)
  rw [← hr]
  change hit (X j) (Y j) (productMap e t * x) ≤ hit (X j) (Y j) (productMap e r * x)
  rw [hk j,hk j]
  intro g hg
  have hu := shadow_active hf (X j) (Y j) x (hm j) hg.2
  have hc' := ht j g hg.1 hu (r * k j)
  refine ⟨⟨hg.1.1,g,hg.1.1,?_⟩,hg.2⟩
  change productMap e (r*k j) * g * (productMap e (r*k j))⁻¹ = g
  exact mul_inv_eq_iff_eq_mul.mpr hc'.symm.eq

theorem sharp_five (hf : Function.Surjective f) (e : (I → AltFive) ≃* f.ker)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) (h : oddSharp pr Q) :
    oddSharp pr G :=
  ⟨five_commutation hf e hn h.1,exact_lift hf h.2 (exact_at_five hf e hi hn h.1)⟩

inductive OddSeries : ∀ (H : Type) [Group H], Prop
  | top {H : Type} [Group H] [Group.IsSolvable H] : OddSeries H
  | lift {H K : Type} [Group H] [Group K] (d : H →* K) (hd : Function.Surjective d)
      [Group.IsSolvable d.ker] (h : OddSeries K) : OddSeries H
  | layer {H K J : Type} [Group H] [Group K] [Finite J]
      (d : H →* K) (hd : Function.Surjective d)
      (e : (J → AltFive) ≃* d.ker) (h : OddSeries K) : OddSeries H

variable [Finite ι]

theorem exact_tower (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (h : OddSeries G) : oddSharp pr G := by
  revert hG
  induction h <;> intro hg
  case top => exact ⟨odd_comm_solvable hi hn _,exact_odd_solvable hi hn _⟩
  case lift d hd _ _ ih =>
    exact sharp_solvable hi hn (@ih (Finite.of_surjective d hd)) _ d hd
  case layer d hd e _ ih =>
    exact sharp_five hd e hi hn (@ih (Finite.of_surjective d hd))

end SharpFive

/- ## Unbounded soluble and alternating layers -/

section TowerCases

open SylowPower

variable {G Q I ι : Type} [Group G] [Group Q] {f : G →* Q} {pr : ι → ℕ}

/-- Any number of steps is allowed, with unrestricted actions on the
alternating layers. At the stable steps the odd lifts are invariant. -/
inductive FiveSeries : ∀ (H : Type) [Group H], Prop
  | one {H : Type} [Group H] (h : oneOddDivisor H) : FiveSeries H
  | nil {H : Type} [Group H] [Group.IsNilpotent H] : FiveSeries H
  | coprime {H : Type} [Group H] [Group.IsSolvable H] (h : countsCoprime H) : FiveSeries H
  | odd {H : Type} [Group H] [Group.IsSolvable H] (h : ¬2 ∣ Nat.card H) : FiveSeries H
  | cores {H : Type} [Group H] [Group.IsSolvable H] (h : coreQuotients H) : FiveSeries H
  | binary {H K : Type} [Group H] [Group K]
      (d : H →* K) (hd : Function.Surjective d) (hs : IsPGroup 2 d.ker) (h : FiveSeries K) :
      FiveSeries H
  | layer {H K I : Type} [Group H] [Group K] [Finite I]
      (d : H →* K) (hd : Function.Surjective d)
      (e : (I → AltFive) ≃* d.ker) (h : FiveSeries K) : FiveSeries H
  | stable {H K : Type} [Group H] [Group K]
      (d : H →* K) (hd : Function.Surjective d) [Group.IsSolvable d.ker]
      (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → stableOver d p) (h : FiveSeries K) : FiveSeries H

variable [hG : Finite G] [Finite ι] [∀ i, Fact (pr i).Prime]

theorem tower_joint (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (h : FiveSeries G) : OpenJoint pr G := by
  revert hG
  induction h <;> intro hG
  case one ht => exact one_top ht hi hn
  case nil => exact nilpotent_top hi hn
  case coprime ht => exact solvable_top ht hi hn
  case odd ht => exact odd_top ht hi hn
  case cores ht => exact core_top ht hi hn
  case binary d hd hs _ ih =>
    exact binary_pass hi hn (@ih (Finite.of_surjective d hd)) _ d hd hs
  case layer d hd e _ ih =>
    exact five_step hd e hi hn (@ih (Finite.of_surjective d hd))
  case stable d hd _ hs _ ih =>
    exact stable_step hd (fun i => hs (pr i) Fact.out (hn i)) hi hn
      (@ih (Finite.of_surjective d hd))

theorem tower_translated (h : FiveSeries G) (hi : Function.Injective pr)
    (hn : ∀ i, pr i ≠ 2) (P R : Sylow 2 G) (X Y : (i : ι) → Sylow (pr i) G) :
    ∃ x : G, Minimal (· ∈ Set.range (hit P R)) (hit P R x) ∧
      ∀ i, Minimal (· ∈ Set.range (hit (X i) (Y i))) (hit (X i) (Y i) x) := by
  obtain ⟨_,A,ha,hj⟩ := tower_joint hi hn h
  exact translated_of_joint ha hj P R X Y

theorem tower_diagonal :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G → FiveSeries G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  intro G _ _ _ ht H
  let pr := fun i : OddIndex G => (i.val : ℕ)
  let X : (i : OddIndex G) → Sylow (pr i) G := fun i => H i.val
  let P : Sylow 2 G := if h : 2 ∈ (Nat.card G).primeFactors then H ⟨2,h⟩
    else Sylow.nonempty.some
  have hp (i : OddIndex G) : (pr i).Prime := Nat.prime_of_mem_primeFactors i.val.property
  have hi : Function.Injective pr := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hF : ∀ i, Fact (pr i).Prime := fun i => ⟨hp i⟩
  obtain ⟨x,hx,ho⟩ := tower_translated ht hi (fun i => i.property) P P X X
  refine ⟨x,fun p => ?_⟩
  by_cases he : (p : ℕ) = 2
  · have h2 : 2 ∈ (Nat.card G).primeFactors := he ▸ p.property
    rw [show p = ⟨2,h2⟩ from Subtype.ext he]
    rw [show P = H ⟨2,h2⟩ by simp [P,h2]] at hx
    exact hx
  exact ho ⟨p,he⟩

omit [Finite G] in
theorem series_power [Finite I] (e : G ≃* (I → AltFive)) : FiveSeries G := by
  let d : G →* Unit := 1
  have hd : Function.Surjective d := fun _ => ⟨1,Subsingleton.elim _ _⟩
  have he : d.ker = ⊤ := MonoidHom.ker_one
  refine FiveSeries.layer (I:=I) d hd ?_ FiveSeries.nil
  rw [he]
  exact e.symm.trans Subgroup.topEquiv.symm

def oddTrivial (G : Type) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → active p G = ⊥

theorem odd_trivial_layer [Finite I] (hf : Function.Surjective f)
    (e : (I → AltFive) ≃* f.ker) (ho : oddTrivial Q) : oddTrivial G := by
  intro p hp hn
  have : Fact p.Prime := ⟨hp⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  apply five_center e _ (five_active hn e hx)
  have hm : f x ∈ active p Q := map_active_le f hf ⟨x,hx,rfl⟩
  rwa [ho p hp hn,mem_bot] at hm

theorem odd_trivial_two (h : IsPGroup 2 G) : oddTrivial G := by
  intro p hp hn
  have : Fact p.Prime := ⟨hp⟩
  apply absent_active
  obtain ⟨n,e⟩ := h.exists_card_eq
  rw [e]
  exact hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp Nat.prime_two).mpr hn).pow_right _)

theorem series_nilpotent [Group.IsNilpotent f.ker] (hf : Function.Surjective f)
    (h : FiveSeries Q) (ho : oddTrivial Q) : FiveSeries G := by
  refine FiveSeries.stable f hf (fun p hp hn => ?_) h
  have : Fact p.Prime := ⟨hp⟩
  exact stable_nilpotent (ho p hp hn)

theorem series_inner [Group.IsNilpotent f.ker] (hf : Function.Surjective f)
    (h : FiveSeries Q) (hi : ∀ p : ℕ, p.Prime → p ≠ 2 → innerOver f p) : FiveSeries G := by
  refine FiveSeries.stable f hf (fun p hp hn => ?_) h
  have : Fact p.Prime := ⟨hp⟩
  exact nilpotent_inner (hi p hp hn)

omit [Finite G] in
theorem series_central (hf : Function.Surjective f) (h : FiveSeries Q)
    (hc : f.ker ≤ center G) : FiveSeries G := by
  have : Group.IsSolvable f.ker := Group.isSolvable_of_comm (fun x y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x.val))
  exact FiveSeries.stable f hf (fun _ _ _ => stable_central hc) h

/-- For instance the bottom kernel may be nilpotent, followed by a power
of the alternating group and an arbitrary group of order a power of two. -/
theorem nilpotent_five_two {K : Type} [Group K] [Finite I] [Group.IsNilpotent f.ker]
    (hf : Function.Surjective f) (g : Q →* K) (hg : Function.Surjective g)
    (e : (I → AltFive) ≃* g.ker) (h : IsPGroup 2 K) : FiveSeries G := by
  have : Finite Q := Finite.of_surjective f hf
  have : Finite K := Finite.of_surjective g hg
  have : Group.IsNilpotent K := h.isNilpotent
  exact series_nilpotent hf (FiveSeries.layer g hg e FiveSeries.nil)
    (odd_trivial_layer hg e (odd_trivial_two h))

end TowerCases

end SylowAssembly

#print axioms SylowAssembly.solvable_coordinates
#print axioms SylowAssembly.control_power
#print axioms SylowAssembly.five_normalizer
#print axioms SylowAssembly.control_five
#print axioms SylowAssembly.clear_with_solvable
#print axioms SylowAssembly.five_frame
#print axioms SylowAssembly.five_center
#print axioms SylowAssembly.five_active
#print axioms SylowAssembly.five_commutation
#print axioms SylowAssembly.five_step
#print axioms SylowAssembly.joint_of_guide
#print axioms SylowAssembly.sylow_absent
#print axioms SylowAssembly.absent_count
#print axioms SylowAssembly.absent_active
#print axioms SylowAssembly.one_coprime
#print axioms SylowAssembly.one_commutes
#print axioms SylowAssembly.guide_coprime
#print axioms SylowAssembly.prepend_injective
#print axioms SylowAssembly.prepend_primes
#print axioms SylowAssembly.one_top
#print axioms SylowAssembly.nilpotent_top
#print axioms SylowAssembly.solvable_top
#print axioms SylowAssembly.commute_solvable_kernel
#print axioms SylowAssembly.control_solvable
#print axioms SylowAssembly.stable_full
#print axioms SylowAssembly.stable_step
#print axioms SylowAssembly.stable_central
#print axioms SylowAssembly.stable_unique
#print axioms SylowAssembly.stable_nilpotent
#print axioms SylowAssembly.stable_inner
#print axioms SylowAssembly.nilpotent_inner
#print axioms SylowAssembly.binary_step
#print axioms SylowAssembly.binary_pass
#print axioms SylowAssembly.abelian_cores
#print axioms SylowAssembly.core_top
#print axioms SylowAssembly.odd_top
#print axioms SylowAssembly.joint_prescribed
#print axioms SylowAssembly.exact_at_five
#print axioms SylowAssembly.sharp_five
#print axioms SylowAssembly.exact_tower
#print axioms SylowAssembly.tower_joint
#print axioms SylowAssembly.tower_translated
#print axioms SylowAssembly.tower_diagonal
#print axioms SylowAssembly.series_power
#print axioms SylowAssembly.odd_trivial_layer
#print axioms SylowAssembly.odd_trivial_two
#print axioms SylowAssembly.series_nilpotent
#print axioms SylowAssembly.series_inner
#print axioms SylowAssembly.series_central
#print axioms SylowAssembly.nilpotent_five_two
