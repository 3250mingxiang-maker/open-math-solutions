import SmallImage

/-!
# Rational weights for a normal abelian subgroup

Index the weight spaces by maximal annihilators in the operator
algebra of the subgroup. These retain the field of scalar operators
on each space and give a transitive direct sum.
-/

namespace SylowWeights

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd SylowFailure

/- ## Rational weights from maximal annihilators -/

section Characters

attribute [local instance] SylowOdd.finiteEnd

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]

abbrev generated (χ : Linear (ZMod r) G V) (T : Subgroup G) :=
  operators (χ.comp T.subtype)

omit [T.Normal] in
theorem from_group {t : G} (ht : t ∈ T) : operatorMap χ t ∈ generated χ T :=
  Algebra.subset_adjoin ⟨(⟨t,ht⟩ : T),rfl⟩

omit [T.Normal] in
theorem generated_comm (ha : commInside T) : IsMulCommutative (generated χ T) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
  exact (show Commute x y from Subtype.ext (ha _ x.property _ y.property).eq).map _

def conjugate (χ : Linear (ZMod r) G V) (g : G) :=
  LinearEquiv.conjAlgEquiv (ZMod r) (χ g)

theorem conjugate_apply (g : G) (a : Module.End (ZMod r) V) (v : V) :
    conjugate χ g a v = χ g (a (χ g⁻¹ v)) := by rw [map_inv]; rfl

theorem conjugate_generator (g t : G) :
    conjugate χ g (operatorMap χ t) = operatorMap χ (g*t*g⁻¹) := by
  apply LinearMap.ext
  intro v
  rw [conjugate_apply]
  change χ g (χ t (χ g⁻¹ v)) = χ (g*t*g⁻¹) v
  rw [map_mul,map_mul]
  rfl

theorem generated_invariant (g : G) {a : Module.End (ZMod r) V}
    (ha : a ∈ generated χ T) : conjugate χ g a ∈ generated χ T := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨t,rfl⟩
    change conjugate χ g (operatorMap χ t.val) ∈ generated χ T
    rw [conjugate_generator]
    exact from_group (Subgroup.Normal.conj_mem _ t.property _)
  · intro a
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ _
  · intro a b _ _ h k
    rw [map_add]
    exact add_mem h k
  intro a b _ _ h k
  rw [map_mul]
  exact mul_mem h k

def zeros (χ : Linear (ZMod r) G V) (T : Subgroup G) (v : V) :
    Set (Module.End (ZMod r) V) :=
  {a | a ∈ generated χ T ∧ a v = 0}

def occurs (χ : Linear (ZMod r) G V) (T : Subgroup G)
    (s : Set (Module.End (ZMod r) V)) := ∃ v : V, v ≠ 0 ∧ zeros χ T v = s

abbrev Weight (χ : Linear (ZMod r) G V) (T : Subgroup G) :=
  {s : Set (Module.End (ZMod r) V) // Maximal (occurs χ T) s}

def room (D : Weight χ T) : Submodule (ZMod r) V where
  carrier := {v | ∀ a ∈ D.val, a v = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy a ha => by rw [map_add,hx a ha,hy a ha,add_zero]
  smul_mem' := fun c x hx a ha => by rw [_root_.map_smul,hx a ha,smul_zero]

omit [T.Normal] in
theorem some_weight [Finite V] [Nontrivial V] (χ : Linear (ZMod r) G V) (T : Subgroup G) :
    Nonempty (Weight χ T) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨D,-,hD⟩ := exists_maximal_ge_of_wellFoundedGT (occurs χ T)
    (zeros χ T v) ⟨v,hv,rfl⟩
  exact ⟨D,hD⟩

omit [T.Normal] in
theorem room_bound (D : Weight χ T) : D.val ⊆ ↑(generated χ T) := by
  obtain ⟨v,_,h⟩ := D.property.1
  rw [← h]
  exact fun _ hv => hv.1

omit [T.Normal] in
theorem exact_zeros (D : Weight χ T) {v : V} (hv : v ∈ room D) (hn : v ≠ 0) :
    zeros χ T v = D.val := by
  have hs : D.val ⊆ zeros χ T v := fun _ ha => ⟨room_bound D ha,hv _ ha⟩
  exact le_antisymm (D.property.2 ⟨v,hn,rfl⟩ hs) hs

omit [T.Normal] in
theorem room_nonempty (D : Weight χ T) : ∃ v ∈ room D, v ≠ 0 := by
  obtain ⟨v,hv,he⟩ := D.property.1
  exact ⟨v,fun a ha => (show a ∈ zeros χ T v from he.symm ▸ ha).2,hv⟩

omit [T.Normal] in
theorem room_nontrivial (D : Weight χ T) : Nontrivial (room D) := by
  obtain ⟨v,hv,hn⟩ := room_nonempty D
  exact ⟨⟨⟨v,hv⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩

omit [T.Normal] in
theorem room_stable (ha : commInside T) (D : Weight χ T)
    {a : Module.End (ZMod r) V} (ha' : a ∈ generated χ T) {v : V} (hv : v ∈ room D) :
    a v ∈ room D := by
  intro b hb
  have h := isMulCommutative_iff.mp (generated_comm ha (χ:=χ))
    ⟨b,room_bound D hb⟩ ⟨a,ha'⟩
  exact (show b (a v) = a (b v) from DFunLike.congr_fun (congrArg Subtype.val h) v).trans
    (by rw [hv b hb,map_zero])

theorem conjugate_cancel (g : G) (a : Module.End (ZMod r) V) :
    conjugate χ g (conjugate χ g⁻¹ a) = a := by
  apply LinearMap.ext
  intro x
  rw [conjugate_apply,conjugate_apply,inv_inv,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,
    map_one,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem zeros_move (g : G) (v : V) :
    zeros χ T (χ g v) = (conjugate χ g⁻¹) ⁻¹' zeros χ T v := by
  ext a
  change (a ∈ generated χ T ∧ a (χ g v) = 0) ↔
    conjugate χ g⁻¹ a ∈ generated χ T ∧ conjugate χ g⁻¹ a v = 0
  rw [conjugate_apply,inv_inv]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨generated_invariant _ h,by rw [e,map_zero]⟩
  rintro ⟨h,e⟩
  have h' := generated_invariant g h
  rw [conjugate_cancel] at h'
  exact ⟨h',(χ g⁻¹).injective (e.trans (map_zero _).symm)⟩

theorem shifted_zeros (D : Weight χ T) (g : G) :
    Maximal (occurs χ T) ((conjugate χ g⁻¹) ⁻¹' D.val) := by
  obtain ⟨v,hv,h⟩ := D.property.1
  have h0 {x : V} (hx : x ≠ 0) (t : G) : χ t x ≠ 0 :=
    fun e => hx ((χ t).injective (e.trans (map_zero _).symm))
  refine ⟨⟨χ g v,h0 hv _,by rw [zeros_move,h]⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩ hs a ha
  have hm : D.val ⊆ zeros χ T (χ g⁻¹ w) := by
    rw [zeros_move,inv_inv]
    intro b hb
    apply hs
    change conjugate χ g⁻¹ (conjugate χ g b) ∈ D.val
    rwa [show conjugate χ g⁻¹ (conjugate χ g b) = b by
      simpa only [inv_inv] using conjugate_cancel (χ:=χ) g⁻¹ b]
  apply D.property.2 ⟨_,h0 hw g⁻¹,rfl⟩ hm
  rw [zeros_move,inv_inv]
  change conjugate χ g (conjugate χ g⁻¹ a) ∈ zeros χ T w
  rwa [conjugate_cancel]

def shiftWeight (g : G) (D : Weight χ T) : Weight χ T :=
  ⟨_,shifted_zeros D g⟩

theorem shifted_room (g : G) {D : Weight χ T} {v : V} (hv : v ∈ room D) :
    χ g v ∈ room (shiftWeight g D) := by
  intro a ha
  have h := hv _ (show conjugate χ g⁻¹ a ∈ D.val from ha)
  rw [conjugate_apply,inv_inv] at h
  exact (χ g⁻¹).injective (h.trans (map_zero _).symm)

omit [T.Normal] in
theorem equal_room {D B : Weight χ T} {v : V}
    (hD : v ∈ room D) (hB : v ∈ room B) (hn : v ≠ 0) : D = B :=
  Subtype.ext ((exact_zeros D hD hn).symm.trans (exact_zeros B hB hn))

theorem shift_one (D : Weight χ T) : shiftWeight (1 : G) D = D := by
  obtain ⟨v,hv,hn⟩ := room_nonempty D
  have h := shifted_room 1 hv
  rw [map_one] at h
  exact equal_room h hv hn

theorem shift_mul (g x : G) (D : Weight χ T) :
    shiftWeight (g*x) D = shiftWeight g (shiftWeight x D) := by
  obtain ⟨v,hv,hn⟩ := room_nonempty D
  have h := shifted_room (g*x) hv
  rw [map_mul] at h
  exact equal_room h (shifted_room g (shifted_room x hv))
    (fun e => hn ((χ g * χ x).injective (e.trans (map_zero _).symm)))

instance weightAction : MulAction G (Weight χ T) where
  smul := shiftWeight
  one_smul := shift_one
  mul_smul := shift_mul

end Characters

/- ## Direct sum on the rational weights -/

section WeightSum

attribute [local instance] SylowOdd.finiteEnd

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]

omit [T.Normal] in
theorem distinguish {D B : Weight χ T} (h : D ≠ B) : ∃ a ∈ B.val, a ∉ D.val := by
  by_contra! hs
  exact h (Subtype.ext (le_antisymm (B.property.2 D.property.1 hs) hs))

omit [T.Normal] in
theorem independent (ha : commInside T) {D : Weight χ T} (s : Finset (Weight χ T))
    (hd : D ∉ s) {v : V} (hv : v ∈ room D)
    (w : Weight χ T → V) (hw : ∀ B, w B ∈ room B) (he : v = ∑ B ∈ s, w B) : v = 0 := by
  classical
  induction s using Finset.induction_on generalizing v w with
  | empty => simpa only [Finset.sum_empty] using he
  | @insert B s hb ih =>
    rw [Finset.mem_insert,not_or] at hd
    obtain ⟨a,ha',hne⟩ := distinguish hd.1
    have hb' := room_bound B ha'
    have h : a v = 0 := by
      refine ih hd.2 (room_stable ha D hb' hv) (fun C => a (w C))
        (fun C => room_stable ha C hb' (hw C)) ?_
      rw [he,Finset.sum_insert hb,map_add,hw B _ ha',zero_add,map_sum]
    by_contra hv'
    exact hne ((exact_zeros D hv hv').le ⟨hb',h⟩)

variable [Fintype (Weight χ T)]

omit [T.Normal] in
theorem components_equal (ha : commInside T)
    (u w : Weight χ T → V) (hu : ∀ D, u D ∈ room D) (hw : ∀ D, w D ∈ room D)
    (he : ∑ D, u D = ∑ D, w D) (D : Weight χ T) : u D = w D := by
  classical
  have h : ∑ B, (w B - u B) = 0 := by rw [Finset.sum_sub_distrib,he,sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ D)] at h
  apply sub_eq_zero.mp
  refine independent ha (Finset.univ.erase D) (Finset.notMem_erase _ _) ((room D).sub_mem (hu D)
    (hw D)) (fun B => w B-u B) (fun B => (room B).sub_mem (hw B) (hu B)) ?_
  exact (neg_sub _ _).symm.trans (neg_eq_of_add_eq_zero_right h)

def supported (s : Set (Weight χ T)) : AddSubgroup V where
  carrier := {v | ∃ u : Weight χ T → V, (∀ D, u D ∈ room D) ∧
    (∀ D ∉ s, u D = 0) ∧ (∑ D, u D) = v}
  zero_mem' := ⟨fun _ => 0,fun _ => Submodule.zero_mem _,fun _ _ => rfl,Finset.sum_const_zero⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,hs,rfl⟩ ⟨w,hw,ht,rfl⟩
    exact ⟨fun D => u D+w D,fun D => (room D).add_mem (hu D) (hw D),
      fun D h => by simp only [hs D h,ht D h,add_zero],Finset.sum_add_distrib⟩
  neg_mem' := by
    rintro _ ⟨u,hu,hs,rfl⟩
    exact ⟨fun D => -u D,fun D => (room D).neg_mem (hu D),
      fun D h => by simp only [hs D h,neg_zero],Finset.sum_neg_distrib _⟩

omit [T.Normal] in
theorem supported_single {s : Set (Weight χ T)} {D : Weight χ T}
    (hd : D ∈ s) {v : V} (hv : v ∈ room D) : v ∈ supported s := by
  classical
  refine ⟨fun B => if B = D then v else 0,?_,?_,by simp⟩
  · intro B
    change (if B = D then v else 0) ∈ room B
    split_ifs with h
    · exact h.symm ▸ hv
    exact (room B).zero_mem
  intro B h
  have hn : B ≠ D := fun he => h (he.symm ▸ hd)
  simp only [hn,↓reduceIte]

theorem orbit_spans (hi : irreducibleOn χ) (D : Weight χ T) :
    supported (orbit G D) = ⊤ := by
  obtain ⟨v,hv,hn⟩ := room_nonempty D
  exact orbit_test hi hn fun g => supported_single (s:=orbit G D) (D:=g • D) ⟨g,rfl⟩ (shifted_room g hv)

theorem reach_weight (hi : irreducibleOn χ) (ha : commInside T) (D B : Weight χ T) :
    ∃ g : G, g • D = B := by
  classical
  by_contra h
  obtain ⟨v,hv,hn⟩ := room_nonempty B
  obtain ⟨u,hu,hs,e⟩ := (orbit_spans hi D).ge (AddSubgroup.mem_top v)
  have he : u B = 0 := hs B h
  have hm : v = ∑ C ∈ Finset.univ.erase B, u C := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B),he,zero_add] at e
    exact e.symm
  exact hn (independent ha _ (Finset.notMem_erase _ _) hv u hu hm)

theorem decompose [Finite V] (hi : irreducibleOn χ) (v : V) :
    ∃ u : Weight χ T → V, (∀ D, u D ∈ room D) ∧ ∑ D, u D = v := by
  have : Nontrivial V := hi.1
  obtain ⟨D⟩ := some_weight χ T
  obtain ⟨u,hu,_,he⟩ := (orbit_spans hi D).ge (AddSubgroup.mem_top v)
  exact ⟨u,hu,he⟩

theorem moved_sum (ha : commInside T) (u : Weight χ T → V) (hu : ∀ D, u D ∈ room D)
    {g : G} (hg : χ g (∑ D, u D) = ∑ D, u D) (D : Weight χ T) :
    χ g (u D) = u (g • D) := by
  let v := fun B : Weight χ T => χ g (u (g⁻¹ • B))
  have hv (B) : v B ∈ room B := by
    have h := shifted_room g (hu (g⁻¹ • B))
    change v B ∈ room (g • g⁻¹ • B) at h
    rwa [smul_inv_smul] at h
  have he : ∑ B, v B = ∑ B, u B := by
    rw [← hg,map_sum]
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun B => χ g (u B))
  have h := components_equal ha v u hv hu he (g • D)
  simpa only [v,inv_smul_smul] using h

theorem seen [Finite V] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    {g : G} (h : ∀ D : Weight χ T, ∀ v ∈ room D, χ g v = v) : g = 1 := by
  apply hf
  rw [map_one]
  apply LinearEquiv.ext
  intro v
  obtain ⟨u,hu,rfl⟩ := decompose (T:=T) hi v
  rw [map_sum]
  exact Finset.sum_congr rfl (fun D _ => h _ _ (hu D))

omit [T.Normal] [Fintype (Weight χ T)] in
theorem scalar_detect (D : Weight χ T) {a : G} (ha : a ∈ T) {x : V}
    (hx : x ∈ room D) (hn : x ≠ 0) (he : χ a x = x) :
    ∀ y ∈ room D, χ a y = y := by
  have h : operatorMap χ a - 1 ∈ zeros χ T x := ⟨sub_mem (from_group ha) (one_mem _),
    sub_eq_zero.mpr he⟩
  exact fun _ hy => sub_eq_zero.mp (hy _ ((exact_zeros D hx hn).le h))

theorem free_sum [Finite V] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ha : commInside T) (u : Weight χ T → V) (hu : ∀ D, u D ∈ room D)
    (hn : ∀ D, u D ≠ 0) {g : G} (ht : g ∈ T) (hg : χ g (∑ D, u D) = ∑ D, u D) :
    g = 1 := by
  rw [map_sum] at hg
  refine seen hi hf fun D : Weight χ T => scalar_detect D ht (hu D) (hn D) ?_
  exact components_equal ha (fun B => χ g (u B)) u
    (fun B => room_stable ha B (from_group ht) (hu B)) hu hg D

end WeightSum

/- ## The scalar field on a rational weight -/

section WeightField

attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]

def onWeight (ha : commInside T) (D : Weight χ T) : Linear (ZMod r) T (room D) :=
  motion (χ.comp T.subtype) (room D)
    (fun g _ hv => room_stable ha D (from_group g.property) hv)

abbrev fieldAt (ha : commInside T) (D : Weight χ T) := operators (onWeight ha D)

omit [T.Normal] in
theorem weight_comm (ha : commInside T) (D : Weight χ T) :
    IsMulCommutative (fieldAt ha D) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
  exact (show Commute x y from Subtype.ext (ha _ x.property _ y.property).eq).map _

omit [T.Normal] in
theorem weight_lift (ha : commInside T) (D : Weight χ T) {a : Module.End (ZMod r) (room D)}
    (h : a ∈ fieldAt ha D) :
    ∃ b ∈ generated χ T, ∀ v : room D, (a v).val = b v.val := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ h
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,from_group x.property,fun _ => rfl⟩
  · intro t
    exact ⟨_,(generated χ T).algebraMap_mem t,fun _ => rfl⟩
  · rintro a b _ _ ⟨x,hx,he⟩ ⟨y,hy,he'⟩
    refine ⟨_,(generated χ T).add_mem hx hy,fun v => ?_⟩
    exact congrArg₂ (·+·) (he v) (he' v)
  rintro a b _ _ ⟨x,hx,he⟩ ⟨y,hy,he'⟩
  refine ⟨_,(generated χ T).mul_mem hx hy,fun v => ?_⟩
  exact (he (b v)).trans (congrArg x (he' v))

omit [T.Normal] in
theorem zero_scalar (ha : commInside T) (D : Weight χ T)
    (a : fieldAt ha D) {v : room D} (hv : v ≠ 0) (he : a.val v = 0) : a = 0 := by
  obtain ⟨b,hb,h⟩ := weight_lift ha D a.property
  have hz : b ∈ D.val := (exact_zeros D v.property (fun e => hv (Subtype.ext e))).le
    ⟨hb,(h v).symm.trans (congrArg Subtype.val he)⟩
  exact Subtype.ext (LinearMap.ext fun w => Subtype.ext ((h w).trans (w.property b hz)))

omit [T.Normal] in
theorem field_at [Finite V] (ha : commInside T) (D : Weight χ T) : IsField (fieldAt ha D) := by
  have hne : (0 : fieldAt ha D) ≠ 1 := by
    obtain ⟨v,hv,hn⟩ := room_nonempty D
    intro e
    have h := DFunLike.congr_fun (congrArg Subtype.val e) (⟨v,hv⟩ : room D)
    exact hn (congrArg Subtype.val h.symm)
  refine ⟨⟨0,1,hne⟩,isMulCommutative_iff.mp (weight_comm ha D),?_⟩
  intro a h
  have hi : Function.Injective a.val := by
    intro x y he
    by_contra h'
    exact h (zero_scalar ha D a (sub_ne_zero.mpr h') (by rw [map_sub,he,sub_self]))
  have hm : Function.Injective (fun t : fieldAt ha D => a*t) :=
    fun _ _ e => Subtype.ext (LinearMap.ext fun v =>
      hi (DFunLike.congr_fun (congrArg Subtype.val e) v))
  exact Finite.surjective_of_injective hm 1

omit [T.Normal] in
theorem free_on_weight (ha : commInside T) (D : Weight χ T) (a : (onWeight ha D).range)
    (v : room D) (hv : v ≠ 0) (he : a.val v = v) : a = 1 := by
  obtain ⟨_,b,rfl⟩ := a
  have h := scalar_detect D b.property v.property (fun e => hv (Subtype.ext e))
    (congrArg Subtype.val he)
  exact Subtype.ext (LinearEquiv.ext fun w => Subtype.ext (h _ w.property))

omit [T.Normal] in
theorem weight_odd [Finite G] (ho : ¬2 ∣ Nat.card T) (ha : commInside T) (D : Weight χ T) :
    ¬2 ∣ Nat.card (onWeight ha D).range :=
  fun h => ho (h.trans (Subgroup.card_dvd_of_surjective
    (onWeight ha D).rangeRestrict_surjective))

def shiftBetween {D B : Weight χ T} {g : G} (hg : g • D = B) :
    room D ≃ₗ[ZMod r] room B where
  toFun x := ⟨χ g x.val,by
    have h : χ g x.val ∈ room (g • D) := shifted_room g x.property
    rwa [hg] at h⟩
  invFun x := ⟨χ g⁻¹ x.val,by
    have h : χ g⁻¹ x.val ∈ room (g⁻¹ • B) := shifted_room g⁻¹ x.property
    rwa [show g⁻¹ • B = D from inv_smul_eq_iff.mpr hg.symm] at h⟩
  left_inv x := Subtype.ext (show χ g⁻¹ (χ g x.val) = x.val by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl)
  right_inv x := Subtype.ext (show χ g (χ g⁻¹ x.val) = x.val by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]; rfl)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (_root_.map_smul _ _ _)

theorem shift_operator (ha : commInside T) {D B : Weight χ T} {g : G} (hg : g • D = B)
    (x : T) :
    LinearEquiv.conjAlgEquiv (ZMod r) (shiftBetween hg) (operatorMap (onWeight ha D) x) =
      operatorMap (onWeight ha B) (MulAut.conjNormal g x) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change χ g (χ x.val (χ g⁻¹ v.val)) = χ (g*x.val*g⁻¹) v.val
  rw [map_mul,map_mul]
  rfl

theorem shift_algebra (ha : commInside T) {D B : Weight χ T} {g : G} (hg : g • D = B)
    {a : Module.End (ZMod r) (room D)} (h : a ∈ fieldAt ha D) :
    LinearEquiv.conjAlgEquiv (ZMod r) (shiftBetween hg) a ∈ fieldAt ha B := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ h
  · rintro _ ⟨x,rfl⟩
    rw [shift_operator]
    exact Algebra.subset_adjoin ⟨_,rfl⟩
  · intro t
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ _
  · intro x y _ _ h k
    rw [map_add]
    exact add_mem h k
  intro x y _ _ h k
  rw [map_mul]
  exact mul_mem h k

theorem weight_sizes [Finite V] (ha : commInside T) {D B : Weight χ T} {g : G}
    (hg : g • D = B) :
    Nat.card (room D) = Nat.card (room B) ∧
    Nat.card (fieldAt ha D) ≤ Nat.card (fieldAt ha B) ∧
    Nat.card (onWeight ha D).range ≤ Nat.card (onWeight ha B).range := by
  refine ⟨Nat.card_congr (shiftBetween hg).toEquiv,?_,?_⟩
  · let E := LinearEquiv.conjAlgEquiv (ZMod r) (shiftBetween hg)
    let f : fieldAt ha D → fieldAt ha B := fun x => ⟨E x.val,shift_algebra ha hg x.property⟩
    exact Nat.card_le_card_of_injective f
      (fun _ _ e => Subtype.ext (E.injective (congrArg Subtype.val e)))
  let e := shiftBetween hg
  let f (x : room D ≃ₗ[ZMod r] room D) := (e.symm.trans x).trans e
  have h : ∀ x ∈ (onWeight ha D).range, f x ∈ (onWeight ha B).range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨MulAut.conjNormal g x,?_⟩
    exact LinearEquiv.ext fun v => DFunLike.congr_fun (shift_operator ha hg x).symm v
  let s : (onWeight ha D).range → (onWeight ha B).range := fun x => ⟨f x.val,h _ x.property⟩
  apply Nat.card_le_card_of_injective s
  intro x y hxy
  have eq : f x.val = f y.val := congrArg Subtype.val hxy
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have h1 : e (x.val (e.symm (e v))) = e (y.val (e.symm (e v))) :=
    DFunLike.congr_fun eq (e v)
  rw [e.symm_apply_apply] at h1
  exact e.injective h1

theorem same_sizes [Finite V] (hi : irreducibleOn χ) (ha : commInside T) (D B : Weight χ T) :
    Nat.card (room D) = Nat.card (room B) ∧
    Nat.card (fieldAt ha D) = Nat.card (fieldAt ha B) ∧
    Nat.card (onWeight ha D).range = Nat.card (onWeight ha B).range := by
  let := Fintype.ofFinite (Weight χ T)
  obtain ⟨g,hg⟩ := reach_weight hi ha D B
  have h := weight_sizes ha hg
  have h' := weight_sizes ha (inv_smul_eq_iff.mpr hg.symm)
  exact ⟨h.1,le_antisymm h.2.1 h'.2.1,le_antisymm h.2.2 h'.2.2⟩

omit [T.Normal] in
theorem prime_weight [Finite G] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (ha : commInside T) (D : Weight χ T) {p : ℕ} [Fact p.Prime]
    (hn : active p G ≠ ⊥) (ht : active p G ≤ T) : p ∣ Nat.card (onWeight ha D).range := by
  let π := (onWeight ha D).comp (Subgroup.inclusion ht)
  have hp := abelian_active (p:=p) (G:=G) fun _ h _ h' => ha _ (ht h) _ (ht h')
  have hs : π.range ≤ (onWeight ha D).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨Subgroup.inclusion ht g,rfl⟩
  by_contra h
  have he := (hp.of_surjective _ π.rangeRestrict_surjective).card_eq_or_dvd.resolve_right
    (fun hd => h (hd.trans (Subgroup.card_dvd_of_le hs)))
  have hk := Subgroup.card_eq_one.mp he
  obtain ⟨v,hv,hv'⟩ := room_nonempty D
  apply hn
  apply fixed_normal hi hf _ (Ne.symm hv')
  intro g
  have hg : π g = 1 := Subgroup.mem_bot.mp (hk.le ⟨_,rfl⟩)
  exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨v,hv⟩ : room D))

end WeightField

end SylowWeights

#print axioms SylowWeights.from_group
#print axioms SylowWeights.generated_comm
#print axioms SylowWeights.conjugate_apply
#print axioms SylowWeights.conjugate_generator
#print axioms SylowWeights.generated_invariant
#print axioms SylowWeights.some_weight
#print axioms SylowWeights.room_bound
#print axioms SylowWeights.exact_zeros
#print axioms SylowWeights.room_nonempty
#print axioms SylowWeights.room_nontrivial
#print axioms SylowWeights.room_stable
#print axioms SylowWeights.conjugate_cancel
#print axioms SylowWeights.zeros_move
#print axioms SylowWeights.shifted_zeros
#print axioms SylowWeights.shifted_room
#print axioms SylowWeights.equal_room
#print axioms SylowWeights.shift_one
#print axioms SylowWeights.shift_mul
#print axioms SylowWeights.distinguish
#print axioms SylowWeights.independent
#print axioms SylowWeights.components_equal
#print axioms SylowWeights.supported_single
#print axioms SylowWeights.orbit_spans
#print axioms SylowWeights.reach_weight
#print axioms SylowWeights.decompose
#print axioms SylowWeights.moved_sum
#print axioms SylowWeights.seen
#print axioms SylowWeights.scalar_detect
#print axioms SylowWeights.free_sum
#print axioms SylowWeights.weight_comm
#print axioms SylowWeights.weight_lift
#print axioms SylowWeights.zero_scalar
#print axioms SylowWeights.field_at
#print axioms SylowWeights.free_on_weight
#print axioms SylowWeights.weight_odd
#print axioms SylowWeights.shift_operator
#print axioms SylowWeights.shift_algebra
#print axioms SylowWeights.weight_sizes
#print axioms SylowWeights.same_sizes
#print axioms SylowWeights.prime_weight
