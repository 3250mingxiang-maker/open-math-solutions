import FiveTower

/-!
# Faithful irreducible images in the solvable step

The remaining solvable input is a mixed linear selection property, stated
solely inside a faithful irreducible image and only when two minima interact.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## The faithful irreducible image of a solvable minimal normal subgroup -/

section ImageModel

variable {G Q K : Type} [Group G] [Group Q] [Group K] {f : G →* Q}
  {p r : ℕ} {N : Subgroup G} [Fact r.Prime]

/-- A prime-field action with no nonzero proper invariant additive subgroup. -/
def irreducibleOn {V : Type} [AddCommGroup V] [Module (ZMod r) V]
    (χ : K →* V ≃ₗ[ZMod r] V) : Prop :=
  Nontrivial V ∧ ∀ U : AddSubgroup V, (∀ k v, v ∈ U → χ k v ∈ U) → U = ⊥ ∨ U = ⊤

omit [Fact r.Prime] in
theorem module_zero (F : KernelModule G r N) : (F.e 0).val = 1 := by
  have he := F.sub 0 0
  rwa [sub_self,mul_inv_cancel] at he

omit [Fact r.Prime] in
theorem kernel_additive (F : KernelModule G r N) :
    ∃ e : Multiplicative F.V ≃* N, ∀ v, e (Multiplicative.ofAdd v) = F.e v := by
  let e : Multiplicative F.V ≃* N := {
    toEquiv := Multiplicative.toAdd.trans F.e
    map_mul' := fun a b => Subtype.ext <| by
      have h := F.sub (a.toAdd + b.toAdd) b.toAdd
      rw [add_sub_cancel_right] at h
      exact mul_inv_eq_iff_eq_mul.mp h.symm }
  exact ⟨e,fun _ => rfl⟩

theorem kernel_simple (F : KernelModule G r N) (hn : chief N) :
    irreducibleOn F.ρ := by
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hn.1.2
  refine ⟨F.e.surjective.nontrivial,?_⟩
  intro U hu
  obtain ⟨e,he⟩ := kernel_additive F
  let L : Subgroup G := {
    carrier := {g | ∃ v ∈ U, (F.e v).val = g}
    one_mem' := ⟨0,U.zero_mem,module_zero F⟩
    mul_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      refine ⟨x+y,U.add_mem hx hy,?_⟩
      rw [← he,← he,← he,ofAdd_add,map_mul]
      rfl
    inv_mem' := by
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨-x,U.neg_mem hx,?_⟩
      rw [← he,← he,ofAdd_neg,map_inv]
      rfl }
  have hl : L ≤ N := by rintro _ ⟨x,_,rfl⟩; exact (F.e x).property
  have hL : L.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨F.ρ g x,hu g x hx,F.action g x⟩
  by_cases hb : L = ⊥
  · left
    apply le_bot_iff.mp
    intro v hv
    apply AddSubgroup.mem_bot.mpr
    apply F.e.injective
    apply Subtype.ext
    rw [module_zero]
    exact Subgroup.mem_bot.mp (hb.le ⟨v,hv,rfl⟩)
  right
  apply top_le_iff.mp
  intro v _
  obtain ⟨u,hu,he⟩ := hn.2 ⟨hL,hb⟩ hl (F.e v).property
  exact F.e.injective (Subtype.ext he) ▸ hu

theorem kernel_image (F : KernelModule G r f.ker) (h : elemSection r f.ker)
    (hn : chief f.ker) (hf : Function.Surjective f) :
    ∃ π : Q →* F.ρ.range, Function.Surjective π ∧
      (∀ x, (π (f x)).val = F.ρ x) ∧ irreducibleOn F.ρ.range.subtype := by
  let d := F.ρ.rangeRestrict
  have hd : f.ker ≤ d.ker := fun x hx => Subtype.ext (module_inner F h x hx)
  let a := (QuotientGroup.quotientKerEquivOfSurjective f hf)
  let π := (QuotientGroup.lift f.ker d hd).comp a.symm.toMonoidHom
  have hm (x : G) : π (f x) = d x := by
    change QuotientGroup.lift f.ker d hd (a.symm (f x)) = d x
    rw [show a.symm (f x) = QuotientGroup.mk' f.ker x from a.symm_apply_eq.mpr rfl]
    rfl
  obtain ⟨hne,hs⟩ := kernel_simple F hn
  refine ⟨π,?_,fun x => congrArg Subtype.val (hm x),hne,fun U hU =>
    hs U (fun x => hU (d x))⟩
  intro y
  obtain ⟨x,rfl⟩ := F.ρ.rangeRestrict_surjective y
  exact ⟨f x,hm x⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod r) V] [Finite V]
  {χ : K →* V ≃ₗ[ZMod r] V}

omit [Finite V] in
theorem fixed_normal (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (D : Subgroup K) [D.Normal] {v : V} (hv' : 0 ≠ v)
    (hv : ∀ d : D, χ d.val v = v) : D = ⊥ := by
  let T : AddSubgroup V := {
    carrier := {x | ∀ d ∈ D, χ d x = x}
    zero_mem' := fun d _ => map_zero (χ d)
    add_mem' := fun {a b} ha hb d h => by
      rw [map_add,ha d h,hb d h]
    neg_mem' := fun {a} ha d h => by
      rw [map_neg,ha d h] }
  have hT : T ≠ ⊥ := by
    intro he
    have hvT : v ∈ T := fun d h => hv (⟨d,h⟩ : D)
    exact hv' (AddSubgroup.mem_bot.mp (he.le hvT)).symm
  have hs : T = ⊤ := by
    refine (hi.2 T ?_).resolve_left hT
    intro g u hu d h
    have ht := hu (g⁻¹*d*(g⁻¹)⁻¹) (Subgroup.Normal.conj_mem d h g⁻¹)
    change (χ d * χ g) u = χ g u
    rw [← map_mul,show d*g = g*(g⁻¹*d*(g⁻¹)⁻¹) by group,map_mul]
    exact congrArg (χ g) ht
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro d h
  apply hf
  rw [map_one]
  apply LinearEquiv.ext
  intro x
  have hx : x ∈ T := hs.ge (AddSubgroup.mem_top _)
  exact hx d h

theorem no_normal_char (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (D : Subgroup K) [D.Normal] (hd : IsPGroup r D) : D = ⊥ := by
  have : Nontrivial V := hi.1
  have hcard : r ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod r) (V:=V),Nat.card_eq_fintype_card,ZMod.card]
    exact dvd_pow_self _ (Module.finrank_pos (R:=ZMod r) (M:=V)).ne'
  let := MulAction.compHom V (χ.comp D.subtype)
  have h0 : (0 : V) ∈ fixedPoints D V := fun g => map_zero (χ g.val)
  obtain ⟨v,hv,hv'⟩ := hd.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hcard h0
  exact fixed_normal hi hf D hv' hv

theorem normal_divisor [Fact p.Prime] (hi : irreducibleOn χ) (hf : Function.Injective χ)
    (D : Subgroup K) [D.Normal] (hd : IsPGroup p D) (h : D ≠ ⊥) :
    p ∣ Nat.card V - 1 := by
  let := MulAction.compHom V (χ.comp D.subtype)
  have h0 : (0 : V) ∈ fixedPoints D V := fun g => map_zero (χ g.val)
  have he : Nat.card (fixedPoints D V) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0,h0⟩,fun x => Subtype.ext (Eq.symm ?_)⟩
    exact by_contra fun hn => h (fixed_normal hi hf D hn x.property)
  apply (Nat.modEq_iff_dvd' (Nat.card_pos (α:=V))).mp
  have ht := hd.card_modEq_card_fixedPoints V
  rw [he] at ht
  exact ht.symm

end ImageModel

/- ## A mixed test in the image only -/

section MixedImage

variable {G Q K I V : Type} [Group G] [Group Q] [Group K] {f : G →* Q}
  {p r : ℕ} [Fact r.Prime] [AddCommGroup V] [Module (ZMod r) V]
  (χ : K →* V ≃ₗ[ZMod r] V) (pr : I → ℕ)

def subminimum (p : ℕ) (D : Subgroup K) : Prop :=
  ∃ (P R : Sylow p K) (M : Subgroup K),
    Minimal (· ∈ Set.range (hit P R)) M ∧ D ≤ M

/-- A fixed subgroup of the linear image is either required to act freely
at the translated vector or allowed a multiplier in that subgroup. -/
def selectionAt (reg : I → Prop) (D : I → Subgroup K) : Prop :=
  ∀ (t u : I → V), ∃ v : V, ∀ i, pr i ≠ r →
    (reg i → ∀ g ∈ D i, χ g (v + t i) = v + t i → g = 1) ∧
    (¬reg i → ∃ k ∈ D i, ∀ g ∈ D i, χ g (v + t i) = v + t i →
      χ g (χ k (u i)) = χ k (u i))

/-- The favorable intersections are chosen before any translations or
retained subgroups are known. The other inputs may be arbitrary subgroups
of minimal intersections. -/
def imageTest (reg : I → Prop) : Prop :=
  ∀ P R : (i : I) → Sylow (pr i) K, ∃ y : I → K,
    ∀ (h : I → K) (D : I → Subgroup K),
      (∀ i, reg i → D i = conjSub (h i) (hit (P i) (R i) (y i))) →
      (∀ i, ¬ reg i → subminimum (pr i) (D i)) → selectionAt χ pr reg D

def flexible : Prop := ∃ reg, imageTest χ pr reg

variable {χ pr}

theorem subminimum_p {D : Subgroup K} (h : subminimum p D) : IsPGroup p D := by
  obtain ⟨P,R,M,hm,hl⟩ := h
  obtain ⟨x,rfl⟩ := hm.1
  exact P.isPGroup.to_le (hl.trans inf_le_left)

theorem subminimum_active {D : Subgroup K} (h : subminimum p D) : D ≤ active p K := by
  obtain ⟨P,R,M,hm,hl⟩ := h
  exact hl.trans (minimal_le_active P R hm)

variable [Finite G] [Fact p.Prime]

theorem project_subminimum {π : Q →* K} (hf : Function.Surjective f)
    (hπ : Function.Surjective π) (P R : Sylow p G) (x : G)
    (h : Minimal (· ∈ Set.range (shadow f P R)) (shadow f P R x)) :
    subminimum p ((overPoint f P R x).map (π.comp f)) := by
  have : Finite Q := Finite.of_surjective _ hf
  let X := P.mapSurjective hf
  let Y := R.mapSurjective hf
  have hm : Minimal (· ∈ Set.range (hit X Y)) (hit X Y (f x)) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨q,rfl⟩ hq
    obtain ⟨u,rfl⟩ := hf q
    unfold X Y at hq ⊢
    rw [← shadow_eq_hit,← shadow_eq_hit] at hq ⊢
    exact h.2 ⟨u,rfl⟩ hq
  obtain ⟨M,hM,hl,-⟩ := project_minimal π hπ X Y hm
  refine ⟨_,_,M,hM,le_trans ?_ hl⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨f z,?_,rfl⟩
  unfold X Y
  rw [← shadow_eq_hit]
  exact hz.2

variable [Finite V] [Finite K] [Finite I] [∀ i, Fact (pr i).Prime]

theorem flexible_of_commuting (hi : Function.Injective pr)
    (hc : ∀ i j, i ≠ j → pr i ≠ r → pr j ≠ r →
      ∀ X Y : Subgroup K, subminimum (pr i) X → subminimum (pr j) Y →
        ∀ x ∈ X, ∀ y ∈ Y, Commute x y) :
    flexible χ pr := by
  refine ⟨fun _ => False,fun P R => ⟨fun _ => 1,?_⟩⟩
  intro h D _ hm t u
  let L := {i : I // pr i ≠ r}
  have : ∀ i : L, Fact (pr i.val).Prime := fun i => inferInstanceAs (Fact (pr i.val).Prime)
  let A (i : L) := χ.comp (D i.val).subtype
  have hp (i : L) := subminimum_p (hm i.val id)
  have ha : Pairwise fun i j => ∀ a b, Commute (A i a) (A j b) := by
    intro i j hij a b
    exact (hc i.val j.val (Subtype.val_injective.ne hij) i.property j.property
      _ _ (hm _ id) (hm _ id) a.val a.property b.val b.property).map χ
  obtain ⟨v,hv⟩ := SylowLinear.linear_selection (pr:=fun i : L => pr i.val)
    A (hi.comp Subtype.val_injective) hp (fun i => i.property) ha (fun i => u i.val)
      (fun i => t i.val)
  refine ⟨v,fun i hn => ⟨False.elim,fun _ => ⟨1,one_mem _,?_⟩⟩⟩
  intro g hg hs
  rw [map_one]
  exact hv ⟨i,hn⟩ (⟨g,hg⟩ : D i) hs

end MixedImage

/- ## Translating the chosen vector back into the Sylow intersection -/

section MovedHit

variable {G Q K I : Type} [Group G] [Group Q] [Group K] {f : G →* Q} {π : Q →* K}
  {r p : ℕ} [Fact r.Prime] (F : KernelModule G r f.ker)
  (χ : K →* F.V ≃ₗ[ZMod r] F.V)

omit [Fact r.Prime] in
theorem shift_back (c s : G) (u : F.V)
    (h : F.ρ s (F.ρ c u) = F.ρ c u) : F.ρ (c⁻¹*s*c) u = u := by
  apply (F.ρ c).injective
  change (F.ρ c * F.ρ (c⁻¹*s*c)) u = _
  rw [← map_mul,show c * (c⁻¹*s*c) = s*c by group,map_mul]
  exact h

def shiftFormula (P R : Sylow p G) (x : G) (t : F.V) :=
  ∀ v : F.V, ∀ z, z ∈ hit P R ((F.e v).val * x) ↔
    z ∈ overPoint f P R x ∧ F.ρ z (v + t) = v + t

theorem keep_at (hπ : ∀ z, χ (π (f z)) = F.ρ z)
    (P R : Sylow p G) (x : G) (v : F.V) (a : f.ker) (t : F.V)
    (hs : shiftFormula F P R x t)
    (h : ∃ k ∈ (overPoint f P R x).map (π.comp f),
      ∀ g ∈ (overPoint f P R x).map (π.comp f), χ g (v+t) = v+t →
      χ g (χ k (F.e.symm a + t)) = χ k (F.e.symm a + t)) :
    ∃ c ∈ P.toSubgroup, hit P R ((F.e v).val*x) ≤ hit P R (c*(a.val*x)) := by
  obtain ⟨_,⟨c,hc,rfl⟩,ht⟩ := h
  refine ⟨c,hc.1,?_⟩
  intro z hz
  obtain ⟨hl,hv⟩ := (hs v z).mp hz
  have hs' := ht _ ⟨z,hl,rfl⟩ (by rw [MonoidHom.comp_apply,hπ]; exact hv)
  simp only [MonoidHom.comp_apply,hπ] at hs'
  rw [hit_mul_iff _ _ hc.1]
  refine ⟨c⁻¹*z*c,?_,by group⟩
  have ht' := (hs (F.e.symm a) (c⁻¹*z*c)).mpr ⟨(overPoint f P R x).mul_mem
    ((overPoint f P R x).mul_mem ((overPoint f P R x).inv_mem hc) hl) hc,
      shift_back F c z _ hs'⟩
  rwa [F.e.apply_symm_apply] at ht'

variable [Finite G] [Fact p.Prime]

theorem shift_choice (h : elemSection r f.ker) (P R : Sylow p G) (x : G) :
    ∃ t : F.V, p = r ∨ shiftFormula F P R x t := by
  by_cases he : p = r
  · exact ⟨0,Or.inl he⟩
  obtain ⟨t,ht⟩ := lifted_hit h F he P R x
  exact ⟨t,Or.inr ht⟩

omit [Finite G] in
theorem free_at (hπ : ∀ z, χ (π (f z)) = F.ρ z) (v : F.V) (w : f.ker) (D : Subgroup K)
    (h : ∀ g ∈ D, χ g (v + F.e.symm w) = v + F.e.symm w → g = 1)
    (s : G) (hs : π (f s) ∈ D) (hc : Commute s ((F.e v).val * w.val)) : π (f s) = 1 := by
  apply h _ hs
  rwa [hπ,module_fixed,module_sum,F.e.apply_symm_apply]

variable {pr : I → ℕ} [∀ i, Fact (pr i).Prime] {reg : I → Prop}

theorem mixed_of_image (hf : Function.Surjective f) (hπ : Function.Surjective π)
    (he : ∀ z, χ (π (f z)) = F.ρ z) (h : elemSection r f.ker)
    (test : imageTest χ pr reg) : MixedTest f π pr r reg := by
  classical
  intro P R
  have hs : Function.Surjective (π.comp f) := hπ.comp hf
  let P' (i) := (P i).mapSurjective hs
  let R' (i) := (R i).mapSurjective hs
  obtain ⟨z,hz⟩ := test P' R'
  choose y hy using fun i => hs (z i)
  refine ⟨y,?_⟩
  intro g x hm w a
  let D (i) := if reg i then conjSub (π (g i)) (shadow (π.comp f) (P i) (R i) (y i))
    else (overPoint f (P i) (R i) x).map (π.comp f)
  have hD (i) (hi : reg i) : D i = conjSub (π (g i)) (hit (P' i) (R' i) (z i)) := by
    simp only [D,hi,ite_true,shadow_eq_hit _ hs,hy,P',R']
  have hM (i) (hi : ¬ reg i) : subminimum (pr i) (D i) := by
    rw [show D i = _ from ite_eq_right hi]
    exact project_subminimum hf hπ (P i) (R i) x (hm i hi)
  choose t ht using fun i => shift_choice F h (P i) (R i) x
  let s (i) := if reg i then F.e.symm (w i) else t i
  obtain ⟨v,hv⟩ := hz (fun i => π (g i)) D hD hM s (fun i => F.e.symm (a i) + t i)
  refine ⟨(F.e v).val,(F.e v).property,(fun i hi hn => ?_),fun i hi => ?_⟩
  · have hh := (hv i hn).1 hi
    simp only [s,D,hi,ite_true] at hh
    exact free_at F χ he v (w i) _ hh
  by_cases hn : pr i = r
  · subst r
    refine ⟨1,one_mem _,?_⟩
    rw [one_mul]
    exact same_at_kernel (element_group h) (P i) (R i) x (a i) (F.e v)
  have hh := (hv i hn).2 hi
  simp only [s,D,hi,ite_false] at hh
  exact keep_at F χ he (P i) (R i) x v (a i) (t i) ((ht i).resolve_left hn) hh

end MovedHit

/- ## Only the faithful mixed linear problem in odd characteristic remains on the solvable side -/

section LinearTest

variable {I K V : Type} [Group K] {pr : I → ℕ} {r : ℕ} [Fact r.Prime]
  [AddCommGroup V] [Module (ZMod r) V] [Finite V] {χ : K →* V ≃ₗ[ZMod r] V}

/-- Noncommuting elements in a 2-minimum and a p-minimum. -/
def contact (K : Type) [Group K] (p : ℕ) :=
  ∃ X Y : Subgroup K, subminimum 2 X ∧ subminimum p Y ∧
    ∃ x ∈ X, ∃ y ∈ Y, ¬Commute x y

/-- Only active interactions with two need be treated. -/
def LinearCases (pr : I → ℕ) : Prop :=
  ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
    ∀ (K : Type) [Group K] [Finite K] [Group.IsSolvable K]
      (V : Type) [AddCommGroup V] [Module (ZMod r) V] [Finite V]
      (χ : K →* V ≃ₗ[ZMod r] V),
      Function.Injective χ → irreducibleOn χ →
      (∀ D : Subgroup K, D.Normal → IsPGroup r D → D = ⊥) →
      (∃ i, pr i ≠ r ∧ contact K (pr i)) → flexible χ (prependTwo pr)

variable [Finite I] [∀ i, Fact (pr i).Prime]

theorem flexible_no_contact [Finite K] [Group.IsSolvable K]
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (h : r ≠ 2 → ∀ i, pr i ≠ r → ¬contact K (pr i)) :
    flexible χ (prependTwo pr) := by
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  apply flexible_of_commuting (prepend_injective hi hn)
  rintro (_ | i) (_ | j) hd hs ht X Y hX hY x hx y hy
  · exact (hd rfl).elim
  · exact by_contra fun hxy => h (Ne.symm hs) j ht ⟨X,Y,hX,hY,x,hx,y,hy,hxy⟩
  · exact Commute.symm (by_contra fun hyx =>
      h (Ne.symm ht) i hs ⟨Y,X,hY,hX,y,hy,x,hx,hyx⟩)
  · exact odd_comm_solvable hi hn K (fun he => hd (congrArg some he)) x
      (subminimum_active hX hx) y (subminimum_active hY hy)

theorem flexible_of_cases [Finite K] [Group.IsSolvable K]
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) (h : LinearCases pr)
    (hf : Function.Injective χ) (hir : irreducibleOn χ) :
    flexible χ (prependTwo pr) := by
  by_cases ha : r ≠ 2 ∧ ∃ i, pr i ≠ r ∧ contact K (pr i)
  · exact h r ha.1 K V χ hf hir (fun D _ => no_normal_char hir hf D) ha.2
  exact flexible_no_contact hi hn (fun h2 i hp hc => ha ⟨h2,i,hp,hc⟩)

theorem solvable_tests (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (h : LinearCases pr) : SolvableTests (prependTwo pr) := by
  intro A _ _ _ N _ hc
  let q := QuotientGroup.mk' N
  have hs := QuotientGroup.mk'_surjective N
  have hd : chief q.ker := by simpa only [q,QuotientGroup.ker_mk'] using (show chief N from hc)
  obtain ⟨r,hr,he⟩ := elementary_chief hd
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨F⟩ := module_exists he
  obtain ⟨π,hπ,hρ,hir⟩ := kernel_image F he hd hs
  have : Finite F.ρ.range := Finite.of_surjective _ F.ρ.rangeRestrict_surjective
  have : Group.IsSolvable F.ρ.range := Group.isSolvable_of_surjective F.ρ.rangeRestrict_surjective
  obtain ⟨reg,hreg⟩ := flexible_of_cases hi hn h F.ρ.range.subtype_injective hir
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  right
  refine ⟨r,‹Fact r.Prime›,_,_,π,reg,element_group he,?_,
    mixed_of_image F F.ρ.range.subtype hs hπ hρ he hreg⟩
  intro z hz a ha
  obtain ⟨v,hv⟩ := F.e.surjective (⟨a,ha⟩ : q.ker)
  rw [← show (F.e v).val = a from congrArg Subtype.val hv,← module_fixed]
  rw [← hρ,hz]
  rfl

theorem faithful_diagonal {T : Type} [Group T] [IsSimpleGroup T] (odd : OddOrderTheorem)
    (ht : ¬ Group.IsSolvable T) (ht' : 60 < Nat.card T)
    (cell : ∀ p : ℕ, p.Prime → p ≠ 2 → OtherTests T p)
    (body : ∀ (ι : Type) [Finite ι] (pr : ι → ℕ), Function.Injective pr →
      (∀ j, (pr j).Prime) → (∀ j, pr j ≠ 2) →
      OtherLayers T pr ∧ LinearCases pr) :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  apply cells_diagonal odd ht ht' cell
  intro ι _ pr hi hp hn
  have : ∀ j, Fact (pr j).Prime := fun j => ⟨hp j⟩
  obtain ⟨htest,h⟩ := body ι pr hi hp hn
  exact ⟨htest,solvable_tests hi hn h⟩

end LinearTest

end SylowAssembly

#print axioms SylowAssembly.module_zero
#print axioms SylowAssembly.kernel_additive
#print axioms SylowAssembly.kernel_simple
#print axioms SylowAssembly.kernel_image
#print axioms SylowAssembly.fixed_normal
#print axioms SylowAssembly.no_normal_char
#print axioms SylowAssembly.normal_divisor
#print axioms SylowAssembly.subminimum_p
#print axioms SylowAssembly.subminimum_active
#print axioms SylowAssembly.project_subminimum
#print axioms SylowAssembly.flexible_of_commuting
#print axioms SylowAssembly.shift_back
#print axioms SylowAssembly.keep_at
#print axioms SylowAssembly.shift_choice
#print axioms SylowAssembly.free_at
#print axioms SylowAssembly.mixed_of_image
#print axioms SylowAssembly.flexible_no_contact
#print axioms SylowAssembly.flexible_of_cases
#print axioms SylowAssembly.solvable_tests
#print axioms SylowAssembly.faithful_diagonal
