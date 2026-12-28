import FormalConjecturesUtil

/-!
# Passing a prescribed Sylow intersection through an arbitrary normal subgroup

All groups below are ordinary groups. The two input Sylows for each prime can
be chosen independently. The kernel need not be abelian or solvable.
-/

namespace SylowTransfer

open MulAction

variable {G Q : Type} [Group G] [Group Q] {p : ℕ}

def hit (P R : Sylow p G) (x : G) : Subgroup G :=
  P.toSubgroup ⊓ (x • R).toSubgroup

/-- Take both images *before* intersecting. -/
def shadow (f : G →* Q) (P R : Sylow p G) (x : G) : Subgroup Q :=
  P.toSubgroup.map f ⊓ (x • R).toSubgroup.map f

theorem hit_maps_le (f : G →* Q) (P R : Sylow p G) (x : G) :
    (hit P R x).map f ≤ shadow f P R x :=
  le_inf (Subgroup.map_mono inf_le_left) (Subgroup.map_mono inf_le_right)

theorem map_smul (f : G →* Q) (R : Sylow p G) (x : G) :
    (x • R).toSubgroup.map f =
      (R.toSubgroup.map f).map (MulAut.conj (f x)).toMonoidHom := by
  change (R.toSubgroup.map (MulAut.conj x).toMonoidHom).map f = _
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext
  simp [MulAut.conj_apply]

theorem shadow_eq_of_map_eq (f : G →* Q) (P R : Sylow p G) {x y : G} (e : f x = f y) :
    shadow f P R x = shadow f P R y := by
  unfold shadow
  rw [map_smul, map_smul f R y, e]

variable [Finite G] [Fact p.Prime]

/-- Inside the preimage of the image of Z, any p-subgroup can be moved
into Z by a conjugator in the kernel. -/
theorem align_in_kernel (f : G →* Q) (Y Z : Sylow p G) :
    ∃ a ∈ f.ker, ∀ t ∈ Y.toSubgroup, f t ∈ Z.toSubgroup.map f →
      a * t * a⁻¹ ∈ Z.toSubgroup := by
  let W := (Z.toSubgroup.map f).comap f
  have hZ : Z.toSubgroup ≤ W := fun z hz => ⟨z, hz, rfl⟩
  obtain ⟨T, hT⟩ :=
    (Y.isPGroup.comap_of_injective W.subtype W.subtype_injective).exists_le_sylow
  obtain ⟨w, hw⟩ := exists_smul_eq W T (Z.subtype hZ)
  obtain ⟨z, hz, he⟩ : ∃ z ∈ Z.toSubgroup, f z = f w.val := w.property
  refine ⟨z⁻¹ * w.val, ?_, ?_⟩
  · change f (z⁻¹ * w.val) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  intro t ht ht'
  let u : W := ⟨t, ht'⟩
  have hu : u ∈ T.toSubgroup := hT ht
  have hm : w * u * w⁻¹ ∈ (Z.subtype hZ).toSubgroup := by
    rw [← hw]
    exact ⟨u, hu, rfl⟩
  have hm' : w.val * t * w.val⁻¹ ∈ Z.toSubgroup := hm
  rw [show z⁻¹ * w.val * t * (z⁻¹ * w.val)⁻¹ =
    z⁻¹ * (w.val * t * w.val⁻¹) * z by group]
  exact Z.toSubgroup.mul_mem (Z.toSubgroup.mul_mem (Z.toSubgroup.inv_mem hz) hm') hz

/-- Lowering the intersection downstairs can be lifted without increasing
the original subgroup upstairs. -/
theorem refine_coset (f : G →* Q) (P R : Sylow p G) {x y : G}
    (h : shadow f P R y ≤ shadow f P R x) :
    ∃ a ∈ f.ker, hit P R (a * y) ≤ hit P R x := by
  obtain ⟨a, ha, hmove⟩ := align_in_kernel f (y • R) (x • R)
  refine ⟨a, ha, ?_⟩
  intro s hs
  refine ⟨hs.1, ?_⟩
  have hy : s ∈ (a • (y • R)).toSubgroup := by rw [← mul_smul]; exact hs.2
  obtain ⟨t, ht, he⟩ : ∃ t ∈ (y • R).toSubgroup, a * t * a⁻¹ = s := hy
  have he' : f s = f t := by
    rw [← he, map_mul, map_mul, map_inv, show f a = 1 from ha, one_mul, inv_one, mul_one]
  have hm : f t ∈ shadow f P R y := ⟨⟨s, hs.1, he'⟩, ⟨t, ht, rfl⟩⟩
  rw [← he]
  exact hmove t ht (h hm).2

theorem minimal_shadow_lift [Finite Q] (f : G →* Q) (P R : Sylow p G) (x : G) :
    ∃ y, Minimal (· ∈ Set.range (shadow f P R)) (shadow f P R y) ∧
      shadow f P R y ≤ shadow f P R x ∧ hit P R y ≤ hit P R x := by
  obtain ⟨B, hB, hm⟩ := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (shadow f P R)) (shadow f P R x) ⟨x, rfl⟩
  obtain ⟨b, rfl⟩ := hm.1
  obtain ⟨a, ha, hax⟩ := refine_coset f P R hB
  refine ⟨a * b, ?_, ?_, hax⟩ <;>
    rw [shadow_eq_of_map_eq f P R (y := b) (by rw [map_mul, show f a = 1 from ha, one_mul])]
  · exact hm
  · exact hB

theorem shadow_eq_hit (f : G →* Q) (hf : Function.Surjective f) (P R : Sylow p G)
    (x : G) : shadow f P R x = hit (P.mapSurjective hf) (R.mapSurjective hf) (f x) := by
  rw [shadow, map_smul]
  rfl

/-- The image of an inclusion-minimal intersection is contained in a minimal
intersection of the quotient Sylows. Equality is not needed. -/
theorem project_minimal (f : G →* Q) (hf : Function.Surjective f) (P R : Sylow p G)
    {x : G} (hx : Minimal (· ∈ Set.range (hit P R)) (hit P R x)) :
    ∃ B, Minimal (· ∈ Set.range (hit (P.mapSurjective hf) (R.mapSurjective hf))) B ∧
      (hit P R x).map f ≤ B ∧ B ≤ shadow f P R x := by
  have : Finite Q := Finite.of_surjective f hf
  obtain ⟨y, hm, hy, hy'⟩ := minimal_shadow_lift f P R x
  refine ⟨shadow f P R y, ?_, ?_, hy⟩
  · have e : Set.range (shadow f P R) =
        Set.range (hit (P.mapSurjective hf) (R.mapSurjective hf)) := by
      rw [show shadow f P R = hit (P.mapSurjective hf) (R.mapSurjective hf) ∘ f
        from funext (shadow_eq_hit f hf P R), Set.range_comp, hf.range_eq, Set.image_univ]
    rwa [← e]
  · exact (Subgroup.map_mono (hx.2 ⟨y, rfl⟩ hy')).trans (hit_maps_le f P R y)

omit [Finite G] [Fact p.Prime] in
theorem hit_mul_mono (P R : Sylow p G) {h x y : G} (hh : h ∈ P.toSubgroup)
    (hxy : hit P R x ≤ hit P R y) : hit P R (h * x) ≤ hit P R (h * y) := by
  rw [hit, hit, mul_smul, mul_smul]
  rintro z ⟨hz, hz'⟩
  refine ⟨hz, ?_⟩
  obtain ⟨u, hu, he⟩ : ∃ u ∈ (x • R).toSubgroup, h * u * h⁻¹ = z := hz'
  have hp : u ∈ P.toSubgroup := by
    rw [show u = h⁻¹ * z * h by rw [← he]; group]
    exact P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem hh) hz) hh
  exact ⟨u, (hxy ⟨hp, hu⟩).2, he⟩

omit [Finite G] [Fact p.Prime] in
theorem minimal_hit_mul (P R : Sylow p G) {h x : G} (hh : h ∈ P.toSubgroup)
    (hx : Minimal (· ∈ Set.range (hit P R)) (hit P R x)) :
    Minimal (· ∈ Set.range (hit P R)) (hit P R (h * x)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩ hy
  have hl := hit_mul_mono P R (P.toSubgroup.inv_mem hh) hy
  rw [inv_mul_cancel_left] at hl
  have hr := hit_mul_mono P R hh (hx.2 ⟨_, rfl⟩ hl)
  rwa [mul_inv_cancel_left] at hr

variable {ι : Type} {pr : ι → ℕ}

/-- Target prescription up to individual conjugation by the left Sylows.
The target itself is allowed to be nonminimal. -/
def Guide (A : Type) [Group A] (pr : ι → ℕ) : Prop :=
  ∀ P R : (i : ι) → Sylow (pr i) A, ∀ t : ι → A, ∃ x : A, ∀ i,
    ∃ h ∈ (P i).toSubgroup, hit (P i) (R i) x ≤ hit (P i) (R i) (h * t i)

/-- Restrict the simultaneous witness, keeping the individual targets arbitrary. -/
def GuideAt (A : Type) [Group A] (pr : ι → ℕ) (W : Set A) : Prop :=
  ∀ P R : (i : ι) → Sylow (pr i) A, ∀ t : ι → A, ∃ x ∈ W, ∀ i,
    ∃ h ∈ (P i).toSubgroup, hit (P i) (R i) x ≤ hit (P i) (R i) (h * t i)

omit [Finite G] in
theorem guide_univ : GuideAt G pr Set.univ ↔ Guide G pr := by
  simp only [GuideAt, Guide, Set.mem_univ, true_and]

omit [Finite G] in
theorem guide_of_subset {W : Set G} (h : GuideAt G pr W) : Guide G pr := by
  intro P R t
  obtain ⟨x, _, hx⟩ := h P R t
  exact ⟨x, hx⟩

/-- Only cosets with minimal intersections downstairs have to be tested.
The targets in the test all come from that same coset. -/
def KernelStep (f : G →* Q) (pr : ι → ℕ) : Prop :=
  ∀ P R : (i : ι) → Sylow (pr i) G, ∀ x : G,
    (∀ i, Minimal (· ∈ Set.range (shadow f (P i) (R i))) (shadow f (P i) (R i) x)) →
    ∀ a : ι → f.ker, ∃ b : f.ker, ∀ i, ∃ h ∈ (P i).toSubgroup,
      hit (P i) (R i) (b.val * x) ≤ hit (P i) (R i) (h * ((a i).val * x))

/-- A prescribed witness lying under a minimal shadow can be transported
into a chosen coset of the kernel whenever its shadow dominates that coset
after left Sylow conjugation. -/
theorem transport_minimal_shadow (f : G →* Q) (hf : Function.Surjective f)
    (P R : Sylow p G) (x y t : G) (h : Q) (hh : h ∈ (P.mapSurjective hf).toSubgroup)
    (hm : Minimal (· ∈ Set.range (shadow f P R)) (shadow f P R y))
    (hy : hit P R y ≤ hit P R t)
    (hle : hit (P.mapSurjective hf) (R.mapSurjective hf) (f x) ≤
      hit (P.mapSurjective hf) (R.mapSurjective hf) (h * f y)) :
    Minimal (· ∈ Set.range (shadow f P R)) (shadow f P R x) ∧
      ∃ a : f.ker, ∃ u ∈ P.toSubgroup, hit P R (a.val * x) ≤ hit P R (u * t) := by
  obtain ⟨u, hu, rfl⟩ := hh
  have hs : shadow f P R x ≤ shadow f P R (u * y) := by
    rw [shadow_eq_hit f hf, shadow_eq_hit f hf, map_mul]
    exact hle
  have hmin : Minimal (· ∈ Set.range (hit (P.mapSurjective hf) (R.mapSurjective hf)))
      (hit (P.mapSurjective hf) (R.mapSurjective hf) (f y)) := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨v, rfl⟩ hv
    obtain ⟨z, rfl⟩ := hf v
    rw [← shadow_eq_hit, ← shadow_eq_hit] at hv ⊢
    exact hm.2 ⟨_, rfl⟩ hv
  have hqmin := minimal_hit_mul (P.mapSurjective hf) (R.mapSurjective hf) (h := f u) ⟨u, hu, rfl⟩ hmin
  obtain ⟨a, ha, ha'⟩ := refine_coset f P R hs
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ⟨a, ha⟩, u, hu, ha'.trans (hit_mul_mono _ _ hu hy)⟩
  rintro _ ⟨w, rfl⟩ hw
  rw [shadow_eq_hit f hf, shadow_eq_hit f hf] at hw ⊢
  exact hle.trans (hqmin.2 ⟨f w, rfl⟩ (hw.trans hle))

/-- The prescribed-target induction step, with no hypothesis on the kernel
other than the indicated local test. -/
theorem guideAt_lift [∀ i, Fact (pr i).Prime] (f : G →* Q) (hf : Function.Surjective f)
    {W : Set Q} (top : GuideAt Q pr W) (step : KernelStep f pr) :
    GuideAt G pr (f ⁻¹' W) := by
  have : Finite Q := Finite.of_surjective f hf
  intro P R t
  choose y hm _ hy using fun i => minimal_shadow_lift f (P i) (R i) (t i)
  let L := fun i => (P i).mapSurjective hf
  let U := fun i => (R i).mapSurjective hf
  obtain ⟨q, hw, hq⟩ := top L U (fun i => f (y i))
  obtain ⟨x, rfl⟩ := hf q
  have main (i : ι) :
      Minimal (· ∈ Set.range (shadow f (P i) (R i))) (shadow f (P i) (R i) x) ∧
      ∃ a : f.ker, ∃ h ∈ (P i).toSubgroup,
        hit (P i) (R i) (a.val * x) ≤ hit (P i) (R i) (h * t i) := by
    obtain ⟨h,hh,hle⟩ := hq i
    exact transport_minimal_shadow f hf (P i) (R i) x (y i) (t i) h hh (hm i) (hy i) hle
  choose a u hu hau using fun i => (main i).2
  obtain ⟨b, hb⟩ := step P R x (fun i => (main i).1) a
  refine ⟨b.val * x, ?_, fun i => ?_⟩
  · change f (b.val * x) ∈ W
    rwa [map_mul, show f b.val = 1 from b.property, one_mul]
  obtain ⟨v, hv, hv'⟩ := hb i
  refine ⟨v * u i, (P i).toSubgroup.mul_mem hv (hu i), ?_⟩
  rw [mul_assoc]
  exact hv'.trans (hit_mul_mono _ _ hv (hau i))

theorem guide_lift [∀ i, Fact (pr i).Prime] (f : G →* Q) (hf : Function.Surjective f)
    (top : Guide Q pr) (step : KernelStep f pr) : Guide G pr :=
  guide_of_subset (guideAt_lift f hf (guide_univ.mpr top) step)

theorem translated_of_guide (hg : Guide G pr) (P R : (i : ι) → Sylow (pr i) G) :
    ∃ x : G, ∀ i, Minimal (· ∈ Set.range (hit (P i) (R i))) (hit (P i) (R i) x) := by
  have h (i : ι) := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (hit (P i) (R i))) (hit (P i) (R i) 1) ⟨1, rfl⟩
  choose t ht using fun i => show ∃ y, Minimal (· ∈ Set.range (hit (P i) (R i)))
      (hit (P i) (R i) y) from by
    obtain ⟨_, _, hm⟩ := h i
    obtain ⟨y, rfl⟩ := hm.1
    exact ⟨y, hm⟩
  obtain ⟨x, hx⟩ := hg P R t
  refine ⟨x, fun i => ?_⟩
  obtain ⟨u, hu, hl⟩ := hx i
  have hm := minimal_hit_mul (P i) (R i) hu (ht i)
  rwa [le_antisymm hl (hm.2 ⟨x, rfl⟩ hl)]

theorem diagonal_of_guide
    (hg : Guide G (fun i : (Nat.card G).primeFactors => (i : ℕ)))
    (H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    ∃ x : G, ∀ p : (Nat.card G).primeFactors,
      Minimal
        (· ∈ Set.range fun g : G ↦
          (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
        ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) :=
  translated_of_guide hg H H


/-- The restriction to the kernel can be made smaller without changing any
preselected conjugator in the image. -/
theorem restrict_hit (f : G →* Q) (P R : Sylow p G) (x y : G) :
    ∃ a ∈ f.ker, hit P R (a * y) ⊓ f.ker ≤ hit P R x := by
  obtain ⟨a, ha, move⟩ := align_in_kernel f (y • R) (x • R)
  refine ⟨a, ha, ?_⟩
  rintro s ⟨⟨hs, hs'⟩, hk⟩
  refine ⟨hs, ?_⟩
  rw [mul_smul] at hs'
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ (y • R).toSubgroup, a * t * a⁻¹ = s := hs'
  apply move t ht
  change f (a * t * a⁻¹) = 1 at hk
  rw [map_mul, map_mul, map_inv, show f a = 1 from ha, one_mul, inv_one, mul_one] at hk
  rw [hk]
  exact Subgroup.one_mem _

variable {r : ℕ} [Fact r.Prime]

omit [Finite G] in
theorem inj_on_sylow (f : G →* Q) (hf : IsPGroup r f.ker) (hne : p ≠ r)
    (P : Sylow p G) : Set.InjOn f (P.toSubgroup : Set G) := by
  intro g hg h hh he
  apply mul_inv_eq_one.mp
  refine Subgroup.disjoint_def.mp
    (IsPGroup.disjoint_of_ne p r hne _ _ P.isPGroup hf) (P.toSubgroup.mul_mem hg
      (P.toSubgroup.inv_mem hh)) ?_
  change f (g * h⁻¹) = 1
  rw [map_mul, map_inv, he, mul_inv_cancel]

/-- The exact stabilizer identity inside the left Sylow. Here `w` is the
inverse of the aligning conjugator. The formula holds even for a nonabelian
kernel, with multiplication in the indicated order. -/
theorem shifted_hit (f : G →* Q) (hf : IsPGroup r f.ker) (hne : p ≠ r)
    (P R : Sylow p G) (x : G) :
    ∃ w : f.ker, ∀ b ∈ f.ker, ∀ s : G, s ∈ hit P R (b * x) ↔
      s ∈ P.toSubgroup ∧ f s ∈ shadow f P R x ∧ Commute s (b * w.val) := by
  obtain ⟨k, hk, move⟩ := align_in_kernel f (x • R) P
  refine ⟨⟨k⁻¹, f.ker.inv_mem hk⟩, ?_⟩
  intro b hb s
  have e (a : G) (ha : a ∈ f.ker) (t : G) : f (a * t * a⁻¹) = f t := by
    rw [map_mul, map_mul, map_inv, show f a = 1 from ha, one_mul, inv_one, mul_one]
  have eq (t : G) (ht : t ∈ (x • R).toSubgroup) (hs : s ∈ P.toSubgroup)
      (he : f t = f s) : k * t * k⁻¹ = s :=
    inj_on_sylow f hf hne P (move t ht ⟨s, hs, he.symm⟩) hs ((e k hk t).trans he)
  have calc_comm (t : G) (he : k * t * k⁻¹ = s) :
      Commute s (b * k⁻¹) ↔ b * t * b⁻¹ = s := by
    change s * (b * k⁻¹) = (b * k⁻¹) * s ↔ _
    rw [← he]
    constructor
    · intro h
      calc
        _ = b * k⁻¹ * (k * t * k⁻¹) * k * b⁻¹ := by group
        _ = _ := by rw [← h]; group
    · intro h
      calc
        _ = b * t * b⁻¹ * (b * k⁻¹) := by rw [h]
        _ = _ := by group
  rw [hit, mul_smul]
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨t, ht, he⟩ : ∃ t ∈ (x • R).toSubgroup, b * t * b⁻¹ = s := ht
    have ef := (e b hb t).symm.trans (congrArg f he)
    exact ⟨hs, ⟨⟨s, hs, rfl⟩, t, ht, ef⟩, (calc_comm t (eq t ht hs ef)).mpr he⟩
  · rintro ⟨hs, ⟨_, t, ht, he⟩, hcomm⟩
    exact ⟨hs, t, ht, (calc_comm t (eq t ht hs he)).mp hcomm⟩

/-- Over a common projected element that centralizes the kernel, there
is no loss in intersecting the two Sylows, including at the kernel prime. -/
theorem recover_hit (f : G →* Q) (hf : IsPGroup r f.ker) (P R : Sylow p G)
    (x : G) {s : G} (hs : s ∈ P.toSubgroup) (hy : f s ∈ shadow f P R x)
    (hc : p ≠ r → ∀ a ∈ f.ker, Commute s a) : s ∈ hit P R x := by
  by_cases h : p = r
  · subst p
    obtain ⟨t, ht, he⟩ := hy.2
    have hk : s * t⁻¹ ∈ f.ker := by
      change f (s * t⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel]
    refine ⟨hs, ?_⟩
    have hz := (x • R).toSubgroup.mul_mem (hf.le_sylow_of_normal (x • R) hk) ht
    rw [inv_mul_cancel_right] at hz
    exact hz
  obtain ⟨w, hw⟩ := shifted_hit f hf h P R x
  specialize hw 1 (Subgroup.one_mem _) s
  rw [one_mul, one_mul] at hw
  exact hw.mpr ⟨hs, hy, hc h _ w.property⟩


omit [Finite G] [Fact p.Prime] in
theorem hit_mul_iff (P R : Sylow p G) {h x s : G} (hh : h ∈ P.toSubgroup) :
    s ∈ hit P R (h * x) ↔ ∃ z ∈ hit P R x, h * z * h⁻¹ = s := by
  rw [hit, mul_smul]
  constructor
  · rintro ⟨hs, hs'⟩
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (x • R).toSubgroup, h * z * h⁻¹ = s := hs'
    refine ⟨z, ⟨?_, hz⟩, rfl⟩
    have hs'' := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem
      (P.toSubgroup.inv_mem hh) hs) hh
    rw [show h⁻¹ * (h * z * h⁻¹) * h = z by group] at hs''
    exact hs''
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨P.toSubgroup.mul_mem (P.toSubgroup.mul_mem hh hz)
      (P.toSubgroup.inv_mem hh), z, hz', rfl⟩

variable {B : Type} [Group B]

/-- We only need one choice of projected Sylow pairs for each prime, as
long as the simultaneous regular-vector test works for their independent
conjugates and for arbitrary translations. -/
def RegularTest (f : G →* Q) (ρ : Q →* B) (pr : ι → ℕ) (r : ℕ) : Prop :=
  ∀ P R : (i : ι) → Sylow (pr i) G, ∃ y : ι → G,
    ∀ (h : ι → Q) (w : ι → f.ker), ∃ b ∈ f.ker, ∀ i, pr i ≠ r → ∀ s : G,
      ρ (f s) ∈ (shadow (ρ.comp f) (P i) (R i) (y i)).map
        (MulAut.conj (ρ (h i))).toMonoidHom →
      Commute s (b * (w i).val) → ρ (f s) = 1

/-- Some primes use a favorable projected intersection with a regular
vector. The other primes retain their prescribed targets on the fiber.
The same element of the kernel must pass all the tests. -/
def MixedTest (f : G →* Q) (ρ : Q →* B) (pr : ι → ℕ) (r : ℕ)
    (regular : ι → Prop) : Prop :=
  ∀ P R : (i : ι) → Sylow (pr i) G, ∃ y : ι → G,
    ∀ (h : ι → Q) (x : G),
      (∀ i, ¬ regular i → Minimal (· ∈ Set.range (shadow f (P i) (R i)))
        (shadow f (P i) (R i) x)) →
      ∀ (w a : ι → f.ker), ∃ b ∈ f.ker,
        (∀ i, regular i → pr i ≠ r → ∀ s : G,
          ρ (f s) ∈ (shadow (ρ.comp f) (P i) (R i) (y i)).map
            (MulAut.conj (ρ (h i))).toMonoidHom →
          Commute s (b * (w i).val) → ρ (f s) = 1) ∧
        ∀ i, ¬ regular i → ∃ u ∈ (P i).toSubgroup,
          hit (P i) (R i) (b * x) ≤ hit (P i) (R i) (u * ((a i).val * x))

theorem guideAt_of_mixed [∀ i, Fact (pr i).Prime] {regular : ι → Prop}
    (f : G →* Q) (honto : Function.Surjective f) (hf : IsPGroup r f.ker)
    (ρ : Q →* B) (hc : ∀ s, ρ (f s) = 1 → ∀ a ∈ f.ker, Commute s a)
    {W : Set Q} (top : GuideAt Q pr W) (test : MixedTest f ρ pr r regular) :
    GuideAt G pr (f ⁻¹' W) := by
  have : Finite Q := Finite.of_surjective f honto
  intro P R t
  obtain ⟨y, hy⟩ := test P R
  choose m hmin _ hmt using fun i => minimal_shadow_lift f (P i) (R i) (t i)
  let L := fun i => (P i).mapSurjective honto
  let U := fun i => (R i).mapSurjective honto
  have prep (i : ι) : ∃ z : Q,
      (¬ regular i → z = f (m i)) ∧
      (regular i → pr i ≠ r → ρ z = ρ (f (y i))) ∧
      (regular i → ∀ s ∈ hit (L i) (U i) z, (pr i ≠ r → ρ s = 1) →
        s ∈ hit (L i) (U i) (f (t i))) := by
    by_cases hreg : regular i
    · by_cases h : pr i = r
      · exact ⟨f (t i), fun hn => (hn hreg).elim, fun _ h' => (h' h).elim, fun _ _ hs _ => hs⟩
      obtain ⟨a, ha, hm⟩ := restrict_hit ρ (L i) (U i) (f (t i)) (f (y i))
      exact ⟨a * f (y i), fun hn => (hn hreg).elim,
        fun _ _ => by rw [map_mul, show ρ a = 1 from ha, one_mul],
        fun _ _ hs hc' => hm ⟨hs, hc' h⟩⟩
    exact ⟨f (m i), fun _ => rfl, fun hr => (hreg hr).elim, fun hr => (hreg hr).elim⟩
  choose z hz0 hz hm using prep
  obtain ⟨q, hw₀, hq⟩ := top L U z
  obtain ⟨x, rfl⟩ := honto q
  choose h hh hsub using hq
  have down (i : ι) (hn : ¬ regular i) :=
    transport_minimal_shadow f honto (P i) (R i) x (m i) (t i) (h i) (hh i)
      (hmin i) (hmt i) (by rw [← hz0 i hn]; exact hsub i)
  have ordinary (i : ι) : ∃ a : f.ker, ∃ u ∈ (P i).toSubgroup, ¬ regular i →
      hit (P i) (R i) (a.val * x) ≤ hit (P i) (R i) (u * t i) := by
    by_cases hr : regular i
    · exact ⟨1, 1, Subgroup.one_mem _, fun hn => (hn hr).elim⟩
    obtain ⟨a, u, hu, ha⟩ := (down i hr).2
    exact ⟨a, u, hu, fun _ => ha⟩
  choose a u hu ha using ordinary
  have shift (i : ι) : ∃ w : f.ker, ∀ b : f.ker, ∀ s ∈ hit (P i) (R i) (b.val * x),
      pr i ≠ r → Commute s (b.val * w.val) := by
    by_cases hne : pr i = r
    · exact ⟨1, fun _ _ _ h' => (h' hne).elim⟩
    obtain ⟨w, hw⟩ := shifted_hit f hf hne (P i) (R i) x
    exact ⟨w, fun b s hs _ => ((hw b.val b.property s).mp hs).2.2⟩
  choose w hw using shift
  obtain ⟨b, hb, he, hold⟩ := hy h x (fun i hn => (down i hn).1) w a
  refine ⟨b * x, ?_, fun i => ?_⟩
  · change f (b * x) ∈ W
    rwa [map_mul, show f b = 1 from hb, one_mul]
  by_cases hr : regular i
  case neg =>
    obtain ⟨v, hv, hv'⟩ := hold i hr
    refine ⟨v * u i, (P i).toSubgroup.mul_mem hv (hu i), ?_⟩
    rw [mul_assoc]
    exact hv'.trans (hit_mul_mono _ _ hv (ha i hr))
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ (P i).toSubgroup, f u = h i := hh i
  refine ⟨u, hu, ?_⟩
  intro s hs
  have hq' : f s ∈ hit (L i) (U i) (f x) := by
    have hsf := hit_maps_le f (P i) (R i) (b * x) (show f s ∈ _ from ⟨s, hs, rfl⟩)
    rw [shadow_eq_hit f honto, map_mul, show f b = 1 from hb, one_mul] at hsf
    exact hsf
  obtain ⟨v, hv, hv'⟩ := (hit_mul_iff _ _ (hh i)).mp (hsub i hq')
  have hclear (hne : pr i ≠ r) : ρ (f s) = 1 := by
    apply he i hr hne s _ (hw i ⟨b, hb⟩ s hs hne)
    refine ⟨ρ v, ?_, ?_⟩
    · have hmem := hit_maps_le ρ (L i) (U i) (z i) (show ρ v ∈ _ from ⟨v, hv, rfl⟩)
      rw [shadow_eq_of_map_eq ρ (L i) (U i) (hz i hr hne), shadow, map_smul,
        show (L i).toSubgroup = (P i).toSubgroup.map f by rfl,
        show (U i).toSubgroup = (R i).toSubgroup.map f by rfl] at hmem
      simp only [Subgroup.map_map] at hmem
      rw [shadow, map_smul, Subgroup.map_map]
      exact hmem
    · change ρ (h i) * ρ v * (ρ (h i))⁻¹ = ρ (f s)
      rw [← hv', map_mul, map_mul, map_inv]
  have hrest : v ∈ hit (L i) (U i) (f (t i)) := by
    apply hm i hr v hv
    intro hne
    have e := hclear hne
    rw [← hv', map_mul, map_mul, map_inv] at e
    exact mul_left_cancel (a := ρ (h i)) (by
      rw [mul_one]; exact mul_inv_eq_one.mp e)
  refine recover_hit f hf (P i) (R i) _ hs.1 ?_ (fun hne => hc s (hclear hne))
  rw [shadow_eq_hit f honto, map_mul, hfu]
  exact (hit_mul_iff _ _ (hh i)).mpr ⟨v, hrest, hv'⟩


theorem guide_of_mixed [∀ i, Fact (pr i).Prime] {regular : ι → Prop}
    (f : G →* Q) (honto : Function.Surjective f) (hf : IsPGroup r f.ker)
    (ρ : Q →* B) (hc : ∀ s, ρ (f s) = 1 → ∀ a ∈ f.ker, Commute s a)
    (top : Guide Q pr) (test : MixedTest f ρ pr r regular) : Guide G pr :=
  guide_of_subset (guideAt_of_mixed f honto hf ρ hc (guide_univ.mpr top) test)

theorem guide_of_regular [∀ i, Fact (pr i).Prime]
    (f : G →* Q) (honto : Function.Surjective f) (hf : IsPGroup r f.ker)
    (ρ : Q →* B) (hc : ∀ s, ρ (f s) = 1 → ∀ a ∈ f.ker, Commute s a)
    (top : Guide Q pr) (test : RegularTest f ρ pr r) : Guide G pr := by
  apply guide_of_mixed (regular := fun _ => True) f honto hf ρ hc top
  intro P R
  obtain ⟨y,hy⟩ := test P R
  refine ⟨y, ?_⟩
  intro h _ _ w _
  obtain ⟨b,hb,he⟩ := hy h w
  exact ⟨b,hb,fun i _ => he i,fun _ hn => (hn trivial).elim⟩

/-- Membership in a Sylow is detected jointly by two projections with
disjoint kernels. The two image witnesses need not be the same. -/
theorem sylow_of_two_images (f : G →* Q) (u : G →* B) (hd : Disjoint f.ker u.ker)
    (Y : Sylow p G) {s : G} (hs : f s ∈ Y.toSubgroup.map f)
    (hs' : u s ∈ Y.toSubgroup.map u) : s ∈ Y.toSubgroup := by
  let A := Y.toSubgroup.map f
  let D := A.comap f ⊓ u.ker
  let d : D →* A := (f.comp D.subtype).codRestrict A (fun z => z.property.1)
  have hd' : Function.Injective d := by
    intro a b he
    have e : f a.val = f b.val := congrArg Subtype.val he
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    refine Subgroup.disjoint_def.mp hd ?_
      (u.ker.mul_mem a.property.2 (u.ker.inv_mem b.property.2))
    change f (a.val * b.val⁻¹) = 1
    rw [map_mul, map_inv, e, mul_inv_cancel]
  have hD : IsPGroup p D := (Y.isPGroup.map f).of_injective d hd'
  obtain ⟨Z, hZ⟩ := hD.exists_le_sylow
  obtain ⟨k, hk, move⟩ := align_in_kernel f Z Y
  have inc : D ≤ Y.toSubgroup := by
    intro z hz
    have h := move z (hZ hz) hz.1
    have hc := Subgroup.commute_of_normal_of_disjoint f.ker u.ker
      inferInstance inferInstance hd k z hk hz.2
    rw [hc.eq, mul_inv_cancel_right] at h
    exact h
  obtain ⟨t, ht, he⟩ := hs'
  have hz : s * t⁻¹ ∈ D := by
    constructor
    · change f (s * t⁻¹) ∈ A
      rw [map_mul, map_inv]
      exact A.mul_mem hs (A.inv_mem ⟨t, ht, rfl⟩)
    · change u (s * t⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel]
  have h := Y.toSubgroup.mul_mem (inc hz) ht
  rw [inv_mul_cancel_right] at h
  exact h

/-- In the second image restrict both Sylows over the common intersection
in the first quotient, then intersect. -/
def fiber (f : G →* Q) (u : G →* B) (P R : Sylow p G) (x : G) : Subgroup B :=
  let W := (shadow f P R x).comap f
  ((P.toSubgroup ⊓ W).map u) ⊓ (((x • R).toSubgroup ⊓ W).map u)

theorem projected_hit (f : G →* Q) (u : G →* B) (hd : Disjoint f.ker u.ker)
    (P R : Sylow p G) (x : G) : (hit P R x).map u = fiber f u P R x := by
  apply le_antisymm
  · rintro _ ⟨s, hs, rfl⟩
    have h := hit_maps_le f P R x (show f s ∈ _ from ⟨s, hs, rfl⟩)
    exact ⟨⟨s, ⟨hs.1, h⟩, rfl⟩, s, ⟨hs.2, h⟩, rfl⟩
  · rintro _ ⟨⟨s, ⟨hs, hsf⟩, rfl⟩, t, ⟨ht, _⟩, he⟩
    exact ⟨s, ⟨hs, sylow_of_two_images f u hd (x • R) hsf.2 ⟨t, ht, he⟩⟩, rfl⟩

theorem compare_hits (f : G →* Q) (u : G →* B) (hd : Disjoint f.ker u.ker)
    (P R : Sylow p G) {x y : G} (h : shadow f P R x ≤ shadow f P R y)
    (h' : fiber f u P R x ≤ fiber f u P R y) : hit P R x ≤ hit P R y := by
  rw [← projected_hit f u hd, ← projected_hit f u hd] at h'
  intro s hs
  have hsf := h (hit_maps_le f P R x (show f s ∈ _ from ⟨s, hs, rfl⟩))
  obtain ⟨t, ht, he⟩ := h' (show u s ∈ _ from ⟨s, hs, rfl⟩)
  exact ⟨hs.1, sylow_of_two_images f u hd (y • R) hsf.2 ⟨t, ht.2, he⟩⟩

/-- If some kernel adjustment kills the action of the intersection,
then the original minimum already acts trivially. -/
theorem minimal_in_other_kernel (f : G →* Q) (u : G →* B)
    (hd : Disjoint f.ker u.ker) (P R : Sylow p G) {x : G}
    (hm : Minimal (· ∈ Set.range (hit P R)) (hit P R x))
    (h : ∃ a ∈ f.ker, fiber f u P R (a * x) = ⊥) :
    hit P R x ≤ u.ker := by
  obtain ⟨a, ha, he⟩ := h
  have hsub : hit P R (a * x) ≤ hit P R x := by
    apply compare_hits f u hd
    · rw [shadow_eq_of_map_eq f P R (x := a * x) (y := x)
        (by rw [map_mul, show f a = 1 from ha, one_mul])]
    · rw [he]; exact bot_le
  rw [← projected_hit f u hd] at he
  intro s hs
  have hs' : u s ∈ (hit P R (a * x)).map u := ⟨s, hm.2 ⟨_, rfl⟩ hsub hs, rfl⟩
  rw [he] at hs'
  exact hs'

/-- The local test for kernels embedded in the second image, for example
the action by conjugation on a centerless normal subgroup. -/
def FiberStep (f : G →* Q) (u : G →* B) (pr : ι → ℕ) : Prop :=
  ∀ P R : (i : ι) → Sylow (pr i) G, ∀ x : G,
    (∀ i, Minimal (· ∈ Set.range (shadow f (P i) (R i))) (shadow f (P i) (R i) x)) →
    ∀ a : ι → f.ker, ∃ b : f.ker, ∀ i, ∃ h ∈ (P i).toSubgroup,
      f h ∈ shadow f (P i) (R i) x ∧
      fiber f u (P i) (R i) (b.val * x) ≤
        fiber f u (P i) (R i) (h * ((a i).val * x))

theorem guide_of_fiber [∀ i, Fact (pr i).Prime] (f : G →* Q) (hf : Function.Surjective f)
    (u : G →* B) (hd : Disjoint f.ker u.ker) (top : Guide Q pr) (step : FiberStep f u pr) :
    Guide G pr := by
  refine guide_lift f hf top ?_
  intro P R x hm a
  obtain ⟨b, hb⟩ := step P R x hm a
  refine ⟨b, fun i => ?_⟩
  obtain ⟨h, hh, hsf, hsub⟩ := hb i
  refine ⟨h, hh, compare_hits f u hd _ _ ?_ hsub⟩
  rw [shadow_eq_of_map_eq f (P i) (R i) (x := b.val * x) (y := x)
      (by rw [map_mul, show f b.val = 1 from b.property, one_mul]),
    shadow_eq_of_map_eq f (P i) (R i) (x := h * ((a i).val * x)) (y := h * x)
      (by rw [map_mul, map_mul, show f (a i).val = 1 from (a i).property, one_mul, map_mul])]
  intro s hs
  refine ⟨hs.1, ?_⟩
  rw [mul_smul, map_smul]
  let T := (x • R i).toSubgroup.map f
  refine ⟨(f h)⁻¹ * s * f h, T.mul_mem (T.mul_mem (T.inv_mem hsf.2) hs.2) hsf.2, ?_⟩
  change f h * ((f h)⁻¹ * s * f h) * (f h)⁻¹ = s
  group


/-- Normal subgroup generated by all minimal intersections at a single prime. -/
def active (n : ℕ) (A : Type) [Group A] : Subgroup A :=
  Subgroup.normalClosure {a | ∃ (P R : Sylow n A) (M : Subgroup A),
    Minimal (· ∈ Set.range (hit P R)) M ∧ a ∈ M}

instance active_normal (n : ℕ) (A : Type) [Group A] : (active n A).Normal :=
  Subgroup.normalClosure_normal

omit [Finite G] [Fact p.Prime] in
theorem minimal_le_active (P R : Sylow p G) {M : Subgroup G}
    (h : Minimal (· ∈ Set.range (hit P R)) M) : M ≤ active p G :=
  fun _ ha => Subgroup.subset_normalClosure ⟨P, R, M, h, ha⟩

theorem map_active_le (f : G →* Q) (hf : Function.Surjective f) :
    (active p G).map f ≤ active p Q := by
  apply Subgroup.map_le_iff_le_comap.mpr
  refine Subgroup.normalClosure_le_normal ?_
  rintro a ⟨P, R, M, h, ha⟩
  obtain ⟨x, rfl⟩ := h.1
  obtain ⟨S, hS, hsub, -⟩ := project_minimal f hf P R h
  exact minimal_le_active _ _ hS (hsub ⟨a, ha, rfl⟩)

/-- Two families cofinal downwards in each other have the same minima. -/
theorem minima_cofinal {α : Type} [PartialOrder α] {s t : Set α}
    (hst : ∀ a ∈ s, ∃ b ∈ t, b ≤ a) (hts : ∀ b ∈ t, ∃ a ∈ s, a ≤ b) (z : α) :
    Minimal (· ∈ s) z ↔ Minimal (· ∈ t) z := by
  suffices go : ∀ {u v : Set α}, (∀ a ∈ u, ∃ b ∈ v, b ≤ a) →
      (∀ b ∈ v, ∃ a ∈ u, a ≤ b) → Minimal (· ∈ u) z → Minimal (· ∈ v) z from
    ⟨go hst hts, go hts hst⟩
  intro u v huv hvu hz
  obtain ⟨b, hb, hbz⟩ := huv z hz.1
  obtain ⟨a, ha, hab⟩ := hvu b hb
  have zb := (hz.2 ha (hab.trans hbz)).trans hab
  refine ⟨(le_antisymm zb hbz).symm ▸ hb, ?_⟩
  intro c hc hcz
  obtain ⟨d, hd, hdc⟩ := hvu c hc
  exact (hz.2 hd (hdc.trans hcz)).trans hdc

/-- If all minima lie in the kernel, compute precisely the same subgroups
by intersecting the two restricted Sylows using only kernel conjugators. -/
theorem minima_in_kernel (f : G →* Q) (P R : Sylow p G)
    (hs : ∀ M, Minimal (· ∈ Set.range (hit P R)) M → M ≤ f.ker) (M : Subgroup G) :
    Minimal (· ∈ Set.range (hit P R)) M ↔
      Minimal (· ∈ Set.range (fun a : f.ker => hit P R a.val ⊓ f.ker)) M := by
  apply minima_cofinal
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, hax⟩ := restrict_hit f P R x 1
    rw [mul_one] at hax
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, hax⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨U, hu, hm⟩ := exists_minimal_le_of_wellFoundedLT
      (· ∈ Set.range (hit P R)) (hit P R a.val) ⟨a.val, rfl⟩
    exact ⟨U, hm.1, le_inf hu (hs U hm)⟩

theorem minima_in_active (P R : Sylow p G) (M : Subgroup G) :
    Minimal (· ∈ Set.range (hit P R)) M ↔
      Minimal (· ∈ Set.range (fun a : active p G => hit P R a.val ⊓ active p G)) M := by
  have h := QuotientGroup.ker_mk' (active p G)
  have hs : ∀ U, Minimal (· ∈ Set.range (hit P R)) U →
      U ≤ (QuotientGroup.mk' (active p G)).ker := by
    rw [h]
    exact fun _ hm => minimal_le_active P R hm
  have result := minima_in_kernel (QuotientGroup.mk' (active p G)) P R hs M
  rw [h] at result
  exact result


/-- The single-prime kernel test for the whole subgroup of minima. -/
theorem active_in_other_kernel (f : G →* Q) (u : G →* B)
    (hd : Disjoint f.ker u.ker)
    (hc : ∀ (P R : Sylow p G) (x : G), ∃ a ∈ f.ker,
      fiber f u P R (a * x) = ⊥) : active p G ≤ u.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro s ⟨P,R,M,h,hs⟩
  obtain ⟨x,rfl⟩ := h.1
  exact minimal_in_other_kernel f u hd P R h (hc P R x) hs

/-- Commutation at two primes lifts across a centerless section
as soon as the local intersections can be killed at just one prime. -/
theorem commute_active_lift {q : ℕ} [Fact q.Prime] (f : G →* Q)
    (hf : Function.Surjective f) (u : G →* B) (hd : Disjoint f.ker u.ker)
    (hc : ∀ (P R : Sylow p G) (x : G), ∃ a ∈ f.ker,
      fiber f u P R (a * x) = ⊥)
    (hQ : ∀ x ∈ active p Q, ∀ y ∈ active q Q, Commute x y)
    (s : G) (hs : s ∈ active p G) (t : G) (ht : t ∈ active q G) :
    Commute s t := by
  have hq := hQ (f s) (map_active_le f hf ⟨s,hs,rfl⟩) (f t)
    (map_active_le f hf ⟨t,ht,rfl⟩)
  have he : u s = 1 := active_in_other_kernel f u hd hc hs
  apply mul_inv_eq_one.mp
  refine Subgroup.disjoint_def.mp hd ?_ ?_
  · rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hq.eq, mul_inv_cancel]
  · rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, he, one_mul, mul_one,
      mul_inv_cancel]

/-- The preimage of the common image of the two Sylows. -/
def preimageMeet (f : G →* Q) (P R : Sylow p G) : Subgroup G :=
  (P.toSubgroup.map f ⊓ R.toSubgroup.map f).comap f

/-- Restriction to the preimage of any subgroup of the Sylow image
is Sylow there, even when that preimage is not normal. -/
theorem local_sylow (f : G →* Q) (P : Sylow p G) (W : Subgroup G)
    (hk : f.ker ≤ W) (hw : ∀ w : W, f w ∈ P.toSubgroup.map f) :
    ∃ L : Sylow p W, L.toSubgroup = P.toSubgroup.comap W.subtype := by
  let S : Sylow p W := Sylow.nonempty.some
  obtain ⟨T,hT⟩ := (S.isPGroup.map W.subtype).exists_le_sylow
  obtain ⟨a,ha,hmove⟩ := align_in_kernel f T P
  let z : W := ⟨a,hk ha⟩
  refine ⟨z • S, Eq.symm <| (z • S).maximal_isPGroup.eq_of_ge
    (P.isPGroup.comap_of_injective W.subtype W.subtype_injective) ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hmove u.val (hT ⟨u,hu,rfl⟩) (hw u)

omit [Finite G] [Fact p.Prime] in
theorem hit_on_subgroup (W : Subgroup G) (P R : Sylow p G) (L T : Sylow p W)
    (hl : L.toSubgroup = P.toSubgroup.comap W.subtype)
    (ht : T.toSubgroup = R.toSubgroup.comap W.subtype) (w : W) :
    (hit L T w).map W.subtype = hit P R w.val ⊓ W := by
  apply le_antisymm
  · rintro _ ⟨u,⟨hu,h⟩,rfl⟩
    obtain ⟨v,hv,he⟩ : ∃ v ∈ T.toSubgroup, w * v * w⁻¹ = u := h
    rw [hl] at hu
    rw [ht] at hv
    exact ⟨⟨hu, v.val, hv, congrArg Subtype.val he⟩,u.property⟩
  rintro z ⟨⟨hz,h⟩,hw⟩
  obtain ⟨t,ht',he⟩ : ∃ t ∈ R.toSubgroup, w.val * t * w.val⁻¹ = z := h
  have htw : t ∈ W := by
    rw [show t = w.val⁻¹ * z * w.val by rw [← he]; group]
    exact W.mul_mem (W.mul_mem (W.inv_mem w.property) hw) w.property
  refine ⟨⟨z,hw⟩,⟨?_, ?_⟩,rfl⟩
  · rw [hl]; exact hz
  · exact ⟨⟨t,htw⟩, by rw [ht]; exact ht', Subtype.ext he⟩

/-- Over a fixed intersection downstairs the entire restricted range
is realized by adjusting just the right Sylow by the kernel. -/
theorem local_range (f : G →* Q) (P R : Sylow p G) :
    let W := preimageMeet f P R
    ∃ L T : Sylow p W,
      L.toSubgroup = P.toSubgroup.comap W.subtype ∧
      T.toSubgroup = R.toSubgroup.comap W.subtype ∧
      Set.range (fun a : f.ker => hit P R a.val) =
        Set.range (fun w : W => (hit L T w).map W.subtype) := by
  let W := preimageMeet f P R
  have hk : f.ker ≤ W := by
    intro a ha
    change f a ∈ P.toSubgroup.map f ⊓ R.toSubgroup.map f
    rw [show f a = 1 from ha]
    exact Subgroup.one_mem _
  obtain ⟨L,hl⟩ := local_sylow f P W hk (fun w => w.property.1)
  obtain ⟨T,ht⟩ := local_sylow f R W hk (fun w => w.property.2)
  refine ⟨L,T,hl,ht,?_⟩
  have he (a : f.ker) : hit P R a.val ≤ W := by
    intro z hz
    obtain ⟨t,ht',e⟩ : ∃ t ∈ R.toSubgroup, a.val * t * a.val⁻¹ = z := hz.2
    refine ⟨⟨z,hz.1,rfl⟩, t, ht', ?_⟩
    rw [← e,map_mul,map_mul,map_inv, show f a = 1 from a.property,inv_one,one_mul,mul_one]
  apply Set.ext
  intro B
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.val,hk a.property⟩, (hit_on_subgroup W P R L T hl ht _).trans
      (inf_eq_left.mpr (he a))⟩
  rintro ⟨w,rfl⟩
  obtain ⟨t,ht',eq⟩ : ∃ t ∈ R.toSubgroup, f t = f w.val := w.property.2
  let a : f.ker := ⟨w.val * t⁻¹, by
    change f (w.val * t⁻¹) = 1
    rw [map_mul,map_inv,eq,mul_inv_cancel]⟩
  have h : t • R = R := Sylow.smul_eq_iff_mem_normalizer.mpr
    (Subgroup.le_normalizer ht')
  have e : w.val • R = a.val • R := by
    rw [show w.val = a.val * t from (inv_mul_cancel_right _ _).symm, mul_smul, h]
  refine ⟨a,?_⟩
  change hit P R a.val = (hit L T w).map W.subtype
  rw [hit_on_subgroup W P R L T hl ht w, show hit P R w.val = hit P R a.val by
    rw [hit,hit,e], inf_eq_left.mpr (he a)]

/-- In particular a global minimum is a genuine minimum of the preimage
of this pair's shadow, without requiring the shadow itself to be minimal. -/
theorem local_minimum (f : G →* Q) (P R : Sylow p G)
    (hm : Minimal (· ∈ Set.range (hit P R)) (hit P R 1)) :
    let W := preimageMeet f P R
    ∃ (L T : Sylow p W) (N : Subgroup W),
      Minimal (· ∈ Set.range (hit L T)) N ∧ N.map W.subtype = hit P R 1 := by
  let W := preimageMeet f P R
  obtain ⟨L,T,_,_,h⟩ := local_range f P R
  have h0 : hit P R 1 ∈ Set.range (fun a : f.ker => hit P R a.val) := ⟨1,rfl⟩
  rw [h] at h0
  obtain ⟨w,hw⟩ := h0
  refine ⟨L,T,hit L T w,⟨⟨w,rfl⟩,?_⟩,hw⟩
  rintro _ ⟨v,rfl⟩ hv
  have h1 : (hit L T v).map W.subtype ∈
      Set.range (fun a : f.ker => hit P R a.val) := by
    rw [h]
    exact ⟨v,rfl⟩
  obtain ⟨a,ha⟩ := h1
  have h2 : (hit L T v).map W.subtype ≤ hit P R 1 :=
    (Subgroup.map_mono hv).trans (le_of_eq hw)
  have h3 := hm.2 ⟨a.val,ha⟩ h2
  exact (Subgroup.map_le_map_iff_of_injective W.subtype_injective).mp
    ((le_of_eq hw).trans h3)


/-- In a nilpotent group the simultaneous conjugator can be fixed before
choosing any of the targets. -/
theorem guideAt_nilpotent [∀ i, Fact (pr i).Prime] [Group.IsNilpotent G] (x : G) :
    GuideAt G pr {x} := by
  intro P R t
  refine ⟨x, rfl, fun i => ⟨1, Subgroup.one_mem _, ?_⟩⟩
  let := Sylow.unique_of_normal (P i) inferInstance
  rw [hit, hit, Subsingleton.elim (x • R i) ((1 * t i) • R i)]

/-- In the subgroup generated by commuting subgroups of distinct prime
power orders, no Sylow can enlarge its corresponding factor. -/
theorem nilpotent_join [Finite ι] [∀ i, Fact (pr i).Prime] (hinj : Function.Injective pr)
    (J : ι → Subgroup G) (hp : ∀ i, IsPGroup (pr i) (J i))
    (hc : Pairwise fun i j => ∀ x y : G, x ∈ J i → y ∈ J j → Commute x y) :
    ∃ D : Subgroup G, Group.IsNilpotent D ∧ (∀ i, J i ≤ D) ∧
      ∀ i, ∀ Z : Sylow (pr i) D, ∀ z ∈ Z.toSubgroup, z.val ∈ J i := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) : Group.IsNilpotent (J i) := (hp i).isNilpotent
  let f := Subgroup.noncommPiCoprod hc
  let : Group.IsNilpotent f.range :=
    Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  refine ⟨f.range, inferInstance, ?_, ?_⟩
  · intro i x hx
    exact ⟨Pi.mulSingle i (⟨x,hx⟩ : J i), Subgroup.noncommPiCoprod_mulSingle _ _⟩
  intro i Z z hz
  let S : Sylow (pr i) ((j : ι) → J j) := Sylow.nonempty.some
  let := Sylow.unique_of_normal Z inferInstance
  rw [Subsingleton.elim Z (S.mapSurjective f.rangeRestrict_surjective)] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have e : y = Pi.mulSingle i (y i) := by
    funext j
    by_cases he : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
    rw [Pi.mulSingle_eq_of_ne he]
    let g := (J j).subtype.comp (Pi.evalMonoidHom (fun l => ↥(J l)) j)
    apply Subtype.ext
    exact Subgroup.disjoint_def.mp (IsPGroup.disjoint_of_ne (pr i) (pr j)
      (hinj.ne (Ne.symm he)) _ _ (S.isPGroup.map g) (hp j)) ⟨y,hy,rfl⟩ (y j).property
  change f y ∈ J i
  rw [e]
  exact (show f (Pi.mulSingle i (y i)) = (y i).val from
    Subgroup.noncommPiCoprod_mulSingle _ _) ▸ (y i).property

/-- Restriction of a Sylow to a preimage, assuming its image contains
all elements of each Sylow of the subgroup downstairs. -/
theorem preimage_sylow (f : G →* Q) (P : Sylow p G) (D : Subgroup Q)
    (hd : ∀ Z : Sylow p D, ∀ z ∈ Z.toSubgroup, z.val ∈ P.toSubgroup.map f) :
    let H := D.comap f
    ∃ L : Sylow p H, L.toSubgroup = P.toSubgroup.comap H.subtype := by
  let H := D.comap f
  let g := (f.comp H.subtype).codRestrict D (fun z => z.property)
  let S : Sylow p H := Sylow.nonempty.some
  obtain ⟨T,hT⟩ := (S.isPGroup.map H.subtype).exists_le_sylow
  obtain ⟨Z,hZ⟩ := (S.isPGroup.map g).exists_le_sylow
  obtain ⟨a,ha,hmove⟩ := align_in_kernel f T P
  have ha' : a ∈ H := show f a ∈ D by rw [show f a = 1 from ha]; exact D.one_mem
  let b : H := ⟨a,ha'⟩
  refine ⟨b • S, Eq.symm <| (b • S).maximal_isPGroup.eq_of_ge
    (P.isPGroup.comap_of_injective H.subtype H.subtype_injective) ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hmove z.val (hT ⟨z,hz,rfl⟩) (hd Z (g z) (hZ ⟨z,hz,rfl⟩))



/-- The local input from the solvable argument. Its alternatives are the
fixed-fiber and mixed tests. An all-regular test is a special case of the latter. -/
def SolvableTests (pr : ι → ℕ) : Prop :=
  ∀ (A : Type) [Group A] [Finite A] [Group.IsSolvable A] (N : Subgroup A) [N.Normal],
    Minimal (fun K : Subgroup A => K.Normal ∧ K ≠ ⊥) N →
    let q := QuotientGroup.mk' N
    KernelStep q pr ∨
      ∃ (s : ℕ) (_ : Fact s.Prime) (B : Type) (_ : Group B)
        (ρ : (A ⧸ N) →* B) (reg : ι → Prop),
        IsPGroup s q.ker ∧
        (∀ z, ρ (q z) = 1 → ∀ a ∈ q.ker, Commute z a) ∧
        MixedTest q ρ pr s reg

/-- Lift all the way from a nilpotent quotient of a solvable group, with
the witness required to lie over the identity. -/
theorem guideAt_solvable [∀ i, Fact (pr i).Prime] (tests : SolvableTests pr)
    {A : Type} [Group A] [Finite A] [Group.IsSolvable A] [Group.IsNilpotent Q]
    (f : A →* Q) (hf : Function.Surjective f) :
    GuideAt A pr (f.ker : Set A) := by
  by_cases hb : f.ker = ⊥
  · have : Group.IsNilpotent A := Group.nilpotent_of_mulEquiv
      (MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hb, hf⟩).symm
    rw [hb, Subgroup.coe_bot]
    exact guideAt_nilpotent 1
  obtain ⟨N, hn, hN⟩ := exists_minimal_le_of_wellFoundedLT
    (fun K : Subgroup A => K.Normal ∧ K ≠ ⊥) f.ker ⟨inferInstance,hb⟩
  have : N.Normal := hN.1.1
  have hcard : Nat.card (A ⧸ N) < Nat.card A := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN.1.2)
  let q := QuotientGroup.mk' N
  let g := QuotientGroup.lift N f hn
  have top := guideAt_solvable tests g (QuotientGroup.lift_surjective_of_surjective N f hf hn)
  change GuideAt A pr (q ⁻¹' (g.ker : Set (A ⧸ N)))
  rcases tests A N hN with fixed | ⟨s, hs, B, hB, ρ, reg, hp, hc, hm⟩
  · exact guideAt_lift q (QuotientGroup.mk'_surjective N) top fixed
  · exact guideAt_of_mixed q (QuotientGroup.mk'_surjective N) hp ρ hc top hm
termination_by Nat.card A
decreasing_by exact hcard

/-- The preimage of a nilpotent subgroup is solvable when the kernel is.
The guide required in this preimage can be taken in the kernel. -/
theorem guideAt_preimage [∀ i, Fact (pr i).Prime] (tests : SolvableTests pr)
    (f : G →* Q) (hf : Function.Surjective f) [Group.IsSolvable f.ker]
    (D : Subgroup Q) [Group.IsNilpotent D] :
    let H := D.comap f
    GuideAt H pr {z : H | f z.val = 1} := by
  let H := D.comap f
  let g := (f.comp H.subtype).codRestrict D (fun z => z.property)
  have hk : f.ker ≤ H := by
    intro z hz
    change f z ∈ D
    rw [show f z = 1 from hz]
    exact D.one_mem
  have : Group.IsSolvable H := by
    apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion hk) g
    intro z hz
    have he : f z.val = 1 := congrArg Subtype.val (show g z = 1 from hz)
    exact ⟨⟨z.val,he⟩,rfl⟩
  have onto : Function.Surjective g := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨⟨x,hy⟩,rfl⟩
  have e : {z : H | f z.val = 1} = (g.ker : Set H) :=
    Set.ext (fun z => by
      change (g z).val = (1 : D).val ↔ g z = 1
      exact Subtype.ext_iff.symm)
  change GuideAt H pr {z : H | f z.val = 1}
  rw [e]
  exact guideAt_solvable tests g onto


/-- One fiber over commuting shadows with solvable kernel. No shadow
minimality is required. The solvable tests are taken as input. -/
theorem solvable_fiber [Finite ι] [∀ i, Fact (pr i).Prime]
    (hinj : Function.Injective pr) (tests : SolvableTests pr)
    (f : G →* Q) (hf : Function.Surjective f) [Group.IsSolvable f.ker]
    (P R : (i : ι) → Sylow (pr i) G) (x : G) (a : ι → f.ker)
    (hc : Pairwise fun i j => ∀ u v : Q, u ∈ shadow f (P i) (R i) x →
      v ∈ shadow f (P j) (R j) x → Commute u v) :
    ∃ b : f.ker, ∀ i, ∃ h ∈ (P i).toSubgroup,
      hit (P i) (R i) (b.val * x) ≤ hit (P i) (R i) (h * ((a i).val * x)) := by
  have : Finite Q := Finite.of_surjective f hf
  let J := fun i => shadow f (P i) (R i) x
  have hp (i : ι) : IsPGroup (pr i) (J i) := ((P i).isPGroup.map f).to_inf_left
  obtain ⟨D, hd, hD, hsub⟩ := nilpotent_join hinj J hp hc
  let H := D.comap f
  let Y := fun i => x • R i
  choose L hl using fun i => preimage_sylow f (P i) D
    (fun Z z hz => (hsub i Z z hz).1)
  choose T ht using fun i => preimage_sylow f (Y i) D
    (fun Z z hz => (hsub i Z z hz).2)
  have hk : f.ker ≤ H := by
    intro z hz
    change f z ∈ D
    rw [show f z = 1 from hz]
    exact D.one_mem
  let t := fun i => (⟨(a i).val, hk (a i).property⟩ : H)
  obtain ⟨b,hb,h⟩ := guideAt_preimage tests f hf D L T t
  refine ⟨⟨b.val,hb⟩, fun i => ?_⟩
  obtain ⟨v,hv,hle⟩ := h i
  rw [hl] at hv
  refine ⟨v.val, hv, ?_⟩
  have he : hit (P i) (R i) (b.val * x) ≤ H := by
    intro z hz
    have hsf := hit_maps_le f (P i) (R i) (b.val * x)
      (show f z ∈ _ from ⟨z,hz,rfl⟩)
    rw [shadow_eq_of_map_eq f (P i) (R i) (y := x)
      (by rw [map_mul, show f b.val = 1 from hb, one_mul])] at hsf
    exact hD i hsf
  have hle' := Subgroup.map_mono (f := H.subtype) hle
  rw [hit_on_subgroup H _ _ _ _ (hl i) (ht i),
      hit_on_subgroup H _ _ _ _ (hl i) (ht i)] at hle'
  have shift (w : H) : hit (P i) (Y i) w.val = hit (P i) (R i) (w.val * x) := by
    rw [hit,hit,mul_smul]
  rw [shift b, inf_eq_left.mpr he, shift (v * t i)] at hle'
  rw [← mul_assoc]
  exact hle'.trans inf_le_left

/-- A solvable kernel presents no further obstruction once minima of
distinct primes commute in the quotient, subject to the local tests. -/
theorem guide_of_commuting_minima [Finite ι] [∀ i, Fact (pr i).Prime]
    (hinj : Function.Injective pr) (tests : SolvableTests pr)
    (f : G →* Q) (hf : Function.Surjective f) [Group.IsSolvable f.ker]
    (top : Guide Q pr)
    (hc : Pairwise fun i j => ∀ z ∈ active (pr i) Q, ∀ w ∈ active (pr j) Q, Commute z w) :
    Guide G pr := by
  have : Finite Q := Finite.of_surjective f hf
  refine guide_lift f hf top ?_
  intro P R x hm a
  let J := fun i => shadow f (P i) (R i) x
  have ha (i : ι) : J i ≤ active (pr i) Q := by
    apply minimal_le_active ((P i).mapSurjective hf) ((R i).mapSurjective hf)
    refine ⟨⟨f x, (shadow_eq_hit f hf (P i) (R i) x).symm⟩, ?_⟩
    rintro _ ⟨q,rfl⟩ h
    obtain ⟨y,rfl⟩ := hf q
    rw [← shadow_eq_hit] at h ⊢
    exact (hm i).2 ⟨y,rfl⟩ h
  exact solvable_fiber hinj tests f hf P R x a
    (fun i j hn u v hu hv => hc hn _ (ha i hu) _ (ha j hv))

/-- Choose a lift of a quotient point that aligns the two restricted Sylows.
It is chosen independently of any subsequent test subgroup in the left Sylow. -/
theorem align_fiber (f : G →* Q) (P R : Sylow p G) (x : G) :
    ∃ y : G, f y = f x ∧ ∀ t : G, f t ∈ shadow f P R x →
      (t ∈ P.toSubgroup ↔ t ∈ (y • R).toSubgroup) := by
  obtain ⟨a,ha,hm⟩ := align_in_kernel f P (x • R)
  let y := a⁻¹ * x
  have hy : f y = f x := by
    rw [show y = a⁻¹ * x from rfl, map_mul, map_inv, show f a = 1 from ha, inv_one, one_mul]
  let W := (shadow f P R x).comap f
  have hk : f.ker ≤ W := by
    intro u hu
    change f u ∈ shadow f P R x
    rw [show f u = 1 from hu]
    exact Subgroup.one_mem _
  obtain ⟨L,hL⟩ := local_sylow f P W hk (fun w => w.property.1)
  have hsub : L.toSubgroup ≤ (y • R).toSubgroup.comap W.subtype := by
    rw [hL]
    intro u hu
    have h1 := hm u.val hu u.property.2
    change u.val ∈ ((a⁻¹ * x) • R).toSubgroup
    rw [mul_smul]
    exact ⟨_, h1, show a⁻¹ * (a * u.val * a⁻¹) * a⁻¹⁻¹ = u.val by group⟩
  have he := L.maximal_isPGroup.eq_of_ge
    ((y • R).isPGroup.comap_of_injective W.subtype W.subtype_injective) hsub
  rw [hL] at he
  refine ⟨y,hy,fun t ht => ?_⟩
  change (⟨t,ht⟩ : W) ∈ P.toSubgroup.comap W.subtype ↔
    (⟨t,ht⟩ : W) ∈ (y • R).toSubgroup.comap W.subtype
  rw [he]

/-- The exact dependence of a kernel adjustment on the chosen shadow. -/
theorem fiber_identity (f : G →* Q) (P R : Sylow p G) (x : G) :
    ∃ y : G, f y = f x ∧ ∀ a ∈ f.ker,
      hit P R (a * y) = hit P P a ⊓ (shadow f P R x).comap f := by
  obtain ⟨y,hy,he⟩ := align_fiber f P R x
  refine ⟨y,hy,fun a ha => ?_⟩
  have hf : f (a * y) = f x := by rw [map_mul, show f a = 1 from ha, one_mul, hy]
  have hi (t : G) : f (a * t * a⁻¹) = f t := by
    rw [map_mul, map_mul, map_inv, show f a = 1 from ha, inv_one, one_mul, mul_one]
  apply le_antisymm
  · intro u hu
    have hr : f u ∈ shadow f P R x := by
      rw [← shadow_eq_of_map_eq f P R hf]
      exact hit_maps_le f P R _ ⟨u,hu,rfl⟩
    have hu' := hu.2
    rw [mul_smul] at hu'
    obtain ⟨t,ht,h⟩ : ∃ t ∈ (y • R).toSubgroup, a * t * a⁻¹ = u := hu'
    refine ⟨⟨hu.1, t, (he t ?_).mpr ht, h⟩,hr⟩
    rwa [← hi, h]
  · rintro u ⟨⟨hu,hu'⟩,hr⟩
    obtain ⟨t,ht,h⟩ : ∃ t ∈ P.toSubgroup, a * t * a⁻¹ = u := hu'
    refine ⟨hu,?_⟩
    rw [mul_smul]
    exact ⟨t, (he t (by rw [← hi, h]; exact hr)).mp ht, h⟩

omit [Finite G] in
theorem card_on_image (f : G →* Q) (U : Subgroup G) :
    Nat.card U = Nat.card (U ⊓ f.ker : Subgroup G) * Nat.card (U.map f) := by
  have he : (f.comp U.subtype).ker.map U.subtype = U ⊓ f.ker := by
    apply le_antisymm
    · rintro _ ⟨u,h,rfl⟩
      exact ⟨u.property,h⟩
    rintro u ⟨h,k⟩
    exact ⟨⟨u,h⟩,k,rfl⟩
  have h := Subgroup.card_ker_mul_card_range (f.comp U.subtype)
  rw [← Subgroup.card_map_of_injective (K := (f.comp U.subtype).ker)
       U.subtype_injective, he, MonoidHom.range_comp, Subgroup.subtype_range] at h
  exact h.symm

omit [Finite G] in
theorem card_on_preimage (f : G →* Q) (U : Subgroup G) (J : Subgroup Q) :
    Nat.card (U ⊓ J.comap f : Subgroup G) =
      Nat.card (U ⊓ f.ker : Subgroup G) * Nat.card (U.map f ⊓ J : Subgroup Q) := by
  have h1 : (U ⊓ J.comap f : Subgroup G) ⊓ f.ker = U ⊓ f.ker := by
    have h : f.ker ≤ J.comap f := by
      intro u hu
      change f u ∈ J
      rw [show f u = 1 from hu]
      exact J.one_mem
    rw [inf_assoc, inf_eq_right.mpr h]
  have h2 : (U ⊓ J.comap f : Subgroup G).map f = U.map f ⊓ J := by
    apply le_antisymm
    · rintro _ ⟨u,⟨h,k⟩,rfl⟩
      exact ⟨⟨u,h,rfl⟩,k⟩
    rintro _ ⟨⟨u,h,rfl⟩,k⟩
    exact ⟨u,⟨h,k⟩,rfl⟩
  rw [card_on_image f (U ⊓ J.comap f),h1,h2]

/-- The factor inside the kernel does not depend on the quotient point. -/
theorem fiber_card (f : G →* Q) (P R : Sylow p G) (x : G) :
    ∃ y : G, f y = f x ∧ ∀ a ∈ f.ker, ∀ H : Subgroup G,
      Nat.card (H ⊓ hit P R (a * y) : Subgroup G) =
        Nat.card (H ⊓ hit P P a ⊓ f.ker : Subgroup G) *
          Nat.card ((H ⊓ hit P P a : Subgroup G).map f ⊓ shadow f P R x : Subgroup Q) := by
  obtain ⟨y,hy,he⟩ := fiber_identity f P R x
  refine ⟨y,hy,fun a ha H => ?_⟩
  rw [he a ha,← inf_assoc,card_on_preimage]

/-- A size test against any fixed subgroup passes to the quotient. The
factor from the kernel is the same at both points. An independent left
multiplier in the quotient lifts to a multiplier in the left Sylow. -/
theorem transport_fiber_card (f : G →* Q) (hf : Function.Surjective f)
    (P R : Sylow p G) (H : Subgroup G) (hH : H ≤ P.toSubgroup) (t : G) :
    ∃ B : Subgroup Q, B ≤ (P.mapSurjective hf).toSubgroup ∧
      ∀ x : G, ∀ v ∈ (P.mapSurjective hf).toSubgroup,
        Nat.card (B ⊓ hit (P.mapSurjective hf) (R.mapSurjective hf) (v * f x) :
          Subgroup Q) ≤
        Nat.card (B ⊓ hit (P.mapSurjective hf) (R.mapSurjective hf) (f t) :
          Subgroup Q) →
        ∃ b ∈ f.ker, ∃ h ∈ P.toSubgroup,
          Nat.card (H ⊓ hit P R (h * (b * x)) : Subgroup G) ≤
          Nat.card (H ⊓ hit P R t : Subgroup G) := by
  obtain ⟨y,hy,he⟩ := fiber_card f P R t
  let a := t * y⁻¹
  have ha : a ∈ f.ker := by
    change f (t * y⁻¹) = 1
    rw [map_mul,map_inv,hy,mul_inv_cancel]
  have hat : a * y = t := inv_mul_cancel_right _ _
  let B := (H ⊓ hit P P a : Subgroup G).map f
  refine ⟨B, Subgroup.map_mono (inf_le_left.trans hH), ?_⟩
  rintro x _ ⟨h,hh,rfl⟩ htest
  obtain ⟨z,hz,hcard⟩ := fiber_card f P R (h * x)
  have hsmall := Nat.mul_le_mul_left (Nat.card (H ⊓ hit P P a ⊓ f.ker : Subgroup G))
     htest
  change Nat.card (H ⊓ hit P P a ⊓ f.ker : Subgroup G) *
        Nat.card ((H ⊓ hit P P a : Subgroup G).map f ⊓
          hit (P.mapSurjective hf) (R.mapSurjective hf) (f h * f x) : Subgroup Q) ≤
      Nat.card (H ⊓ hit P P a ⊓ f.ker : Subgroup G) *
        Nat.card ((H ⊓ hit P P a : Subgroup G).map f ⊓
          hit (P.mapSurjective hf) (R.mapSurjective hf) (f t) : Subgroup Q) at hsmall
  rw [← map_mul, ← shadow_eq_hit f hf, ← shadow_eq_hit f hf,
      ← hcard a ha H, ← he a ha H, hat] at hsmall
  let b := h⁻¹ * (a * z) * x⁻¹
  have hb : b ∈ f.ker := by
    change f (h⁻¹ * (a * z) * x⁻¹) = 1
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,show f a = 1 from ha,hz,map_mul]
    group
  refine ⟨b,hb,h,hh,?_⟩
  rwa [show h * (b * x) = a * z by dsimp [b]; group]

/- ## Auxiliary tests at two (sections 96 and 99)

An orbit of a finite group E is represented by a subgroup C, with the point
vC represented by v. This also encodes stabilizers for nonfaithful actions.
-/

variable {E F : Type} [Group E] [Group F]

/-- Frattini's argument for the Sylow intersection with the kernel. -/
theorem restrict_normalizer (f : G →* Q) (hf : Function.Surjective f)
    (P : Sylow p G) :
    let D := P.toSubgroup ⊓ f.ker
    let W := Subgroup.normalizer (D : Set G)
    P.toSubgroup ≤ W ∧ Function.Surjective (f.comp W.subtype) := by
  intro D W
  refine ⟨le_trans (le_inf Subgroup.le_normalizer Subgroup.le_normalizer_of_normal)
    Subgroup.inf_normalizer_le_normalizer_inf, ?_⟩
  obtain ⟨T,hT⟩ := local_sylow f P f.ker le_rfl (by
    intro w
    rw [show f w = 1 from w.property]
    exact Subgroup.one_mem _)
  have h := Sylow.normalizer_sup_eq_top T
  change T.toSubgroup = P.toSubgroup.subgroupOf f.ker at hT
  rw [hT, Subgroup.subgroupOf_map_subtype] at h
  change W ⊔ f.ker = ⊤ at h
  have e := congrArg (Subgroup.map f) h
  rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff f.ker).mpr le_rfl, sup_bot_eq,
    Subgroup.map_top, MonoidHom.range_eq_top.mpr hf] at e
  rwa [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.subtype_range]

/-- Disjointness of the kernel from a Sylow is the required order test. -/
theorem kernel_coprime (f : G →* Q) (P : Sylow p G)
    (h : ∀ g ∈ P.toSubgroup, f g = 1 → g = 1) : ¬p ∣ Nat.card f.ker := by
  obtain ⟨T,hT⟩ := local_sylow f P f.ker le_rfl (by
    intro w
    rw [show f w = 1 from w.property]
    exact Subgroup.one_mem _)
  have ht : T.toSubgroup = ⊥ := by
    rw [hT]
    exact eq_bot_iff.mpr fun u hu => Subtype.ext (h u.val hu u.property)
  have hk := T.not_dvd_index
  rwa [ht, Subgroup.index_bot] at hk

/-- Divide a normal Sylow intersection out of the domain. The quotient
remains an extension with kernel of order prime to p. -/
theorem quotient_cover (f : G →* Q) (hf : Function.Surjective f)
    (P : Sylow p G) (D : Subgroup G) [D.Normal] (hd : D = P.toSubgroup ⊓ f.ker) :
    let q := QuotientGroup.mk' D
    ∃ u : G ⧸ D →* Q, Function.Surjective u ∧ ¬p ∣ Nat.card u.ker ∧ u.comp q = f := by
  intro q
  have hk : D ≤ f.ker := hd.le.trans inf_le_right
  let u := QuotientGroup.lift D f hk
  refine ⟨u, fun y => ?_, ?_, rfl⟩
  · obtain ⟨g,rfl⟩ := hf y
    exact ⟨q g,rfl⟩
  apply kernel_coprime u (P.mapSurjective (QuotientGroup.mk'_surjective D))
  rintro _ ⟨g,hg,rfl⟩ h
  change g ∈ (QuotientGroup.mk' D).ker
  rw [QuotientGroup.ker_mk',hd]
  exact ⟨hg,h⟩

omit [Finite G] in
/-- Intersection in the quotient when one subgroup contains the kernel. -/
theorem map_meet (q : E →* F) (L C : Subgroup E) (h : q.ker ≤ L) :
    (L ⊓ C : Subgroup E).map q = L.map q ⊓ C.map q := by
  refine le_antisymm (le_inf (Subgroup.map_mono inf_le_left)
    (Subgroup.map_mono inf_le_right)) ?_
  rintro _ ⟨he,u,hu,rfl⟩
  have hl : u ∈ (L.map q).comap q := he
  rw [Subgroup.comap_map_eq_self h] at hl
  exact ⟨u,⟨hl,hu⟩,rfl⟩

def conjSub (x : G) (C : Subgroup G) : Subgroup G :=
  C.map (MulAut.conj x).toMonoidHom

omit [Finite G] in
theorem mem_conjSub {x y : G} {C : Subgroup G} :
    x ∈ conjSub y C ↔ y⁻¹ * x * y ∈ C := by
  constructor
  · rintro ⟨t,ht,e⟩
    change y * t * y⁻¹ = x at e
    rwa [show y⁻¹ * x * y = t by rw [← e]; group]
  intro h
  refine ⟨_,h,?_⟩
  change y * (y⁻¹ * x * y) * y⁻¹ = x
  group

omit [Finite G] in
theorem map_conjSub (f : G →* Q) (x : G) (C : Subgroup G) :
    (conjSub x C).map f = conjSub (f x) (C.map f) := by
  unfold conjSub
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1
  ext
  simp [MulAut.conj_apply]

/-- Stabilizer of a left coset for the conjugation action. No normality
of U in G is required. -/
def cosetFix (u : E →* G) (U : Subgroup G)
    (hu : ∀ x, u x ∈ Subgroup.normalizer (U : Set G)) (a : G) : Subgroup E where
  carrier := {x | a⁻¹ * u x * a * (u x)⁻¹ ∈ U}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change a⁻¹ * u (x * y) * a * (u (x * y))⁻¹ ∈ U
    have h := U.mul_mem hx ((Subgroup.mem_normalizer_iff.mp (hu x) _).mp hy)
    rw [map_mul,show a⁻¹ * (u x * u y) * a * (u x * u y)⁻¹ =
      (a⁻¹ * u x * a * (u x)⁻¹) * (u x * (a⁻¹ * u y * a * (u y)⁻¹) * (u x)⁻¹)
      by group]
    exact h
  inv_mem' {x} hx := by
    change a⁻¹ * u x⁻¹ * a * (u x⁻¹)⁻¹ ∈ U
    rw [map_inv,show a⁻¹ * (u x)⁻¹ * a * ((u x)⁻¹)⁻¹ =
       (u x)⁻¹ * (a⁻¹ * u x * a * (u x)⁻¹)⁻¹ * u x by group]
    exact (Subgroup.mem_normalizer_iff''.mp (hu x) _).mp (U.inv_mem hx)

omit [Finite G] in
theorem cosetFix_conj (u : E →* G) (U : Subgroup G)
    (hu : ∀ x, u x ∈ Subgroup.normalizer (U : Set G)) (a : G) (w : E) :
    conjSub w (cosetFix u U hu a) = cosetFix u U hu (u w * a * (u w)⁻¹) := by
  ext t
  rw [mem_conjSub]
  let b := u w * a * (u w)⁻¹
  change a⁻¹ * u (w⁻¹ * t * w) * a * (u (w⁻¹ * t * w))⁻¹ ∈ U ↔
    b⁻¹ * u t * b * (u t)⁻¹ ∈ U
  rw [map_mul, map_mul, map_inv, show
    a⁻¹ * ((u w)⁻¹ * u t * u w) * a * ((u w)⁻¹ * u t * u w)⁻¹ =
    (u w)⁻¹ * (b⁻¹ * u t * b * (u t)⁻¹) * u w by dsimp [b]; group]
  exact (Subgroup.mem_normalizer_iff''.mp (hu w) _).symm

omit [Finite G] in
theorem cosetFix_test (f : G →* Q) (P : Sylow 2 G) (a : G) (ha : a ∈ f.ker)
    (s : G) (hs : s ∈ P.toSubgroup) :
    a⁻¹ * s * a * s⁻¹ ∈ (P.toSubgroup ⊓ f.ker : Subgroup G) ↔ s ∈ hit P P a := by
  constructor
  · intro h
    have hm := P.toSubgroup.mul_mem h.1 hs
    rw [inv_mul_cancel_right] at hm
    exact ⟨hs,_,hm,show a * (a⁻¹ * s * a) * a⁻¹ = s by group⟩
  rintro ⟨_,t,ht,e⟩
  change a * t * a⁻¹ = s at e
  refine ⟨P.toSubgroup.mul_mem ?_ (P.toSubgroup.inv_mem hs),?_⟩
  · rwa [show a⁻¹ * s * a = t by rw [← e]; group]
  change f (a⁻¹ * s * a * s⁻¹) = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,show f a = 1 from ha]
  group

/-- The part of the lifted Sylow fixing vC, projected to G. -/
def aux (π : E →* G) (L : Sylow 2 E) (C : Subgroup E) (v : E) : Subgroup G :=
  (L.toSubgroup ⊓ conjSub v C : Subgroup E).map π

def tested (π : E →* G) (L : Sylow 2 E) (C : Subgroup E) (P R : Sylow 2 G)
    (x : G) (v : E) : Subgroup G :=
  aux π L C v ⊓ hit P R x

omit [Finite G] in
theorem map_restrict (u : E →* G) (V : Subgroup E) (f : G →* Q) :
    V.map u ⊓ f.ker = (V ⊓ (f.comp u).ker : Subgroup E).map u := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨t,ht,rfl⟩,h⟩
    exact ⟨t,⟨ht,h⟩,rfl⟩
  rintro _ ⟨t,⟨ht,h⟩,rfl⟩
  exact ⟨⟨t,ht,rfl⟩,h⟩

omit [Finite G] in
/-- The stabilizer in the kernel changes by conjugation along the orbit.
No injectivity of u on L is needed for this equality. -/
theorem kernel_translate (u : E →* G) (f : G →* Q) (L : Sylow 2 E)
    (hd : (L.toSubgroup ⊓ (f.comp u).ker : Subgroup E).Normal)
    (K : Subgroup E) (w : E) :
    aux u L K w ⊓ f.ker = conjSub (u w) (aux u L K 1 ⊓ f.ker) := by
  unfold aux
  rw [map_restrict,map_restrict,← map_conjSub]
  congr 1
  rw [inf_right_comm, inf_right_comm _ (conjSub 1 K)]
  let D := L.toSubgroup ⊓ (f.comp u).ker
  have h : w ∈ Subgroup.normalizer (D : Set E) := by
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top _
  ext t
  change (t ∈ D ∧ t ∈ conjSub w K) ↔ t ∈ conjSub w (D ⊓ conjSub 1 K)
  rw [mem_conjSub, mem_conjSub]
  change _ ↔ w⁻¹ * t * w ∈ D ∧ w⁻¹ * t * w ∈ conjSub 1 K
  rw [mem_conjSub]
  simpa using and_congr (Subgroup.mem_normalizer_iff''.mp h t) (Iff.rfl :
    w⁻¹ * t * w ∈ K ↔ w⁻¹ * t * w ∈ K)

omit [Finite G] in
/-- After quotienting E by a subgroup inside L, the auxiliary groups are
exactly the images under f of the previous auxiliary groups. -/
theorem aux_quotient [Finite E] (u : E →* G) (f : G →* Q) (L : Sylow 2 E) (K : Subgroup E)
    (q : E →* F) (hq : Function.Surjective q) (hL : q.ker ≤ L.toSubgroup)
    (φ : F →* Q) (hφ : φ.comp q = f.comp u) (w : E) :
    aux φ (L.mapSurjective hq) (K.map q) (q w) = (aux u L K w).map f := by
  unfold aux
  change (L.toSubgroup.map q ⊓ conjSub (q w) (K.map q) : Subgroup F).map φ = _
  rw [← map_conjSub,← map_meet _ _ _ hL,Subgroup.map_map,hφ,Subgroup.map_map]

omit [Finite G] in
theorem aux_on_coset (π : E →* G) (f : G →* Q) (P : Sylow 2 G) (L : Sylow 2 E)
    (hL : L.toSubgroup.map π = P.toSubgroup)
    (C : Subgroup E) (v : E) (W : Subgroup E) (hl : L.toSubgroup ≤ W)
    (hu : ∀ w : W, π w ∈ Subgroup.normalizer ((P.toSubgroup ⊓ f.ker : Subgroup G) : Set G))
    (a : G) (ha : a ∈ f.ker) (w : W) :
    let u := π.comp W.subtype
    let K := (conjSub v C).subgroupOf W ⊓ cosetFix u (P.toSubgroup ⊓ f.ker) hu a
    aux u (L.subtype hl) K w =
      aux π L C (w.val * v) ⊓ hit P P (π w * a * (π w)⁻¹) := by
  intro u K
  let b := π w * a * (π w)⁻¹
  have hb : b ∈ f.ker := by
    change f (π w * a * (π w)⁻¹) = 1
    rw [map_mul,map_mul,map_inv,show f a = 1 from ha,mul_one,mul_inv_cancel]
  have he (t : W) : t ∈ conjSub w K ↔ t.val ∈ conjSub (w.val * v) C ∧
      t ∈ cosetFix u (P.toSubgroup ⊓ f.ker) hu b := by
    change t ∈ conjSub w K ↔ t.val ∈ conjSub (w.val * v) C ∧
      t ∈ cosetFix u (P.toSubgroup ⊓ f.ker) hu (u w * a * (u w)⁻¹)
    rw [← cosetFix_conj u _ hu a w, mem_conjSub, mem_conjSub, mem_conjSub]
    change ((w.val⁻¹ * t.val * w.val ∈ conjSub v C) ∧ _) ↔ _
    rw [mem_conjSub,show v⁻¹ * (w.val⁻¹ * t.val * w.val) * v =
      (w.val * v)⁻¹ * t.val * (w.val * v) by group]
    exact Iff.rfl
  have hp (z : E) (hz : z ∈ L.toSubgroup) : π z ∈ P.toSubgroup :=
    hL ▸ Subgroup.mem_map_of_mem π hz
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t,⟨ht,h⟩,rfl⟩
    exact ⟨⟨t.val,⟨ht,((he t).mp h).1⟩,rfl⟩,
      (cosetFix_test f P b hb (π t) (hp t ht)).mp ((he t).mp h).2⟩
  rintro _ ⟨⟨t,⟨ht,h⟩,rfl⟩,hs⟩
  exact ⟨⟨t,hl ht⟩,⟨ht,(he _).mpr ⟨h,(cosetFix_test f P b hb _ (hp t ht)).mpr hs⟩⟩,rfl⟩

omit [Finite G] in
theorem map_indicator (f : G →* Q) (U : Subgroup G) (J : Subgroup Q) :
    (U ⊓ J.comap f : Subgroup G).map f = U.map f ⊓ J ∧
    U ⊓ J.comap f ⊓ f.ker = U ⊓ f.ker := by
  constructor
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨t,⟨h,k⟩,rfl⟩
      exact ⟨⟨t,h,rfl⟩,k⟩
    rintro _ ⟨⟨t,h,rfl⟩,k⟩
    exact ⟨t,⟨h,k⟩,rfl⟩
  rw [inf_assoc,inf_eq_right.mpr (J.ker_le_comap f)]

/-- Restrict the auxiliary extensions to solvable odd kernels when
the normalizers used for passage to the quotient permit it. -/
inductive Covers
  | odd
  | solvable

def Covers.allows (mode : Covers) (T : Type) [Group T] : Prop :=
  match mode with
  | .odd => ¬2 ∣ Nat.card T
  | .solvable => ¬2 ∣ Nat.card T ∧ Group.IsSolvable T

def smallNormalizer (f : G →* Q) (P : Sylow 2 G) :=
  f.ker ⊓ Subgroup.normalizer ((P.toSubgroup ⊓ f.ker : Subgroup G) : Set G)

def control (f : G →* Q) : Prop :=
  ∀ P : Sylow 2 G, Group.IsSolvable (smallNormalizer f P)

def Covers.permits (mode : Covers) (f : G →* Q) : Prop :=
  match mode with
  | .odd => True
  | .solvable => control f

omit [Finite G] in
theorem covers_identity (mode : Covers) (G : Type) [Group G] :
    mode.allows (MonoidHom.id G).ker := by
  rw [(MonoidHom.ker_eq_bot_iff _).mpr Function.injective_id]
  have ho : ¬2 ∣ Nat.card (⊥ : Subgroup G) := by rw [Subgroup.card_bot]; decide
  cases mode with
  | odd => exact ho
  | solvable => exact ⟨ho,inferInstance⟩

omit [Finite G] in
theorem covers_transfer (mode : Covers) {f : G →* Q} {T U : Type} [Group T] [Group U]
    (hm : mode.permits f) (ha : mode.allows T) (ho : ¬2 ∣ Nat.card U)
    (hs : Group.IsSolvable T → control f → Group.IsSolvable U) : mode.allows U := by
  cases mode with
  | odd => exact ho
  | solvable =>
    change ¬2 ∣ Nat.card T ∧ Group.IsSolvable T at ha
    exact ⟨ho,hs ha.2 hm⟩

omit [Finite G] in
theorem transfer_solvable {Y : Type} [Group Y]
    (f : G →* Q) (P : Sylow 2 G) (π : E →* G) (W : Subgroup E)
    (q : W →* Y) (hq : Function.Surjective q) (φ : Y →* Q)
    (hc : φ.comp q = f.comp (π.comp W.subtype))
    (hu : ∀ w : W, π w ∈ Subgroup.normalizer ((P.toSubgroup ⊓ f.ker : Subgroup G) : Set G))
    (hs : Group.IsSolvable π.ker) (hn : control f) : Group.IsSolvable φ.ker := by
  let u := π.comp W.subtype
  let H := (φ.comp q).ker
  have hf (x : H) : u x.val ∈ smallNormalizer f P := by
    refine ⟨?_,hu x.val⟩
    change f.comp u x.val = 1
    rw [show f.comp u = φ.comp q from hc.symm]
    exact x.property
  let t := (u.comp H.subtype).codRestrict (smallNormalizer f P) hf
  have ht : Group.IsSolvable t.ker := by
    let m : t.ker →* π.ker := (W.subtype.comp (H.subtype.comp t.ker.subtype)).codRestrict
      π.ker fun x => congrArg Subtype.val (show t x.val = 1 from x.property)
    have hi : Function.Injective m :=
      fun _ _ he => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.val) he)))
    exact Group.isSolvable_of_isSolvable_injective hi
  have : Group.IsSolvable (smallNormalizer f P) := hn P
  have : Group.IsSolvable H := Group.isSolvable_of_ker_le_range t.ker.subtype t
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  let a := (q.comp H.subtype).codRestrict φ.ker (fun w => w.property)
  have ha : Function.Surjective a := by
    rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := hq y
    exact ⟨⟨w,hy⟩,rfl⟩
  exact Group.isSolvable_of_surjective ha

/-- The normalizer test of (150)–(152). A single quotient test transports
the initial pair. At *every* new quotient pair there is a lift with the
prescribed image and with a conjugate intersection in the kernel. -/
theorem aux_transfer [Finite E]
    (f : G →* Q) (hf : Function.Surjective f) (P R : Sylow 2 G)
    (π : E →* G) (hπ : Function.Surjective π) (L : Sylow 2 E)
    (hL : L.toSubgroup.map π = P.toSubgroup)
    (C : Subgroup E) (t : G) (v : E) :
    ∃ (A : Type) (_ : Group A) (_ : Finite A) (φ : A →* Q)
      (T : Sylow 2 A) (Z : Subgroup A),
      Function.Surjective φ ∧ ¬2 ∣ Nat.card φ.ker ∧
      (Group.IsSolvable π.ker → control f → Group.IsSolvable φ.ker) ∧
      T.toSubgroup.map φ = (P.mapSurjective hf).toSubgroup ∧
      (tested π L C P R t v).map f =
        tested φ T Z (P.mapSurjective hf) (R.mapSurjective hf) (f t) 1 ∧
      ∀ (x : G) (z : A), ∃ (b : f.ker) (v' : E) (k : G),
        (tested π L C P R (b.val * x) v').map f =
          tested φ T Z (P.mapSurjective hf) (R.mapSurjective hf) (f x) z ∧
        tested π L C P R (b.val * x) v' ⊓ f.ker =
          conjSub k (tested π L C P R t v ⊓ f.ker) := by
  let D := L.toSubgroup ⊓ (f.comp π).ker
  let W := Subgroup.normalizer (D : Set E)
  let u := π.comp W.subtype
  obtain ⟨hl,hs⟩ := restrict_normalizer (f.comp π) (hf.comp hπ) L
  let S := L.subtype hl
  let M := D.subgroupOf W
  have hn : M.Normal := Subgroup.normal_in_normalizer
  have hd : M = S.toSubgroup ⊓ (f.comp u).ker := by rfl
  let q := QuotientGroup.mk' M
  have hq := QuotientGroup.mk'_surjective M
  obtain ⟨φ,hφ,hodd,hcomp⟩ := quotient_cover (f.comp u) hs S M hd
  have hlq : q.ker ≤ S.toSubgroup := by
    rw [show q.ker = M from QuotientGroup.ker_mk' M,hd]
    exact inf_le_left
  let T := S.mapSurjective hq
  have hT : T.toSubgroup.map φ = (P.mapSurjective hf).toSubgroup := by
    change (S.toSubgroup.map q).map φ = P.toSubgroup.map f
    rw [Subgroup.map_map,hcomp,← Subgroup.map_map]
    change ((L.toSubgroup.subgroupOf W).map (π.comp W.subtype)).map f = _
    rw [← Subgroup.map_map,Subgroup.subgroupOf_map_subtype,inf_eq_left.mpr hl,hL]
  have hD : D.map π = P.toSubgroup ⊓ f.ker := by
    rw [← hL,map_restrict]
  have hu (w : W) :
      π w ∈ Subgroup.normalizer ((P.toSubgroup ⊓ f.ker : Subgroup G) : Set G) := by
    rw [← hD]
    exact Subgroup.le_normalizer_map π ⟨w,w.property,rfl⟩
  obtain ⟨y,hy,hfix⟩ := fiber_identity f P R t
  let a := t * y⁻¹
  have ha : a ∈ f.ker := by
    change f (t * y⁻¹) = 1
    rw [map_mul,map_inv,hy,mul_inv_cancel]
  let K := (conjSub v C).subgroupOf W ⊓ cosetFix u (P.toSubgroup ⊓ f.ker) hu a
  have hk (w : W) : aux u S K w =
      aux π L C (w.val * v) ⊓ hit P P (π w * a * (π w)⁻¹) :=
    aux_on_coset π f P L hL C v W hl hu a ha w
  let Z := K.map q
  have he (w : W) : aux φ T Z (q w) = (aux u S K w).map f :=
    aux_quotient u f S K q hq hlq φ hcomp w
  have ht : tested π L C P R t v =
      aux u S K 1 ⊓ (shadow f P R t).comap f := by
    have hm := hfix a ha
    rw [show a * y = t from inv_mul_cancel_right _ _] at hm
    rw [tested,hm,← inf_assoc,hk]
    simp
  refine ⟨W ⧸ M,inferInstance,inferInstance,φ,T,Z,hφ,hodd,transfer_solvable f P π W q hq φ hcomp hu,
    hT,?_,?_⟩
  · have h1 := he 1
    rw [map_one] at h1
    rw [ht,(map_indicator _ _ _).1,tested,h1,shadow_eq_hit f hf]
  intro x z
  obtain ⟨w,rfl⟩ := hq z
  obtain ⟨y',hy',hfix'⟩ := fiber_identity f P R x
  let a' := π w * a * (π w)⁻¹
  have ha' : a' ∈ f.ker := by
    change f (π w * a * (π w)⁻¹) = 1
    rw [map_mul,map_mul,map_inv,show f a = 1 from ha,mul_one,mul_inv_cancel]
  let b := a' * y' * x⁻¹
  have hb : b ∈ f.ker := by
    change f (a' * y' * x⁻¹) = 1
    rw [map_mul,map_mul,map_inv,show f a' = 1 from ha',hy',one_mul,mul_inv_cancel]
  have ht' : tested π L C P R (b * x) (w.val * v) =
      aux u S K w ⊓ (shadow f P R x).comap f := by
    rw [show b * x = a' * y' from inv_mul_cancel_right _ _,
      tested,hfix' a' ha',← inf_assoc,hk]
  refine ⟨⟨b,hb⟩,w.val * v,u w,?_,?_⟩
  · change (tested π L C P R (b * x) (w.val * v)).map f = _
    rw [ht',(map_indicator _ _ _).1,tested,he,shadow_eq_hit f hf]
  change tested π L C P R (b * x) (w.val * v) ⊓ _ = _
  rw [ht',ht,(map_indicator _ _ _).2,(map_indicator _ _ _).2]
  exact kernel_translate u f S (hd ▸ hn) K w

/-- A restriction on the tested subgroup which is invariant under
conjugation and inherited by subgroups. -/
def Hereditary (A : Subgroup G → Prop) : Prop :=
  ∀ {H K : Subgroup G} (k : G), H ≤ conjSub k K → A K → A H

/-- Add an optional disjointness test at one step of the series (148). -/
def pass (f : G →* Q) (erase : Prop) (A : Subgroup Q → Prop)
    (H : Subgroup G) : Prop :=
  A (H.map f) ∧ (erase → H ⊓ f.ker = ⊥)

omit [Finite G] in
theorem under_hereditary {A : Subgroup G → Prop} (h : Hereditary A)
    {H K : Subgroup G} (hle : H ≤ K) (hk : A K) : A H := by
  refine h 1 ?_ hk
  intro t ht
  rw [mem_conjSub]
  simpa using hle ht

omit [Finite G] in
theorem hereditary_pass (f : G →* Q) (erase : Prop)
    {A : Subgroup Q → Prop} (h : Hereditary A) : Hereditary (pass f erase A) := by
  intro H K k hl hk
  refine ⟨h (f k) ?_ hk.1,fun he => eq_bot_iff.mpr ?_⟩
  · rw [← map_conjSub]
    exact Subgroup.map_mono hl
  rintro t ⟨ht,ht'⟩
  have ht'' : k⁻¹ * t * k ∈ f.ker := by
    change f (k⁻¹ * t * k) = 1
    rw [map_mul,map_mul,map_inv,show f t = 1 from ht',mul_one,inv_mul_cancel]
  have hm : k⁻¹ * t * k ∈ (K ⊓ f.ker : Subgroup G) :=
    ⟨mem_conjSub.mp (hl ht),ht''⟩
  rw [hk.2 he,Subgroup.mem_bot] at hm
  change t = 1
  rw [show t = k * (k⁻¹ * t * k) * k⁻¹ by group,hm,mul_one,mul_inv_cancel]

omit [Finite G] in
theorem card_conjSub (H : Subgroup G) (k : G) :
    Nat.card (conjSub k H) = Nat.card H :=
  Subgroup.card_map_of_injective (MulAut.conj k).injective

omit [Finite G] in
theorem tested_one (P R : Sylow 2 G) (x v : G) :
    tested (MonoidHom.id G) P ⊤ P R x v = hit P R x := by
  refine inf_eq_right.mpr ?_
  intro t ht
  exact ⟨t,⟨ht.1,mem_conjSub.mpr (Subgroup.mem_top _)⟩,rfl⟩

omit [Finite G] in
/-- Moving the auxiliary point along with the target, as in (153). -/
theorem tested_move (P R : Sylow 2 G) (π : E →* G) (L : Sylow 2 E)
    (hL : L.toSubgroup.map π = P.toSubgroup) (C : Subgroup E)
    (x t k : G) (hk : k ∈ P.toSubgroup) (v : E)
    (h : hit P R x ≤ hit P R (k * t)) :
    ∃ v' : E, tested π L C P R x v' ≤ conjSub k (tested π L C P R t v) := by
  have hl' : k ∈ L.toSubgroup.map π := by rwa [hL]
  obtain ⟨l,hl,rfl⟩ := hl'
  refine ⟨l * v,?_⟩
  rintro _ ⟨⟨z,⟨hz,hz'⟩,rfl⟩,hs⟩
  rw [mem_conjSub]
  refine ⟨⟨l⁻¹ * z * l,⟨L.toSubgroup.mul_mem
    (L.toSubgroup.mul_mem (L.toSubgroup.inv_mem hl) hz) hl,?_⟩,
    by rw [map_mul,map_mul,map_inv]⟩,?_⟩
  · change l⁻¹ * z * l ∈ conjSub v C
    rw [mem_conjSub,show v⁻¹ * (l⁻¹ * z * l) * v = (l * v)⁻¹ * z * (l * v) by group]
    exact mem_conjSub.mp hz'
  exact mem_conjSub.mp ((hit_mul_iff P R hk).mp (h hs))

def Optimum (A : Subgroup G → Prop) (d : G → E → Subgroup G) (t : G) (v : E) : Prop :=
  A (d t v) ∧ ∀ x w, A (d x w) → Nat.card (d t v) ≤ Nat.card (d x w)

omit [Finite G] [Group E] in
theorem exists_optimum {A : Subgroup G → Prop} {d : G → E → Subgroup G}
    (h : ∃ t v, A (d t v)) : ∃ t v, Optimum A d t v := by
  classical
  let V := fun n : ℕ => ∃ t v, A (d t v) ∧ n = Nat.card (d t v)
  have he : ∃ n, V n := by
    obtain ⟨t,v,ht⟩ := h
    exact ⟨_,t,v,ht,rfl⟩
  obtain ⟨t,v,ha,hn⟩ := Nat.find_spec he
  refine ⟨t,v,ha,fun x w hw => ?_⟩
  rw [← hn]
  exact Nat.find_min' he ⟨x,w,hw,rfl⟩

omit [Group E] in
theorem optimum_below {A : Subgroup G → Prop} {d : G → E → Subgroup G}
    (ha : Hereditary A) {t x : G} {v w : E} (ht : Optimum A d t v)
    (k : G) (h : d x w ≤ conjSub k (d t v)) : Optimum A d x w := by
  have hc := Subgroup.card_le_of_le h
  rw [card_conjSub] at hc
  exact ⟨ha k h ht.1,fun z y hy => hc.trans (ht.2 z y hy)⟩

omit [Finite G] [Group E] in
/-- The order comparison in (152). It suffices to compare the orders
of the two images because the kernel factors are conjugate. -/
theorem optimum_return {A : Subgroup Q → Prop} (f : G →* Q) {erase : Prop}
    {d : G → E → Subgroup G} {t x : G} {v w : E}
    (h : Optimum (pass f erase A) d t v) (k : G)
    (hk : d x w ⊓ f.ker = conjSub k (d t v ⊓ f.ker))
    (hA : A ((d x w).map f))
    (hc : Nat.card ((d x w).map f) ≤ Nat.card ((d t v).map f)) :
    Optimum (pass f erase A) d x w := by
  refine ⟨⟨hA,fun he => ?_⟩, fun z y hy => le_trans ?_ (h.2 z y hy)⟩
  · rw [hk,h.1.2 he,conjSub,Subgroup.map_bot]
  rw [card_on_image f (d x w),card_on_image f (d t v),hk,card_conjSub]
  exact Nat.mul_le_mul_left _ hc

def OddTargets (pr : ι → ℕ) (X Y : (i : ι) → Sylow (pr i) G) (t : ι → G)
    (x : G) : Prop :=
  ∀ i, ∃ h ∈ (X i).toSubgroup, hit (X i) (Y i) x ≤ hit (X i) (Y i) (h * t i)

/-- One orbit version of (149). The family indexed by ι will be the odd
primes. The guard B applies to the full intersection at two. -/
def Joint (pr : ι → ℕ) (A B : Subgroup G → Prop) (mode : Covers := .odd) : Prop :=
  ∀ (P R : Sylow 2 G) (E : Type) [Group E] [Finite E] (π : E →* G),
    Function.Surjective π → mode.allows π.ker →
    ∀ (L : Sylow 2 E), L.toSubgroup.map π = P.toSubgroup →
    ∀ (C : Subgroup E) (X Y : (i : ι) → Sylow (pr i) G) (t : ι → G),
      ∃ (x : G) (v : E), OddTargets pr X Y t x ∧
        Optimum A (tested π L C P R) x v ∧ B (hit P R x)

/-- The identity cover with the one-point orbit. -/
theorem joint_one {mode : Covers} {A B : Subgroup G → Prop} (hj : Joint pr A B mode)
    (P R : Sylow 2 G) (X Y : (i : ι) → Sylow (pr i) G) (t : ι → G) :
    ∃ x, OddTargets pr X Y t x ∧ A (hit P R x) ∧
      (∀ y, A (hit P R y) → Nat.card (hit P R x) ≤ Nat.card (hit P R y)) ∧
      B (hit P R x) := by
  have hc := covers_identity mode G
  obtain ⟨x,v,ho,h,hb⟩ := hj P R G (MonoidHom.id G) Function.surjective_id hc P
    (by rw [Subgroup.map_id]) ⊤ X Y t
  refine ⟨x,ho,?_,fun y hy => ?_,hb⟩
  · simpa only [tested_one] using h.1
  simpa only [tested_one] using h.2 y 1 (by rwa [tested_one])

/-- Use the quotient assertion once, retaining an optimal auxiliary pair
in the selected fiber and transporting all the odd targets to it. -/
theorem joint_position [Finite E] [∀ i, Fact (pr i).Prime]
    (f : G →* Q) (hf : Function.Surjective f)
    {mode : Covers} {A B : Subgroup Q → Prop} (hj : Joint pr A B mode) (erase : Prop)
    (P R : Sylow 2 G) (π : E →* G) (hπ : Function.Surjective π)
    (L : Sylow 2 E) (hL : L.toSubgroup.map π = P.toSubgroup)
    (C : Subgroup E) (X Y : (i : ι) → Sylow (pr i) G) (t : ι → G)
    (hc : mode.allows π.ker) (hmode : mode.permits f)
    (hfeas : ∃ r v, pass f erase A (tested π L C P R r v)) :
    ∃ (x : G) (a : f.ker) (v : E) (b : ι → f.ker),
      B (shadow f P R x) ∧
      Optimum (pass f erase A) (tested π L C P R) (a.val * x) v ∧
      (∀ i, Minimal (· ∈ Set.range (shadow f (X i) (Y i))) (shadow f (X i) (Y i) x)) ∧
      ∀ i, ∃ h ∈ (X i).toSubgroup, hit (X i) (Y i) ((b i).val * x) ≤
        hit (X i) (Y i) (h * t i) := by
  have : Finite Q := Finite.of_surjective f hf
  obtain ⟨r,v,hr⟩ := exists_optimum hfeas
  obtain ⟨F,hF,hfin,φ,T,Z,hφ,ho,hs,hT,h0,hl⟩ := aux_transfer f hf P R π hπ L hL C r v
  choose y hm _ hy using fun i => minimal_shadow_lift f (X i) (Y i) (t i)
  let X' := fun i => (X i).mapSurjective hf
  let Y' := fun i => (Y i).mapSurjective hf
  obtain ⟨q,z,ht,hz,hb⟩ := hj (P.mapSurjective hf) (R.mapSurjective hf) F φ hφ
    (covers_transfer mode hmode hc ho hs) T hT Z X' Y' (fun i => f (y i))
  obtain ⟨x,rfl⟩ := hf q
  obtain ⟨a,w,k,h1,h2⟩ := hl x z
  have he (i : ι) :
      Minimal (· ∈ Set.range (shadow f (X i) (Y i))) (shadow f (X i) (Y i) x) ∧
      ∃ b : f.ker, ∃ h ∈ (X i).toSubgroup,
        hit (X i) (Y i) (b.val * x) ≤ hit (X i) (Y i) (h * t i) := by
    obtain ⟨u,hu,hu'⟩ := ht i
    exact transport_minimal_shadow f hf (X i) (Y i) x (y i) (t i) u hu (hm i) (hy i) hu'
  choose b hbt using fun i => (he i).2
  refine ⟨x,a,w,b,?_,optimum_return f hr k h2 ?_ ?_,fun i => (he i).1,hbt⟩
  · rwa [shadow_eq_hit f hf]
  · rw [h1]
    exact hz.1
  rw [h1,h0]
  exact hz.2 (f r) 1 (by rw [← h0]; exact hr.1.1)

/-- The extra condition needed for feasibility at a marked step. -/
def Avoid (f : G →* Q) : Prop :=
  ∀ P : Sylow 2 G, ∃ a ∈ f.ker, hit P P a ⊓ f.ker = ⊥

theorem pass_feasible [∀ i, Fact (pr i).Prime]
    (f : G →* Q) (hf : Function.Surjective f)
    {mode : Covers} {A B : Subgroup Q → Prop} (ha : Hereditary A) (hj : Joint pr A B mode)
    (erase : Prop) (hd : erase → Avoid f)
    (P R : Sylow 2 G) (π : E →* G) (L : Sylow 2 E) (C : Subgroup E)
    (X Y : (i : ι) → Sylow (pr i) G) :
    ∃ r v, pass f erase A (tested π L C P R r v) := by
  have : Finite Q := Finite.of_surjective f hf
  obtain ⟨q,_,hq,_⟩ := joint_one hj (P.mapSurjective hf) (R.mapSurjective hf)
    (fun i => (X i).mapSurjective hf) (fun i => (Y i).mapSurjective hf) (fun _ => 1)
  obtain ⟨x,rfl⟩ := hf q
  obtain ⟨y,hy,he⟩ := fiber_identity f P R x
  have had : ∃ a ∈ f.ker, erase → hit P P a ⊓ f.ker = ⊥ := by
    by_cases h : erase
    · obtain ⟨a,hk,h'⟩ := hd h P
      exact ⟨a,hk,fun _ => h'⟩
    exact ⟨1,f.ker.one_mem,fun hy => (h hy).elim⟩
  obtain ⟨a,hk,hd'⟩ := had
  refine ⟨a * y,1,?_,fun h => ?_⟩
  · apply under_hereditary ha _ hq
    have hm : f (a * y) = f x := by rw [map_mul,show f a = 1 from hk,one_mul,hy]
    rw [← shadow_eq_hit f hf,← shadow_eq_of_map_eq f P R hm]
    exact (Subgroup.map_mono inf_le_right).trans (hit_maps_le f P R _)
  rw [tested,he a hk]
  exact eq_bot_iff.mpr ((inf_le_inf (inf_le_right.trans inf_le_left) le_rfl).trans (hd' h).le)

/-- The local condition with a test at two. Odd targets are individual
positions in one fiber. No minimality at two is used in this condition. -/
def TestedStep (pr : ι → ℕ) (f : G →* Q) (erase : Prop)
    (D : Subgroup G → Prop) (B : Subgroup Q → Prop) (mode : Covers := .odd) : Prop :=
  ∀ (P R : Sylow 2 G) (X Y : (i : ι) → Sylow (pr i) G) (x : G),
    B (shadow f P R x) →
    (∀ i, Minimal (· ∈ Set.range (shadow f (X i) (Y i))) (shadow f (X i) (Y i) x)) →
    ∀ (E : Type) [Group E] [Finite E] (π : E →* G), Function.Surjective π →
      mode.allows π.ker →
      ∀ (L : Sylow 2 E), L.toSubgroup.map π = P.toSubgroup →
      ∀ (C : Subgroup E) (a : f.ker) (v : E) (b : ι → f.ker),
        (erase → tested π L C P R (a.val * x) v ⊓ f.ker = ⊥) →
        ∃ (c : f.ker) (w : E) (k : G), D (hit P R (c.val * x)) ∧
          tested π L C P R (c.val * x) w ≤ conjSub k (tested π L C P R (a.val * x) v) ∧
          OddTargets pr X Y (fun i => (b i).val * x) (c.val * x)

/-- The stronger (11) step for factors not marked by (148).
The guard on the full two-intersection replaces minimality of its shadow. -/
def FullStep (pr : ι → ℕ) (f : G →* Q) (D : Subgroup G → Prop)
    (B : Subgroup Q → Prop) : Prop :=
  ∀ (P R : Sylow 2 G) (X Y : (i : ι) → Sylow (pr i) G) (x : G),
    B (shadow f P R x) →
    (∀ i, Minimal (· ∈ Set.range (shadow f (X i) (Y i))) (shadow f (X i) (Y i) x)) →
    ∀ (a : f.ker) (b : ι → f.ker), ∃ c : f.ker, ∃ k ∈ P.toSubgroup,
      D (hit P R (c.val * x)) ∧ hit P R (c.val * x) ≤ hit P R (k * (a.val * x)) ∧
      OddTargets pr X Y (fun i => (b i).val * x) (c.val * x)

omit [Finite G] in
theorem tested_of_full {mode : Covers} (f : G →* Q) (erase : Prop)
    {D : Subgroup G → Prop} {B : Subgroup Q → Prop} (h : FullStep pr f D B) :
    TestedStep pr f erase D B mode := by
  intro P R X Y x hb hm E _ _ π _ _ L hL C a v b _
  obtain ⟨c,k,hk,hd,h2,ho⟩ := h P R X Y x hb hm a b
  obtain ⟨w,hw⟩ := tested_move P R π L hL C _ _ k hk v h2
  exact ⟨c,w,k,hd,hw,ho⟩

/-- The induction step in (149) conditional on the indicated local input.
Odd targets may be arbitrary. The tested subgroup is minimized only over
the hereditary class. -/
theorem joint_lift [∀ i, Fact (pr i).Prime] (f : G →* Q) (hf : Function.Surjective f)
    {mode : Covers} {A B : Subgroup Q → Prop} {D : Subgroup G → Prop}
    (ha : Hereditary A) (hj : Joint pr A B mode) (erase : Prop) (hd : erase → Avoid f)
    (hperm : mode.permits f) (step : TestedStep pr f erase D B mode) :
    Joint pr (pass f erase A) D mode := by
  intro P R E _ _ π hπ hk L hL C X Y t
  obtain ⟨x,a,v,b,hb,hm,ho,ht⟩ := joint_position f hf hj erase P R π hπ L hL C X Y t hk hperm
    (pass_feasible f hf ha hj erase hd P R π L C X Y)
  obtain ⟨c,w,k,hD,h2,hodd⟩ := step P R X Y x hb ho E π hπ hk L hL C a v b hm.1.2
  refine ⟨c.val * x,w,?_,optimum_below (hereditary_pass f erase ha) hm k h2,hD⟩
  intro i
  obtain ⟨u,hu,h1⟩ := ht i
  obtain ⟨s,hs,h3⟩ := hodd i
  refine ⟨s * u,(X i).toSubgroup.mul_mem hs hu,?_⟩
  rw [mul_assoc]
  exact h3.trans (hit_mul_mono _ _ hs h1)

/-- Inclusion-minimality, including at two where the order comparison
in the induction assertion was restricted. -/
theorem translated_of_joint {mode : Covers} {A B : Subgroup G → Prop} (ha : Hereditary A)
    (hj : Joint pr A B mode) (P R : Sylow 2 G) (X Y : (i : ι) → Sylow (pr i) G) :
    ∃ x : G, Minimal (· ∈ Set.range (hit P R)) (hit P R x) ∧
      ∀ i, Minimal (· ∈ Set.range (hit (X i) (Y i))) (hit (X i) (Y i) x) := by
  choose t ht using fun i => show ∃ u, Minimal (· ∈ Set.range (hit (X i) (Y i)))
      (hit (X i) (Y i) u) from by
    obtain ⟨_, _, hm⟩ := exists_minimal_le_of_wellFoundedLT
      (· ∈ Set.range (hit (X i) (Y i))) (hit (X i) (Y i) 1) ⟨1, rfl⟩
    obtain ⟨u, rfl⟩ := hm.1
    exact ⟨u, hm⟩
  obtain ⟨x,hodd,hx,hc,_⟩ := joint_one hj P R X Y t
  refine ⟨x,⟨⟨x,rfl⟩,?_⟩,fun i => ?_⟩
  · rintro _ ⟨y,rfl⟩ hy
    exact (Subgroup.eq_of_le_of_card_ge hy (hc y (under_hereditary ha hy hx))).ge
  obtain ⟨u,hu,hl⟩ := hodd i
  have hm := minimal_hit_mul (X i) (Y i) hu (ht i)
  rwa [le_antisymm hl (hm.2 ⟨x,rfl⟩ hl)]

abbrev Guards := ∀ (A : Type) [Group A], Subgroup A → Prop

/-- These local hypotheses are mathematical inputs, not Lean results.
The two alternatives are the full lift or the marked, tested lift. -/
def LocalInputs (pr : ι → ℕ) (gate : Guards) : Prop :=
  (∀ (G : Type) [Group G] [Subsingleton G] (H : Subgroup G), gate G H) ∧
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ ∧
      let f := QuotientGroup.mk' N
      FullStep pr f (gate G) (gate (G ⧸ N)) ∨
        (Avoid f ∧ TestedStep pr f True (gate G) (gate (G ⧸ N)))

theorem joint_of_inputs [∀ i, Fact (pr i).Prime] {gate : Guards} (h : LocalInputs pr gate)
    (G : Type) [Group G] [Finite G] :
    ∃ A : Subgroup G → Prop, Hereditary A ∧ Joint pr A (gate G) := by
  rcases subsingleton_or_nontrivial G with h0 | h1
  · have he (H : Subgroup G) : H = ⊥ :=
      eq_bot_iff.mpr fun x _ => Subgroup.mem_bot.mpr (Subsingleton.elim x _)
    refine ⟨fun _ => True, fun _ _ _ => trivial, ?_⟩
    intro P R E _ _ π _ _ L _ C X Y t
    refine ⟨1,1,fun i => ?_,⟨trivial,fun x w _ => ?_⟩,h.1 G _⟩
    · exact ⟨1,Subgroup.one_mem _,(he (hit (X i) (Y i) 1)).le.trans bot_le⟩
    rw [he (tested π L C P R 1 1),he (tested π L C P R x w)]
  obtain ⟨N,hn,hN,step⟩ := h.2 G
  have hcard : Nat.card (G ⧸ N) < Nat.card G := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN)
  obtain ⟨A,ha,hj⟩ := joint_of_inputs h (G ⧸ N)
  let f := QuotientGroup.mk' N
  have hf := QuotientGroup.mk'_surjective N
  rcases step with full | ⟨hd,ht⟩
  · exact ⟨_,hereditary_pass f False ha,
      joint_lift f hf ha hj False False.elim trivial (tested_of_full f False full)⟩
  exact ⟨_,hereditary_pass f True ha,joint_lift f hf ha hj True (fun _ => hd) trivial ht⟩
termination_by Nat.card G
decreasing_by exact hcard

abbrev OddIndex (G : Type) := {i : (Nat.card G).primeFactors // (i : ℕ) ≠ 2}

/-- The literal conclusion of the problem from the two local alternatives.
Only the prime factors of the original group are used for the index set. -/
theorem diagonal_of_inputs {gate : Guards}
    (hn : ∀ (ι : Type) [Finite ι] (pr : ι → ℕ), Function.Injective pr →
      (∀ i, (pr i).Prime) → (∀ i, pr i ≠ 2) → LocalInputs pr gate) :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  intro G _ _ _ H
  let pr := fun i : OddIndex G => (i.val : ℕ)
  let X : (i : OddIndex G) → Sylow (pr i) G := fun i => H i.val
  let P : Sylow 2 G := if h : 2 ∈ (Nat.card G).primeFactors then H ⟨2,h⟩
    else Sylow.nonempty.some
  have hp (i : OddIndex G) : (pr i).Prime := Nat.prime_of_mem_primeFactors i.val.property
  have hi : Function.Injective pr := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hF : ∀ i, Fact (pr i).Prime := fun i => ⟨hp i⟩
  obtain ⟨A,ha,hj⟩ := joint_of_inputs (hn _ pr hi hp (fun i => i.property)) G
  obtain ⟨x,hx,ho⟩ := translated_of_joint ha hj P P X X
  refine ⟨x,fun p => ?_⟩
  by_cases he : (p : ℕ) = 2
  · have h2 : 2 ∈ (Nat.card G).primeFactors := he ▸ p.property
    rw [show p = ⟨2,h2⟩ from Subtype.ext he]
    rw [show P = H ⟨2,h2⟩ by simp [P,h2]] at hx
    exact hx
  exact ho ⟨p,he⟩

/-- Disjointness at the level of the chosen point in the coset space.
Here H is the portion of the Sylow lying over the common image. -/
def pairFix (H : Subgroup G) (a : G) : Subgroup G := H ⊓ conjSub a H

omit [Finite G] in
theorem pairFix_eq (f : G →* Q) (P : Sylow 2 G) (J : Subgroup Q)
    (a : G) (ha : a ∈ f.ker) :
    pairFix (P.toSubgroup ⊓ J.comap f) a = hit P P a ⊓ J.comap f := by
  change (P.toSubgroup ⊓ J.comap f) ⊓ conjSub a (P.toSubgroup ⊓ J.comap f) =
    (P.toSubgroup ⊓ conjSub a P.toSubgroup) ⊓ J.comap f
  ext t
  have he : f (a⁻¹ * t * a) = f t := by
    rw [map_mul,map_mul,map_inv,show f a = 1 from ha,inv_one,one_mul,mul_one]
  simp only [Subgroup.mem_inf,mem_conjSub,Subgroup.mem_comap,he]
  tauto

/-- The local paper input (158), with the action on left cosets encoded
by stabilizers. An updated point and coset must have a smaller or equal
joint stabilizer. The coset alone must become regular inside the kernel. -/
def ClearPoint (f : G →* Q) (mode : Covers := .odd) : Prop :=
  ∀ (P : Sylow 2 G) (J : Subgroup Q), J ≤ P.toSubgroup.map f →
    let H := P.toSubgroup ⊓ J.comap f
    ∀ (E : Type) [Group E] [Finite E] (π : E →* G), Function.Surjective π →
    mode.allows π.ker →
    ∀ (L : Sylow 2 E), L.toSubgroup.map π = P.toSubgroup →
    ∀ (C : Subgroup E) (a : f.ker) (v : E),
    aux π L C v ⊓ pairFix H a.val ⊓ f.ker = ⊥ →
      ∃ (c : f.ker) (w : E), pairFix H c.val ⊓ f.ker = ⊥ ∧
        aux π L C w ⊓ pairFix H c.val ≤ aux π L C v ⊓ pairFix H a.val

theorem avoid_of_clear {mode : Covers} {f : G →* Q} (h : ClearPoint f mode) : Avoid f := by
  intro P
  have hc := covers_identity mode G
  have he : aux (MonoidHom.id G) P ⊥ 1 = ⊥ := by
    rw [aux,conjSub,Subgroup.map_bot,inf_bot_eq,Subgroup.map_bot]
  obtain ⟨c,_,hy,_⟩ := h P ⊥ bot_le G (MonoidHom.id G) Function.surjective_id hc
    P (by rw [Subgroup.map_id]) ⊥ 1 1 (by rw [he,bot_inf_eq,bot_inf_eq])
  rw [pairFix_eq f P ⊥ c.val c.property,(map_indicator _ _ _).2] at hy
  exact ⟨c.val,c.property,hy⟩

/-- Alignment of the whole fiber for the point-changing lemma. -/
theorem clear_in_fiber {mode : Covers} [Finite E] {f : G →* Q} (h : ClearPoint f mode)
    (P R : Sylow 2 G) (x : G) (π : E →* G) (hπ : Function.Surjective π)
    (ho : mode.allows π.ker) (L : Sylow 2 E) (hL : L.toSubgroup.map π = P.toSubgroup)
    (C : Subgroup E) (a : f.ker) (v : E)
    (ha : tested π L C P R (a.val * x) v ⊓ f.ker = ⊥) :
    ∃ (c : f.ker) (w : E), hit P R (c.val * x) ⊓ f.ker = ⊥ ∧
      tested π L C P R (c.val * x) w ≤ tested π L C P R (a.val * x) v := by
  obtain ⟨y,hy,hfix⟩ := fiber_identity f P R x
  let J := shadow f P R x
  let H := P.toSubgroup ⊓ J.comap f
  have he (b : f.ker) : pairFix H b.val = hit P R (b.val * y) :=
    (pairFix_eq f P J b.val b.property).trans (hfix b.val b.property).symm
  have hk : a.val * x * y⁻¹ ∈ f.ker := by
    change f (a.val * x * y⁻¹) = 1
    rw [map_mul,map_mul,map_inv,show f a.val = 1 from a.property,one_mul,hy,mul_inv_cancel]
  let b : f.ker := ⟨_,hk⟩
  have hb : pairFix H b.val = hit P R (a.val * x) := by
    rw [he,show b.val * y = a.val * x from inv_mul_cancel_right _ _]
  have h0 : aux π L C v ⊓ pairFix H b.val ⊓ f.ker = ⊥ := by rw [hb]; exact ha
  obtain ⟨z,w,hz,hw⟩ := h P J inf_le_left E π hπ ho L hL C b v h0
  have ht : z.val * y * x⁻¹ ∈ f.ker := by
    change f (z.val * y * x⁻¹) = 1
    rw [map_mul,map_mul,map_inv,show f z.val = 1 from z.property,one_mul,hy,mul_inv_cancel]
  refine ⟨⟨_,ht⟩,w,?_⟩
  change hit P R (z.val * y * x⁻¹ * x) ⊓ _ = _ ∧
    tested π L C P R (z.val * y * x⁻¹ * x) w ≤ _
  rw [inv_mul_cancel_right,tested,tested,← he,← hb]
  exact ⟨hz,hw⟩

/-- The second local input in section 99. A regular two-intersection in
the fiber can be retained up to left Sylow conjugation while filling in
the odd targets. There is no auxiliary action in this condition. -/
def FillRegular (pr : ι → ℕ) (f : G →* Q) (D : Subgroup G → Prop)
    (B : Subgroup Q → Prop) : Prop :=
  ∀ (P R : Sylow 2 G) (X Y : (i : ι) → Sylow (pr i) G) (x : G),
    B (shadow f P R x) →
    (∀ i, Minimal (· ∈ Set.range (shadow f (X i) (Y i))) (shadow f (X i) (Y i) x)) →
    ∀ (a : f.ker) (b : ι → f.ker), hit P R (a.val * x) ⊓ f.ker = ⊥ →
    ∃ c : f.ker, ∃ k ∈ P.toSubgroup,
      D (hit P R (c.val * x)) ∧ hit P R (c.val * x) ≤ hit P R (k * (a.val * x)) ∧
      OddTargets pr X Y (fun i => (b i).val * x) (c.val * x)

/-- Assembly of the marked step from the two separate local inputs. -/
theorem tested_of_clear {mode : Covers} {f : G →* Q} {D : Subgroup G → Prop} {B : Subgroup Q → Prop}
    (hc : ClearPoint f mode) (hf : FillRegular pr f D B) :
    Avoid f ∧ TestedStep pr f True D B mode := by
  refine ⟨avoid_of_clear hc,?_⟩
  intro P R X Y x hb hm E _ _ π hπ ho L hL C a v b ha
  obtain ⟨z,w,hz,hw⟩ := clear_in_fiber hc P R x π hπ ho L hL C a v (ha trivial)
  obtain ⟨c,k,hk,hd,h2,ht⟩ := hf P R X Y x hb hm z b hz
  obtain ⟨r,hr⟩ := tested_move P R π L hL C _ _ k hk w h2
  exact ⟨c,r,k,hd,hr.trans (Subgroup.map_mono hw),ht⟩

def prependTwo (pr : ι → ℕ) : Option ι → ℕ
  | none => 2
  | some i => pr i

/-- A radical step of (149). It asks for commutation with a guarded
two-intersection, which need not be minimal, and passage of the guard
to the fiber. The solvable tests are the same as in section 73. -/
theorem full_of_commuting [Finite ι] [∀ i, Fact (pr i).Prime]
    (hinj : Function.Injective pr) (hne : ∀ i, pr i ≠ 2)
    (tests : SolvableTests (prependTwo pr))
    (f : G →* Q) (hf : Function.Surjective f) [Group.IsSolvable f.ker]
    {D : Subgroup G → Prop} {B : Subgroup Q → Prop}
    (hg : ∀ (P R : Sylow 2 G) (x : G), B (shadow f P R x) →
      ∀ a : f.ker, D (hit P R (a.val * x)))
    (hc : Pairwise fun i j => ∀ u ∈ active (pr i) Q, ∀ v ∈ active (pr j) Q, Commute u v)
    (hb : ∀ (P R : Sylow 2 G) (x : G), B (shadow f P R x) →
      ∀ i, ∀ u ∈ shadow f P R x, ∀ v ∈ active (pr i) Q, Commute u v) :
    FullStep pr f D B := by
  have : Finite Q := Finite.of_surjective f hf
  intro P R X Y x hB hm a b
  have hi : Function.Injective (prependTwo pr) := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact (hne j he.symm).elim
    · exact (hne i he).elim
    · rw [hinj (show pr i = pr j from he)]
  have hF (i : Option ι) : Fact (prependTwo pr i).Prime := by
    cases i with
    | none => exact (inferInstance : Fact (Nat.Prime 2))
    | some i => exact (inferInstance : Fact (Nat.Prime (pr i)))
  have ha (i : ι) : shadow f (X i) (Y i) x ≤ active (pr i) Q := by
    apply minimal_le_active ((X i).mapSurjective hf) ((Y i).mapSurjective hf)
    refine ⟨⟨f x, (shadow_eq_hit f hf (X i) (Y i) x).symm⟩, ?_⟩
    rintro _ ⟨q,rfl⟩ h
    obtain ⟨y,rfl⟩ := hf q
    rw [← shadow_eq_hit] at h ⊢
    exact (hm i).2 ⟨y,rfl⟩ h
  let X' : (i : Option ι) → Sylow (prependTwo pr i) G := fun
    | none => P
    | some i => X i
  let Y' : (i : Option ι) → Sylow (prependTwo pr i) G := fun
    | none => R
    | some i => Y i
  let b' : Option ι → f.ker := fun
    | none => a
    | some i => b i
  have h : Pairwise fun i j => ∀ u v : Q, u ∈ shadow f (X' i) (Y' i) x →
      v ∈ shadow f (X' j) (Y' j) x → Commute u v := by
    rintro (_ | i) (_ | j) hn u v hu hv
    · exact (hn rfl).elim
    · exact hb P R x hB j u hu v (ha j hv)
    · exact (hb P R x hB i v hv u (ha i hu)).symm
    exact hc (fun h => hn (congrArg some h)) u (ha i hu) v (ha j hv)
  obtain ⟨c,hc'⟩ := solvable_fiber hi tests f hf X' Y' x b' h
  obtain ⟨k,hk,h2⟩ := hc' none
  exact ⟨c,k,hk,hg P R x hB c,h2,fun i => hc' (some i)⟩

/-- Injectivity on p-subgroups for kernels of order prime to p. -/
theorem inj_coprime (f : G →* Q) (h : ¬p ∣ Nat.card f.ker)
    (K : Subgroup G) (hK : IsPGroup p K) : Set.InjOn f (K : Set G) := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨n,hn⟩ := hK.exists_card_dvd_pow
  have hd : Disjoint K f.ker := Subgroup.disjoint_of_coprime_natCard
    (((hp.coprime_iff_not_dvd.mpr h).pow_left n).coprime_dvd_left hn)
  intro x hx y hy he
  apply mul_inv_eq_one.mp
  refine Subgroup.disjoint_def.mp hd (K.mul_mem hx (K.inv_mem hy)) ?_
  change f (x * y⁻¹) = 1
  rw [map_mul,map_inv,he,mul_inv_cancel]

/-- Lift a normalizing element through a coprime kernel. One may take the
domain to be the stabilizer of the current point, as in section 98. -/
theorem lift_normalizing (f : G →* Q) (h : ¬p ∣ Nat.card f.ker)
    (K : Subgroup G) (hK : IsPGroup p K) (x : G)
    (hx : f x ∈ Subgroup.normalizer ((K.map f) : Set Q)) :
    ∃ y : G, f y = f x ∧ y ∈ Subgroup.normalizer (K : Set G) ∧
      ∀ t ∈ K, ∀ s ∈ K, f x * f t * (f x)⁻¹ = f s → y * t * y⁻¹ = s := by
  obtain ⟨P,hP⟩ := hK.exists_le_sylow
  obtain ⟨a,ha,hm⟩ := align_in_kernel f (x • P) P
  let y := a * x
  have he : f y = f x := by
    change f (a * x) = _
    rw [map_mul,show f a = 1 from ha,one_mul]
  have hl (t : G) (ht : t ∈ K) (s : G) (hs : s ∈ K)
      (eq : f x * f t * (f x)⁻¹ = f s) : y * t * y⁻¹ = s := by
    have hi : f (x * t * x⁻¹) = f s := by rw [map_mul,map_mul,map_inv,eq]
    have hv : y * t * y⁻¹ ∈ P.toSubgroup := by
      rw [show y * t * y⁻¹ = a * (x * t * x⁻¹) * a⁻¹ by dsimp [y]; group]
      exact hm _ ⟨t,hP ht,rfl⟩ ⟨s,hP hs,hi.symm⟩
    apply inj_coprime f h P.toSubgroup P.isPGroup hv (hP hs)
    rw [map_mul,map_mul,map_inv,he,eq]
  refine ⟨y,he,Subgroup.mem_normalizer_fintype ?_,hl⟩
  intro t ht
  obtain ⟨s,hs,eq⟩ := (Subgroup.mem_normalizer_iff.mp hx (f t)).mp ⟨t,ht,rfl⟩
  rwa [hl t ht s hs eq.symm]

omit [Finite G] in
/-- An invariant set of size prime to p contains a representative fixed
under conjugation by the whole p-subgroup. -/
theorem centralized_rep (K : Subgroup G) (hK : IsPGroup p K)
    (X : Set G) (hn : ¬p ∣ Nat.card X)
    (hx : ∀ k ∈ K, ∀ x ∈ X, k * x * k⁻¹ ∈ X) :
    ∃ x ∈ X, ∀ k ∈ K, Commute k x := by
  let act : MulAction K X := {
    smul := fun k x => ⟨k.val * x.val * k.val⁻¹, hx _ k.property _ x.property⟩
    one_smul := fun x => Subtype.ext (show 1 * x.val * (1 : G)⁻¹ = x.val by group)
    mul_smul := fun k l x => Subtype.ext (show (k.val * l.val) * x.val * (k.val * l.val)⁻¹ =
      k.val * (l.val * x.val * l.val⁻¹) * k.val⁻¹ by group)
  }
  obtain ⟨x,h⟩ := hK.nonempty_fixed_point_of_prime_not_dvd_card X hn
  refine ⟨x.val,x.property,fun k hk => ?_⟩
  have e : k * x.val * k⁻¹ = x.val := congrArg Subtype.val (h (⟨k,hk⟩ : K))
  exact mul_inv_eq_iff_eq_mul.mp e

omit [Finite G] in
/-- The inverse image of an element in the range is equinumerous with
the kernel. This also applies to the additive translation groups by
writing them multiplicatively. -/
theorem card_fiber (f : G →* Q) (x : G) :
    Nat.card {y : G // f y = f x} = Nat.card f.ker := by
  apply Nat.card_congr
  exact {
    toFun := fun y => ⟨y.val * x⁻¹, show f (y.val * x⁻¹) = 1 by
      rw [map_mul,map_inv,y.property,mul_inv_cancel]⟩
    invFun := fun z => ⟨z.val * x,by rw [map_mul,show f z.val = 1 from z.property,one_mul]⟩
    left_inv := fun y => Subtype.ext (inv_mul_cancel_right y.val x)
    right_inv := fun z => Subtype.ext (mul_inv_cancel_right z.val x)
  }

end SylowTransfer

#print axioms SylowTransfer.hit_maps_le
#print axioms SylowTransfer.map_smul
#print axioms SylowTransfer.shadow_eq_of_map_eq
#print axioms SylowTransfer.align_in_kernel
#print axioms SylowTransfer.refine_coset
#print axioms SylowTransfer.minimal_shadow_lift
#print axioms SylowTransfer.shadow_eq_hit
#print axioms SylowTransfer.project_minimal
#print axioms SylowTransfer.hit_mul_mono
#print axioms SylowTransfer.minimal_hit_mul
#print axioms SylowTransfer.guide_univ
#print axioms SylowTransfer.guide_of_subset
#print axioms SylowTransfer.transport_minimal_shadow
#print axioms SylowTransfer.guideAt_lift
#print axioms SylowTransfer.guide_lift
#print axioms SylowTransfer.translated_of_guide
#print axioms SylowTransfer.diagonal_of_guide
#print axioms SylowTransfer.restrict_hit
#print axioms SylowTransfer.inj_on_sylow
#print axioms SylowTransfer.shifted_hit
#print axioms SylowTransfer.recover_hit
#print axioms SylowTransfer.hit_mul_iff
#print axioms SylowTransfer.guideAt_of_mixed
#print axioms SylowTransfer.guide_of_mixed
#print axioms SylowTransfer.guide_of_regular
#print axioms SylowTransfer.sylow_of_two_images
#print axioms SylowTransfer.projected_hit
#print axioms SylowTransfer.compare_hits
#print axioms SylowTransfer.minimal_in_other_kernel
#print axioms SylowTransfer.guide_of_fiber
#print axioms SylowTransfer.minimal_le_active
#print axioms SylowTransfer.map_active_le
#print axioms SylowTransfer.minima_cofinal
#print axioms SylowTransfer.minima_in_kernel
#print axioms SylowTransfer.minima_in_active
#print axioms SylowTransfer.active_in_other_kernel
#print axioms SylowTransfer.commute_active_lift
#print axioms SylowTransfer.local_sylow
#print axioms SylowTransfer.hit_on_subgroup
#print axioms SylowTransfer.local_range
#print axioms SylowTransfer.local_minimum
#print axioms SylowTransfer.guideAt_nilpotent
#print axioms SylowTransfer.nilpotent_join
#print axioms SylowTransfer.preimage_sylow
#print axioms SylowTransfer.guideAt_solvable
#print axioms SylowTransfer.guideAt_preimage
#print axioms SylowTransfer.solvable_fiber
#print axioms SylowTransfer.guide_of_commuting_minima
#print axioms SylowTransfer.align_fiber
#print axioms SylowTransfer.fiber_identity
#print axioms SylowTransfer.card_on_image
#print axioms SylowTransfer.card_on_preimage
#print axioms SylowTransfer.fiber_card
#print axioms SylowTransfer.transport_fiber_card
#print axioms SylowTransfer.restrict_normalizer
#print axioms SylowTransfer.kernel_coprime
#print axioms SylowTransfer.quotient_cover
#print axioms SylowTransfer.map_meet
#print axioms SylowTransfer.mem_conjSub
#print axioms SylowTransfer.map_conjSub
#print axioms SylowTransfer.cosetFix_conj
#print axioms SylowTransfer.cosetFix_test
#print axioms SylowTransfer.map_restrict
#print axioms SylowTransfer.kernel_translate
#print axioms SylowTransfer.aux_quotient
#print axioms SylowTransfer.aux_on_coset
#print axioms SylowTransfer.map_indicator
#print axioms SylowTransfer.covers_identity
#print axioms SylowTransfer.covers_transfer
#print axioms SylowTransfer.transfer_solvable
#print axioms SylowTransfer.aux_transfer
#print axioms SylowTransfer.under_hereditary
#print axioms SylowTransfer.hereditary_pass
#print axioms SylowTransfer.card_conjSub
#print axioms SylowTransfer.tested_one
#print axioms SylowTransfer.tested_move
#print axioms SylowTransfer.exists_optimum
#print axioms SylowTransfer.optimum_below
#print axioms SylowTransfer.optimum_return
#print axioms SylowTransfer.joint_one
#print axioms SylowTransfer.joint_position
#print axioms SylowTransfer.pass_feasible
#print axioms SylowTransfer.tested_of_full
#print axioms SylowTransfer.joint_lift
#print axioms SylowTransfer.translated_of_joint
#print axioms SylowTransfer.joint_of_inputs
#print axioms SylowTransfer.diagonal_of_inputs
#print axioms SylowTransfer.pairFix_eq
#print axioms SylowTransfer.avoid_of_clear
#print axioms SylowTransfer.clear_in_fiber
#print axioms SylowTransfer.tested_of_clear
#print axioms SylowTransfer.full_of_commuting
#print axioms SylowTransfer.inj_coprime
#print axioms SylowTransfer.lift_normalizing
#print axioms SylowTransfer.centralized_rep
#print axioms SylowTransfer.card_fiber
