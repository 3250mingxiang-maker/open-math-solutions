import ActionSeries

/-!
# Exact prescriptions in subgroups of direct products

A witness can be constrained to any coset of the specified kernel.
These rules apply to the matched almost simple extension tests and
also to arbitrary finite groups with the stated hypotheses.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Detecting a Sylow intersection in all projections -/

section Subdirect

variable {G I J : Type} [Group G] {K : J → Type} [∀ j, Group (K j)]
  {p : ℕ} {pr : I → ℕ} {π : ∀ j, G →* K j}

theorem relative_subset {V W : Set G} (hl : V ⊆ W) (h : relativeExact G pr V) :
    relativeExact G pr W := by
  intro P R t
  obtain ⟨x,hx,hh⟩ := h P R t
  exact ⟨x,hl hx,hh⟩

theorem relative_coset {W : Set G} (h : relativeExact G pr W)
    (P R : (i : I) → Sylow (pr i) G) (t : I → G) (z : G) :
    ∃ x ∈ W, ∀ i, hit (P i) (R i) (x*z) ≤ hit (P i) (R i) (t i) := by
  obtain ⟨x,hx,hh⟩ := h P (fun i => z • R i) (fun i => t i * z⁻¹)
  refine ⟨x,hx,fun i => ?_⟩
  simpa only [hit,mul_smul,smul_inv_smul,inv_smul_smul] using hh i

variable [Finite J]

theorem projected_sylow (hs : ∀ z, (∀ j, π j z = 1) → z = 1) (P : Sylow p G) (g : G) :
    g ∈ P.toSubgroup ↔ ∀ j, π j g ∈ P.toSubgroup.map (π j) := by
  classical
  let H : Subgroup G := ⨅ j, (P.toSubgroup.map (π j)).comap (π j)
  have hle : P.toSubgroup ≤ H := le_iInf fun j => le_comap_map _ _
  have hp : IsPGroup p H := by
    let := Fintype.ofFinite J
    intro x
    have hx (j : J) : π j x.val ∈ P.toSubgroup.map (π j) := mem_iInf.mp x.property j
    choose m hm using fun j => (P.isPGroup.map (π j)) ⟨π j x.val,hx j⟩
    refine ⟨Finset.univ.sup m,Subtype.ext (hs _ fun j => ?_)⟩
    rw [Subgroup.coe_pow,map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (hm j))).trans
        (pow_dvd_pow p (Finset.le_sup (f:=m) (Finset.mem_univ j))))
  exact ⟨fun h j => ⟨_,h,rfl⟩,fun h =>
    P.maximal_isPGroup.le_of_ge hp hle (mem_iInf.mpr h)⟩

theorem projected_hit (hs : ∀ z, (∀ j, π j z = 1) → z = 1) (P R : Sylow p G) (g x : G) :
    g ∈ hit P R x ↔ ∀ j, π j g ∈ shadow (π j) P R x := by
  rw [hit,mem_inf,projected_sylow hs P,projected_sylow hs (x • R)]
  exact forall_and.symm

variable [∀ i, Fact (pr i).Prime]

theorem relative_product [Finite G] (hs : ∀ z, (∀ j, π j z = 1) → z = 1)
    (hp : ∀ j, Function.Surjective (π j)) {V : ∀ j, Set (K j)} {W : Set G}
    (hl : ∀ y : ∀ j, K j, (∀ j, y j ∈ V j) → ∃ x ∈ W, ∀ j, π j x = y j)
    (h : ∀ j, relativeExact (K j) pr (V j)) : relativeExact G pr W := by
  intro P R t
  choose y hy hle using fun j => h j (fun i => (P i).mapSurjective (hp j))
    (fun i => (R i).mapSurjective (hp j)) (fun i => π j (t i))
  obtain ⟨x,hx,he⟩ := hl y hy
  refine ⟨x,hx,fun i g hg => (projected_hit hs _ _ _ _).mpr fun j => ?_⟩
  have ht := (projected_hit hs _ _ _ _).mp hg j
  rw [shadow_eq_hit _ (hp j),he] at ht
  rw [shadow_eq_hit _ (hp j)]
  exact hle j i ht

theorem relative_pi [Finite (∀ j, K j)] {V : ∀ j, Set (K j)}
    (h : ∀ j, relativeExact (K j) pr (V j)) :
    relativeExact (∀ j, K j) pr {x | ∀ j, x j ∈ V j} := by
  classical
  apply relative_product (π:=fun j => Pi.evalMonoidHom K j) _ _ _ h
  · exact fun z hz => funext hz
  · intro j a
    exact ⟨Function.update (fun _ => 1) j a,by simp⟩
  exact fun y hy => ⟨y,hy,fun _ => rfl⟩

variable {A B : Type} [Group A] [Group B] {f : G →* A} {g : G →* B}

theorem hit_pair (hs : ∀ z, f z = 1 → g z = 1 → z = 1)
    (P R : Sylow p G) (x z : G) :
    z ∈ hit P R x ↔ f z ∈ shadow f P R x ∧ g z ∈ shadow g P R x := by
  let H : Bool → Type := fun b => if b then A else B
  let inst : ∀ b, Group (H b) := fun b => by
    cases b
    · exact ‹Group B›
    exact ‹Group A›
  let q : ∀ b, G →* H b := fun b => by
    cases b
    · exact g
    exact f
  rw [projected_hit (π:=q) (fun w h => hs w (h true) (h false))]
  exact ⟨fun h => ⟨h true,h false⟩,fun h b => by cases b; exact h.2; exact h.1⟩

variable [Finite G]

/-- Adjust only the second projection. The first has already achieved
inclusion against the (arbitrary) prescribed targets in its shadows. -/
theorem relative_fit (hs : ∀ z, f z = 1 → g z = 1 → z = 1)
    (hg : Function.Surjective g) (h : relativeExact B pr (f.ker.map g : Set B))
    (P R : (i : I) → Sylow (pr i) G) (t : I → G) (z : G)
    (ht : ∀ i, shadow f (P i) (R i) z ≤ shadow f (P i) (R i) (t i)) :
    ∃ x, f x = f z ∧ ∀ i, hit (P i) (R i) x ≤ hit (P i) (R i) (t i) := by
  obtain ⟨b,⟨a,ha,rfl⟩,hh⟩ := relative_coset h (fun i => (P i).mapSurjective hg)
    (fun i => (R i).mapSurjective hg) (fun i => g (t i)) (g z)
  have he : f (a*z) = f z := by rw [map_mul,show f a = 1 from ha,one_mul]
  refine ⟨a*z,he,fun i w hw => (hit_pair hs _ _ _ _).mpr ?_⟩
  obtain ⟨hwf,hwg⟩ := (hit_pair hs _ _ _ _).mp hw
  rw [shadow_eq_of_map_eq _ _ _ he] at hwf
  rw [shadow_eq_hit _ hg,map_mul] at hwg
  rw [shadow_eq_hit _ hg]
  exact ⟨ht i hwf,hh i hwg⟩

theorem relative_pair (hs : ∀ z, f z = 1 → g z = 1 → z = 1)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {W : Set A} (ha : relativeExact A pr W) (hb : relativeExact B pr (f.ker.map g : Set B)) :
    relativeExact G pr (f ⁻¹' W) := by
  intro P R t
  obtain ⟨b,hw,ht⟩ := ha (fun i => (P i).mapSurjective hf) (fun i => (R i).mapSurjective hf)
    (fun i => f (t i))
  obtain ⟨z,rfl⟩ := hf b
  obtain ⟨x,hx,h⟩ := relative_fit hs hg hb P R t z (fun i => by
    rw [shadow_eq_hit _ hf,shadow_eq_hit _ hf]
    exact ht i)
  exact ⟨x,show f x ∈ W from hx.symm ▸ hw,h⟩

theorem guide_pair (hs : ∀ z, f z = 1 → g z = 1 → z = 1)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {W : Set A} (ha : GuideAt A pr W) (hb : relativeExact B pr (f.ker.map g : Set B)) :
    GuideAt G pr (f ⁻¹' W) := by
  intro P R t
  obtain ⟨b,hw,ht⟩ := ha (fun i => (P i).mapSurjective hf) (fun i => (R i).mapSurjective hf)
    (fun i => f (t i))
  obtain ⟨z,rfl⟩ := hf b
  choose k hk hh using ht
  choose d hd he using fun i => (show k i ∈ (P i).toSubgroup.map f from hk i)
  obtain ⟨x,hx,h⟩ := relative_fit hs hg hb P R (fun i => d i * t i) z (fun i => by
    rw [shadow_eq_hit _ hf,shadow_eq_hit _ hf,map_mul,he]
    exact hh i)
  exact ⟨x,show f x ∈ W from hx.symm ▸ hw,fun i => ⟨_,hd i,h i⟩⟩

theorem kernel_transitive [Fact p.Prime] [Group.IsNilpotent A]
    (hf : Function.Surjective f) : IsPretransitive f.ker (Sylow p G) := by
  have : Finite A := Finite.of_surjective _ hf
  constructor
  intro Y Z
  let := Sylow.unique_of_normal (Y.mapSurjective hf) inferInstance
  have he : Y.toSubgroup.map f = Z.toSubgroup.map f :=
    congrArg Sylow.toSubgroup (Subsingleton.elim (Y.mapSurjective hf) (Z.mapSurjective hf))
  obtain ⟨a,ha,h⟩ := align_in_kernel f Y Z
  refine ⟨⟨a,ha⟩,Sylow.ext ?_⟩
  change (a • Y).toSubgroup = Z.toSubgroup
  symm
  apply (a • Y).maximal_isPGroup.eq_of_ge Z.isPGroup
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht (he ▸ (show f t ∈ Y.toSubgroup.map f from ⟨_,ht,rfl⟩))

theorem relative_coprime [Group.IsNilpotent A] [Finite I]
    (hf : Function.Surjective f) (hc : countsCoprime G) (hi : Function.Injective pr) :
    relativeExact G pr (f.ker : Set G) := by
  let := Fintype.ofFinite I
  intro P R t
  have hd : Pairwise fun i j => Nat.Coprime
      (Nat.card (Sylow (pr i) G)) (Nat.card (Sylow (pr j) G)) :=
    fun _ _ e => hc _ _ Fact.out Fact.out (hi.ne e)
  have acts : ∀ i, IsPretransitive f.ker (Sylow (pr i) G) := fun _ => kernel_transitive hf
  obtain ⟨x,hx⟩ := Synchronization.diagonal_transitive (G:=f.ker) (fun i => Sylow (pr i) G)
    hd R (fun i => t i • R i)
  refine ⟨x,x.property,fun i => ?_⟩
  rw [hit,hit,show x.val • R i = t i • R i from congrFun hx i]

variable {C : Type} [Group C] {a : A →* C} {b : B →* C}

def matched (a : A →* C) (b : B →* C) : Subgroup (A × B) where
  carrier := {x | a x.1 = b x.2}
  one_mem' := (map_one a).trans (map_one b).symm
  mul_mem' := fun {x y} hx hy => show a (x.1*y.1) = b (x.2*y.2) by
    rw [map_mul,map_mul,show a x.1 = b x.2 from hx,show a y.1 = b y.2 from hy]
  inv_mem' := fun {x} hx => show a x.1⁻¹ = b x.2⁻¹ by
    rw [map_inv,map_inv,show a x.1 = b x.2 from hx]

def leftMatch (a : A →* C) (b : B →* C) : matched a b →* A :=
  (MonoidHom.fst A B).comp (matched a b).subtype

def rightMatch (a : A →* C) (b : B →* C) : matched a b →* B :=
  (MonoidHom.snd A B).comp (matched a b).subtype

theorem left_surjective (hb : Function.Surjective b) :
    Function.Surjective (leftMatch a b) := by
  intro x
  obtain ⟨y,hy⟩ := hb (a x)
  exact ⟨⟨(x,y),hy.symm⟩,rfl⟩

theorem right_surjective (ha : Function.Surjective a) :
    Function.Surjective (rightMatch a b) := by
  intro y
  obtain ⟨x,hx⟩ := ha (b y)
  exact ⟨⟨(x,y),hx⟩,rfl⟩

theorem matching_kernel :
    (leftMatch a b).ker.map (rightMatch a b) = b.ker := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change b z.val.2 = 1
    rw [← show a z.val.1 = b z.val.2 from z.property,show z.val.1 = 1 from hz,map_one]
  intro hy
  exact ⟨⟨(1,y),(map_one a).trans (show b y = 1 from hy).symm⟩,rfl,rfl⟩

variable [Finite A] [Finite B]

theorem exact_matched (ha : Function.Surjective a) (hb : Function.Surjective b)
    {W : Set A} (h : relativeExact A pr W) (k : relativeExact B pr (b.ker : Set B)) :
    relativeExact (matched a b) pr (leftMatch a b ⁻¹' W) := by
  apply relative_pair _ (left_surjective hb) (right_surjective ha) h
  · rw [matching_kernel]
    exact k
  exact fun _ h1 h2 => Subtype.ext (Prod.ext h1 h2)

theorem guide_matched (ha : Function.Surjective a) (hb : Function.Surjective b)
    {W : Set A} (h : GuideAt A pr W) (k : relativeExact B pr (b.ker : Set B)) :
    GuideAt (matched a b) pr (leftMatch a b ⁻¹' W) := by
  apply guide_pair _ (left_surjective hb) (right_surjective ha) h
  · rw [matching_kernel]
    exact k
  exact fun _ h1 h2 => Subtype.ext (Prod.ext h1 h2)

theorem coprime_matched [Group.IsNilpotent C] [Finite I]
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hc : countsCoprime B) (hi : Function.Injective pr) (h : Guide A pr) :
    Guide (matched a b) pr :=
  guide_of_subset (guide_matched ha hb (guide_univ.mpr h) (relative_coprime hb hc hi))

end Subdirect

end SylowAssembly

#print axioms SylowAssembly.relative_subset
#print axioms SylowAssembly.relative_coset
#print axioms SylowAssembly.projected_sylow
#print axioms SylowAssembly.projected_hit
#print axioms SylowAssembly.relative_product
#print axioms SylowAssembly.relative_pi
#print axioms SylowAssembly.hit_pair
#print axioms SylowAssembly.relative_fit
#print axioms SylowAssembly.relative_pair
#print axioms SylowAssembly.guide_pair
#print axioms SylowAssembly.kernel_transitive
#print axioms SylowAssembly.relative_coprime
#print axioms SylowAssembly.left_surjective
#print axioms SylowAssembly.right_surjective
#print axioms SylowAssembly.matching_kernel
#print axioms SylowAssembly.exact_matched
#print axioms SylowAssembly.guide_matched
#print axioms SylowAssembly.coprime_matched
