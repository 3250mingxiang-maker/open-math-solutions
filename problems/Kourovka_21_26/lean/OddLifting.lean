import SimpleLayers
import CommutingLinear

/-!
# Exact prescriptions and the binary step

Combine the translated linear result with the alignment identities.
In particular every finite solvable group admits simultaneous exact
prescription for all the odd primes. The criterion with commutation
in every quotient also allows two.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Simultaneous containment at a fixed quotient point -/

section ExactStep

variable {G Q I : Type} [Group G] [Group Q] {r p : ℕ}
  {pr : I → ℕ} {f : G →* Q}

theorem module_sum (F : KernelModule G r f.ker) (x y : F.V) :
    (F.e (x+y)).val = (F.e x).val * (F.e y).val := by
  have h := F.sub (x+y) y
  rw [add_sub_cancel_right] at h
  exact (mul_inv_eq_iff_eq_mul.mp h.symm)

theorem same_at_kernel [Finite G] [Fact r.Prime] (h : IsPGroup r f.ker)
    (P R : Sylow r G) (x : G) (a b : f.ker) :
    hit P R (b.val*x) ≤ hit P R (a.val*x) := by
  intro z hz
  apply recover_hit f h _ _ _ hz.1 _ (fun he => (he rfl).elim)
  rw [shadow_eq_of_map_eq f _ _ (show f (a.val*x) = f (b.val*x) by
    rw [map_mul,map_mul,show f a.val = 1 from a.property,show f b.val = 1 from b.property])]
  exact hit_maps_le _ _ _ _ ⟨_,hz,rfl⟩

variable [Finite G] [Fact r.Prime] [Finite I] [∀ i, Fact (pr i).Prime]

/-- Shadow elements act on the kernel through their lifts in the fixed left Sylow. -/
def overPoint (f : G →* Q) (P R : Sylow p G) (x : G) :=
  P.toSubgroup ⊓ (shadow f P R x).comap f

omit [Finite I] [∀ i, Fact (pr i).Prime] in
theorem lifted_hit [Fact p.Prime] (h : elemSection r f.ker) (F : KernelModule G r f.ker)
    (hn : p ≠ r) (P R : Sylow p G) (x : G) :
    ∃ t : F.V, ∀ v : F.V, ∀ z, z ∈ hit P R ((F.e v).val * x) ↔
      z ∈ overPoint f P R x ∧ F.ρ z (v + t) = v + t := by
  obtain ⟨w,hw⟩ := shifted_hit f (element_group h) hn P R x
  obtain ⟨t,rfl⟩ := F.e.surjective w
  refine ⟨t,fun v z => ?_⟩
  rw [module_fixed,module_sum,hw _ (F.e v).property]
  exact and_assoc.symm

def exactAt (f : G →* Q) (pr : I → ℕ)
    (P R : (i : I) → Sylow (pr i) G) (x : G) : Prop :=
  ∀ a : I → f.ker, ∃ b : f.ker, ∀ i,
    hit (P i) (R i) (b.val * x) ≤ hit (P i) (R i) ((a i).val * x)

theorem exact_modulo {B : Type} [Group B] (π : Q →* B)
    (hz : ∀ x : G, π (f x) = 1 → ∀ y ∈ f.ker, Commute x y)
    (h : elemSection r f.ker) (hi : Function.Injective pr)
    (P R : (i : I) → Sylow (pr i) G) (x : G)
    (hc : ∀ i j, i ≠ j → pr i ≠ r → pr j ≠ r →
      ∀ s ∈ shadow f (P i) (R i) x, ∀ t ∈ shadow f (P j) (R j) x, Commute (π s) (π t)) :
    exactAt f pr P R x := by
  intro a
  obtain ⟨F⟩ := module_exists h
  let K := {i : I // pr i ≠ r}
  let L (i : K) := overPoint f (P i.val) (R i.val) x
  have : ∀ i : K, Fact (pr i.val).Prime := fun i => inferInstanceAs (Fact (pr i.val).Prime)
  let T (i : K) := F.ρ.comp (L i).subtype
  have ht : Pairwise fun i j => ∀ s t, Commute (T i s) (T j t) := by
    intro i j hij s t
    have hst := hc i.val j.val (Subtype.val_injective.ne hij) i.property j.property
      (f s.val) s.property.2 (f t.val) t.property.2
    change F.ρ s.val * F.ρ t.val = F.ρ t.val * F.ρ s.val
    rw [← map_mul,← map_mul]
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    apply LinearEquiv.ext
    intro v
    refine (module_fixed F _ v).mpr (hz _ ?_ _ (F.e v).property)
    rw [map_mul,map_inv,map_mul,map_mul,map_mul,map_inv,map_mul,map_mul,hst.eq,mul_inv_cancel]
  choose t ht' using fun i : K => lifted_hit h F i.property (P i.val) (R i.val) x
  have hp (i : K) : IsPGroup (pr i.val) (L i) := (P i.val).isPGroup.to_inf_left
  let u (i : K) := F.e.symm (a i.val)
  obtain ⟨v,hv⟩ := SylowLinear.linear_selection (pr:=fun i : K => pr i.val)
    T (hi.comp Subtype.val_injective) hp (fun i => i.property) ht (fun i => u i + t i) t
  refine ⟨F.e v,fun i => ?_⟩
  by_cases he : pr i = r
  · subst r
    exact same_at_kernel (element_group h) (P i) (R i) x _ _
  let j : K := ⟨i,he⟩
  intro z hz
  obtain ⟨hl,hz'⟩ := (ht' j v z).mp hz
  have he' : F.e (u j) = a i := F.e.apply_symm_apply _
  rw [← he']
  exact (ht' j (u j) z).mpr ⟨hl,hv j (⟨z,hl⟩ : L j) hz'⟩

theorem exact_point (h : elemSection r f.ker) (hi : Function.Injective pr)
    (P R : (i : I) → Sylow (pr i) G) (x : G)
    (hc : ∀ i j, i ≠ j → pr i ≠ r → pr j ≠ r →
      ∀ s ∈ shadow f (P i) (R i) x, ∀ t ∈ shadow f (P j) (R j) x, Commute s t) :
    exactAt f pr P R x :=
  exact_modulo (MonoidHom.id Q) (fun _ hx _ hy => h.1 _ hx _ hy) h hi P R x hc

def exactStep (f : G →* Q) (pr : I → ℕ) : Prop :=
  ∀ P R : (i : I) → Sylow (pr i) G, ∀ x : G,
    (∀ i, Minimal (· ∈ Set.range (shadow f (P i) (R i))) (shadow f (P i) (R i) x)) →
    exactAt f pr P R x

omit [Finite G] [Finite I] [∀ i, Fact (pr i).Prime] in
theorem step_kernel (h : exactStep f pr) : KernelStep f pr := by
  intro P R x hm a
  obtain ⟨b,hb⟩ := h P R x hm a
  exact ⟨b,fun i => ⟨1,one_mem _,by rw [one_mul]; exact hb i⟩⟩

theorem elementary_exact (hf : Function.Surjective f) (h : elemSection r f.ker)
    (hi : Function.Injective pr)
    (hc : ∀ i j, i ≠ j → pr i ≠ r → pr j ≠ r →
      ∀ s ∈ active (pr i) Q, ∀ t ∈ active (pr j) Q, Commute s t) : exactStep f pr := by
  intro P R x hm
  apply exact_point h hi
  intro i j hij hri hrj s hs t ht
  exact hc i j hij hri hrj s (SylowPower.shadow_active hf _ _ _ (hm i) hs) t
    (SylowPower.shadow_active hf _ _ _ (hm j) ht)

theorem elementary_odd (hf : Function.Surjective f) (h : elemSection r f.ker)
    (hi : Function.Injective pr) (hc : OddComm pr Q) : exactStep f pr :=
  elementary_exact hf h hi (fun _ _ hij _ _ => hc hij)

omit [Fact r.Prime] in
theorem full_binary (hf : Function.Surjective f) (h : elemSection 2 f.ker)
    (hi : Function.Injective pr) (hc : OddComm pr Q) :
    FullStep pr f (fun _ => True) (fun _ => True) := by
  intro P R X Y x _ hm a b
  obtain ⟨c,hc'⟩ := elementary_odd hf h hi hc X Y x hm b
  refine ⟨c,1,one_mem _,trivial,?_,fun i => ⟨1,one_mem _,?_⟩⟩
  · rw [one_mul]
    exact same_at_kernel (element_group h) P R x _ _
  rw [one_mul]
  exact hc' i

end ExactStep

/- ## Odd prescriptions without left multipliers -/

section LiteralGuide

variable {G Q I : Type} [Group G] [Group Q] {pr : I → ℕ} {f : G →* Q}

def exactGuide (G : Type) [Group G] (pr : I → ℕ) : Prop :=
  ∀ P R : (i : I) → Sylow (pr i) G, ∀ t : I → G, ∃ x : G, ∀ i,
    hit (P i) (R i) x ≤ hit (P i) (R i) (t i)

/-- Exact prescription, with the simultaneous witness in a specified set. -/
def relativeExact (G : Type) [Group G] (pr : I → ℕ) (W : Set G) : Prop :=
  ∀ P R : (i : I) → Sylow (pr i) G, ∀ t : I → G, ∃ x ∈ W,
    ∀ i, hit (P i) (R i) x ≤ hit (P i) (R i) (t i)

theorem relative_univ : relativeExact G pr Set.univ ↔ exactGuide G pr := by
  simp only [relativeExact, exactGuide, Set.mem_univ, true_and]

theorem guide_exact (h : exactGuide G pr) : Guide G pr := by
  intro P R t
  obtain ⟨x,hx⟩ := h P R t
  exact ⟨x,fun i => ⟨1,one_mem _,by rw [one_mul]; exact hx i⟩⟩

theorem exact_minima (h : exactGuide G pr) (P R : (i : I) → Sylow (pr i) G)
    (M : I → Subgroup G) (hm : ∀ i, Minimal (· ∈ Set.range (hit (P i) (R i))) (M i)) :
    ∃ x, ∀ i, hit (P i) (R i) x = M i := by
  choose t ht using fun i => (hm i).1
  obtain ⟨x,hx⟩ := h P R t
  refine ⟨x,fun i => ?_⟩
  have hle := (hx i).trans (ht i).le
  exact le_antisymm hle ((hm i).2 ⟨x,rfl⟩ hle)

theorem singleton_exact [Subsingleton G] : exactGuide G pr :=
  fun P R t => ⟨1,fun i => by rw [Subsingleton.elim (t i) 1]⟩

variable [Finite G] [∀ i, Fact (pr i).Prime]

theorem relative_step {W : Set Q} (hf : Function.Surjective f) (h : relativeExact Q pr W)
    (step : exactStep f pr) : relativeExact G pr (f ⁻¹' W) := by
  have : Finite Q := Finite.of_surjective f hf
  intro P R t
  choose y hm _ hy using fun i => minimal_shadow_lift f (P i) (R i) (t i)
  obtain ⟨q,hw,hq⟩ := h (fun i => (P i).mapSurjective hf) (fun i => (R i).mapSurjective hf)
    (fun i => f (y i))
  obtain ⟨x,rfl⟩ := hf q
  have hx (i) : shadow f (P i) (R i) x ≤ shadow f (P i) (R i) (y i) := by
    rw [shadow_eq_hit f hf,shadow_eq_hit f hf]
    exact hq i
  have hm' (i) : Minimal (· ∈ Set.range (shadow f (P i) (R i))) (shadow f (P i) (R i) x) := by
    rw [le_antisymm (hx i) ((hm i).2 ⟨x,rfl⟩ (hx i))]
    exact hm i
  choose b hb hsub using fun i => refine_coset f (P i) (R i) (hx i)
  obtain ⟨v,hv⟩ := step P R x hm' (fun i => ⟨b i,hb i⟩)
  refine ⟨v.val*x,?_,fun i => (hv i).trans ((hsub i).trans (hy i))⟩
  change f (v.val*x) ∈ W
  rwa [map_mul,show f v.val = 1 from v.property,one_mul]

theorem exact_lift (hf : Function.Surjective f) (h : exactGuide Q pr)
    (step : exactStep f pr) : exactGuide G pr :=
  relative_univ.mp (relative_step hf (relative_univ.mpr h) step)

theorem prime_chief {p : ℕ} [Fact p.Prime] {N : Subgroup G}
    (h : IsPGroup p N) (hn : chief N) : elemSection p N := by
  have : Group.IsNilpotent N := h.isNilpotent
  obtain ⟨q,hq,he⟩ := elementary_chief hn
  have : Fact q.Prime := ⟨hq⟩
  by_cases hne : p = q
  · exact hne.symm ▸ he
  have hd := IsPGroup.disjoint_of_ne p q hne N N h (element_group he)
  exact (hn.1.2 (disjoint_self.mp hd)).elim

variable [Finite I]



def all_commute (G : Type) [Group G] (pr : I → ℕ) : Prop :=
  ∀ (K : Type) [Group K] (g : G →* K), Function.Surjective g → OddComm pr K

theorem exact_solvable (hi : Function.Injective pr) (H : Type) [Group H] [Finite H]
    [Group.IsSolvable H] (hc : all_commute H pr) : exactGuide H pr := by
  cases subsingleton_or_nontrivial H with
  | inl h => exact singleton_exact
  | inr h =>
    obtain ⟨N,-,hm⟩ := exists_minimal_le_of_wellFoundedLT
      (fun M : Subgroup H => M.Normal ∧ M ≠ ⊥) ⊤ ⟨inferInstance,top_ne_bot⟩
    have : N.Normal := hm.1.1
    obtain ⟨r,hr,he⟩ := elementary_chief hm
    have : Fact r.Prime := ⟨hr⟩
    have hcard : Nat.card (H ⧸ N) < Nat.card H := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hm.1.2)
    have hq := QuotientGroup.mk'_surjective N
    have h₀ : all_commute (H ⧸ N) pr := fun K _ g hg =>
      hc K (g.comp (QuotientGroup.mk' N)) (hg.comp hq)
    apply exact_lift hq (exact_solvable hi (H ⧸ N) h₀)
    apply elementary_odd hq (r:=r) _ hi (hc _ _ hq)
    rwa [QuotientGroup.ker_mk']
termination_by Nat.card H

theorem exact_odd_solvable (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (H : Type) [Group H] [Finite H] [Group.IsSolvable H] : exactGuide H pr := by
  apply exact_solvable hi H
  intro K _ g hg
  have : Finite K := Finite.of_surjective _ hg
  have : Group.IsSolvable K := Group.isSolvable_of_surjective hg
  exact odd_comm_solvable hi hn K

end LiteralGuide

/- ## Abelian Sylows and the common core -/

section Brodkey

variable {G Q I : Type} [Group G] [Group Q] {pr : I → ℕ} {f : G →* Q}
  {p : ℕ} [Fact p.Prime] [Finite G]

def abelianSylows (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ P : Sylow p G, ∀ x ∈ P.toSubgroup, ∀ y ∈ P.toSubgroup, Commute x y

/-- Brodkey's conclusion for any inclusion-minimal intersection, and
for arbitrary left and right Sylows. -/
theorem minimal_in_every (ha : abelianSylows p G) (P R : Sylow p G) {M : Subgroup G}
    (hm : Minimal (· ∈ Set.range (hit P R)) M) (U : Sylow p G) : M ≤ U.toSubgroup := by
  obtain ⟨x,rfl⟩ := hm.1
  let C := centralizer (hit P R x : Set G)
  have hl : P.toSubgroup ≤ C := fun g hg =>
    mem_centralizer_iff.mpr fun z hz => (ha P _ hz.1 _ hg).eq
  have hr : (x • R).toSubgroup ≤ C := fun g hg =>
    mem_centralizer_iff.mpr fun z hz => (ha (x • R) _ hz.2 _ hg).eq
  obtain ⟨T,hT⟩ := (U.isPGroup.comap_of_injective C.subtype C.subtype_injective).exists_le_sylow
  obtain ⟨g,hg⟩ := exists_smul_eq C T ((x • R).subtype hr)
  obtain ⟨y,hy⟩ := exists_smul_eq G R (g.val • U)
  have he : hit P R y ≤ hit P R x := by
    rw [hit,hy]
    rintro _ ⟨hp,t,ht,rfl⟩
    have hf : g.val * t * g.val⁻¹ ∈ C := hl hp
    have htc : t ∈ C := (Subgroup.mem_normalizer_iff.mp
      (Subgroup.le_normalizer g.property) t).mpr hf
    let v : C := ⟨t,htc⟩
    have h' : g * v * g⁻¹ ∈ ((x • R).subtype hr).toSubgroup := by
      rw [← hg]
      exact ⟨v,hT (show v ∈ U.toSubgroup.comap C.subtype from ht),rfl⟩
    exact ⟨hp,h'⟩
  intro z hz
  have hh : z ∈ (y • R).toSubgroup := (hm.2 ⟨y,rfl⟩ he hz).2
  rw [hy] at hh
  have hy' : g.val⁻¹ * z * g.val⁻¹⁻¹ ∈ (g.val⁻¹ • (g.val • U)).toSubgroup :=
    ⟨z,hh,rfl⟩
  have hc := mem_centralizer_iff.mp (C.inv_mem g.property) z hz
  rwa [inv_smul_smul,← hc,mul_inv_cancel_right] at hy'

theorem active_core (ha : abelianSylows p G) : IsPGroup p (active p G) := by
  let U : Sylow p G := default
  apply U.isPGroup.to_le
  rw [active,Subgroup.normalClosure,Subgroup.closure_le]
  intro y hy
  obtain ⟨z,⟨P,R,M,hm,hz⟩,he⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨g,rfl⟩ := isConj_iff.mp he
  have h := minimal_in_every ha P R hm (g⁻¹ • U) hz
  have hh : g * z * g⁻¹ ∈ (g • (g⁻¹ • U)).toSubgroup := ⟨z,h,rfl⟩
  rwa [smul_inv_smul] at hh

theorem abelian_image (hf : Function.Surjective f) (ha : abelianSylows p G) :
    abelianSylows p Q := by
  intro Z
  obtain ⟨P,rfl⟩ := Sylow.mapSurjective_surjective hf p Z
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (ha P _ hx _ hy).map f

theorem core_iff : IsPGroup p (active p G) ↔
    ∃ P R : Sylow p G, (hit P R 1).Normal := by
  constructor
  · intro hp
    let P : Sylow p G := default
    obtain ⟨M,-,hm⟩ := exists_minimal_le_of_wellFoundedLT
      (· ∈ Set.range (hit P P)) (hit P P 1) ⟨1,rfl⟩
    obtain ⟨x,rfl⟩ := hm.1
    refine ⟨P,x • P,?_⟩
    have he : hit P (x • P) 1 = active p G := by
      have hi : hit P (x • P) 1 = hit P P x := by simp [hit]
      rw [hi]
      exact le_antisymm (minimal_le_active P P hm)
        (le_inf (hp.le_sylow_of_normal P) (hp.le_sylow_of_normal (x • P)))
    rw [he]
    infer_instance
  rintro ⟨P,R,hn⟩
  let C := hit P R 1
  have hc : IsPGroup p C := P.isPGroup.to_inf_left
  apply hc.to_le
  apply normalClosure_le_normal
  rintro z ⟨X,Y,M,hm,hz⟩
  obtain ⟨g,rfl⟩ := exists_smul_eq G P X
  obtain ⟨y,hy⟩ := exists_smul_eq G Y (g • ((1 : G) • R))
  have hl : hit (g • P) Y y ≤ C := by
    rw [hit,hy]
    rintro _ ⟨⟨a,ha,rfl⟩,b,hb,he⟩
    change g*b*g⁻¹ = g*a*g⁻¹ at he
    have hab := mul_left_cancel (mul_right_cancel he)
    subst b
    exact hn.conj_mem _ ⟨ha,hb⟩ _
  obtain ⟨s,rfl⟩ := hm.1
  exact hl (hm.2 ⟨y,rfl⟩ (hl.trans (le_inf
    (hc.le_sylow_of_normal _) (hc.le_sylow_of_normal _))) hz)

variable [∀ i, Fact (pr i).Prime] [Finite I]

omit [Finite G] [Finite I] in
theorem commute_cores (hi : Function.Injective pr)
    (h : ∀ i, IsPGroup (pr i) (active (pr i) G)) : OddComm pr G := by
  intro i j hij x hx y hy
  exact Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance
    (IsPGroup.disjoint_of_ne _ _ (hi.ne hij) _ _ (h i) (h j)) x y hx hy

def all_cores (G : Type) [Group G] (pr : I → ℕ) : Prop :=
  ∀ (K : Type) [Group K] (g : G →* K), Function.Surjective g →
    ∀ i, IsPGroup (pr i) (active (pr i) K)

theorem exact_cores [Group.IsSolvable G] (hi : Function.Injective pr)
    (h : all_cores G pr) : exactGuide G pr := by
  apply exact_solvable hi G
  intro K _ g hg
  have : Finite K := Finite.of_surjective _ hg
  exact commute_cores hi (h K g hg)

theorem exact_abelian [Group.IsSolvable G] (hi : Function.Injective pr)
    (ha : ∀ i, abelianSylows (pr i) G) : exactGuide G pr := by
  apply exact_cores hi
  intro K _ g hg i
  have : Finite K := Finite.of_surjective _ hg
  exact active_core (abelian_image hg (ha i))

end Brodkey

/- ## Preserving exact odd prescriptions along solvable kernels -/

section ExactOdd

variable {G Q I : Type} [Group G] [Group Q] {pr : I → ℕ} {f : G →* Q}
  [Finite I] [∀ i, Fact (pr i).Prime]

def oddSharp (pr : I → ℕ) (G : Type) [Group G] := OddComm pr G ∧ exactGuide G pr

omit [Finite I] in
theorem sharp_injective [Finite G] (hf : Function.Surjective f)
    (he : f.ker = ⊥) (h : oddSharp pr Q) : oddSharp pr G := by
  refine ⟨?_,exact_lift hf h.2 ?_⟩
  · intro i j hij x hx y hy
    apply (MonoidHom.ker_eq_bot_iff f).mp he
    rw [map_mul,map_mul]
    exact h.1 hij _ (map_active_le f hf ⟨x,hx,rfl⟩) _ (map_active_le f hf ⟨y,hy,rfl⟩)
  intro P R x _ a
  have hs : Subsingleton f.ker := by rw [he]; infer_instance
  exact ⟨1,fun i => by rw [Subsingleton.elim (a i) 1]⟩

theorem sharp_solvable (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2)
    (top : oddSharp pr Q)
    (H : Type) [Group H] [Finite H] (d : H →* Q)
    (hd : Function.Surjective d) [Group.IsSolvable d.ker] : oddSharp pr H := by
  by_cases hb : d.ker = ⊥
  · exact sharp_injective hd hb top
  obtain ⟨N,hle,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Subgroup H => M.Normal ∧ M ≠ ⊥) d.ker ⟨inferInstance,hb⟩
  have : N.Normal := hm.1.1
  have hs : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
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
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hm.1.2)
  obtain ⟨hc,hh⟩ := sharp_solvable hi hn top (H ⧸ N) e
    (QuotientGroup.lift_surjective_of_surjective N d hd hle)
  have hq := QuotientGroup.mk'_surjective N
  obtain ⟨r,hr,he⟩ := elementary_chief hm
  have : Fact r.Prime := ⟨hr⟩
  refine ⟨pass_commutation hi hn H N hm hs hc,exact_lift hq hh (elementary_odd hq (r:=r) ?_ hi hc)⟩
  rwa [QuotientGroup.ker_mk']
termination_by Nat.card H

end ExactOdd

end SylowAssembly

#print axioms SylowAssembly.module_sum
#print axioms SylowAssembly.same_at_kernel
#print axioms SylowAssembly.lifted_hit
#print axioms SylowAssembly.exact_modulo
#print axioms SylowAssembly.exact_point
#print axioms SylowAssembly.step_kernel
#print axioms SylowAssembly.elementary_exact
#print axioms SylowAssembly.elementary_odd
#print axioms SylowAssembly.full_binary
#print axioms SylowAssembly.relative_univ
#print axioms SylowAssembly.guide_exact
#print axioms SylowAssembly.exact_minima
#print axioms SylowAssembly.singleton_exact
#print axioms SylowAssembly.relative_step
#print axioms SylowAssembly.exact_lift
#print axioms SylowAssembly.prime_chief
#print axioms SylowAssembly.exact_solvable
#print axioms SylowAssembly.exact_odd_solvable
#print axioms SylowAssembly.minimal_in_every
#print axioms SylowAssembly.active_core
#print axioms SylowAssembly.abelian_image
#print axioms SylowAssembly.core_iff
#print axioms SylowAssembly.commute_cores
#print axioms SylowAssembly.exact_cores
#print axioms SylowAssembly.exact_abelian
#print axioms SylowAssembly.sharp_injective
#print axioms SylowAssembly.sharp_solvable
