import CyclicLayer

/-!
# Literal prescription through nilpotent kernels

The shadows need only commute at the chosen point. In particular this
applies to arbitrary nilpotent kernels below the alternating layers.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Exact lifting through a central part of a kernel -/

section CentralLift

variable {G H Q I : Type} [Group G] [Group H] [Group Q] {pr : I → ℕ}
  {p r : ℕ} {f : G →* Q} {q : G →* H} {π : H →* Q}

def commutingShadows (f : G →* Q) (pr : I → ℕ) (P R : (i : I) → Sylow (pr i) G) (x : G) : Prop :=
  Pairwise fun i j => ∀ s ∈ shadow f (P i) (R i) x, ∀ t ∈ shadow f (P j) (R j) x, Commute s t

theorem map_shadow (h : π.comp q = f) (P R : Sylow p G) (x : G) :
    (shadow q P R x).map π ≤ shadow f P R x := by
  rw [shadow,shadow,← h,← Subgroup.map_map,← Subgroup.map_map]
  exact le_inf (Subgroup.map_mono inf_le_left) (Subgroup.map_mono inf_le_right)

theorem central_part {D : Subgroup G} [Group.IsNilpotent D] (hd : D ≠ ⊥) :
    insideCenter D ≠ ⊥ := by
  have : Nontrivial D := (Subgroup.nontrivial_iff_ne_bot D).mpr hd
  intro he
  apply Group.IsNilpotent.center_ne_bot D
  refine (eq_bot_iff_forall _).mpr fun a ha => Subtype.ext ?_
  apply (eq_bot_iff_forall _).mp he a.val
  exact ⟨a.property,mem_centralizer_iff.mpr fun b hb =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp ha ⟨b,hb⟩)⟩

theorem nilpotent_below [Group.IsNilpotent f.ker] (hq : Function.Surjective q)
    (h : π.comp q = f) : Group.IsNilpotent π.ker := by
  subst f
  let a := (q.comp (π.comp q).ker.subtype).codRestrict π.ker (fun z => z.property)
  apply Group.nilpotent_of_surjective a
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := hq x
  exact ⟨⟨y,hx⟩,rfl⟩

variable [Finite G] [Fact p.Prime]

theorem through_shadow (hq : Function.Surjective q) (h : π.comp q = f)
    (P R : Sylow p G) (x : G) :
    shadow π (P.mapSurjective hq) (R.mapSurjective hq) (q x) = shadow f P R x := by
  rw [shadow,shadow,← h,SylowTransfer.map_smul π,SylowTransfer.map_smul (π.comp q),
    Sylow.coe_mapSurjective,Sylow.coe_mapSurjective]
  simp only [Subgroup.map_map,MonoidHom.comp_apply]

variable [Finite I] [∀ i, Fact (pr i).Prime]

theorem central_pass [Fact r.Prime] (hq : Function.Surjective q) (h : π.comp q = f)
    (hr : elemSection r q.ker) (hz : q.ker ≤ centralizer (f.ker : Set G))
    (hi : Function.Injective pr) (P R : (i : I) → Sylow (pr i) G) (x : G)
    (hc : commutingShadows f pr P R x)
    (top : exactAt π pr (fun i => (P i).mapSurjective hq)
      (fun i => (R i).mapSurjective hq) (q x)) : exactAt f pr P R x := by
  subst f
  intro a
  obtain ⟨⟨v,hv⟩,ht⟩ := top (fun i => ⟨q (a i).val,(a i).property⟩)
  obtain ⟨b,rfl⟩ := hq v
  have hb : b ∈ (π.comp q).ker := hv
  have hsh (i : I) :
      shadow q (P i) (R i) (b*x) ≤ shadow q (P i) (R i) ((a i).val*x) := by
    rw [shadow_eq_hit _ hq,shadow_eq_hit _ hq,map_mul,map_mul]
    exact ht i
  choose d hd he using fun i => refine_coset q (P i) (R i) (hsh i)
  have hm : exactAt q pr P R (b*x) := by
    apply exact_modulo π _ hr hi
    · intro i j hij _ _ u hu w hw
      have ha (k : I) : (shadow q (P k) (R k) (b*x)).map π ≤
          shadow (π.comp q) (P k) (R k) x := by
        rw [← shadow_eq_of_map_eq _ _ _ (show (π.comp q) (b*x) = (π.comp q) x by
          rw [map_mul,show (π.comp q) b = 1 from hb,one_mul])]
        exact map_shadow rfl _ _ _
      exact hc hij _ (ha i ⟨u,hu,rfl⟩) _ (ha j ⟨w,hw,rfl⟩)
    exact fun y hy z hz' => mem_centralizer_iff.mp (hz hz') y hy
  obtain ⟨c,hle⟩ := hm (fun i => ⟨d i,hd i⟩)
  have hck : c.val ∈ (π.comp q).ker := by
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,show q c.val = 1 from c.property,map_one]
  refine ⟨⟨c.val*b,mul_mem hck hb⟩,fun i => ?_⟩
  change hit (P i) (R i) (c.val*b*x) ≤ _
  rw [mul_assoc]
  exact (hle i).trans (he i)

theorem nilpotent_point (hi : Function.Injective pr)
    (A : Type) [Group A] [Finite A] (d : A →* Q) [Group.IsNilpotent d.ker]
    (P R : (i : I) → Sylow (pr i) A) (x : A)
    (hc : commutingShadows d pr P R x) : exactAt d pr P R x := by
  by_cases ht : d.ker = ⊥
  · have : Subsingleton d.ker := by rw [ht]; infer_instance
    intro a
    refine ⟨1,fun i => ?_⟩
    rw [Subsingleton.elim (a i) 1]
  obtain ⟨N,hn,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun T : Subgroup A => T.Normal ∧ T ≠ ⊥) (insideCenter d.ker)
    ⟨inferInstance,central_part ht⟩
  have : N.Normal := hm.1.1
  have hk : N ≤ d.ker := hn.trans inf_le_left
  have : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective hk)
  have hcard : Nat.card (A ⧸ N) < Nat.card A := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hm.1.2)
  let q := QuotientGroup.mk' N
  let u := QuotientGroup.lift N d hk
  have hq := QuotientGroup.mk'_surjective N
  have he : u.comp q = d := QuotientGroup.lift_comp_mk' N d hk
  have : Group.IsNilpotent u.ker := nilpotent_below hq he
  obtain ⟨s,hs,hS⟩ := elementary_chief hm
  have : Fact s.Prime := ⟨hs⟩
  apply central_pass hq he (r:=s) _ _ hi P R x hc
  · apply nilpotent_point hi (A ⧸ N) u
    intro i j hij
    rw [through_shadow hq he,through_shadow hq he]
    exact hc hij
  · rwa [QuotientGroup.ker_mk']
  rw [QuotientGroup.ker_mk']
  exact hn.trans inf_le_right
termination_by Nat.card A
decreasing_by exact hcard

theorem nilpotent_step [Group.IsNilpotent f.ker] (hf : Function.Surjective f)
    (hi : Function.Injective pr) (hc : OddComm pr Q) : exactStep f pr := by
  intro P R x hx
  refine nilpotent_point hi G f P R x ?_
  intro i j hij a ha b hb
  exact hc hij _ (SylowPower.shadow_active hf _ _ _ (hx i) ha)
    _ (SylowPower.shadow_active hf _ _ _ (hx j) hb)

theorem exact_nilpotent_kernel [Group.IsNilpotent f.ker] (hf : Function.Surjective f)
    (hi : Function.Injective pr) (hc : OddComm pr Q) (h : exactGuide Q pr) :
    exactGuide G pr := exact_lift hf h (nilpotent_step hf hi hc)

theorem relative_nilpotent_kernel [Group.IsNilpotent f.ker] (hf : Function.Surjective f)
    (hi : Function.Injective pr) (hc : OddComm pr Q) {W : Set Q} (h : relativeExact Q pr W) :
    relativeExact G pr (f ⁻¹' W) := relative_step hf h (nilpotent_step hf hi hc)

theorem metanilpotent [Group.IsNilpotent f.ker] [Group.IsNilpotent Q]
    (hf : Function.Surjective f) (hi : Function.Injective pr) :
    relativeExact G pr (f.ker : Set G) := by
  have : Finite Q := Finite.of_surjective _ hf
  exact relative_nilpotent_kernel hf hi (nilpotent_actives hi) nilpotent_literal

end CentralLift

/- ## Nilpotent kernels below the alternating layers -/

section Middle

variable {G B C I : Type} [Group G] [Group B] [Group C] {pr : I → ℕ}
  {f : G →* B} {q : B →* C}

theorem hit_cast {p r : ℕ} (e : p = r) (P R : Sylow p G) (x : G) :
    hit (e ▸ P : Sylow r G) (e ▸ R : Sylow r G) x = hit P R x := by
  subst r
  rfl

theorem relative_list [Finite G] [Finite I] [∀ i, Fact (pr i).Prime]
    (hi : Function.Injective pr) {W : Set G}
    (h : ∀ {J : Type} [Finite J] {p : J → ℕ} [∀ j, Fact (p j).Prime],
      Function.Injective p → (∀ j, p j ≠ 2) → relativeExact G (prependTwo p) W) :
    relativeExact G pr W := by
  classical
  intro P R t
  let J := {i : I // pr i ≠ 2}
  let r : J → ℕ := fun j => pr j.val
  have : ∀ j : J, Fact (r j).Prime := fun j => inferInstanceAs (Fact (pr j.val).Prime)
  have aux : ∃ (X Y : Sylow 2 G) (a : G), ∀ i, pr i = 2 →
      (∀ x, hit X Y x = hit (P i) (R i) x) ∧ t i = a := by
    by_cases he : ∃ i, pr i = 2
    · obtain ⟨j,hj⟩ := he
      refine ⟨hj ▸ P j,hj ▸ R j,t j,fun i h2 => ?_⟩
      have he' := hi (h2.trans hj.symm)
      subst i
      exact ⟨hit_cast hj (P j) (R j),rfl⟩
    exact ⟨default,default,1,fun i he' => (he ⟨i,he'⟩).elim⟩
  obtain ⟨X,Y,a,hxy⟩ := aux
  let L : (j : Option J) → Sylow (prependTwo r j) G
    | none => X
    | some j => P j.val
  let T : (j : Option J) → Sylow (prependTwo r j) G
    | none => Y
    | some j => R j.val
  let u : Option J → G
    | none => a
    | some j => t j.val
  obtain ⟨x,hx,hh⟩ := h (p:=r) (hi.comp Subtype.val_injective) (fun j => j.property) L T u
  refine ⟨x,hx,fun i => ?_⟩
  by_cases he : pr i = 2
  · obtain ⟨h1,h2⟩ := hxy i he
    rw [h2,← h1,← h1]
    exact hh none
  exact hh (some ⟨i,he⟩)

theorem alternating_lift [Finite G] [Group.IsNilpotent f.ker] [Group.IsNilpotent C]
    (hf : Function.Surjective f) (h : alternatingOver C q)
    (hc : ∀ P : Sylow 2 C, IsCyclic P.toSubgroup) [Finite I] [∀ i, Fact (pr i).Prime]
    (hi : Function.Injective pr) : relativeExact G pr ((q.comp f).ker : Set G) := by
  have : Finite B := Finite.of_surjective f hf
  apply relative_list hi
  intro J _ p _ hp hn
  have : ∀ i, Fact (prependTwo p i).Prime := prepend_primes
  obtain ⟨ho,ht⟩ := nilpotent_five_chain h hc hp hn
  exact relative_nilpotent_kernel (f:=f) hf (prepend_injective hp hn) ho ht

/-- Nilpotent kernel and top, with any finite number of A5-power
layers in between. The top at two must be cyclic if there are such
layers. No bound on the multiplicities or the number of primes. -/
def alternatingMiddle (G : Type) [Group G] : Prop :=
  ∃ (B : Type) (_ : Group B) (f : G →* B), Function.Surjective f ∧ Group.IsNilpotent f.ker ∧
    (Group.IsNilpotent B ∨ ∃ (C : Type) (_ : Group C) (q : B →* C),
      alternatingOver C q ∧ Group.IsNilpotent C ∧ ∀ P : Sylow 2 C, IsCyclic P.toSubgroup)

theorem middle_exact [Finite G] [Finite I] [∀ i, Fact (pr i).Prime]
    (h : alternatingMiddle G) (hi : Function.Injective pr) : exactGuide G pr := by
  obtain ⟨B,_,f,hf,_,h⟩ := h
  apply relative_univ.mp
  rcases h with h|⟨C,_,q,hq,_,hc⟩
  · exact relative_subset (Set.subset_univ _) (metanilpotent hf hi)
  exact relative_subset (Set.subset_univ _) (alternating_lift hf hq hc hi)

theorem middle_diagonal :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G → alternatingMiddle G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  intro G _ _ _ h
  let r := fun i : (Nat.card G).primeFactors => (i : ℕ)
  have : ∀ i, Fact (r i).Prime := fun i => ⟨Nat.prime_of_mem_primeFactors i.property⟩
  exact diagonal_of_guide (guide_exact (middle_exact (pr:=r) h Subtype.val_injective))

end Middle

end SylowAssembly

#print axioms SylowAssembly.map_shadow
#print axioms SylowAssembly.central_part
#print axioms SylowAssembly.nilpotent_below
#print axioms SylowAssembly.through_shadow
#print axioms SylowAssembly.central_pass
#print axioms SylowAssembly.nilpotent_point
#print axioms SylowAssembly.nilpotent_step
#print axioms SylowAssembly.exact_nilpotent_kernel
#print axioms SylowAssembly.relative_nilpotent_kernel
#print axioms SylowAssembly.metanilpotent
#print axioms SylowAssembly.hit_cast
#print axioms SylowAssembly.relative_list
#print axioms SylowAssembly.alternating_lift
#print axioms SylowAssembly.middle_exact
#print axioms SylowAssembly.middle_diagonal
