import Integration

/-!
# Structure of the induction through minimal normal subgroups

These reductions treat the centralization guard on the distinguished
powers, and the subgroup and quotient steps at the solvable radical.
The last theorem records the structural hypotheses still needed.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Centralizing the distinguished simple powers -/

section Guard

variable {G Q T : Type} [Group G] [Group Q] [Group T] {f : G →* Q}

def chief (M : Subgroup G) : Prop := Minimal (fun K : Subgroup G => K.Normal ∧ K ≠ ⊥) M

def powerOf (T : Type) [Group T] (M : Subgroup G) : Prop :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I), Nonempty ((I → T) ≃* M)

def protects (T : Type) [Group T] : Guards :=
  fun G _ H => ∀ M : Subgroup G, chief M → powerOf T M → H ≤ centralizer (M : Set G)

theorem chief_disjoint {M : Subgroup G} (hm : chief M) (N : Subgroup G) [N.Normal]
    (hn : ¬ M ≤ N) : Disjoint M N := by
  have : M.Normal := hm.1.1
  rw [disjoint_iff]
  by_contra he
  exact hn ((hm.2 ⟨inferInstance,he⟩ inf_le_left).trans inf_le_right)

theorem chief_image (hf : Function.Surjective f) {M : Subgroup G} (hm : chief M)
    (hne : ¬ M ≤ f.ker) : chief (M.map f) := by
  have : M.Normal := hm.1.1
  refine ⟨⟨hm.1.1.map f hf,mt (M.map_eq_bot_iff.mp) hne⟩,?_⟩
  intro N hn hle
  have : N.Normal := hn.1
  have he : M ⊓ N.comap f ≠ ⊥ := by
    intro e
    apply hn.2
    apply (eq_bot_iff_forall _).mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := hle ha
    have hb1 := (eq_bot_iff_forall _).mp e b ⟨hb,ha⟩
    rw [hb1,map_one]
  exact Subgroup.map_le_iff_le_comap.mpr ((hm.2 ⟨inferInstance,he⟩ inf_le_left).trans inf_le_right)

theorem disjoint_image (f : G →* Q) {M : Subgroup G} (hd : Disjoint M f.ker) :
    Nonempty (M ≃* M.map f) := by
  let g := (f.comp M.subtype).codRestrict (M.map f) fun x => ⟨_,x.property,rfl⟩
  have hi : Function.Injective g := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply (eq_bot_iff_forall _).mpr
    intro x hx
    exact Subtype.ext (Subgroup.disjoint_def.mp hd x.property
      (congrArg Subtype.val (show g x = 1 from hx)))
  have hs : Function.Surjective g := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  exact ⟨MulEquiv.ofBijective g ⟨hi,hs⟩⟩

theorem centralizes_of_image {M : Subgroup G} [M.Normal]
    (hd : Disjoint M f.ker) {g : G} (hh : f g ∈ centralizer (M.map f : Set Q)) :
    g ∈ centralizer (M : Set G) := by
  intro x hx
  have he := mem_centralizer_iff.mp hh (f x) ⟨_,hx,rfl⟩
  have hc : g * x * g⁻¹ * x⁻¹ = 1 := by
    apply Subgroup.disjoint_def.mp hd
    · exact mul_mem (Subgroup.Normal.conj_mem x hx g) (inv_mem hx)
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,← he,
      mul_inv_cancel_right,mul_inv_cancel]
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hc)).symm

theorem protect_image (hf : Function.Surjective f) {H : Subgroup G} {J : Subgroup Q}
    (hJ : protects T Q J) (hi : H.map f ≤ J)
    (hc : ∀ M : Subgroup G, chief M → powerOf T M → M ≤ f.ker → H ≤ centralizer (M : Set G)) :
    protects T G H := by
  intro M hm ht
  by_cases hn : M ≤ f.ker
  · exact hc M hm ht hn
  have : M.Normal := hm.1.1
  have hd := chief_disjoint hm f.ker hn
  obtain ⟨I,fI,hI,⟨e⟩⟩ := ht
  obtain ⟨u⟩ := disjoint_image f hd
  intro g hg
  exact centralizes_of_image hd (hJ _ (chief_image hf hm hn)
    ⟨I,fI,hI,⟨e.trans u⟩⟩ (hi ⟨g,hg,rfl⟩))

theorem power_embedding {M N : Subgroup G} (h : powerOf T M) (hn : M ≤ N) :
    ∃ u : T →* N, Function.Injective u := by
  obtain ⟨I,_,⟨i⟩,⟨e⟩⟩ := h
  let d : T →* (I → T) := MonoidHom.pi fun _ => MonoidHom.id T
  refine ⟨(Subgroup.inclusion hn).comp (e.toMonoidHom.comp d),fun _ _ he => ?_⟩
  exact congrFun (e.injective (Subgroup.inclusion_injective hn he)) i

theorem guard_pass (hf : Function.Surjective f)
    (ht : ∀ u : T →* f.ker, ¬Function.Injective u) :
    GuardPass f (protects T G) (protects T Q) := by
  intro P R x hb a
  refine protect_image hf hb ?_ ?_
  · rw [← shadow_eq_of_map_eq f P R (x:=a.val*x) (y:=x)
      (by rw [map_mul, show f a.val = 1 from a.property,one_mul])]
    exact hit_maps_le f P R _
  intro M _ hm hn
  obtain ⟨u,hu⟩ := power_embedding hm hn
  exact (ht u hu).elim

theorem guard_solvable (hf : Function.Surjective f) [Group.IsSolvable f.ker]
    (hT : ¬ Group.IsSolvable T) : GuardPass f (protects T G) (protects T Q) :=
  guard_pass hf fun _ hi => hT (Group.isSolvable_of_isSolvable_injective hi)

theorem disallow_product [IsSimpleGroup T] {A I : Type} [Group A] [Finite A]
    (hT : Nat.card A < Nat.card T) (u : T →* (I → A)) : ¬ Function.Injective u := by
  intro hi
  have hx (i : I) (x : T) : u x i = 1 := by
    let a := (Pi.evalMonoidHom _ i).comp u
    have he : a.ker = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top a.ker).resolve_left
      fun h => hT.not_ge (Nat.card_le_card_of_injective a ((MonoidHom.ker_eq_bot_iff a).mp h))
    exact (show x ∈ a.ker from he.symm ▸ mem_top x)
  obtain ⟨x,hx'⟩ := exists_ne (1 : T)
  exact hx' (hi ((show u x = 1 from funext fun i => hx i x).trans (map_one _).symm))

theorem guard_five [IsSimpleGroup T] {I : Type} (hf : Function.Surjective f)
    (e : (I → SylowPower.AltFive) ≃* f.ker)
    (hT : 60 < Nat.card T) : GuardPass f (protects T G) (protects T Q) := by
  apply guard_pass hf
  intro u hi
  exact disallow_product (SylowPower.alt_five_card.trans_lt hT)
    (e.symm.toMonoidHom.comp u) (e.symm.injective.comp hi)

def onKernel (T : Type) [Group T] (f : G →* Q) (H : Subgroup G) : Prop :=
  powerOf T f.ker → H ≤ centralizer (f.ker : Set G)

theorem on_chief (hf : Function.Surjective f) (hm : chief f.ker) {ι : Type} {pr : ι → ℕ}
    (hs : FullStep pr f (onKernel T f) (fun _ => True)) :
    FullStep pr f (protects T G) (protects T Q) := by
  intro P R X Y x hb hx a b
  obtain ⟨c,k,hk,hc,h2,ho⟩ := hs P R X Y x trivial hx a b
  refine ⟨c,k,hk,protect_image hf hb ?_ ?_,h2,ho⟩
  · rw [← shadow_eq_of_map_eq f P R (x:=c.val*x) (y:=x)
      (by rw [map_mul,show f c.val = 1 from c.property,one_mul])]
    exact hit_maps_le f P R _
  intro M he ht hn
  have e := le_antisymm hn (hm.2 he.1 hn)
  subst M
  exact hc ht

theorem guards_empty (T G : Type) [Group T] [Group G] [Subsingleton G] (H : Subgroup G) :
    protects T G H := by
  intro M hm
  exact (hm.1.2 ((eq_bot_iff_forall _).mpr fun g _ => Subsingleton.elim g _)).elim

end Guard

/- ## The solvable radical and centralization across minimal normal subgroups -/

section Radical

variable {G Q T ι : Type} [Group G] [Group Q] [Group T] {f : G →* Q} {pr : ι → ℕ}

def radicalFree (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥

theorem solvable_comap (f : G →* Q) [Group.IsSolvable f.ker] (D : Subgroup Q)
    [Group.IsSolvable D] : Group.IsSolvable (D.comap f) := by
  let H := D.comap f
  let g := (f.comp H.subtype).codRestrict D (fun z => z.property)
  have hk : f.ker ≤ H := by
    intro z hz
    change f z ∈ D
    rw [show f z = 1 from hz]
    exact D.one_mem
  apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion hk) g
  intro z hz
  have he : f z.val = 1 := congrArg Subtype.val (show g z = 1 from hz)
  exact ⟨⟨z.val,he⟩,rfl⟩

theorem quotient_free (hf : Function.Surjective f)
    (hr : Maximal (fun N : Subgroup G => N.Normal ∧ Group.IsSolvable N) f.ker) :
    radicalFree Q := by
  intro D hn hs
  have : Group.IsSolvable f.ker := hr.1.2
  have hk : f.ker ≤ D.comap f := by
    intro z hz
    change f z ∈ D
    rw [show f z = 1 from hz]
    exact D.one_mem
  have h := hr.2 ⟨hn.comap f,solvable_comap f D⟩ hk
  apply (eq_bot_iff_forall _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  exact h (show x ∈ D.comap f from hy)

theorem radical_option (G : Type) [Group G] [Finite G] :
    radicalFree G ∨ ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ ∧
      Group.IsSolvable (QuotientGroup.mk' N).ker ∧ radicalFree (G ⧸ N) := by
  by_cases h : radicalFree G
  · exact Or.inl h
  unfold radicalFree at h
  push Not at h
  obtain ⟨D,hd,hs,he⟩ := h
  obtain ⟨N,hle,hr⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun M : Subgroup G => M.Normal ∧ Group.IsSolvable M) D ⟨hd,hs⟩
  have : N.Normal := hr.1.1
  refine Or.inr ⟨N,inferInstance,fun hx => he (eq_bot_iff.mpr (hle.trans hx.le)),?_,?_⟩
  · rw [QuotientGroup.ker_mk']
    exact hr.1.2
  apply quotient_free (QuotientGroup.mk'_surjective N)
  rwa [QuotientGroup.ker_mk']

theorem centralizes_chiefs [Finite G] (hr : radicalFree G) {z : G}
    (hz : ∀ M : Subgroup G, chief M → z ∈ centralizer (M : Set G)) : z = 1 := by
  let D := normalClosure ({z} : Set G)
  by_cases hd : D = ⊥
  · have hm : z ∈ D := Subgroup.subset_normalClosure (Set.mem_singleton z)
    exact Subgroup.mem_bot.mp (hd ▸ hm)
  obtain ⟨M,hle,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) D ⟨inferInstance,hd⟩
  have : M.Normal := hm.1.1
  have hc : D ≤ centralizer (M : Set G) :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (hz M hm))
  have hs : Group.IsSolvable M := by
    apply Group.isSolvable_of_comm
    intro x y
    exact Subtype.ext (mem_centralizer_iff.mp (hc (hle y.property)) _ x.property)
  exact (hm.1.2 (hr M hm.1.1 hs)).elim

theorem separate_chiefs [Finite G] (hr : radicalFree G) {x y : G}
    (hc : ∀ M : Subgroup G, chief M →
      x ∈ centralizer (M : Set G) ∨ y ∈ centralizer (M : Set G)) : Commute x y := by
  apply mul_inv_eq_one.mp
  apply centralizes_chiefs hr
  intro M hm
  have : M.Normal := hm.1.1
  rw [mul_inv_rev]
  rcases hc M hm with hx | hy
  · rw [mul_assoc,← mul_assoc y]
    exact mul_mem hx (Subgroup.Normal.conj_mem _ (inv_mem hx) y)
  rw [← mul_assoc]
  exact mul_mem (Subgroup.Normal.conj_mem _ hy x) (inv_mem hy)

/-- The single-prime input on a nonabelian minimal normal subgroup. -/
def oddOnChiefs (T : Type) [Group T] (pr : ι → ℕ) (G : Type) [Group G] :=
  ∀ M : Subgroup G, chief M → ¬ Group.IsSolvable M →
    ∀ i, active (pr i) G ≤ centralizer (M : Set G) ∨ (pr i = 3 ∧ powerOf T M)

theorem free_odd [Finite G] (hr : radicalFree G) (hi : Function.Injective pr)
    (h : oddOnChiefs T pr G) : OddComm pr G := by
  intro i j hij x hx y hy
  apply separate_chiefs hr
  intro M hm
  have hn : ¬ Group.IsSolvable M := fun hs => hm.1.2 (hr M hm.1.1 hs)
  rcases h M hm hn i with h1|⟨h1,_⟩
  · exact Or.inl (h1 hx)
  rcases h M hm hn j with h2|⟨h2,_⟩
  · exact Or.inr (h2 hy)
  exact (hij (hi (h1.trans h2.symm))).elim

theorem free_two [Finite G] (hr : radicalFree G)
    (h : oddOnChiefs T pr G) {J : Subgroup G} (hj : protects T G J)
    (i : ι) (x : G) (hx : x ∈ J) (y : G) (hy : y ∈ active (pr i) G) : Commute x y := by
  apply separate_chiefs hr
  intro M hm
  rcases h M hm (fun hs => hm.1.2 (hr M hm.1.1 hs)) i with h1|⟨_,ht⟩
  · exact Or.inr (h1 hy)
  exact Or.inl (hj M hm ht hx)

theorem radical_lift [Finite G] [Finite ι] [∀ i, Fact (pr i).Prime]
    (hi : Function.Injective pr) (hne : ∀ i, pr i ≠ 2)
    (tests : SolvableTests (prependTwo pr)) (hf : Function.Surjective f)
    [Group.IsSolvable f.ker] (hr : radicalFree Q)
    (ht : ¬Group.IsSolvable T) (hc : oddOnChiefs T pr Q) :
    FullStep pr f (protects T G) (protects T Q) := by
  have : Finite Q := Finite.of_surjective f hf
  exact full_of_commuting hi hne tests f hf (guard_solvable hf ht)
    (free_odd hr hi hc) (fun _ _ _ hb => free_two hr hc hb)

end Radical

/- ## Structural hypotheses for the induction -/

section Chiefs

variable {G T ι : Type} [Group G] [Group T] {pr : ι → ℕ}

/-- Only the step across a solvable minimal normal subgroup. -/
def abelianCommStep (pr : ι → ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    chief N → Group.IsSolvable N → OddComm pr (G ⧸ N) → OddComm pr G

/-- Only the nonabelian case at the odd primes, one prime at a time. -/
def OddLayers (T : Type) [Group T] (pr : ι → ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], oddOnChiefs T pr G

/-- Arbitrary restriction at two, preserving the guard on the kernel itself.
The exceptional power at five has its own step and is excluded here. -/
def OtherLayers (T : Type) [Group T] (pr : ι → ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], radicalFree G →
    ∀ (N : Subgroup G) [N.Normal], chief N → ¬powerOf SylowPower.AltFive N →
      let f := QuotientGroup.mk' N
      FullStep pr f (onKernel T f) (fun _ => True)

theorem odd_commutation (hi : Function.Injective pr) (ha : abelianCommStep pr)
    (ho : OddLayers T pr) (G : Type) [Group G] [Finite G] : OddComm pr G := by
  by_cases h : radicalFree G
  · exact free_odd h hi (ho G)
  unfold radicalFree at h
  push Not at h
  obtain ⟨D,hd,hs,he⟩ := h
  obtain ⟨N,hle,hn⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) D ⟨hd,he⟩
  have : N.Normal := hn.1.1
  have hsol : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  apply ha G N hn hsol
  have hcard : Nat.card (G ⧸ N) < Nat.card G := by
    rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hn.1.2)
  exact odd_commutation hi ha ho (G ⧸ N)
termination_by Nat.card G

theorem structural_inputs [Finite ι] [∀ j, Fact (pr j).Prime]
    [IsSimpleGroup T] (ht : ¬ Group.IsSolvable T) (ht' : 60 < Nat.card T)
    (hi : Function.Injective pr) (hn : ∀ j, pr j ≠ 2)
    (ha : abelianCommStep pr) (ho : OddLayers T pr) (hh : OtherLayers T pr)
    (tests : SolvableTests (prependTwo pr)) : Inputs pr (protects T) := by
  refine ⟨fun A _ _ => guards_empty T A,fun G _ _ _ => ?_⟩
  rcases radical_option G with hr|⟨N,_,hne,hs,hr⟩
  · obtain ⟨M,_,hm⟩ := exists_minimal_le_of_wellFoundedLT
      (fun K : Subgroup G => K.Normal ∧ K ≠ ⊥) ⊤ ⟨inferInstance,top_ne_bot⟩
    have : M.Normal := hm.1.1
    refine ⟨M,inferInstance,hm.1.2,?_⟩
    let f := QuotientGroup.mk' M
    have hf := QuotientGroup.mk'_surjective M
    have hm' : chief f.ker := by rw [show f.ker = M from QuotientGroup.ker_mk' M]; exact hm
    by_cases hp : powerOf SylowPower.AltFive M
    · have hk : powerOf SylowPower.AltFive f.ker := by
        rw [show f.ker = M from QuotientGroup.ker_mk' M]
        exact hp
      obtain ⟨I,_,_,⟨e⟩⟩ := hk
      exact Or.inr ⟨I,inferInstance,e,guard_five hf e ht',odd_commutation hi ha ho _⟩
    exact Or.inl (on_chief hf hm' (hh G hr M hm hp))
  exact ⟨N,inferInstance,hne,Or.inl (radical_lift hi hn tests
    (QuotientGroup.mk'_surjective N) hr ht (ho _))⟩

theorem structural_diagonal [IsSimpleGroup T] (odd : OddOrderTheorem)
    (ht : ¬ Group.IsSolvable T) (ht' : 60 < Nat.card T)
    (body : ∀ (ι : Type) [Finite ι] (pr : ι → ℕ), Function.Injective pr →
      (∀ j, (pr j).Prime) → (∀ j, pr j ≠ 2) →
      abelianCommStep pr ∧ OddLayers T pr ∧ OtherLayers T pr ∧ SolvableTests (prependTwo pr)) :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  apply diagonal odd (gate:=protects T)
  intro ι _ pr hi hp hn
  have : ∀ j, Fact (pr j).Prime := fun j => ⟨hp j⟩
  obtain ⟨ha,ho,hh,hs⟩ := body ι pr hi hp hn
  exact structural_inputs ht ht' hi hn ha ho hh hs

end Chiefs

end SylowAssembly

#print axioms SylowAssembly.chief_disjoint
#print axioms SylowAssembly.chief_image
#print axioms SylowAssembly.disjoint_image
#print axioms SylowAssembly.centralizes_of_image
#print axioms SylowAssembly.protect_image
#print axioms SylowAssembly.power_embedding
#print axioms SylowAssembly.guard_pass
#print axioms SylowAssembly.guard_solvable
#print axioms SylowAssembly.disallow_product
#print axioms SylowAssembly.guard_five
#print axioms SylowAssembly.on_chief
#print axioms SylowAssembly.guards_empty
#print axioms SylowAssembly.solvable_comap
#print axioms SylowAssembly.quotient_free
#print axioms SylowAssembly.radical_option
#print axioms SylowAssembly.centralizes_chiefs
#print axioms SylowAssembly.separate_chiefs
#print axioms SylowAssembly.free_odd
#print axioms SylowAssembly.free_two
#print axioms SylowAssembly.radical_lift
#print axioms SylowAssembly.odd_commutation
#print axioms SylowAssembly.structural_inputs
#print axioms SylowAssembly.structural_diagonal
