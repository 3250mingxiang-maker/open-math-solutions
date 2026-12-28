import Commutation

/-!
# Odd primes on nonabelian minimal normal subgroups

We construct the power decomposition with its automorphism coefficients.
A two-cell condition in a single automorphism group suffices to clear
every power. We verify it for the alternating group of degree five.
The other simple groups enter the final reduction as hypotheses.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## The simple quotients of a nonsolvable minimal normal subgroup -/

section SimpleQuotient

open scoped commutatorElement

variable {G S : Type} [Group G] [Group S]

theorem maximal_quotient {K : Subgroup G} [K.Normal]
    (hk : Maximal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊤) K) :
    IsSimpleGroup (G ⧸ K) := by
  have : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hk.1.2
  constructor
  intro H hH
  let q := QuotientGroup.mk' K
  have he : q.ker = K := QuotientGroup.ker_mk' K
  have hq := QuotientGroup.mk'_surjective K
  by_cases h : H = ⊤
  · exact Or.inr h
  have hn : H.comap q ≠ ⊤ :=
    fun ha => h (Subgroup.comap_injective hq ha)
  have hl : K ≤ H.comap q := he.ge.trans (H.ker_le_comap q)
  refine Or.inl (Subgroup.comap_injective hq (le_antisymm ?_ ?_))
  · change H.comap q ≤ q.ker
    rw [he]
    exact hk.2 ⟨hH.comap q,hn⟩ hl
  exact Subgroup.comap_mono bot_le

theorem simple_quotient (H : Type) [Group H] [Finite H] [Nontrivial H] :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S) (q : H →* S),
      Function.Surjective q := by
  obtain ⟨K,-,hk⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun M : Subgroup H => M.Normal ∧ M ≠ ⊤) ⊥ ⟨inferInstance,bot_ne_top⟩
  have : K.Normal := hk.1.1
  exact ⟨H ⧸ K,inferInstance,inferInstance,maximal_quotient hk,_,
    QuotientGroup.mk'_surjective K⟩


variable {N : Subgroup G}

/-- All the epimorphisms to one simple quotient detect all elements.
Here the target need only be nontrivial. -/
theorem simple_detect [Nontrivial S] (hn : chief N)
    {q : N →* S} (hq : Function.Surjective q) {x : N}
    (hx : ∀ f : N →* S, Function.Surjective f → f x = 1) : x = 1 := by
  have : N.Normal := hn.1.1
  let K : Subgroup N := ⨅ (f : N →* S) (_ : Function.Surjective f), f.ker
  have hk {t : N} : t ∈ K ↔ ∀ f : N →* S, Function.Surjective f → f t = 1 := by
    simp only [K,Subgroup.mem_iInf,MonoidHom.mem_ker]
  have hm : (K.map N.subtype).Normal := by
    constructor
    rintro _ ⟨t,ht,rfl⟩ g
    refine ⟨MulAut.conjNormal g t,hk.mpr (fun f hf => ?_),rfl⟩
    exact hk.mp ht (f.comp (MulAut.conjNormal g).toMonoidHom)
      (hf.comp (MulAut.conjNormal g).surjective)
  have hd : K.map N.subtype = ⊥ := by
    by_contra he
    have hl := hn.2 ⟨hm,he⟩ (show K.map N.subtype ≤ N from fun _ ⟨t,_,e⟩ =>
      e ▸ t.property)
    obtain ⟨s,hs⟩ := exists_ne (1 : S)
    obtain ⟨t,rfl⟩ := hq s
    obtain ⟨w,hw,hw'⟩ := hl t.property
    exact hs ((Subtype.ext hw' : w = t) ▸ hk.mp hw q hq)
  exact Subtype.ext ((eq_bot_iff_forall _).mp hd x.val ⟨x,hk.mpr hx,rfl⟩)

theorem simple_nonsolvable [IsSimpleGroup S] (hn : chief N) (hs : ¬ Group.IsSolvable N)
    {q : N →* S} (hq : Function.Surjective q) : ¬ Group.IsSolvable S := by
  intro h
  apply hs
  apply Group.isSolvable_of_comm
  intro x y
  apply mul_inv_eq_one.mp
  apply simple_detect hn hq
  intro f _
  rw [map_mul,map_inv,map_mul,map_mul,IsSimpleGroup.comm_iff_isSolvable.mpr h (f x) (f y),
    mul_inv_cancel]

theorem simple_perfect [IsSimpleGroup S] (h : ¬ Group.IsSolvable S) :
    ⁅(⊤ : Subgroup S),(⊤ : Subgroup S)⁆ = ⊤ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top ⁅(⊤ : Subgroup S),(⊤ : Subgroup S)⁆ with he|he
  · apply (h _).elim
    apply Group.isSolvable_of_comm
    intro a b
    exact commutatorElement_eq_one_iff_mul_comm.mp
      (show ⁅a,b⁆ ∈ (⊥ : Subgroup S) from he ▸
        commutator_mem_commutator (mem_top a) (mem_top b))
  exact he

end SimpleQuotient

/- ## Independent simple quotients and the product decomposition -/

section Factors

open scoped commutatorElement

variable {H S I : Type} [Group H] [Group S] [Finite S]

structure Family (f : I → H →* S) : Prop where
  onto : ∀ i, Function.Surjective (f i)
  separate : Function.Injective (fun i => (f i).ker)
  cover : ∀ q : H →* S, Function.Surjective q → ∃ i, q.ker = (f i).ker

omit [Finite S] in
theorem all_factors [Finite H] {q : H →* S} (hq : Function.Surjective q) :
    ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (f : I → H →* S), Family f := by
  let I := {K : Subgroup H // ∃ f : H →* S, Function.Surjective f ∧ K = f.ker}
  choose f hf hk using fun i : I => i.property
  refine ⟨I,inferInstance,⟨⟨q.ker,q,hq,rfl⟩⟩,f,hf,?_,?_⟩
  · intro i j h
    exact Subtype.ext ((hk i).trans (h.trans (hk j).symm))
  intro g hg
  exact ⟨⟨g.ker,g,hg,rfl⟩,hk ⟨g.ker,g,hg,rfl⟩⟩

theorem over_kernel {p q : H →* S} (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : p.ker ≤ q.ker) :
    ∃ c : MulAut S, ∀ x, c (p x) = q x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective p hp
  let k := QuotientGroup.lift p.ker q h
  have he (x : H) : k (e.symm (p x)) = q x := by
    change k (e.symm (e (QuotientGroup.mk x))) = _
    rw [e.symm_apply_apply]
    rfl
  let f := k.comp e.symm.toMonoidHom
  have hs : Function.Surjective f := by
    intro s
    obtain ⟨x,rfl⟩ := hq s
    exact ⟨p x,he x⟩
  exact ⟨MulEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,he⟩

theorem factor_ker {p q : H →* S} (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : p.ker ≤ q.ker) : p.ker = q.ker := by
  obtain ⟨c,hc⟩ := over_kernel hp hq h
  refine le_antisymm h (fun x hx => ?_)
  exact c.injective ((hc x).trans ((show q x = 1 from hx).trans (map_one c).symm))

variable [IsSimpleGroup S] {f : I → H →* S}

theorem two_independent (F : Family f) {i j : I} (h : i ≠ j) :
    (f i).ker.map (f j) = ⊤ := by
  have : ((f i).ker.map (f j)).Normal := Subgroup.Normal.map inferInstance _ (F.onto j)
  rcases Subgroup.Normal.eq_bot_or_eq_top ((f i).ker.map (f j)) with he|he
  · exact (h (F.separate (factor_ker (F.onto i) (F.onto j)
      ((Subgroup.map_eq_bot_iff _).mp he)))).elim
  exact he

theorem many_independent (F : Family f) (hn : ¬Group.IsSolvable S) (j : I) (s : Finset I)
    (h : j ∉ s) : (⨅ i ∈ s, (f i).ker).map (f j) = ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp [Subgroup.map_top,MonoidHom.range_eq_top.mpr (F.onto j)]
  | @insert i s _ ih =>
    rw [Finset.iInf_insert]
    rw [Finset.mem_insert,not_or] at h
    apply top_unique
    let K := ⨅ u ∈ s, (f u).ker
    have : K.Normal := Subgroup.normal_iInf_normal fun _ =>
      Subgroup.normal_iInf_normal fun _ => inferInstance
    have hc := Subgroup.map_mono (f:=f j) (Subgroup.commutator_le_inf (f i).ker K)
    rw [Subgroup.map_commutator,two_independent F (Ne.symm h.1),
      show K.map (f j) = ⊤ from ih h.2,simple_perfect hn] at hc
    exact hc


theorem simultaneous [Finite I] (F : Family f) (hn : ¬Group.IsSolvable S) :
    Function.Surjective (MonoidHom.pi f) := by
  classical
  let := Fintype.ofFinite I
  intro y
  change y ∈ (MonoidHom.pi f).range
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  have hs := many_independent F hn i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  obtain ⟨x,hx,hi⟩ := (show y i ∈ _ from hs.symm ▸ mem_top (y i))
  refine ⟨x,funext fun j => ?_⟩
  change f j x = _
  by_cases e : j = i
  · simpa [e] using hi
  rw [Pi.mulSingle_eq_of_ne e]
  exact mem_iInf.mp (mem_iInf.mp hx j) (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)

variable {G : Type} [Group G] {N : Subgroup G}

omit [Finite S] [IsSimpleGroup S] in
theorem family_injective [Nontrivial S] [Nonempty I] (hn : chief N)
    {g : I → N →* S} (F : Family g) : Function.Injective (MonoidHom.pi g) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (eq_bot_iff_forall _).mpr
  intro x hx
  obtain ⟨j⟩ := ‹Nonempty I›
  apply simple_detect hn (F.onto j)
  intro q hq
  obtain ⟨i,hi⟩ := F.cover q hq
  change x ∈ q.ker
  rw [hi]
  exact congrFun (show MonoidHom.pi g x = 1 from hx) i

theorem chief_factors [Finite G] (hn : chief N) (hs : ¬Group.IsSolvable N) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S),
      ¬Group.IsSolvable S ∧ ∃ (I : Type) (_ : Finite I) (_ : Nonempty I)
        (g : I → N →* S) (_ : Family g), Function.Bijective (MonoidHom.pi g) := by
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hn.1.2
  obtain ⟨T,_,_,_,q,hq⟩ := simple_quotient N
  have ht := simple_nonsolvable hn hs hq
  obtain ⟨J,_,_,g,hg⟩ := all_factors hq
  exact ⟨T,inferInstance,inferInstance,inferInstance,ht,J,inferInstance,inferInstance,g,hg,
    family_injective hn hg,simultaneous hg ht⟩

theorem chief_power [Finite G] (hn : chief N) (hs : ¬Group.IsSolvable N) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S),
      ¬Group.IsSolvable S ∧ powerOf S N := by
  obtain ⟨T,_,_,_,ht,J,_,_,g,_,he⟩ := chief_factors hn hs
  exact ⟨T,inferInstance,inferInstance,inferInstance,ht,J,inferInstance,inferInstance,
    ⟨(MulEquiv.ofBijective _ he).symm⟩⟩

end Factors

/- ## The permutation of factors and automorphism coefficients -/

section Wreath

variable {G S I : Type} [Group G] [Group S] {N : Subgroup G} [N.Normal]

theorem factor_transport [Finite S] {f : I → N →* S} (F : Family f) (g : G) (i : I) :
    ∃ (j : I) (c : MulAut S), ∀ x : N, f j (MulAut.conjNormal g x) = c (f i x) := by
  let a : MulAut N := MulAut.conjNormal g
  let q := (f i).comp a.symm.toMonoidHom
  have hq : Function.Surjective q := (F.onto i).comp a.symm.surjective
  obtain ⟨j,hj⟩ := F.cover q hq
  obtain ⟨c,hc⟩ := over_kernel hq (F.onto j) hj.le
  refine ⟨j,c,fun x => ?_⟩
  change f j (a x) = _
  rw [← hc]
  change c (f i (a.symm (a x))) = _
  rw [a.symm_apply_apply]

theorem factor_position {f : I → N →* S} (F : Family f) {g : G} {i j u : I}
    {c d : MulAut S}
    (h : ∀ x : N, f i (MulAut.conjNormal g x) = c (f u x))
    (k : ∀ x : N, f j (MulAut.conjNormal g x) = d (f u x)) : i = j := by
  apply F.separate
  ext z
  obtain ⟨x,rfl⟩ := (MulAut.conjNormal g : MulAut N).surjective z
  change f i (MulAut.conjNormal g x) = 1 ↔ f j (MulAut.conjNormal g x) = 1
  rw [h,k,map_eq_one_iff c c.injective,map_eq_one_iff d d.injective]

theorem conjugation_mul (N : Subgroup G) [N.Normal] (g h : G) (x : N) :
    MulAut.conjNormal (g*h) x = MulAut.conjNormal g (MulAut.conjNormal h x) := by
  apply Subtype.ext
  change g*h*x.val*(g*h)⁻¹ = g*(h*x.val*h⁻¹)*g⁻¹
  group

structure Frame (S : Type) [Group S] (N : Subgroup G) [N.Normal]
    (I : Type) [MulAction G I] where
  e : N ≃* (I → S)
  w : G → I → MulAut S
  law : ∀ (g : G) (x : N) (i : I), e (MulAut.conjNormal g x) (g • i) = w g i (e x i)


theorem family_frame [Finite S] {f : I → N →* S} (F : Family f)
    (he : Function.Bijective (MonoidHom.pi f)) :
    ∃ _ : MulAction G I, Nonempty (Frame S N I) := by
  choose t w hw using factor_transport F
  let a : MulAction G I := {
    smul := t
    one_smul := fun i => factor_position (j:=i) (d:=1) F (hw 1 i) (fun x => by
      rw [map_one]
      rfl)
    mul_smul := fun g h i =>
      factor_position (j:=t g (t h i)) (d:=w g (t h i) * w h i) F (hw (g*h) i)
        (fun x => by rw [conjugation_mul,hw,hw]; rfl) }
  exact ⟨a,⟨MulEquiv.ofBijective _ he,w,fun g x i => hw g i x⟩⟩

theorem chief_frame [Finite G] (hn : chief N) (hs : ¬Group.IsSolvable N) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S),
      ¬Group.IsSolvable S ∧ ∃ (J : Type) (_ : Finite J) (_ : Nonempty J)
        (_ : MulAction G J), Nonempty (Frame S N J) := by
  obtain ⟨T,_,_,_,ht,J,_,_,g,hg,he⟩ := chief_factors hn hs
  exact ⟨T,inferInstance,inferInstance,inferInstance,ht,J,inferInstance,inferInstance,
    family_frame hg he⟩

variable [MulAction G I] (F : Frame S N I)

theorem position_onto (i : I) (z : S) : ∃ x, F.e x i = z := by
  obtain ⟨x,hx⟩ := F.e.surjective (fun _ => z)
  exact ⟨x,congrFun hx i⟩

theorem coeff_mul (g h : G) (i : I) :
    F.w (g*h) i = F.w g (h • i) * F.w h i := by
  apply MulEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := position_onto F i z
  have he := F.law (g*h) x i
  rw [conjugation_mul,mul_smul,F.law,F.law] at he
  exact he.symm

theorem coeff_one (i : I) : F.w 1 i = 1 := by
  have he := coeff_mul F 1 1 i
  rw [one_mul,one_smul] at he
  exact mul_left_cancel ((mul_one _).trans he).symm

theorem coeff_inv (g : G) (i : I) : F.w g⁻¹ (g • i) = (F.w g i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← coeff_mul F,inv_mul_cancel,coeff_one]

theorem inside_formula (x y : N) (i : I) :
    F.e (MulAut.conjNormal x.val y) i = MulAut.conj (F.e x i) (F.e y i) := by
  change F.e (x * y * x⁻¹) i = _
  rw [map_mul,map_mul,map_inv]
  rfl

include F in
theorem inside_position [Nontrivial S] (x : N) (i : I) : x.val • i = i := by
  classical
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  obtain ⟨y,hy⟩ := F.e.surjective (Pi.mulSingle i s)
  by_contra hi
  have h := F.law x.val y i
  rw [inside_formula,hy,Pi.mulSingle_eq_of_ne hi,map_one,Pi.mulSingle_eq_same] at h
  exact hs ((map_eq_one_iff _ (F.w x.val i).injective).mp h.symm)

theorem inside_coeff [Nontrivial S] (x : N) (i : I) :
    F.w x.val i = MulAut.conj (F.e x i) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨y,rfl⟩ := position_onto F i t
  rw [← F.law,inside_position F,inside_formula]

theorem frame_trivial {g : G} (ha : ∀ i : I, g • i = i) (hw : ∀ i, F.w g i = 1) :
    g ∈ centralizer (N : Set G) := by
  apply mem_centralizer_iff.mpr
  intro z hz
  have he : MulAut.conjNormal g (⟨z,hz⟩ : N) = ⟨z,hz⟩ := by
    apply F.e.injective
    funext i
    have hi := F.law g ⟨z,hz⟩ i
    rw [ha,hw] at hi
    exact hi
  exact (mul_inv_eq_iff_eq_mul.mp (show g * z * g⁻¹ = z from congrArg Subtype.val he)).symm

def changeFrame (v : I → MulAut S) : Frame S N I where
  e := F.e.trans (MulEquiv.piCongrRight fun i => (v i).symm)
  w := fun g i => (v (g • i))⁻¹ * F.w g i * v i
  law := by
    intro g x i
    change (v (g • i)).symm (F.e (MulAut.conjNormal g x) (g • i)) =
      (v (g • i)).symm (F.w g i (v i ((v i).symm (F.e x i))))
    rw [F.law,MulEquiv.apply_symm_apply]

variable [Finite S]

theorem coeff_stabilizer {p : ℕ} [Fact p.Prime]
    (L : Subgroup G) (hL : IsPGroup p L) (P : Sylow p (MulAut S)) (i : I) :
    ∃ s : (MulAut S), ∀ g : L, g • i = i → s⁻¹ * F.w g.val i * s ∈ P.toSubgroup := by
  let H := stabilizer L i
  let f : H →* (MulAut S) := {
    toFun := fun g => F.w g.val.val i
    map_one' := coeff_one F i
    map_mul' := fun g t => by
      change F.w (g.val.val * t.val.val) i = _
      rw [coeff_mul F,show t.val.val • i = i from t.property] }
  have ht : IsPGroup p f.range := (hL.to_subgroup H).of_surjective
    f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨Q,hQ⟩ := ht.exists_le_sylow
  obtain ⟨s,rfl⟩ := MulAction.exists_smul_eq (MulAut S) P Q
  refine ⟨s,fun g hg => ?_⟩
  obtain ⟨x,hx,he⟩ := hQ (show F.w g.val i ∈ f.range from ⟨⟨g,hg⟩,rfl⟩)
  change s * x * s⁻¹ = F.w g.val i at he
  rwa [← he,mul_assoc,inv_mul_cancel_right,inv_mul_cancel_left]

theorem normalize_coeff {p : ℕ} [Fact p.Prime]
    (L : Subgroup G) (hL : IsPGroup p L) (P : Sylow p (MulAut S)) :
    ∃ v : I → (MulAut S), ∀ g ∈ L, ∀ i : I, (v (g • i))⁻¹ * F.w g i * v i ∈ P.toSubgroup := by
  choose s hs using coeff_stabilizer F L hL P
  obtain ⟨u,r,hu,hr⟩ := SylowPower.orbit_choice L I
  let v (i : I) := (F.w (u i).val i)⁻¹ * s (r i)
  refine ⟨v,fun g hg i => ?_⟩
  let t : L := ⟨g,hg⟩
  let k := u (g • i) * t * (u i)⁻¹
  have hk : k • r i = r i := by
    change (u (t • i) * t * (u i)⁻¹) • r i = r i
    rw [mul_smul,← hu,inv_smul_smul,mul_smul,hu,hr,hu]
  have he : F.w k.val (r i) = F.w (u (g • i)).val (g • i) * F.w g i * (F.w (u i).val i)⁻¹ := by
    have hi : (u i).val • i = r i := hu i
    change F.w ((u (g • i)).val * g * (u i).val⁻¹) (r i) = _
    rw [coeff_mul F,← hi,coeff_inv F,inv_smul_smul,coeff_mul F]
  have hh := hs _ k hk
  rw [he] at hh
  unfold v
  rw [show r (g • i) = r i from hr t i]
  convert hh using 1
  group

end Wreath

/- ## A two-color test for the normal closure of all minima -/

section LocalPair

open SylowPower

variable {G S I : Type} [Group G] [Group S] {N : Subgroup G} [N.Normal]
variable {p : ℕ}

def innerPair (V : Sylow p (MulAut S)) : Prop :=
  ∃ t : Bool → S, (∀ d, freeCell V (MulAut.conj (t d))) ∧
    ∀ d e, sameCell V (MulAut.conj (t d)) (MulAut.conj (t e)) → d = e

omit [N.Normal] in
theorem centralizes_insert (P : Sylow p G) {g : G} (hg : g ∈ P.toSubgroup)
    (hc : g ∈ centralizer (N : Set G)) (a : N) : g ∈ hit P P a.val := by
  refine ⟨hg,g,hg,?_⟩
  change a.val * g * a.val⁻¹ = g
  exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hc _ a.property)

variable [Finite G] [Fact p.Prime]

theorem clear_active (h : ∀ P : Sylow p G, ∃ a : N, hit P P a.val ≤ centralizer (N : Set G)) :
    active p G ≤ centralizer (N : Set G) := by
  apply normalClosure_le_normal
  rintro g ⟨P,R,M,hm,hg⟩
  obtain ⟨x,rfl⟩ := hm.1
  obtain ⟨a,ha⟩ := h P
  let q := QuotientGroup.mk' N
  obtain ⟨y,hy,he⟩ := fiber_identity q P R x
  have eq : q.ker = N := QuotientGroup.ker_mk' N
  have hi : a.val ∈ q.ker := eq.ge a.property
  have hx : x*y⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hy,mul_inv_cancel]
  have hl : hit P R (a.val*y) ≤ hit P R x := by
    have h' := he _ hx
    rw [inv_mul_cancel_right] at h'
    rw [he _ hi,h']
    rintro z ⟨hz,hh⟩
    exact ⟨centralizes_insert P hz.1 (ha hz) ⟨_,eq.le hx⟩,hh⟩
  have ht := hm.2 ⟨a.val*y,rfl⟩ hl hg
  rw [he _ hi] at ht
  exact ha ht.1


variable [MulAction G I] [Nontrivial S] (F : Frame S N I)

omit [Finite G] [Fact p.Prime] in
theorem cell_equation (P : Sylow p G) (V : Sylow p (MulAut S))
    (hv : ∀ g ∈ P.toSubgroup, ∀ i, F.w g i ∈ V.toSubgroup)
    {g : G} {u : N} (hg : g ∈ hit P P u.val) (i : I) :
    ∃ b ∈ V.toSubgroup, F.w g i * MulAut.conj (F.e u i) =
      MulAut.conj (F.e u (g • i)) * b := by
  obtain ⟨s,hs,he⟩ : ∃ s ∈ P.toSubgroup, u.val * s * u.val⁻¹ = g := hg.2
  have eq := (mul_inv_eq_iff_eq_mul.mp he).symm
  have hi := congrArg (· • i) eq
  rw [mul_smul,mul_smul,inside_position F,inside_position F] at hi
  have ht := congrArg (fun z => F.w z i) eq
  rw [coeff_mul F,coeff_mul F,inside_position F,inside_coeff F,inside_coeff F,← hi] at ht
  exact ⟨_,hv s hs i,ht⟩

omit [Finite G] [Fact p.Prime] in
theorem regular_word (P : Sylow p G) (V : Sylow p (MulAut S))
    (hv : ∀ g ∈ P.toSubgroup, ∀ i, F.w g i ∈ V.toSubgroup)
    (u : N) (hr : ∀ i, freeCell V (MulAut.conj (F.e u i)))
    (hg : ∀ g ∈ hit P P u.val,
      (∀ i, sameCell V (MulAut.conj (F.e u i)) (MulAut.conj (F.e u (g • i)))) →
      ∀ i : I, g • i = i) :
    hit P P u.val ≤ centralizer (N : Set G) := by
  intro g hx
  have he := cell_equation F P V hv hx
  have hi : ∀ i : I, g • i = i := by
    apply hg g hx
    intro i
    obtain ⟨b,hb,h⟩ := he i
    exact ⟨_,hv g hx.1 i,_,V.toSubgroup.inv_mem hb,by rw [h,mul_inv_cancel_right]⟩
  apply frame_trivial F hi
  intro i
  obtain ⟨b,hb,h⟩ := he i
  rw [hi] at h
  exact (freeCell_equation V (hr i) (hv g hx.1 i) hb h).1

include F in
theorem clear_with_frame [Finite S] (hp : Odd p) {V : Sylow p (MulAut S)}
    (h : innerPair V) : active p G ≤ centralizer (N : Set G) := by
  apply clear_active
  intro P
  obtain ⟨v,hv⟩ := normalize_coeff F _ P.isPGroup V
  let A := changeFrame F v
  obtain ⟨t,ht,he⟩ := h
  obtain ⟨c,hc⟩ := binary_color (X:=I) hp P.isPGroup
  obtain ⟨u,hu⟩ := A.e.surjective (fun i => t (c i))
  refine ⟨u,regular_word A P V hv u (fun i => by rw [hu]; exact ht _) ?_⟩
  intro g hg hs i
  apply hc (⟨g,hg.1⟩ : P.toSubgroup) _ i
  intro j
  have h' := hs j
  rw [hu] at h'
  exact (he _ _ h').symm

omit [Finite G] [Fact p.Prime] [Nontrivial S] in
theorem pair_from_normalizer (V : Sylow p (MulAut S))
    (ha : ∃ a : S, freeCell V (MulAut.conj a))
    (hn : ∃ n : S, MulAut.conj n ∈ normalizer (V.toSubgroup : Set (MulAut S)) ∧
      MulAut.conj n ∉ V.toSubgroup) : innerPair V := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨n,hn,he⟩ := hn
  refine ⟨fun d => if d then n*a else a,?_,?_⟩
  · rintro (_|_)
    · exact ha
    change freeCell V (MulAut.conj (n*a))
    rw [map_mul]
    exact freeCell_translate V ha hn
  rintro (_|_) (_|_) h
  · rfl
  · change sameCell V (MulAut.conj a) (MulAut.conj (n*a)) at h
    rw [map_mul] at h
    exact (he (normalizer_cell V hn h)).elim
  · change sameCell V (MulAut.conj (n*a)) (MulAut.conj a) at h
    rw [map_mul] at h
    exact (he (normalizer_cell V hn (sameCell_swap V h))).elim
  · rfl

def SingleTest (S : Type) [Group S] (p : ℕ) := ∃ V : Sylow p (MulAut S), innerPair V

def SimpleTests (T : Type) [Group T] (p : ℕ) : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ Group.IsSolvable S →
    SingleTest S p ∨ (p = 3 ∧ Nonempty (S ≃* T))

theorem local_odd_layers {T ι : Type} [Group T] {pr : ι → ℕ} [∀ i, Fact (pr i).Prime]
    (hne : ∀ i, pr i ≠ 2) (h : ∀ i, SimpleTests T (pr i)) : OddLayers T pr := by
  intro H _ _ M hm hn i
  have : M.Normal := hm.1.1
  obtain ⟨U,_,_,_,hu,J,_,_,_,⟨E⟩⟩ := chief_frame hm hn
  rcases h i U hu with ⟨V,hv⟩ | ⟨he,⟨e⟩⟩
  · exact Or.inl (clear_with_frame E ((Fact.out : (pr i).Prime).odd_of_ne_two (hne i)) hv)
  refine Or.inr ⟨he,J,inferInstance,inferInstance,?_⟩
  exact ⟨(MulEquiv.piCongrRight fun _ : J => e.symm).trans E.e.symm⟩

end LocalPair

/- ## The two inner colors for the alternating group of degree five -/

section MarkedPair

open SylowPower

variable {S B : Type} [Group S] [Group B] {p : ℕ}

theorem lift_free (f : S →* B) (hf : Function.Injective f) (P : Sylow p S) (V : Sylow p B)
    (h : P.toSubgroup.map f ≤ V.toSubgroup) {x : S}
    (hx : freeCell V (f x)) : freeCell P x := by
  refine (eq_bot_iff_forall _).mpr ?_
  rintro a ⟨ha,b,hb,he⟩
  change x * b * x⁻¹ = a at he
  have hb' := h (show f b ∈ P.toSubgroup.map f from ⟨_,hb,rfl⟩)
  have ha' := h (show f a ∈ P.toSubgroup.map f from ⟨_,ha,rfl⟩)
  apply hf
  rw [map_one]
  refine (freeCell_equation V hx ha' hb' ?_).1
  rw [← map_mul,← map_mul,mul_inv_eq_iff_eq_mul.mp he]

theorem lift_apart (f : S →* B) (P : Sylow p S) (V : Sylow p B)
    (h : P.toSubgroup.map f ≤ V.toSubgroup) {x y : S}
    (hx : sameCell P x y) : sameCell V (f x) (f y) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  exact ⟨_,h ⟨a,ha,rfl⟩,_,h ⟨b,hb,rfl⟩,by rw [map_mul,map_mul]⟩

theorem five_representation (e : S ≃* AltFive) :
    ∃ f : MulAut S →* SymFive, Function.Injective f ∧
      ∀ x : S, f (MulAut.conj x) = (e x).val := by
  have rep (g : MulAut S) : ∃ u : SymFive, ∀ x : S,
      (e (g x)).val = u * (e x).val * u⁻¹ := by
    obtain ⟨u,hu⟩ := automorphism_five (e.symm.trans (g.trans e))
    refine ⟨u,fun x => ?_⟩
    simpa only [MulEquiv.trans_apply,MulEquiv.symm_apply_apply] using hu (e x)
  choose a ha using rep
  have he (g h : MulAut S) : a (g*h) = a g * a h := by
    apply coefficient_unique
    intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [← ha]
    change (e (g (h x))).val = _
    rw [ha,ha]
    group
  refine ⟨MonoidHom.mk' a he,?_,?_⟩
  · intro g h hg
    change a g = a h at hg
    apply MulEquiv.ext
    intro x
    apply e.injective
    apply Subtype.ext
    rw [ha,ha,hg]
  intro x
  change a (MulAut.conj x) = _
  apply coefficient_unique
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [← ha,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rfl


variable [Fact p.Prime]

theorem one_pair_five (V : Sylow p SymFive) (h : p ≠ 2) :
    ∃ t : PairIndex → AltFive, handles V 1 1 t := by
  have h' : testAt p ∨ V.toSubgroup = ⊥ := by
    by_cases h3 : p = 3
    · exact Or.inl (h3.symm ▸ test_three)
    by_cases h5 : p = 5
    · exact Or.inl (h5.symm ▸ test_five)
    exact Or.inr (large_trivial V h h3 h5)
  rcases h' with ht|ht
  · obtain ⟨t,-,he⟩ := choose_pack (pr:=fun _ : Unit => p) ht
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => V) (fun _ => 1) (fun _ => 1)
    exact ⟨t,he () rfl⟩
  obtain ⟨t,ht',-⟩ := test_three default default
  exact ⟨t,trivial_handles ht 1 1 ht'⟩

theorem five_single_test (e : S ≃* AltFive) (h : p ≠ 2) : SingleTest S p := by
  obtain ⟨f,hf,hc⟩ := five_representation e
  let P : Sylow p (MulAut S) := default
  obtain ⟨V,hV⟩ := (P.isPGroup.map f).exists_le_sylow
  obtain ⟨t,ht⟩ := one_pair_five V h
  let u (d : Bool) := e.symm (t (0,d))
  have he (d : Bool) : f (MulAut.conj (u d)) = gauge 1 (t (0,d) * 1) := by
    simp [hc,u,SylowPower.gauge]
  have hs : ¬sameCell P (MulAut.conj (u false)) (MulAut.conj (u true)) := by
    intro hc'
    have hh := lift_apart f P V hV hc'
    rw [he,he] at hh
    exact ht.2 0 ((paint_eq V).mpr hh)
  refine ⟨P,u,fun d => lift_free f hf P V hV (by rw [he]; exact ht.1 _),?_⟩
  rintro (_|_) (_|_) h'
  · rfl
  · exact (hs h').elim
  · exact (hs (sameCell_swap P h')).elim
  · rfl

def OtherTests (T : Type) [Group T] (p : ℕ) : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ Group.IsSolvable S →
    ¬ Nonempty (S ≃* AltFive) → SingleTest S p ∨ (p = 3 ∧ Nonempty (S ≃* T))

theorem five_included {T : Type} [Group T] (hne : p ≠ 2)
    (h : OtherTests T p) : SimpleTests T p := by
  intro U _ _ _ hu
  by_cases he : Nonempty (U ≃* AltFive)
  · exact he.elim fun e => Or.inl (five_single_test e hne)
  exact h U hu he

theorem cells_diagonal {T : Type} [Group T] [IsSimpleGroup T] (odd : OddOrderTheorem)
    (ht : ¬ Group.IsSolvable T) (ht' : 60 < Nat.card T)
    (cell : ∀ p : ℕ, p.Prime → p ≠ 2 → OtherTests T p)
    (body : ∀ (ι : Type) [Finite ι] (pr : ι → ℕ), Function.Injective pr →
      (∀ j, (pr j).Prime) → (∀ j, pr j ≠ 2) →
      OtherLayers T pr ∧ SolvableTests (prependTwo pr)) :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  apply reduced_diagonal odd ht ht'
  intro ι _ pr hi hp hn
  have : ∀ j, Fact (pr j).Prime := fun j => ⟨hp j⟩
  have ho := local_odd_layers hn (fun i => five_included (hn i) (cell _ (hp i) (hn i)))
  exact ⟨ho,body ι pr hi hp hn⟩

end MarkedPair

end SylowAssembly

#print axioms SylowAssembly.maximal_quotient
#print axioms SylowAssembly.simple_quotient
#print axioms SylowAssembly.simple_detect
#print axioms SylowAssembly.simple_nonsolvable
#print axioms SylowAssembly.simple_perfect
#print axioms SylowAssembly.all_factors
#print axioms SylowAssembly.over_kernel
#print axioms SylowAssembly.factor_ker
#print axioms SylowAssembly.two_independent
#print axioms SylowAssembly.many_independent
#print axioms SylowAssembly.simultaneous
#print axioms SylowAssembly.family_injective
#print axioms SylowAssembly.chief_factors
#print axioms SylowAssembly.chief_power
#print axioms SylowAssembly.factor_transport
#print axioms SylowAssembly.factor_position
#print axioms SylowAssembly.conjugation_mul
#print axioms SylowAssembly.family_frame
#print axioms SylowAssembly.chief_frame
#print axioms SylowAssembly.position_onto
#print axioms SylowAssembly.coeff_mul
#print axioms SylowAssembly.coeff_one
#print axioms SylowAssembly.coeff_inv
#print axioms SylowAssembly.inside_formula
#print axioms SylowAssembly.inside_position
#print axioms SylowAssembly.inside_coeff
#print axioms SylowAssembly.frame_trivial
#print axioms SylowAssembly.coeff_stabilizer
#print axioms SylowAssembly.normalize_coeff
#print axioms SylowAssembly.centralizes_insert
#print axioms SylowAssembly.clear_active
#print axioms SylowAssembly.cell_equation
#print axioms SylowAssembly.regular_word
#print axioms SylowAssembly.clear_with_frame
#print axioms SylowAssembly.pair_from_normalizer
#print axioms SylowAssembly.local_odd_layers
#print axioms SylowAssembly.lift_free
#print axioms SylowAssembly.lift_apart
#print axioms SylowAssembly.five_representation
#print axioms SylowAssembly.one_pair_five
#print axioms SylowAssembly.five_single_test
#print axioms SylowAssembly.five_included
#print axioms SylowAssembly.cells_diagonal
