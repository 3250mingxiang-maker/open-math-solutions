import BinaryCover

/-!
# The endomorphism space in the noncore case

Distinct conjugation characters give linearly independent representative
matrices. When there are 64 of them, the kernel on the section is a
two-group of order at most 256, and each nonidentity element fixes at
most 625 vectors.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Separating simultaneous eigenvectors -/

section EigenLines

variable {K W I A : Type} [Field K] [AddCommGroup W] [Module K W] {v : I → W}
  {T : A → Module.End K W} {χ : I → A → K}

def commonEigen (T : A → Module.End K W) (x : W) := ∀ a, ∃ c : K, T a x = c • x

theorem trim_eigen (he : ∀ i a, T a (v i) = χ i a • v i) (hs : Function.Injective χ)
    (i : I) (s : Finset I) (hi : i ∉ s) :
    ∃ L : Module.End K W, L (v i) = v i ∧ (∀ j ∈ s, L (v j) = 0) ∧
      ∀ x, commonEigen T x → ∃ c : K, L x = c • x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,rfl,fun _ h => (Finset.notMem_empty _ h).elim,fun _ _ => ⟨1,(one_smul _ _).symm⟩⟩
  | @insert j s hj ih =>
    obtain ⟨hne,hni⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
    obtain ⟨L,hl,hl',hl''⟩ := ih hni
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (hs.ne hne)
    let d := χ i a - χ j a
    have hd : d ≠ 0 := sub_ne_zero.mpr ha
    let R : Module.End K W := d⁻¹ • (T a - χ j a • (1 : Module.End K W))
    have hr (x : W) (b : K) (hx : T a x = b • x) :
        R x = (d⁻¹ * (b - χ j a)) • x := by
      change d⁻¹ • (T a x - χ j a • x) = _
      rw [hx,mul_smul,sub_smul]
    refine ⟨R * L,?_,?_,?_⟩
    · rw [mul_apply_eq_comp,hl,hr _ _ (he i a),inv_mul_cancel₀ hd,one_smul]
    · intro k hk
      rw [mul_apply_eq_comp]
      rcases Finset.mem_insert.mp hk with rfl|hh
      · obtain ⟨b,hb⟩ := hl'' (v k) (fun x => ⟨_,he k x⟩)
        rw [hb,_root_.map_smul,hr _ _ (he k a),sub_self,mul_zero,zero_smul,smul_zero]
      rw [hl' _ hh,map_zero]
    intro x hx
    obtain ⟨b,hb⟩ := hl'' x hx
    obtain ⟨c,hc⟩ := hx a
    refine ⟨b * (d⁻¹ * (c - χ j a)),?_⟩
    rw [mul_apply_eq_comp,hb,_root_.map_smul,hr _ _ hc,← mul_smul]

variable [Fintype I]

theorem read_combination (he : ∀ i a, T a (v i) = χ i a • v i)
    (hs : Function.Injective χ) (r : I → K) {x : W} (hx : commonEigen T x)
    (hr : ∑ j, r j • v j = x) (i : I) : ∃ c : K, r i • v i = c • x := by
  classical
  obtain ⟨L,hl,hz,ht⟩ := trim_eigen he hs i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  obtain ⟨c,hc⟩ := ht x hx
  refine ⟨c,?_⟩
  have h := congrArg L hr
  rw [map_sum,hc,Finset.sum_eq_single i,_root_.map_smul,hl] at h
  · exact h
  · intro j hj hne
    rw [_root_.map_smul,hz _ (Finset.mem_erase.mpr ⟨hne,hj⟩),smul_zero]
  exact fun h => (h (Finset.mem_univ i)).elim

theorem joint_independent (he : ∀ i a, T a (v i) = χ i a • v i)
    (hs : Function.Injective χ) (hn : ∀ i, v i ≠ 0) : LinearIndependent K v := by
  apply Fintype.linearIndependent_iff.mpr
  intro r hr i
  obtain ⟨c,hc⟩ := read_combination he hs r (x:=0) (fun a => ⟨1,by simp⟩) hr i
  rw [smul_zero] at hc
  exact (smul_eq_zero.mp hc).resolve_right (hn i)

theorem unique_line [Nonempty I] (he : ∀ i a, T a (v i) = χ i a • v i)
    (hs : Function.Injective χ) (hn : ∀ i, v i ≠ 0) (hd : Fintype.card I = Module.finrank K W)
    {x : W} (hx : commonEigen T x) (hx' : x ≠ 0) :
    ∃ (i : I) (k : Kˣ), x = (k : K) • v i := by
  let b := Module.Basis.mk (joint_independent he hs hn)
    ((joint_independent he hs hn).span_eq_top_of_card_eq_finrank hd).ge
  have hr : ∑ i, b.repr x i • v i = x := by simpa only [b,Module.Basis.coe_mk] using b.sum_repr x
  obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, b.repr x i • v i ≠ 0 by rw [hr]; exact hx')
  obtain ⟨c,hc⟩ := read_combination he hs _ hx hr i
  have hc' : c ≠ 0 := fun h => hi (hc.trans (by rw [h,zero_smul]))
  have hi' : b.repr x i ≠ 0 := fun h => hi (by rw [h,zero_smul])
  refine ⟨i,Units.mk0 _ (mul_ne_zero (inv_ne_zero hc') hi'),?_⟩
  change x = (c⁻¹ * b.repr x i) • v i
  rw [mul_smul,hc,inv_smul_smul₀ hc']

end EigenLines

/- ## Linear maps representing the group elements and conjugation -/

section ConjMatrices

open SylowOdd
attribute [local instance] SylowBinary.three primeFive
variable {G H V : Type} [Group G] [Group H] [Finite G]
  [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {q : G →* H} {N : Subgroup H} {χ : Linear (ZMod 5) G V}

def mat (χ : Linear (ZMod 5) G V) : G →* Module.End (ZMod 5) V where
  toFun g := (χ g).toLinearMap
  map_one' := by rw [map_one]; exact LinearMap.ext fun _ => rfl
  map_mul' g h := by rw [map_mul]; exact LinearMap.ext fun _ => rfl

omit [Finite G] [Finite V] in
theorem mat_injective (hf : Function.Injective χ) : Function.Injective (mat χ) := by
  intro g h he
  exact hf (LinearEquiv.ext fun _ => LinearMap.congr_fun he _)

omit [Finite G] [Finite V] in
theorem mat_ne (hi : irreducibleOn χ) (g : G) : mat χ g ≠ 0 := by
  have : Nontrivial V := hi.1
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  intro he
  have ht : χ g v = 0 := LinearMap.congr_fun he v
  exact hv ((χ g).injective (ht.trans (map_zero _).symm))

def conjugations (χ : Linear (ZMod 5) G V) (A : Subgroup G) (a : A) :
    Module.End (ZMod 5) (Module.End (ZMod 5) V) := (χ a.val).conj.toLinearMap

omit [Finite G] [Finite V] in
theorem conjugate_mat {A : Subgroup G} (a : A) (g : G) :
    conjugations χ A a (mat χ g) = mat χ (a.val*g*a.val⁻¹) := by
  change _ = (χ (a.val*g*a.val⁻¹)).toLinearMap
  rw [map_mul,map_mul,map_inv]
  rfl

omit [Finite G] [Finite V] in
theorem same_values (hf : Function.Injective χ) {A : Subgroup G} {g h : G}
    {c : A → ZMod 5}
    (hg : ∀ a, conjugations χ A a (mat χ g) = c a • mat χ g)
    (hh : ∀ a, conjugations χ A a (mat χ h) = c a • mat χ h) :
    g*h⁻¹ ∈ centralizer (A : Set G) := by
  apply mem_centralizer_iff.mpr
  intro a ha
  apply mul_inv_eq_iff_eq_mul.mp
  let b : A := ⟨a,ha⟩
  have he := hg b
  have ht := hh b
  rw [conjugate_mat] at he ht
  have hr : a*g*a⁻¹ = g*h⁻¹*(a*h*a⁻¹) := by
    apply mat_injective hf
    rw [map_mul (mat χ) (g*h⁻¹),ht,mul_smul_comm,← map_mul,inv_mul_cancel_right]
    exact he
  rw [show a*(g*h⁻¹)*a⁻¹ = (a*g*a⁻¹)*(a*h*a⁻¹)⁻¹ by group,hr]
  group

omit [Finite G] [Finite V] in
theorem fixed_line {A : Subgroup G} {g : G} {c : ZMod 5} (hc : c ≠ 0) {x : G}
    (hx : mat χ x = c • mat χ g)
    (hf : Function.Injective χ) (hh : x ∈ centralizer (A : Set G)) :
    g ∈ centralizer (A : Set G) := by
  apply mem_centralizer_iff.mpr
  intro a ha
  have h := congrArg (mat χ) (mem_centralizer_iff.mp hh _ ha)
  rw [map_mul,map_mul,hx,mul_smul_comm,smul_mul_assoc] at h
  exact mat_injective hf (by rw [map_mul,map_mul]; exact smul_right_injective _ hc h)

omit [Finite G] in
theorem ker_comm (c : centralChief q N 2) : commInside q.ker := by
  intro a ha b hb
  exact mem_centralizer_iff.mp (c.kernel.le hb).2 _ (c.kernel.le ha).1

omit [Finite G] in
theorem comm_ker {a g : G} (ha : a ∈ N.comap q)
    (hg : q g ∈ centralizer (N : Set H)) :
    g*a*g⁻¹*a⁻¹ ∈ q.ker := by
  have hc : q a * q g = q g * q a := mem_centralizer_iff.mp hg _ ha
  rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,← hc,
    mul_inv_cancel_right,mul_inv_cancel]

theorem eigen_conj (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (c : centralChief q N 2) {g : G} (hg : q g ∈ centralizer (N : Set H))
    (hs : ∀ a ∈ N.comap q, Commute g (a^2)) :
    commonEigen (conjugations χ (N.comap q)) (mat χ g) := by
  intro a
  let z := g*a.val*g⁻¹*a.val⁻¹
  have hz : z ∈ q.ker := comm_ker (q:=q) a.property hg
  have ht : z^2 = 1 := comm_square (hs _ a.property) (central_ker c a.property hz)
  have he : a.val*g*a.val⁻¹ = z*g := by
    have hh : a.val*g*a.val⁻¹ = z⁻¹*g := by unfold z; group
    rw [hh,inv_eq_of_mul_eq_one_right (show z*z = 1 by rw [← pow_two,ht])]
  rw [conjugate_mat,he,map_mul]
  by_cases h : z = 1
  · exact ⟨1,by rw [h,map_one,one_mul,one_smul]⟩
  refine ⟨-1,?_⟩
  apply LinearMap.ext
  intro v
  change χ z (χ g v) = (-1 : ZMod 5) • χ g v
  rw [neg_one_smul]
  exact normal_involution hf hi hd hn (ker_comm c) hz ht h _

end ConjMatrices

/- ## Rank bound and the equality case for the section -/

section MatrixBound

open SylowOdd
attribute [local instance] SylowBinary.three primeFive
variable {G H V : Type} [Group G] [Group H] [Finite G]
  [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {q : G →* H} {N : Subgroup H} {χ : Linear (ZMod 5) G V}

def matrixCover (q : G →* H) (N : Subgroup H) (χ : Linear (ZMod 5) G V) : Prop :=
  ∃ r : N → G, (∀ i, q (r i) = i.val) ∧ r 1 = 1 ∧
    ∀ g, commonEigen (conjugations χ (N.comap q)) (mat χ g) →
      ∃ (i : N) (k : (ZMod 5)ˣ), mat χ g = (k : ZMod 5) • mat χ (r i)

theorem chief_bound (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (c : centralChief q N 2) :
    Nat.card N ≤ 64 ∧ (Nat.card N = 64 → matrixCover q N χ) := by
  have : Finite H := Finite.of_surjective _ c.onto
  let := Fintype.ofFinite N
  have hz := cover_center c (nonabelian_cover hf hi hd hn c)
  choose t ht using fun i : N => c.onto i.val
  let r : N → G := fun i => t i * (t 1)⁻¹
  have hr (i : N) : q (r i) = i.val := by
    change q (t i*(t 1)⁻¹) = _
    rw [map_mul,map_inv,ht,ht,Subgroup.coe_one,inv_one,mul_one]
  have hu (i : N) : r i ∈ N.comap q := by rw [mem_comap,hr]; exact i.property
  let A := N.comap q
  let v (i : N) := mat χ (r i)
  let T := conjugations χ A
  have he (i : N) (a : A) : ∃ k : ZMod 5, T a (v i) = k • v i := by
    have h : q (r i) ∈ centralizer (N : Set H) :=
      mem_centralizer_iff.mpr (fun x hx => (c.elem.1 _ hx _ (hu i)).eq)
    exact eigen_conj hf hi hd hn c h (fun y hy => central_ker c (hu i) (section_square c hy)) a
  choose k hk using he
  have hs : Function.Injective k := by
    intro i j hij
    have hc := same_values hf (g:=r i) (h:=r j) (A:=A) (c:=k i) (hk i) (by rw [hij]; exact hk j)
    have h : r i*(r j)⁻¹ ∈ q.ker :=
      hz.le ⟨A.mul_mem (hu _) (A.inv_mem (hu _)),hc⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,hr,hr,mul_inv_eq_one] at h
    exact Subtype.ext h
  have hne (i : N) : v i ≠ 0 := mat_ne hi _
  have hm : Module.finrank (ZMod 5) (Module.End (ZMod 5) V) = 64 := by
    change Module.finrank (ZMod 5) (V →ₗ[ZMod 5] V) = _
    rw [Module.finrank_linearMap,hd]
  rw [Nat.card_eq_fintype_card]
  refine ⟨(joint_independent hk hs hne).fintype_card_le_finrank.trans_eq hm,
    fun h => ⟨r,hr,mul_inv_cancel _,?_⟩⟩
  intro g hg
  exact unique_line hk hs hne (h.trans hm.symm) hg (mat_ne hi g)

omit [Finite G] [Finite V] in
theorem central_scalar (hf : Function.Injective χ) (mc : matrixCover q N χ)
    (hz : insideCenter (N.comap q) = q.ker) {g : G}
    (hg : g ∈ centralizer (N.comap q : Set G)) :
    ∃ k : (ZMod 5)ˣ, mat χ g = (k : ZMod 5) • 1 := by
  obtain ⟨r,hr,hr1,h⟩ := mc
  have he : commonEigen (conjugations χ (N.comap q)) (mat χ g) := by
    intro a
    exact ⟨1,by rw [conjugate_mat,mem_centralizer_iff.mp hg _ a.property,
      mul_inv_cancel_right,one_smul]⟩
  obtain ⟨i,k,hk⟩ := h g he
  have ha : r i ∈ N.comap q := by rw [mem_comap,hr]; exact i.property
  have hk' : r i ∈ q.ker := hz.le ⟨ha,fixed_line k.ne_zero hk hf hg⟩
  have hi : i = 1 := Subtype.ext ((hr i).symm.trans (show q (r i) = 1 from hk'))
  exact ⟨k,by rwa [hi,hr1,map_one] at hk⟩

omit [Finite G] [Finite V] in
theorem scalar_commutes (hf : Function.Injective χ) {z : G} {k : (ZMod 5)ˣ}
    (hk : mat χ z = (k : ZMod 5) • 1) (a : G) : Commute a z := by
  apply mat_injective hf
  rw [map_mul,map_mul,hk,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

omit [Finite G] [Finite V] in
theorem eighth_power (hf : Function.Injective χ)
    {x y : G} {j k : (ZMod 5)ˣ} (hj : mat χ x = (j : ZMod 5) • mat χ y)
    (hk : mat χ (y^2) = (k : ZMod 5) • 1) : x^8 = 1 := by
  have he (t : (ZMod 5)ˣ) : (t : ZMod 5)^4 = 1 := by
    have ht : t^4 = 1 := by rw [← card_scalars]; exact pow_card_eq_one'
    exact congrArg Units.val ht
  apply mat_injective hf
  have he' : (j : ZMod 5)^8 = 1 := by
    rw [show 8 = (4:ℕ)*2 by decide,pow_mul,he,one_pow]
  rw [map_one,map_pow,hj,smul_pow,he',one_smul,show 8 = (2:ℕ)*4 by decide,
    pow_mul,← map_pow,hk,smul_pow,he,one_pow,one_smul]

theorem map_limited (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (c : centralChief q N 2) (mc : matrixCover q N χ) (F : KernelModule H 2 N) :
    Nat.card (F.ρ.comp q).ker ≤ Nat.card N * 4 ∧ IsPGroup 2 (F.ρ.comp q).ker := by
  have hz := cover_center c (nonabelian_cover hf hi hd hn c)
  have hsc {y : G} (hy : y ∈ N.comap q) : ∃ k : (ZMod 5)ˣ,
      mat χ (y^2) = (k : ZMod 5) • 1 :=
    central_scalar hf mc hz (hz.ge (section_square c hy)).2
  let K := (F.ρ.comp q).ker
  have h (g : K) : commonEigen (conjugations χ (N.comap q)) (mat χ g.val) := by
    apply eigen_conj hf hi hd hn c
    · apply mem_centralizer_iff.mpr
      intro y hy
      obtain ⟨v,hv⟩ := F.e.surjective ⟨y,hy⟩
      have hh := (module_fixed F (q g.val) v).mp (by
        rw [show F.ρ (q g.val) = 1 from g.property]; rfl)
      rw [hv] at hh
      exact hh.symm.eq
    intro a ha
    obtain ⟨k,hk⟩ := hsc ha
    exact scalar_commutes hf hk _
  obtain ⟨r,hr,-,hc⟩ := mc
  choose t u hu using fun g : K => hc g.val (h g)
  constructor
  · let f : K → N × (ZMod 5)ˣ := fun g => (t g,u g)
    have hif : Function.Injective f := by
      intro x y hxy
      have ht : t x = t y := congrArg Prod.fst hxy
      have hj : u x = u y := congrArg Prod.snd hxy
      apply Subtype.ext
      apply mat_injective hf
      rw [hu x,hu y,ht,hj]
    have : Finite H := Finite.of_surjective _ c.onto
    have he := Nat.card_le_card_of_injective _ hif
    rw [Nat.card_prod,show Nat.card (ZMod 5)ˣ = 4 from card_scalars] at he
    exact he
  intro g
  have ha : r (t g) ∈ N.comap q := by rw [mem_comap,hr]; exact (t g).property
  obtain ⟨k,hk⟩ := hsc ha
  exact ⟨3,Subtype.ext (eighth_power hf (hu g) hk)⟩

end MatrixBound

/- ## Half-dimensional fixed spaces in the kernel -/

section FixedBound

open SylowOdd
attribute [local instance] SylowBinary.three primeFive
variable {G H V : Type} [Group G] [Group H] [Finite G]
  [AddCommGroup V] [Module (ZMod 5) V] [Finite V]
  {q : G →* H} {N : Subgroup H} {χ : Linear (ZMod 5) G V}

abbrev fixedSet (χ : Linear (ZMod 5) G V) (g : G) := {v : V | χ g v = v}

omit [Finite G] in
theorem anti_count {g a : G} (hd : Module.finrank (ZMod 5) V = 8)
    (ha : ∀ v, χ g (χ a v) = -χ a (χ g v)) :
    Nat.card (fixedSet χ g) ≤ 625 := by
  let S := fixedSet χ g
  let f : S × S → V := fun x => x.1.val + χ a x.2.val
  have hi : Function.Injective f := by
    intro x y he
    change x.1.val + χ a x.2.val = y.1.val + χ a y.2.val at he
    have ht := congrArg (χ g) he
    rw [map_add,map_add,ha,ha,show χ g x.1.val = x.1.val from x.1.property,
      show χ g x.2.val = x.2.val from x.2.property,show χ g y.1.val = y.1.val from y.1.property,
      show χ g y.2.val = y.2.val from y.2.property] at ht
    have hx : x.1.val = y.1.val := by
      apply smul_right_injective V (by decide : (2 : ZMod 5) ≠ 0)
      change (2 : ZMod 5) • x.1.val = (2 : ZMod 5) • y.1.val
      rw [two_smul,two_smul]
      calc
        _ = (x.1.val + χ a x.2.val) + (x.1.val + -χ a x.2.val) := by abel
        _ = _ := by rw [he,ht]; abel
    rw [hx] at he
    exact Prod.ext (Subtype.ext hx) (Subtype.ext ((χ a).injective (add_left_cancel he)))
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K:=ZMod 5) (V:=V),
    show Nat.card (ZMod 5) = 5 by rw [Nat.card_eq_fintype_card,ZMod.card],hd] at hc
  change Nat.card S ≤ _
  nlinarith

omit [Finite G] [Finite V] in
theorem scalar_count (hf : Function.Injective χ) {g : G} (h : g ≠ 1)
    {k : (ZMod 5)ˣ} (hk : mat χ g = (k : ZMod 5) • 1) :
    Nat.card (fixedSet χ g) ≤ 625 := by
  have ht (x : fixedSet χ g) : x.val = 0 := by
    by_contra hx
    have he : χ g x.val = (k : ZMod 5) • x.val := LinearMap.congr_fun hk _
    have h1 : (k : ZMod 5) = 1 := smul_left_injective (ZMod 5) hx
      (he.symm.trans (x.property.trans (one_smul _ _).symm))
    exact h (mat_injective hf (by rw [map_one,hk,h1,one_smul]))
  have : Subsingleton (fixedSet χ g) :=
    ⟨fun x y => Subtype.ext ((ht x).trans (ht y).symm)⟩
  have h1 : Nat.card (fixedSet χ g) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨this,⟨⟨0,map_zero _⟩⟩⟩
  rw [h1]; decide

theorem kernel_count (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : Module.finrank (ZMod 5) V = 8) (hn : ¬IsPGroup 3 (active 3 G))
    (c : centralChief q N 2) (mc : matrixCover q N χ) (F : KernelModule H 2 N)
    {g : G} (hg : g ∈ (F.ρ.comp q).ker) (hg' : g ≠ 1) :
    Nat.card (fixedSet χ g) ≤ 625 := by
  have hz := cover_center c (nonabelian_cover hf hi hd hn c)
  by_cases hh : g ∈ centralizer (N.comap q : Set G)
  · obtain ⟨k,hk⟩ := central_scalar hf mc hz hh
    exact scalar_count hf hg' hk
  rw [mem_centralizer_iff] at hh
  push Not at hh
  obtain ⟨a,ha,hne⟩ := hh
  have hm : q g ∈ centralizer (N : Set H) := by
    apply mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨v,hv⟩ := F.e.surjective ⟨y,hy⟩
    have ht := (module_fixed F (q g) v).mp (by rw [show F.ρ (q g) = 1 from hg]; rfl)
    rw [hv] at ht
    exact ht.symm.eq
  let z := g*a*g⁻¹*a⁻¹
  have hzk : z ∈ q.ker := comm_ker (q:=q) ha hm
  obtain ⟨k,hk⟩ := central_scalar hf mc hz (hz.ge (section_square c ha)).2
  have ht := comm_square (scalar_commutes hf hk g) (central_ker c ha hzk)
  have hne' : z ≠ 1 := fun he => hne (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)).symm
  have hneg := normal_involution hf hi hd hn (ker_comm c) hzk ht hne'
  apply anti_count (a:=a) hd
  intro v
  have he : z*(a*g) = g*a := by unfold z; group
  have hv := congrArg (fun x => χ x v) he
  simp only [map_mul,mul_apply_eq_comp] at hv
  exact hv.symm.trans (hneg _)

end FixedBound

end SylowAssembly

#print axioms SylowAssembly.trim_eigen
#print axioms SylowAssembly.read_combination
#print axioms SylowAssembly.joint_independent
#print axioms SylowAssembly.unique_line
#print axioms SylowAssembly.mat_injective
#print axioms SylowAssembly.mat_ne
#print axioms SylowAssembly.conjugate_mat
#print axioms SylowAssembly.same_values
#print axioms SylowAssembly.fixed_line
#print axioms SylowAssembly.ker_comm
#print axioms SylowAssembly.comm_ker
#print axioms SylowAssembly.eigen_conj
#print axioms SylowAssembly.chief_bound
#print axioms SylowAssembly.central_scalar
#print axioms SylowAssembly.scalar_commutes
#print axioms SylowAssembly.eighth_power
#print axioms SylowAssembly.map_limited
#print axioms SylowAssembly.anti_count
#print axioms SylowAssembly.scalar_count
#print axioms SylowAssembly.kernel_count
