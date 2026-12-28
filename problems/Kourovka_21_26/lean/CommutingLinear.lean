import FormalConjecturesUtil

/-!
# A translated vector for commuting groups in arbitrary dimension

The proof counts dependent coordinate vectors using the endomorphism ring
of a simple module. The actions are allowed to have arbitrary kernels.
-/

namespace SylowLinear

open Module Finset

/- ## Avoiding several sets by counting incidences -/

section TotalCount

variable {X I A : Type} [Finite X] [Finite I] [Finite A]

def thin (k : ℕ) (B : X → Prop) : Prop := Nat.card {x : X // B x} * k < Nat.card X

theorem thin_mono {k l : ℕ} {B C : X → Prop}
    (h : thin k B) (hl : l ≤ k) (hc : ∀ x, C x → B x) : thin l C := by
  have hcard : Nat.card {x : X // C x} ≤ Nat.card {x : X // B x} :=
    Nat.card_le_card_of_injective (fun x => ⟨x.val,hc x.val x.property⟩)
      (fun _ _ he => Subtype.ext (congrArg (fun z : {x // B x} => z.val) he))
  exact lt_of_le_of_lt (Nat.mul_le_mul hcard hl) h

theorem avoid_thin [Nonempty X] (B : I → X → Prop)
    (h : ∀ i, thin (Nat.card I) (B i)) : ∃ x, ∀ i, ¬B i x := by
  classical
  let := Fintype.ofFinite I
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨Classical.arbitrary X,fun i => isEmptyElim i⟩
  | inr hi =>
    by_contra! hc
    let D := Σ i, {x : X // B i x}
    have ht : Nat.card X ≤ Nat.card D :=
      Nat.card_le_card_of_surjective (fun u : D => u.2.val)
        (fun x => (hc x).elim fun i e => ⟨⟨i,x,e⟩,rfl⟩)
    have hlt : Nat.card D * Nat.card I < Nat.card X * Nat.card I := by
      rw [show Nat.card D = _ from Nat.card_sigma,Finset.sum_mul]
      have v := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
        (f:=fun i => Nat.card {x : X // B i x} * Nat.card I)
        (g:=fun _ => Nat.card X) (fun i _ => h i)
      simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
        mul_comm (Nat.card I)] using v
    exact (not_lt.mpr (Nat.mul_le_mul_right _ ht)) hlt

theorem few_incidents [Nonempty X] (B : X → Prop) (R : X → A → Prop) {k M : ℕ}
    (hm : Nat.card A < M) (low : ∀ x, B x → k ≤ Nat.card {a // R x a})
    (high : ∀ a, Nat.card {x // R x a} * M ≤ Nat.card X) : thin k B := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite {x : X // B x}
  let D := Σ x : {x : X // B x}, {a // R x.val a}
  let E := Σ a : A, {x // R x a}
  have hlow : Nat.card {x // B x} * k ≤ Nat.card D := by
    rw [show Nat.card D = _ from Nat.card_sigma]
    simpa only [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] using
      Finset.sum_le_sum (s:=Finset.univ)
        (fun x _ => low (x : {x : X // B x}).val x.property)
  have hle : Nat.card D ≤ Nat.card E := by
    refine Nat.card_le_card_of_injective (fun u => ⟨u.2.val,u.1.val,u.2.property⟩) ?_
    rintro ⟨⟨x,hx⟩,⟨a,ha⟩⟩ ⟨⟨y,hy⟩,⟨b,hb⟩⟩ he
    have h₁ : a = b := congrArg Sigma.fst he
    have h₂ : x = y := congrArg (fun u : E => u.2.val) he
    subst y b
    rfl
  have hhigh : Nat.card E * M ≤ Nat.card X * Nat.card A := by
    rw [show Nat.card E = _ from Nat.card_sigma,Finset.sum_mul]
    simpa only [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
      mul_comm (Nat.card A)] using Finset.sum_le_sum (s:=Finset.univ) (fun a _ => high a)
  exact lt_of_mul_lt_mul_right
    (lt_of_le_of_lt ((Nat.mul_le_mul_right M (hlow.trans hle)).trans hhigh)
      (Nat.mul_lt_mul_of_pos_left hm Nat.card_pos)) (Nat.zero_le M)

theorem nonzero_count [Zero A] : Nat.card {a : A // a ≠ 0} < Nat.card A := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro hs
  obtain ⟨v,hv⟩ := hs 0
  exact v.property hv

end TotalCount

/- ## Independence after translation on a direct sum -/

section FreeCount

variable {D X S W I J : Type} [DivisionRing D] [AddCommGroup S] [Module D S]
  [AddCommGroup W] [Module D W] [Fintype I]

def relation (u : I → S) (a : {c : I → D // c ≠ 0}) : Prop :=
  ∑ i, a.val i • u i = 0

theorem many_relations [Finite D] {u : I → S} (h : ¬LinearIndependent D u) :
    Nat.card D - 1 ≤ Nat.card {a : {c : I → D // c ≠ 0} // relation u a} := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨a,ha,j,hj⟩ := h
  let f (t : Dˣ) : {b : {c : I → D // c ≠ 0} // relation u b} :=
    ⟨⟨fun i => t.val * a i,fun he => mul_ne_zero t.ne_zero hj (congrFun he j)⟩,by
      change ∑ i, (t.val * a i) • u i = 0
      simp only [mul_smul,← Finset.smul_sum,ha,smul_zero]⟩
  rw [← Nat.card_units]
  apply Nat.card_le_card_of_injective f
  intro v w h
  exact Units.ext (mul_right_cancel₀ hj
    (congrArg (fun z : {b : {c : I → D // c ≠ 0} // relation u b} => z.val.val j) h))

theorem shift_row [DecidableEq J] (u : W →ₗ[D] S) (j : I ↪ J) (t : I → S)
    (a : I → D) {b : I} (hb : a b ≠ 0) (x : J → W) (w : W) :
    let y := fun k => x k + (if k = j b then (a b)⁻¹ • w else 0)
    (∑ i, a i • (u (y (j i)) + t i)) =
      (∑ i, a i • (u (x (j i)) + t i)) + u w := by
  intro y
  have he : u w = ∑ i, if j i = j b then a i • u ((a b)⁻¹ • w) else 0 := by
    rw [Finset.sum_eq_single b]
    · simp [map_smul,smul_inv_smul₀ hb]
    · intro i _ hi
      exact ite_eq_right (j.injective.ne hi)
    · simp
  rw [he,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = b
  · simp only [y,he,ite_true,map_add,smul_add]
    abel
  simp [y,he]

theorem one_relation [Finite X] (e : X ≃ (J → W))
    (u : W →ₗ[D] S) (hu : Function.Injective u) (j : I ↪ J) (t : I → S)
    (a : {c : I → D // c ≠ 0}) :
    Nat.card {x // relation (fun i => u (e x (j i)) + t i) a} * Nat.card W ≤ Nat.card X := by
  classical
  have hn := a.property
  rw [Function.ne_iff] at hn
  obtain ⟨b,hb⟩ := hn
  change a.val b ≠ 0 at hb
  let Y := {x // relation (fun i => u (e x (j i)) + t i) a}
  let g (p : Y × W) := e.symm (fun k => e p.1.val k +
    (if k = j b then (a.val b)⁻¹ • p.2 else 0))
  let F (x : X) := ∑ i, a.val i • (u (e x (j i)) + t i)
  have h (p : Y × W) : F (g p) = u p.2 := by
    have hz : F p.1.val = 0 := p.1.property
    simp only [g,F,e.apply_symm_apply]
    exact (shift_row u j t _ hb _ _).trans ((congrArg (· + u p.2) hz).trans (zero_add _))
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective g ?_
  rintro ⟨x,y⟩ ⟨z,w⟩ he
  have he' : y = w := hu ((h (x,y)).symm.trans ((congrArg F he).trans (h (z,w))))
  subst w
  simp only [g,Equiv.apply_eq_iff_eq] at he
  exact Prod.ext (Subtype.ext (e.injective
    (funext fun k => add_right_cancel (congrFun he k)))) rfl

theorem singular_thin [Finite X] [Nonempty X] [Finite D] [Finite W]
    (e : X ≃ (J → W)) (u : W →ₗ[D] S) (hu : Function.Injective u)
    (j : I ↪ J) (t : I → S) (hs : Nat.card (I → D) ≤ Nat.card W) :
    thin (Nat.card D - 1) (fun x => ¬ LinearIndependent D (fun i => u (e x (j i)) + t i)) :=
  few_incidents _ (fun x a => relation (fun i => u (e x (j i)) + t i) a)
    (lt_of_lt_of_le nonzero_count hs) (fun _ h => many_relations h)
    (fun a => one_relation e u hu j t a)

end FreeCount

/- ## Selecting vectors in one irreducible component -/

section SelectLinear

variable {D V S I : Type} [DivisionRing D] [AddCommGroup S] [Module D S]
  [AddCommGroup V] {α : I → Type} {m : ℕ}

def fulfills {U : Type} (A : U → V → V) (x u : V) : Prop :=
  ∀ a, A a x = x → A a u = u

def selection (A : (i : I) → α i → V → V) : Prop :=
  ∀ u t : I → V, ∃ x, ∀ i, fulfills (A i) (x + t i) (u i)

def few (A : (i : I) → α i → V → V) (i : I) : Prop :=
  ∀ u t : V, thin (Nat.card I) (fun x => ¬ fulfills (A i) (x + t) u)

theorem selection_of_few [Finite I] [Finite V] (A : (i : I) → α i → V → V)
    (h : ∀ i, few A i ∨ selection A) : selection A := by
  classical
  by_contra hs
  apply hs
  intro u t
  obtain ⟨x,hx⟩ := avoid_thin (fun i x => ¬fulfills (A i) (x + t i) (u i))
    (fun i => ((h i).resolve_right hs) (u i) (t i))
  exact ⟨x,fun i => not_not.mp (hx i)⟩

theorem enlarge [Finite S] (N : Submodule D S) (hn : finrank D N ≤ m)
    (hm : m ≤ finrank D S) : ∃ W : Submodule D S, N ≤ W ∧ finrank D W = m := by
  by_cases he : finrank D N = m
  · exact ⟨N,le_rfl,he⟩
  obtain ⟨s,hs⟩ := N.exists_of_finrank_lt (by omega)
  have h : s ∉ N := by simpa using hs 1 one_ne_zero
  have ht := Submodule.finrank_sup_span_singleton h
  obtain ⟨W,hw,hd⟩ := enlarge (N ⊔ D ∙ s) (by omega : finrank D ↥(N ⊔ D ∙ s) ≤ m) hm
  exact ⟨W,le_sup_left.trans hw,hd⟩
termination_by m - finrank D N

theorem put_inside [Finite S] (hm : m ≤ finrank D S) (v : Fin m → S) :
    ∃ W : Submodule D S, (∀ j, v j ∈ W) ∧ finrank D W = m := by
  obtain ⟨W,hw,hd⟩ := enlarge (Submodule.span D (Set.range v))
    ((finrank_range_le_card v).trans (Fintype.card_fin _).le) hm
  exact ⟨W,fun j => hw (Submodule.subset_span (Set.mem_range_self j)),hd⟩

theorem independent_covers [Finite S] [NeZero m] (W : Submodule D S)
    (hd : finrank D W = m) {v : Fin m → S} (hv : ∀ j, v j ∈ W)
    (h : LinearIndependent D v) : W = Submodule.span D (Set.range v) := by
  have hl : Submodule.span D (Set.range v) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hv j)
  exact (Submodule.eq_of_le_of_finrank_eq hl (by
    rw [finrank_span_eq_card h,hd,Fintype.card_fin])).symm

variable [Finite V] [Finite D] [Finite S] [Finite I]
  {A : (i : I) → α i → V → V} {i : I}

omit [Finite I] in
theorem abundant [Nontrivial S] (e : V ≃+ (Fin m → S)) (hk : Nat.card I < Nat.card D)
    (h : finrank D S ≤ m)
    (own : ∀ x u, (∀ b, e u b ∈ Submodule.span D (Set.range (e x))) →
      fulfills (A i) x u) : few A i := by
  intro u t
  let d := finrank D S
  have : NeZero d := ⟨(finrank_pos (R:=D) (M:=S)).ne'⟩
  let j : Fin d ↪ Fin m := Fin.castLEEmb h
  have hc : Nat.card (Fin d → D) ≤ Nat.card S := by
    rw [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=D) (V:=S)]
  apply thin_mono (singular_thin e.toEquiv LinearMap.id Function.injective_id j
    (fun k => e t (j k)) hc) (by omega)
  intro x hb hl
  apply hb
  apply own
  intro b
  have ht : LinearIndependent D (fun k => e (x+t) (j k)) := by
    rw [map_add]
    exact hl
  have hr : Set.range (fun k => e (x+t) (j k)) ⊆ Set.range (e (x+t)) :=
    by rintro _ ⟨k,rfl⟩; exact ⟨j k,rfl⟩
  apply Submodule.span_mono hr
  rw [ht.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)]
  exact Submodule.mem_top

omit [Finite V] in
theorem scarce [NeZero m] (e : V ≃+ (Fin m → S)) (hk : Nat.card I < Nat.card D)
    (h : m ≤ finrank D S)
    (own : ∀ x u, (∀ b, e u b ∈ Submodule.span D (Set.range (e x))) →
      fulfills (A i) x u)
    (other : ∀ j, j ≠ i → ∀ x u, LinearIndependent D (e x) →
      fulfills (A j) x u) : selection A := by
  classical
  intro u t
  obtain ⟨W,hw,hd⟩ := put_inside h (e (u i))
  have hc : Nat.card (Fin m → D) ≤ Nat.card W := by
    rw [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=D) (V:=W),hd]
  let a (j : I) := e (t j - t i)
  obtain ⟨y,hy⟩ := avoid_thin (fun j (y : Fin m → W) =>
      ¬LinearIndependent D (fun b => W.subtype (y b) + a j b))
    (fun j => thin_mono
      (singular_thin (Equiv.refl _) W.subtype W.subtype_injective
        (Function.Embedding.refl _) (a j) hc) (by omega) (fun _ h => h))
  let v := fun b => W.subtype (y b)
  let x := e.symm v - t i
  have he (j : I) : LinearIndependent D (e (x + t j)) := by
    rw [show x + t j = e.symm v + (t j - t i) by unfold x; abel,
      map_add,e.apply_symm_apply]
    exact not_not.mp (hy j)
  refine ⟨x,fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    apply own
    have hx : e (x + t i) = v := by simp [x]
    rw [← independent_covers W hd (v:=e (x + t i)) (by rw [hx]; exact fun b => (y b).property)
      (he i)]
    exact hw
  exact other j hj _ _ (he j)

theorem simple_choice [Nontrivial S] [NeZero m] (e : V ≃+ (Fin m → S))
    (hk : Nat.card I < Nat.card D)
    (own : ∀ x u, (∀ b, e u b ∈ Submodule.span D (Set.range (e x))) →
      fulfills (A i) x u)
    (other : ∀ j, j ≠ i → ∀ x u, LinearIndependent D (e x) →
      fulfills (A j) x u) : few A i ∨ selection A := by
  rcases le_total (finrank D S) m with h|h
  · exact Or.inl (abundant e hk h own)
  exact Or.inr (scarce e hk h own other)

end SelectLinear

/- ## Independent coordinates in an isotypic module -/

section SimpleFamily

variable {R V S I : Type} [Ring R] [AddCommGroup V] [AddCommGroup S]
  [Module R V] [Module R S] {m : ℕ} {α : I → Type} {i : I}

/-- The sum of all copies of a simple submodule is fully invariant. -/
theorem copies [Finite V] [Nontrivial V] (h : ∀ U : Submodule R V,
    U.IsFullyInvariant → U = ⊥ ∨ U = ⊤) :
    ∃ (n : ℕ) (_ : NeZero n) (U : Submodule R V), IsSimpleModule R U ∧
      Nonempty (V ≃ₗ[R] Fin n → U) := by
  obtain ⟨T,ht⟩ := IsAtomic.exists_atom (Submodule R V)
  have : IsSimpleModule R T := isSimpleModule_iff_isAtom.mpr ht
  have he : isotypicComponent R V T = ⊤ :=
    (h _ (.isotypicComponent R V T)).resolve_left (bot_lt_isotypicComponent T).ne'
  have : IsSemisimpleModule R V := IsSemisimpleModule.congr
    (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ he.symm))
  exact (isIsotypic_iff_isFullyInvariant_imp_bot_or_top.mpr h).linearEquiv_fun

theorem fix_span {x : Fin m → S} {z : R} (h : ∀ j, z • x j = x j)
    {u : S} (hu : u ∈ Submodule.span (Module.End R S) (Set.range x)) : z • u = u := by
  induction hu using Submodule.span_induction with
  | mem s hs => obtain ⟨j,rfl⟩ := hs; exact h j
  | zero => exact smul_zero _
  | add s t _ _ hs ht => rw [smul_add,hs,ht]
  | smul a s _ hs =>
    change z • a s = a s
    rw [← map_smul,hs]

theorem fix_copies (e : V ≃ₗ[R] Fin m → S) (z : R) {v u : V} (h : z • v = v)
    (hu : ∀ j, e u j ∈ Submodule.span (Module.End R S) (Set.range (e v))) : z • u = u := by
  have h' := congrArg e h
  rw [map_smul] at h'
  apply e.injective
  rw [map_smul]
  exact funext (fun j => fix_span (z:=z) (fun l => congrFun h' l) (hu j))

theorem separate_copies (a : (Fin m → S) →ₗ[R] S) {v : Fin m → S}
    (h : LinearIndependent (Module.End R S) v) (ha : a v = 0) (u : Fin m → S) :
    a u = 0 := by
  let b : Fin m → Module.End R S := fun j => a.comp (LinearMap.single R (fun _ => S) j)
  have sum (x : Fin m → S) : ∑ j, b j • x j = a x := by
    change ∑ j, a (Pi.single j (x j)) = _
    rw [← map_sum]
    congr 1
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · exact Pi.single_eq_same _ _
    · intro j _ hj
      exact Pi.single_eq_of_ne (Ne.symm hj) _
    · simp
  rw [← sum] at ha ⊢
  have hb := Fintype.linearIndependent_iff.mp h b ha
  simp [hb]

theorem fix_from_independence (e : V ≃ₗ[R] Fin m → S) (a : Module.End R V)
    {v : V} (h : LinearIndependent (Module.End R S) (e v)) (ha : a v = v) (u : V) :
    a u = u := by
  let f := (e.toLinearMap.comp (a - 1)).comp e.symm.toLinearMap
  have hv : f (e v) = 0 := by simp [f,ha]
  have hu : f (e u) = 0 := funext fun j =>
    separate_copies ((LinearMap.proj j).comp f) h (congrFun hv j) (e u)
  simpa [f,sub_eq_zero] using hu

def enough (R V I : Type) [Ring R] [AddCommGroup V] [Module R V] : Prop :=
  ∃ z : I → R, (∀ i r, z i * r = r * z i) ∧
    Function.Injective (fun i => (fun v : V => z i • v)) ∧
    ∀ i, ∃ v : V, z i • v ≠ v

theorem lower_end [Finite I] [Finite S] (e : V ≃ₗ[R] Fin m → S)
    (h : enough R V I) : Nat.card I < Nat.card (Module.End R S) := by
  classical
  obtain ⟨z,hz,hi,hn⟩ := h
  let a (j : I) : Module.End R S := {
    toFun s := z j • s
    map_add' := smul_add _
    map_smul' r s := by
      change z j • r • s = r • z j • s
      rw [← mul_smul,hz, mul_smul] }
  have : Finite (Module.End R S) := Finite.of_injective _ DFunLike.coe_injective
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (Module.End R S)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective a ?_ ?_
  · intro j k he
    apply hi
    funext v
    apply e.injective
    change e (z j • v) = e (z k • v)
    rw [map_smul,map_smul]
    exact funext fun b => DFunLike.congr_fun he (e v b)
  intro hs
  obtain ⟨j,hj⟩ := hs 1
  obtain ⟨v,hv⟩ := hn j
  apply hv
  apply e.injective
  rw [map_smul]
  exact funext fun b => DFunLike.congr_fun hj (e v b)

theorem action_choice [Finite I] [Finite V] [Nontrivial V] (A : (j : I) → α j → V → V)
    (h : ∀ U : Submodule R V, U.IsFullyInvariant → U = ⊥ ∨ U = ⊤)
    (hz : enough R V I)
    (own : ∀ a, ∃ r : R, ∀ v, A i a v = r • v)
    (other : ∀ j, j ≠ i → ∀ a, ∃ b : Module.End R V, ∀ v, A j a v = b v) :
    few A i ∨ selection A := by
  obtain ⟨m,_,T,hT,⟨e⟩⟩ := copies h
  have : Nontrivial T := IsSimpleModule.nontrivial R T
  have : Finite (Module.End R T) := Finite.of_injective _ DFunLike.coe_injective
  refine simple_choice e.toAddEquiv (lower_end e hz) ?_ ?_
  · intro x u hu a ha
    obtain ⟨z,he⟩ := own a
    rw [he] at ha ⊢
    exact fix_copies e z ha hu
  intro j hj x u hx a ha
  obtain ⟨b,hb⟩ := other j hj a
  rw [hb] at ha ⊢
  exact fix_from_independence e b hx ha u

end SimpleFamily

/- ## An endomorphism ring for one index at a time -/

section CentralRing

variable {V I : Type} [AddCommGroup V] {α : I → Type}
  {A : (i : I) → α i → AddMonoid.End V}

def onAdd (A : (i : I) → α i → AddMonoid.End V) (i : I) : α i → V → V :=
  fun a x => A i a x

def jointlySimple (A : (i : I) → α i → AddMonoid.End V) : Prop :=
  ∀ U : AddSubgroup V, (∀ i a, ∀ v ∈ U, A i a v ∈ U) → U = ⊥ ∨ U = ⊤

theorem module_action {s : Set (AddMonoid.End V)} (f : AddMonoid.End V) (hf : f ∈ s) :
    ∃ b : Module.End (Subring.centralizer s) V, ∀ v, f v = b v := by
  refine ⟨{ toFun := f
            map_add' := map_add f
            map_smul' := fun r v => ?_ },fun _ => rfl⟩
  exact DFunLike.congr_fun (Subring.mem_centralizer_iff.mp r.property f hf) v

theorem invariant (i : I) (R : Subring (AddMonoid.End V)) (hA : jointlySimple A)
    (hin : ∀ a, A i a ∈ R)
    (hout : ∀ j, j ≠ i → ∀ a, ∃ b : Module.End R V, ∀ v, A j a v = b v)
    (U : Submodule R V) (hu : U.IsFullyInvariant) : U = ⊥ ∨ U = ⊤ := by
  suffices hs : ∀ j a, ∀ v ∈ U.toAddSubgroup, A j a v ∈ U.toAddSubgroup by
    rcases hA _ hs with he|he
    · exact Or.inl (Submodule.ext fun v => show v ∈ U.toAddSubgroup ↔ v ∈ (⊥ : AddSubgroup V)
        from he ▸ Iff.rfl)
    exact Or.inr (Submodule.ext fun v => show v ∈ U.toAddSubgroup ↔ v ∈ (⊤ : AddSubgroup V)
      from he ▸ Iff.rfl)
  intro j a v hv
  by_cases he : j = i
  · subst j
    exact U.smul_mem (⟨A i a,hin a⟩ : R) hv
  obtain ⟨b,hb⟩ := hout j he a
  rw [hb]
  exact hu b hv

theorem component_selection [Finite I] [Finite V] [Nontrivial V]
    (hA : jointlySimple A)
    (hc : ∀ i j, i ≠ j → ∀ a b, A i a * A j b = A j b * A i a)
    (z : (i : I) → α i)
    (hz : ∀ i j b, A i (z i) * A j b = A j b * A i (z i))
    (hi : Function.Injective (fun i => A i (z i)))
    (hn : ∀ i, ∃ v, A i (z i) v ≠ v) :
    selection (onAdd A) := by
  apply selection_of_few
  intro i
  let s : Set (AddMonoid.End V) := {x | x = A i (z i) ∨
    ∃ j, j ≠ i ∧ ∃ b, x = A j b}
  let R := Subring.centralizer s
  have hin (a : α i) : A i a ∈ R := by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ (rfl|⟨j,hj,b,rfl⟩)
    · exact hz i i a
    exact hc j i hj b a
  have hout (j : I) (hj : j ≠ i) (a : α j) :
      ∃ b : Module.End R V, ∀ v, A j a v = b v :=
    module_action _ (Or.inr ⟨j,hj,a,rfl⟩)
  have hem (j : I) : A j (z j) ∈ R := by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ (rfl|⟨l,hl,b,rfl⟩)
    · exact hz i j (z j)
    exact (hz j l b).symm
  have hen : enough R V I := by
    refine ⟨fun j => ⟨_,hem j⟩,?_,?_,hn⟩
    · intro j r
      have hm : A j (z j) ∈ s := by
        by_cases he : j = i
        · subst j; exact Or.inl rfl
        exact Or.inr ⟨j,he,z j,rfl⟩
      exact Subtype.ext (Subring.mem_centralizer_iff.mp r.property _ hm)
    intro j k he
    exact hi (AddMonoidHom.ext fun v => congrFun he v)
  exact action_choice _ (invariant i R hA hin hout) hen
    (fun a => ⟨⟨_,hin a⟩,fun _ => rfl⟩) hout

end CentralRing

/- ## Distinct central elements in the nontrivial images -/

section OddCenters

variable {V I : Type} [AddCommGroup V] {α : I → Type} [∀ i, Group (α i)]
  {A : (i : I) → α i →* AddMonoid.End V} {pr : I → ℕ}

def users (A : (i : I) → α i →* AddMonoid.End V) := fun i => ∃ g, A i g ≠ 1

def act (A : (i : I) → α i →* AddMonoid.End V) := fun i g => A i g

theorem drop_trivial
    (h : selection (onAdd (act (fun i : {j // users A j} => A i.val)))) :
    selection (onAdd (act A)) := by
  intro u t
  obtain ⟨x,hx⟩ := h (fun i => u i.val) (fun i => t i.val)
  refine ⟨x,fun i => ?_⟩
  by_cases hi : users A i
  · exact hx ⟨i,hi⟩
  intro g _
  have he : A i g = 1 := Classical.byContradiction fun e => hi ⟨g,e⟩
  exact DFunLike.congr_fun he (u i)

theorem drop_simple (h : jointlySimple (act A)) :
    jointlySimple (act (fun i : {j // users A j} => A i.val)) := by
  intro U hu
  apply h
  intro i a v hv
  by_cases hi : users A i
  · exact hu ⟨i,hi⟩ a v hv
  have he : A i a = 1 := Classical.byContradiction fun e => hi ⟨a,e⟩
  change A i a v ∈ U
  rw [he]
  exact hv

theorem central_user {T : Type} [Group T] [Finite T] {p : ℕ} [Fact p.Prime]
    (f : T →* AddMonoid.End V) (hp : IsPGroup p T) (h : ∃ g, f g ≠ 1) :
    ∃ z, (∀ a, f z * f a = f a * f z) ∧ ∃ v, f z v ≠ v := by
  let d := f.toHomUnits
  have hd := hp.of_surjective d.rangeRestrict d.rangeRestrict_surjective
  have : Finite d.range := Finite.of_surjective _ d.rangeRestrict_surjective
  obtain ⟨b,hb⟩ := h
  have : Nontrivial d.range := ⟨d.rangeRestrict b,1,fun he => hb
    (congrArg (fun z : d.range => z.val.val) he)⟩
  have := hd.center_nontrivial
  obtain ⟨t,ht⟩ := exists_ne (1 : Subgroup.center d.range)
  obtain ⟨z,hz⟩ := d.rangeRestrict_surjective t.val
  refine ⟨z,fun g => ?_,?_⟩
  · have he := (Subgroup.mem_center_iff.mp t.property (d.rangeRestrict g)).symm
    rw [← hz] at he
    exact congrArg (fun x : d.range => x.val.val) he
  by_contra! he
  apply ht
  apply Subtype.ext
  rw [← hz]
  apply Subtype.ext
  apply Units.ext
  exact AddMonoidHom.ext he

variable [Finite I] [Finite V] [Nontrivial V] [∀ i, Finite (α i)]
  [∀ i, Fact (pr i).Prime]

theorem select_active
    (hi : Function.Injective pr) (hp : ∀ i, IsPGroup (pr i) (α i))
    (h : jointlySimple (act A)) (ha : ∀ i, users A i)
    (hc : Pairwise fun i j => ∀ a b, Commute (A i a) (A j b)) :
    selection (onAdd (act A)) := by
  choose z hz hn using fun i => central_user (A i) (hp i) (ha i)
  refine component_selection h (fun _ _ hij a b => (hc hij a b).eq) z ?_ ?_ hn
  · intro i j a
    by_cases he : i = j
    · subst j; exact hz i a
    exact (hc he _ _).eq
  intro i j he
  by_contra hij
  let d (k : I) := (A k).toHomUnits
  have hd (k) : IsPGroup (pr k) (d k).range :=
    (hp k).of_surjective _ (d k).rangeRestrict_surjective
  have h₀ : d i (z i) = 1 :=
    Subgroup.disjoint_def.mp (IsPGroup.disjoint_of_ne _ _ (hi.ne hij) _ _ (hd i) (hd j))
      ⟨_,rfl⟩ ⟨z j,Units.ext he.symm⟩
  obtain ⟨v,hv⟩ := hn i
  exact hv (DFunLike.congr_fun (congrArg Units.val h₀) v)

theorem select_simple
    (hi : Function.Injective pr) (hp : ∀ i, IsPGroup (pr i) (α i))
    (h : jointlySimple (act A))
    (hc : Pairwise fun i j => ∀ a b, Commute (A i a) (A j b)) :
    selection (onAdd (act A)) := by
  apply drop_trivial
  have : ∀ i : {j // users A j}, Fact ((pr ∘ Subtype.val) i).Prime := fun i =>
    (inferInstance : Fact (pr i.val).Prime)
  exact select_active (hi.comp Subtype.val_injective) (fun i => hp i.val)
    (drop_simple h) (fun i => i.property) (fun _ _ he => hc (Subtype.val_injective.ne he))

end OddCenters

/- ## Acting on the simple summands of the product representation -/

section MaschkeStep

variable {I : Type} [Finite I] [DecidableEq I] (r : ℕ) (α : I → Type)
  [∀ i, Group (α i)]

abbrev operators := MonoidAlgebra (ZMod r) ((i : I) → α i)

noncomputable def entry (i : I) : α i →* operators r α :=
  (MonoidAlgebra.of _ _).comp (MonoidHom.mulSingle α i)

variable (V : Type) [AddCommGroup V] [Module (operators r α) V]

noncomputable def applied (i : I) : α i →* AddMonoid.End V :=
  (Module.toAddMonoidEnd (operators r α) V).toMonoidHom.comp (entry r α i)

omit [Finite I] in
theorem entry_comm : Pairwise fun i j => ∀ a b,
    Commute (applied r α V i a) (applied r α V j b) := by
  intro i j hij a b
  exact ((Pi.mulSingle_commute hij a b).map (MonoidAlgebra.of (ZMod r) _)).map
    (Module.toAddMonoidEnd (operators r α) V).toMonoidHom

omit [Finite I] [DecidableEq I] in
theorem base_scalar (U : AddSubgroup V) {v : V} (hv : v ∈ U) (a : ZMod r) :
    algebraMap (ZMod r) (operators r α) a • v ∈ U := by
  let := Module.compHom V (algebraMap (ZMod r) (operators r α))
  exact ((AddSubgroup.toZModSubmodule r) U).smul_mem a hv

theorem submodule_closed (U : AddSubgroup V)
    (hu : ∀ i a, ∀ v ∈ U, entry r α i a • v ∈ U) (s : operators r α) (v : V) (hv : v ∈ U) :
    s • v ∈ U := by
  induction s using MonoidAlgebra.induction_on with
  | of g =>
    let T : Submonoid ((i : I) → α i) := {
      carrier := {a | ∀ y ∈ U, MonoidAlgebra.of (ZMod r) _ a • y ∈ U}
      one_mem' := by intro y hy; rwa [map_one,one_smul]
      mul_mem' := by
        intro a b ha hb y hy
        rw [map_mul,mul_smul]
        exact ha _ (hb y hy) }
    have hg : g ∈ T := Submonoid.pi_mem_of_mulSingle_mem g (fun i => hu i _)
    exact hg v hv
  | add s t hs ht => rw [add_smul]; exact U.add_mem hs ht
  | smul a t ht =>
    rw [Algebra.smul_def,mul_smul]
    exact base_scalar r α V U ht a

theorem simple_product [IsSimpleModule (operators r α) V] :
    jointlySimple (act (applied r α V)) := by
  intro U hu
  let S : Submodule (operators r α) V := {
    U with smul_mem' := fun s v => submodule_closed r α V U hu s v }
  rcases eq_bot_or_eq_top S with h|h
  · exact Or.inl (congrArg Submodule.toAddSubgroup h)
  exact Or.inr (congrArg Submodule.toAddSubgroup h)

variable {pr : I → ℕ} [∀ i, Fact (pr i).Prime] [∀ i, Finite (α i)] [Finite V]

theorem module_selection [IsSemisimpleModule (operators r α) V]
    (hi : Function.Injective pr) (hp : ∀ i, IsPGroup (pr i) (α i)) :
    selection (onAdd (act (applied r α V))) := by
  classical
  intro u t
  obtain ⟨n,S,E,hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (operators r α) V
  let e : V ≃ₗ[operators r α] (j : Fin n) → S j := E.trans DFinsupp.linearEquivFunOnFintype
  have step (j : Fin n) : selection (onAdd (act (applied r α (S j)))) := by
    have := hS j
    have := IsSimpleModule.nontrivial (operators r α) (S j)
    exact select_simple hi hp (simple_product r α (S j)) (entry_comm r α (S j))
  choose y hy using fun j => step j (fun i => e (u i) j) (fun i => e (t i) j)
  refine ⟨e.symm y,fun i a ha => ?_⟩
  change entry r α i a • (e.symm y + t i) = e.symm y + t i at ha
  have h := congrArg e ha
  rw [map_smul,map_add,e.apply_symm_apply] at h
  change entry r α i a • u i = u i
  apply e.injective
  rw [map_smul]
  exact funext fun j => hy j i a (congrFun h j)

end MaschkeStep

/- ## Arbitrary translated stabilizers for commuting prime-power groups -/

section LinearTarget

variable {V I : Type} [AddCommGroup V] [Finite I] {α : I → Type}
  [∀ i, Group (α i)] [∀ i, Finite (α i)] {r : ℕ} [Fact r.Prime]
  {pr : I → ℕ} [∀ i, Fact (pr i).Prime]

theorem invertible_order (hp : ∀ i, IsPGroup (pr i) (α i)) (hn : ∀ i, pr i ≠ r) :
    NeZero (Nat.card ((i : I) → α i) : ZMod r) := by
  classical
  let := Fintype.ofFinite I
  constructor
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.card_pi]
  apply (Fact.out : r.Prime).coprime_iff_not_dvd.mp
  apply Nat.Coprime.prod_right
  intro i _
  obtain ⟨n,he⟩ := (hp i).exists_card_eq
  rw [he]
  exact ((Nat.coprime_primes Fact.out Fact.out).mpr (Ne.symm (hn i))).pow_right _

variable [Module (ZMod r) V] [Finite V]

theorem linear_selection (A : (i : I) → α i →* (V ≃ₗ[ZMod r] V))
    (hi : Function.Injective pr) (hp : ∀ i, IsPGroup (pr i) (α i))
    (hn : ∀ i, pr i ≠ r) (hc : Pairwise fun i j => ∀ a b, Commute (A i a) (A j b))
    (u t : I → V) :
    ∃ x : V, ∀ i a, A i a (x + t i) = x + t i → A i a (u i) = u i := by
  classical
  let := Fintype.ofFinite I
  let F := MonoidHom.noncommPiCoprod A hc
  let ρ : Representation (ZMod r) ((i : I) → α i) V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp F
  let e := ρ.asModuleEquiv.symm
  have he (i : I) (a : α i) (v : V) :
      e (A i a v) = applied r α ρ.asModule i a (e v) := by
    have he' : F (Pi.mulSingle i a) = A i a :=
      MonoidHom.noncommPiCoprod_mulSingle A i a
    rw [← he']
    exact ρ.asModuleEquiv_symm_map_rho (Pi.mulSingle i a) v
  have := invertible_order hp hn
  have : Finite ρ.asModule := Finite.of_equiv V e.toEquiv
  obtain ⟨y,hy⟩ := module_selection r α ρ.asModule hi hp (e ∘ u) (e ∘ t)
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨x,fun i a hx => ?_⟩
  apply e.injective
  rw [he]
  apply hy i a
  have h := congrArg e hx
  rw [he,map_add] at h
  exact h

end LinearTarget

end SylowLinear

#print axioms SylowLinear.thin_mono
#print axioms SylowLinear.avoid_thin
#print axioms SylowLinear.few_incidents
#print axioms SylowLinear.nonzero_count
#print axioms SylowLinear.many_relations
#print axioms SylowLinear.shift_row
#print axioms SylowLinear.one_relation
#print axioms SylowLinear.singular_thin
#print axioms SylowLinear.selection_of_few
#print axioms SylowLinear.enlarge
#print axioms SylowLinear.put_inside
#print axioms SylowLinear.independent_covers
#print axioms SylowLinear.abundant
#print axioms SylowLinear.scarce
#print axioms SylowLinear.simple_choice
#print axioms SylowLinear.copies
#print axioms SylowLinear.fix_span
#print axioms SylowLinear.fix_copies
#print axioms SylowLinear.separate_copies
#print axioms SylowLinear.fix_from_independence
#print axioms SylowLinear.lower_end
#print axioms SylowLinear.action_choice
#print axioms SylowLinear.module_action
#print axioms SylowLinear.invariant
#print axioms SylowLinear.component_selection
#print axioms SylowLinear.drop_trivial
#print axioms SylowLinear.drop_simple
#print axioms SylowLinear.central_user
#print axioms SylowLinear.select_active
#print axioms SylowLinear.select_simple
#print axioms SylowLinear.entry_comm
#print axioms SylowLinear.base_scalar
#print axioms SylowLinear.submodule_closed
#print axioms SylowLinear.simple_product
#print axioms SylowLinear.module_selection
#print axioms SylowLinear.invertible_order
#print axioms SylowLinear.linear_selection
