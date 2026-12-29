/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Conjecture 19.12

by M. Bezerra, Z. Halasi, A. Maróti, S. Sidki

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.12.
-/

@[expose] public section

namespace Kourovka.«19.12»

open Pointwise

/--
A finite group $G$ is called conjugacy-expansive if for every normal subset $N$ and conjugacy
class $C$ of $G$ the normal set $NC$ contains at least as many conjugacy classes of $G$ as $N$
does.

A subset is normal if it is closed under conjugation, so it is a union of conjugacy classes.
-/
def IsConjugacyExpansive (G : Type*) [Group G] : Prop :=
  ∀ N : Set G, (∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N) → ∀ C : ConjClasses G,
    Nat.card {D : ConjClasses G // D.carrier ⊆ N} ≤
      Nat.card {D : ConjClasses G // D.carrier ⊆ N * C.carrier}


/- A reduction for all finite groups, independent of the open statement. -/
open ConjClasses

variable {G : Type*} [Group G]

theorem mk_conjugate (g x : G) : ConjClasses.mk (g * x * g⁻¹) = ConjClasses.mk x :=
  (mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, rfl⟩)).symm

def reverseClass : ConjClasses G → ConjClasses G :=
  Quotient.lift (fun x : G => ConjClasses.mk x⁻¹) (by
    intro x y h
    change IsConj x y at h
    obtain ⟨a, rfl⟩ := isConj_iff.mp h
    rw [conj_inv, mk_conjugate])

theorem reverse_mk (x : G) : reverseClass (ConjClasses.mk x) = ConjClasses.mk x⁻¹ :=
  rfl

theorem reverse_twice : Function.Involutive (reverseClass (G := G)) := by
  intro X
  obtain ⟨x,rfl⟩ := exists_rep X
  rw [reverse_mk, reverse_mk, inv_inv]

/-- Symmetric relation. Representatives of X and Y can have product in C. -/
def Edge (C X Y : ConjClasses G) : Prop :=
  ∃ x y : G, ConjClasses.mk x = X ∧ ConjClasses.mk y = Y ∧ ConjClasses.mk (x*y) = C

theorem edge_symm {C X Y : ConjClasses G} (h : Edge C X Y) : Edge C Y X := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := h
  refine ⟨y,x,rfl,rfl,?_⟩
  simpa [mul_assoc] using mk_conjugate y (x*y)

theorem edge_carrier {X Y C : ConjClasses G} (e : Edge C X Y) :
    Y.carrier ⊆ (reverseClass X).carrier * C.carrier := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := e
  intro z hz
  obtain ⟨g, rfl⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp
    (mem_carrier_iff_mk_eq.mp hz).symm)
  exact Set.mem_mul.mpr ⟨g*x⁻¹*g⁻¹, mem_carrier_iff_mk_eq.mpr (mk_conjugate g x⁻¹),
    g*(x*y)*g⁻¹, mem_carrier_iff_mk_eq.mpr (mk_conjugate g (x*y)), by
      rw [conj_mul, inv_mul_cancel_left]⟩

variable [Finite G]

/-- A permutation certificate implies the original inequality. -/
theorem expansive_of_matching
    (h : ∀ C : ConjClasses G, ∃ f : ConjClasses G → ConjClasses G,
      Function.Injective f ∧ ∀ X, Edge C X (f X)) : IsConjugacyExpansive G := by
  intro N _ C
  obtain ⟨f,hf,he⟩ := h C
  let F : {D : ConjClasses G // D.carrier ⊆ N} →
      {D : ConjClasses G // D.carrier ⊆ N * C.carrier} := fun D =>
    ⟨f (reverseClass D.val), by
      have hs := edge_carrier (he (reverseClass D.val))
      rw [reverse_twice D.val] at hs
      exact hs.trans (Set.mul_subset_mul D.property (Set.Subset.refl _))⟩
  apply Nat.card_le_card_of_injective F
  intro a b e
  exact Subtype.ext (reverse_twice.injective (hf (congrArg Subtype.val e)))

open scoped Classical in
noncomputable def nbr (C : ConjClasses G) (s : Finset (ConjClasses G)) :
    Finset (ConjClasses G) :=
  letI := Fintype.ofFinite (ConjClasses G)
  Finset.univ.filter (fun Y => ∃ X ∈ s, Edge C X Y)

theorem mem_nbr {C Y : ConjClasses G} {s : Finset (ConjClasses G)} :
    Y ∈ nbr C s ↔ ∃ X ∈ s, Edge C X Y := by
  classical
  simp [nbr]

theorem hall_of_expansive (h : IsConjugacyExpansive G)
    (C : ConjClasses G) (s : Finset (ConjClasses G)) : s.card ≤ (nbr C s).card := by
  classical
  let N := {a : G | reverseClass (ConjClasses.mk a) ∈ s}
  have hn : ∀ g x : G, x ∈ N → g*x*g⁻¹ ∈ N := by
    intro g x hx
    simpa only [N, Set.mem_ofPred_eq, mk_conjugate] using hx
  let i : ↥s → {D : ConjClasses G // D.carrier ⊆ N} := fun D =>
    ⟨reverseClass D.val, by
      intro x hx
      change reverseClass (ConjClasses.mk x) ∈ s
      rw [mem_carrier_iff_mk_eq.mp hx, reverse_twice D.val]
      exact D.property⟩
  let j : {D : ConjClasses G // D.carrier ⊆ N * C.carrier} → ↥(nbr C s) := fun D =>
    ⟨D.val, by
      obtain ⟨x,hx⟩ := exists_rep D.val
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp (D.property (mem_carrier_iff_mk_eq.mpr hx))
      refine mem_nbr.mpr ⟨reverseClass (ConjClasses.mk a), ha, a⁻¹, a*b, rfl, hx, ?_⟩
      rw [inv_mul_cancel_left]
      exact mem_carrier_iff_mk_eq.mp hb⟩
  have hi : Function.Injective i := fun _ _ e =>
    Subtype.ext (reverse_twice.injective (congrArg Subtype.val e))
  have hj : Function.Injective j := fun _ _ e =>
    Subtype.ext (congrArg (fun a : ↥(nbr C s) => a.val) e)
  have hc := (Nat.card_le_card_of_injective i hi).trans
    ((h N hn C).trans (Nat.card_le_card_of_injective j hj))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc

theorem matching_of_hall
    (h : ∀ (C : ConjClasses G) (s : Finset (ConjClasses G)), s.card ≤ (nbr C s).card) :
    ∀ C : ConjClasses G, ∃ f : ConjClasses G → ConjClasses G,
      Function.Injective f ∧ ∀ X, Edge C X (f X) := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  intro C
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective (Edge C)).mp
  intro s
  exact h C s

theorem expansive_iff_matching :
    IsConjugacyExpansive G ↔
      ∀ C : ConjClasses G, ∃ f : ConjClasses G → ConjClasses G,
        Function.Injective f ∧ ∀ X, Edge C X (f X) :=
  ⟨fun h => matching_of_hall (hall_of_expansive h), expansive_of_matching⟩

/-- It suffices to test independent sets, including the prohibition on loops. -/
theorem expansive_iff_independent :
    IsConjugacyExpansive G ↔
      ∀ (C : ConjClasses G) (s : Finset (ConjClasses G)),
        (∀ X ∈ s, ∀ Y ∈ s, ¬Edge C X Y) → s.card ≤ (nbr C s).card := by
  classical
  refine ⟨fun h C s _ => hall_of_expansive h C s, ?_⟩
  intro h
  apply expansive_of_matching
  apply matching_of_hall
  intro C s
  let t := nbr C s
  have hind : ∀ X ∈ s \ t, ∀ Y ∈ s \ t, ¬Edge C X Y := by
    intro X hX Y hY e
    exact (Finset.mem_sdiff.mp hY).2
      (mem_nbr.mpr ⟨X,(Finset.mem_sdiff.mp hX).1,e⟩)
  have sub : nbr C (s \ t) ⊆ t \ s := by
    intro Y hY
    obtain ⟨X,hX,e⟩ := mem_nbr.mp hY
    obtain ⟨hX1,hX2⟩ := Finset.mem_sdiff.mp hX
    exact Finset.mem_sdiff.mpr ⟨mem_nbr.mpr ⟨X,hX1,e⟩, fun hy =>
      hX2 (mem_nbr.mpr ⟨Y,hy,edge_symm e⟩)⟩
  have hle := (h C _ hind).trans (Finset.card_le_card sub)
  change s.card ≤ t.card
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h2
  omega

theorem expansive_commutative (A : Type*) [CommGroup A] [Finite A] :
    IsConjugacyExpansive A := by
  apply expansive_of_matching
  intro C
  obtain ⟨c,rfl⟩ := exists_rep C
  let e := ConjClasses.mkEquiv (α := A)
  refine ⟨fun X => ConjClasses.mk ((e.symm X)⁻¹*c), ?_, ?_⟩
  · intro X Y h
    exact e.symm.injective (inv_injective (mul_right_cancel (mk_injective h)))
  · intro X
    exact ⟨e.symm X,(e.symm X)⁻¹*c,e.apply_symm_apply X,rfl, by rw [mul_inv_cancel_left]⟩

#print axioms expansive_iff_matching
#print axioms expansive_iff_independent
#print axioms expansive_commutative

/-! ## Round 2. Reserved images in the independent-set criterion -/

open scoped Classical in
/-- An exceptional source set needs distinct images. For the remainder we
    exclude only those images when counting neighbors of independent sets. -/
theorem expansive_of_reservations
    (h : ∀ C : ConjClasses G, ∃ (B P : Finset (ConjClasses G)) (f : ConjClasses G → ConjClasses G),
      Set.InjOn f ↑B ∧ (∀ X ∈ B, f X ∈ P ∧ Edge C X (f X)) ∧
      ∀ J : Finset (ConjClasses G), Disjoint J B →
        (∀ X ∈ J, ∀ Y ∈ J, ¬Edge C X Y) → J.card ≤ (nbr C J \ P).card) :
    IsConjugacyExpansive G := by
  classical
  apply expansive_iff_independent.mpr
  intro C I hind
  obtain ⟨B, P, f, hinj, hed, hrest⟩ := h C
  have hd : Disjoint (I \ B) B :=
    Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  have hmain := hrest (I \ B) hd (fun X hx Y hy =>
    hind X (Finset.mem_sdiff.mp hx).1 Y (Finset.mem_sdiff.mp hy).1)
  have hsub : nbr C (I \ B) ⊆ nbr C I := by
    intro Y hy
    obtain ⟨X, hx, hxy⟩ := mem_nbr.mp hy
    exact mem_nbr.mpr ⟨X, (Finset.mem_sdiff.mp hx).1, hxy⟩
  have ha := hmain.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff_left P hsub))
  have hb : (I ∩ B).card ≤ (nbr C I ∩ P).card := by
    apply Finset.card_le_card_of_injOn f
    · intro X hx
      obtain ⟨hi, hb⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr
        ⟨mem_nbr.mpr ⟨X, hi, (hed X hb).2⟩, (hed X hb).1⟩
    · intro X hx Y hy e
      exact hinj (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 e
  have hi := Finset.card_sdiff_add_card_inter I B
  have hn := Finset.card_sdiff_add_card_inter (nbr C I) P
  omega

#print axioms expansive_of_reservations

/-! ## Fractional transport on the ordinary product relation -/

omit [Finite G] in
/-- No denominator restriction is needed when transporting unit mass on
    the classes. Column bounds suffice, and the normal set is arbitrary. -/
theorem expansive_of_fractional [Fintype (ConjClasses G)]
    (h : ∀ C : ConjClasses G, ∃ w : ConjClasses G → ConjClasses G → ℚ,
      (∀ X Y, 0 ≤ w X Y) ∧ (∀ X, ∑ Y, w X Y = 1) ∧
      (∀ Y, ∑ X, w X Y ≤ 1) ∧
      (∀ X Y, w X Y ≠ 0 → Y.carrier ⊆ X.carrier * C.carrier)) :
    IsConjugacyExpansive G := by
  classical
  intro N _ C
  obtain ⟨w, hp, hr, hc, hs⟩ := h C
  let A := Finset.univ.filter (fun X : ConjClasses G => X.carrier ⊆ N)
  let B := Finset.univ.filter (fun Y : ConjClasses G => Y.carrier ⊆ N * C.carrier)
  have rows : ∀ X ∈ A, ∑ Y ∈ B, w X Y = 1 := by
    intro X hX
    rw [← hr X]
    apply Finset.sum_subset (Finset.subset_univ B)
    intro Y _ hy
    by_contra hne
    apply hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hs X Y hne).trans (Set.mul_subset_mul (Finset.mem_filter.mp hX).2 (Set.Subset.refl _))⟩
  have cols : ∀ Y ∈ B, ∑ X ∈ A, w X Y ≤ 1 := by
    intro Y _
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun X _ _ => hp X Y)).trans (hc Y)
  have hw : (A.card : ℚ) ≤ (B.card : ℚ) := by
    calc
      (A.card : ℚ) = ∑ _X ∈ A, (1 : ℚ) := by simp
      _ = ∑ X ∈ A, ∑ Y ∈ B, w X Y := Finset.sum_congr rfl fun X hX => (rows X hX).symm
      _ = ∑ Y ∈ B, ∑ X ∈ A, w X Y := Finset.sum_comm
      _ ≤ ∑ _Y ∈ B, (1 : ℚ) := Finset.sum_le_sum cols
      _ = (B.card : ℚ) := by simp
  have hn : A.card ≤ B.card := by exact_mod_cast hw
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, A, B] using hn

#print axioms expansive_of_fractional

end Kourovka.«19.12»
