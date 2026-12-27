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
# Partial results on Kourovka Problem 20.12

The question is due to G. M. Bergman. This file proves arity descent, a finite
expansion obstruction, the Følner and weakly diffuse cases, an abelian coset
criterion for a leading factor, a directional refinement of binary uniqueness,
and a matching criterion for the middle factor of a triple.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.12.
-/

@[expose] public section

namespace Kourovka.«20.12»

/--
A group $G$ has the unique $n$-fold product property (u.-$n$-p.) if for every $n$-tuple of
finite nonempty subsets $A_{1},\dots,A_{n}\subseteq G$ there exists $g\in G$ which can be
written in one and only one way as $g=a_{1}\cdots a_{n}$ with $a_{i}\in A_{i}$.
-/
def HasUniqueNProd (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ A : Fin n → Finset G, (∀ i, (A i).Nonempty) →
    ∃ g : G, ∃! a : Fin n → G, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod = g

open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {n : ℕ}

/-- The ordinary binary property in Mathlib is equivalent to the problem's arity two. -/
theorem two_iff : HasUniqueNProd 2 G ↔ UniqueProds G := by
  constructor
  · intro h
    constructor
    intro A B hA hB
    let V : Fin 2 → Finset G := Fin.cons A (fun _ => B)
    obtain ⟨g, a, ⟨ha, he⟩, hu⟩ := h V (by
      intro i
      cases i using Fin.cases with
      | zero => exact hA
      | succ i => exact hB)
    refine ⟨a 0, ha 0, a 1, ha 1, ?_⟩
    intro x y hx hy hxy
    let b : Fin 2 → G := Fin.cons x (fun _ => y)
    have hb : ∀ i, b i ∈ V i := by
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact hy
    have hb' : b = a := hu b ⟨hb, by
      rw [← he]
      simpa [List.ofFn_succ, b] using hxy⟩
    exact ⟨congrFun hb' 0, congrFun hb' 1⟩
  · intro h A hA
    obtain ⟨x, hx, y, hy, hu⟩ := h.uniqueMul_of_nonempty (hA 0) (hA 1)
    let a : Fin 2 → G := Fin.cons x (fun _ => y)
    refine ⟨x * y, a, ⟨?_, by simp [a, List.ofFn_succ]⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hy
    · rintro b ⟨hb, he⟩
      have hu' := hu (hb 0) (hb 1) (by simpa [List.ofFn_succ] using he)
      funext i
      cases i using Fin.cases with
      | zero => exact hu'.1
      | succ i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hu'.2

/-- Removing one leading singleton factor. -/
theorem down_one (h : HasUniqueNProd (n + 1) G) : HasUniqueNProd n G := by
  intro A hA
  let V : Fin (n + 1) → Finset G := Fin.cons {1} A
  obtain ⟨g, a, ⟨ha, he⟩, hu⟩ := h V (by
    intro i
    cases i using Fin.cases with
    | zero => exact singleton_nonempty _
    | succ j => exact hA j)
  have h0 : a 0 = 1 := mem_singleton.mp (ha 0)
  rw [List.ofFn_succ, List.prod_cons, h0, one_mul] at he
  refine ⟨g, fun j => a j.succ, ⟨fun j => ha j.succ, he⟩, ?_⟩
  rintro b ⟨hb, he'⟩
  have hba : Fin.cons (α := fun _ => G) 1 b = a := by
    apply hu
    refine ⟨?_, by simpa [List.ofFn_succ] using he'⟩
    intro i
    cases i using Fin.cases with
    | zero => exact mem_singleton_self _
    | succ j => exact hb j
  funext j
  exact congrFun hba j.succ

/-- The forward implication, for every smaller arity. -/
theorem down {m : ℕ} (hmn : m ≤ n) (h : HasUniqueNProd n G) : HasUniqueNProd m G := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (down_one h)

def pre (a : Fin n → G) (k : ℕ) : G := ((List.ofFn a).take k).prod
def post (a : Fin n → G) (k : ℕ) : G := ((List.ofFn a).drop k).prod

theorem split_prod (a : Fin n → G) (k : ℕ) :
    pre a k * post a k = (List.ofFn a).prod := by
  rw [pre, post, ← List.prod_append, List.take_append_drop]

theorem pre_next (a : Fin n → G) (i : Fin n) :
    pre a (i.val + 1) = pre a i.val * a i := by
  have h : i.val < (List.ofFn a).length := by simp
  rw [pre, pre, List.take_succ_eq_append_getElem h, List.prod_append,
    List.prod_singleton, List.getElem_ofFn]

/-- A collision of distinct tuples must be visible at some proper cut. -/
theorem split_collision {a b : Fin n → G} (hab : a ≠ b)
    (he : (List.ofFn a).prod = (List.ofFn b).prod) :
    ∃ i : Fin (n - 1), pre a (i.val + 1) ≠ pre b (i.val + 1) := by
  by_contra h
  push Not at h
  have hall : ∀ k ≤ n, pre a k = pre b k := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [pre, hk0]
    by_cases hkn : k = n
    · subst k
      simpa [pre, List.take_of_length_le] using he
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact h ⟨l, by omega⟩
  apply hab
  funext i
  have hh := hall (i.val + 1) i.isLt
  rw [pre_next, pre_next, hall i.val i.isLt.le] at hh
  exact mul_left_cancel hh

def splice (a b : Fin n → G) (k : ℕ) : Fin n → G :=
  fun i => if i.val < k then a i else b i

theorem splice_prod (a b : Fin n → G) {k : ℕ} (hk : k ≤ n) :
    (List.ofFn (splice a b k)).prod = pre a k * post b k := by
  have hlen : ((List.ofFn a).take k).length = k := by
    simp [Nat.min_eq_left hk]
  rw [pre, post, ← List.prod_append]
  congr 1
  apply List.ext_getElem
  · rw [List.length_append, hlen, List.length_drop, List.length_ofFn, List.length_ofFn]
    omega
  · intro j hj hj'
    rw [List.getElem_ofFn]
    by_cases h : j < k
    · rw [List.getElem_append_left (by rwa [hlen]), List.getElem_take, List.getElem_ofFn]
      simp [splice, h]
    · rw [List.getElem_append_right (by rw [hlen]; omega), List.getElem_drop, List.getElem_ofFn]
      simp only [splice, ite_eq_right h]
      congr 1
      apply Fin.ext
      simp only [hlen]
      omega

omit [Group G] in
theorem splice_valid {A : Fin n → Finset G} {a b : Fin n → G}
    (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∈ A i) (k : ℕ) :
    ∀ i, splice a b k i ∈ A i := by
  intro i
  unfold splice
  split
  · exact ha i
  · exact hb i


section Packing

variable [DecidableEq G]

def values (A : Fin n → Finset G) : Finset G :=
  (Fintype.piFinset A).image (fun a => (List.ofFn a).prod)

theorem mem_values {A : Fin n → Finset G} {d : G} :
    d ∈ values A ↔ ∃ a, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod = d := by
  simp only [values, mem_image, Fintype.mem_piFinset]

/-- Proper prefix products for the cut immediately after coordinate i. -/
def prefixes (A : Fin n → Finset G) (i : Fin (n - 1)) : Finset G :=
  (Fintype.piFinset A).image (fun a => pre a (i.val + 1))

/-- At each proper cut, record the possible values left after cancelling the prefix. -/
def slots (A : Fin n → Finset G) (T : Finset G) : Finset (Fin (n - 1) × G) :=
  univ.biUnion fun i => ((prefixes A i)⁻¹ * T).image (Prod.mk i)

theorem mem_slots {A : Fin n → Finset G} {T : Finset G} {i : Fin (n - 1)} {x : G} :
    (i, x) ∈ slots A T ↔
      ∃ a, (∀ j, a j ∈ A j) ∧ ∃ t ∈ T, (pre a (i.val + 1))⁻¹ * t = x := by
  constructor
  · intro h
    obtain ⟨k, _, hx⟩ := mem_biUnion.mp h
    obtain ⟨y, hy, hky⟩ := mem_image.mp hx
    cases hky
    obtain ⟨p, hp, t, ht, rfl⟩ := mem_mul.mp hy
    obtain ⟨p', hp', rfl⟩ := mem_inv.mp hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp'
    exact ⟨a, Fintype.mem_piFinset.mp ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    apply mem_biUnion.mpr
    refine ⟨i, mem_univ i, mem_image.mpr ⟨_, ?_, rfl⟩⟩
    exact mul_mem_mul (inv_mem_inv (mem_image.mpr ⟨a, Fintype.mem_piFinset.mpr ha, rfl⟩)) ht

theorem slots_mono (A : Fin n → Finset G) {U T : Finset G} (h : U ⊆ T) :
    slots A U ⊆ slots A T := by
  rintro ⟨i, x⟩ hx
  obtain ⟨a, ha, t, ht, he⟩ := mem_slots.mp hx
  exact mem_slots.mpr ⟨a, ha, t, h ht, he⟩

/-- A private translate of the full product supplies private intermediate
points at all cuts, for every representation of its distinguished product. -/
theorem private_slot {A : Fin n → Finset G} {T : Finset G} {d g : G}
    (hg : g ∈ T) (hu : UniqueMul (values A)⁻¹ T d⁻¹ g)
    {a : Fin n → G} (ha : ∀ j, a j ∈ A j) (hd : (List.ofFn a).prod = d)
    (i : Fin (n - 1)) :
    (i, (pre a (i.val + 1))⁻¹ * g) ∈ slots A T \ slots A (T.erase g) := by
  refine mem_sdiff.mpr ⟨mem_slots.mpr ⟨a, ha, g, hg, rfl⟩, ?_⟩
  intro h
  obtain ⟨b, hb, t, ht, he⟩ := mem_slots.mp h
  obtain ⟨hne, ht'⟩ := mem_erase.mp ht
  let k := i.val + 1
  have hk : k ≤ n := by unfold k; omega
  have hm : pre b k * post a k ∈ values A :=
    mem_values.mpr ⟨splice b a k, splice_valid hb ha k, splice_prod b a hk⟩
  apply hne
  apply (hu (inv_mem_inv hm) ht' ?_).2
  calc
    (pre b k * post a k)⁻¹ * t = (post a k)⁻¹ * ((pre b k)⁻¹ * t) := by
      rw [mul_inv_rev, mul_assoc]
    _ = (post a k)⁻¹ * ((pre a k)⁻¹ * g) := congrArg ((post a k)⁻¹ * ·) he
    _ = d⁻¹ * g := by rw [← mul_assoc, ← mul_inv_rev, split_prod, hd]

/-- Removing g frees at least n slots when d has two distinct representations. -/
theorem many_private_slots {A : Fin n → Finset G} {T : Finset G} {d g : G}
    (hg : g ∈ T) (hu : UniqueMul (values A)⁻¹ T d⁻¹ g)
    {a b : Fin n → G} (ha : ∀ j, a j ∈ A j) (hb : ∀ j, b j ∈ A j)
    (hda : (List.ofFn a).prod = d) (hdb : (List.ofFn b).prod = d) (hab : a ≠ b) :
    n ≤ #(slots A T \ slots A (T.erase g)) := by
  let f : Fin (n - 1) → Fin (n - 1) × G := fun i => (i, (pre a (i.val + 1))⁻¹ * g)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hsub : univ.image f ⊆ slots A T \ slots A (T.erase g) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact private_slot hg hu ha hda i
  obtain ⟨i, hi⟩ := split_collision hab (hda.trans hdb.symm)
  have hss : univ.image f ⊂ slots A T \ slots A (T.erase g) := by
    apply (ssubset_iff_of_subset hsub).mpr
    refine ⟨_, private_slot hg hu hb hdb i, ?_⟩
    intro h
    obtain ⟨j, _, he⟩ := mem_image.mp h
    have hji : j = i := congrArg Prod.fst he
    subst j
    apply hi
    exact inv_injective (mul_right_cancel (congrArg Prod.snd he))
  have hc := card_lt_card hss
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at hc
  omega

/-- It suffices to test binary uniqueness with the left set fixed to D⁻¹
and right sets ranging over the nonempty subsets of T. -/
def Peels (D T : Finset G) : Prop :=
  ∀ U ⊆ T, U.Nonempty → ∃ x ∈ D⁻¹, ∃ g ∈ U, UniqueMul D⁻¹ U x g

theorem packing {A : Fin n → Finset G} {T : Finset G}
    (hbad : ¬ ∃ d, ∃! a, (∀ j, a j ∈ A j) ∧ (List.ofFn a).prod = d)
    (hp : Peels (values A) T) :
    n * #T ≤ #(slots A T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    obtain ⟨x, hx, g, hg, hu⟩ := hp T (Subset.refl _) hT
    obtain ⟨d, hd, rfl⟩ := mem_inv.mp hx
    obtain ⟨a, ha, hda⟩ := mem_values.mp hd
    have hsecond : ∃ b, (∀ j, b j ∈ A j) ∧ (List.ofFn b).prod = d ∧ a ≠ b := by
      by_contra h
      apply hbad
      refine ⟨d, a, ⟨ha, hda⟩, ?_⟩
      rintro b ⟨hb, hdb⟩
      by_contra hne
      exact h ⟨b, hb, hdb, Ne.symm hne⟩
    obtain ⟨b, hb, hdb, hab⟩ := hsecond
    have hc := many_private_slots hg hu ha hb hda hdb hab
    have ht : T.erase g ⊆ T := erase_subset _ _
    have hi := ih _ (erase_ssubset hg) (fun U hU => hp U (hU.trans ht))
    rw [← card_erase_add_one hg, Nat.mul_add, Nat.mul_one,
      ← card_sdiff_add_card_eq_card (slots_mono A ht)]
    omega

/-- The exact sum of the cardinalities of the individual prefix layers. -/
theorem slots_card (A : Fin n → Finset G) (T : Finset G) :
    #(slots A T) = ∑ i, #((prefixes A i)⁻¹ * T) := by
  unfold slots
  rw [card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, hy⟩ := mem_image.mp hz'
    exact hij (congrArg Prod.fst hy.symm)

theorem expansion (h2 : HasUniqueNProd 2 G) {A : Fin n → Finset G}
    (hA : ∀ i, (A i).Nonempty)
    (hbad : ¬ ∃ d, ∃! a, (∀ j, a j ∈ A j) ∧ (List.ofFn a).prod = d)
    (T : Finset G) :
    n * #T ≤ ∑ i, #((prefixes A i)⁻¹ * T) := by
  rw [← slots_card]
  apply packing hbad
  intro U _ hU
  have hD : (values A).Nonempty :=
    (Fintype.piFinset_nonempty.mpr hA).image _
  exact (two_iff.mp h2).uniqueMul_of_nonempty hD.inv hU

/-- Finite-set form of the left Følner condition, with integer arithmetic. -/
def LeftFoelner (H : Type*) [Group H] [DecidableEq H] : Prop :=
  ∀ (K : Finset H) (r : ℕ), ∃ T : Finset H, T.Nonempty ∧ r * #(K * T) < (r + 1) * #T

def steps (A : Fin n → Finset G) : Finset G :=
  univ.biUnion fun i => (prefixes A i)⁻¹

theorem slots_card_le (A : Fin n → Finset G) (T : Finset G) :
    #(slots A T) ≤ (n - 1) * #(steps A * T) := by
  have h : slots A T ⊆ (univ : Finset (Fin (n - 1))) ×ˢ (steps A * T) := by
    rintro ⟨i, x⟩ hx
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_slots.mp hx
    refine mem_product.mpr ⟨mem_univ _, mul_mem_mul ?_ ht⟩
    refine mem_biUnion.mpr ⟨i, mem_univ _, inv_mem_inv ?_⟩
    exact mem_image.mpr ⟨a, Fintype.mem_piFinset.mpr ha, rfl⟩
  simpa only [card_product, card_univ, Fintype.card_fin] using card_le_card h

/-- The original equivalence for every group satisfying the left Følner condition. -/
theorem foelner_iff (hF : LeftFoelner G) (hn : 2 ≤ n) :
    HasUniqueNProd n G ↔ HasUniqueNProd 2 G := by
  refine ⟨down hn, ?_⟩
  intro h2 A hA
  by_contra hbad
  obtain ⟨T, _, hT⟩ := hF (steps A) (n - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hT
  have h := expansion h2 hA hbad T
  rw [← slots_card] at h
  exact (Nat.not_le_of_lt hT) (h.trans (slots_card_le A T))

end Packing

/-- Bowditch's one-extreme-point condition. -/
def WeakDiffuse (H : Type*) [Group H] : Prop :=
  ∀ S : Finset H, S.Nonempty → ∃ g ∈ S, ∀ x : H, x * g ∈ S → x⁻¹ * g ∈ S → x = 1

/-- Cross two tuples at a proper cut to exclude collisions at an extreme point. -/
theorem diffuse_all (h : WeakDiffuse G) (m : ℕ) : HasUniqueNProd m G := by
  classical
  intro A hA
  have hv : (values A).Nonempty := (Fintype.piFinset_nonempty.mpr hA).image _
  obtain ⟨d, hd, hex⟩ := h _ hv
  obtain ⟨a, ha, hda⟩ := mem_values.mp hd
  refine ⟨d, a, ⟨ha, hda⟩, ?_⟩
  rintro b ⟨hb, hdb⟩
  by_contra hne
  obtain ⟨i, hi⟩ := split_collision hne (hdb.trans hda.symm)
  let k := i.val + 1
  have hk : k ≤ m := by unfold k; omega
  have hm : ∀ (u v : Fin m → G), (∀ j, u j ∈ A j) → (∀ j, v j ∈ A j) →
      (List.ofFn v).prod = d → pre u k * (pre v k)⁻¹ * d ∈ values A := by
    intro u v hu hv' hdv
    rw [← hdv, ← split_prod v k, mul_assoc, inv_mul_cancel_left]
    exact mem_values.mpr ⟨splice u v k, splice_valid hu hv' k, splice_prod u v hk⟩
  have he := hex _ (hm b a hb ha hda) (by
    rw [mul_inv_rev, inv_inv]
    exact hm a b ha hb hdb)
  exact hi (mul_inv_eq_one.mp he)

section Outer

variable [DecidableEq G]

/-- Products r of the remaining factors reachable from g by k leading factors. -/
def reach (S R : Finset G) (k : ℕ) (g : G) : Finset G :=
  R.filter fun r => g * r⁻¹ ∈ S ^ k

theorem mem_reach {S R : Finset G} {k : ℕ} {g r : G} :
    r ∈ reach S R k g ↔ r ∈ R ∧ ∃ x ∈ S ^ k, x * r = g := by
  rw [reach, mem_filter]
  constructor
  · rintro ⟨hr, hx⟩
    exact ⟨hr, _, hx, inv_mul_cancel_right g r⟩
  · rintro ⟨hr, x, hx, rfl⟩
    exact ⟨hr, by simpa only [mul_inv_cancel_right] using hx⟩

theorem reach_down {S R : Finset G} {k : ℕ} {g a : G} (ha : a ∈ S) :
    reach S R k (a⁻¹ * g) ⊆ reach S R (k + 1) g := by
  intro r hr
  obtain ⟨hrR, x, hx, he⟩ := mem_reach.mp hr
  rw [mem_reach, pow_succ']
  exact ⟨hrR, _, mul_mem_mul ha hx, by rw [mul_assoc, he, mul_inv_cancel_left]⟩

theorem reach_child {S R : Finset G} {k : ℕ} {g : G}
    (hn : (reach S R (k + 1) g).Nonempty) :
    ∃ a ∈ S, (reach S R k (a⁻¹ * g)).Nonempty := by
  obtain ⟨r, hr⟩ := hn
  obtain ⟨hrR, x, hx, he⟩ := mem_reach.mp hr
  rw [pow_succ'] at hx
  obtain ⟨a, ha, y, hy, rfl⟩ := mem_mul.mp hx
  exact ⟨a, ha, r, mem_reach.mpr ⟨hrR, y, hy, by rw [← he, mul_assoc, inv_mul_cancel_left]⟩⟩

theorem comm_pow_mem {S : Finset G} (hc : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    {k : ℕ} {x a : G} (ha : a ∈ S) (hx : x ∈ S ^ k) : a * x = x * a := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Finset.mem_one] at hx
    simp [hx]
  | succ k ih =>
    rw [pow_succ] at hx
    obtain ⟨y, hy, b, hb, rfl⟩ := mem_mul.mp hx
    rw [← mul_assoc, ih hy, mul_assoc, hc a ha b hb, mul_assoc]

/-- An output for which all reachable suffixes lie in U has a growing
number of such suffixes, if no pair using U is unique in S times R. -/
theorem reach_growth (h2 : HasUniqueNProd 2 G)
    {S R : Finset G} {U : G → Prop} (hc : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (hbad : ∀ a ∈ S, ∀ r ∈ R, U r → ¬ UniqueMul S R a r)
    {k : ℕ} {g : G} (hn : (reach S R k g).Nonempty)
    (hu : ∀ r ∈ reach S R k g, U r) : k < #(reach S R k g) := by
  induction k generalizing g with
  | zero => exact card_pos.mpr hn
  | succ k ih =>
    by_contra! hsmall
    let F := reach S R (k + 1) g
    let L := S.filter fun a => (reach S R k (a⁻¹ * g)).Nonempty
    have hL : L.Nonempty := by
      obtain ⟨a, ha, hh⟩ := reach_child hn
      exact ⟨a, mem_filter.mpr ⟨ha, hh⟩⟩
    obtain ⟨a, ha, r, hr, huniq⟩ := (two_iff.mp h2).uniqueMul_of_nonempty hL hn
    obtain ⟨haS, hch⟩ := mem_filter.mp ha
    have hsub : reach S R k (a⁻¹ * g) ⊆ F := reach_down haS
    have hcard := ih hch (fun t ht => hu t (hsub ht))
    have hEq : reach S R k (a⁻¹ * g) = F :=
      eq_of_subset_of_card_le hsub (Nat.le_trans hsmall hcard)
    have hr' : r ∈ reach S R k (a⁻¹ * g) := hEq.symm ▸ (show r ∈ F from hr)
    obtain ⟨hrR, x, hx, he⟩ := mem_reach.mp hr'
    apply hbad a haS r hrR (hu r hr)
    intro b t hb ht hbt
    have hnew : t ∈ reach S R k (b⁻¹ * g) := by
      apply mem_reach.mpr
      refine ⟨ht, x, hx, ?_⟩
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, comm_pow_mem hc hb hx, mul_assoc, hbt,
        ← mul_assoc, ← comm_pow_mem hc haS hx, mul_assoc, he, mul_inv_cancel_left]
    exact huniq (mem_filter.mpr ⟨hb, t, hnew⟩) (reach_down hb hnew) hbt

/-- Expand the first coordinate on the left, keeping the tail unchanged. -/
def expand (x : G) (a : Fin (n + 1) → G) : Fin (n + 1) → G :=
  Fin.cons (x * a 0) (fun i => a i.succ)

omit [DecidableEq G] in
theorem expand_prod (x : G) (a : Fin (n + 1) → G) :
    (List.ofFn (expand x a)).prod = x * (List.ofFn a).prod := by
  simp [expand, List.ofFn_succ, mul_assoc]

omit [DecidableEq G] in
theorem expand_inj (x : G) : Function.Injective (expand (n := n) x) := by
  intro a b h
  funext i
  cases i using Fin.cases with
  | zero => exact mul_left_cancel (show x * a 0 = x * b 0 from congrFun h 0)
  | succ j => exact congrFun h j.succ

/-- Binary padding at the front of a shorter tuple forces every contributing
suffix product at a suitable output to have a unique representation. -/
theorem pad_front (h : HasUniqueNProd (n + 1) G)
    {V : Fin (n + 1) → Finset G} (hV : ∀ i, (V i).Nonempty)
    {S : Finset G} {k : ℕ} (hS : (S ^ k).Nonempty) :
    ∃ g, (reach S (values V) k g).Nonempty ∧
      ∀ r ∈ reach S (values V) k g, ∃! a, (∀ j, a j ∈ V j) ∧ (List.ofFn a).prod = r := by
  let W : Fin (n + 1) → Finset G := Fin.cons (S ^ k * V 0) (fun i => V i.succ)
  have hW : ∀ i, (W i).Nonempty := by
    intro i
    cases i using Fin.cases with
    | zero => exact hS.mul (hV 0)
    | succ j => exact hV j.succ
  obtain ⟨g, b, ⟨hb, he⟩, hu⟩ := h W hW
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨x, hx, v, hv, he'⟩ := mem_mul.mp (show b 0 ∈ S ^ k * V 0 from hb 0)
    let a : Fin (n + 1) → G := Fin.cons v (fun i => b i.succ)
    have ha : ∀ i, a i ∈ V i := by
      intro i
      cases i using Fin.cases with
      | zero => exact hv
      | succ j => exact hb j.succ
    refine ⟨_, mem_reach.mpr ⟨mem_values.mpr ⟨a, ha, rfl⟩, x, hx, ?_⟩⟩
    rw [← he, List.ofFn_succ, List.ofFn_succ (f := b), List.prod_cons, List.prod_cons,
      ← mul_assoc, ← he']
    simp [a]
  · intro r hr
    obtain ⟨hrR, x, hx, hxr⟩ := mem_reach.mp hr
    obtain ⟨a, ha, hra⟩ := mem_values.mp hrR
    have hfix : ∀ c : Fin (n + 1) → G, (∀ j, c j ∈ V j) → (List.ofFn c).prod = r →
        expand x c = b := by
      intro c hc hrc
      apply hu
      refine ⟨?_, by rw [expand_prod, hrc, hxr]⟩
      intro i
      cases i using Fin.cases with
      | zero => exact mul_mem_mul hx (hc 0)
      | succ j => exact hc j.succ
    refine ⟨a, ⟨ha, hra⟩, ?_⟩
    rintro c ⟨hc, hrc⟩
    exact expand_inj x ((hfix c hc hrc).trans (hfix a ha hra).symm)

theorem commuting_front_pair (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n + 1) G)
    {V : Fin (n + 1) → Finset G} (hV : ∀ i, (V i).Nonempty)
    {S : Finset G} (hS : S.Nonempty) (hc : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    ∃ a ∈ S, ∃ r ∈ values V, UniqueMul S (values V) a r ∧
      ∃! v, (∀ i, v i ∈ V i) ∧ (List.ofFn v).prod = r := by
  let U := fun r => ∃! v, (∀ i, v i ∈ V i) ∧ (List.ofFn v).prod = r
  by_contra hbad
  have hnu : ∀ a ∈ S, ∀ r ∈ values V, U r → ¬ UniqueMul S (values V) a r :=
    fun a ha r hr hu hm => hbad ⟨a, ha, r, hr, hm, hu⟩
  obtain ⟨g, hn, hu⟩ := pad_front h hV (S := S) (k := #(values V)) hS.pow
  have hbig := reach_growth h2 hc hnu hn hu
  exact (Nat.not_lt_of_ge (card_le_card (filter_subset _ _))) hbig

omit [DecidableEq G] in
/-- If the first set is contained in a coset of an abelian subgroup,
one can extend the shorter-arity property by one on this input. -/
theorem abelian_coset_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n + 1) G)
    (A : Fin (n + 2) → Finset G) (hA : ∀ i, (A i).Nonempty)
    (p : G) (hc : ∀ a ∈ A 0, ∀ b ∈ A 0, p⁻¹ * a * (p⁻¹ * b) = p⁻¹ * b * (p⁻¹ * a)) :
    ∃ g, ∃! a, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod = g := by
  classical
  let V := fun i : Fin (n + 1) => A i.succ
  let S := (A 0).image (fun a => p⁻¹ * a)
  have hc' : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact hc a ha b hb
  obtain ⟨x, hx, r, _, hu, v, ⟨hv, he⟩, hvu⟩ :=
    commuting_front_pair h2 h (V := V) (fun i => hA i.succ) ((hA 0).image _) hc'
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  let w : Fin (n + 2) → G := Fin.cons a v
  refine ⟨a * r, w, ⟨?_, ?_⟩, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact hv j
  · rw [List.ofFn_succ, List.prod_cons]
    exact congrArg (a * ·) he
  · rintro b ⟨hb, hbe⟩
    let t := fun i : Fin (n + 1) => b i.succ
    have ht : ∀ i, t i ∈ V i := fun i => hb i.succ
    have htR : (List.ofFn t).prod ∈ values V := mem_values.mpr ⟨t, ht, rfl⟩
    have hb0 : p⁻¹ * b 0 ∈ S := mem_image.mpr ⟨b 0, hb 0, rfl⟩
    rw [List.ofFn_succ, List.prod_cons] at hbe
    have hpair := hu hb0 htR (by rw [mul_assoc, mul_assoc]; exact congrArg (p⁻¹ * ·) hbe)
    have htv := hvu t ⟨ht, hpair.2⟩
    funext i
    cases i using Fin.cases with
    | zero => exact mul_left_cancel hpair.1
    | succ j => exact congrFun htv j

end Outer

section Directions
variable [DecidableEq G]

/-- In a binary unique-product group no nontrivial right shift preserves a
finite nonempty set. -/
theorem shift_exit (h2 : HasUniqueNProd 2 G) {s : G} (hs : s ≠ 1)
    {X : Finset G} (hX : X.Nonempty) : ∃ x ∈ X, x * s ∉ X := by
  by_contra! hh
  have sub : X.image (· * s) ⊆ X := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hh x hx
  have eq : X.image (· * s) = X := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ (fun _ _ h => mul_right_cancel h)]
  let Z : Finset G := {1, s}
  have h1 : (1 : G) ∈ Z := mem_insert_self _ _
  have hS : s ∈ Z := mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨x, hx, z, hz, hu⟩ :=
    (two_iff.mp h2).uniqueMul_of_nonempty hX (show Z.Nonempty from ⟨1, h1⟩)
  rcases mem_insert.mp hz with rfl | hzs
  · have hx' : x ∈ X.image (· * s) := by rwa [eq]
    obtain ⟨w, hw, hwx⟩ := mem_image.mp hx'
    exact hs (hu hw hS (by rw [hwx, mul_one])).2
  · have hzs' := mem_singleton.mp hzs
    subst z
    exact hs (hu (hh x hx) h1 (mul_one _)).2.symm

/-- Each nonempty subset of at most m vertices has a step to its complement
inside a sufficiently long finite interval in the s direction. -/
theorem interval_boundary (h2 : HasUniqueNProd 2 G) {s : G} (hs : s ≠ 1) (m : ℕ) :
    ∃ X : Finset G, X.Nonempty ∧ #X = m + 1 ∧
      ∀ F ⊆ X, F.Nonempty → #F ≤ m →
        ∃ x ∈ F, ∃ u : G, (u = s ∨ u = s⁻¹) ∧ x * u ∈ X ∧ x * u ∉ F := by
  induction m with
  | zero =>
    refine ⟨{1}, singleton_nonempty _, card_singleton _, ?_⟩
    intro F _ hF hc
    exact False.elim (Nat.not_lt_of_ge hc (card_pos.mpr hF))
  | succ m ih =>
    obtain ⟨X, hX, hcX, hstep⟩ := ih
    obtain ⟨x, hx, hxs⟩ := shift_exit h2 hs hX
    refine ⟨insert (x*s) X, ⟨_, mem_insert_self _ _⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem hxs, hcX]
    intro F hf hF hcF
    by_cases hsub : X ⊆ F
    · have heq := eq_of_subset_of_card_le hsub (by omega)
      exact ⟨x, hsub hx, s, Or.inl rfl, mem_insert_self _ _, by rwa [← heq]⟩
    by_cases hi : (F ∩ X).Nonempty
    · have hss : F ∩ X ⊂ X := by
        refine ⟨inter_subset_right, fun h => hsub ?_⟩
        exact fun a ha => (mem_inter.mp (h ha)).1
      have hlt := card_lt_card hss
      obtain ⟨a, ha, u, hu, hau, hnot⟩ := hstep _ inter_subset_right hi (by omega)
      exact ⟨a, (mem_inter.mp ha).1, u, hu, mem_insert_of_mem hau,
        fun h => hnot (mem_inter.mpr ⟨h, hau⟩)⟩
    · obtain ⟨a, ha⟩ := hF
      have heq : a = x * s := (mem_insert.mp (hf ha)).resolve_right
        (fun h => hi ⟨a, mem_inter.mpr ⟨ha, h⟩⟩)
      subst a
      refine ⟨_, ha, s⁻¹, Or.inr rfl, ?_, ?_⟩
      · rw [mul_inv_cancel_right]
        exact mem_insert_of_mem hx
      · rw [mul_inv_cancel_right]
        exact fun h => hi ⟨x, mem_inter.mpr ⟨h, hx⟩⟩

/-- One binary product can be chosen to miss a neighbor in each of
two specified directions, acting on opposite sides. -/
theorem directional_unique (h2 : HasUniqueNProd 2 G) {P Q : Finset G}
    (hP : P.Nonempty) (hQ : Q.Nonempty) {s t : G} (hs : s ≠ 1) (ht : t ≠ 1) :
    ∃ p ∈ P, ∃ q ∈ Q, UniqueMul P Q p q ∧
      (s * (p * q) ∉ P * Q ∨ s⁻¹ * (p * q) ∉ P * Q) ∧
      ((p * q) * t ∉ P * Q ∨ (p * q) * t⁻¹ ∉ P * Q) := by
  obtain ⟨X, hX, _, hx⟩ := interval_boundary h2 hs #P
  obtain ⟨Y, hY, _, hy⟩ := interval_boundary h2 ht #Q
  obtain ⟨l, hl, r, hr, hu⟩ :=
    (two_iff.mp h2).uniqueMul_of_nonempty (hX.mul hP) (hQ.mul hY.inv)
  let F := X.filter (fun x => x⁻¹ * l ∈ P)
  let J := Y.filter (fun y => r * y ∈ Q)
  have hF : F.Nonempty := by
    obtain ⟨x, hx', p, hp, he⟩ := mem_mul.mp hl
    exact ⟨x, mem_filter.mpr ⟨hx', by rwa [← he, inv_mul_cancel_left]⟩⟩
  have hJ : J.Nonempty := by
    obtain ⟨q, hq, z, hz, he⟩ := mem_mul.mp hr
    obtain ⟨y, hy', rfl⟩ := mem_inv.mp hz
    exact ⟨y, mem_filter.mpr ⟨hy', by rwa [← he, inv_mul_cancel_right]⟩⟩
  have hcF : #F ≤ #P := by
    apply card_le_card_of_injOn (fun x => x⁻¹ * l)
    · exact fun x h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => inv_injective (mul_right_cancel h)
  have hcJ : #J ≤ #Q := by
    apply card_le_card_of_injOn (fun y => r * y)
    · exact fun y h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => mul_left_cancel h
  obtain ⟨x, hxf, u, hur, hxu, hout⟩ := hx F (filter_subset _ _) hF hcF
  obtain ⟨y, hyj, v, hvr, hyv, jout⟩ := hy J (filter_subset _ _) hJ hcJ
  obtain ⟨hxx, hp⟩ := mem_filter.mp hxf
  obtain ⟨hyy, hq⟩ := mem_filter.mp hyj
  let p := x⁻¹ * l
  let q := r * y
  have hpx : x * p = l := mul_inv_cancel_left _ _
  have hqy : q * y⁻¹ = r := mul_inv_cancel_right _ _
  have hmain : ∀ x' ∈ X, ∀ y' ∈ Y, ∀ a ∈ P, ∀ b ∈ Q,
      x' * (a * b) * y'⁻¹ = l * r → x' * a = l ∧ b * y'⁻¹ = r := by
    intro x' hx' y' hy' a ha b hb he
    apply hu (mul_mem_mul hx' ha) (mul_mem_mul hb (inv_mem_inv hy'))
    simpa only [mul_assoc] using he
  have heq : x * (p * q) * y⁻¹ = l * r := by
    rw [← mul_assoc x, hpx, mul_assoc, hqy]
  have hleft : u⁻¹ * (p * q) ∉ P * Q := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mul.mp h
    have hm := hmain _ hxu _ hyy a ha b hb (by
      rw [hab, mul_assoc x u, mul_inv_cancel_left, heq])
    apply hout
    exact mem_filter.mpr ⟨hxu, by rw [← hm.1, inv_mul_cancel_left]; exact ha⟩
  have hright : (p * q) * v ∉ P * Q := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mul.mp h
    have hm := hmain _ hxx _ hyv a ha b hb (by
      rw [hab, mul_inv_rev, ← mul_assoc, ← mul_assoc x, mul_inv_cancel_right, heq])
    apply jout
    exact mem_filter.mpr ⟨hyv, by rw [← hm.2, inv_mul_cancel_right]; exact hb⟩
  refine ⟨p, hp, q, hq, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    have hm := hmain _ hxx _ hyy a ha b hb (by rwa [hab])
    exact ⟨mul_left_cancel (hm.1.trans hpx.symm), mul_right_cancel (hm.2.trans hqy.symm)⟩
  · rcases hur with rfl | rfl
    · exact Or.inr hleft
    · rw [inv_inv] at hleft
      exact Or.inl hleft
  · rcases hvr with rfl | rfl
    · exact Or.inl hright
    · exact Or.inr hright

end Directions

section Middle
variable [DecidableEq G]

/-- Each vertex belongs to at most one unique pair. -/
def UniqueMatching (X Y : Finset G) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, UniqueMul X Y x y →
    (∀ u ∈ X, UniqueMul X Y u y → u = x) ∧ (∀ v ∈ Y, UniqueMul X Y x v → v = y)

/-- A binary split of the middle set may add products, provided all unique
products of the split still lie in the original set and form a matching. -/
theorem matched_middle (h2 : HasUniqueNProd 2 G)
    {A B C X Y : Finset G} (ha : A.Nonempty) (hc : C.Nonempty)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hsub : B ⊆ X * Y)
    (hkeep : ∀ x ∈ X, ∀ y ∈ Y, UniqueMul X Y x y → x * y ∈ B)
    (hm : UniqueMatching X Y) :
    ∃ g, ∃! w : Fin 3 → G, (w 0 ∈ A ∧ w 1 ∈ B ∧ w 2 ∈ C) ∧ (List.ofFn w).prod = g := by
  obtain ⟨l, hl, r, hr, hu⟩ :=
    (two_iff.mp h2).uniqueMul_of_nonempty (ha.mul hx) (hy.mul hc)
  obtain ⟨a, ha', x, hx', he⟩ := mem_mul.mp hl
  obtain ⟨y, hy', c, hc', hf⟩ := mem_mul.mp hr
  have cross : ∀ a' ∈ A, ∀ u ∈ X, a' * u = l →
      ∀ v ∈ Y, ∀ c' ∈ C, v * c' = r → UniqueMul X Y u v := by
    intro a' ha' u hux he' v hvy c' hc' hf' i j hi hj hij
    have hh := hu (mul_mem_mul ha' hi) (mul_mem_mul hj hc') (by
      rw [← he', ← hf', mul_assoc, ← mul_assoc i, hij, mul_assoc a', mul_assoc u])
    exact ⟨mul_left_cancel (hh.1.trans he'.symm), mul_right_cancel (hh.2.trans hf'.symm)⟩
  have hxy := cross a ha' x hx' he y hy' c hc' hf
  obtain ⟨hleft, hright⟩ := hm x hx' y hy' hxy
  let w : Fin 3 → G := Fin.cons a (Fin.cons (x * y) (fun _ => c))
  refine ⟨l * r, w, ⟨⟨ha', hkeep x hx' y hy' hxy, hc'⟩, ?_⟩, ?_⟩
  · simp [List.ofFn_succ, w, ← he, ← hf, mul_assoc]
  rintro z ⟨⟨h0, h1, h2'⟩, hz⟩
  obtain ⟨u, hu', v, hv', hv⟩ := mem_mul.mp (hsub h1)
  have heq := hu (mul_mem_mul h0 hu') (mul_mem_mul hv' h2') (by
    simpa [List.ofFn_succ, ← hv, mul_assoc] using hz)
  have eux := hleft u hu' (cross _ h0 _ hu' heq.1 y hy' c hc' hf)
  have evy := hright v hv' (cross a ha' x hx' he _ hv' _ h2' heq.2)
  subst u
  subst v
  have hza := mul_right_cancel (heq.1.trans he.symm)
  have hzc := mul_left_cancel (heq.2.trans hf.symm)
  funext i
  fin_cases i
  · exact hza
  · exact hv.symm
  · exact hzc

/-- In a commuting square the only possibly unique pairs are diagonal. -/
theorem commuting_squares (h2 : HasUniqueNProd 2 G)
    {A B C X : Finset G} (ha : A.Nonempty) (hc : C.Nonempty)
    (hx : X.Nonempty) (hsub : B ⊆ X * X) (hsq : ∀ x ∈ X, x * x ∈ B)
    (hcomm : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) :
    ∃ g, ∃! w : Fin 3 → G, (w 0 ∈ A ∧ w 1 ∈ B ∧ w 2 ∈ C) ∧ (List.ofFn w).prod = g := by
  have diag : ∀ x ∈ X, ∀ y ∈ X, UniqueMul X X x y → y = x :=
    fun x hx' y hy hu => (hu hy hx' (hcomm y hy x hx')).1
  refine matched_middle h2 ha hc hx hx hsub ?_ ?_
  · intro x hx' y hy hu
    rw [diag x hx' y hy hu]
    exact hsq x hx'
  intro x hx' y hy hu
  have he := diag x hx' y hy hu
  exact ⟨fun u hux huu => (diag u hux y hy huu).symm.trans he,
    fun v hvx hvv => (diag x hx' v hvx hvv).trans he.symm⟩

/-- A segment of powers with length at least two steps may have arbitrary
gaps, provided its two endpoints remain in the middle set. -/
theorem power_segment_middle (h2 : HasUniqueNProd 2 G)
    {A B C : Finset G} (ha : A.Nonempty) (hc : C.Nonempty)
    {z : G} (hz : z ≠ 1) (k : ℕ)
    (h0 : 1 ∈ B) (hk : z ^ (k + 2) ∈ B)
    (hB : ∀ b ∈ B, ∃ j ≤ k + 2, z ^ j = b) :
    ∃ g, ∃! w : Fin 3 → G, (w 0 ∈ A ∧ w 1 ∈ B ∧ w 2 ∈ C) ∧ (List.ofFn w).prod = g := by
  let X : Finset G := {1, z}
  let Y := (range (k + 2)).image fun i => z ^ i
  have x0 : 1 ∈ X := mem_insert_self _ _
  have x1 : z ∈ X := mem_insert_of_mem (mem_singleton_self _)
  have yj : ∀ j ≤ k + 1, z ^ j ∈ Y :=
    fun j hj => mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩
  have y0 : 1 ∈ Y := by simpa using yj 0 (by omega)
  have y1 : z ∈ Y := by simpa using yj 1 (by omega)
  have ends : ∀ x ∈ X, ∀ y ∈ Y, UniqueMul X Y x y →
      (x = 1 ∧ y = 1) ∨ (x = z ∧ y = z ^ (k + 1) ∧ y ≠ 1) := by
    intro x hxx y hyy hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hyy
    have hj' := mem_range.mp hj
    rcases mem_insert.mp hxx with rfl | hxz
    · left
      cases j with
      | zero => exact ⟨rfl, pow_zero _⟩
      | succ j =>
        exact (hz (hu x1 (yj j (by omega)) (by rw [one_mul, pow_succ'])).1).elim
    · have hx := mem_singleton.mp hxz
      subst x
      right
      have hn : z ^ j ≠ 1 := by
        intro he
        exact hz (hu x0 y1 (by rw [he, mul_one, one_mul])).1.symm
      have heq : j = k + 1 := by
        by_contra h
        exact hz (hu x0 (yj (j + 1) (by omega)) (by rw [one_mul, pow_succ'])).1.symm
      exact ⟨rfl, congrArg (z ^ ·) heq, hn⟩
  apply matched_middle h2 ha hc (show X.Nonempty from ⟨1, x0⟩)
    (show Y.Nonempty from ⟨1, y0⟩)
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := hB b hb
    by_cases h : j ≤ k + 1
    · exact mem_mul.mpr ⟨1, x0, _, yj j h, one_mul _⟩
    · have he : j = k + 2 := by omega
      subst j
      exact mem_mul.mpr ⟨z, x1, _, yj (k + 1) le_rfl, (pow_succ' z (k + 1)).symm⟩
  · intro x hx y hy hu
    rcases ends x hx y hy hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
    · rwa [one_mul]
    · rwa [← pow_succ']
  · intro x hx y hy hu
    constructor
    · intro u hux huu
      rcases ends x hx y hy hu with ⟨rfl, rfl⟩ | ⟨rfl, h, hn⟩
      · exact (ends u hux _ hy huu).elim And.left (fun a => (a.2.2 rfl).elim)
      · exact (ends u hux _ hy huu).elim (fun a => (hn a.2).elim) And.left
    · intro v hvy hvv
      rcases ends x hx y hy hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
      · exact (ends _ hx v hvy hvv).elim And.right (fun a => (hz a.1.symm).elim)
      · exact (ends _ hx v hvy hvv).elim (fun a => (hz a.1).elim) (fun a => a.2.1)

end Middle

#print axioms two_iff
#print axioms down
#print axioms packing
#print axioms expansion
#print axioms foelner_iff
#print axioms diffuse_all
#print axioms reach_growth
#print axioms pad_front
#print axioms abelian_coset_front
#print axioms interval_boundary
#print axioms directional_unique
#print axioms matched_middle
#print axioms commuting_squares
#print axioms power_segment_middle

end Kourovka.«20.12»
