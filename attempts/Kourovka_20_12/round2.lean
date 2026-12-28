/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import «partial»

/-!
# Kourovka 20.12. Collisions at a common row

Arbitrary noncommuting left shifts give a common-row obstruction
for grouped unique products, followed by the (3,3,r) theorem.
The last section deduces strong unique products from arity three.
See the accompanying solution.md and the arity definitions in partial.lean.
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G}

def Triple (A B C : Finset G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
    ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, i * j * k = a * b * c → i = a ∧ j = b ∧ k = c

def Multiple (A B : Finset G) (p : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ u ∈ A, ∃ v ∈ B, a ≠ u ∧ a * b = p ∧ u * v = p

def Gap (P : Finset G) (s p : G) : Prop :=
  s * p ∉ P ∨ s⁻¹ * p ∉ P

omit [DecidableEq G] in
theorem Multiple.other {a b : G} (hm : Multiple A B (a*b)) :
    ∃ u ∈ A, ∃ v ∈ B, a ≠ u ∧ u * v = a * b := by
  obtain ⟨i, hi, j, hj, k, hk, l, hl, hne, e, f⟩ := hm
  by_cases h : a = i
  · exact ⟨k, hk, l, hl, fun e' => hne (h.symm.trans e'), f⟩
  · exact ⟨i, hi, j, hj, h, e⟩

theorem left_gap (h2 : HasUniqueNProd 2 G) {P Q : Finset G}
    (hP : P.Nonempty) (hQ : Q.Nonempty) {s : G} (hs : s ≠ 1) :
    ∃ p ∈ P, ∃ q ∈ Q, UniqueMul P Q p q ∧ Gap P s p := by
  obtain ⟨p, hp, q, hq, hu, h, _⟩ := directional_unique h2 hP hQ hs hs
  refine ⟨p, hp, q, hq, hu, ?_⟩
  rcases h with h | h
  · exact Or.inl fun hx => h (by rw [← mul_assoc]; exact mul_mem_mul hx hq)
  · exact Or.inr fun hx => h (by rw [← mul_assoc]; exact mul_mem_mul hx hq)

theorem multiple_left (bad : ¬ Triple A B C) {p c : G}
    (hp : p ∈ A*B) (hc : c ∈ C) (hu : UniqueMul (A*B) C p c) :
    Multiple A B p := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hp
  by_contra hn
  apply bad
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  intro i hi j hj k hk e
  obtain ⟨hf, rfl⟩ := hu (mul_mem_mul hi hj) hk e
  have hia : i = a := by
    by_contra h
    exact hn ⟨i, hi, j, hj, a, ha, b, hb, h, hf, rfl⟩
  subst i
  exact ⟨rfl, mul_left_cancel hf, rfl⟩


/-- A unique pair for a padded factor descends through any fixed left multiplier. -/
theorem drop_multiplier {P Q X : Finset G} {x u q : G} (hx : x ∈ X)
    (hu : UniqueMul (X*P) Q (x*u) q) : UniqueMul P Q u q := by
  intro v k hv hk e
  have h := hu (mul_mem_mul hx hv) hk (by rw [mul_assoc, e, ← mul_assoc])
  exact ⟨mul_left_cancel h.1, h.2⟩

theorem keep_one {S : Finset G} (h1 : (1 : G) ∈ S) (k : ℕ) : (1 : G) ∈ S^k := by
  induction k with
  | zero => rw [pow_zero, Finset.mem_one]
  | succ k ih =>
    rw [pow_succ']
    exact mem_mul.mpr ⟨1, h1, 1, ih, one_mul _⟩

/-- Suppose every first coordinate of a unique pair in P,Q stays in P
under all left shifts from S. Then this holds under arbitrary padding by S:
each first coordinate of a unique pair in S^k P,Q belongs to P. -/
theorem stay_inside {S P Q : Finset G} (h1 : (1 : G) ∈ S)
    (stable : ∀ p ∈ P, ∀ q ∈ Q, UniqueMul P Q p q → ∀ x ∈ S, x*p ∈ P)
    (k : ℕ) {p q : G} (hp : p ∈ S^k * P) (hq : q ∈ Q)
    (hu : UniqueMul (S^k * P) Q p q) : p ∈ P ∧ UniqueMul P Q p q := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, one_mul] at hp hu
    exact ⟨hp, hu⟩
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hp hu
    obtain ⟨s, hs, v, hv, rfl⟩ := mem_mul.mp hp
    obtain ⟨hv', he⟩ := ih hv (drop_multiplier hs hu)
    refine ⟨stable _ hv' _ hq he s hs, hu.mono ?_ (Subset.refl _)⟩
    intro t ht
    exact mem_mul.mpr ⟨1, h1, t, mem_mul.mpr ⟨1, keep_one h1 k, t, ht, one_mul _⟩, one_mul _⟩

/-- A noncommuting family of shifts can be used simultaneously provided it
keeps all first coordinates of unique pairs inside the first factor. -/
theorem escape_predecessors (h2 : HasUniqueNProd 2 G) {S P Q : Finset G}
    (h1 : (1 : G) ∈ S) (hp : P.Nonempty) (hq : Q.Nonempty)
    (stable : ∀ p ∈ P, ∀ q ∈ Q, UniqueMul P Q p q → ∀ x ∈ S, x*p ∈ P) :
    ∃ p ∈ P, ∃ q ∈ Q, UniqueMul P Q p q ∧ ∀ x ∈ S, x ≠ 1 → x⁻¹ * p ∉ P := by
  have power : ∀ k : ℕ, (S^k * P).Nonempty := fun k =>
    (show (S^k).Nonempty from ⟨1, keep_one h1 k⟩).mul hp
  have noInv : ∀ x ∈ S, x ≠ 1 → ∀ k : ℕ, x⁻¹ ∉ S^k := by
    intro x hx hne k hk
    obtain ⟨p, hpp, q, hqq, hu, hg⟩ := left_gap h2 (power (k+1)) hq hne
    have h := (stay_inside h1 stable _ hpp hqq hu).1
    have hf : x ∈ S^(k+1) := by
      rw [pow_succ']
      exact mem_mul.mpr ⟨x, hx, 1, keep_one h1 k, mul_one _⟩
    have hb : x⁻¹ ∈ S^(k+1) := by
      rw [pow_succ']
      exact mem_mul.mpr ⟨1, h1, x⁻¹, hk, one_mul _⟩
    exact hg.elim (fun hn => hn (mul_mem_mul hf h)) (fun hn => hn (mul_mem_mul hb h))
  by_contra hbad
  have step : ∀ p ∈ P, ∀ q ∈ Q, UniqueMul P Q p q →
      ∃ x ∈ S, x ≠ 1 ∧ x⁻¹ * p ∈ P := by
    intro p hpp q hqq hu
    by_contra! hn
    exact hbad ⟨p, hpp, q, hqq, hu, hn⟩
  have grow : ∀ k : ℕ, ∀ p ∈ S^k * P, ∀ q ∈ Q, UniqueMul (S^k * P) Q p q →
      k < #(reach S P k p) := by
    intro k
    induction k with
    | zero =>
      intro p hpp q hqq hu
      have h := (stay_inside h1 stable _ hpp hqq hu).1
      exact card_pos.mpr ⟨p, mem_reach.mpr ⟨h, 1, keep_one h1 _, one_mul _⟩⟩
    | succ k ih =>
      intro p hpp q hqq hu
      obtain ⟨h, he⟩ := stay_inside h1 stable _ hpp hqq hu
      obtain ⟨x, hx, hn, hv⟩ := step _ h _ hqq he
      have hv' : x⁻¹*p ∈ S^k * P :=
        mem_mul.mpr ⟨1, keep_one h1 k, _, hv, one_mul _⟩
      rw [pow_succ', mul_assoc] at hu
      have hvu : UniqueMul (S^k * P) Q (x⁻¹*p) q :=
        drop_multiplier hx (by rwa [mul_inv_cancel_left])
      have hlt : reach S P k (x⁻¹*p) ⊂ reach S P (k+1) p := by
        refine ⟨reach_down hx, ?_⟩
        intro hsub
        have hm : p ∈ reach S P (k+1) p :=
          mem_reach.mpr ⟨h, 1, keep_one h1 _, one_mul _⟩
        obtain ⟨_, t, ht, et⟩ := mem_reach.mp (hsub hm)
        exact noInv x hx hn k ((mul_right_cancel et : t = x⁻¹) ▸ ht)
      have h0 := ih _ hv' _ hqq hvu
      have h1' := card_lt_card hlt
      omega
  obtain ⟨p, hpp, q, hqq, hu⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (power #P) hq
  exact Nat.not_lt_of_ge (card_le_card (filter_subset _ _)) (grow #P p hpp q hqq hu)

/-- In a failing triple, any specified row of AB can be avoided by a
unique pair at the cut AB,C. -/
theorem avoid_row (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) {z : G} (hz : z ∈ A) :
    ∃ p ∈ A*B, ∃ c ∈ C, UniqueMul (A*B) C p c ∧ ∀ b ∈ B, z*b ≠ p := by
  by_contra hbad
  have center : ∀ p ∈ A*B, ∀ c ∈ C, UniqueMul (A*B) C p c → ∃ b ∈ B, z*b = p := by
    intro p hp c hc' hu
    by_contra! hn
    exact hbad ⟨p, hp, c, hc', hu, hn⟩
  let S := A.image (fun a => a*z⁻¹)
  have h1 : (1 : G) ∈ S := mem_image.mpr ⟨z, hz, mul_inv_cancel _⟩
  have stable : ∀ p ∈ A*B, ∀ c ∈ C, UniqueMul (A*B) C p c → ∀ x ∈ S, x*p ∈ A*B := by
    intro p hp c hc' hu x hx
    obtain ⟨b, hb', rfl⟩ := center p hp c hc' hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [mul_assoc, inv_mul_cancel_left]
    exact mul_mem_mul ha hb'
  obtain ⟨p, hp, c, hc', hu, h⟩ :=
    escape_predecessors h2 h1 ((show A.Nonempty from ⟨z,hz⟩).mul hb) hc stable
  obtain ⟨b, hb', rfl⟩ := center p hp c hc' hu
  obtain ⟨a, ha, v, hv, hza, e⟩ := (multiple_left bad hp hc' hu).other
  have hs : a*z⁻¹ ∈ S := mem_image.mpr ⟨a, ha, rfl⟩
  apply h _ hs (fun f => hza (mul_inv_eq_one.mp f).symm)
  rw [← e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  exact mul_mem_mul hz hv

/-- Right padding cannot create a unique triple from a bad one. -/
theorem bad_right_pad (bad : ¬ Triple A B C) (Y : Finset G) : ¬ Triple A B (C*Y) := by
  rintro ⟨a, ha, b, hb, q, hq, hu⟩
  obtain ⟨c, hc, y, hy, rfl⟩ := mem_mul.mp hq
  apply bad
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  intro i hi j hj k hk e
  obtain ⟨f,g,h⟩ := hu i hi j hj (k*y) (mul_mem_mul hk hy)
    (by rw [← mul_assoc, e, mul_assoc])
  exact ⟨f,g,mul_right_cancel h⟩

/-- For arbitrary right padding, one output has every unpadded lift unique
at the grouped cut and avoiding the specified row. -/
theorem avoid_row_pad (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) {z : G} (hz : z ∈ A)
    {Y : Finset G} (hy : Y.Nonempty) :
    ∃ g ∈ A*B*C*Y, ∀ d ∈ A*B*C, ∀ y ∈ Y, d*y = g →
      ∃ p ∈ A*B, ∃ c ∈ C, p*c = d ∧ UniqueMul (A*B) C p c ∧ ∀ b ∈ B, z*b ≠ p := by
  obtain ⟨p,hp,r,hr,hu,out⟩ := avoid_row h2 (bad_right_pad bad Y) hb (hc.mul hy) hz
  refine ⟨p*r, by rw [mul_assoc (A*B) C Y]; exact mul_mem_mul hp hr, ?_⟩
  intro d hd y hy' h
  obtain ⟨u,hu',c,hc',rfl⟩ := mem_mul.mp hd
  have e : u * (c*y) = p*r := by rwa [← mul_assoc]
  obtain ⟨first, eq⟩ := hu hu' (mul_mem_mul hc' hy') e
  subst p
  refine ⟨u,hu',c,hc',rfl,?_,out⟩
  intro v t hv ht he
  have h' := hu hv (mul_mem_mul ht hy') (by rw [← mul_assoc, he, mul_assoc, eq])
  exact ⟨h'.1, mul_right_cancel (h'.2.trans eq.symm)⟩

#print axioms avoid_row_pad

/-- The selected grouped pair can simultaneously avoid a prescribed row
and miss a neighbor of the output along a prescribed right direction. -/
theorem avoid_row_right (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) {z t : G} (hz : z ∈ A) (ht : t ≠ 1) :
    ∃ p ∈ A*B, ∃ c ∈ C, UniqueMul (A*B) C p c ∧ (∀ b ∈ B, z*b ≠ p) ∧
      (p*c*t ∉ A*B*C ∨ p*c*t⁻¹ ∉ A*B*C) := by
  obtain ⟨Y, hY, _, step⟩ := interval_boundary h2 ht #C
  obtain ⟨p,hp,r,hr,hu,out⟩ := avoid_row h2 (bad_right_pad bad Y⁻¹) hb (hc.mul hY.inv) hz
  let J := Y.filter (fun y => r*y ∈ C)
  have hn : J.Nonempty := by
    obtain ⟨c, hc', z', hz', he⟩ := mem_mul.mp hr
    obtain ⟨y, hy, rfl⟩ := mem_inv.mp hz'
    exact ⟨y, mem_filter.mpr ⟨hy, by rwa [← he, inv_mul_cancel_right]⟩⟩
  have hcard : #J ≤ #C := by
    apply card_le_card_of_injOn (fun y => r*y)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => mul_left_cancel h
  obtain ⟨y, hy, v, hv, hyv, exitJ⟩ := step _ (filter_subset _ _) hn hcard
  obtain ⟨hy', hcy⟩ := mem_filter.mp hy
  have miss : p*(r*y)*v ∉ A*B*C := by
    intro h
    obtain ⟨a, ha, b, hbb, e⟩ := mem_mul.mp h
    have h' := hu ha (mul_mem_mul hbb (inv_mem_inv hyv)) (by
      rw [← mul_assoc, e, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,
        mul_assoc, mul_inv_cancel_right])
    apply exitJ
    exact mem_filter.mpr ⟨hyv, by rw [← h'.2, inv_mul_cancel_right]; exact hbb⟩
  refine ⟨p,hp,_,hcy,?_,out,?_⟩
  · intro a b ha hbb e
    have he := hu ha (mul_mem_mul hbb (inv_mem_inv hy')) (by
      rw [← mul_assoc, e, mul_assoc, mul_inv_cancel_right])
    exact ⟨he.1, by rw [← he.2, inv_mul_cancel_right]⟩
  · rcases hv with rfl | rfl
    · exact Or.inl miss
    · exact Or.inr miss

omit [Group G] in
/-- Name the other two elements without ordering the ambient group. -/
theorem other_two {S : Finset G} (hs : #S = 3) {a : G} (ha : a ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ≠ a ∧ y ≠ a ∧
      ∀ z ∈ S, z ≠ a → z = x ∨ z = y := by
  have h : #(S.erase a) = 2 := by rw [card_erase_of_mem ha, hs]
  obtain ⟨x, y, hxy, e⟩ := card_eq_two.mp h
  obtain ⟨hxa, hx⟩ := mem_erase.mp (show x ∈ S.erase a by simp [e])
  obtain ⟨hya, hy⟩ := mem_erase.mp (show y ∈ S.erase a by simp [e])
  refine ⟨x, hx, y, hy, hxy, hxa, hya, ?_⟩
  intro z hz hza
  simpa [e] using (mem_erase.mpr ⟨hza, hz⟩ : z ∈ S.erase a)

theorem two_columns (bad : ¬ Triple A B C) {a q : G}
    (ha : a ∈ A) (hq : q ∈ B*C) (hu : UniqueMul A (B*C) a q) :
    ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ B, ∃ e ∈ C, b ≠ d ∧ b*c = q ∧ d*e = q ∧
      ¬ Multiple A B (a*b) ∧ ¬ Multiple A B (a*d) := by
  have single : ∀ i ∈ B, ∀ j ∈ C, i*j = q → ¬ Multiple A B (a*i) := by
    intro i hi j hj hij hm
    obtain ⟨u, hv, v, hw, hne, h⟩ := hm.other
    have ex : u * (v*j) = a*q := by rw [← mul_assoc, h, mul_assoc, hij]
    exact hne (hu hv (mul_mem_mul hw hj) ex).1.symm
  obtain ⟨b, hb, c, hc, hbc⟩ := mem_mul.mp hq
  have hmore : ∃ d ∈ B, ∃ e ∈ C, b ≠ d ∧ d*e = q := by
    by_contra hn
    apply bad
    refine ⟨a, ha, b, hb, c, hc, ?_⟩
    intro i hi j hj k hk f
    rw [mul_assoc, mul_assoc, hbc] at f
    obtain ⟨rfl, he⟩ := hu hi (mul_mem_mul hj hk) f
    have hbj : b = j := by
      by_contra h
      exact hn ⟨j, hj, k, hk, h, he⟩
    subst j
    exact ⟨rfl, rfl, mul_left_cancel (he.trans hbc.symm)⟩
  obtain ⟨d, hd, e, he, hne, hde⟩ := hmore
  exact ⟨b, hb, c, hc, d, hd, e, he, hne, hbc, hde,
    single b hb c hc hbc, single d hd e he hde⟩



/-- With three rows, each specified pair supports a collision avoiding
the third row, at a unique pair of the cut AB,C. -/
theorem exact_pair (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) {a x y : G} (hy : y ∈ A)
    (rows : ∀ i ∈ A, i ≠ y → i = a ∨ i = x) :
    ∃ b ∈ B, ∃ d ∈ B, a*b = x*d ∧ Multiple A B (a*b) ∧ ∀ t ∈ B, y*t ≠ a*b := by
  obtain ⟨p, hp, c, hc', hu, out⟩ := avoid_row h2 bad hb hc hy
  have hm := multiple_left bad hp hc' hu
  obtain ⟨i, hi, b, hb', j, hj, d, hd, hne, f, g⟩ := hm
  have m := multiple_left bad hp hc' hu
  have hi' := rows i hi (fun e => out b hb' (by rwa [← e]))
  have hj' := rows j hj (fun e => out d hd (by rwa [← e]))
  rcases hi' with ei | ei <;> rcases hj' with ej | ej
  · exact (hne (ei.trans ej.symm)).elim
  · subst i; subst j
    exact ⟨b, hb', d, hd, f.trans g.symm, f.symm ▸ m, by rwa [f]⟩
  · subst i; subst j
    exact ⟨d, hd, b, hb', g.trans f.symm, g.symm ▸ m, by rwa [g]⟩
  · exact (hne (ei.trans ej.symm)).elim

theorem two_colliding_columns (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hA : #A = 3) (hb : B.Nonempty) (hc : C.Nonempty) {a : G} (ha : a ∈ A) :
    ∃ b ∈ B, ∃ d ∈ B, b ≠ d ∧ Multiple A B (a*b) ∧ Multiple A B (a*d) := by
  obtain ⟨x, hx, y, hy, _, _, _, rest⟩ := other_two hA ha
  obtain ⟨b, hb', _, _, _, hm, out⟩ := exact_pair h2 bad hb hc (a := a) (x := x) hy (by
    intro i hi hiy
    by_cases h : i = a
    · exact Or.inl h
    · exact Or.inr ((rest i hi h).resolve_right hiy))
  obtain ⟨d, hd, w, hw, eq, hn, _⟩ := exact_pair h2 bad hb hc (a := a) (x := y) hx (by
    intro i hi hix
    by_cases h : i = a
    · exact Or.inl h
    · exact Or.inr ((rest i hi h).resolve_left hix))
  exact ⟨b, hb', d, hd, fun h => out w hw (by rw [h, eq]), hm, hn⟩

/-- A triple failure with a three-element first factor needs at least
four middle entries, independently of the last factor. -/
theorem middle_four (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hA : #A = 3) (hb : B.Nonempty) (hc : C.Nonempty) : 4 ≤ #B := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha', q, hq, hu⟩ := (two_iff.mp h2).uniqueMul_of_nonempty ha (hb.mul hc)
  obtain ⟨b, hb', d, hd, hbd, hm, hn⟩ := two_colliding_columns h2 bad hA hb hc ha'
  obtain ⟨i, hi, _, _, j, hj, _, _, hij, _, _, hmi, hmj⟩ := two_columns bad ha' hq hu
  have hbi : b ≠ i := fun e => hmi (e ▸ hm)
  have hbj : b ≠ j := fun e => hmj (e ▸ hm)
  have hdi : d ≠ i := fun e => hmi (e ▸ hn)
  have hdj : d ≠ j := fun e => hmj (e ▸ hn)
  have sub : ({b,d,i,j} : Finset G) ⊆ B := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hcard := card_le_card sub
  simpa [hbd,hbi,hbj,hdi,hdj,hij] using hcard

omit [DecidableEq G] in
/-- The original finite-function and ordered-product conclusion on
every input with the two leading sets of sizes three and at most three. -/
theorem three_three_any (h2 : HasUniqueNProd 2 G)
    (V : Fin 3 → Finset G) (hne : ∀ i, (V i).Nonempty)
    (ha : #(V 0) = 3) (hb : #(V 1) ≤ 3) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g := by
  classical
  have ht : Triple (V 0) (V 1) (V 2) := by
    by_contra hbad
    have h := middle_four h2 hbad ha (hne 1) (hne 2)
    omega
  obtain ⟨x, hx, y, hy, z, hz, hu⟩ := ht
  let a : Fin 3 → G := ![x,y,z]
  refine ⟨x*y*z, a, ⟨?_, by simp [a,List.ofFn_succ,mul_assoc]⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · rintro w ⟨hw, he⟩
    obtain ⟨f,g,h⟩ := hu _ (hw 0) _ (hw 1) _ (hw 2) (by
      simpa [List.ofFn_succ,mul_assoc] using he)
    funext i
    fin_cases i
    · exact f
    · exact g
    · exact h

#print axioms stay_inside
#print axioms escape_predecessors
#print axioms avoid_row
#print axioms avoid_row_right
#print axioms exact_pair
#print axioms two_colliding_columns
#print axioms middle_four
#print axioms three_three_any


omit [DecidableEq G] in
/-- Extract the three ordered coordinates in the group-theoretic formulation. -/
theorem triple_of_three (h3 : HasUniqueNProd 3 G)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) : Triple A B C := by
  let V : Fin 3 → Finset G := ![A,B,C]
  obtain ⟨g,a,⟨hm,hg⟩,hu⟩ := h3 V (by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc)
  refine ⟨a 0, hm 0, a 1, hm 1, a 2, hm 2, ?_⟩
  intro x hx y hy z hz e
  have he : (![x,y,z] : Fin 3 → G) = a := by
    apply hu
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · rw [← hg]
      simpa [List.ofFn_succ, mul_assoc] using e
  exact ⟨congrFun he 0, congrFun he 1, congrFun he 2⟩

/-- Lift a unique tuple for X, YY⁻¹, X⁻¹ through any splitting of its
middle coordinate. Both endpoint pairs are unique in X,Y. -/
theorem mirror_pairs {X Y : Finset G} (h : Triple X (Y*Y⁻¹) X⁻¹) :
    ∃ x ∈ X, ∃ z ∈ X, ∃ d ∈ Y*Y⁻¹,
      ∀ y ∈ Y, ∀ v ∈ Y, y*v⁻¹ = d → UniqueMul X Y x y ∧ UniqueMul X Y z v := by
  obtain ⟨x,hx,d,hd,w,hw,hu⟩ := h
  obtain ⟨z,hz,rfl⟩ := mem_inv.mp hw
  refine ⟨x,hx,z,hz,d,hd,?_⟩
  intro y hy v hv ed
  subst d
  constructor
  · intro a b ha hb he
    have f := hu _ ha _ (mul_mem_mul hb (inv_mem_inv hv)) _ (inv_mem_inv hz)
      (by rw [← mul_assoc a, he, mul_assoc x y])
    exact ⟨f.1,mul_left_cancel (f.1 ▸ he : x*b = x*y)⟩
  · intro a b ha hb he
    have f := hu x hx _ (mul_mem_mul hy (inv_mem_inv hb)) _ (inv_mem_inv ha) (by
      rw [mul_assoc x, mul_assoc y, ← mul_inv_rev, he, mul_inv_rev, mul_assoc x, mul_assoc y])
    have e := inv_injective f.2.2
    exact ⟨e,mul_left_cancel (e ▸ he : z*b = z*v)⟩

omit [DecidableEq G] in
/-- Arity three implies the strong unique product property:
two unique products can use distinct entries of the second set. -/
theorem three_implies_strong (h3 : HasUniqueNProd 3 G) {X Y : Finset G}
    (hx : X.Nonempty) (hy : 2 ≤ #Y) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ X, ∃ v ∈ Y,
      y ≠ v ∧ UniqueMul X Y x y ∧ UniqueMul X Y z v ∧ x*y ≠ z*v := by
  classical
  have hY : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx',z,hz,d,hd,good⟩ :=
    mirror_pairs (triple_of_three h3 hx (hY.mul hY.inv) hx.inv)
  obtain ⟨y,hy',r,hr,he⟩ := mem_mul.mp hd
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp hr
  obtain ⟨left,right⟩ := good _ hy' _ hv he
  by_cases h : y = v
  · subst v
    obtain ⟨w,hw,hyw⟩ := exists_mem_ne hy y
    have f := (good w hw w hw (by rw [← he, mul_inv_cancel, mul_inv_cancel])).2
    exact ⟨x,hx',y,hy',z,hz,w,hw,Ne.symm hyw,left,f,
      fun e => hyw (left hz hw e.symm).2⟩
  · exact ⟨x,hx',y,hy',z,hz,v,hv,h,left,right,fun e => h (right hx' hy' e).2⟩

#print axioms triple_of_three
#print axioms mirror_pairs
#print axioms three_implies_strong

end Kourovka.«20.12»
