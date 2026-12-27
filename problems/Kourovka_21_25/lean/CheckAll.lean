import FormalConjecturesUtil

/-!
# Kourovka 21.25

Combined check of the partial results in the original import environment.
-/

/-
# Partial results on Kourovka 21.25

Two counting criteria for Sylow generation. The congruence criterion uses
the fibers of the join map. No classification theorem is needed.
-/

namespace SylowGeneration
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {p r : ℕ}

def inside (p : ℕ) (H : Subgroup G) : Finset (Sylow p G) :=
  (Set.toFinite {P : Sylow p G | (P : Subgroup G) ≤ H}).toFinset

@[simp] lemma mem_inside {H : Subgroup G} {P : Sylow p G} :
    P ∈ inside p H ↔ (P : Subgroup G) ≤ H := by
  simp [inside]

@[simp] theorem inside_top (p : ℕ) :
    (inside p (⊤ : Subgroup G)).card = Nat.card (Sylow p G) := by
  let := Fintype.ofFinite (Sylow p G)
  have he : inside p (⊤ : Subgroup G) = univ := by ext; simp
  rw [he, card_univ, Nat.card_eq_fintype_card]

/-- If a full Sylow occurs in H, restriction is a bijection. -/
theorem inside_card [Fact p.Prime] {H : Subgroup G}
    (h : (inside p H).Nonempty) : (inside p H).card = Nat.card (Sylow p H) := by
  obtain ⟨P,hP⟩ := h
  have hPH := mem_inside.mp hP
  have hc : p ^ (Nat.card H).factorization p = p ^ (Nat.card G).factorization p := by
    rw [← (P.subtype hPH).card_eq_multiplicity, ← P.card_eq_multiplicity]
    exact Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv
  let f : ↥(inside p H) → Sylow p H := fun X => X.val.subtype (mem_inside.mp X.property)
  rw [← Fintype.card_coe (inside p H), ← Nat.card_eq_fintype_card]
  apply Nat.card_eq_of_bijective f
  constructor
  · intro X Y he
    exact Subtype.ext (Sylow.subtype_injective he)
  · intro Q
    have hq : Nat.card ((Q : Subgroup H).map H.subtype) = p ^ (Nat.card G).factorization p := by
      rw [card_map_of_injective H.subtype_injective, Q.card_eq_multiplicity, hc]
    refine ⟨⟨Sylow.ofCard _ hq, mem_inside.mpr (map_subtype_le _)⟩, Sylow.ext ?_⟩
    exact comap_map_eq_self_of_injective H.subtype_injective _

/-- A finite union bound for a supplied family of overgroups. -/
theorem generate_of_sum (p r : ℕ) (ms : Finset (Subgroup G))
    (covers : ∀ K : Subgroup G, K ≠ ⊤ → ∃ M ∈ ms, K ≤ M)
    (h : ∑ M ∈ ms, (inside p M).card * (inside r M).card <
      Nat.card (Sylow p G) * Nat.card (Sylow r G)) :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  by_contra! hn
  let box := fun M : Subgroup G => inside p M ×ˢ inside r M
  have sub : box ⊤ ⊆ ms.biUnion box := by
    rintro ⟨P,R⟩ _
    obtain ⟨M, hm, he⟩ := covers _ (hn P R)
    exact mem_biUnion.mpr ⟨M, hm, mem_product.mpr
      ⟨mem_inside.mpr (le_sup_left.trans he), mem_inside.mpr (le_sup_right.trans he)⟩⟩
  have hc := (card_le_card sub).trans card_biUnion_le
  exact h.not_ge (by simpa only [box, card_product, inside_top] using hc)

/-- The two diagonal bounds suffice even for distinct primes. -/
theorem generate_of_squares (p r : ℕ) (ms : Finset (Subgroup G))
    (covers : ∀ K : Subgroup G, K ≠ ⊤ → ∃ M ∈ ms, K ≤ M)
    (hp : ∑ M ∈ ms, (inside p M).card ^ 2 < Nat.card (Sylow p G) ^ 2)
    (hr : ∑ M ∈ ms, (inside r M).card ^ 2 < Nat.card (Sylow r G) ^ 2) :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  apply generate_of_sum p r ms covers
  have h := (sum_mul_sq_le_sq_mul_sq ms (fun M => (inside p M).card)
    (fun M => (inside r M).card)).trans_lt (Nat.mul_lt_mul_of_lt_of_lt hp hr)
  rw [← mul_pow] at h
  exact lt_of_not_ge fun h' => h.not_ge (Nat.pow_le_pow_left h' 2)

/-- If a divisor of all proper lower-section counts fails to divide the total,
the map takes the value top. This is finite poset inversion modulo d. -/
theorem hit_top {X Y : Type} [PartialOrder Y] [OrderTop Y] [Finite Y]
    (T : Finset X) (f : X → Y) (d : ℕ)
    (loc : ∀ y : Y, y ≠ ⊤ → d ∣ (T.filter (fun x => f x ≤ y)).card)
    (tot : ¬ d ∣ T.card) : ∃ x ∈ T, f x = ⊤ := by
  by_contra! hn
  have fiber : ∀ y : Y, d ∣ (T.filter (fun x => f x = y)).card := by
    intro y
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      by_cases hy : y = ⊤
      · subst y
        rw [filter_eq_empty_iff.mpr hn, card_empty]
        exact dvd_zero _
      let := Fintype.ofFinite Y
      have small : d ∣ (T.filter (fun x => f x < y)).card := by
        have hs := sum_card_fiberwise_eq_card_filter T (univ.filter (· < y)) f
        simp only [mem_filter, mem_univ, true_and] at hs
        rw [← hs]
        exact dvd_sum fun z hz => ih z (mem_filter.mp hz).2
      have part : (T.filter (fun x => f x = y)).card + (T.filter (fun x => f x < y)).card =
          (T.filter (fun x => f x ≤ y)).card := by
        have h := card_filter_add_card_filter_not (s := T.filter (fun x => f x ≤ y))
          (fun x => f x = y)
        simp only [filter_filter, ← lt_iff_le_and_ne, and_iff_right_of_imp (fun e => le_of_eq e)] at h
        exact h
      exact (Nat.dvd_add_iff_left small).mpr (by rw [part]; exact loc y hy)
  apply tot
  rw [card_eq_sum_card_fiberwise (f := f) (t := T.image f) (fun x hx => mem_image_of_mem f hx)]
  exact dvd_sum fun y _ => fiber y

theorem generate_of_congruence (p r d : ℕ)
    (loc : ∀ H : Subgroup G, H ≠ ⊤ → d ∣ (inside p H).card * (inside r H).card)
    (tot : ¬ d ∣ Nat.card (Sylow p G) * Nat.card (Sylow r G)) :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  let box := fun M : Subgroup G => inside p M ×ˢ inside r M
  let f := fun x : Sylow p G × Sylow r G => (x.1 : Subgroup G) ⊔ (x.2 : Subgroup G)
  have h : ∀ H : Subgroup G, H ≠ ⊤ → d ∣ ((box ⊤).filter (fun x => f x ≤ H)).card := by
    intro H hn
    have e : (box ⊤).filter (fun x => f x ≤ H) = box H := by
      ext x
      simp [box, f, sup_le_iff]
    rw [e, show (box H).card = _ from card_product _ _]
    exact loc H hn
  obtain ⟨x, _, hx⟩ := hit_top (box ⊤) f d h (by simpa only [box, card_product, inside_top] using tot)
  exact ⟨x.1, x.2, hx⟩

theorem generate_same_of_congruence (p d : ℕ)
    (loc : ∀ H : Subgroup G, H ≠ ⊤ → let u := (inside p H).card; d ∣ u * u - u)
    (tot : let u := Nat.card (Sylow p G); ¬ d ∣ u * u - u) :
    ∃ (P R : Sylow p G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  let box := fun M : Subgroup G => (inside p M).offDiag
  let f := fun x : Sylow p G × Sylow p G => (x.1 : Subgroup G) ⊔ (x.2 : Subgroup G)
  have h : ∀ H : Subgroup G, H ≠ ⊤ → d ∣ ((box ⊤).filter (fun x => f x ≤ H)).card := by
    intro H hn
    have e : (box ⊤).filter (fun x => f x ≤ H) = box H := by
      ext x
      simp [box, f, sup_le_iff, and_comm, and_left_comm]
    rw [e, show (box H).card = _ from offDiag_card _]
    exact loc H hn
  obtain ⟨x, _, hx⟩ := hit_top (box ⊤) f d h (by simpa only [box, offDiag_card, inside_top] using tot)
  exact ⟨x.1, x.2, hx⟩

/- The elementary index restrictions and the application to order 60. -/

section Simple
variable [IsSimpleGroup G]

theorem prime_le_index {q : ℕ} (hq : q.Prime) (hd : q ∣ Nat.card G)
    (H : Subgroup G) (hn : H ≠ ⊤) : q ≤ H.index := by
  have he : H.normalCore = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top H.normalCore with h|h
    · exact h
    · exact (hn (top_le_iff.mp (h ▸ H.normalCore_le))).elim
  have hi := H.index_normalCore_dvd_factorial_index
  rw [he, index_bot] at hi
  exact hq.dvd_factorial.mp (hd.trans hi)

theorem abelian_simple [IsMulCommutative G] (p r : ℕ) (hp : p.Prime)
    (_hr : r.Prime) (hd : p ∣ Nat.card G) (_he : r ∣ Nat.card G) :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have ht := (Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup G)).resolve_left
    (P.ne_bot_of_dvd_card hd)
  exact ⟨P, default, by rw [ht, top_sup_eq]⟩

theorem index_and_sylow [Fact p.Prime] (P : Sylow p G) (hP : 1 < Nat.card P)
    (hG : Nat.card P < Nat.card G) {q : ℕ} (hq : q.Prime) (hd : q ∣ Nat.card G) :
    q ≤ Nat.card (Sylow p G) ∧ Nat.card (Sylow p G) ∣ (P : Subgroup G).index := by
  refine ⟨?_, P.card_dvd_index⟩
  rw [P.card_eq_index_normalizer]
  apply prime_le_index hq hd
  intro he
  have := normalizer_eq_top_iff.mp he
  rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup G) with h|h
  · exact hP.ne' (card_eq_one.mpr h)
  · exact hG.ne ((P : Subgroup G).card_eq_iff_eq_top.mpr h)

theorem normalizer_larger [Fact p.Prime] (P : Sylow p G) [IsMulCommutative P]
    (hP : 1 < Nat.card P) (hG : Nat.card P < Nat.card G) :
    Nat.card (Sylow p G) ≠ (P : Subgroup G).index := by
  intro he
  rw [P.card_eq_index_normalizer] at he
  have heq : (P : Subgroup G) = normalizer (P : Set G) := by
    apply eq_of_le_of_card_ge le_normalizer
    have h1 := (normalizer (P : Set G)).index_mul_card
    rw [he, ← (P : Subgroup G).index_mul_card] at h1
    exact (Nat.eq_of_mul_eq_mul_left (P : Subgroup G).index_pos h1).le
  have hc : normalizer (P : Set G) ≤ centralizer (P : Set G) :=
    heq.ge.trans (P : Subgroup G).le_centralizer
  have hk := (MonoidHom.ker_transferSylow_isComplement' P hc).symm.index_eq_card
  rcases Subgroup.Normal.eq_bot_or_eq_top (MonoidHom.transferSylow P hc).ker with h|h
  · rw [h, index_bot] at hk
    exact hG.ne hk.symm
  · rw [h, index_top] at hk
    exact hP.ne hk

end Simple

theorem inside_restrictions [Fact p.Prime] {H : Subgroup G}
    (hne : (inside p H).Nonempty) :
    (inside p H).card % p = 1 % p ∧
    (inside p H).card * p ^ (Nat.card G).factorization p ≤ Nat.card H ∧
    p ^ (Nat.card G).factorization p ∣ Nat.card H := by
  obtain ⟨P, hP⟩ := hne
  have hPH := mem_inside.mp hP
  let Q := P.subtype hPH
  have hq : Nat.card Q = p ^ (Nat.card G).factorization p :=
    (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans P.card_eq_multiplicity
  rw [inside_card ⟨P, hP⟩, ← hq]
  refine ⟨card_sylow_modEq_one p H, ?_, (Q : Subgroup H).card_subgroup_dvd_card⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Q : Subgroup H).index_pos
    Q.card_dvd_index)).trans_eq (Q : Subgroup H).index_mul_card

theorem unique_inside_bound [Fact p.Prime] {H : Subgroup G} (hu : (inside p H).card = 1) :
    Nat.card (Sylow p G) * Nat.card H ≤ Nat.card G := by
  obtain ⟨P, hP⟩ := card_pos.mp (show 0 < (inside p H).card by omega)
  have he := (inside_card ⟨P, hP⟩).symm.trans hu
  have := (Nat.card_eq_one_iff_unique.mp he).1
  have hn : H ≤ normalizer (P : Set G) :=
    (normal_subgroupOf_iff_le_normalizer (mem_inside.mp hP)).mp
      (P.subtype (mem_inside.mp hP)).normal_of_subsingleton
  rw [P.card_eq_index_normalizer]
  exact (Nat.mul_le_mul_left _ (card_le_of_le hn)).trans_eq (normalizer (P : Set G)).index_mul_card

private lemma exact_part {n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ k ∣ n) (hu : ¬ p ^ (k+1) ∣ n) : p ^ n.factorization p = p ^ k := by
  rw [hp.pow_dvd_iff_le_factorization hn] at hd hu
  rw [show n.factorization p = k by omega]

private lemma part_two : 2 ^ (60 : ℕ).factorization 2 = 4 :=
  exact_part (k := 2) (by decide) (by decide) (by decide) (by decide)

private lemma part_three : 3 ^ (60 : ℕ).factorization 3 = 3 :=
  exact_part (k := 1) (by decide) (by decide) (by decide) (by decide)

private lemma part_five : 5 ^ (60 : ℕ).factorization 5 = 5 :=
  exact_part (k := 1) (by decide) (by decide) (by decide) (by decide)

def Generates (G : Type) [Group G] (p r : ℕ) : Prop :=
  ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤

omit [Finite G] in
theorem Generates.swap (h : Generates G p r) : Generates G r p := by
  obtain ⟨P, R, he⟩ := h
  exact ⟨R, P, by rw [sup_comm, he]⟩

section Sixty
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable [IsSimpleGroup G] (hG : Nat.card G = 60)
include hG

lemma proper_size (H : Subgroup G) (hn : H ≠ ⊤) : Nat.card H ≤ 12 := by
  have hi := prime_le_index (q := 5) (by decide) (by rw [hG]; decide) H hn
  have h := (Nat.mul_le_mul_right (Nat.card H) hi).trans_eq H.index_mul_card
  omega

lemma two_count : Nat.card (Sylow 2 G) = 5 := by
  let P : Sylow 2 G := default
  have hc : Nat.card P = 4 := by rw [P.card_eq_multiplicity, hG, part_two]
  have hi : (P : Subgroup G).index = 15 := by
    have h := (P : Subgroup G).index_mul_card
    rw [hc, hG] at h
    omega
  have : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (p := 2) (by rw [hc]; decide)
  obtain ⟨hl, hd⟩ := index_and_sylow P (by omega) (by omega)
    (q := 5) (by decide) (by rw [hG]; decide)
  have hn := normalizer_larger P (by omega) (by omega)
  rw [hi] at hd hn
  have h : ∀ m : ℕ, 5 ≤ m → m ∣ 15 → m ≠ 15 → m = 5 := by
    intro m h₁ h₂ h₃
    have := Nat.le_of_dvd (by decide : 0 < 15) h₂
    interval_cases m <;> norm_num at *
  exact h _ hl hd hn

lemma three_count : Nat.card (Sylow 3 G) = 10 := by
  let P : Sylow 3 G := default
  have hc : Nat.card P = 3 := by rw [P.card_eq_multiplicity, hG, part_three]
  have hi : (P : Subgroup G).index = 20 := by
    have h := (P : Subgroup G).index_mul_card
    rw [hc, hG] at h
    omega
  obtain ⟨hl, hd⟩ := index_and_sylow P (by omega) (by omega)
    (q := 5) (by decide) (by rw [hG]; decide)
  rw [hi] at hd
  have h : ∀ m : ℕ, 5 ≤ m → m ∣ 20 → m % 3 = 1 → m = 10 := by
    intro m h₁ h₂ h₃
    have := Nat.le_of_dvd (by decide : 0 < 20) h₂
    interval_cases m <;> norm_num at *
  exact h _ hl hd (card_sylow_modEq_one 3 G)

lemma five_count : 5 ≤ Nat.card (Sylow 5 G) := by
  let P : Sylow 5 G := default
  have hc : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG, part_five]
  exact (index_and_sylow P (by omega) (by omega) (q := 5) (by decide) (by rw [hG]; decide)).1

lemma two_inside (H : Subgroup G) (hn : H ≠ ⊤) :
    (inside 2 H).card = 0 ∨ (inside 2 H).card = 1 ∨ (inside 2 H).card = 3 := by
  by_cases e : (inside 2 H).card = 0
  · exact Or.inl e
  have := proper_size hG H hn
  obtain ⟨hc,hl,_⟩ := inside_restrictions (card_pos.mp (Nat.pos_of_ne_zero e))
  rw [hG, part_two] at hl
  omega

lemma three_inside (H : Subgroup G) (hn : H ≠ ⊤) :
    (inside 3 H).card = 0 ∨ (inside 3 H).card = 1 ∨ (inside 3 H).card = 4 := by
  by_cases e : (inside 3 H).card = 0
  · exact Or.inl e
  have := proper_size hG H hn
  obtain ⟨hc,hl,_⟩ := inside_restrictions (card_pos.mp (Nat.pos_of_ne_zero e))
  rw [hG, part_three] at hl
  omega

lemma five_inside (H : Subgroup G) (hn : H ≠ ⊤) :
    (inside 5 H).card = 0 ∨ (inside 5 H).card = 1 := by
  by_cases e : (inside 5 H).card = 0
  · exact Or.inl e
  have := proper_size hG H hn
  obtain ⟨hc,hl,_⟩ := inside_restrictions (card_pos.mp (Nat.pos_of_ne_zero e))
  rw [hG, part_five] at hl
  omega

lemma gen22 : Generates G 2 2 := by
  apply generate_same_of_congruence 2 3
  · intro H hn
    rcases two_inside hG H hn with he|he|he <;> simp only [he] <;> decide
  · rw [two_count hG]
    decide

lemma gen33 : Generates G 3 3 := by
  apply generate_same_of_congruence 3 4
  · intro H hn
    rcases three_inside hG H hn with he|he|he <;> simp only [he] <;> decide
  · rw [three_count hG]
    decide

lemma gen55 : Generates G 5 5 := by
  apply generate_same_of_congruence 5 0
  · intro H hn
    rcases five_inside hG H hn with he|he <;> simp only [he] <;> decide
  · have h := five_count hG
    dsimp
    rw [zero_dvd_iff]
    exact (Nat.sub_pos_of_lt (by
      have hm := Nat.mul_le_mul_left (Nat.card (Sylow 5 G)) h
      omega)).ne'

lemma gen23 : Generates G 2 3 := by
  apply generate_of_congruence 2 3 4
  · intro H hn
    by_cases h2 : (inside 2 H).card = 0
    · rw [h2, zero_mul]; exact dvd_zero _
    rcases three_inside hG H hn with h3|h3|h3
    · rw [h3, mul_zero]; exact dvd_zero _
    · have ha := (inside_restrictions (card_pos.mp (Nat.pos_of_ne_zero h2))).2.2
      have hb := (inside_restrictions (card_pos.mp (show 0 < (inside 3 H).card by omega))).2.2
      have hc := unique_inside_bound h3
      rw [hG, part_two] at ha
      rw [hG, part_three] at hb
      rw [three_count hG, hG] at hc
      have := Nat.card_pos (α := H)
      omega
    · rw [h3]; exact dvd_mul_left _ _
  · rw [two_count hG, three_count hG]
    decide

lemma gen_with_five {s : ℕ} [Fact s.Prime] (hs : s = 2 ∨ s = 3) : Generates G s 5 := by
  let P : Sylow s G := default
  let Q : Sylow 5 G := default
  refine ⟨P,Q,?_⟩
  by_contra hn
  let H := (P : Subgroup G) ⊔ (Q : Subgroup G)
  have ha := card_dvd_of_le (show (P : Subgroup G) ≤ H from le_sup_left)
  have hb := card_dvd_of_le (show (Q : Subgroup G) ≤ H from le_sup_right)
  rw [P.card_eq_multiplicity, hG] at ha
  rw [Q.card_eq_multiplicity, hG, part_five] at hb
  have := proper_size hG H hn
  have hpos := Nat.card_pos (α := H)
  rcases hs with e|e
  · rw [e, part_two] at ha
    omega
  · rw [e, part_three] at ha
    omega

/-- All pairs of primes, including equal ones, for every simple group of order 60. -/
theorem order_sixty (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hd : p ∣ Nat.card G) (he : r ∣ Nat.card G) :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  have primes : ∀ l : ℕ, l.Prime → l ∣ Nat.card G → l = 2 ∨ l = 3 ∨ l = 5 := by
    intro l hl h
    rw [hG, show 60 = 2 * 2 * 3 * 5 by decide] at h
    simp only [hl.dvd_mul, Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 5)] at h
    tauto
  have h25 : Generates G 2 5 := gen_with_five hG (Or.inl rfl)
  have h35 : Generates G 3 5 := gen_with_five hG (Or.inr rfl)
  rcases primes p hp hd with rfl|rfl|rfl <;> rcases primes r hr he with rfl|rfl|rfl
  · exact gen22 hG
  · exact gen23 hG
  · exact h25
  · exact (gen23 hG).swap
  · exact gen33 hG
  · exact h35
  · exact h25.swap
  · exact h35.swap
  · exact gen55 hG

end Sixty

end
end SylowGeneration

#print axioms SylowGeneration.inside_card
#print axioms SylowGeneration.generate_of_squares
#print axioms SylowGeneration.generate_of_congruence
#print axioms SylowGeneration.generate_same_of_congruence
#print axioms SylowGeneration.two_count
#print axioms SylowGeneration.three_count
#print axioms SylowGeneration.five_count
#print axioms SylowGeneration.abelian_simple
#print axioms SylowGeneration.order_sixty

/-
A combinatorial bound for the character argument in solution.md.
Entries are integers so that subtraction is ordinary subtraction.
-/

namespace SylowTransport
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

private lemma heavy (u v : I → ℤ) (a b : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, u i = a) (hb : ∑ i, v i = b)
    (cap : ∀ i, 2 * (u i + v i) ≤ a + b) (k : I) (hk : a < 2 * u k) :
    2 * ∑ i, u i * v i < a * b := by
  classical
  have urest := add_sum_erase univ u (mem_univ k)
  have vrest := add_sum_erase univ v (mem_univ k)
  have rest : ∑ i ∈ univ.erase k, u i * v i ≤ (a - u k) * (b - v k) := by
    rw [show a - u k = ∑ i ∈ univ.erase k, u i by linarith, sum_mul]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hu i)
    have ht := single_le_sum (f := v) (fun i _ => hv i) hi
    linarith
  have hk' : 2 * v k < b := by linarith [cap k]
  have hprod := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hk')
  rw [← add_sum_erase univ (fun i => u i * v i) (mem_univ k)]
  nlinarith

/-- Compare one column to all other columns together, including the equality case. -/
theorem split_bound (u v : I → ℤ) (a b : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, u i = a) (hb : ∑ i, v i = b)
    (cap : ∀ i, 2 * (u i + v i) ≤ a + b) (pa : 0 < a) (pb : 0 < b) :
    2 * ∑ i, u i * v i ≤ a * b ∧
      ((∃ k, 0 < u k + v k ∧ 2 * (u k + v k) < a + b) →
        2 * ∑ i, u i * v i < a * b) := by
  by_cases hx : ∃ i, a < 2 * u i
  · obtain ⟨k,hk⟩ := hx
    have h := heavy u v a b hu hv ha hb cap k hk
    exact ⟨h.le, fun _ => h⟩
  by_cases hy : ∃ i, b < 2 * v i
  · obtain ⟨k,hk⟩ := hy
    have h := heavy v u b a hv hu hb ha (by intro i; linarith [cap i]) k hk
    rw [mul_comm b, show (∑ i, v i * u i) = ∑ i, u i * v i from
      sum_congr rfl fun i _ => mul_comm _ _] at h
    exact ⟨h.le, fun _ => h⟩
  push Not at hx hy
  have x (i : I) : 2 * (u i * v i) ≤ a * v i := by
    nlinarith [mul_le_mul_of_nonneg_right (hx i) (hv i)]
  have y (i : I) : 2 * (u i * v i) ≤ u i * b := by
    nlinarith [mul_le_mul_of_nonneg_left (hy i) (hu i)]
  constructor
  · rw [← hb, mul_sum, mul_sum]
    exact sum_le_sum fun i _ => x i
  rintro ⟨k,hk,hs⟩
  by_cases h : 0 < v k ∧ 2 * u k < a
  · rw [← hb, mul_sum, mul_sum]
    apply sum_lt_sum (fun i _ => x i)
    exact ⟨k, mem_univ _, by nlinarith [mul_lt_mul_of_pos_right h.2 h.1]⟩
  have h' : 0 < u k ∧ 2 * v k < b := by
    specialize hx k
    specialize hy k
    have := hu k
    have := hv k
    omega
  rw [← ha, mul_sum, sum_mul]
  apply sum_lt_sum (fun i _ => y i)
  exact ⟨k, mem_univ _, by nlinarith [mul_lt_mul_of_pos_left h'.2 h'.1]⟩

/-- The number of ordered pairs in the same row and different columns is at most
half the number in different columns. Strictness holds if the rows are not two halves. -/
theorem transport [Nonempty J] (w : I → J → ℤ) (m : I → ℤ) (c : J → ℤ) (n : ℤ)
    (pos : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j = m i)
    (col : ∀ j, ∑ i, w i j = c j) (total : ∑ i, m i = n)
    (cap : ∀ i, 2 * m i ≤ n) (proper : ∀ j, 0 < c j ∧ c j < n) :
    2 * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) ≤ n ^ 2 - ∑ j, c j ^ 2 ∧
      ((∃ i, 0 < m i ∧ 2 * m i < n) →
        2 * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) < n ^ 2 - ∑ j, c j ^ 2) := by
  have cols : ∑ j, c j = n := by
    simp_rw [← col]
    rw [sum_comm]
    simpa only [row] using total
  have bound (j : J) := split_bound (fun i => w i j) (fun i => m i - w i j)
    (c j) (n - c j) (fun i => pos i j)
    (by intro i; exact sub_nonneg.mpr ((single_le_sum (f := w i)
      (fun k _ => pos i k) (mem_univ j)).trans_eq (row i))) (col j)
    (by rw [sum_sub_distrib, total, col])
    (by intro i; linarith [cap i]) (proper j).1 (sub_pos.mpr (proper j).2)
  have left : 2 * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) =
      ∑ j, 2 * ∑ i, w i j * (m i - w i j) := by
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, row, pow_two]
  have right : n ^ 2 - ∑ j, c j ^ 2 = ∑ j, c j * (n - c j) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, cols, pow_two]
  rw [left, right]
  have hle := fun j (_ : j ∈ (univ : Finset J)) => (bound j).1
  refine ⟨sum_le_sum hle, ?_⟩
  rintro ⟨i,hi,hcap⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact sum_lt_sum hle ⟨j, mem_univ _, (bound j).2 ⟨i, by linarith, by linarith⟩⟩

/-- A version with an arbitrary upper bound M on the row sizes. -/
theorem split_general (u v : I → ℤ) (a b M : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, u i = a) (hb : ∑ i, v i = b)
    (cap : ∀ i, u i + v i ≤ M) (pa : 0 < a) (pb : 0 < b) :
    (a+b) * ∑ i, u i * v i ≤ M * (a * b) ∧
      ((∃ k, 0 < u k + v k ∧ u k + v k < M) →
        (a+b) * ∑ i, u i * v i < M * (a * b)) := by
  let f := fun i => b^2 * u i + a^2 * v i
  have aux (i : I) : (a+b)^2 * (u i * v i) ≤ (u i + v i) * f i := by
    dsimp [f]
    nlinarith only [sq_nonneg (b*u i - a*v i)]
  have fpos (i : I) : 0 ≤ f i := add_nonneg
    (mul_nonneg (sq_nonneg b) (hu i)) (mul_nonneg (sq_nonneg a) (hv i))
  have point (i : I) (_ : i ∈ (univ : Finset I)) :
      (a+b)^2 * (u i * v i) ≤ M * f i :=
    (aux i).trans (mul_le_mul_of_nonneg_right (cap i) (fpos i))
  have left : (a+b) * ((a+b) * ∑ i, u i * v i) =
      ∑ i, (a+b)^2 * (u i * v i) := by rw [← mul_assoc, ← pow_two, mul_sum]
  have right : (a+b) * (M * (a * b)) = ∑ i, M * f i := by
    dsimp [f]
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ha, hb]
    ring
  have h := add_pos pa pb
  constructor
  · apply le_of_mul_le_mul_left _ h
    rw [left, right]
    exact sum_le_sum point
  rintro ⟨k,hk,hl⟩
  have fp : 0 < f k := by
    have ha2 : 0 < a^2 := pow_pos pa _
    have hb2 : 0 < b^2 := pow_pos pb _
    rcases (hu k).eq_or_lt with he|hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hb2.le (hu k))
        (mul_pos ha2 (by linarith))
    exact add_pos_of_pos_of_nonneg (mul_pos hb2 hp) (mul_nonneg ha2.le (hv k))
  apply lt_of_mul_lt_mul_left _ h.le
  rw [left, right]
  exact sum_lt_sum point ⟨k, mem_univ _, (aux k).trans_lt (mul_lt_mul_of_pos_right hl fp)⟩

theorem transport_general [Nonempty J] (w : I → J → ℤ) (m : I → ℤ) (c : J → ℤ) (n M : ℤ)
    (pos : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j = m i)
    (col : ∀ j, ∑ i, w i j = c j) (total : ∑ i, m i = n)
    (cap : ∀ i, m i ≤ M) (proper : ∀ j, 0 < c j ∧ c j < n) :
    n * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) ≤ M * (n ^ 2 - ∑ j, c j ^ 2) ∧
      ((∃ i, 0 < m i ∧ m i < M) →
        n * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) < M * (n ^ 2 - ∑ j, c j ^ 2)) := by
  have cols : ∑ j, c j = n := by
    simp_rw [← col]
    rw [sum_comm]
    simpa only [row] using total
  have bound (j : J) := split_general (fun i => w i j) (fun i => m i - w i j)
    (c j) (n - c j) M (fun i => pos i j)
    (by intro i; exact sub_nonneg.mpr ((single_le_sum (f := w i)
      (fun k _ => pos i k) (mem_univ j)).trans_eq (row i))) (col j)
    (by rw [sum_sub_distrib, total, col])
    (by intro i; linarith [cap i]) (proper j).1 (sub_pos.mpr (proper j).2)
  have left : n * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) =
      ∑ j, (c j + (n - c j)) * ∑ i, w i j * (m i - w i j) := by
    simp_rw [add_sub_cancel]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, row, pow_two]
  have right : M * (n ^ 2 - ∑ j, c j ^ 2) = ∑ j, M * (c j * (n - c j)) := by
    rw [← mul_sum]
    congr 1
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, cols, pow_two]
  rw [left, right]
  have hle := fun j (_ : j ∈ (univ : Finset J)) => (bound j).1
  refine ⟨sum_le_sum hle, ?_⟩
  rintro ⟨i,hi,hcap⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact sum_lt_sum hle ⟨j, mem_univ _, (bound j).2 ⟨i, by linarith, by linarith⟩⟩

end SylowTransport

#print axioms SylowTransport.split_bound
#print axioms SylowTransport.transport
#print axioms SylowTransport.transport_general

/- Group-theoretic deductions used in the class product arguments. -/
namespace SylowProducts

open Finset Subgroup
open scoped Classical

theorem odd_fixed {α : Type} [Finite α] (T : Finset α) (f : α → α)
    (stable : ∀ x ∈ T, f x ∈ T) (inv : Function.Involutive f)
    (odd : Odd T.card) : ∃ x ∈ T, f x = x := by
  by_contra! none
  let := Fintype.ofFinite α
  let idx := Fintype.equivFin α
  let P := fun x => idx x < idx (f x)
  have hcard : (T.filter P).card = (T.filter (fun x => ¬ P x)).card := by
    apply card_bij (fun x _ => f x)
    · intro x hx
      obtain ⟨ht,hx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨stable x ht, ?_⟩
      dsimp [P] at *
      rw [inv x]
      exact not_lt.mpr hx.le
    · exact fun _ _ _ _ h => inv.injective h
    · intro x hx
      obtain ⟨ht,hx⟩ := mem_filter.mp hx
      refine ⟨f x, mem_filter.mpr ⟨stable x ht, ?_⟩, inv x⟩
      dsimp [P] at *
      rw [inv x]
      exact lt_of_le_of_ne (not_lt.mp hx) (fun e => none x ht (idx.injective e))
  have hc := card_filter_add_card_filter_not (s := T) P
  obtain ⟨k,hk⟩ := odd
  omega

variable {G : Type} [Group G] [Finite G] {p r : ℕ}

noncomputable def factorizations (A B : Set G) (z : G) : Finset (G × G) :=
  (Set.toFinite {t : G × G | t.1 ∈ A ∧ t.2 ∈ B ∧ t.1 * t.2 = z}).toFinset

@[simp] lemma mem_factorizations {A B : Set G} {z : G} {t : G × G} :
    t ∈ factorizations A B z ↔ t.1 ∈ A ∧ t.2 ∈ B ∧ t.1 * t.2 = z := by
  simp [factorizations]

/-- Odd class coefficients descend to the fixed points of an involution. -/
theorem descend {A B : Set G} {z : G} (σ : G ≃* G) (inv : Function.Involutive σ)
    (hA : ∀ x ∈ A, σ x ∈ A) (hB : ∀ y ∈ B, σ y ∈ B) (hz : σ z = z)
    (odd : Odd (factorizations A B z).card) :
    ∃ x ∈ A, ∃ y ∈ B, x * y = z ∧ σ x = x ∧ σ y = y := by
  let f := fun t : G × G => (σ t.1, σ t.2)
  have hf : Function.Involutive f := by
    rintro ⟨x,y⟩
    simp only [f, inv x, inv y]
  have hs : ∀ t ∈ factorizations A B z, f t ∈ factorizations A B z := by
    intro t ht
    obtain ⟨ha,hb,he⟩ := mem_factorizations.mp ht
    exact mem_factorizations.mpr ⟨hA _ ha,hB _ hb, by
      dsimp [f]
      rw [← map_mul,he,hz]⟩
  obtain ⟨t,ht,he⟩ := odd_fixed _ f hs hf odd
  obtain ⟨ha,hb,hz⟩ := mem_factorizations.mp ht
  exact ⟨t.1,ha,t.2,hb,hz,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- Lift any two suitable prime-power subgroups. Local exclusions may use the full
orders of the eventual Sylows, or the fact that they contain the given subgroups. -/
theorem from_overgroups {U V : Subgroup G} {z : G}
    (hu : IsPGroup p U) (hv : IsPGroup r V) (hz : z ∈ U ⊔ V)
    (avoid : ∀ M : Subgroup G, IsCoatom M → z ∈ M →
       ¬ (U ≤ M ∧ V ≤ M ∧ p ^ (Nat.card G).factorization p ∣ Nat.card M ∧
          r ^ (Nat.card G).factorization r ∣ Nat.card M))
    [Fact p.Prime] [Fact r.Prime] :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  obtain ⟨P,hP⟩ := hu.exists_le_sylow
  obtain ⟨R,hR⟩ := hv.exists_le_sylow
  refine ⟨P,R,?_⟩
  by_contra h
  obtain ⟨M,hm,hM⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
  obtain ⟨h1,h2⟩ := sup_le_iff.mp hM
  have huM := hP.trans h1
  have hvM := hR.trans h2
  exact avoid M hm ((sup_le huM hvM) hz)
    ⟨huM,hvM, P.card_eq_multiplicity ▸ card_dvd_of_le h1,
      R.card_eq_multiplicity ▸ card_dvd_of_le h2⟩

/-- A product with a prime missing from every maximal overgroup. -/
theorem missing_prime {x y : G} (hx : orderOf x = p) (hy : orderOf y = r)
    (avoid : ∀ M : Subgroup G, IsCoatom M → x * y ∈ M → ¬ p ∣ Nat.card M) :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  have aux {z : G} {q : ℕ} (h : orderOf z = q) : ∃ P : Sylow q G, z ∈ P := by
    have hc : Nat.card (zpowers z) = q ^ 1 := by rw [Nat.card_zpowers,h,pow_one]
    obtain ⟨P,hP⟩ := (IsPGroup.of_card hc).exists_le_sylow
    exact ⟨P, hP (mem_zpowers z)⟩
  obtain ⟨P,hP⟩ := aux hx
  obtain ⟨R,hR⟩ := aux hy
  refine ⟨P,R,?_⟩
  by_contra h
  obtain ⟨M,hm,hM⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
  obtain ⟨h1,h2⟩ := sup_le_iff.mp hM
  exact avoid M hm (M.mul_mem (h1 hP) (h2 hR)) (hx ▸ M.orderOf_dvd_natCard (h1 hP))

end SylowProducts

#print axioms SylowProducts.descend
#print axioms SylowProducts.from_overgroups
#print axioms SylowProducts.missing_prime
