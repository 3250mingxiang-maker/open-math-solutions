import FormalConjecturesUtil

/-! Rational bounds and the final weighted Hall step in unitary_fields.md.
The finite sets of labels on the two sides need not be equal. -/
namespace Kourovka.«19.12».UnitaryFields
open Finset

/-- Sufficient two-sided condition for every weighted Hall test. -/
theorem majority {L R : Type*} [DecidableEq L] [DecidableEq R]
    (A : Finset L) (B : Finset R) (a : L → ℚ) (b : R → ℚ)
    (E : L → R → Prop) [∀ x y, Decidable (E x y)]
    (ha : ∀ x ∈ A, 0 ≤ a x) (hb : ∀ y ∈ B, 0 ≤ b y)
    (bal : ∑ x ∈ A, a x = ∑ y ∈ B, b y)
    (hL : ∀ x ∈ A, ∑ y ∈ B, b y < 2 * ∑ y ∈ B.filter (E x), b y)
    (hR : ∀ y ∈ B, ∑ x ∈ A, a x < 2 * ∑ x ∈ A.filter (fun x => E x y), a x)
    (S : Finset L) (T : Finset R) (hs : S ⊆ A)
    (he : ∀ x ∈ S, ∀ y ∈ B, E x y → y ∈ T) (ht : T ⊆ B) :
    ∑ x ∈ S, a x ≤ ∑ y ∈ T, b y := by
  by_cases h : S.Nonempty
  · by_cases h' : B ⊆ T
    · have := sum_le_sum_of_subset_of_nonneg hs (f := a) (fun i hi _ => ha i hi)
      rw [Subset.antisymm ht h', ← bal]
      exact this
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy,hy'⟩ := not_subset.mp h'
    have h₁ : B.filter (E x) ⊆ T := by
      intro z hz
      obtain ⟨hz,hex⟩ := mem_filter.mp hz
      exact he x hx z hz hex
    have h₂ : A.filter (fun u => E u y) ⊆ A \ S := by
      intro u hu
      obtain ⟨hu,hey⟩ := mem_filter.mp hu
      exact mem_sdiff.mpr ⟨hu,fun hu' => hy' (he u hu' y hy hey)⟩
    have h₃ := sum_le_sum_of_subset_of_nonneg h₁ (f := b) (fun i hi _ => hb i (ht hi))
    have h₄ := sum_le_sum_of_subset_of_nonneg h₂ (f := a)
      (fun i hi _ => ha i (mem_sdiff.mp hi).1)
    have h₅ := sum_sdiff hs (f := a)
    linarith [hL x (hs hx), hR y hy]
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
  exact sum_nonneg fun i hi => hb i (ht hi)

/-- Markov truncation and the two moment errors at the explicit field bound. -/
theorem truncate (q B C T G : ℚ) (hq : 65536 ≤ q) (hb : 0 ≤ B)
    (hc : (1-5/q)*B ≤ C) (ht : T ≤ 22*B/q) (hg : C-128*T ≤ G) :
    19/20*B ≤ G := by
  have h : 0 < q := by linarith
  have h₁ : (19:ℚ)/20 ≤ 1-2821/q := by field_simp; linarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ hb
  linarith only [hc, ht, hg, h₂,
    show (1-2821/q)*B = (1-5/q)*B - 128*(22*B/q) by ring]

theorem typical (q t : ℚ) (hq : 65536 ≤ q) (ht : t ≤ 1/128) :
    (9:ℚ)/10 ≤ (19/20)*(1-t) ∧ 1+176/q ≤ (11:ℚ)/10 ∧
    6496/q < (1:ℚ)/10 := by
  have h : 0 < q := by linarith
  refine ⟨by linarith,?_,?_⟩ <;> field_simp <;> linarith

theorem receipts (q p c : ℚ) (hq : 65536 ≤ q)
    (hp : p ≤ 128/961 ∨ p ≤ 1/100) (hc : c ≤ 128/q) : p+c < 1/6 := by
  have h : 0 < q := by linarith
  have ha : 128/q ≤ (1:ℚ)/512 := by field_simp; linarith
  rcases hp with h₁ | h₁ <;> linarith

theorem root (N size cap mass : ℚ) (hn : 0 < N) (hs : 9/10*N ≤ size)
    (hc : 1-1/6-1/10 ≤ cap) (hm : mass ≤ 11/10*N) :
    mass < 2 * (size*cap) := by
  have he := mul_le_mul_of_nonneg_left (show 7/10 ≤ cap by linarith)
    (show 0 ≤ size by linarith)
  linarith

#print axioms majority
#print axioms truncate
#print axioms typical
#print axioms receipts
#print axioms root
end Kourovka.«19.12».UnitaryFields

