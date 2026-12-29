import FormalConjecturesUtil

/-! Additional numerical and double-counting certificates for rainbow diamonds.
The original theorem is not claimed here. -/

namespace DiamondRoundTwo

def hit (a b : ℕ) : ℕ := if 3 ≤ a + b then 1 else 0

/-- A selected edge can give a positive contribution to the weighted sum on
a three-edge path only when it meets the two end stars at least three times. -/
theorem pathPointwise (a b c d : ℕ) (_ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2)
    (hd : d ≤ 2) (had : a + d ≤ 2) :
    hit a b + 2 * hit b c + hit c d ≤ b + c := by
  unfold hit
  split_ifs <;> omega

/-- A three-edge path all of whose closed conflict counts exceed K forces
some selected edge to have at least three incidences with the end stars. -/
theorem pathOverlap {ι : Type*} (F : Finset ι) (a b c d : ι → ℕ) (K : ℕ)
    (h2 : ∀ i ∈ F, a i ≤ 2 ∧ b i ≤ 2 ∧ c i ≤ 2 ∧ d i ≤ 2)
    (hab : K < ∑ i ∈ F, hit (a i) (b i))
    (hbc : K < ∑ i ∈ F, hit (b i) (c i))
    (hcd : K < ∑ i ∈ F, hit (c i) (d i))
    (hcap : (∑ i ∈ F, b i) + (∑ i ∈ F, c i) ≤ 4*K) :
    ∃ i ∈ F, 3 ≤ a i + d i := by
  by_contra! h
  have hsum : (∑ i ∈ F, (hit (a i) (b i) + 2 * hit (b i) (c i) +
        hit (c i) (d i))) ≤ ∑ i ∈ F, (b i + c i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hb,hc,hd⟩ := h2 i hi
    exact pathPointwise _ _ _ _ ha hb hc hd (by have := h i hi; omega)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  omega

/-- The minimum-charge argument on the two sides of a length-two path. -/
theorem sideBound (m n r j H ε : ℝ)
    (hm : H + j + ε ≤ m) (hn : m ≤ n) (hr : 0 ≤ r) (hj : 0 ≤ j)
    (he : 0 ≤ ε) (hh : 0 ≤ H) :
    7/8*H^2 + j*H ≤ (m+n)*r + max 0 (m-ε-r)*max 0 (H-2*r) := by
  by_cases h : 2*r ≤ H
  · rw [max_eq_right (by linarith : 0 ≤ m-ε-r), max_eq_right (by linarith : 0 ≤ H-2*r)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ n-m+2*ε) hr,
      mul_le_mul_of_nonneg_right hm hh, sq_nonneg (r-H/4)]
  · have hmn : 0 ≤ m+n := by linarith
    nlinarith [mul_nonneg (le_max_left 0 (m-ε-r)) (le_max_left 0 (H-2*r)),
      mul_le_mul_of_nonneg_left (show H ≤ 2*r by linarith) hmn,
      mul_le_mul_of_nonneg_right hm hh, mul_le_mul_of_nonneg_right hn hh,
      mul_nonneg he hh, sq_nonneg H]

/-- Normalized overlap needed at a closed conflict threshold above K + d^2/50. -/
theorem overlap445 (q j l : ℝ)
    (hq : 0 ≤ q) (hj : 0 ≤ j) (_hl : 0 ≤ l) (hl' : l ≤ 16/100)
    (hbase : 1/25 + l ≤ q*j)
    (hcharge : q+j-l < 445/1000 →
      7/8*(87/1000)^2 + j*(87/1000) ≤ 2*q*j-2/25) :
    445/1000 ≤ q+j-l := by
  by_contra! h
  have hsq : 4*(1/25+l) ≤ (445/1000+l)^2 := by
    nlinarith [sq_nonneg (q-j), mul_self_le_mul_self (add_nonneg hq hj)
      (show q+j ≤ 445/1000+l by linarith)]
  have hl₀ : l ≤ 13/1000 := by
    by_contra! ht
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hl')]
  nlinarith [hcharge h, mul_le_mul_of_nonneg_right
    (show q+j ≤ 458/1000 by linarith) hj, sq_nonneg (j-829/4000)]

/-- Three bounds for an edge of type x, with minimum deficit fraction l. -/
theorem localConstants (x l : ℝ) (_hx : 0 ≤ x) (hsmall : x ≤ 1/2) (hl : 0 ≤ l)
    (h : l*(1-x) < x-2*x^2-1/25) :
    x < 457/1000 ∧ x+l < 468/1000 ∧ l < 16/100 ∧
      x-2*x^2-1/25 < 3/8*(532/1000-x) := by
  have hb : 0 < x-2*x^2-1/25 := lt_of_le_of_lt (mul_nonneg hl (by linarith)) h
  have hx' : x < 457/1000 := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he)]
  have hxl : x+l < 468/1000 := by
    by_contra! he
    nlinarith [mul_nonneg (by linarith : 0 ≤ x+l-468/1000)
      (by linarith : 0 ≤ 1-x), sq_nonneg (x-617/1500)]
  have hl' : l < 16/100 := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (by linarith : 0 ≤ 457/1000-x),
      sq_nonneg (x-1/4)]
  refine ⟨hx',hxl,hl',?_⟩
  nlinarith [sq_nonneg (x-11/32)]

/-- Completing the square in the cut estimate. -/
theorem cutPolynomial (b a m e g : ℝ) :
    (b-e)*m + 7*m^2/8 - m/4 - 1/8 + 2*g ≤
    (b-a+m-e)*m - (a-2*a^2-2*g) := by
  nlinarith [sq_nonneg (a-(1+m)/4)]

/-- The scalar charge on a boundary appearance in the regular case.
Multiplying by b avoids dividing by the overlap. -/
theorem regularAppearance (x b : ℝ) (hx : 0 ≤ x) (ht : x ≤ 1/2)
    (hb : 1/4 ≤ b) :
    x*(1+8*b*min b (1-x)-4*b) ≤ b := by
  have hend : x*(1+8*(1-x)*(1-x)-4*(1-x)) ≤ 1-x := by
    nlinarith [mul_nonneg (show 0 ≤ 1-2*x by linarith) (sq_nonneg (1-2*x))]
  rcases le_total b (1-x) with h|h
  · rw [min_eq_left h]
    have hlin : 0 ≤ 1-2*x := by linarith
    have hprod : 0 ≤ 8*x*(b-1/4)*(1-x-b) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have hsum : 0 ≤ (b-1/4)*((1-x)-x*(1+8*(1-x)*(1-x)-4*(1-x))) +
          (1-x-b)*(1/4-x*(1+8*(1/4)*(1/4)-4*(1/4))) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    apply le_of_mul_le_mul_left _ (show 0 < 1-x-1/4 by linarith)
    linarith only [hsum, mul_nonneg hprod (show 0 ≤ 1-x-1/4 by linarith)]
  · rw [min_eq_right h]
    have hs : 0 ≤ 1-4*x+8*x^2 := by nlinarith [sq_nonneg (x-1/4)]
    linarith only [hend, mul_nonneg hs (sub_nonneg.mpr h)]

/-- Discharging the appearance bound after summing the root-edge inequalities. -/
theorem volumeSquare (P B f : ℝ) (hf : 0 < f) :
    B*P-8*B^2/f ≤ f*(P^2/32) := by
  field_simp
  nlinarith [sq_nonneg (16*B-f*P)]

#print axioms pathPointwise
#print axioms pathOverlap
#print axioms sideBound
#print axioms overlap445
#print axioms localConstants

#print axioms cutPolynomial
#print axioms regularAppearance
#print axioms volumeSquare

end DiamondRoundTwo
