import FormalConjecturesUtil

/-! Arithmetic for the all-degree short-list lemma in Section 7.
The graph-theoretic inputs are hypotheses. The real variables allow a relaxation
of the integer parameters except where an integrality condition is indicated. -/

namespace DiamondLists

/-- There must be a universal edge when the complement is disconnected. -/
theorem singletonBound (d b Q : ℝ) (hd : 16 ≤ d)
    (hb : 5*b < 2*(d-2)) (hQ : Q ≤ d^2/16) :
    3*(Q+b) < d*(d+1)/2-b := by
  nlinarith [sq_nonneg (d-16)]

/-- First reduce p to fewer than four, then force r > p. -/
theorem positiveExcess (d p r q b : ℝ) (hd : 16 ≤ d) (hp : 1 ≤ p)
    (hp' : p ≤ d) (hr : r ≤ d/2-1) (hq : q ≤ d^2/16)
    (hqp : q ≤ r*p) (hb : 5*b < 2*(d-2))
    (he : p*(2*d+1-p) ≤ 3*q+5*b) : p < 4 ∧ p < r := by
  have hpd : p < d/4 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*d+1-p-d/4 by linarith),
      sq_nonneg (d-16)]
  have hbound : p*(d/2+4-p) < 2*d-4 := by
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ p by linarith)]
  have hps : p < 4 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ d/2-p by linarith)]
  refine ⟨hps, ?_⟩
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ p by linarith),
    mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*d-3-4*p by linarith)]

/-- The number of low vertices is large. The disjunction records integer p. -/
theorem lowCount (d p r v : ℝ) (hd : 16 ≤ d) (hp : p = 1 ∨ 2 ≤ p)
    (hp' : p ≤ 3) (hr : 2 ≤ r)
    (hv : r*(d+1-p-v) ≤ 3*r*p+(2-p)*d-4) : d/2-3 ≤ v := by
  by_contra! h
  rcases hp with hp|hp
  · subst p
    nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (show 0 ≤ d-3-v by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ d+1-4*p-v by linarith),
      mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ d by linarith)]

/-- All pairs of low vertices would be missing from the universal edges. -/
theorem lowPairs (d p v : ℝ) (hd : 16 ≤ d) (hp : 1 ≤ p) (hp' : p ≤ 3)
    (hv : d/2-3 ≤ v) :
    2*d-4-p*(d/2+4-p) < v*(v-1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v+d/2-4 by linarith),
    mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ d/2+3-p by linarith),
    sq_nonneg (d-16)]

/-- The matching endpoints and the remaining clique force many missing pairs. -/
theorem matchingCount (d s h : ℝ) (hh : h = 0 ∨ h = 1 ∨ 2 ≤ h) :
    d-1 ≤ s + 2*(s*(s-1)/2) + h*(h-1)/2 + (d+1-2*s-h) := by
  rcases hh with h0|h1|h2
  · subst h
    nlinarith [sq_nonneg (s-1)]
  · subst h
    nlinarith [sq_nonneg (s-1)]
  · nlinarith [sq_nonneg (s-1), mul_nonneg (show 0 ≤ h-1 by linarith)
      (show 0 ≤ h-2 by linarith)]

/-- A vertex of maximum possible selected degree gives a contradiction
when the set of universal endpoints has more than d+1 vertices. -/
theorem outsideSlack (d b q r z : ℝ) (hq : q ≤ 0) (hb : 5*b < 2*(d-2))
    (hr : 1 ≤ r) (hz : 0 ≤ z) (hint : z ≤ 2*r+1 ∨ 2*r+2 ≤ z) :
    -2*q-r*(r+1) < d-r-z-5*(q+b)/2 + z*max 0 (z-2*r-1) := by
  rcases hint with h|h
  · nlinarith [sq_nonneg (r-1), mul_nonneg hz (le_max_left (0 : ℝ) (z-2*r-1))]
  · have h1 : 1 ≤ max 0 (z-2*r-1) := le_trans (by linarith) (le_max_right _ _)
    nlinarith [sq_nonneg (r-1), mul_le_mul_of_nonneg_left h1 hz]

#print axioms singletonBound
#print axioms positiveExcess
#print axioms lowCount
#print axioms lowPairs
#print axioms matchingCount
#print axioms outsideSlack

end DiamondLists

