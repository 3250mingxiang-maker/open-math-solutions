import FormalConjecturesUtil

/-!
Algebraic part of the second discharging, on a finite period.
Each incidence is a face with one of its six sides. Incidences are
never merged, including in short periods. The score mean, first
local floor, low-neighbor test, and active-face inequality are inputs.
The finite enumerations establishing those inputs are external.
-/

namespace HexagonalCharge

abbrev Side := Fin 6

def highPayment (e : ℤ) : ℤ :=
  if 5368204 ≤ e then e - 481604 else 0

lemma high_nonneg (e : ℤ) : 0 ≤ highPayment e := by
  unfold highPayment
  split <;> omega

def share (w : ℤ) (s : Finset Side) (i : Side) : ℤ :=
  if i ∈ s then w / (s.card : ℤ) else 0

lemma share_nonneg {w : ℤ} (hw : 0 ≤ w) (s : Finset Side) (i : Side) :
    0 ≤ share w s i := by
  unfold share
  split
  · exact Int.ediv_nonneg hw (by positivity)
  · exact le_rfl

theorem share_bound {w : ℤ} (hw : 0 ≤ w) (s : Finset Side) :
    ∑ i, share w s i ≤ w := by
  have h : ∑ i, share w s i = (s.card : ℤ) * (w / (s.card : ℤ)) := by
    simp [share]
  rw [h, mul_comm]
  by_cases hs : (s.card : ℤ) = 0
  · simpa [hs] using hw
  · exact Int.ediv_mul_le w hs

variable {V : Type} [Fintype V]

def sent (p : V × Side → ℤ) (x : V) : ℤ := ∑ i, p (x,i)

def received (rev : Equiv.Perm (V × Side)) (p : V × Side → ℤ) (x : V) : ℤ :=
  ∑ i, p (rev (x,i))

theorem conserved (rev : Equiv.Perm (V × Side)) (p : V × Side → ℤ) :
    ∑ x, received rev p x = ∑ x, sent p x := by
  have h : (∑ z, p (rev z)) = ∑ z, p z := Equiv.sum_comp rev p
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

theorem cancellation (rev : Equiv.Perm (V × Side)) (p : V × Side → ℤ)
    (hp : ∀ z, p (rev z) = -p z) : ∑ x, sent p x = 0 := by
  have h : (∑ z, p (rev z)) = ∑ z, p z := Equiv.sum_comp rev p
  simp_rw [hp] at h
  rw [Finset.sum_neg_distrib] at h
  have hz : ∑ z, p z = 0 := by omega
  rw [Fintype.sum_prod_type] at hz
  exact hz

/-- The two orientations of the raw face charge have the same selected
count m. Combine their vertex tables into a single incidence function r
and their edge tables into a single incidence function phi. The two
permutations a,b visit the other two faces at each vertex. -/
def paired (m : V → ℤ) (r phi : V × Side → ℤ)
    (a b : Equiv.Perm (V × Side)) (x : V) : ℤ :=
  2 * (3 * 66220 * (55 * m x - 6 * 23) - 3 * 9240) +
  (2 * sent r x - received a r x - received b r x) + 3 * sent phi x

def excess (m : V → ℤ) (r phi p : V × Side → ℤ)
    (a b : Equiv.Perm (V × Side)) (sh : Fin 7 → Equiv.Perm V) (x : V) : ℤ :=
  (∑ j, paired m r phi a b (sh j x)) + sent p x - 1381796

/-- Algebra of the first score. U counts selected vertices. The inputs
include the incidence count and antisymmetry of both payment tables. -/
theorem first_mean (m : V → ℤ) (r phi p : V × Side → ℤ)
    (a b rev : Equiv.Perm (V × Side)) (sh : Fin 7 → Equiv.Perm V)
    (U : ℤ) (d : ℝ) (hm : ∑ x, m x = 3 * U)
    (hd : (U : ℝ) = 2 * Fintype.card V * d)
    (hphi : ∀ z, phi (rev z) = -phi z) (hp : ∀ z, p (rev z) = -p z) :
    ((∑ x, excess m r phi p a b sh x : ℤ) : ℝ) =
      Fintype.card V * (917809200 * (d - 18 / 43) - 1381796) := by
  have pair_sum : ∑ x, paired m r phi a b x =
      2 * (3 * 66220 * (55 * (3 * U) - (Fintype.card V : ℤ) * (6 * 23)) -
        (Fintype.card V : ℤ) * (3 * 9240)) := by
    simp only [paired, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hm, conserved, cancellation rev phi hphi,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have copies : (∑ x, ∑ j, paired m r phi a b (sh j x)) =
      7 * ∑ x, paired m r phi a b x := by
    rw [Finset.sum_comm]
    have h (j : Fin 7) : (∑ x, paired m r phi a b (sh j x)) =
        ∑ x, paired m r phi a b x := Equiv.sum_comp (sh j) _
    simp [h]
  simp only [excess, Finset.sum_add_distrib, Finset.sum_sub_distrib, copies, pair_sum,
    cancellation rev p hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [hd]
  ring



def first (e : V → ℤ) (z : V × Side) : ℤ := highPayment (e z.1)

def balance (rev : Equiv.Perm (V × Side)) (e : V → ℤ) (x : V) : ℤ :=
  6 * e x + (received rev (first e) x - sent (first e) x)

def second (rev : Equiv.Perm (V × Side)) (e : V → ℤ)
    (recipients : V → Finset Side) (z : V × Side) : ℤ :=
  share (balance rev e z.1 - 2889624) (recipients z.1) z.2

omit [Fintype V] in
theorem inactive_balance (rev : Equiv.Perm (V × Side)) (e : V → ℤ) (x : V)
    (he : 0 ≤ e x)
    (hn : e x < 5368204 → ∃ i, 5368204 ≤ e (rev (x,i)).1) :
    2889624 ≤ balance rev e x := by
  have hout : sent (first e) x = 6 * highPayment (e x) := by
    simp [sent, first]
  have nn (i : Side) : 0 ≤ first e (rev (x,i)) := high_nonneg _
  unfold balance
  rw [hout]
  by_cases h : 5368204 ≤ e x
  · have hi : 0 ≤ received rev (first e) x :=
      Finset.sum_nonneg (fun i _ => nn i)
    simp only [highPayment, h, ↓reduceIte]
    omega
  · obtain ⟨i,hi⟩ := hn (by omega)
    have ha : first e (rev (x,i)) ≤ received rev (first e) x :=
      Finset.single_le_sum (f := fun j => first e (rev (x,j))) (fun j _ => nn j)
        (Finset.mem_univ i)
    have hb : first e (rev (x,i)) = e (rev (x,i)).1 - 481604 := by
      simp [first, highPayment, hi]
    simp only [highPayment, h, ↓reduceIte]
    omega

/-- On any finite set of faces, the active inequalities and the local
conditions on inactive faces suffice for the required mean excess. -/
theorem total_excess (rev : Equiv.Perm (V × Side)) (e : V → ℤ)
    (active : V → Prop) (r : V → Finset Side) (p : V × Side → ℤ)
    (he : ∀ x, 0 ≤ e x)
    (hn : ∀ x, ¬ active x → e x < 5368204 → ∃ i, 5368204 ≤ e (rev (x,i)).1)
    (hr : ∀ x, active x → r x = ∅)
    (hz : ∀ x, ¬ active x → ∀ i, p (x,i) = 0)
    (hp : ∀ z, p (rev z) = -p z)
    (ha : ∀ x, active x →
      2889624 ≤ balance rev e x + received rev (second rev e r) x + sent p x) :
    481604 * (Fintype.card V : ℤ) ≤ ∑ x, e x := by
  let q := second rev e r
  have fund (x : V) (h : ¬ active x) : 0 ≤ balance rev e x - 2889624 :=
    sub_nonneg.mpr (inactive_balance rev e x (he x) (hn x h))
  have qzero (x : V) (hx : active x) (i : Side) : q (x,i) = 0 := by
    simp [q, second, hr x hx, share]
  have qpos (z : V × Side) : 0 ≤ q z := by
    obtain ⟨x,i⟩ := z
    by_cases hx : active x
    · exact le_of_eq (qzero x hx i).symm
    · exact share_nonneg (fund x hx) (r x) i
  have hpoint (x : V) : 2889624 ≤ balance rev e x +
      (received rev q x - sent q x) + sent p x := by
    by_cases hx : active x
    · have hs : sent q x = 0 := by simp [sent, qzero x hx]
      rw [hs, sub_zero]
      exact ha x hx
    · have hs : sent q x ≤ balance rev e x - 2889624 :=
        share_bound (fund x hx) (r x)
      have hi : 0 ≤ received rev q x :=
        Finset.sum_nonneg (fun i _ => qpos (rev (x,i)))
      have h0 : sent p x = 0 := by simp [sent, hz x hx]
      omega
  have h : (∑ _x : V, (2889624 : ℤ)) ≤ ∑ x, (balance rev e x +
      (received rev q x - sent q x) + sent p x) :=
    Finset.sum_le_sum (fun x _ => hpoint x)
  simp only [balance, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    conserved, sub_self, add_zero, cancellation rev p hp, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  omega

/-- Numerical conversion of the integer excess to the cell fraction. -/
theorem mean_to_fraction (N : ℕ) (hN : 0 < N) (E : ℤ) (d : ℝ)
    (he : 481604 * (N : ℤ) ≤ E)
    (hm : (E : ℝ) = N * (917809200 * (d - 18 / 43) - 1381796)) :
    53 / 126 ≤ d := by
  have h : (481604 : ℝ) * N ≤ E := by exact_mod_cast he
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hm, mul_comm (481604 : ℝ)] at h
  have h' := le_of_mul_le_mul_left h pos
  linarith

#print axioms share_bound
#print axioms inactive_balance
#print axioms first_mean
#print axioms total_excess
#print axioms mean_to_fraction

end HexagonalCharge
