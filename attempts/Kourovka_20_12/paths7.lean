/-
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests
/-!
Arithmetic and group calculations for the two-path alternative.
Here e and f count arrows in opposite directions, and q counts isolated
vertices other than the four protected doubles.
-/
@[expose] public section
namespace Kourovka.«20.12»

theorem two_paths_needed {r p q e : ℕ} (hr : r ≤ 3) (hp : 1 ≤ p)
    (hends : 2*p + q ≤ 2+r) (harrows : 8 ≤ e + 2*q)
    (hc : p = 1 → e = 0) : p = 2 ∧ q ≤ 1 ∧ 6 ≤ e := by
  omega

theorem both_directions {n l e : ℕ} (hn : n+l ≤ 18) (he : 6 ≤ e)
    (source : 2*(e-1)+1 ≤ n) (target : 2*(e-1)+1 ≤ l) : False := by
  omega

theorem only_three_spacing {n l r q e f m : ℕ}
    (hr : r ≤ 3) (hq : 4+q ≤ 2+r) (count : n+l+q+r = 20)
    (arrows : 8 ≤ e+f+2*q) (he : 1 ≤ e) (hf : 1 ≤ f) (hm : 3 ≤ m)
    (en : m*(e-1)+1 ≤ n) (el : m*(e-1)+1 ≤ l)
    (fn' : m*(f-1)+1 ≤ n) (fl : m*(f-1)+1 ≤ l) :
    q = 1 ∧ r = 3 ∧ e = 3 ∧ f = 3 ∧ m = 3 ∧ n+l = 16 ∧
      7 ≤ n ∧ n ≤ 9 ∧ 7 ≤ l ∧ l ≤ 9 := by
  have e1 := Nat.mul_le_mul_right (e-1) hm
  have f1 := Nat.mul_le_mul_right (f-1) hm
  have ee : e = 3 := by omega
  have ff : f = 3 := by omega
  subst e; subst f
  norm_num at en el fn' fl
  omega

theorem same_residue_in_short_interval {a b c d e f n : ℕ}
    (hn : n ≤ 9) (hc : c < n) (hf : f < n)
    (ab : a+3 ≤ b) (bc : b+3 ≤ c) (de : d+3 ≤ e) (ef : e+3 ≤ f)
    (r : b % 3 = e % 3) : b = e ∧ 0 < b ∧ b+1 < n := by
  omega

variable {G : Type*} [Group G] {x w t a b c : G}

theorem return_square {i j : ℤ} (h : x * w^i * x = w^j) :
    (x * w^i)^2 = w^(j+i) := by
  rw [sq, ← mul_assoc, h, zpow_add]

theorem square_triangle (ht : t * t = 1) (xdef : x = t * a)
    (h : x^2 = b*x*c) (hac : a*c = c*a) :
    t * a * t * c⁻¹ * t * b⁻¹ = 1 := by
  have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  calc
    _ = x^2 * c⁻¹ * x⁻¹ * b⁻¹ := by
      rw [xdef, sq, mul_inv_rev, ht']
      have ca : a*c⁻¹ = c⁻¹*a := (show Commute a c from hac).inv_right
      calc
        _ = t*a*t*(a*c⁻¹)*a⁻¹*t*b⁻¹ := by rw [ca]; group
        _ = _ := by group
    _ = 1 := by rw [h]; group

theorem mixed_triangle (ha : a^3 = 1) (h : t*a*t*a*t*a⁻¹ = 1) :
    Commute t a := by
  have pow : (t*a)^3 = a^2 := by
    calc
      _ = t*a*t*a*t*a⁻¹ * a^2 := by
        rw [pow_succ, sq]
        group
      _ = _ := by rw [h, one_mul]
  have aux : Commute (t*a) (a^2) := by
    rw [← pow]
    exact (Commute.refl _).pow_right _
  have sq' : (a^2)^2 = a := by
    calc
      _ = a^3*a := by group
      _ = _ := by rw [ha, one_mul]
  have same : Commute (t*a) a := by
    have z := aux.pow_right 2
    rwa [sq'] at z
  exact mul_right_cancel (show t*a*a = a*t*a from by
    simpa only [mul_assoc] using same.eq)

theorem equal_triangle (ha : a^3 = 1) (h : t*a*t*a*t*a = 1) :
    t * (a*t*a⁻¹) * (a^2*t*(a^2)⁻¹) = 1 := by
  calc
    _ = t*a*t*a*t*a * (a^3)⁻¹ := by group
    _ = _ := by rw [h, ha, inv_one, one_mul]

theorem three_involutions (ha : a*a = 1) (hb : b*b = 1) (hc : c*c = 1)
    (h : a*b*c = 1) : a*b = c ∧ Commute a b := by
  have ab : a*b = c := mul_right_cancel (h.trans hc.symm)
  have ba : b*a = c := by
    have e := congrArg (fun k : G => k⁻¹) ab
    simpa only [mul_inv_rev, inv_eq_of_mul_eq_one_right ha,
      inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right hc] using e
  exact ⟨ab,ab.trans ba.symm⟩

#print axioms two_paths_needed
#print axioms both_directions
#print axioms only_three_spacing
#print axioms same_residue_in_short_interval
#print axioms return_square
#print axioms square_triangle
#print axioms mixed_triangle
#print axioms equal_triangle
#print axioms three_involutions
end Kourovka.«20.12»
