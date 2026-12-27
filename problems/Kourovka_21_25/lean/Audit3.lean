import FormalConjecturesUtil

/-!
Arithmetic corrections to the Kourovka 21.25 manuscript.
The subgroup lists, their multiplicities and all group-theoretic reductions
are mathematical hypotheses external to these inequalities.
-/
namespace Audit3

def sp6Allowance (q : ℚ) : ℚ :=
  6 * (q * (q^2 - 1))^3 +
  2 * q^3 * (q - 1) * (q^2 - 1) * (q^3 - 1) +
  2 * q^3 * (q + 1) * (q^2 - 1) * (q^3 + 1) +
  3 * q^3 * (q^6 - 1) + 2 * q^6 + q^3

theorem sp6Allowance_lt (q : ℚ) (hq : 7 ≤ q) :
    sp6Allowance q < 13 * q^9 := by
  have hpos : 0 < q := by linarith
  have hn : 0 ≤ q - 7 := by linarith
  have h : 13*q^9 - sp6Allowance q =
      q^3 * (22*(q-7)^4 + 614*(q-7)^3 +
        6404*(q-7)^2 + 29582*(q-7) + 51070) := by
    unfold sp6Allowance
    ring
  apply sub_pos.mp
  rw [h]
  positivity

theorem cubic_counterexample :
    (3 : ℕ)*7^6 < 3*7^3*(7^6-1) := by norm_num

def charge (y s : ℚ) : ℚ := y^2 * s / (5^6 * (5^6 - 1) * (5^2 - 1))

theorem g2_five :
    charge 16 (756000 + 12096) = 16256/484375 ∧
    charge 18 (756000 + 12096 + 1344 + 1092 + 504) = 82611/1937500 ∧
    charge 6 744000 = 4/875 ∧
    (4:ℚ)/875 < 16256/484375 ∧
    (16256:ℚ)/484375 < 82611/1937500 ∧
    (82611:ℚ)/1937500 < 1 := by
  norm_num [charge]

end Audit3

#print axioms Audit3.sp6Allowance_lt
#print axioms Audit3.cubic_counterexample
#print axioms Audit3.g2_five
