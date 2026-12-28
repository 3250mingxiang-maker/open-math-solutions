import FormalConjecturesUtil

/-!
# Numerical estimates for supports in type A

The small-support and large-support bounds in the high-dimensional calculation.
Only integer and rational inequalities occur here. The group-theoretic inputs
are separate.
-/

namespace SylowRank

theorem cubic (m : ℕ) (hm : 5 ≤ m) : 1080 * (8*m+7)^3 * 8 < 2^(6*m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : 8*(m+1)+7 ≤ 2*(8*m+7) := by omega
    calc
      _ ≤ 1080 * (2*(8*m+7))^3 * 8 := by gcongr
      _ = (1080 * (8*m+7)^3 * 8) * 8 := by ring
      _ < 2^(6*m) * 8 := by omega
      _ ≤ 2^(6*(m+1)) := by rw [show 6*(m+1)=6*m+6 from by ring,pow_add]; gcongr; norm_num

theorem linear (n : ℕ) (hn : 40 ≤ n) : 5 * (3*n+14) < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem small_nat {n m q k : ℕ} (hm : 5 ≤ m) (hn : n ≤ 8*m+7)
    (hq : 2 ≤ q) (hk : 2*k ≤ q) :
    2160 * n^3 * k * q^2 < q^(6*m) := by
  have c : 1080 * n^3 < q^(6*m-3) := by
    have h : (1080 * n^3) * 8 < 2^(6*m) :=
      lt_of_le_of_lt (by gcongr) (cubic m hm)
    have e : 2^(6*m) = 2^(6*m-3) * 8 := by
      calc
        (2:ℕ)^(6*m) = 2^((6*m-3)+3) := by congr 1; omega
        _ = _ := by rw [pow_add]; norm_num
    rw [e] at h
    exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h) (Nat.pow_le_pow_left hq _)
  calc
    _ = 1080 * n^3 * (2*k) * q^2 := by ring
    _ ≤ 1080 * n^3 * q * q^2 := by gcongr
    _ = 1080 * n^3 * q^3 := by ring
    _ < q^(6*m-3) * q^3 := by gcongr
    _ = q^(6*m) := by rw [← pow_add]; congr 1; omega

theorem large_nat {n q k : ℕ} (hn : 40 ≤ n) (hq : 2 ≤ q) (hk : 2*k ≤ q) :
    5 * (3*n+14) * k < q^n := by
  have h : 5*(3*n+14) < q^(n-1)*2 := by
    have u := linear n hn
    rw [show n = n-1+1 from by omega, pow_succ] at u
    rw [show n-1+1 = n from by omega] at u
    exact lt_of_lt_of_le u (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hq _))
  have h' : 5*(3*n+14)*(2*k) < q^(n-1)*2*q := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hk) (Nat.mul_lt_mul_of_pos_right h (by omega))
  have he : q^(n-1)*2*q = 2*q^n := by
    rw [mul_right_comm, ← pow_succ, show n-1+1 = n from by omega, mul_comm]
  rw [he] at h'
  rw [show 5*(3*n+14)*(2*k)=2*(5*(3*n+14)*k) from by ring] at h'
  omega

theorem geometric (m : ℕ) (z : ℚ) (hz : 0 ≤ z) :
    (1-m*z)*(1+z)^m ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have nonneg : 0 ≤ (m+1:ℚ)*z^2*(1+z)^m := by positivity
    push_cast
    rw [pow_succ]
    linarith

theorem geometric_bound (m : ℕ) (z : ℚ) (hz : 0 ≤ z) (h : (m:ℚ)*z ≤ 1/2) :
    (1+z)^m-1 ≤ 2*m*z := by
  have e : 0 ≤ (1-2*m*z)*(m*z) := by
    exact mul_nonneg (by linarith) (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<1-m*z from by linarith)
  linarith [geometric m z hz]

theorem uniform {n q k m : ℕ} (hn : 40 ≤ n) (hm : m = n/8)
    (hq : 2 ≤ q) (hk : 2*k ≤ q) :
    3*(n:ℚ)*k * (12*n*q / (q:ℚ)^(3*m))^2 + (3*n+14)*k/(q:ℚ)^n < 2/5 := by
  have hc : (2160:ℚ)*n^3*k*q^2 < (q:ℚ)^(6*m) := by
    exact_mod_cast (small_nat (n := n) (m := m) (by omega) (by omega) hq hk)
  have hl : (5:ℚ)*(3*n+14)*k < (q:ℚ)^n := by exact_mod_cast large_nat hn hq hk
  have hp : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q from by omega)
  rw [show 6*m=3*m*2 from by ring,pow_mul] at hc
  have first : 3*(n:ℚ)*k*(12*n*q/(q:ℚ)^(3*m))^2 < 1/5 := by
    field_simp
    linarith
  have last : ((3:ℚ)*n+14)*k/(q:ℚ)^n < 1/5 := by
    field_simp
    linarith
  linarith

end SylowRank

#print axioms SylowRank.cubic
#print axioms SylowRank.linear
#print axioms SylowRank.small_nat
#print axioms SylowRank.large_nat
#print axioms SylowRank.geometric
#print axioms SylowRank.geometric_bound
#print axioms SylowRank.uniform
