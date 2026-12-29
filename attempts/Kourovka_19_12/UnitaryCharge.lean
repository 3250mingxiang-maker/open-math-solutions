import FormalConjecturesUtil

/-! A finite form of the last argument of unitary_unipotent.md. -/
namespace Kourovka.«19.12».UnitaryCharge
open Finset

/-- Each destination with too much incoming mass has a designated
destination with a missing contribution. A bounded fibre allows charging
even when the designation is not injective. -/
theorem charge {ι : Type*} [DecidableEq ι] (N B : Finset ι)
    (w u : ι → ℚ) (f : ι → ι) (K : ℕ) (ε : ℚ)
    (he : 0 ≤ ε) (hb : B ⊆ N)
    (h₁ : ∀ y ∈ B, u y - w y ≤ ε)
    (h₂ : ∀ y ∈ N \ B, u y ≤ w y)
    (hf : ∀ y ∈ B, f y ∈ N \ B)
    (hc : ∀ y ∈ B, (K:ℚ)*ε ≤ w (f y) - u (f y))
    (hk : ∀ z ∈ N \ B, (B.filter (fun y => f y = z)).card ≤ K) :
    ∑ y ∈ N, u y ≤ ∑ y ∈ N, w y := by
  have step (z : ι) (hz : z ∈ N \ B) :
      ∑ y ∈ B.filter (fun y => f y = z), (u y - w y) ≤ w z - u z := by
    by_cases h : (B.filter (fun y => f y = z)).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hyb, heq⟩ := mem_filter.mp hy
      have hz' := hc y hyb
      rw [heq] at hz'
      calc
        _ ≤ ∑ _y ∈ B.filter (fun y => f y = z), ε :=
          sum_le_sum fun j hj => h₁ j (mem_filter.mp hj).1
        _ = ((B.filter (fun y => f y = z)).card:ℚ) * ε := by simp
        _ ≤ (K:ℚ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hk z hz) he
        _ ≤ _ := hz'
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact sub_nonneg.mpr (h₂ z hz)
  have H := sum_le_sum step
  rw [sum_fiberwise_of_maps_to hf, sum_sub_distrib, sum_sub_distrib] at H
  have A := sum_sdiff hb (f := u)
  have C := sum_sdiff hb (f := w)
  linarith

/-- A missing label with probability at least 2δ absorbs the total error
of the other probabilities when their accumulated error is at most δ. -/
theorem missing (p m δ x : ℚ) (hm : 1 ≤ m) (hd : 0 ≤ δ)
    (hp : 2*δ ≤ p) (hx : x ≤ m*(1-p+δ)) : δ ≤ m - x := by
  nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hp)]

/-- A sequence of successful backward steps cannot spend one block at
each step for longer than the initial supply. -/
theorem downward (count : ℕ → ℕ) (H : ℕ) (h : count 0 < H) :
    ∃ i < H, count i ≤ count (i+1) := by
  by_contra! ht
  have aux (i : ℕ) (hi : i ≤ H) : count i + i ≤ count 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ht i (by omega)
      specialize ih (by omega)
      omega
  have := aux H le_rfl
  omega

/-- The stock in one batch and the number of larger blocks created.
The hypotheses only bound the cost and gain per paired step. -/
theorem batch (s t : ℕ → ℕ) (b m : ℕ) (h : (2*b+2)*m ≤ s 0)
    (hs : ∀ i < m, s i ≤ s (i+1) + 2*b)
    (ht : ∀ i < m, t i + 1 ≤ t (i+1)) :
    (∀ i < m, b ≤ s i) ∧ m ≤ t m := by
  have aux (i : ℕ) (hi : i ≤ m) : s 0 ≤ s i + 2*b*i ∧ i ≤ t i := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨a,c⟩ := ih (by omega)
      have h₁ := hs i (by omega)
      have h₂ := ht i (by omega)
      rw [Nat.mul_succ]
      omega
  refine ⟨?_,(aux m le_rfl).2⟩
  intro i hi
  have a := (aux i hi.le).1
  have r := Nat.mul_le_mul_left (2*b) (show i+1 ≤ m by omega)
  rw [Nat.mul_succ] at r
  rw [Nat.add_mul] at h
  omega

theorem escape (u L M : ℕ) (hu : 0 < u) (hl : 2 ≤ L) : M < u*L^M := by
  induction M with
  | zero => simpa using hu
  | succ M ih =>
    rw [pow_succ, ← mul_assoc]
    have := Nat.mul_le_mul_left (u*L^M) hl
    omega

#print axioms charge
#print axioms missing
#print axioms downward
#print axioms batch
#print axioms escape
end Kourovka.«19.12».UnitaryCharge

