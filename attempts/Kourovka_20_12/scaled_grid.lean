/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import FormalConjecturesUtil

/-!
# Kourovka 20.12. Finite sets of integer vectors with a signed move in every coordinate

Between heights n and n+1, a move in coordinate i adds s (n+1) - s n
to that coordinate. Only monotonicity of the cumulative step sizes is needed.
-/
@[expose] public section
namespace Kourovka.«20.12».Scaled
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ → ℤ} {m : ℤ}
variable {x : ι → ℤ} {i : ι} {n : ℕ}

def base (m : ℤ) (S : Finset ι) : ℤ :=
  3*m*(#S:ℤ)*((Fintype.card ι:ℤ)-#S)

def Bound (s : ℕ → ℤ) (m : ℤ) (n : ℕ) (x : ι → ℤ) : Prop :=
  ∀ S : Finset ι, ∑ i ∈ S, x i ≤ base m S + s (min n #S)

def Legal (s : ℕ → ℤ) (m : ℤ) (n : ℕ) (x : ι → ℤ) : Prop :=
  n ≤ Fintype.card ι ∧ ∑ i, x i = s n ∧ Bound s m n x

def move (x : ι → ℤ) (i : ι) (d : ℤ) (j : ι) := x j + if i = j then d else 0

omit [Fintype ι] in
theorem sum_move (S : Finset ι) (d : ℤ) :
    ∑ j ∈ S, move x i d j = ∑ j ∈ S, x j + if i ∈ S then d else 0 := by
  simp [move, sum_add_distrib]

omit [DecidableEq ι] in
theorem base_nonneg (hm : 0 ≤ m) (S : Finset ι) : 0 ≤ base m S := by
  have h : (#S:ℤ) ≤ (Fintype.card ι:ℤ) := by exact_mod_cast card_le_univ S
  unfold base
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h)

theorem separated (hm : 0 < m) {S T : Finset ι} (hi : i ∈ S) (hj : i ∉ T)
    (hst : #S ≤ #T) :
    base m (S ∪ T) + base m (S ∩ T) + 6*m ≤ base m S + base m T := by
  have h : #(S ∩ T) < #S := card_lt_card
    ⟨inter_subset_left,fun sub => hj (mem_inter.mp (sub hi)).2⟩
  have a : (1:ℤ) ≤ (#S:ℤ) - #(S ∩ T) := by omega
  have b : (1:ℤ) ≤ (#T:ℤ) - #(S ∩ T) := by omega
  have c : (#(S ∪ T):ℤ) = (#S:ℤ) + #T - #(S ∩ T) := by
    have := card_union_add_card_inter S T
    omega
  have u := mul_le_mul a b (by decide : (0:ℤ) ≤ 1) (by omega)
  have v := mul_le_mul_of_nonneg_left u (by omega : (0:ℤ) ≤ 6*m)
  unfold base
  rw [c]
  linarith only [v]

theorem bounds_disjoint (hs : Monotone s) (hm : 0 < m)
    (hm' : s (Fintype.card ι) ≤ m) (hx : Bound s m n x) (hn : n ≤ Fintype.card ι)
    {S T : Finset ι} (hi : i ∈ S) (hj : i ∉ T) (hS : #S ≤ n) (hT : n ≤ #T)
    (a : base m S < ∑ j ∈ S, x j + m) (b : base m T < ∑ j ∈ T, x j + m) :
    False := by
  have upper : ∀ U : Finset ι, ∑ j ∈ U, x j ≤ base m U + m := by
    intro U
    apply (hx U).trans
    gcongr
    exact le_trans (hs ((min_le_left _ _).trans hn)) hm'
  have e : (∑ j ∈ S ∪ T, x j) + ∑ j ∈ S ∩ T, x j =
      (∑ j ∈ S, x j) + ∑ j ∈ T, x j := sum_union_inter
  linarith only [a,b,hm,upper (S ∪ T),upper (S ∩ T),e,separated hm hi hj (hS.trans hT)]

theorem up_block (hs : Monotone s) (h0 : s 0 = 0) (hm : 0 < m) (hm' : s (Fintype.card ι) ≤ m)
    (hx : Legal s m n x)
    (bad : ¬ Legal s m (n+1) (move x i (s (n+1)-s n))) :
    ∃ S : Finset ι, i ∈ S ∧ #S ≤ n ∧ base m S < ∑ j ∈ S, x j + m := by
  obtain ⟨hn,eq,bound⟩ := hx
  by_cases top : n = Fintype.card ι
  · refine ⟨univ,mem_univ _,by simp [top],?_⟩
    rw [eq]
    simp only [base,card_univ,sub_self,mul_zero]
    have := hs (Nat.zero_le n)
    omega
  have nl : n+1 ≤ Fintype.card ι := by omega
  by_contra! no
  apply bad
  refine ⟨nl,?_,?_⟩
  · simp only [sum_move,mem_univ,ite_true,eq]; ring
  intro S
  rw [sum_move]
  have old := bound S
  have inc := hs (show min n #S ≤ min (n+1) #S by omega)
  split_ifs with h
  · by_cases k : #S ≤ n
    · have := no S h k
      have := hs nl
      have := hs (Nat.zero_le n)
      have := hs (Nat.zero_le (min (n+1) #S))
      omega
    rw [min_eq_left (by omega : n ≤ #S)] at old
    rw [min_eq_left (by omega : n+1 ≤ #S)]
    omega
  omega

theorem down_block (hs : Monotone s) (h0 : s 0 = 0) (hm : 0 < m)
    (hx : Legal s m n x)
    (bad : ¬ (0 < n ∧ Legal s m (n-1) (move x i (s (n-1)-s n)))) :
    ∃ T : Finset ι, i ∉ T ∧ n ≤ #T ∧ base m T < ∑ j ∈ T, x j + m := by
  obtain ⟨hn,eq,bound⟩ := hx
  by_cases bot : n = 0
  · refine ⟨∅,by simp,by simp [bot],?_⟩
    simpa [base] using hm
  by_contra! no
  apply bad
  refine ⟨by omega,by omega,?_,?_⟩
  · simp only [sum_move,mem_univ,ite_true,eq]; ring
  intro T
  rw [sum_move]
  have old := bound T
  have dec := hs (show n-1 ≤ n by omega)
  by_cases k : n ≤ #T
  · rw [min_eq_left k] at old
    rw [min_eq_left (show n-1 ≤ #T by omega)]
    split_ifs with h
    · omega
    have := no T h k
    have := hs (Nat.zero_le (n-1))
    omega
  rw [min_eq_right (by omega : #T ≤ n)] at old
  rw [min_eq_right (by omega : #T ≤ n-1)]
  split_ifs <;> omega

theorem signed_move (hs : Monotone s) (h0 : s 0 = 0) (hm : 0 < m)
    (hm' : s (Fintype.card ι) ≤ m) (hx : Legal s m n x) (i : ι) :
    Legal s m (n+1) (move x i (s (n+1)-s n)) ∨
    (0 < n ∧ Legal s m (n-1) (move x i (s (n-1)-s n))) := by
  by_contra bad
  obtain ⟨noUp,noDown⟩ := not_or.mp bad
  obtain ⟨S,h,hS,a⟩ := up_block hs h0 hm hm' hx noUp
  obtain ⟨T,k,hT,b⟩ := down_block hs h0 hm hx noDown
  exact bounds_disjoint hs hm hm' hx.2.2 hx.1 h k hS hT a b

theorem grid_exists (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hs : Monotone s) (h0 : s 0 = 0) :
    ∃ W : Finset (ℕ × (ι → ℤ)), W.Nonempty ∧
      ∀ p ∈ W, p.1 ≤ Fintype.card ι ∧ ∀ i : ι,
       (p.1+1, move p.2 i (s (p.1+1)-s p.1)) ∈ W ∨
       (0 < p.1 ∧ (p.1-1, move p.2 i (s (p.1-1)-s p.1)) ∈ W) := by
  classical
  let m := s (Fintype.card ι) + 1
  have hm : 0 < m := by
    have := hs (Nat.zero_le (Fintype.card ι))
    unfold m
    omega
  have top : s (Fintype.card ι) ≤ m := by unfold m; omega
  let R := (∑ S : Finset ι, base m S) + m
  let box : Finset (ι → ℤ) := Fintype.piFinset (fun _ => Icc (-R) R)
  let W := ((range (Fintype.card ι + 1)) ×ˢ box).filter
    (fun p => Legal s m p.1 p.2)
  have inside : ∀ {n : ℕ} {x : ι → ℤ}, Legal s m n x → (n,x) ∈ W := by
    intro n x hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx.1),?_⟩,hx⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have upper : ∀ T : Finset ι, ∑ j ∈ T, x j ≤ R := by
      intro T
      apply (hx.2.2 T).trans
      unfold R
      exact add_le_add (single_le_sum (f := base m) (fun S _ => base_nonneg hm.le S)
        (mem_univ T)) ((hs ((min_le_left _ _).trans hx.1)).trans top)
    have a := upper {i}
    have b := upper ({i} : Finset ι)ᶜ
    have eq := sum_add_sum_compl ({i} : Finset ι) x
    rw [hx.2.1, sum_singleton] at eq
    rw [sum_singleton] at a
    have := hs (Nat.zero_le n)
    change x i ∈ Icc (-R) R
    exact mem_Icc.mpr ⟨by omega,a⟩
  refine ⟨W,⟨(0,fun _ => 0),inside ⟨Nat.zero_le _,by simp [h0],?_⟩⟩,?_⟩
  · intro S
    simpa [h0] using base_nonneg hm.le S
  rintro ⟨n,x⟩ hw
  have hx := (mem_filter.mp hw).2
  refine ⟨hx.1,fun i => ?_⟩
  rcases signed_move hs h0 hm top hx i with up|⟨pos,dn⟩
  · exact Or.inl (inside up)
  exact Or.inr ⟨pos,inside dn⟩

#print axioms sum_move
#print axioms base_nonneg
#print axioms separated
#print axioms bounds_disjoint
#print axioms up_block
#print axioms down_block
#print axioms signed_move
#print axioms grid_exists
end Kourovka.«20.12».Scaled
