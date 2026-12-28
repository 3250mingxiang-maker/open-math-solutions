/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import midpoint_cover

/-!
# Kourovka 20.12. A return uses a second nonidentity letter
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}

/-- In a positive relation containing x, some other nonidentity
letter can also be moved to the beginning. The bound counts all
letters remaining after that first one. -/
theorem other_return_aux (h2 : HasUniqueNProd 2 G) (hs : (1 : G) ∈ S)
    (hx : x ∈ S) (nx : x ≠ 1) (hm : 0 < m)
    (hy : y ∈ S^n) (eq : x^m*y = 1) :
    ∃ t ∈ S, t ≠ 1 ∧ x ≠ t ∧ t⁻¹ ∈ S^(m+n-1) := by
  induction n generalizing m y with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hy
    rw [hy,mul_one] at eq
    exact (positive_power_ne h2 nx hm eq).elim
  | succ n ih =>
    rw [pow_succ'] at hy
    obtain ⟨t,ht,v,hv,rfl⟩ := mem_mul.mp hy
    by_cases one : t = 1
    · rw [one,one_mul] at eq
      obtain ⟨s,h,ne,diff,back⟩ := ih hm hv eq
      refine ⟨s,h,ne,diff,?_⟩
      rw [show m+(n+1)-1 = (m+n-1)+1 by omega,pow_succ]
      exact mem_mul.mpr ⟨_,back,1,hs,mul_one _⟩
    by_cases same : x = t
    · rw [← same,← mul_assoc,← pow_succ] at eq
      have move := ih (show 0 < m+1 by omega) hv eq
      rwa [show m+(n+1)-1 = (m+1)+n-1 by omega]
    refine ⟨t,ht,one,same,?_⟩
    have e : v*x^m = t⁻¹ := by
      have c : x^m = (t*v)⁻¹ := eq_inv_iff_mul_eq_one.mpr eq
      rw [c,mul_inv_rev,mul_inv_cancel_left]
    rw [show m+(n+1)-1 = n+m by omega,pow_add,← e]
    exact mul_mem_mul hv (pow_mem_pow hx)

theorem other_return (h2 : HasUniqueNProd 2 G) (hs : (1 : G) ∈ S)
    (hx : x ∈ S) (nx : x ≠ 1) (back : x⁻¹ ∈ S^n) :
    ∃ t ∈ S, t ≠ 1 ∧ x ≠ t ∧ t⁻¹ ∈ S^n := by
  simpa using other_return_aux h2 hs hx nx (m := 1) (by decide) back (by simp)

theorem prolong_power (hs : (1 : G) ∈ S) (le : m ≤ n) (hx : x ∈ S^m) : x ∈ S^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add]
  exact mem_mul.mpr ⟨x,hx,1,keep_one hs k,mul_one _⟩

/-- If every accessible label has a proper predecessor, a return is
forced within the number of labels. -/
theorem forced_return (hs : (1 : G) ∈ S) (hp : p ∈ P)
    (step : ∀ q ∈ reach S P (#P-1) p, ∃ x ∈ S, x ≠ 1 ∧ x⁻¹*q ∈ P) :
    ∃ x ∈ S, x ≠ 1 ∧ x⁻¹ ∈ S^(#P-1) := by
  classical
  by_contra! avoid
  have grow (n : ℕ) (r : G) (hr : r ∈ P) (le : n ≤ #P)
      (sub : ∀ k, k < n → reach S P k r ⊆ reach S P (#P-1) p) : n < #(reach S P n r) := by
    induction n generalizing r with
    | zero =>
      exact card_pos.mpr ⟨r,mem_reach.mpr ⟨hr,1,keep_one hs 0,one_mul _⟩⟩
    | succ n ih =>
      have self : r ∈ reach S P (n+1) r := mem_reach.mpr ⟨hr,1,keep_one hs _,one_mul _⟩
      obtain ⟨x,hx,ne,hpre⟩ := step r (sub 0 (by omega) (mem_reach.mpr ⟨hr,1,keep_one hs 0,one_mul _⟩))
      have smaller : reach S P n (x⁻¹*r) ⊂ reach S P (n+1) r := by
        refine ⟨reach_down hx,?_⟩
        intro h
        obtain ⟨_,a,ha,e⟩ := mem_reach.mp (h self)
        have eq : a = x⁻¹ := mul_right_cancel e
        exact avoid x hx ne (prolong_power hs (by omega : n ≤ #P-1) (eq ▸ ha))
      have count := ih _ hpre (by omega) (fun k hk =>
        Subset.trans (reach_down hx) (sub (k+1) (by omega)))
      have strict := card_lt_card smaller
      omega
  have impossible := grow #P p hp le_rfl (by
    intro k hk q hq
    obtain ⟨hq,x,hx,eq⟩ := mem_reach.mp hq
    exact mem_reach.mpr ⟨hq,x,prolong_power hs (by omega : k ≤ #P-1) hx,eq⟩)
  exact (Nat.not_lt_of_ge (card_le_card (filter_subset _ _))) impossible

#print axioms other_return_aux
#print axioms other_return
#print axioms prolong_power
#print axioms forced_return

end Kourovka.«20.12»
