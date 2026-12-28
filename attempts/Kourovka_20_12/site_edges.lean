/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import two_step_returns

/-!
# Kourovka 20.12. Counting distinct unordered edges between cyclic cosets
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

omit [DecidableEq G] in
theorem Beyond.site_step (d : Beyond u t) (p : G) :
    position (Subgroup.zpowers u) p ≠ position (Subgroup.zpowers u) (t*p) := by
  intro e
  exact d (cyclic_axis (by simpa only [mul_inv_cancel_right] using position_eq.mp e.symm))

omit [DecidableEq G] in
theorem Beyond.site_parallel (d : Beyond u t)
    (left : position (Subgroup.zpowers u) p = position (Subgroup.zpowers u) q)
    (right : position (Subgroup.zpowers u) (t*p) = position (Subgroup.zpowers u) (t*q)) :
    p = q := by
  by_contra ne
  exact d (cyclic_transport (position_eq.mp left) (position_eq.mp right)
    (fun e => ne (mul_inv_eq_one.mp e)) (by group))

theorem Beyond.site_reverse (d : Beyond u t) (h2 : HasUniqueNProd 2 G)
    (left : position (Subgroup.zpowers u) p = position (Subgroup.zpowers u) (t*q))
    (right : position (Subgroup.zpowers u) (t*p) = position (Subgroup.zpowers u) q) :
    False := by
  let U := Subgroup.zpowers u
  have l := position_eq.mp left.symm
  have r := position_eq.mp right
  have m : (p*q⁻¹)^2 ∈ U := by
    rw [pow_two]
    convert U.mul_mem (U.inv_mem l) r using 1
    group
  have h : p*q⁻¹ ∈ powerGroup u := by
    by_contra bad
    exact Beyond.no_power bad h2 (by decide : 0 < 2) m
  apply d
  convert (powerGroup u).mul_mem (cyclic_axis r) ((powerGroup u).inv_mem h) using 1
  group

/-- The map from starting points of the t-steps to unordered
pairs of occupied right cosets is injective. -/
theorem Beyond.site_edges (d : Beyond u t) (h2 : HasUniqueNProd 2 G) (D : Finset G) :
    #(returns t D) ≤ (#(sites (Subgroup.zpowers u) D)).choose 2 := by
  classical
  let f := position (Subgroup.zpowers u)
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun p => ({f p,f (t*p)} : Finset (Set G)))
  · intro p hp
    obtain ⟨a,b⟩ := mem_returns.mp hp
    apply mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨at_site _ a,at_site _ b⟩
    simp [f,d.site_step p]
  intro p _ q _ e
  change ({f p,f (t*p)} : Finset (Set G)) = {f q,f (t*q)} at e
  have l : f p ∈ ({f q,f (t*q)} : Finset (Set G)) := by rw [← e];simp
  have r : f (t*p) ∈ ({f q,f (t*q)} : Finset (Set G)) := by rw [← e];simp
  simp only [mem_insert,mem_singleton] at l r
  rcases l with a|a <;> rcases r with b|b
  · exact (d.site_step p (a.trans b.symm)).elim
  · exact d.site_parallel a b
  · exact (d.site_reverse h2 a b).elim
  exact (d.site_step p (a.trans b.symm)).elim

theorem site_pair_forces (h2 : HasUniqueNProd 2 G)
    (size : #(sites (Subgroup.zpowers u) D) ≤ 2)
    (hp : p ∈ D) (htp : t*p ∈ D) (hq : q ∈ D) (htq : t*q ∈ D)
    (ne : p ≠ q) : t ∈ powerGroup u := by
  by_contra out
  have sub : ({p,q} : Finset G) ⊆ returns t D := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_returns.mpr ⟨hp,htp⟩,mem_returns.mpr ⟨hq,htq⟩⟩
  have lim := (card_le_card sub).trans ((Beyond.site_edges out h2 D).trans
    (Nat.choose_le_choose 2 size))
  simp [ne] at lim

#print axioms Beyond.site_step
#print axioms Beyond.site_parallel
#print axioms Beyond.site_reverse
#print axioms Beyond.site_edges
#print axioms site_pair_forces

end Kourovka.«20.12»
