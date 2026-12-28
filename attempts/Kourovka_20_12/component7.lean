/-
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests
/-!
Unique grouped partners on any collision-closed part of the suffix grid.
The distances below use the quotient of two labels in right-coset order.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C S T D : Finset G} {a b c d x y z : G} {n m : ℕ}

omit [DecidableEq G] in
theorem component_partner (up : HasUniqueNProd 2 G) (ha : A.Nonempty)
    (ht : T.Nonempty) (sub : T ⊆ S)
    (closed : ∀ i ∈ A, ∀ j ∈ A, ∀ s ∈ S, ∀ t ∈ T, i*s = j*t → s ∈ T) :
    ∃ i ∈ A, ∃ t ∈ T, t ∈ S ∧ UniqueMul A S i t := by
  obtain ⟨i,hi,t,hm,u⟩ := (two_iff.mp up).uniqueMul_of_nonempty ha ht
  refine ⟨i,hi,t,hm,sub hm,?_⟩
  intro j s hj hs e
  exact u hj (closed j hj i hi s hs t hm e) e

omit [DecidableEq G] in
theorem unique_on_component (sub : T ⊆ S)
    (closed : ∀ i ∈ A, ∀ j ∈ A, ∀ s ∈ S, ∀ t ∈ T, i*s = j*t → s ∈ T)
    (ha : a ∈ A) (ht : y ∈ T) : UniqueMul A S a y ↔ UniqueMul A T a y := by
  constructor
  · intro h j s hj hs eq
    exact h hj (sub hs) eq
  · intro h j s hj hs eq
    exact h hj (closed j hj a ha s hs y ht eq) eq

theorem middle_split_hit (small : Triple A T C) (bad : ¬ Triple A (T ∪ S) C) :
    ∃ a ∈ A, ∃ b ∈ T, ∃ c ∈ C, ∃ i ∈ A, ∃ j ∈ S, ∃ k ∈ C,
      a*b*c = i*j*k := by
  obtain ⟨a,ha,b,hb,c,hc,un⟩ := small
  by_contra no
  apply bad
  refine ⟨a,ha,b,mem_union_left _ hb,c,hc,?_⟩
  intro i hi j hj k hk e
  rcases mem_union.mp hj with t|s
  · exact un i hi j t k hk e
  exact False.elim (no ⟨a,ha,b,hb,c,hc,i,hi,j,s,k,hk,e.symm⟩)

theorem output_distance (ha : a ∈ A) (hb : b ∈ A) (e : a*x = b*y) :
    x*y⁻¹ ∈ A⁻¹*A := by
  have h : x*y⁻¹ = a⁻¹*b := by
    calc
      _ = a⁻¹*(a*x)*y⁻¹ := by group
      _ = _ := by rw [e]; group
  rw [h]
  exact mul_mem_mul (inv_mem_inv ha) hb

theorem column_distance_iff :
    (x*c)*(y*c)⁻¹ ∈ D^n ↔ x*y⁻¹ ∈ D^n := by
  rw [show (x*c)*(y*c)⁻¹ = x*y⁻¹ by group]

theorem join_distances (h : x*y⁻¹ ∈ D^n) (k : y*z⁻¹ ∈ D^m) :
    x*z⁻¹ ∈ D^(n+m) := by
  rw [pow_add,show x*z⁻¹ = x*y⁻¹*(y*z⁻¹) by group]
  exact mul_mem_mul h k

omit [DecidableEq G] in
theorem coset_component (up : HasUniqueNProd 2 G) {H : Subgroup G}
    (ha : A.Nonempty) (incl : ∀ a ∈ A, a ∈ H) (hx : x ∈ S) :
    ∃ i ∈ A, ∃ y ∈ S, y*x⁻¹ ∈ H ∧ UniqueMul A S i y := by
  classical
  let T := S.filter (fun y => y*x⁻¹ ∈ H)
  have ht : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,by simp⟩⟩
  have sub : T ⊆ S := filter_subset _ _
  have closed : ∀ i ∈ A, ∀ j ∈ A, ∀ s ∈ S, ∀ t ∈ T, i*s = j*t → s ∈ T := by
    intro i hi j hj s hs t h e
    have p := H.mul_mem (H.mul_mem (H.inv_mem (incl i hi)) (incl j hj))
      (mem_filter.mp h).2
    refine mem_filter.mpr ⟨hs,?_⟩
    rw [show s*x⁻¹ = i⁻¹*j*(t*x⁻¹) by rw [mul_assoc i⁻¹ j,← mul_assoc j,← e]; group]
    exact p
  obtain ⟨i,hi,t,h,h',u⟩ := component_partner up ha ht sub closed
  exact ⟨i,hi,t,h',(mem_filter.mp h).2,u⟩

#print axioms component_partner
#print axioms unique_on_component
#print axioms middle_split_hit
#print axioms output_distance
#print axioms column_distance_iff
#print axioms join_distances
#print axioms coset_component
end Kourovka.«20.12»
