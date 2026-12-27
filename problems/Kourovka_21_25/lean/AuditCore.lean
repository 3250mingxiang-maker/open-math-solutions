import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Finite-group part of the nonsplit torus argument, independently of PSL₂.
The class product and maximal-overgroup hypotheses are explicit inputs. -/

namespace Referee
open Finset Subgroup
open scoped Classical

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma sylowContaining {x : G} {r : ℕ} (hx : orderOf x = r) :
    ∃ P : Sylow r G, x ∈ P := by
  have h : Nat.card (zpowers x) = r ^ 1 := by
    rw [Nat.card_zpowers, hx, pow_one]
  obtain ⟨P,hP⟩ := (IsPGroup.of_card h).exists_le_sylow
  exact ⟨P, hP (mem_zpowers x)⟩

/-- A dihedral obstruction costs at most four targets. The class sizes,
factorization theorem, and statement about proper overgroups remain hypotheses. -/
theorem torusAvoidance {r s : ℕ} (hr : r ≠ 2) (hs : s ≠ 2)
    (A B generators : Finset G) (T : Subgroup G)
    (ha : ∀ x ∈ A, orderOf x = r) (hb : ∀ y ∈ B, orderOf y = s)
    (ca : (A.filter (· ∈ T)).card ≤ 2) (cb : (B.filter (· ∈ T)).card ≤ 2)
    (many : 4 < generators.card)
    (gow : ∀ z ∈ generators, ∃ x ∈ A, ∃ y ∈ B, x * y = z)
    (over : ∀ z ∈ generators, ∀ M : Subgroup G, IsCoatom M → z ∈ M →
      ∀ u ∈ M, u ∉ T → orderOf u = 2) :
    ∃ (P : Sylow r G) (R : Sylow s G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  let hits := ((A.filter (· ∈ T)) ×ˢ (B.filter (· ∈ T))).image (fun u => u.1 * u.2)
  have bound : hits.card ≤ 4 := by
    refine le_trans card_image_le ?_
    rw [card_product]
    exact Nat.mul_le_mul ca cb
  have outside : ¬ generators ⊆ hits := fun h => (not_le.mpr many) ((card_le_card h).trans bound)
  obtain ⟨z,hz,avoid⟩ := not_subset.mp outside
  obtain ⟨x,hx,y,hy,prod⟩ := gow z hz
  obtain ⟨P,hP⟩ := sylowContaining (ha x hx)
  obtain ⟨R,hR⟩ := sylowContaining (hb y hy)
  refine ⟨P,R,?_⟩
  by_contra bad
  obtain ⟨M,maximal,inc⟩ := (eq_top_or_exists_le_coatom _).resolve_left bad
  obtain ⟨i,j⟩ := sup_le_iff.mp inc
  have xy : z ∈ M := prod ▸ M.mul_mem (i hP) (j hR)
  have tx : x ∈ T := by
    by_contra no
    exact hr ((ha x hx).symm.trans (over z hz M maximal xy x (i hP) no))
  have ty : y ∈ T := by
    by_contra no
    exact hs ((hb y hy).symm.trans (over z hz M maximal xy y (j hR) no))
  exact avoid (mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨mem_filter.mpr ⟨hx,tx⟩,mem_filter.mpr ⟨hy,ty⟩⟩,prod⟩)

end Referee

#print axioms Referee.sylowContaining
#print axioms Referee.torusAvoidance

