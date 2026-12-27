import Mathlib.Tactic.IntervalCases
-- The next two theorems are from AuditCore.lean, with one binder renamed.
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
    (maximal_condition : ∀ z ∈ generators, ∀ M : Subgroup G, IsCoatom M → z ∈ M →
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
    exact hr ((ha x hx).symm.trans (maximal_condition z hz M maximal xy x (i hP) no))
  have ty : y ∈ T := by
    by_contra no
    exact hs ((hb y hy).symm.trans (maximal_condition z hz M maximal xy y (j hR) no))
  exact avoid (mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨mem_filter.mpr ⟨hx,tx⟩,mem_filter.mpr ⟨hy,ty⟩⟩,prod⟩)

end Referee

#print axioms Referee.sylowContaining
#print axioms Referee.torusAvoidance


namespace RankOneAudit
open Finset Subgroup
open scoped Classical

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private lemma short_range (n : ℕ) (hl : 12 < n) (hu : n ≤ 60) :
    4 < n.totient := by
  interval_cases n <;> decide

theorem many_units (n : ℕ) (hl : 12 < n) : 4 < n.totient := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hu : n ≤ 60
    · exact short_range n hl hu
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
    by_contra! hsmall
    have h1 := Nat.le_of_dvd pos (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime hp] at h1
    have h2 : p ≤ 5 := by omega
    have hm : 12 < n / p := by
      by_contra! hno
      have hm' := Nat.mul_le_mul hno h2
      rw [Nat.div_mul_cancel hd] at hm'
      omega
    have hh := ih (n / p) (Nat.div_lt_self (by omega) hp.one_lt) hm
    have h3 : n / p ∣ n := ⟨p,(Nat.div_mul_cancel hd).symm⟩
    have := Nat.le_of_dvd pos (Nat.totient_dvd_of_dvd h3)
    omega

theorem many_nonsplit (q : ℕ) (hq : 32 < q) :
    4 < ((q+1)/Nat.gcd 2 (q-1)).totient := by
  apply many_units
  have h : Nat.gcd 2 (q-1) ∣ 2 := Nat.gcd_dvd_left _ _
  obtain h | h := (Nat.dvd_prime Nat.prime_two).mp h <;> rw [h] <;> omega

variable {G : Type} [Group G] [Finite G]

/-- This implication still assumes the geometric class and overgroup inputs. -/
theorem nonsplit_criterion (q : ℕ) (hq : 32 < q)
    {r s : ℕ} (hr : r ≠ 2) (hs : s ≠ 2)
    (A B : Finset G) (T : Subgroup G) [IsCyclic T]
    (size : Nat.card T = (q+1)/Nat.gcd 2 (q-1))
    (ha : ∀ x ∈ A, orderOf x = r) (hb : ∀ y ∈ B, orderOf y = s)
    (ca : (A.filter (· ∈ T)).card ≤ 2) (cb : (B.filter (· ∈ T)).card ≤ 2)
    (gow : ∀ z : T, orderOf z = Nat.card T → ∃ x ∈ A, ∃ y ∈ B, x * y = (z : G))
    (maximal_condition : ∀ z : T, orderOf z = Nat.card T → ∀ M : Subgroup G,
      IsCoatom M → (z : G) ∈ M → ∀ u ∈ M, u ∉ T → orderOf u = 2) :
    ∃ (P : Sylow r G) (R : Sylow s G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  let : Fintype T := Fintype.ofFinite T
  let X : Finset T := Finset.univ.filter (fun x : T => orderOf x = Nat.card T)
  let gens : Finset G := X.map (Function.Embedding.subtype _)
  refine Referee.torusAvoidance hr hs A B gens T ha hb ca cb ?_ ?_ ?_
  · have hx : X.card = (Nat.card T).totient := by
      unfold X
      exact IsCyclic.card_orderOf_eq_totient (by rw [Nat.card_eq_fintype_card])
    unfold gens
    rw [Finset.card_map, hx, size]
    exact many_nonsplit q hq
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
    exact gow t (Finset.mem_filter.mp ht).2
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
    exact maximal_condition t (Finset.mem_filter.mp ht).2

end RankOneAudit

#print axioms RankOneAudit.many_units
#print axioms RankOneAudit.many_nonsplit
#print axioms RankOneAudit.nonsplit_criterion
