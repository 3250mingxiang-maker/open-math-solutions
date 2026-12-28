/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import nilpotent_shifts
public import shift_absorption
public import row_tests

/-!
# Kourovka 20.12. A finite list of conjugates with no commutativity assumption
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


/-- Decompose the shift at its right end. The conjugating factors need
only lie inside H. They need not commute with the remaining word. -/
theorem row_orbit_inside (sub : rowOrbit A x y n ⊆ H)
    (ht : t ∈ rowSteps A y ^ m)
    (ha : a ∈ A) (ay : a ≠ y) {i : ℕ} (le : i + m ≤ n) :
    t * rowConj x y a i * t⁻¹ ∈ H := by
  induction m generalizing t i a with
  | zero =>
    rw [pow_zero,Finset.mem_one] at ht
    simpa [ht] using (show rowConj x y a i ∈ H from sub ⟨a,ha,ay,i,by omega,rfl⟩)
  | succ m ih =>
    rw [pow_succ] at ht
    obtain ⟨u,hu,s,hs,rfl⟩ := mem_mul.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    by_cases by' : b = y
    · simpa [by'] using ih hu ha ay (i := i) (by omega)
    have left := ih hu hb by' (i := 0) (by omega)
    have mid := ih hu ha ay (i := i+1) (by omega)
    have eq : u*(b*y⁻¹)*rowConj x y a i*(u*(b*y⁻¹))⁻¹ =
        (u*rowConj x y b 0*u⁻¹) * (u*rowConj x y a (i+1)*u⁻¹) *
        (u*rowConj x y b 0*u⁻¹)⁻¹ := by
      rw [← rowConj_step]
      simp only [show rowConj x y b 0 = b*x⁻¹ by simp [rowConj]]
      group
    rw [eq]
    exact H.mul_mem (H.mul_mem left mid) (H.inv_mem left)

theorem row_orbit_bound (sub : rowOrbit A x y n ⊆ H) : RatioBound A y n H := by
  intro t ht a ha ay b hb by'
  have inside (a : G) (ha : a ∈ A) (ay : a ≠ y) : t*(a*x⁻¹)*t⁻¹ ∈ H := by
    simpa [rowConj] using row_orbit_inside sub ht ha ay (i := 0) (by omega)
  rw [show t*(a*b⁻¹)*t⁻¹ = (t*(a*x⁻¹)*t⁻¹)*(t*(b*x⁻¹)*t⁻¹)⁻¹ by group]
  exact H.mul_mem (inside a ha ay) (H.inv_mem (inside b hb by'))

theorem nilpotent_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (hy : y ∈ P 0) [Group.IsNilpotent H]
    (sub : rowOrbit (P 0) x y (#(P (Fin.succ 0))-1) ⊆ H) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g :=
  (nilpotent_shifts H).front h2 h P ne hy (row_orbit_bound sub)

theorem shift_triple (h2 : HasUniqueNProd 2 G) (sh : SupportsShifts H)
    (hy : y ∈ A) (hb : B.Nonempty) (hc : C.Nonempty)
    (sub : rowOrbit A x y (#B-1) ⊆ H) : Triple A B C := by
  apply unpack_three
  refine sh.front (n := 1) h2 h2 ![A,B,C] ?_ hy (row_orbit_bound sub)
  intro i
  fin_cases i
  · exact ⟨y,hy⟩
  · exact hb
  exact hc

theorem nonnilpotent_chain (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple {x,y,z} B C)
    (hb : B.Nonempty) (hc : C.Nonempty) :
    ¬ Group.IsNilpotent (Subgroup.closure {v | ∃ i < #B, v = rowConj x y z i}) := by
  intro nil
  let L := Subgroup.closure {v | ∃ i < #B, v = rowConj x y z i}
  apply bad
  apply shift_triple (x := x) (y := y) h2 (nilpotent_shifts L) (by simp) hb hc
  rintro v ⟨a,ha,ay,i,hi,rfl⟩
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|e|rfl
  · simp [rowConj]
  · exact (ay e).elim
  have pos := card_pos.mpr hb
  exact Subgroup.subset_closure ⟨i,by omega,rfl⟩

#print axioms row_orbit_inside
#print axioms row_orbit_bound
#print axioms nilpotent_front
#print axioms shift_triple
#print axioms nonnilpotent_chain

end Kourovka.«20.12»
