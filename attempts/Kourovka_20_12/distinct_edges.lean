/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_marks

/-!
# Kourovka 20.12. Repeated unordered pairs force a commuting first factor
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {D : Fin 3 → Fin 3 → G} {q s t : Fin 3}

variable {n : ℕ} {f : Fin n → G}

omit [DecidableEq G] [Group G] in
theorem Numbering.reindex (N : Numbering B f) {w : Fin n → Fin n} (inj : Function.Injective w) :
    Numbering B (fun i => f (w i)) := by
  refine ⟨N.inj.comp inj,fun i => N.mem _,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := N.onto x hx
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
  exact ⟨j,hi⟩

omit [DecidableEq G] [Group G] in
theorem name_first_two (cb : #B = 4) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) :
    ∃ b : Fin 4 → G, Numbering B b ∧ b 0 = x ∧ b 1 = y := by
  obtain ⟨b,N⟩ := numbering_of_size cb
  obtain ⟨i,rfl⟩ := N.onto x hx
  let b' := fun j => b (Equiv.swap 0 i j)
  have N' : Numbering B b' := N.reindex (Equiv.swap 0 i).injective
  have zero : b' 0 = b i := by simp [b']
  obtain ⟨j,rfl⟩ := N'.onto y hy
  have nz : 0 ≠ j := fun e => ne (zero.symm.trans (congrArg b' e))
  refine ⟨_,N'.reindex (Equiv.swap 1 j).injective,?_,?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) nz,zero]
  · rw [Equiv.swap_apply_left]

theorem Numbering.no_commute (N : Numbering A a)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ Commute ((a i)⁻¹ * a j) ((a i)⁻¹ * a k) := by
  intro comm
  apply no_abelian_cover h2 ⟨_,N.mem i⟩ hb hc (Subset.refl _) (z := a i) _
    (fun _ hp _ hd u => multiple_left bad hp hd u)
  have ex := (show ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ v, v = i ∨ v = j ∨ v = k by decide) i j k ij ik jk
  intro x hx y hy
  obtain ⟨r,rfl⟩ := N.onto x hx
  obtain ⟨s,rfl⟩ := N.onto y hy
  rcases ex r with rfl|rfl|rfl <;> rcases ex s with rfl|rfl|rfl <;>
    first | exact Commute.refl _ | exact comm | exact comm.symm | simp

omit [DecidableEq G] in
theorem read_step {u v : G} (e : x * u = y * v) : x⁻¹ * y = u * v⁻¹ := by
  rw [← mul_inv_cancel_right y v,← e]
  group

theorem Triad.no_reverse (h : Triad A B C a p D)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ (D k i = D j k ∧ D k j = D j i) := by
  rintro ⟨l,r⟩
  apply h.list.no_commute h2 bad ⟨_,h.mid i j⟩ hc ij ik jk
  have u := read_step ((h.mark k i ik).trans (h.mark k j jk).symm)
  have v := read_step ((h.mark j i ij).trans (h.mark j k jk.symm).symm)
  rw [u,v,l,r]
  show _ * _ = _ * _
  group

#print axioms Numbering.reindex
#print axioms name_first_two
#print axioms Numbering.no_commute
#print axioms read_step
#print axioms Triad.no_reverse

end Kourovka.«20.12»
