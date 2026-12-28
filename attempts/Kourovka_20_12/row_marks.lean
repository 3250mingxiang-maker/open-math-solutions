/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import free_columns
public import turn_paths

/-!
# Kourovka 20.12. All the repeated labels in a three by four grid
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {D : Fin 3 → Fin 3 → G} {q s t : Fin 3}

structure Numbering {n : ℕ} (A : Finset G) (a : Fin n → G) : Prop where
  inj : Function.Injective a
  mem : ∀ i, a i ∈ A
  onto : ∀ x ∈ A, ∃ i, a i = x

omit [DecidableEq G] [Group G] in
theorem numbering_of_size {n : ℕ} (h : #A = n) : ∃ a : Fin n → G, Numbering A a := by
  let e := (equivFinOfCardEq h).symm
  refine ⟨fun i => (e i).val,fun i j eq => e.injective (Subtype.ext eq),
    fun i => (e i).property,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

/-- The table D uses actual group elements, including arbitrary entries
on the diagonal. Mark q has lifts on the other two rows. -/
structure Triad (A B C : Finset G) (a p : Fin 3 → G) (D : Fin 3 → Fin 3 → G) : Prop where
  list : Numbering A a
  active : ∀ q, Active A B C (p q)
  missing : ∀ q, ∀ w ∈ B, a q * w ≠ p q
  mid : ∀ q i, D q i ∈ B
  mark : ∀ q i, i ≠ q → a i * D q i = p q

theorem make_triad (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (hb : B.Nonempty) (hc : C.Nonempty) :
    ∃ a p D, Triad A B C a p D := by
  obtain ⟨a,na⟩ := numbering_of_size ca
  have step (q : Fin 3) : ∃ z, Active A B C z ∧
      (∀ w ∈ B, a q * w ≠ z) ∧ rowSet A B z = A.erase (a q) := by
    obtain ⟨z,hz,c,mem,u,out⟩ := avoid_row h2 bad hb hc (na.mem q)
    refine ⟨z,⟨hz,c,mem,u⟩,out,eq_of_subset_of_card_le ?_ ?_⟩
    · intro w hw
      obtain ⟨ha,t,ht,eq⟩ := mem_rowSet.mp hw
      exact mem_erase.mpr ⟨fun h => out t ht (h ▸ eq),ha⟩
    rw [card_erase_of_mem (na.mem q),ca]
    exact (multiple_left bad hz mem u).row_card
  choose p hp out eq using step
  have mid (q i : Fin 3) : ∃ w ∈ B, i ≠ q → a i * w = p q := by
    by_cases ne : i = q
    · exact ⟨hb.choose,hb.choose_spec,fun h => (h ne).elim⟩
    have mem : a i ∈ rowSet A B (p q) := by
      rw [eq]
      exact mem_erase.mpr ⟨na.inj.ne ne,na.mem _⟩
    obtain ⟨_,w,hw,l⟩ := mem_rowSet.mp mem
    exact ⟨w,hw,fun _ => l⟩
  choose D d mark using mid
  exact ⟨a,p,D,na,hp,out,d,mark⟩

theorem Triad.injective (h : Triad A B C a p D) : Function.Injective p := by
  intro i j same
  by_contra ne
  exact h.missing i _ (h.mid j i) ((h.mark j i ne).trans same.symm)

theorem Triad.edge_ne (h : Triad A B C a p D) (iq : i ≠ q) (jq : j ≠ q)
    (ij : i ≠ j) : D q i ≠ D q j := by
  intro eq
  have e := (h.mark q i iq).trans (h.mark q j jq).symm
  rw [eq] at e
  exact ij (h.list.inj (mul_right_cancel e))

theorem Triad.row_ne (h : Triad A B C a p D) (iq : i ≠ q) (is : i ≠ s)
    (qs : q ≠ s) : D q i ≠ D s i := by
  intro eq
  apply qs
  apply h.injective
  rw [← h.mark q i iq,← h.mark s i is,eq]

theorem Triad.lists (h : Triad A B C a p D)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty)
    (m : Multiple A B g) : ∃ q, p q = g := by
  obtain ⟨x,hx,w,hw,rfl⟩ := live_multiple h2 bad ca cb hc m
  obtain ⟨i,rfl⟩ := h.list.onto x hx.1
  obtain ⟨q,s,iq,is,qs⟩ :=
    (show ∀ i : Fin 3, ∃ q s, i ≠ q ∧ i ≠ s ∧ q ≠ s by decide) i
  have mp (j : Fin 3) (ne : i ≠ j) : Multiple A B (a i * D j i) := by
    rw [h.mark j i ne]
    exact (h.active j).multiple bad
  rcases hx.exhaust bad cb (h.mid q i) (h.mid s i) (h.row_ne iq is qs)
    (mp q iq) (mp s is) hw m with eq|eq
  · exact ⟨q,by rw [eq,h.mark q i iq]⟩
  exact ⟨s,by rw [eq,h.mark s i is]⟩

theorem Triad.only (h : Triad A B C a p D)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty)
    (hz : z ∈ B) (m : Multiple A B (a i * z)) : ∃ q, i ≠ q ∧ D q i = z := by
  obtain ⟨q,e⟩ := h.lists h2 bad ca cb hc m
  have ne : i ≠ q := fun l => h.missing q z hz (l ▸ e.symm)
  exact ⟨q,ne,mul_left_cancel ((h.mark q i ne).trans e)⟩

#print axioms numbering_of_size
#print axioms make_triad
#print axioms Triad.injective
#print axioms Triad.edge_ne
#print axioms Triad.row_ne
#print axioms Triad.lists
#print axioms Triad.only

end Kourovka.«20.12»
