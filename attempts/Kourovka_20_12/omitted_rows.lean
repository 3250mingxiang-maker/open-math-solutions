/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import sparse_matching

/-!
# Kourovka 20.12. Many large supports restrict the free cells of every row
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
/-- Rows at which all active products omitting them have the other
rows as their full support. -/
def FullAvoidance (A B C : Finset G) (z : G) : Prop :=
  ∀ p, Active A B C p → z ∉ rowSet A B p → rowSet A B p = A.erase z

theorem full_avoidance_iff (hz : z ∈ A) :
    FullAvoidance A B C z ↔
    ∀ p, Active A B C p → z ∉ rowSet A B p → #A ≤ #(rowSet A B p) + 1 := by
  constructor
  · intro h p act out
    rw [h p act out,card_erase_of_mem hz]
    omega
  intro h p act out
  apply eq_of_subset_of_card_le
  · intro i hi
    exact mem_erase.mpr ⟨fun e => out (e ▸ hi),rowSet_subset hi⟩
  rw [card_erase_of_mem hz]
  have sz := h p act out
  omega

/-- At each row a, every other row z in U reserves a distinct repeated
cell in that row a, the cell where the mark omitting only z is lifted. -/
theorem free_cell_bound (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (ha : a ∈ A)
    (su : U ⊆ A) (all : ∀ z ∈ U, FullAvoidance A B C z)
    (sv : V ⊆ B) (free : ∀ j ∈ V, ¬ Multiple A B (a*j)) :
    #(U.erase a) + #V ≤ #B := by
  classical
  have existence (z : G) (hz : z ∈ U.erase a) :
      ∃ i ∈ B \ V, rowSet A B (a*i) = A.erase z := by
    obtain ⟨ne,zu⟩ := mem_erase.mp hz
    obtain ⟨p,act,out⟩ := active_avoiding h2 bad hb hc (su zu)
    have eq := all z zu p act out
    have mem : a ∈ rowSet A B p := eq.symm ▸ mem_erase.mpr ⟨ne.symm,ha⟩
    obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp mem
    have mult := act.multiple bad
    rw [← e] at mult eq
    exact ⟨i,mem_sdiff.mpr ⟨hi,fun h => free i h mult⟩,eq⟩
  choose f hf ef using existence
  have bound : #(U.erase a) ≤ #(B \ V) := by
    apply card_le_card_of_injOn (fun z => if h : z ∈ U.erase a then f z h else a)
    · intro z hz
      change z ∈ U.erase a at hz
      simp only [dite_eq_left hz]
      exact hf z hz
    intro z hz w hw e
    change z ∈ U.erase a at hz
    change w ∈ U.erase a at hw
    simp only [dite_eq_left hz,dite_eq_left hw] at e
    have eq := ef z hz
    rw [e,ef w hw] at eq
    by_contra ne
    have m : z ∈ A.erase w := mem_erase.mpr ⟨ne,su (mem_erase.mp hz).2⟩
    exact (notMem_erase z A) (eq ▸ m)
  have sz := card_sdiff_add_card_eq_card sv
  omega

theorem active_misses_two (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (size : #B ≤ #A) :
    ∃ p, Active A B C p ∧ #(rowSet A B p) + 2 ≤ #A := by
  classical
  by_contra! h
  have all : ∀ z ∈ A, FullAvoidance A B C z := by
    intro z hz
    apply (full_avoidance_iff hz).mpr
    intro p act _
    have sz := h p act
    omega
  obtain ⟨a,ma,q,mq,u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty ha (hb.mul hc)
  obtain ⟨i,hi,_,_,j,hj,_,_,ne,_,_,free,free'⟩ := two_columns bad ma mq u
  have sub : ({i,j} : Finset G) ⊆ B := by
    simp [insert_subset_iff,singleton_subset_iff,hi,hj]
  have count := free_cell_bound h2 bad hb hc ma (Subset.refl A) all sub (by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact free
    exact free')
  simp [ne,card_erase_of_mem ma] at count
  omega

theorem active_double_four (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 4) :
    ∃ p, Active A B C p ∧ #(rowSet A B p) = 2 := by
  obtain ⟨p,act,sz⟩ := active_misses_two h2 bad (card_pos.mp (by omega)) hb hc (by omega)
  have low := (act.multiple bad).row_card
  exact ⟨p,act,by omega⟩

#print axioms full_avoidance_iff
#print axioms free_cell_bound
#print axioms active_misses_two
#print axioms active_double_four

end Kourovka.«20.12»
