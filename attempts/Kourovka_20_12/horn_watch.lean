/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_slots

/-!
# Kourovka 20.12. The ten protected positions and their eight compulsory pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {a b c h p x y u v w : G} {Z : WordBook} {M V : ℕ → ℕ}
variable {i j k l n m r s t : ℕ} {z : Bool}

/-- Positions zero through three are the suffix marks at each level.
The six others are candidates for unique partners of the two prefix marks. -/
def watchCols (k : ℕ) : Finset ℕ :=
  if k=0 then {0,1} else if k=1 then {2,3} else if k=2 then {1}
  else if k=3 then {3} else {4}

def watchWord (z : Bool) (t : ℕ) : Alphabet :=
  let h := levelWord (t%2)
  let k := t/2
  if k=0 then h*wx⁻¹*1
  else if k=1 then h*(bif z then wx else wx⁻¹)*colV
  else if k=2 then h*lastLetter z 1
  else if k=3 then h*lastLetter z 3
  else h*lastLetter z 4

def Watch (f : Alphabet →* G) (z : Bool) (t : ℕ) :=
  ProtectedAt (f wx) (f wy) (f wu) (lastLabels f z) (f (levelWord (t%2)))
    (f (watchWord z t)) ((watchCols (t/2)).image fun k => f (lastLetter z k))

theorem watchCols_lt (h : i ∈ watchCols k) : i < 5 := by
  unfold watchCols at h
  split_ifs at h <;> simp at h <;> omega

theorem ParallelGrid.first_watch (d : ParallelGrid f z) : Watch f z 0 ∨ Watch f z 1 := by
  have a := d.data
  obtain ⟨h,hh,g⟩ := a.layers.first_cut a.bound
    (show (1:G) ∈ lastLabels f z by simp [lastLabels]) d.grid.right.first
  rcases mem_insert.mp hh with e|e
  · rw [e] at g
    left
    simpa [Watch,watchWord,levelWord,watchCols,lastLetter] using g
  rw [mem_singleton.mp e] at g
  right
  simpa [Watch,watchWord,levelWord,watchCols,lastLetter] using g

theorem ParallelGrid.second_watch (d : ParallelGrid f z) : Watch f z 2 ∨ Watch f z 3 := by
  have a := d.data
  have h : f colV ∈ lastLabels f z := by simp [lastLabels]
  cases z
  · have r := d.grid.right.second
    rw [show f (choiceWord false) * f colV = f colV by simp [choiceWord]] at r
    obtain ⟨b,hb,g⟩ := a.layers.first_cut a.bound h r
    rcases mem_insert.mp hb with e|e
    · rw [e] at g
      left
      simpa [Watch,watchWord,levelWord,watchCols,lastLetter,choiceWord] using g
    rw [mem_singleton.mp e] at g
    right
    simpa [Watch,watchWord,levelWord,watchCols,lastLetter,choiceWord] using g
  obtain ⟨b,hb,g⟩ := a.layers.second_cut a.bound h d.grid.right.second
  rcases mem_insert.mp hb with e|e
  · rw [e] at g
    left
    simpa [Watch,watchWord,levelWord,watchCols,lastLetter,choiceWord] using g
  rw [mem_singleton.mp e] at g
  right
  simpa [Watch,watchWord,levelWord,watchCols,lastLetter,choiceWord] using g

omit [DecidableEq G] in
theorem choice_either (f : Alphabet →* G) (z : Bool) :
    f (choiceWord z) = 1 ∨ f (choiceWord z) = f wx := by
  cases z <;> simp [choiceWord]

theorem ParallelGrid.head_watch (d : ParallelGrid f z) :
    (Watch f z 4 ∨ Watch f z 6) ∧ (Watch f z 4 ∨ Watch f z 8) ∧
    (Watch f z 6 ∨ Watch f z 8) := by
  have a := d.data
  have g := a.layers.heads (v := f colV) (w := f colW) a.bound (choice_either f z)
    rfl (show (1:G) ∈ _ by simp)
  simpa [Watch,watchWord,levelWord,watchCols,lastLetter] using g

theorem ParallelGrid.other_watch (d : ParallelGrid f z) :
    (Watch f z 5 ∨ Watch f z 7) ∧ (Watch f z 5 ∨ Watch f z 9) ∧
    (Watch f z 7 ∨ Watch f z 9) := by
  have a := d.data
  have g := a.layers.heads (v := f colV) (w := f colW) a.bound (choice_either f z)
    rfl (show f wu ∈ _ by simp)
  simpa [Watch,watchWord,levelWord,watchCols,lastLetter] using g

def watchPair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | 1 => (2,3)
  | 2 => (4,6)
  | 3 => (4,8)
  | 4 => (6,8)
  | 5 => (5,7)
  | 6 => (5,9)
  | _ => (7,9)

theorem ParallelGrid.watch (d : ParallelGrid f z) (k : ℕ) :
    Watch f z (watchPair k).1 ∨ Watch f z (watchPair k).2 := by
  match k with
  | 0 => exact d.first_watch
  | 1 => exact d.second_watch
  | 2 => exact d.head_watch.1
  | 3 => exact d.head_watch.2.1
  | 4 => exact d.head_watch.2.2
  | 5 => exact d.other_watch.1
  | 6 => exact d.other_watch.2.1
  | _+7 => exact d.other_watch.2.2

#print axioms watchCols_lt
#print axioms ParallelGrid.first_watch
#print axioms ParallelGrid.second_watch
#print axioms choice_either
#print axioms ParallelGrid.head_watch
#print axioms ParallelGrid.other_watch
#print axioms ParallelGrid.watch

end Kourovka.«20.12»
