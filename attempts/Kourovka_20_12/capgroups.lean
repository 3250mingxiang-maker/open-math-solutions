/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import pairview

/-!
# Kourovka 20.12. Bounding ordinary comparisons before testing exceptional ones
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

variable {U V : List Bin} {T : List (List Bin)}

theorem binWords_append (w : ℕ → Alphabet) (U V : List Bin) :
    binWords w (U ++ V) = binWords w U + binWords w V := by
  induction U with
  | nil => simp [binWords]
  | cons b u ih => simp only [List.cons_append,binWords,ih,add_assoc]

theorem bin_none (h : ¬ ∃ b ∈ U, f (w b.id) = g) : hits f g (binWords w U) = 0 := by
  induction U with
  | nil => simp [binWords,hits]
  | cons b t ih =>
    have n : f (w b.id) ≠ g := fun e => h ⟨b,by simp,e⟩
    have a := ih (fun ⟨c,hc,e⟩ => h ⟨c,List.mem_cons_of_mem _ hc,e⟩)
    rw [binWords,hits_add,hits_replicate,a,ite_eq_right n,zero_add]

theorem group_limit (ok : Rejects (fun i => f (w i) = g) (T.flatten.flatMap binPairs))
    (none : ∀ t ∈ T, excesses [] 1 t = []) :
    hits f g (binWords w T.flatten) ≤ T.length := by
  induction T with
  | nil => simp [binWords,hits]
  | cons t T ih =>
    rw [List.flatten_cons,List.flatMap_append] at ok
    rw [List.forall_mem_cons] at none
    have bound := ih ok.split.2 none.2
    have one := bin_limit (by simp [Together] : Together (fun i => f (w i) = g) [])
      ok.split.1 (n := 1) (by rw [none.1];simp [Rejects])
    rw [List.flatten_cons,binWords_append,hits_add,List.length_cons]
    omega

def withHeavy (U V : List Bin) :=
  U.flatMap (fun b => excesses [b.id] 2 V)

theorem grouped_limit (ok : Rejects (fun i => f (w i) = g) ((U ++ V).flatMap binPairs))
    (tall : excesses [] 2 U = []) (rows : T.flatten = V) (size : T.length = 4)
    (weak : ∀ t ∈ T, excesses [] 1 t = [])
    (extra : Rejects (fun i => f (w i) = g) (withHeavy U V)) :
    hits f g (binWords w (U ++ V)) ≤ 4 := by
  rw [binWords_append,hits_add]
  rw [List.flatMap_append] at ok
  by_cases h : ∃ b ∈ U, f (w b.id) = g
  · obtain ⟨b,hb,e⟩ := h
    have two := bin_limit (by simp [Together] : Together (fun i => f (w i) = g) [])
      ok.split.1 (n := 2) (by rw [tall];simp [Rejects])
    have bound := bin_limit (by simp [Together,e] : Together (fun i => f (w i) = g) [b.id])
      ok.split.2 (n := 2) (fun s hs => extra s (List.mem_flatMap.mpr ⟨b,hb,hs⟩))
    omega
  rw [bin_none h,zero_add,← rows,← size]
  exact group_limit (by rw [rows];exact ok.split.2) weak

def fourGroups (V : List Bin) :=
  [V.take 18,(V.drop 18).take 18,((V.drop 18).drop 18).take 18,((V.drop 18).drop 18).drop 18]

theorem fourGroups_flatten (V : List Bin) : (fourGroups V).flatten = V := by
  simp only [fourGroups,List.flatten_cons,List.flatten_nil,List.append_nil,List.take_append_drop]

theorem four_groups_limit (ok : Rejects (fun i => f (w i) = g) (U.flatMap binPairs))
    (tall : excesses [] 2 (U.take 12) = [])
    (weak : ∀ t ∈ fourGroups (U.drop 12), excesses [] 1 t = [])
    (extra : Rejects (fun i => f (w i) = g) (withHeavy (U.take 12) (U.drop 12))) :
    hits f g (binWords w U) ≤ 4 := by
  have h := grouped_limit (f := f) (w := w) (g := g)
    (by rw [List.take_append_drop];exact ok) tall (fourGroups_flatten _) rfl weak extra
  rwa [List.take_append_drop] at h

#print axioms binWords_append
#print axioms bin_none
#print axioms group_limit
#print axioms grouped_limit
#print axioms fourGroups_flatten
#print axioms four_groups_limit

end Kourovka.«20.12»
