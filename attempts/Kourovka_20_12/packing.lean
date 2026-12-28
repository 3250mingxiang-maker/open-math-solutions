/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fivebound

/-!
# Kourovka 20.12. Checking a weighted bound on simultaneous word equalities
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

/-- An indexed word may occur several times in the comparison list.
The last field records a selection of forbidden earlier partners. -/
structure Bin where
  id : ℕ
  weight : ℕ
  avoid : List ℕ

def Together (q : ℕ → Prop) (s : List ℕ) : Prop := ∀ i ∈ s, q i

def Rejects (q : ℕ → Prop) (E : List (List ℕ)) : Prop := ∀ s ∈ E, ¬ Together q s

def binPairs (b : Bin) := b.avoid.map (fun j => [b.id,j])

/-- A branch only needs to run until the budget is exceeded. -/
def excesses (s : List ℕ) (n : ℕ) : List Bin → List (List ℕ)
  | [] => []
  | b :: t =>
    (if s.any (fun j => b.avoid.contains j) then []
      else if n < b.weight then [b.id::s] else excesses (b.id::s) (n-b.weight) t) ++
    excesses s n t

def binWords (w : ℕ → Alphabet) : List Bin → Multiset Alphabet
  | [] => 0
  | b::t => Multiset.replicate b.weight (w b.id) + binWords w t

variable {X : List Bin} {b : Bin}

theorem Rejects.split {E F : List (List ℕ)} (h : Rejects q (E ++ F)) :
    Rejects q E ∧ Rejects q F :=
  ⟨fun _ p => h _ (List.mem_append_left _ p),fun _ p => h _ (List.mem_append_right _ p)⟩

theorem Rejects.skip (h : Rejects q (binPairs b)) (hs : Together q s)
    (hb : q b.id) : s.any (fun j => b.avoid.contains j) = false := by
  simp only [List.any_eq_false,List.contains_iff_mem]
  intro j hj e
  apply h [b.id,j] (List.mem_map.mpr ⟨j,e,rfl⟩)
  intro i hi
  rcases List.mem_cons.mp hi with rfl|u
  · exact hb
  rw [List.mem_singleton.mp u]; exact hs _ hj

theorem hits_replicate (f : Alphabet →* G) (g : G) (t : Alphabet) (n : ℕ) :
    hits f g (Multiset.replicate n t) = if f t = g then n else 0 := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    unfold hits at ih ⊢
    rw [Multiset.replicate_succ,Multiset.countP_cons,ih]
    split <;> simp_all

theorem bin_limit (hs : Together (fun i => f (w i) = g) s)
    (block : Rejects (fun i => f (w i) = g) (X.flatMap binPairs))
    (last : Rejects (fun i => f (w i) = g) (excesses s n X)) :
    hits f g (binWords w X) ≤ n := by
  induction X generalizing s n with
  | nil => simp [binWords,hits]
  | cons b t ih =>
    rw [List.flatMap_cons] at block
    rw [excesses] at last
    obtain ⟨head,tail⟩ := last.split
    obtain ⟨deny,more⟩ := block.split
    rw [binWords,hits_add,hits_replicate]
    split
    next e =>
      have hx : Together (fun i => f (w i) = g) (b.id::s) := by
        simpa only [Together,List.forall_mem_cons] using And.intro e hs
      rw [deny.skip hs e] at head
      by_cases k : n < b.weight
      · simp only [Bool.false_eq_true,↓reduceIte,k] at head
        exact (head _ (List.mem_singleton_self _) hx).elim
      simp only [Bool.false_eq_true,↓reduceIte,k] at head
      have a := ih hx more head
      omega
    rw [zero_add];exact ih hs more tail

#print axioms Rejects.split
#print axioms Rejects.skip
#print axioms hits_replicate
#print axioms bin_limit

end Kourovka.«20.12»
