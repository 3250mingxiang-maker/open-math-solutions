/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RowSearch

/-!
# An exact exclusion test using a least pair of directions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

structure Plan where
  changes : List ℕ
  scores : List ℕ

def priority (plan : Plan) (i j : ℕ) : ℕ :=
  (plan.scores.getD i 0 >>> (16*j)) &&& 65535

def compatible (rank : ℕ → ℕ → ℕ) (b i j : ℕ) : Bool :=
  decide (i ≠ j ∧ b ≤ rank i j ∧ b ≤ rank j i)

def neighbours (rows : List Row) (adj : ℕ → ℕ → Bool) (i j : ℕ) : List Row :=
  rows.filter (fun r => adj i r.tag && adj j r.tag)

def skipPair (f : List ℕ) (plan : Plan) (i j : ℕ) : Bool :=
  let r := priority plan
  decide (i = j ∨ r j i < r i j) ||
    plan.changes.any fun p => decide (r (nextTag f p i) (nextTag f p j) < r i j)

def startPair (n k : ℕ) (rows : List Row) (plan : Plan) (r s : Row) : Bool :=
  let adj := compatible (priority plan) (priority plan r.tag s.tag)
  let (a,u) := extendState 1 1 r
  let (c,v) := extendState a u s
  visit adj n (k-2) (neighbours rows adj r.tag s.tag) c v

def pairTest (f : List ℕ) (k : ℕ) (rows : List Row) (plan : Plan) (r s : Row) : Bool :=
  skipPair f plan r.tag s.tag || startPair f.prod k rows plan r s

def run (f : List ℕ) (k : ℕ) (rows : List Row) (plan : Plan) : Bool :=
  valid f rows && plan.changes.all (validChange f) &&
    rows.all fun r => rows.all fun s => pairTest f k rows plan r s

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {f : List ℕ}
  (h : Labels f G) {A : Finset G} {k : ℕ} {rank : ℕ → ℕ → ℕ}
  {rows : List Row} {x y : G} {plan : Plan} {r s : Row}

omit [Fintype G] in
theorem least_tags (hf : IsZeroSumFree A) {b : ℕ} (minim : Least A rank b f) :
    Admissible h A (compatible rank b) := by
  intro i hi j hj ne
  have tags : tag h i ≠ tag h j := fun eq => ne (rep_inj h hf hi hj eq)
  exact decide_eq_true ⟨tags,minim h i hi j hj ne,minim h j hj i hi ne.symm⟩

omit [Fintype G] in
theorem no_change (ok : plan.changes.all (validChange f) = true)
    (hf : IsZeroSumFree A) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (best : Least A (priority plan) (priority plan (tag h x) (tag h y)) f) :
    skipPair f plan (tag h x) (tag h y) = false := by
  have bad : tag h x ≠ tag h y := fun eq => ne (rep_inj h hf hx hy eq)
  have rev := best h y hy x hx ne.symm
  have alt (p : ℕ) (hp : p ∈ plan.changes) :
      priority plan (tag h x) (tag h y) ≤
        priority plan (nextTag f p (tag h x)) (nextTag f p (tag h y)) := by
    obtain ⟨t,eq⟩ := change_tag h (List.all_eq_true.mp ok p hp)
    rw [← eq,← eq]
    exact best t x hx y hy ne
  cases e : skipPair f plan (tag h x) (tag h y) with
  | false => rfl
  | true =>
    exfalso
    simp only [skipPair,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at e
    rcases e with (eq|lt)|⟨p,hp,lt⟩
    · exact bad eq
    · exact (not_lt.mpr rev) lt
    exact (not_lt.mpr (alt p hp)) lt

theorem first_pair (ok : valid f rows = true) (size : f.prod = Fintype.card G)
    (small : A.card ≤ 250) (hf : IsZeroSumFree A) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (hr : r ∈ rows) (hs : s ∈ rows) (i : r.tag = tag h x) (j : s.tag = tag h y)
    (best : Least A (priority plan) (priority plan (tag h x) (tag h y)) f) :
    startPair f.prod A.card rows plan r s = false := by
  let adj := compatible (priority plan) (priority plan r.tag s.tag)
  have pass : Admissible h A adj := by
    unfold adj
    rw [i,j]
    exact least_tags h hf best
  let P := insert y ({x} : Finset G)
  have sub : P ⊆ A := insert_subset hy (singleton_subset_iff.mpr hx)
  have fresh : y ∉ insert x (∅ : Finset G) := by simp [ne.symm]
  have one := account_step h ok hr (x := x) i (notMem_empty x) (account_empty h (representative h))
  have two := account_step h ok hs (x := y) j fresh one
  have next : keysIn h A P (neighbours rows adj r.tag s.tag) := by
    intro z hz
    simp only [P,mem_sdiff,mem_insert,mem_singleton,not_or] at hz
    obtain ⟨t,ht,key⟩ := List.mem_map.mp (rep_keys h hf ok z hz.1)
    have good : (adj r.tag t.tag && adj s.tag t.tag) = true := by
      rw [i,j,key]
      exact Bool.and_eq_true_iff.mpr ⟨pass _ hx _ hz.1 (Ne.symm hz.2.2),pass _ hy _ hz.1 (Ne.symm hz.2.1)⟩
    exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,good⟩,key⟩
  have card : (A \ P).card = A.card-2 := by
    rw [card_sdiff_of_subset sub]
    simp [P,ne.symm]
  have result := visit_complete h ok size small hf pass (A.card-2) P sub _ _ _
    (fun _ ht => (List.mem_filter.mp ht).1) card next two
  exact result

include h in
theorem run_sound (size : f.prod = Fintype.card G)
    (good : run f k rows plan = true) (two : 2 ≤ k) (small : k ≤ 250)
    (A : Finset G) (count : A.card = k) : ¬ IsZeroSumFree A := by
  intro hf
  obtain ⟨t,x,y,hx,hy,ne,best⟩ := least_pair h (two.trans count.ge) (priority plan)
  simp only [run,Bool.and_eq_true] at good
  obtain ⟨⟨ok,validP⟩,table⟩ := good
  obtain ⟨r,hr,i⟩ := List.mem_map.mp (rep_keys t hf ok x hx)
  obtain ⟨s,hs,j⟩ := List.mem_map.mp (rep_keys t hf ok y hy)
  have test := List.all_eq_true.mp (List.all_eq_true.mp table r hr) s hs
  have change := no_change t validP hf hx hy ne best
  have traversal := first_pair t ok size (count.le.trans small) hf hx hy ne hr hs i j best
  rw [count] at traversal
  change r.tag = tag t x at i
  change s.tag = tag t y at j
  rw [pairTest,traversal,i,j,change] at test
  contradiction

#print axioms least_tags
#print axioms no_change
#print axioms first_pair
#print axioms run_sound

end Arxiv.«2612.03591».Exhaust.Orbit
