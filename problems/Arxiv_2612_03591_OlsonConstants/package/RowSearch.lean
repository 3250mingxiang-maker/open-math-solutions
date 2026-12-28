/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Viable

/-!
# A recursive search retaining only viable neighbours
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

def scan (adj : ℕ → ℕ → Bool) (n k a u : ℕ)
    (child : List Row → ℕ → ℕ → Bool) : List Row → List Row → Bool
  | [],_ => true
  | r::rs,past =>
    if rs.length+past.length < k then true else
    let z := extendState a u r
    if viable n k z.1 z.2 then
      (decide (past.length < k) || child (past.filter (fun s => adj r.tag s.tag)) z.1 z.2) &&
        scan adj n k a u child rs (r::past)
    else scan adj n k a u child rs past

def visit (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ → List Row → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | k+1,rs,a,u => scan adj n k a u (visit adj n k) rs []

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {f : List ℕ}
  (h : Labels f G) {A P : Finset G} {a u k : ℕ}
  {rows : List Row} {adj : ℕ → ℕ → Bool}

def keysIn (h : Labels f G) (A P : Finset G) (rs : List Row) : Prop :=
  ∀ x ∈ A \ P, tag h x ∈ rs.map Row.tag

def Accurate (h : Labels f G) (A : Finset G) (rows : List Row)
    (k : ℕ) (child : List Row → ℕ → ℕ → Bool) : Prop :=
  ∀ P ⊆ A, ∀ (rs : List Row) (a u : ℕ),
    (∀ r ∈ rs, r ∈ rows) → (A \ P).card = k → keysIn h A P rs →
    Accounts h (representative h) P a u → child rs a u = false

def Admissible (h : Labels f G) (A : Finset G) (adj : ℕ → ℕ → Bool) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj (tag h x) (tag h y) = true

set_option maxHeartbeats 1200000

theorem scan_complete {child : List Row → ℕ → ℕ → Bool} {rs seen : List Row}
    (ok : valid f rows = true) (size : f.prod = Fintype.card G) (small : A.card ≤ 250)
    (hf : IsZeroSumFree A) (pass : Admissible h A adj)
    (recurs : Accurate h A rows k child)
    (sub : P ⊆ A) (state : Accounts h (representative h) P a u) (need : (A \ P).card = k+1)
    (inside : ∀ r ∈ rs, r ∈ rows) (old : ∀ r ∈ seen, r ∈ rows)
    (keys : keysIn h A P (rs ++ seen)) (more : ¬keysIn h A P seen) :
    scan adj f.prod k a u child rs seen = false := by
  have inj := rep_inj h hf
  induction rs generalizing seen with
  | nil => exact (more (by simpa using keys)).elim
  | cons r rs ih =>
    have enough := positions h inj (rs := (r::rs) ++ seen) keys
    rw [List.length_append,List.length_cons] at enough
    have here := inside r (by simp)
    have tail : ∀ s ∈ rs, s ∈ rows := fun s hs => inside s (List.mem_cons_of_mem _ hs)
    have past : ∀ s ∈ r::seen, s ∈ rows := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl|mem
      · exact here
      exact old _ mem
    have shift : keysIn h A P (rs ++ (r::seen)) := by
      intro x hx
      have key := keys x hx
      simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons] at key ⊢
      tauto
    rw [scan,ite_eq_right (by omega)]
    by_cases hit : ∃ i ∈ A \ P, r.tag = tag h i
    · obtain ⟨i,hi,eq⟩ := hit
      obtain ⟨ha,hp⟩ := mem_sdiff.mp hi
      have step := account_step h ok here (w := representative h) eq hp state
      have add := insert_subset ha sub
      have eqk : (A \ insert i P).card = k := by
        rw [card_sdiff_of_subset sub] at need
        rw [card_sdiff_of_subset add,card_insert_of_notMem hp]
        omega
      have test := viable_state h size small hf add step
      rw [eqk] at test
      dsimp only [extendState]
      rw [ite_eq_left test]
      by_cases all : keysIn h A P (r::seen)
      · have next : keysIn h A (insert i P) (seen.filter fun s => adj r.tag s.tag) := by
          intro y hy
          simp only [mem_sdiff,mem_insert,not_or] at hy
          have key := all y (mem_sdiff.mpr ⟨hy.1,hy.2.2⟩)
          rw [List.map_cons,List.mem_cons] at key
          have rest := key.resolve_left fun e => hy.2.1 (inj hy.1 ha (e.trans eq))
          obtain ⟨s,mem,lab⟩ := List.mem_map.mp rest
          have edge : adj r.tag s.tag = true := by
            rw [eq,lab]
            exact pass _ ha _ hy.1 (Ne.symm hy.2.1)
          exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨mem,edge⟩,lab⟩
        have inside' : ∀ s ∈ seen.filter (fun s => adj r.tag s.tag), s ∈ rows :=
          fun s hs => old s (List.mem_filter.mp hs).1
        have childBad := recurs _ add _ _ _ inside' eqk next step
        have le := positions h inj (rs := r::seen) all
        rw [List.length_cons] at le
        have ge : k ≤ seen.length := by omega
        exact Bool.and_eq_false_iff.mpr (.inl (by simp [childBad,not_lt.mpr ge]))
      exact Bool.and_eq_false_iff.mpr (.inr (ih tail past shift all))
    · have skip : keysIn h A P (rs ++ seen) := by
        intro y hy
        have key := keys y hy
        rw [List.cons_append,List.map_cons,List.mem_cons] at key
        exact key.resolve_left fun e => hit ⟨y,hy,e.symm⟩
      have rem : ¬ keysIn h A P (r::seen) := by
        intro all
        exact more fun y hy => (List.mem_cons.mp (all y hy)).resolve_left
          (fun e => hit ⟨y,hy,e.symm⟩)
      dsimp only
      split
      · exact Bool.and_eq_false_iff.mpr (.inr (ih tail past shift rem))
      exact ih tail old skip more

theorem visit_complete (ok : valid f rows = true) (size : f.prod = Fintype.card G)
    (small : A.card ≤ 250) (hf : IsZeroSumFree A) (pass : Admissible h A adj) (k : ℕ) :
    Accurate h A rows k (visit adj f.prod k) := by
  induction k with
  | zero =>
    intro P _ rs a u _ _ _ _
    rfl
  | succ k ih =>
    intro P sub rs a u inside need keys state
    have rem : ¬keysIn h A P [] := by
      intro bad
      have := positions h (rep_inj h hf) (rs := []) bad
      simp [need] at this
    exact scan_complete h ok size small hf pass ih sub state need inside
      (fun _ hs => by simp at hs) (by simpa using keys) rem

#print axioms scan_complete
#print axioms visit_complete

end Arxiv.«2612.03591».Exhaust.Orbit
