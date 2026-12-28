/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds

/-!
# Dividing a search according to the largest remaining label in a chosen order
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

abbrev Triple := Row × Row × Row

def tasks (f : List ℕ) (rs : List Row) (p : Plan) : List Triple :=
  rs.flatMap fun r =>
    rs.flatMap fun s =>
      let adj := compatible (priority p) (priority p r.tag s.tag)
      if skipPair f p r.tag s.tag then []
      else (neighbours rs adj r.tag s.tag).map fun t => (r,s,t)

def before (rows : List Row) (adj : ℕ → ℕ → Bool) (key i j t : ℕ) : List Row :=
  ((neighbours rows adj i j).filter fun r =>
    adj t r.tag && decide (byteAt key r.tag ≤ byteAt key t)).reverse

def tripleTest (n k key : ℕ) (rows : List Row) (p : Plan) (arg : Triple) : Bool :=
  let (r,s,t) := arg
  let adj := compatible (priority p) (priority p r.tag s.tag)
  let rest := before rows adj key r.tag s.tag t.tag
  decide (rest.length < k-3) ||
    (let (a,u) := extendState 1 1 r
     let (c,v) := extendState a u s
     let (b,w) := extendState c v t
     !(viable n (k-3) b w) || visit adj n (k-3) rest b w)

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {f : List ℕ}
  (h : Labels f G) {A : Finset G} {k b : ℕ} {rows : List Row}
  {x y : G} {p : Plan} {r s : Row} {adj : ℕ → ℕ → Bool}

omit [Fintype G] in
theorem neighbours_after (ok : valid f rows = true) (hf : IsZeroSumFree A)
    (hx : x ∈ A) (hy : y ∈ A) (pass : Admissible h A adj) :
    keysIn h A (insert y {x}) (neighbours rows adj (tag h x) (tag h y)) := by
  intro z hz
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz
  obtain ⟨t,ht,key⟩ := List.mem_map.mp (rep_keys h hf ok z hz.1)
  have good : (adj (tag h x) t.tag && adj (tag h y) t.tag) = true := by
    rw [key]
    exact Bool.and_eq_true_iff.mpr ⟨pass _ hx _ hz.1 (Ne.symm hz.2.2),
      pass _ hy _ hz.1 (Ne.symm hz.2.1)⟩
  exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,good⟩,key⟩

set_option maxHeartbeats 1300000

theorem third_element (ok : valid f rows = true) (size : f.prod = Fintype.card G)
    (small : A.card ≤ 250) (three : 3 ≤ A.card) (hf : IsZeroSumFree A) (key : ℕ)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) (hr : r ∈ rows) (hs : s ∈ rows)
    (i : r.tag = tag h x) (j : s.tag = tag h y)
    (changes : p.changes.all (validChange f) = true)
    (best : Least A (priority p) (priority p (tag h x) (tag h y)) f) :
    ∃ arg ∈ tasks f rows p, tripleTest f.prod A.card key rows p arg = false := by
  let adj := compatible (priority p) (priority p r.tag s.tag)
  have pass : Admissible h A adj := by
    unfold adj
    rw [i,j]
    exact least_tags h hf best
  let P := insert y ({x} : Finset G)
  have sub : P ⊆ A := insert_subset hy (singleton_subset_iff.mpr hx)
  have sz : P.card = 2 := by simp [P,ne.symm]
  have nonempty : (A \ P).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset sub,sz]
    omega
  obtain ⟨z,hz,top⟩ := exists_max_image (A \ P) (fun u => byteAt key (tag h u)) nonempty
  have first : keysIn h A P (neighbours rows adj r.tag s.tag) := by
    rw [i,j]
    exact neighbours_after h ok hf hx hy pass
  obtain ⟨t,ht,lab⟩ := List.mem_map.mp (first z hz)
  refine ⟨(r,s,t),?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨s,hs,?_⟩⟩
    have skip : skipPair f p r.tag s.tag = false := by
      rw [i,j]
      exact no_change h changes hf hx hy ne best
    simp only [skip,Bool.false_eq_true,↓reduceIte]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  let Q := insert z P
  let rest := before rows adj key r.tag s.tag t.tag
  have hq : Q ⊆ A := insert_subset (mem_sdiff.mp hz).1 sub
  have todo : (A \ Q).card = A.card-3 := by
    rw [card_sdiff_of_subset hq,show Q.card = 3 by
      rw [show Q = insert z P from rfl,card_insert_of_notMem (mem_sdiff.mp hz).2,sz]]
  have next : keysIn h A Q rest := by
    intro u hu
    simp only [Q,mem_sdiff,mem_insert,not_or] at hu
    have hu' := mem_sdiff.mpr ⟨hu.1,hu.2.2⟩
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp (first u hu')
    refine List.mem_map.mpr ⟨m,?_,eq⟩
    unfold rest before
    rw [List.mem_reverse,List.mem_filter,lab,eq]
    exact ⟨hm,Bool.and_eq_true_iff.mpr
      ⟨pass z (mem_sdiff.mp hz).1 _ hu.1 (Ne.symm hu.2.1),decide_eq_true (top u hu')⟩⟩
  have fresh : y ∉ insert x (∅ : Finset G) := by simp [ne.symm]
  have one := account_step h ok hr (x := x) i (notMem_empty x) (account_empty h (representative h))
  have two := account_step h ok hs (x := y) j fresh one
  have third := account_step h ok (List.mem_filter.mp ht).1 (x := z) lab (mem_sdiff.mp hz).2 two
  have test := viable_state h size small hf hq third
  rw [todo] at test
  have inside : ∀ m ∈ rest, m ∈ rows := by
    intro m mem
    simp only [rest,before,List.mem_reverse,List.mem_filter,neighbours] at mem
    exact mem.1.1
  have result := visit_complete h ok size small hf pass (A.card-3) _ hq _ _ _
    inside todo next third
  have count := positions h (rep_inj h hf) (rs := rest) next
  rw [todo] at count
  change (decide (rest.length < A.card-3) || _) = false
  rw [decide_eq_false (not_lt.mpr count),Bool.false_or]
  exact Bool.or_eq_false_iff.mpr ⟨by simpa using test,result⟩

#print axioms neighbours_after
#print axioms third_element

end Arxiv.«2612.03591».Exhaust.Orbit
