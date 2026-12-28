/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Directions

/-!
# A kernel-reducible signed-support search

The proposed bit operations are untrusted. For each group and each
candidate direction we check every output bit's source before using
the operation on masks of reachable and uniquely reachable sums.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Finset Support

/-- One shift, masked on the output side. -/
structure Lane where
  left : ℕ
  right : ℕ
  keep : ℕ

def move (a : ℕ) : List Lane → ℕ
  | [] => 0
  | l::ls => (((a >>> l.right) <<< l.left) &&& l.keep) ||| move a ls

def readers (y : ℕ) : List Lane → List ℕ
  | [] => []
  | l::ls =>
      if l.left ≤ y ∧ l.keep.testBit y = true then
        (l.right+(y-l.left)) :: readers y ls
      else readers y ls

structure Row where
  tag : ℕ
  lanes : List Lane

def subIndex : List ℕ → ℕ → ℕ → ℕ
  | [],_,_ => 0
  | d::ds,x,y => (x%d+d-y%d)%d + d * subIndex ds (x/d) (y/d)

def valid (f : List ℕ) (rows : List Row) : Bool :=
  (List.range f.prod).all fun y =>
    (y == 0 || subIndex f 0 y < y || rows.any fun r => r.tag == y) &&
    rows.all fun r => readers y r.lanes == [subIndex f y r.tag]

def excludes : List Row → ℕ → ℕ → ℕ → Bool
  | [],k,_,u => k != 0 || u == 0
  | r::rs,k,a,u =>
      if u == 0 || rs.length+1 < k then true
      else if k == 0 then false
      else excludes rs k a u &&
        (let b := move a r.lanes
         let v := move u r.lanes
         excludes rs (k-1) (a ||| b) ((u ||| v) &&& (a ^^^ b)))

def guess (f : List ℕ) : List Row :=
  let n := f.prod
  let keys := (List.range n).filter (fun j => 0 < j && j ≤ subIndex f 0 j)
  keys.map fun i =>
    let ops := (List.range (2*n)).filterMap fun t =>
      let keep := (List.range n).foldl (fun a y =>
        if n+y == subIndex f y i+t then a ||| (1 <<< y) else a) 0
      if keep == 0 then none else some (Lane.mk (t-n) (n-t) keep)
    ⟨i,ops⟩

def passes (f : List ℕ) (k : ℕ) : Bool :=
  let rs := guess f
  valid f rs && excludes rs k 1 1

theorem move_iff (a y : ℕ) (ls : List Lane) :
    (move a ls).testBit y = true ↔ ∃ x ∈ readers y ls, a.testBit x = true := by
  induction ls with
  | nil => simp [move,readers]
  | cons l ls ih =>
    simp only [move,readers,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih]
    split
    · next h => simp [h.1,h.2]
    · next h => grind

structure Labels (f : List ℕ) (G : Type*) [AddCommGroup G] where
  code : G → ℕ
  finite : ∀ x, code x < f.prod
  injective : Function.Injective code
  zero : code 0 = 0
  sub : ∀ x y, code (x-y) = subIndex f (code x) (code y)

variable {f : List ℕ} {G : Type*} [AddCommGroup G] (h : Labels f G)

theorem valid_keys {rs : List Row} (ok : valid f rs = true) {i : ℕ} (hi : i < f.prod)
    (nz : i ≠ 0) (le : i ≤ subIndex f 0 i) : i ∈ rs.map Row.tag := by
  obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  simpa [nz,not_lt.mpr le,List.mem_map] using a

theorem translate {rs : List Row} (ok : valid f rs = true)
    {r : Row} (hr : r ∈ rs) {x : G} (key : r.tag = h.code x) (a : ℕ) (y : G) :
    (move a r.lanes).testBit (h.code y) = a.testBit (h.code (y-x)) := by
  obtain ⟨_,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr (h.finite y)))
  have e := beq_iff_eq.mp (List.all_eq_true.mp b r hr)
  apply Bool.eq_iff_iff.mpr
  rw [move_iff,e,key,h.sub]
  simp

def Accounts [DecidableEq G] (w : G → G) (P : Finset G) (a u : ℕ) : Prop :=
  ∀ y : G, ((a.testBit (h.code y) = true) ↔ 0 < (reps P w y).card) ∧
    ((u.testBit (h.code y) = true) ↔ (reps P w y).card = 1)

variable [DecidableEq G] {w : G → G} {P : Finset G} {a u : ℕ}

theorem account_empty (w : G → G) : Accounts h w ∅ 1 1 := by
  intro y
  have hz : h.code y = 0 ↔ y = 0 := by rw [← h.zero,h.injective.eq_iff]
  by_cases hy : y = 0
  · have hr : reps ∅ w y = {∅} := by
      ext S
      simp [mem_reps,hy]
      rintro rfl
      simp
    simp [hy,h.zero,show reps ∅ w 0 = {∅} by rwa [hy] at hr]
  · have hr : reps ∅ w y = ∅ := by
      ext S
      simp [mem_reps]
      rintro rfl
      simpa using Ne.symm hy
    simp [hr,Nat.testBit_one_eq_true_iff_self_eq_zero,hz,hy]

theorem account_step {rs : List Row} (ok : valid f rs = true)
    {r : Row} (hr : r ∈ rs) {x : G} (key : r.tag = h.code (w x))
    (fresh : x ∉ P) (old : Accounts h w P a u) :
    Accounts h w (insert x P) (a ||| move a r.lanes)
      ((u ||| move u r.lanes) &&& (a ^^^ move a r.lanes)) := by
  intro y
  have ⟨s₁,u₁⟩ := old y
  have ⟨s₂,u₂⟩ := old (y-w x)
  simp only [reps_insert fresh,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
    translate h ok hr key,Bool.and_eq_true,Bool.or_eq_true,
    s₁,s₂,u₁,u₂]
  grind

#print axioms move_iff
#print axioms valid_keys
#print axioms translate
#print axioms account_empty
#print axioms account_step

end Arxiv.«2612.03591».Exhaust
