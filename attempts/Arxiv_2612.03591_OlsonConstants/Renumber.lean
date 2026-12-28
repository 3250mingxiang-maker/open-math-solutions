/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Traverse

/-!
# Minimizing an ordered pair over checked changes of labels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

def byteAt (p i : ℕ) : ℕ := (p >>> (8*i)) &&& 255

def validChange (f : List ℕ) (p : ℕ) : Bool :=
  let X := List.range f.prod
  byteAt p 0 == 0 &&
    X.all fun i =>
      let u := byteAt p i
      decide (u < f.prod ∧ (u = 0 → i = 0)) &&
        X.all fun j => byteAt p (subIndex f i j) == subIndex f u (byteAt p j)

def nextTag (f : List ℕ) (p i : ℕ) : ℕ := min (byteAt p i) (subIndex f 0 (byteAt p i))

variable {G : Type*} [AddCommGroup G] {f : List ℕ} {p : ℕ}

theorem valid_change (h : Labels f G) (ok : validChange f p = true) :
    ∃ t : Labels f G, ∀ x, t.code x = byteAt p (h.code x) := by
  simp only [validChange,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  let c : G → ℕ := byteAt p ∘ h.code
  have sub : ∀ x y, c (x-y) = subIndex f (c x) (c y) := by
    intro x y
    simp only [c,Function.comp_apply,h.sub]
    exact (ok.2 _ (h.finite x)).2 _ (h.finite y)
  have zero : c 0 = 0 := by simp [c,h.zero,ok.1]
  have inj : Function.Injective c := by
    intro x y eq
    have e : c (x-y) = 0 := by rw [sub,eq,←sub,sub_self,zero]
    have := (ok.2 _ (h.finite (x-y))).1.2 e
    rw [← h.zero,h.injective.eq_iff,sub_eq_zero] at this
    exact this
  exact ⟨⟨c,fun x => (ok.2 _ (h.finite x)).1.1,inj,zero,sub⟩,fun _ => rfl⟩

def tag (h : Labels f G) (x : G) : ℕ := h.code (representative h x)

theorem tag_eq (h : Labels f G) (x : G) :
    tag h x = min (h.code x) (h.code (-x)) := by
  unfold tag representative
  split <;> omega

theorem change_tag (h : Labels f G) (ok : validChange f p = true) :
    ∃ t : Labels f G, ∀ x, tag t x = nextTag f p (tag h x) := by
  obtain ⟨t,ht⟩ := valid_change h ok
  refine ⟨t,fun x => ?_⟩
  have eq (y : G) : nextTag f p (h.code y) = tag t y := by
    rw [nextTag,←ht,← t.zero,← t.sub,zero_sub,tag_eq]
  rw [show tag h x = h.code (representative h x) from rfl,eq]
  unfold representative
  split
  · rw [tag_eq,tag_eq,neg_neg,min_comm]
  · rfl

variable {A : Finset G} {rank : ℕ → ℕ → ℕ}

def Least (A : Finset G) (rank : ℕ → ℕ → ℕ) (b : ℕ) (f : List ℕ) : Prop :=
  ∀ (h : Labels f G) (x : G), x ∈ A → ∀ y ∈ A, x ≠ y → b ≤ rank (tag h x) (tag h y)

theorem least_pair (h : Labels f G) (big : 2 ≤ A.card) (rank : ℕ → ℕ → ℕ) :
    ∃ (t : Labels f G) (x y : G), x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
      Least A rank (rank (tag t x) (tag t y)) f := by
  classical
  let S (k : ℕ) := ∃ (t : Labels f G) (x y : G), x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
      rank (tag t x) (tag t y) = k
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp big
  have ex : ∃ k, S k := ⟨_,h,i,j,hi,hj,ne,rfl⟩
  obtain ⟨t,x,y,hx,hy,diff,eq⟩ := Nat.find_spec ex
  refine ⟨t,x,y,hx,hy,diff,?_⟩
  rw [eq]
  exact fun l u hu v hv huv => Nat.find_min' ex ⟨l,u,v,hu,hv,huv,rfl⟩

#print axioms valid_change
#print axioms tag_eq
#print axioms change_tag
#print axioms least_pair

end Arxiv.«2612.03591».Exhaust.Orbit
