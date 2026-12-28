/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import axisstrip

/-!
# Kourovka 20.12. At most four hits on any part of the two strips
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

def stripA (g x : G) : Finset G := {1,x⁻¹,g^2,g*x⁻¹}
def stripB (g x : G) : Finset G := {1,x,x*g}

def stripPoint (g x t : G) :=
  [t,g*t,g^2*t,
    x⁻¹*t,g*(x⁻¹*t),
    x*t,g^2*(x*t),
    x*(g*t),g^2*(x*(g*t))]

def tally (S : Finset G) (z : G) : ℕ := if z ∈ S then 1 else 0

theorem strip_point (g x t : G) :
    stripA g x * stripB g x * {t} ⊆ (stripPoint g x t).toFinset := by
  intro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp ha
  rw [mem_singleton.mp hb]
  simp only [stripA,stripB,mem_insert,mem_singleton] at hi hj
  rcases hi with e|e|e|e <;> rcases hj with f|f|f <;> rw [e,f] <;>
    simp [stripPoint,pow_two,mul_assoc]

omit [Group G] in
theorem tally_sum (S : Finset G) (l : List G) :
    #(l.toFinset ∩ S) ≤ (l.map (tally S)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases ha : a ∈ S
    · rw [show insert a l.toFinset ∩ S = insert a (l.toFinset ∩ S) by
        ext v;by_cases v = a <;> simp_all]
      have u := card_insert_le a (l.toFinset ∩ S)
      rw [tally,ite_eq_left ha]
      omega
    rw [show insert a l.toFinset ∩ S = l.toFinset ∩ S by
      ext v;by_cases v = a <;> simp_all,tally,ite_eq_right ha,zero_add]
    exact ih

omit [Group G] in
theorem tally_two (S : Finset G) (a b : G) (gap : a ∈ S → b ∈ S → False) :
    tally S a + tally S b ≤ 1 := by
  unfold tally
  split <;> split <;> first | decide | grind

theorem tally_four (h : Beyond g x) (inc : ∀ z ∈ S, Strip g x z)
    (small : tally S p + tally S (g^n*p) ≤ 1)
    (hit : a ∈ S → b ∈ S → p ∈ Subgroup.zpowers g) :
    tally S a + tally S b + (tally S p + tally S (g^n*p)) ≤ 2 := by
  by_cases yes : a ∈ S ∧ b ∈ S
  · have m := hit yes.1 yes.2
    have u := (Subgroup.zpowers g).mul_mem
      ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers _) n) m
    have np : p ∉ S := fun e => (inc p e).off h m
    have nt : g^n*p ∉ S := fun e => (inc _ e).off h u
    simp [tally,yes.1,yes.2,np,nt]
  have k := tally_two S a b (fun u v => yes ⟨u,v⟩)
  omega

theorem Beyond.strip_cost (h : Beyond g x) (h2 : HasUniqueNProd 2 G)
    (inc : ∀ z ∈ S, Strip g x z) (out : t ∉ Subgroup.zpowers g) :
    #(stripA g x * stripB g x * {t} ∩ S) ≤ 4 := by
  have l : tally S (x⁻¹*t) + tally S (g*(x⁻¹*t)) ≤ 1 := by
    apply tally_two
    intro a b
    exact out (by simpa using (inc _ a).step (inc _ b) h2 h)
  have r (s : G) (off : s ∉ Subgroup.zpowers g) :
      tally S (x*s) + tally S (g^2*(x*s)) ≤ 1 := by
    apply tally_two
    intro a b
    exact off (by simpa using (inc _ a).jump (inc _ b) h2 h)
  have m := r t out
  have n := r (g*t) (fun k => out (by
    simpa using (Subgroup.zpowers g).mul_mem
      ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers _)) k))
  have first := tally_four h inc (n := 1) (p := x⁻¹*t) (by simpa using l)
    (a := t) (b := g^2*t) (fun a b => (inc _ a).jump (inc _ b) h2 h)
  rw [pow_one] at first
  have second := tally_four h inc m (a := t) (b := g*t)
    (fun a b => (inc _ a).step (inc _ b) h2 h)
  have third := tally_four h inc n (a := g*t) (b := g^2*t)
    (fun a b => (inc _ a).step (inc _ (by rwa [← mul_assoc,← pow_two])) h2 h)
  refine (card_le_card (inter_subset_inter (strip_point g x t) (Subset.refl S))).trans
    ((tally_sum _ _).trans ?_)
  simp only [stripPoint,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

#print axioms strip_point
#print axioms tally_sum
#print axioms tally_two
#print axioms tally_four
#print axioms Beyond.strip_cost

end Kourovka.«20.12»
