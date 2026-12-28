/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import chain_forms

/-!
# Kourovka 20.12. Four possibilities for the five columns after changes of coordinates
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

def forkThree (x y v : G) : Finset G :=
  {1,y⁻¹*x,x⁻¹,v,y⁻¹*x*v}

def forkFour (x y w : G) : Finset G :=
  {1,y⁻¹*x,x⁻¹*y*x⁻¹,x⁻¹,w}

def ForkCase (x y u : G) : Prop :=
  (∃ v, Twelve x y u (forkThree x y v) ∧ PairPattern x y 1 v (forkThree x y v)) ∨
    ∃ w, Twelve x y u (forkFour x y w) ∧ PairPattern x y 1 (x⁻¹*y*x⁻¹) (forkFour x y w)

theorem Twelve.link_unit (h : Twelve x y u C) (pat : PairPattern x y a b C)
    (ht : t ∈ C) (hit : x*t = a) : ForkCase x y u := by
  have et : t = x⁻¹*a := by rw [← hit,inv_mul_cancel_left]
  have ea := h.no_back hit
  have out := pat.off a (by simp)
  have ta : t ≠ a := by
    intro e
    rw [e] at hit
    exact out (by rw [hit];exact pat.members.1)
  have tb : t ≠ b := by
    intro e
    rw [e] at hit
    exact pat.off b (by simp) (by rw [hit];exact pat.members.1)
  have k := pat.shift a⁻¹
  rw [mul_inv_cancel] at k
  have l := h.shift a⁻¹
  by_cases eb : t = y⁻¹*x*b
  · obtain ⟨w,e⟩ := pat.list h.size
    have f : b*a⁻¹ = x⁻¹*y*x⁻¹ := by
      calc
        b*a⁻¹ = x⁻¹*y*(y⁻¹*x*b)*a⁻¹ := by group
        _ = x⁻¹*y*x⁻¹ := by rw [← eb,et];group
    have eq : band C a⁻¹ = forkFour x y (w*a⁻¹) := by
      rw [e,← eb,et]
      simp only [forkFour,band,image_insert,image_singleton,mul_inv_cancel_right,
        mul_inv_cancel,f]
    rw [eq] at l
    rw [f,eq] at k
    exact .inr ⟨_,l,k⟩
  have e := pat.replace h.size ht ta tb ea eb
  have eq : band C a⁻¹ = forkThree x y (b*a⁻¹) := by
    rw [e,et]
    simp only [forkThree,band,image_insert,image_singleton,← mul_assoc,
      mul_inv_cancel_right,mul_inv_cancel]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  rw [eq] at l k
  exact .inl ⟨_,l,k⟩

theorem Twelve.forks (h : Twelve x y u C) (ht : t ∈ C) (hit : x*t ∈ C) :
    ForkCase x y u := by
  obtain ⟨a,b,pat⟩ := h.pair
  rcases h.return_start pat ht hit with f|f
  · exact h.link_unit pat ht f
  exact h.link_unit pat.exchange ht f

theorem Twelve.forms (h : Twelve x y u C) :
    ChainCase x y u ∨ ForkCase x y u ∨ ForkCase y x u⁻¹ := by
  by_cases none : otherEnds x y C = ∅
  · exact .inl (h.chains none)
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr none
  obtain ⟨hc,j⟩ := mem_inter.mp hi
  rcases mem_union.mp j with j|j
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp j
    exact .inr (.inl (h.forks ht hc))
  obtain ⟨t,ht,rfl⟩ := mem_image.mp j
  exact .inr (.inr (h.flip.forks ht hc))

theorem four_forms_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    ChainCase x y u ∨ ForkCase x y u ∨ ForkCase y x u⁻¹ := (twelve_85 h2 g).forms

#print axioms Twelve.link_unit
#print axioms Twelve.forks
#print axioms Twelve.forms
#print axioms four_forms_85

end Kourovka.«20.12»
