/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests
/-!
Middle-word bounds from two contacts, writing the last factor inverted.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
variable {B L R I J S : Finset G} {n : ℕ}

def BlockDiam (B L : Finset G) (n : ℕ) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a⁻¹*b ∈ (B*B⁻¹)^n

def BlockHit (B L R S : Finset G) : Prop :=
  ∃ a ∈ L, ∃ d ∈ R, ∃ b ∈ B, ∃ e ∈ B, ∃ i ∈ S, ∃ j ∈ S, a*b*i⁻¹ = d*e*j⁻¹

theorem hit_of_smaller (good : Triple L B S⁻¹) (bad : ¬ Triple (L ∪ R) B S⁻¹) :
    BlockHit B L R S := by
  obtain ⟨a,ha,b,hb,c,hc,un⟩ := good
  by_contra no
  apply bad
  refine ⟨a,mem_union_left _ ha,b,hb,c,hc,?_⟩
  intro d hd e he f hf eq
  rcases mem_union.mp hd with h|h
  · exact un d h e he f hf eq
  apply False.elim
  apply no
  refine ⟨a,ha,d,h,b,hb,e,he,c⁻¹,?_,f⁻¹,?_,?_⟩
  · simpa using inv_mem_inv hc
  · simpa using inv_mem_inv hf
  simpa only [inv_inv] using eq.symm

theorem shifted_middle (B : Finset G) (n : ℕ) :
    B*(B⁻¹*B)^n*B⁻¹ = (B*B⁻¹)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (B⁻¹*B),pow_succ (B*B⁻¹) (n+1),← ih]
    simp only [mul_assoc]

theorem hit_distance {a d b e i j : G} (hb : b ∈ B) (he : e ∈ B)
    (eq : a*b*i⁻¹ = d*e*j⁻¹) (dist : i⁻¹*j ∈ (B⁻¹*B)^n) :
    a⁻¹*d ∈ (B*B⁻¹)^(n+1) := by
  rw [← shifted_middle]
  refine mem_mul.mpr ⟨_,mul_mem_mul hb dist,_,inv_mem_inv he,?_⟩
  calc
    b*(i⁻¹*j)*e⁻¹ = a⁻¹*(a*b*i⁻¹)*j*e⁻¹ := by group
    _ = a⁻¹*d := by rw [eq]; group

theorem diameter_union (left : BlockDiam B L 1) (right : BlockDiam B R 1)
    (hit : BlockHit B L R S) (cols : BlockDiam B⁻¹ S n) :
    BlockDiam B (L ∪ R) (n+3) := by
  obtain ⟨a,ha,d,hd,b,hb,e,he,i,hi,j,hj,eq⟩ := hit
  have near : ∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ (B⁻¹*B)^n := by
    simpa only [BlockDiam,inv_inv] using cols
  have f := hit_distance hb he eq (near i hi j hj)
  have g := hit_distance he hb eq.symm (near j hj i hi)
  let P := B*B⁻¹
  have one : 1 ∈ P := by simpa [P] using mul_mem_mul hb (inv_mem_inv hb)
  have keep {u : G} (h : u ∈ P^(1:ℕ)) : u ∈ P^(n+3) := by
    have aux : ∀ k : ℕ, u ∈ P^(k+1) := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [pow_succ]
        simpa using mul_mem_mul ih one
    exact aux (n+2)
  have join {x y l r : G} (u : x⁻¹*l ∈ P^(1:ℕ)) (v : l⁻¹*r ∈ P^(n+1))
      (w : r⁻¹*y ∈ P^(1:ℕ)) : x⁻¹*y ∈ P^(n+3) := by
    rw [pow_one] at u w
    rw [pow_succ,pow_succ' P (n+1)]
    simpa only [mul_assoc,mul_inv_cancel_left] using mul_mem_mul (mul_mem_mul u v) w
  intro x hx y hy
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · exact keep (left x h y k)
  · exact join (left x h a ha) f (right d hd y k)
  · exact join (right x h d hd) g (left a ha y k)
  · exact keep (right x h y k)

theorem matching_radius (a : BlockDiam B L 1) (b : BlockDiam B R 1)
    (c : BlockDiam B⁻¹ I 1) (d : BlockDiam B⁻¹ J 1)
    (first : BlockHit B L R I ∨ BlockHit B L R J)
    (second : BlockHit B⁻¹ I J (L ∪ R)) :
    BlockDiam B (L ∪ R) 4 ∧ BlockDiam B⁻¹ (I ∪ J) 7 := by
  have k : BlockDiam B (L ∪ R) 4 :=
    first.elim (fun h => diameter_union a b h c) (fun h => diameter_union a b h d)
  exact ⟨k,diameter_union (n := 4) c d second (by simpa only [inv_inv] using k)⟩

theorem middle_ball_ratio {p q : G} (hp : p ∈ (B*B⁻¹)^n*B)
    (hq : q ∈ (B*B⁻¹)^n*B) : p*q⁻¹ ∈ (B*B⁻¹)^(n+1+n) := by
  have rev : ∀ m : ℕ, ∀ g ∈ (B*B⁻¹)^m, g⁻¹ ∈ (B*B⁻¹)^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro g hg
      rw [pow_succ] at hg
      obtain ⟨v,hv,d,hd,rfl⟩ := mem_mul.mp hg
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hd
      have hy' : y⁻¹ ∈ B := by simpa using inv_mem_inv hy
      rw [mul_inv_rev,mul_inv_rev,pow_succ']
      exact mul_mem_mul (mul_mem_mul hy' (inv_mem_inv hx)) (ih v hv)
  obtain ⟨l,hl,b,hb,rfl⟩ := mem_mul.mp hp
  obtain ⟨r,hr,c,hc,rfl⟩ := mem_mul.mp hq
  rw [pow_add,pow_succ]
  simpa only [mul_inv_rev, mul_assoc] using
    mul_mem_mul (mul_mem_mul hl (mul_mem_mul hb (inv_mem_inv hc))) (rev n r hr)

omit [DecidableEq G] in
theorem diagonal_square {p q r s w z : G} (a : p = w*q*z) (b : r*z = w*s) :
    (w*(q*r⁻¹))^2 = (p*s⁻¹)*(q*r⁻¹) ∧ z = r⁻¹*w*s := by
  have h : z = r⁻¹*w*s := by
    rw [mul_assoc,← b]
    group
  exact ⟨by rw [a,h,pow_two]; simp only [mul_assoc,mul_inv_cancel_left], h⟩

theorem diagonal_square_radius {p q r s w z : G}
    (hp : p ∈ (B*B⁻¹)^ (2 : ℕ)*B) (hq : q ∈ (B*B⁻¹)^ (2 : ℕ)*B)
    (hr : r ∈ (B*B⁻¹)^ (2 : ℕ)*B) (hs : s ∈ (B*B⁻¹)^ (2 : ℕ)*B)
    (a : p = w*q*z) (b : r*z = w*s) :
    ∃ u ∈ (B*B⁻¹)^(5 : ℕ), (w*u)^2 ∈ (B*B⁻¹)^(10 : ℕ) ∧ z = r⁻¹*w*s := by
  have h := diagonal_square a b
  refine ⟨_,middle_ball_ratio hq hr,?_,h.2⟩
  rw [h.1, show (10 : ℕ) = 5+5 by rfl, pow_add]
  exact mul_mem_mul (middle_ball_ratio hp hs) (middle_ball_ratio hq hr)

#print axioms hit_of_smaller
#print axioms shifted_middle
#print axioms hit_distance
#print axioms diameter_union
#print axioms matching_radius
#print axioms middle_ball_ratio
#print axioms diagonal_square
#print axioms diagonal_square_radius
end Kourovka.«20.12»
