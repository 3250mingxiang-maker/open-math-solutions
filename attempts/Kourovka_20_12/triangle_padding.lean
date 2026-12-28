/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import named_tables

/-!
# Kourovka 20.12. Excluding both middle triangles by commutation and padding
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {P F : Finset G} {o u w t : G} {d : MarkTable}

theorem square_cap (ho : o ∈ P \ F) (hxy : x*(y*o) ∈ P \ F)
    (hyx : y*(x*o) ∈ P \ F) (ht : t ∈ P)
    (tx : x*(x*o) = t) (ty : y*(y*o) = t)
    (sub : ∀ g ∈ F, g = t ∨ g = y*o ∨ g = x*o) :
    Ends P F {1,x,y} t t := by
  let X : Finset G := {1,x,y}
  have h1 : (1 : G) ∈ X := by simp [X]
  have hx : x ∈ X := by simp [X]
  have hy : y ∈ X := by simp [X]
  have endpt : t ∈ X * P := mem_mul.mpr ⟨1,h1,t,ht,one_mul _⟩
  have sq : x*x = y*y := mul_right_cancel
    (show x*x*o = y*y*o by rw [mul_assoc,mul_assoc,tx,ty])
  have xt : x*t ∈ X * (P \ F) := by
    rw [← tx,← mul_assoc x x,sq,mul_assoc]
    exact mul_mem_mul hy hyx
  have yt : y*t ∈ X * (P \ F) := by
    rw [← ty,← mul_assoc y y,← sq,mul_assoc]
    exact mul_mem_mul hx hxy
  refine ⟨endpt,endpt,?_⟩
  intro z hz out
  obtain ⟨l,hl,g,hg,rfl⟩ := mem_mul.mp hz
  have mem : g ∈ F := by
    by_contra h
    exact out (mul_mem_mul hl (mem_sdiff.mpr ⟨hg,h⟩))
  left
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with e|e|e <;> rw [e] at out ⊢ <;>
    rcases sub g mem with k|k|k <;> rw [k] at out ⊢
  · exact one_mul _
  · rw [one_mul] at out
    exact (out (mul_mem_mul hy ho)).elim
  · rw [one_mul] at out
    exact (out (mul_mem_mul hx ho)).elim
  · exact (out xt).elim
  · exact (out (mem_mul.mpr ⟨1,h1,_,hxy,one_mul _⟩)).elim
  · exact tx
  · exact (out yt).elim
  · exact ty
  exact (out (mem_mul.mpr ⟨1,h1,_,hyx,one_mul _⟩)).elim

def markSet (p : Fin 3 → G) := Finset.univ.image p

theorem ExactMarks.clear (H : ExactMarks A B C a b p d)
    {s : Fin 3} {j : Fin 4} (free : ¬ ∃ q, s ≠ q ∧ d q s = j) :
    a s * b j ∈ (A*B) \ markSet p := by
  refine mem_sdiff.mpr ⟨mul_mem_mul (H.row _) (H.mid _),?_⟩
  intro mem
  obtain ⟨q,_,eq⟩ := mem_image.mp mem
  exact free (H.only _ _ (eq ▸ H.live q))

theorem ExactMarks.restrict (H : ExactMarks A B C a b p d) :
    ActiveIn (A*B) C (markSet p) := by
  intro w hw c hc u
  obtain ⟨q,rfl⟩ := H.covers _ ⟨hw,c,hc,u⟩
  exact mem_image_of_mem _ (mem_univ _)

theorem ExactMarks.no_square (H : ExactMarks A B C a b p squareTable)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty) : False := by
  let x := a 1 * (a 0)⁻¹
  let y := a 2 * (a 0)⁻¹
  let o := a 0 * b 0
  have L (j : Fin 4) : x * (a 0 * b j) = a 1 * b j := by
    rw [← mul_assoc]
    simp [x,mul_assoc]
  have R (j : Fin 4) : y * (a 0 * b j) = a 2 * b j := by
    rw [← mul_assoc]
    simp [y,mul_assoc]
  have l : x*o = p 2 := (L 0).trans (H.mark 2 1 (by decide))
  have r : y*o = p 1 := (R 0).trans (H.mark 1 2 (by decide))
  have el : x*o = a 0 * b 1 := l.trans (H.mark 2 0 (by decide)).symm
  have er : y*o = a 0 * b 2 := r.trans (H.mark 1 0 (by decide)).symm
  have cap : Ends (A*B) (markSet p) {1,x,y} (p 0) (p 0) := by
    refine square_cap (o := o) ?_ ?_ ?_ (H.live 0).1 ?_ ?_ ?_
    · exact H.clear (s := 0) (j := 0) (by decide)
    · rw [er,L]
      exact H.clear (by decide)
    · rw [el,R]
      exact H.clear (by decide)
    · rw [el,L]
      exact H.mark 0 1 (by decide)
    · rw [er,R]
      exact H.mark 0 2 (by decide)
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    rw [l,r]
    fin_cases i <;> simp
  exact (cap.force H.restrict h2 bad ⟨_,H.mid 0⟩ hc).1 rfl

theorem ExactMarks.no_cross (H : ExactMarks A B C a b p crossedTable)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty) : False := by
  have l : a 0 * b 1 = a 1 * b 0 :=
    (H.mark 2 0 (by decide)).trans (H.mark 2 1 (by decide)).symm
  have r : a 0 * b 2 = a 2 * b 0 :=
    (H.mark 1 0 (by decide)).trans (H.mark 1 2 (by decide)).symm
  have m : a 1 * b 2 = a 2 * b 1 :=
    (H.mark 0 1 (by decide)).trans (H.mark 0 2 (by decide)).symm
  apply H.outer.no_commute h2 bad ⟨_,H.mid 0⟩ hc (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  show _ * _ = _ * _
  conv_lhs => rw [read_step r]
  conv_rhs => rw [read_step l]
  simp only [mul_assoc]
  rw [← mul_assoc (a 1),← mul_assoc (a 2),m]

#print axioms square_cap
#print axioms ExactMarks.clear
#print axioms ExactMarks.restrict
#print axioms ExactMarks.no_square
#print axioms ExactMarks.no_cross

end Kourovka.«20.12»
