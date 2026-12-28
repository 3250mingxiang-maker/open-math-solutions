/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ProjectedRow

/-!
# A centered choice in two opposite pairs modulo five
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000

variable {a b c i j p r s : ℕ}

theorem small_five : ∀ b c : Fin 4, ∀ i j : Fin 5,
    1 ≤ b.val → 1 ≤ c.val → (b.val+c.val > 2 ∨ (i.val ≤ b.val ∧ j.val ≤ c.val)) →
      ∃ r s : Fin 4, r.val ≤ b.val ∧ s.val ≤ c.val ∧
        (r.val + 2*s.val)%5 = (i.val + 2*j.val)%5 ∧
        b.val*b.val + c.val*c.val ≤
          4*(r.val*(b.val-r.val) + s.val*(c.val-s.val)) +
            (if r.val = i.val ∧ s.val = j.val then 5 else 10) := by
  decide +kernel

theorem short_row (hb : 0 < b) (hi : i ≤ b) :
    ∃ (d : Fin 4) (u : Fin 5) (x : ℕ), b = d.val + 2*x ∧ 0 < d.val ∧
      i%5 = (u.val+x)%5 ∧ (d.val = 1 → u.val ≤ d.val) := by
  by_cases low : b ≤ 1
  · exact ⟨1,⟨i,by omega⟩,0,by simp; omega,by decide,by simp,by simp; omega⟩
  let x := (b-2)/2
  refine ⟨⟨b-2*x,by dsimp [x];omega⟩,⟨(i+5-x%5)%5,by omega⟩,x,?_,?_,?_,?_⟩
  all_goals dsimp [x]; omega

theorem near_five (hb : 0 < b) (hc : 0 < c) (hi : i ≤ b) (hj : j ≤ c) :
    ∃ r ≤ b, ∃ s ≤ c, (r+2*s)%5 = (i+2*j)%5 ∧
      b*b + c*c ≤ 4*(r*(b-r)+s*(c-s)) + (if r = i ∧ s = j then 5 else 10) := by
  obtain ⟨d,u,x,eb,hd,eu,lu⟩ := short_row hb hi
  obtain ⟨e,v,y,ec,he,ev,lv⟩ := short_row hc hj
  have low : d.val + e.val > 2 ∨ u.val ≤ d.val ∧ v.val ≤ e.val := by
    by_cases lt : d.val + e.val > 2
    · exact .inl lt
    · exact .inr ⟨lu (by omega),lv (by omega)⟩
  obtain ⟨z,w,hz,hw,modulus,ineq⟩ := small_five d e u v hd he low
  refine ⟨z.val+x,by omega,w.val+y,by omega,by omega,?_⟩
  have a : (z.val+x = i ∧ w.val+y = j) → (z.val = u.val ∧ w.val = v.val) := by omega
  subst b c
  rw [show d.val+2*x-(z.val+x) = d.val-z.val+x by omega,
      show e.val+2*y-(w.val+y) = e.val-w.val+y by omega]
  have h :
      (if z.val = u.val ∧ w.val = v.val then 5 else 10) ≤
      (if z.val+x = i ∧ w.val+y = j then 5 else 10) := by
    split <;> split <;> omega
  zify [hz,hw] at ineq h ⊢
  nlinarith only [ineq,h]

#print axioms small_five
#print axioms short_row
#print axioms near_five

end Arxiv.«2612.03591».Fibres
