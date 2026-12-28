/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import quotient_maps

/-!
# Kourovka 20.12. Two available rows when each row has at most two free letters
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {u v w t l d s : G}

omit [Group G] in
theorem four_exhaust (cb : #B = 4) (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y)
    (hi : u ∈ B) (hj : v ∈ B) (ij : u ≠ v)
    (ix : u ≠ x) (iy : u ≠ y) (jx : v ≠ x) (jy : v ≠ y)
    (hz : z ∈ B) (zx : z ≠ x) (zy : z ≠ y) : z = u ∨ z = v := by
  have sub : ({x,y} : Finset G) ⊆ B := by simp [insert_subset_iff,singleton_subset_iff,hx,hy]
  have size := card_sdiff_add_card_eq_card sub
  simp only [cb,card_insert_of_notMem (show x ∉ ({y} : Finset G) by simp [xy]),
    card_singleton] at size
  exact exhaust_two (B := B \ {x,y}) (by omega)
    (by simp [hi,ix,iy]) (by simp [hj,jx,jy]) ij z (by simp [hz,zx,zy])

theorem available_lifts (bad : ¬ Triple A B C) (cb : #B = 4) (hx : x ∈ A)
    (hu : u ∈ B) (hv : v ∈ B) (uv : u ≠ v)
    (mu : Multiple A B (x*u)) (mv : Multiple A B (x*v))
    (hy : y ∈ B) (oy : ¬ Multiple A B (x*y))
    (ht : t ∈ B*C) (hit : UniqueMul A (B*C) x t) : ∃ c ∈ C, y*c = t := by
  obtain ⟨i,hi,d,hd,j,hj,e,he,ij,l,r,oi,oj⟩ := two_columns bad hx ht hit
  have eq := four_exhaust cb hu hv uv hi hj ij
    (fun h => oi (h.symm ▸ mu)) (fun h => oi (h.symm ▸ mv))
    (fun h => oj (h.symm ▸ mu)) (fun h => oj (h.symm ▸ mv))
    hy (fun h => oy (h.symm ▸ mu)) (fun h => oy (h.symm ▸ mv))
  rcases eq with rfl|rfl
  · exact ⟨d,hd,l⟩
  exact ⟨e,he,r⟩

theorem Available.exhaust (av : Available A B C x) (bad : ¬ Triple A B C)
    (cb : #B = 4) (hu : u ∈ B) (hv : v ∈ B) (uv : u ≠ v)
    (mu : Multiple A B (x*u)) (mv : Multiple A B (x*v))
    (hw : w ∈ B) (mw : Multiple A B (x*w)) : w = u ∨ w = v := by
  obtain ⟨t,ht,hit⟩ := av.2
  obtain ⟨i,hi,_,_,j,hj,_,_,ij,_,_,oi,oj⟩ := two_columns bad av.1 ht hit
  exact four_exhaust cb hi hj ij hu hv uv
    (fun h => oi (h ▸ mu)) (fun h => oj (h ▸ mu))
    (fun h => oi (h ▸ mv)) (fun h => oj (h ▸ mv))
    hw (fun h => oi (h ▸ mw)) (fun h => oj (h ▸ mw))

/-- At the cut A,BC two different first coordinates occur. -/
theorem two_live_rows (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) :
    ∃ x y, x ≠ y ∧ Available A B C x ∧ Available A B C y := by
  have ha := card_pos.mp (show 0 < #A by omega)
  have hb := card_pos.mp (show 0 < #B by omega)
  obtain ⟨a,h,t,ht,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty ha (hb.mul hc)
  obtain ⟨u,hu,v,hv,uv,mu,mv⟩ := two_colliding_columns h2 bad ca hb hc h
  obtain ⟨i,hi,_,_,j,hj,_,_,ij,_,_,oi,oj⟩ := two_columns bad h ht un
  let g := a*j*i⁻¹*a⁻¹
  have e : g*(a*i) = a*j := by unfold g; group
  have f : g⁻¹*(a*j) = a*i := by rw [← e,inv_mul_cancel_left]
  have ne : g ≠ 1 := fun eq => ij (mul_left_cancel (by rw [eq,one_mul] at e; exact e))
  obtain ⟨b,k,r,hr,l,gap,_⟩ := directional_unique h2 ha (hb.mul hc) ne ne
  refine ⟨a,b,?_,⟨h,t,ht,un⟩,k,r,hr,l⟩
  rintro rfl
  obtain ⟨c,cc,ll⟩ := available_lifts bad cb h hu hv uv mu mv hi oi hr l
  obtain ⟨d,dc,rr⟩ := available_lifts bad cb h hu hv uv mu mv hj oj hr l
  rcases gap with out|out
  · apply out
    rw [← ll,← mul_assoc a,← mul_assoc g,e,mul_assoc]
    exact mul_mem_mul h (mul_mem_mul hj cc)
  · apply out
    rw [← rr,← mul_assoc a,← mul_assoc g⁻¹,f,mul_assoc]
    exact mul_mem_mul h (mul_mem_mul hi dc)

theorem live_multiple (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) (m : Multiple A B g) :
    ∃ x, Available A B C x ∧ ∃ w ∈ B, x*w = g := by
  obtain ⟨u,v,ne,l,r⟩ := two_live_rows h2 bad ca cb hc
  by_contra out
  have sub : rowSet A B g ⊆ A \ {u,v} := by
    intro z hz
    obtain ⟨ha,w,hw,eq⟩ := mem_rowSet.mp hz
    refine mem_sdiff.mpr ⟨ha,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact out ⟨z,l,w,hw,eq⟩
    exact out ⟨z,r,w,hw,eq⟩
  have sd := card_sdiff_add_card_eq_card (show ({u,v} : Finset G) ⊆ A by simp [insert_subset_iff,singleton_subset_iff,l.1,r.1])
  simp [ne,ca] at sd
  have big := m.row_card.trans (card_le_card sub)
  omega

#print axioms four_exhaust
#print axioms available_lifts
#print axioms Available.exhaust
#print axioms two_live_rows
#print axioms live_multiple

end Kourovka.«20.12»
