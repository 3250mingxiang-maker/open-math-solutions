/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import twelve

/-!
# Kourovka 20.12. A third suffix equality with the unit letter must land at a paired start
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem PairPattern.members (h : PairPattern x y a b C) :
    a ∈ C ∧ b ∈ C ∧ y⁻¹*x*a ∈ C ∧ y⁻¹*x*b ∈ C :=
  ⟨h.starts _ (by simp),h.starts _ (by simp),h.ends _ (by simp),h.ends _ (by simp)⟩

theorem PairPattern.labels (h : PairPattern x y a b C) :
    ({x*a,x*b} : Finset G) ⊆ doubleEnds x y C := by
  obtain ⟨ha,hb,ka,kb⟩ := h.members
  exact insert_subset_iff.mpr ⟨double_hit ha ka,singleton_subset_iff.mpr (double_hit hb kb)⟩

theorem Twelve.spare (h : Twelve x y u C) :
    ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ ∀ s ∈ ({i,j} : Finset G),
      UniqueMul {1,x,y} C 1 s ∧ UniqueMul {1,x,y} C x s := by
  have d := h.mixed
  have p := d.marked.survives d.up d.bad d.full d.size d.last
    (show (1 : Finset G).Nonempty from ⟨1,mem_singleton_self _⟩)
  rw [mul_one] at p
  obtain ⟨i,hi,j,hj,ne,k,l⟩ := p
  have g : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 1 := ⟨by simp,1,by simp,one_mul _⟩
  have f : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 x := ⟨by simp,x⁻¹,by simp,inv_mul_cancel _⟩
  refine ⟨i,hi,j,hj,ne,fun s hs => ?_⟩
  rcases mem_insert.mp hs with rfl|e
  · exact ⟨g.free_cell k,f.free_cell k⟩
  rw [mem_singleton.mp e]
  exact ⟨g.free_cell l,f.free_cell l⟩

theorem Twelve.return_start (h : Twelve x y u C) (pat : PairPattern x y a b C)
    (ht : t ∈ C) (hit : x*t ∈ C) : x*t = a ∨ x*t = b := by
  obtain ⟨i,hi,j,hj,ij,k⟩ := h.spare
  have nx := h.mixed.grid.xne
  have xy := (three_distinct h.mixed.size rfl).2.2
  have outside (s : G) (hs : s ∈ ({i,j} : Finset G)) :
      s ≠ a ∧ s ≠ b ∧ s ≠ t ∧ s ≠ x*t := by
    have ⟨l,r⟩ := k s hs
    have miss (p : G) (hp : p ∈ ({a,b} : Finset G)) : s ≠ p := by
      rintro rfl
      exact xy.symm (r (show y ∈ ({1,x,y} : Finset G) by simp) (pat.ends _ hp) (by group)).1
    refine ⟨miss _ (by simp),miss _ (by simp),?_,?_⟩
    · rintro rfl
      exact nx.symm (r (show (1:G) ∈ ({1,x,y} : Finset G) by simp) hit (one_mul _)).1
    intro e
    exact nx (l (show x ∈ ({1,x,y} : Finset G) by simp) ht (by rw [one_mul,e])).1
  have oi := outside i (by simp)
  have oj := outside j (by simp)
  have ta : t ≠ a := fun e => pat.off t (by simp [e]) hit
  have tb : t ≠ b := fun e => pat.off t (by simp [e]) hit
  have xt : x*t ≠ t := fun e => nx (mul_right_cancel (e.trans (one_mul _).symm))
  by_contra! miss
  have low : ({i,j,x*t,t,a,b} : Finset G) ⊆ C := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hi,hj,hit,ht,pat.members.1,pat.members.2.1⟩
  have six : #({i,j,x*t,t,a,b} : Finset G) = 6 := by
    simp [ij,oi.1,oi.2.1,oi.2.2.1,oi.2.2.2,oj.1,oj.2.1,oj.2.2.1,oj.2.2.2,
      ta,tb,xt,miss.1,miss.2,pat.ne]
  have n := card_le_card low
  rw [six,h.size] at n
  omega

theorem Twelve.no_back (h : Twelve x y u C) (hit : x*t = a) : t ≠ y⁻¹*x*a := by
  intro e
  rw [e,← mul_assoc _ _ a] at hit
  have m := mul_right_cancel (hit.trans (one_mul a).symm)
  have f : y = x^2 := by
    calc
      y = x*(x*(y⁻¹*x))⁻¹*x := by group
      _ = x^2 := by simp [m,pow_two]
  exact h.dir.1.off (f.symm ▸ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 2))

theorem Twelve.third (h : Twelve x y u C) (pat : PairPattern x y a b C)
    (none : otherEnds x y C = ∅) :
    ∃ t ∈ C, y⁻¹*x*t ∈ C ∧ t ≠ a ∧ t ≠ b := by
  have n := h.three
  rw [none,card_empty] at n
  have z : #({x*a,x*b} : Finset G) = 2 := card_pair (fun e => pat.ne (mul_left_cancel e))
  have r := card_sdiff_of_subset pat.labels
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(doubleEnds x y C \ {x*a,x*b}) by omega)
  obtain ⟨k,f⟩ := mem_sdiff.mp hi
  obtain ⟨s,hs,e⟩ := mem_image.mp (mem_inter.mp k).1
  obtain ⟨t,ht,g⟩ := mem_image.mp (mem_inter.mp k).2
  have ts : t = y⁻¹*x*s := by rw [mul_assoc,e,← g,inv_mul_cancel_left]
  rw [← e] at f
  exact ⟨s,hs,ts ▸ ht,fun k => f (by rw [k];simp),fun k => f (by rw [k];simp)⟩

#print axioms PairPattern.members
#print axioms PairPattern.labels
#print axioms Twelve.spare
#print axioms Twelve.return_start
#print axioms Twelve.no_back
#print axioms Twelve.third

end Kourovka.«20.12»
