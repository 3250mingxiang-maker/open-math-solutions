/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import parallel_lift
public import parallel_contra
public import parallel_terms

/-!
# Kourovka 20.12. Exactly two repeated prefixes for two parallel layers
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem TwoLayers.no_parallel (d : TwoLayers x y u C) (size : #C ≤ 5) : u ≠ y*x⁻¹ := by
  intro h
  subst u
  obtain ⟨dir,a,b,sep,sub⟩ := d.parallel_matching rfl
  rcases matched_columns d.yne.symm sep sub size with ⟨n,e⟩|⟨n,w,e⟩
  · obtain ⟨f,h,k⟩ := parallel_small d dir n e
    exact four_contradiction parallelTerms d.up h k
  obtain ⟨f,h,k⟩ := parallel_large d dir n e
  exact parallel_contradiction parallelTerms d.up h k

theorem TwoLayers.parallel_separate (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({x,y} : Finset G)) (hj : j ∈ ({x,y} : Finset G)) : i ≠ u*j := by
  intro e
  have ne : i ≠ j := fun a => d.une (mul_right_cancel (e.symm.trans (a.trans (one_mul _).symm)))
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ne rfl
  · apply d.reverse.no_parallel size
    rw [e,mul_inv_rev,mul_inv_cancel_left]
  · apply d.no_parallel size
    rw [e,mul_inv_cancel_right]
  exact ne rfl

theorem TwoLayers.exact_prefixes (d : TwoLayers x y u C) (size : #C ≤ 5) :
    Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} t ↔ t = 1 ∨ t = u := by
  refine ⟨fun h => ?_,?_⟩
  · by_contra! miss
    rcases d.parallel_extra size h miss.1 miss.2 with k|k
    · obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp (k (by simp : (1:G) ∈ _))
      obtain ⟨_,j,hj,f⟩ := mem_rowSet.mp (k (by simp : u ∈ _))
      rw [one_mul] at e
      rw [mem_insert] at hi hj
      exact d.parallel_separate size
        (hi.resolve_left (fun z => miss.1 (e.symm.trans z)))
        (hj.resolve_left (fun z => miss.2 (by rw [← f,z,mul_one]))) (e.trans f.symm)
    obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp (k (by simp : x⁻¹ ∈ _))
    obtain ⟨_,j,hj,f⟩ := mem_rowSet.mp (k (by simp : u*x⁻¹ ∈ _))
    have move (c : G) (hc : c ∈ ({1,x,y} : Finset G)) (nc : c ≠ x) :
        x⁻¹*c ∈ ({x⁻¹,x⁻¹*y} : Finset G) := by
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · simp
      · exact (nc rfl).elim
      simp
    rw [mul_assoc] at f
    exact d.flip.parallel_separate size
      (move _ hi (fun z => miss.1 (by rw [← e,z,inv_mul_cancel])))
      (move _ hj (fun z => miss.2 (by rw [← f,z,inv_mul_cancel,mul_one]))) (e.trans f.symm)
  rintro (rfl|rfl)
  · exact d.marked.first.multiple d.bad
  exact d.marked.second.multiple d.bad

#print axioms TwoLayers.no_parallel
#print axioms TwoLayers.parallel_separate
#print axioms TwoLayers.exact_prefixes

end Kourovka.«20.12»
