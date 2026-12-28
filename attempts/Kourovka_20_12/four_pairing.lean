/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import no_two_blocks

/-!
# Kourovka 20.12. Every reversed marking supplies the two required pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem TwoLayers.omits (d : TwoLayers x y u C) (hi : i ∈ ({1,u} : Finset G)) :
    Omitted {1,x⁻¹,u,u*x⁻¹} {1,x,y} i y := by
  have count : #(rowSet {1,x⁻¹,u,u*x⁻¹} {1,x,y} i) = 2 := by
    rcases mem_insert.mp hi with rfl|e
    · exact d.marked.left
    rw [mem_singleton.mp e];exact d.marked.right
  obtain ⟨k,hk⟩ := omitted_of_double d.size count
  have ne (a : G) (ha : a ∈ ({1,x} : Finset G)) : a ≠ k :=
    (hk.2 _ (mark_uses hi ha y).1).mp (mark_uses hi ha y).2
  have k1 := ne 1 (by simp)
  have kx := ne x (by simp)
  have c := hk.1
  simp only [mem_insert,mem_singleton] at c
  have e : k = y := by tauto
  exact e ▸ hk

theorem reversed_pair {h : G} (mark : LettersAt C⁻¹ B⁻¹ r h⁻¹ y⁻¹)
    (count : #(rowSet C⁻¹ B⁻¹ r) = 2) :
    ∃ a, (rowSet C⁻¹ B⁻¹ r)⁻¹ = {a,y⁻¹*h*a} := by
  obtain ⟨c,_,_,e⟩ := mark.rows count
  exact ⟨c⁻¹,by rw [e];simp [mul_assoc]⟩

theorem TwoLayers.opposite_pair (d : TwoLayers x y u C)
    (a : Active C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*x⁻¹} : Finset G)⁻¹ r)
    (n : #(rowSet C⁻¹ ({1,x,y} : Finset G)⁻¹ r) = 2) :
    ∃ v, Paired x y v (rowSet C⁻¹ ({1,x,y} : Finset G)⁻¹ r)⁻¹ := by
  obtain ⟨m,om⟩ := omitted_of_double (by rw [card_inv];exact d.size) n
  have no := d.marked.no_shared_omission d.bad d.full (d.omits (by simp))
    (d.omits (by simp)) a
  obtain ⟨z,hz,rfl⟩ := mem_inv.mp om.1
  have ne : z ≠ y := fun e => no (e ▸ om)
  obtain ⟨ox,oy,xy⟩ := three_distinct d.size rfl
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with h|h|h <;> subst z
  · obtain ⟨v,p⟩ := reversed_pair (h := x) (y := y)
      (om.names (inv_mem_inv (by simp)) (inv_mem_inv (by simp))
        (inv_injective.ne xy) (inv_injective.ne ox.symm) (inv_injective.ne oy.symm)) n
    exact ⟨v,.inr p⟩
  · obtain ⟨v,p⟩ := reversed_pair (h := 1) (y := y)
      (om.names (inv_mem_inv (by simp)) (inv_mem_inv (by simp))
        (inv_injective.ne oy) (inv_injective.ne ox) (inv_injective.ne xy.symm)) n
    exact ⟨v,.inl (by rwa [mul_one] at p)⟩
  exact (ne rfl).elim

theorem TwoLayers.four_columns (d : TwoLayers x y u C) (size : #C = 4) : False := by
  obtain ⟨r,s,h,k,n,m,sep⟩ := (both_disjoint d.up d.bad d.full d.size d.last).2
  obtain ⟨a,ha⟩ := d.opposite_pair h n
  obtain ⟨b,hb⟩ := d.opposite_pair k m
  have f : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*x⁻¹} : Finset G)⁻¹ r s :=
    ⟨h,k,n,m,sep⟩
  apply TwoBlocks.impossible ⟨d,size,?_,ha,hb⟩
  have z := congrArg Inv.inv (f.partition (by rwa [card_inv]))
  have h (P Q : Finset G) : (P ∪ Q)⁻¹ = P⁻¹ ∪ Q⁻¹ := by
    ext j
    simp only [mem_inv,mem_union]
    grind
  simpa only [h,inv_inv] using z.symm

#print axioms TwoLayers.omits
#print axioms reversed_pair
#print axioms TwoLayers.opposite_pair
#print axioms TwoLayers.four_columns

end Kourovka.«20.12»
