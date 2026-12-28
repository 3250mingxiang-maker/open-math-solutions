/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import four_pairing

/-!
# Kourovka 20.12. A unique triple product for sizes four, three, four
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem Marking.distinct_four (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 4)
    (l : Omitted A B p i) (r : Omitted A B q j) : i ≠ j := by
  rintro rfl
  obtain ⟨v,hv,w,hw,vw,vi,wi,_⟩ := other_two cb l.1
  have letters := name_three cb hv hw l.1 vw vi wi
  have ea := d.relative_rows ca (l.names hv hw vw vi wi) (r.names hv hw vw vi wi)
  have eb : move v⁻¹ 1 B = {1,v⁻¹*w,v⁻¹*i} := by simp [move,letters]
  have t := move_bad bad p⁻¹ v⁻¹ 1 1
  rw [ea,eb,show move 1 1 C = C by simp [move]] at t
  have m : TwoLayers (v⁻¹*w) (v⁻¹*i) (p⁻¹*q) C :=
    ⟨h2,t,by rw [← eb,move_card,cb],card_pos.mp (by omega)⟩
  exact m.four_columns cc

theorem Marking.separate_four (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 4)
    (e : Marking C⁻¹ B⁻¹ A⁻¹ r s)
    (l : Omitted A B p i) (k : Omitted C⁻¹ B⁻¹ r j) : j ≠ i⁻¹ := by
  rintro rfl
  have only := d.shared_omission bad ca l k
  obtain ⟨a,ha,b,hb,ne,u,v⟩ := e.survives h2 (fun t => bad (reverse_triple t)) (by rwa [card_inv])
    (by rwa [card_inv]) (card_pos.mp (by rw [card_inv,ca];decide))
    (show (1 : Finset G).Nonempty from ⟨1,mem_singleton_self _⟩)
  rw [mul_one] at ha hb u v
  exact ne (only _ ha _ hb u v)

/-- Distinct omissions at the first cut would leave only one possible
omission at the second cut, contrary to the same result in reverse. -/
theorem triple_434 (h2 : HasUniqueNProd 2 G) (ca : #A = 4) (cb : #B = 3) (cc : #C = 4) :
    Triple A B C := by
  by_contra bad
  have hc : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,q,d⟩ := marking_exists h2 bad ca cb hc
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun h => bad (reverse_triple h)
  have bi : #B⁻¹ = 3 := by rwa [card_inv]
  have ai : #A⁻¹ = 4 := by rwa [card_inv]
  have ci : #C⁻¹ = 4 := by rwa [card_inv]
  obtain ⟨r,s,e⟩ := marking_exists h2 rev ci bi (card_pos.mp (by omega))
  obtain ⟨i,hi⟩ := omitted_of_double cb d.left
  obtain ⟨j,hj⟩ := omitted_of_double cb d.right
  obtain ⟨v,hv⟩ := omitted_of_double bi e.left
  obtain ⟨w,hw⟩ := omitted_of_double bi e.right
  have ne := d.distinct_four h2 bad ca cb cc hi hj
  apply e.distinct_four h2 rev ci bi ai hv hw
  exact one_remaining bi (inv_mem_inv hi.1) (inv_mem_inv hj.1) (inv_injective.ne ne) hv.1 hw.1
    (d.separate_four h2 bad ca cb cc e hi hv)
    (d.symm.separate_four h2 bad ca cb cc e hj hv)
    (d.separate_four h2 bad ca cb cc e.symm hi hw)
    (d.symm.separate_four h2 bad ca cb cc e.symm hj hw)

theorem ordered_434 (h2 : HasUniqueNProd 2 G) {V : Fin 3 → Finset G}
    (ca : #(V 0) = 4) (cb : #(V 1) = 3) (cc : #(V 2) = 4) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g :=
  (triple_434 h2 ca cb cc).ordered

#print axioms Marking.distinct_four
#print axioms Marking.separate_four
#print axioms triple_434
#print axioms ordered_434

end Kourovka.«20.12»
