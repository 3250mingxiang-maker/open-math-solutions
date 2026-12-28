/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import thin_table

/-!
# Kourovka 20.12. A tied suffix away from a marked pair
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem MixedRows.untied (d : MixedRows x y u C) (h : t ∉ tiedEnds x y u C) :
    AtMostOne C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ t⁻¹
    ∨ t ∉ (({1,x,y} : Finset G)*C) := by
  by_cases ht : t ∈ (({1,x,y} : Finset G)*C)
  · left
    intro a ha b hb ma mb
    have k : t⁻¹ ∈ C⁻¹*({1,x,y} : Finset G)⁻¹ := by
      rw [← mul_inv_rev]
      exact inv_mem_inv ht
    have l := from_grouped (mem_grouped.mpr ⟨k,ha,ma⟩)
    have r := from_grouped (mem_grouped.mpr ⟨k,hb,mb⟩)
    rw [inv_inv] at l r
    by_contra ne
    exact h (d.tied_pair l r (inv_injective.ne ne)).1
  exact .inr ht

theorem MixedRows.few_ties (_d : MixedRows x y u C) (size : #C = 5)
    (large : 10 ≤ #(mixedInputs x y u C)) : #(tiedEnds x y u C) ≤ 2 := by
  have a := suffix_account x y C
  have b := card_le_card (show tiedEnds x y u C ⊆ doubleEnds x y C from fun _ h =>
    (mem_tied.mp h).1)
  unfold mixedInputs at large
  rw [card_sdiff_of_subset (tied_subset x y u C)] at large
  omega

theorem MixedRows.tied_multiple (d : MixedRows x y u C) (h : t ∈ tiedEnds x y u C) :
    Multiple C⁻¹ ({1,x,y} : Finset G)⁻¹ t⁻¹ := by
  have k := mem_grouped.mp (row_to_grouped
    (show RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 t from
      ⟨by simp,tied_subset x y u C h,(mem_tied.mp h).2.1⟩))
  exact multiple_left (A := C⁻¹) (B := ({1,x,y} : Finset G)⁻¹)
    (C := ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹) (fun e => d.bad (reverse_triple e)) k.1 k.2.1 k.2.2

theorem Marking.crossed (a : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (thin : ThinTable A B p q)
    (hit : Multiple A B t) (tp : t ≠ p) (tq : t ≠ q)
    (hz : z ∈ rowSet A B t) (hq : z ∈ rowSet A B q) : ¬ AtMostOne A B C p := by
  intro one
  obtain ⟨_,i,hi,_⟩ := mem_rowSet.mp hz
  obtain ⟨_,c,hc,_⟩ := a.first
  obtain ⟨r,hr,rp,rq,off⟩ := a.third_avoiding h2 bad ⟨i,hi⟩ ⟨c,hc⟩ one hq
  have e := thin.only _ hit tp tq _ (hr.multiple bad) rp rq
  exact off (e ▸ hz)

theorem ThinTable.swap (d : ThinTable A B p q) : ThinTable A B q p :=
  ⟨d.rows,fun i a b c j e f g => d.only i a c b j e g f⟩

theorem MixedRows.tie_again (d : MixedRows x y u C)
    (k : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ p⁻¹ q⁻¹)
    (thin : ThinTable C⁻¹ ({1,x,y} : Finset G)⁻¹ p⁻¹ q⁻¹)
    (ht : t ∈ tiedEnds x y u C) (tp : t ≠ p) (tq : t ≠ q)
    (hz : z ∈ rowSet C⁻¹ ({1,x,y} : Finset G)⁻¹ t⁻¹)
    (hq : z ∈ rowSet C⁻¹ ({1,x,y} : Finset G)⁻¹ q⁻¹) :
    p ∈ tiedEnds x y u C := by
  by_contra out
  have only := d.untied out
  have e := k.crossed d.up (fun h => d.bad (reverse_triple h)) thin (d.tied_multiple ht)
    (inv_injective.ne tp) (inv_injective.ne tq) hz hq
  have hp := k.first.1
  rw [← mul_inv_rev,mem_inv'] at hp
  exact e (only.resolve_right (by simpa using hp))

#print axioms MixedRows.untied
#print axioms MixedRows.few_ties
#print axioms MixedRows.tied_multiple
#print axioms Marking.crossed
#print axioms ThinTable.swap
#print axioms MixedRows.tie_again

end Kourovka.«20.12»
