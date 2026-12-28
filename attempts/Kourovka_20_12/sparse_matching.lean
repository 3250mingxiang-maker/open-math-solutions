/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import sparse_rows

/-!
# Kourovka 20.12. Sparse rows at one end force disjoint double products
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem sparse_matching (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (small : #A ≤ 4)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (sx : SparseRow A B C x) (sy : SparseRow A B C y) : #A = 4 ∧ TwoEdges A B C := by
  classical
  let D := (A*B).filter (Active A B C)
  let R := fun a p => a ∈ rowSet A B p
  have avoid : EmptyMeet A D R := by
    intro a ha
    obtain ⟨p,h,out⟩ := active_avoiding h2 bad hb hc ha
    exact ⟨p,mem_filter.mpr ⟨h.1,h⟩,out⟩
  have act {p : G} (hp : p ∈ D) : Active A B C p := (mem_filter.mp hp).2
  rcases avoid.select ⟨_,hx⟩ with sep|tri
  · obtain ⟨p,hp,q,hq,away⟩ := sep
    have dis : Disjoint (rowSet A B p) (rowSet A B q) :=
      disjoint_left.mpr fun i hi => away i (rowSet_subset hi) hi
    have count := card_le_card (show rowSet A B p ∪ rowSet A B q ⊆ A from
      union_subset rowSet_subset rowSet_subset)
    rw [card_union_of_disjoint dis] at count
    have lp := ((act hp).multiple bad).row_card
    have lq := ((act hq).multiple bad).row_card
    exact ⟨by omega,p,q,act hp,act hq,by omega,by omega,dis⟩
  obtain ⟨p,hp,q,hq,r,hr,a,ha,b,hb',c,hc',ab,ac,bc,ap,bp,cp,aq,bq,cq,ar,br,cr⟩ := tri
  have pq : p ≠ q := fun e => bq (e ▸ bp)
  have pr : p ≠ r := fun e => ar (e ▸ ap)
  have qr : q ≠ r := fun e => ar (e ▸ aq)
  have out {z : G} (hz : SparseRow A B C z) : z ∉ ({a,b,c} : Finset G) := by
    simp only [mem_insert,mem_singleton]
    rintro (e|e|e) <;> subst z
    · exact pq (hz _ _ (act hp) (act hq) ap aq)
    · exact pr (hz _ _ (act hp) (act hr) bp br)
    exact qr (hz _ _ (act hq) (act hr) cq cr)
  have sub : ({a,b,c} : Finset G) ⊆ A := by
    simp [insert_subset_iff,singleton_subset_iff,ha,hb',hc']
  have sz := card_sdiff_add_card_eq_card sub
  simp [ab,ac,bc] at sz
  exact (ne (card_le_one.mp (show #(A \ {a,b,c}) ≤ 1 by omega)
    x (mem_sdiff.mpr ⟨hx,out sx⟩) y (mem_sdiff.mpr ⟨hy,out sy⟩))).elim

/-- This implication needs no classification of the fourth letters. -/
theorem opposite_matching (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (size : #A = #B) (cb : 3 ≤ #B) (hc : C.Nonempty) (small : #C ≤ 4) (ha : a ∈ A)
    (full : ∀ p, Active A B C p → a ∉ rowSet A B p → #B ≤ #(rowSet A B p) + 1) :
    #C = 4 ∧ TwoEdges C⁻¹ B⁻¹ A⁻¹ := by
  obtain ⟨c,cc,d,cd,ne,_,_,_,_,l,r⟩ := two_sparse h2 bad size cb hc ha full
  have hb : B.Nonempty := card_pos.mp (by omega)
  have z := sparse_matching h2 (fun h => bad (reverse_triple h))
    hb.inv (show A.Nonempty from ⟨a,ha⟩).inv (by rwa [card_inv])
    (inv_mem_inv cc) (inv_mem_inv cd) (inv_injective.ne ne) l r
  rwa [card_inv] at z

theorem common_row_444 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 4) (cc : #C = 4) (ha : a ∈ A)
    (common : ∀ p, Active A B C p → #(rowSet A B p) = 2 → a ∈ rowSet A B p) :
    TwoEdges C⁻¹ B⁻¹ A⁻¹ := by
  refine (opposite_matching h2 bad (ca.trans cb.symm) (by omega) (card_pos.mp (by omega))
    cc.le ha ?_).2
  intro p act miss
  have low := (act.multiple bad).row_card
  have ne : #(rowSet A B p) ≠ 2 := fun e => miss (common p act e)
  omega

#print axioms sparse_matching
#print axioms opposite_matching
#print axioms common_row_444

end Kourovka.«20.12»
