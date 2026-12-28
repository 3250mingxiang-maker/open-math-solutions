/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import omitted_rows

/-!
# Kourovka 20.12. Selection of the supports for four rows and four middle letters
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
/-- A mark with exactly these two rows. -/
def EdgeAt (A B C : Finset G) (a b : G) : Prop :=
  ∃ p, Active A B C p ∧ rowSet A B p = {a,b}

def ExactTriangle (A B C : Finset G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    EdgeAt A B C a b ∧ EdgeAt A B C a c ∧ EdgeAt A B C b c

/-- A mark occupying all rows except the named one, with at least
two different partners. -/
def FullHit (A B C : Finset G) (a : G) : Prop :=
  ∃ p, Active A B C p ∧ rowSet A B p = A.erase a ∧
    ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧ UniqueMul (A*B) C p c ∧ UniqueMul (A*B) C p d

def OneFullHit (A B C : Finset G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    FullHit A B C c ∧ EdgeAt A B C a c ∧ EdgeAt A B C b c

def TwoFullHits (A B C : Finset G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ EdgeAt A B C a b ∧ FullHit A B C a ∧ FullHit A B C b

theorem edge_at (act : Active A B C p) (sz : #(rowSet A B p) = 2)
    (ha : a ∈ rowSet A B p) (hb : b ∈ rowSet A B p) (ne : a ≠ b) :
    EdgeAt A B C a b :=
  ⟨p,act,(eq_of_subset_of_card_le (s := {a,b}) (t := rowSet A B p)
    (by simp [insert_subset_iff,singleton_subset_iff,ha,hb]) (by simp [ne,sz])).symm⟩

theorem double_support (ha : A.Nonempty) :
    TwoEdges A B C ∨ ExactTriangle A B C ∨
      ∃ a ∈ A, ∀ p, Active A B C p → #(rowSet A B p) = 2 → a ∈ rowSet A B p := by
  classical
  let D := (A*B).filter (fun p => Active A B C p ∧ #(rowSet A B p) = 2)
  let R := fun a p => a ∈ rowSet A B p
  have act {p : G} (h : p ∈ D) : Active A B C p ∧ #(rowSet A B p) = 2 :=
    (mem_filter.mp h).2
  by_cases avoid : EmptyMeet A D R
  · rcases avoid.select ha with sep|tri
    · obtain ⟨p,hp,q,hq,dis⟩ := sep
      exact Or.inl ⟨p,q,(act hp).1,(act hq).1,(act hp).2,(act hq).2,
        disjoint_left.mpr fun i hi => dis i (rowSet_subset hi) hi⟩
    obtain ⟨p,hp,q,hq,r,hr,a,ma,b,mb,c,mc,ab,ac,bc,ap,bp,_,aq,_,cq,_,br,cr⟩ := tri
    exact Or.inr (Or.inl ⟨a,ma,b,mb,c,mc,ab,ac,bc,
      edge_at (act hp).1 (act hp).2 ap bp ab,edge_at (act hq).1 (act hq).2 aq cq ac,
      edge_at (act hr).1 (act hr).2 br cr bc⟩)
  unfold EmptyMeet at avoid
  push Not at avoid
  obtain ⟨a,ma,h⟩ := avoid
  exact Or.inr (Or.inr ⟨a,ma,fun p active sz => h p (mem_filter.mpr ⟨active.1,active,sz⟩)⟩)

theorem full_hit_444 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 4) (hc : C.Nonempty) (ha : a ∈ A)
    (common : ∀ p, Active A B C p → #(rowSet A B p) = 2 → a ∈ rowSet A B p) :
    FullHit A B C a := by
  have full : ∀ p, Active A B C p → a ∉ rowSet A B p → #B ≤ #(rowSet A B p) + 1 := by
    intro p act out
    have low := (act.multiple bad).row_card
    have ne : #(rowSet A B p) ≠ 2 := fun e => out (common p act e)
    omega
  obtain ⟨c,mc,d,md,ne,p,eq,u,v,_⟩ :=
    two_sparse h2 bad (ca.trans cb.symm) (by omega) hc ha full
  have hp : p ∈ A*B := by
    have pos : 0 < #(rowSet A B p) := by rw [eq,card_erase_of_mem ha,ca]; decide
    obtain ⟨i,m⟩ := card_pos.mp pos
    obtain ⟨mi,j,mj,e⟩ := mem_rowSet.mp m
    exact e ▸ mul_mem_mul mi mj
  exact ⟨p,⟨hp,c,mc,u⟩,eq,c,mc,d,md,ne,u,v⟩

theorem shape_444 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 4) (cc : #C = 4) :
    TwoEdges A B C ∨ ExactTriangle A B C ∨
      TwoEdges C⁻¹ B⁻¹ A⁻¹ ∧ (OneFullHit A B C ∨ TwoFullHits A B C) := by
  classical
  have hc : C.Nonempty := card_pos.mp (by omega)
  rcases double_support (B := B) (C := C) (show A.Nonempty from card_pos.mp (by omega)) with
    dis|tri|⟨a,ha,common⟩
  · exact Or.inl dis
  · exact Or.inr (Or.inl tri)
  refine Or.inr (Or.inr ⟨common_row_444 h2 bad ca cb cc ha common,?_⟩)
  have full := full_hit_444 h2 bad ca cb hc ha common
  obtain ⟨p,act,sz⟩ := active_double_four h2 bad ca (card_pos.mp (by omega)) hc cb.le
  have m := common p act sz
  obtain ⟨b,ne,eq⟩ := pair_from_member sz m
  have mb : b ∈ rowSet A B p := by simp [eq]
  have hb := rowSet_subset mb
  by_cases alt : ∀ q, Active A B C q → #(rowSet A B q) = 2 → b ∈ rowSet A B q
  · exact Or.inr ⟨a,ha,b,hb,ne,⟨p,act,eq⟩,full,full_hit_444 h2 bad ca cb hc hb alt⟩
  push Not at alt
  obtain ⟨q,hq,sq,out⟩ := alt
  have aq := common q hq sq
  obtain ⟨c,ac,ec⟩ := pair_from_member sq aq
  have mc : c ∈ rowSet A B q := by simp [ec]
  have bc : b ≠ c := fun e => out (e ▸ mc)
  exact Or.inl ⟨b,hb,c,rowSet_subset mc,a,ha,bc,ne.symm,ac.symm,full,
    edge_at act sz mb m ne.symm,edge_at hq sq mc aq ac.symm⟩

#print axioms edge_at
#print axioms double_support
#print axioms full_hit_444
#print axioms shape_444

end Kourovka.«20.12»
