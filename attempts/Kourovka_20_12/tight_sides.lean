/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import tight_component

/-!
# Kourovka 20.12. No collisions within either side of a tight set
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem TightContacts.no_left (h : TightContacts L R T D)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (r : 2 ≤ #R) : ¬ Multiple L T z := by
  intro m
  have hl : L ⊆ A := by rw [eq];exact subset_union_left
  have hr : R ⊆ A := by rw [eq];exact subset_union_right
  obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp r
  obtain ⟨a,ha,b,hb,c,hc,d,hd,k,e,f⟩ := m
  have mz : Multiple A T z := ⟨a,hl ha,b,hb,c,hl hc,d,hd,k,e,f⟩
  have hz := h.repeated pr eq sep hi hj n mz (mem_mul.mpr ⟨a,ha,b,hb,e⟩)
  obtain ⟨v,hv,t,ht,g⟩ := mem_mul.mp (h.right hz)
  have del := h.toCommonOutputs.subset (erase_subset z D)
  have size : #(D.erase z) + 2 = #T := by
    have w := h.full
    have p := card_pos.mpr (show D.Nonempty from ⟨z,hz⟩)
    rw [card_erase_of_mem hz]
    omega
  obtain ⟨P,ps,S,_,ts,o,u,_⟩ := del.split_two pr eq sep size ht
  have other : ∀ l ∈ L, ∀ b ∈ T, l*b = z → b ∈ T \ S := by
    intro l lb w hw x
    refine mem_sdiff.mpr ⟨hw,fun ws => ?_⟩
    have xv : l ≠ v := fun q => disjoint_left.mp sep lb (q.symm ▸ hv)
    have mul : Multiple A S z := ⟨l,hl lb,w,ws,v,hr hv,t,ts,xv,x,g⟩
    exact notMem_erase _ _ (ps (o.repeated pr eq sep hi hj n mul
      (mem_mul.mpr ⟨l,lb,w,ws,x⟩)))
  have bs := other a ha b hb e
  have ds := other c hc d hd f
  have mul : Multiple A (T \ S) z := ⟨a,hl ha,b,bs,c,hl hc,d,ds,k,e,f⟩
  exact notMem_erase _ _ (mem_sdiff.mp (u.repeated pr eq sep hi hj n mul
    (mem_mul.mpr ⟨a,ha,b,bs,e⟩))).1

theorem TightContacts.no_right (h : TightContacts L R T D)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (l : 2 ≤ #L) : ¬ Multiple R T z :=
  h.flip.no_left pr.swap (eq.trans (union_comm _ _)) sep.symm l

theorem full_if_no_multiple (h : ∀ z, ¬ Multiple L T z) : #(L*T) = #L*#T := by
  apply card_mul_iff.mpr
  rintro ⟨a,x⟩ ha ⟨b,y⟩ hb e
  change a*x = b*y at e
  have ab : a = b := by
    by_contra n
    exact h _ ⟨a,ha.1,x,ha.2,b,hb.1,y,hb.2,n,e,rfl⟩
  subst b
  rw [mul_left_cancel e]

theorem TightContacts.volume (h : TightContacts L R T D)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (l : 2 ≤ #L) (r : 2 ≤ #R) :
    #(L*T) = #L * #T ∧ #(R*T) = #R * #T ∧ L*T ∩ (R*T) = D ∧
    #(A*T) + #D = #A * #T := by
  have m := full_if_no_multiple (L := L) (T := T) (fun _ => h.no_left pr eq sep r)
  have n := full_if_no_multiple (L := R) (T := T) (fun _ => h.no_right pr eq sep l)
  have o : L*T ∩ (R*T) = D := by
    have v := pr.contacts (by rw [eq];exact subset_union_left)
      (by rw [eq];exact subset_union_right) sep h.nonempty
    have k := h.full
    exact (eq_of_subset_of_card_le (subset_inter h.left h.right) (by omega)).symm
  refine ⟨m,n,o,?_⟩
  rw [eq,union_mul,← o,card_union_add_card_inter,m,n,card_union_of_disjoint sep,add_mul]

#print axioms TightContacts.no_left
#print axioms TightContacts.no_right
#print axioms full_if_no_multiple
#print axioms TightContacts.volume

end Kourovka.«20.12»
