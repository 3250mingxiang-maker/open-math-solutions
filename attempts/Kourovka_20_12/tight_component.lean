/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import one_exception

/-!
# Kourovka 20.12. Splitting off a tight set of inputs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- A nonempty input set with the maximum possible number of common outputs. -/
structure TightContacts (L R S P : Finset G) : Prop extends CommonOutputs L R S P where
  full : #P + 1 = #S

theorem TightContacts.nonempty (a : TightContacts L R S P) : S.Nonempty :=
  card_pos.mp (by rw [← a.full];omega)

theorem TightContacts.repeated (h : TightContacts L R S P)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (hi : i ∈ R) (hj : j ∈ R) (n : i ≠ j) (a : Multiple A S p) (l : p ∈ L*S) : p ∈ P := by
  by_contra out
  have k := h.toCommonOutputs.extra pr eq sep hi hj n a l out
  rw [h.full] at k
  exact lt_irrefl _ k

theorem TightContacts.flip (h : TightContacts L R S P) : TightContacts R L S P :=
  ⟨⟨h.right,h.left⟩,h.full⟩

theorem TightContacts.only (h : TightContacts L R S P)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (l : 2 ≤ #L) (r : 2 ≤ #R) : Multiple A S z ↔ z ∈ P := by
  have hl : L ⊆ A := by rw [eq];exact subset_union_left
  have hr : R ⊆ A := by rw [eq];exact subset_union_right
  refine ⟨fun m => ?_,h.toCommonOutputs.repeated hl hr sep⟩
  have copy := m
  obtain ⟨b,hb,t,ht,_,_,_,_,_,e,_⟩ := copy
  rw [eq,mem_union] at hb
  rcases hb with k|k
  · obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp r
    exact h.repeated pr eq sep hi hj n m (mem_mul.mpr ⟨b,k,t,ht,e⟩)
  obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp l
  exact h.flip.repeated pr.swap (eq.trans (union_comm _ _)) sep.symm hi hj n m
    (mem_mul.mpr ⟨b,k,t,ht,e⟩)

theorem CommonOutputs.max_part (d : CommonOutputs L R T D)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R) (ht : t ∈ T) :
    ∃ P ⊆ D, ∃ S ⊆ T, t ∈ S ∧ TightContacts L R S P ∧ Disjoint (D \ P) (A*S) := by
  classical
  let F := D.powerset.filter (fun P =>
    ∃ S ⊆ T, t ∈ S ∧ CommonOutputs L R S P ∧ #S ≤ #P + 1)
  have ne : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),{t},
      singleton_subset_iff.mpr ht,by simp,⟨empty_subset _,empty_subset _⟩,by simp⟩⟩
  obtain ⟨P,hP,top⟩ := F.exists_max_image card ne
  obtain ⟨pw,S,sub,ts,h,le⟩ := mem_filter.mp hP
  have ps := mem_powerset.mp pw
  have lt := h.bound pr eq sep ⟨t,ts⟩
  refine ⟨P,ps,S,sub,ts,⟨h,by omega⟩,disjoint_left.mpr ?_⟩
  intro z hz inS
  obtain ⟨hd,out⟩ := mem_sdiff.mp hz
  rw [eq,union_mul] at inS
  have extension : ∃ b ∈ T, z ∈ L*insert b S ∧ z ∈ R*insert b S := by
    rcases mem_union.mp inS with l|r
    · obtain ⟨i,hi,b,hb,e⟩ := mem_mul.mp (d.right hd)
      exact ⟨b,hb,mul_subset_mul (Subset.refl _) (subset_insert _ _) l,
        mem_mul.mpr ⟨i,hi,b,mem_insert_self _ _,e⟩⟩
    obtain ⟨i,hi,b,hb,e⟩ := mem_mul.mp (d.left hd)
    exact ⟨b,hb,mem_mul.mpr ⟨i,hi,b,mem_insert_self _ _,e⟩,
      mul_subset_mul (Subset.refl _) (subset_insert _ _) r⟩
  obtain ⟨b,hb,l,r⟩ := extension
  have m : insert z P ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hd,ps⟩),insert b S,
      insert_subset_iff.mpr ⟨hb,sub⟩,mem_insert_of_mem ts,⟨?_,?_⟩,?_⟩
    · exact insert_subset_iff.mpr ⟨l,h.left.trans (mul_subset_mul (Subset.refl _) (subset_insert _ _))⟩
    · exact insert_subset_iff.mpr ⟨r,h.right.trans (mul_subset_mul (Subset.refl _) (subset_insert _ _))⟩
    rw [card_insert_of_notMem out]
    exact (card_insert_le _ _).trans (by omega)
  have k := top _ m
  rw [card_insert_of_notMem out] at k
  omega


theorem CommonOutputs.remainder (d : CommonOutputs L R T D)
    (eq : A = L ∪ R) (no : Disjoint (D \ P) (A*S)) :
    CommonOutputs L R (T \ S) (D \ P) := by
  have move (U : Finset G) (hu : U ⊆ A) (sub : D ⊆ U*T) : D \ P ⊆ U*(T \ S) := by
    intro z hz
    obtain ⟨b,hb,t,ht,e⟩ := mem_mul.mp (sub (mem_sdiff.mp hz).1)
    refine mem_mul.mpr ⟨b,hb,t,mem_sdiff.mpr ⟨ht,fun k => ?_⟩,e⟩
    exact disjoint_left.mp no hz (mem_mul.mpr ⟨b,hu hb,t,k,e⟩)
  exact ⟨move _ (by rw [eq];exact subset_union_left) d.left,
    move _ (by rw [eq];exact subset_union_right) d.right⟩

theorem CommonOutputs.split_two (d : CommonOutputs L R T D)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (full : #D + 2 = #T) (ht : t ∈ T) :
    ∃ P ⊆ D, ∃ S ⊆ T, t ∈ S ∧ TightContacts L R S P ∧
      TightContacts L R (T \ S) (D \ P) ∧ Disjoint (D \ P) (A*S) := by
  obtain ⟨P,ps,S,ss,ts,h,no⟩ := d.max_part pr eq sep ht
  refine ⟨P,ps,S,ss,ts,h,⟨d.remainder eq no,?_⟩,no⟩
  have a := h.full
  have b := card_le_card ss
  have c := card_le_card ps
  rw [card_sdiff_of_subset ps,card_sdiff_of_subset ss]
  omega

#print axioms TightContacts.nonempty
#print axioms TightContacts.repeated
#print axioms TightContacts.flip
#print axioms TightContacts.only
#print axioms CommonOutputs.max_part
#print axioms CommonOutputs.remainder
#print axioms CommonOutputs.split_two

end Kourovka.«20.12»
