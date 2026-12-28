/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fork_limit
public import colored85

/-!
# Kourovka 20.12. An upper bound from one color and the exceptions to the contact cover
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f g : G → ℕ}

theorem ContactPartition.flip (c : ContactPartition L R T D k f g) :
    ContactPartition R L T D k f g :=
  ⟨c.onInput,c.onOutput,fun j hj => (c.tight j hj).flip⟩

/-- If there are just two colors, outside the chosen color every repeated
left output either is a contact or has a lift in the chosen color. -/
theorem ContactPartition.cover (c : ContactPartition L R T D 2 f g)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (l : 2 ≤ #L) (r : 2 ≤ #R) (sub : L*U ∩ (R*U) ⊆ D)
    (hi : n < 2) (spill : ∀ a ∈ L, ∀ t ∈ U, t ∉ T ∨ UniqueMul A U a t →
      a*t ∈ L*(T.filter fun s => f s = n) ∨ a*t ∈ E) :
    L*U ⊆ L*(T.filter fun s => f s = n) ∪ (D \ (D.filter fun z => g z = n)) ∪ E := by
  let Q := T.filter fun s => f s = n
  have alt (a : G) (ha : a ∈ L) (t : G) (ht : t ∈ U)
      (out : a*t ∉ L*Q) (ex : a*t ∉ E) : t ∈ T ∧ f t ≠ n := by
    have h : t ∈ T := by
      by_contra miss
      exact ex ((spill a ha t ht (.inl miss)).resolve_left out)
    exact ⟨h,fun e => out (mul_mem_mul ha (mem_filter.mpr ⟨h,e⟩))⟩
  intro z hz
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_mul.mp hz
  by_cases ex : a*t ∈ E
  · exact mem_union_right _ ex
  apply mem_union_left
  by_cases out : a*t ∈ L*Q
  · exact mem_union_left _ out
  refine mem_union_right _ (mem_sdiff.mpr ⟨?_,fun h => out ((c.tight n hi).left h)⟩)
  by_contra no
  obtain ⟨ta,na⟩ := alt a ha t ht out ex
  have un : UniqueMul A U a t := by
    intro b s hb hs e
    rw [eq,mem_union] at hb
    rcases hb with h|h
    · obtain ⟨sb,nb⟩ := alt b h s hs (by rwa [e]) (by rwa [e])
      have fs := c.onInput _ sb
      have ft := c.onInput _ ta
      have v : s = t := by
        by_contra ne
        exact c.proper pr eq sep l r sb ta ⟨ne,_,_,.inl ⟨h,ha⟩,e⟩ (by omega)
      exact ⟨mul_right_cancel (show b*t = a*t by rwa [v] at e),v⟩
    exact (no (sub (mem_inter.mpr ⟨hz,mem_mul.mpr ⟨b,h,s,hs,e⟩⟩))).elim
  exact ex ((spill a ha t ht (.inr un)).resolve_left out)

theorem ContactPartition.size_cover (c : ContactPartition L R T D 2 f g)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (l : #L = 2) (r : 2 ≤ #R) (sub : L*U ∩ (R*U) ⊆ D)
    (hi : n < 2) (spill : ∀ a ∈ L, ∀ t ∈ U, t ∉ T ∨ UniqueMul A U a t →
      a*t ∈ L*(T.filter fun s => f s = n) ∨ a*t ∈ E) :
    #(L*U) ≤ #(T.filter fun s => f s = n) + #D + #E + 1 := by
  let Q := T.filter fun s => f s = n
  let P := D.filter fun z => g z = n
  have inc := c.cover pr eq sep l.ge r sub hi spill
  have cost : #P + 1 = #Q := (c.tight n hi).full
  have small : #(L*Q) ≤ 2 * #Q := card_mul_le.trans (by rw [l])
  have u := card_union_le (L*Q) (D \ P)
  have v := card_union_le (L*Q ∪ (D \ P)) E
  have k : #(D \ P) = #D - #P := card_sdiff_of_subset (filter_subset _ _)
  have a : #P ≤ #D := card_le_card (filter_subset _ _)
  have b : #(L*U) ≤ #(L*Q ∪ (D \ P) ∪ E) := card_le_card inc
  change #(L*U) ≤ #Q + #D + #E + 1
  omega

#print axioms ContactPartition.flip
#print axioms ContactPartition.cover
#print axioms ContactPartition.size_cover

end Kourovka.«20.12»
