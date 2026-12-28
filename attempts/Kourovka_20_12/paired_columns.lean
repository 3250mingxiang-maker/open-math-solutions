/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests

/-!
Two tests for a family of left translates of the first product grid.
The second test also gives growth using a subset of the middle letters.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X D : Finset G} {x a b d z : G}

/-- One padded row and all translates of single labels cannot cover the grid. -/
theorem padded_escape (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hz : z ∈ X*A) :
    ∃ g ∈ X*(A*B), (∀ j ∈ B, z*j ≠ g) ∧
      ∀ y ∈ X, ∀ p ∈ A*B, y*p = g → Multiple A B p := by
  obtain ⟨g,hg,c,cc,un,out⟩ := avoid_row h2 (bad_left_pad bad X) hb hc hz
  rw [mul_assoc] at hg un
  refine ⟨g,hg,out,?_⟩
  intro y hy p hp e
  exact multiple_left bad hp cc (drop_multiplier hy (by rwa [e]))

/-- Two nonrepeated cells in a row determine the row, and their
columns always lie in D. No restriction is placed on the last set. -/
def DistinguishPairs (A B D : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ B, b ≠ d →
    ¬ Multiple A B (a*b) → ¬ Multiple A B (a*d) →
    b ∈ D ∧ d ∈ D ∧ ∀ u ∈ A, ¬ Multiple A B (u*b) → ¬ Multiple A B (u*d) → u = a

theorem single_under_pad (hx : x ∈ X) (s : ¬ Multiple (X*A) B ((x*a)*b)) :
    ¬ Multiple A B (a*b) := by
  rintro ⟨i,hi,j,hj,k,hk,l,hl,ne,e,f⟩
  exact s ⟨x*i,mul_mem_mul hx hi,j,hj,x*k,mul_mem_mul hx hk,l,hl,
    fun h => ne (mul_left_cancel h),by rw [mul_assoc,e,mul_assoc],
    by rw [mul_assoc,f,mul_assoc]⟩

theorem private_from_single (hx : x ∈ X) (ha : a ∈ A) (hb : b ∈ B)
    (unique : UniqueMul X A x a) (single : ¬ Multiple (X*A) B ((x*a)*b)) :
    UniqueMul X (A*B) x (a*b) := by
  intro y p hy hp e
  obtain ⟨u,hu,j,hj,rfl⟩ := mem_mul.mp hp
  rw [← mul_assoc,← mul_assoc] at e
  have h : y*u = x*a := by
    by_contra hn
    exact single ⟨y*u,mul_mem_mul hy hu,j,hj,x*a,mul_mem_mul hx ha,b,hb,hn,e,rfl⟩
  obtain ⟨rfl,rfl⟩ := unique hy hu h
  exact ⟨rfl,mul_left_cancel (by rw [← mul_assoc,← mul_assoc]; exact e)⟩

/-- There is a simultaneous pair of private cells in the original grid.
The assertions of uniqueness on the right use the entire set A*B. -/
theorem paired_private (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (sep : DistinguishPairs A B D) (hx : X.Nonempty) :
    ∃ x ∈ X, ∃ a ∈ A, ∃ b ∈ D, ∃ d ∈ D, b ≠ d ∧
      ¬ Multiple A B (a*b) ∧ ¬ Multiple A B (a*d) ∧
      UniqueMul X (A*B) x (a*b) ∧ UniqueMul X (A*B) x (a*d) := by
  obtain ⟨w,hw,q,hq,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (hx.mul ha) (hb.mul hc)
  obtain ⟨b,hb',_,_,d,hd,_,_,ne,_,_,s,t⟩ := two_columns (bad_left_pad bad X) hw hq un
  obtain ⟨x,hx',a,ha',rfl⟩ := mem_mul.mp hw
  have l := single_under_pad hx' s
  have r := single_under_pad hx' t
  obtain ⟨bd,dd,force⟩ := sep a ha' b hb' d hd ne l r
  have u : UniqueMul X A x a := by
    intro y v hy hv e
    have eq := force v hv (single_under_pad hy (by rwa [e])) (single_under_pad hy (by rwa [e]))
    subst v
    exact ⟨mul_right_cancel e,rfl⟩
  exact ⟨x,hx',a,ha',b,bd,d,dd,ne,l,r,
    private_from_single hx' ha' hb' u s,private_from_single hx' ha' hd u t⟩

theorem paired_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (sep : DistinguishPairs A B D) (sub : D ⊆ B) (hx : X.Nonempty) :
    2 * #X + #(A*D) ≤ #(X*(A*D)) + 2 := by
  apply private_growth _ hx
  intro Y hy
  obtain ⟨y,h,a,ha',b,bd,d,dd,ne,_,_,u,v⟩ := paired_private h2 bad ha hb hc sep hy
  have hsub : A*D ⊆ A*B := mul_subset_mul (Subset.refl _) sub
  exact ⟨y,h,a*b,mul_mem_mul ha' bd,a*d,mul_mem_mul ha' dd,fun e => ne (mul_left_cancel e),
    fun _ _ l r => u l (hsub r),fun _ _ l r => v l (hsub r)⟩

theorem paired_four_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (sep : DistinguishPairs A B D) (sub : D ⊆ B) (link : LinkedLetters A D)
    (sz : #D = 4) (prod : #(A*D) = 9) (hx : X.Nonempty) :
    5 * #X + 7 ≤ 4 * #(X*A) := by
  have lo := paired_growth h2 bad ha hb hc sep sub hx
  have hi := link.overlap X
  rw [sz,mul_assoc] at hi
  rw [prod] at lo
  omega

#print axioms padded_escape
#print axioms single_under_pad
#print axioms private_from_single
#print axioms paired_private
#print axioms paired_growth
#print axioms paired_four_growth
end Kourovka.«20.12»
