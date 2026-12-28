/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import midpoint_cover

/-!
# Kourovka 20.12. A local condition on shifts with weights in an abelian subgroup
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}

/-- A node e has left shift e.1 and weight e.2. Replacing the letter
a by b at a node f translates the product on the left by h. -/
def WeightMove (A : Finset G) (H : Subgroup G) (M : Finset (G × G))
    (e : G × G) (a v : G) : Prop :=
  ∃ f ∈ M, ∃ b ∈ A, ∃ h ∈ H, f.1*b = h*(e.1*a) ∧ f.2*h^2 = v

def BalancedMoves (A : Finset G) (H : Subgroup G) (M : Finset (G × G))
    (e : G × G) (a b : G) : Prop :=
  ∃ v w, WeightMove A H M e a v ∧ WeightMove A H M e b w ∧
    v ≠ e.2 ∧ v*w = e.2*e.2

structure WeightedFront (A : Finset G) (H : Subgroup G) (M : Finset (G × G)) : Prop where
  comm : AbelianInside H
  nonempty : M.Nonempty
  inside : ∀ e ∈ M, e.2 ∈ H
  step : ∀ e ∈ M, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → BalancedMoves A H M e a b

omit [DecidableEq G] in
theorem WeightMove.inside (h : WeightMove A H M e a v)
    (inside : ∀ f ∈ M, f.2 ∈ H) : v ∈ H := by
  obtain ⟨f,hf,b,_,z,hz,_,rfl⟩ := h
  exact H.mul_mem (inside f hf) (H.pow_mem hz 2)

omit [DecidableEq G] in
theorem BalancedMoves.symm (h : BalancedMoves A H M e a b)
    (comm : AbelianInside H) (inside : ∀ f ∈ M, f.2 ∈ H) : BalancedMoves A H M e b a := by
  obtain ⟨v,w,l,r,ne,eq⟩ := h
  have diff : w ≠ e.2 := fun f => ne (mul_right_cancel (f ▸ eq : v*e.2 = e.2*e.2))
  exact ⟨w,v,r,l,diff,(comm w (r.inside inside) v (l.inside inside)).trans eq⟩

/-- Work in the right coset Hy. All labels live in H. -/
noncomputable def liftLabels (H : Subgroup G) (M : Finset (G × G)) (P : Finset G)
    (y : G) : Finset G := by
  classical
  exact ((M ×ˢ P).filter fun t => t.1.1*t.2*y⁻¹ ∈ H).image
    (fun t => t.1.2*(t.1.1*t.2*y⁻¹)^2)

theorem mem_liftLabels : x ∈ liftLabels H M P y ↔
    ∃ e ∈ M, ∃ p ∈ P, e.1*p*y⁻¹ ∈ H ∧ e.2*(e.1*p*y⁻¹)^2 = x := by
  classical
  constructor
  · intro h
    obtain ⟨⟨e,p⟩,m,eq⟩ := mem_image.mp h
    obtain ⟨m,h⟩ := mem_filter.mp m
    exact ⟨e,(mem_product.mp m).1,p,(mem_product.mp m).2,h,eq⟩
  rintro ⟨e,he,p,hp,h,eq⟩
  exact mem_image.mpr ⟨(e,p),mem_filter.mpr ⟨mem_product.mpr ⟨he,hp⟩,h⟩,eq⟩

def LiftGood (A B : Finset G) (H : Subgroup G) (M : Finset (G × G)) (y x : G) : Prop :=
  ∃ e ∈ M, ∃ p ∈ A*B, ¬ Multiple A B p ∧
    e.1*p*y⁻¹ ∈ H ∧ e.2*(e.1*p*y⁻¹)^2 = x

theorem lift_labels_inside (h : WeightedFront A H M)
    (m : x ∈ liftLabels H M P y) : x ∈ H := by
  obtain ⟨e,me,_,_,mem,rfl⟩ := mem_liftLabels.mp m
  exact H.mul_mem (h.inside e me) (H.pow_mem mem 2)

theorem move_lift (h : WeightedFront A H M) (mv : WeightMove A H M e a v)
    (hb : b ∈ B) (eq : a*b = p) (m : e.1*p*y⁻¹ ∈ H) :
    v*(e.1*p*y⁻¹)^2 ∈ liftLabels H M (A*B) y := by
  obtain ⟨f,hf,c,hc,t,ht,step,rfl⟩ := mv
  have rel : f.1*(c*b)*y⁻¹ = t*(e.1*p*y⁻¹) := by
    rw [← mul_assoc f.1,step,← eq]
    simp only [mul_assoc]
  refine mem_liftLabels.mpr ⟨f,hf,c*b,mul_mem_mul hc hb,?_,?_⟩
  · exact rel.symm ▸ H.mul_mem ht m
  rw [rel,Commute.mul_pow (show Commute t (e.1*p*y⁻¹) from h.comm _ ht _ m),← mul_assoc f.2]

theorem lift_midpoint (h : WeightedFront A H M) (B : Finset G) (y : G)
    (x : G) (m : x ∈ liftLabels H M (A*B) y) (bad : ¬ LiftGood A B H M y x) :
    ∃ q ∈ liftLabels H M (A*B) y, ∃ r ∈ liftLabels H M (A*B) y,
      q ≠ x ∧ q*r = x*x := by
  obtain ⟨e,he,p,hp,mem,rfl⟩ := mem_liftLabels.mp m
  have multi : Multiple A B p := by
    by_contra hn
    exact bad ⟨e,he,p,hp,hn,mem,rfl⟩
  obtain ⟨a,ha,i,hi,b,hb,j,hj,ne,l,r⟩ := multi
  obtain ⟨v,w,mv,mw,diff,eq⟩ := h.step e he a ha b hb ne
  let z := (e.1*p*y⁻¹)^2
  have hz : z ∈ H := H.pow_mem mem 2
  refine ⟨v*z,move_lift h mv hi l mem,w*z,move_lift h mw hj r mem,
    fun f => diff (mul_right_cancel f),?_⟩
  change v*z*(w*z) = e.2*z*(e.2*z)
  rw [mul_assoc v,← mul_assoc z,h.comm z hz w (mw.inside h.inside),
    ← mul_assoc v,← mul_assoc v,eq,mul_assoc e.2 z (e.2*z),← mul_assoc z,h.comm z hz e.2 (h.inside e he)]
  simp only [mul_assoc]

#print axioms WeightMove.inside
#print axioms BalancedMoves.symm
#print axioms mem_liftLabels
#print axioms lift_labels_inside
#print axioms move_lift
#print axioms lift_midpoint

end Kourovka.«20.12»
