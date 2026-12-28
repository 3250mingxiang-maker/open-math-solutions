/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import extrafree

/-!
# Kourovka 20.12. A finite criterion for free generators from three paths
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

/-- The two copies of the group used as endpoints are disjoint. -/
def startEdge (e : G × Fin 3) : G ⊕ G := Sum.inl e.1

def endEdge (v : Fin 3 → G) (e : G × Fin 3) : G ⊕ G := Sum.inr (e.1 * v e.2)

def ThetaLeaves (v : Fin 3 → G) : Prop :=
  ∀ F : Finset (G × Fin 3), F.Nonempty →
    LeafAt startEdge (endEdge v) F ∨ LeafAt (endEdge v) startEdge F

def edgeTag (i : Fin 3) : FreeGroup Bool :=
  if i = 2 then 1 else FreeGroup.of (decide (i = 1))

def edgeSlot (i : Bool) : Fin 3 := if i then 1 else 0

def goRatio (v : Fin 3 → G) (i : Bool) := v (edgeSlot i) * (v 2)⁻¹

omit [DecidableEq G] in
theorem edgeTag_slot (i : Bool) : edgeTag (edgeSlot i) = FreeGroup.of i := by
  cases i <;> rfl

theorem ThetaLeaves.labels (H : ThetaLeaves v) (X : Finset G) :
    ∃ f : G → FreeGroup Bool, Label (fun _ => 1) (goRatio v) FreeGroup.of X f := by
  let Y := X ∪ X * (univ.image (goRatio v))
  let F := Y ×ˢ (univ : Finset (Fin 3))
  obtain ⟨w,hw⟩ := edge_labeling H F (fun e => edgeTag e.2)
  refine ⟨fun x => w (Sum.inl x),?_⟩
  intro x hx j
  have step (z) (hz : z ∈ Y) (k : Fin 3) :
      w (Sum.inr (z * v k)) = w (Sum.inl z) * edgeTag k :=
    hw (z,k) (mem_product.mpr ⟨hz,mem_univ _⟩)
  have ha := step x (mem_union_left _ hx) (edgeSlot j)
  have hb := step (x * goRatio v j)
    (mem_union_right _ (mul_mem_mul hx (mem_image_of_mem _ (mem_univ j)))) 2
  rw [edgeTag_slot] at ha
  rw [show edgeTag 2 = 1 from rfl,mul_one,
    show x * goRatio v j * v 2 = x * v (edgeSlot j) by rw [goRatio, mul_assoc,inv_mul_cancel_right]] at hb
  rw [mul_one]
  exact hb.symm.trans ha

omit [DecidableEq G] in
theorem ThetaLeaves.free (H : ThetaLeaves v) :
    freeTwo (v 0 * (v 2)⁻¹) (v 1 * (v 2)⁻¹) := by
  classical
  let l : Bool → G := fun _ => 1
  let r := goRatio v
  have inj : Function.Injective (FreeGroup.lift (ratios l r)) := by
    apply (injective_iff_map_eq_one _).mpr
    intro w eq
    obtain ⟨X,h⟩ := label_word l r w 1
    obtain ⟨f,hf⟩ := H.labels X
    have e := h f hf
    rw [eq,mul_one] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  exact freeTwo.of_pair inj (by simp [ratios,l,r,goRatio,edgeSlot])
    (by simp [ratios,l,r,goRatio,edgeSlot])

structure NoThetaLeaves (v : Fin 3 → G) (E : Finset (G × Fin 3)) : Prop where
  source : ∀ e ∈ E, ∃ j ≠ e.2, (e.1,j) ∈ E
  target : ∀ e ∈ E, ∃ d ∈ E, d.2 ≠ e.2 ∧ d.1 * v d.2 = e.1 * v e.2

omit [DecidableEq G] in
theorem noTheta_of_closed (q : ¬ (LeafAt startEdge (endEdge v) E ∨
    LeafAt (endEdge v) startEdge E)) : NoThetaLeaves v E := by
  constructor
  · intro e he
    by_contra! none
    refine q (.inl ⟨e,he,?_,fun _ _ h => Sum.inr_ne_inl h⟩)
    intro d hd eq
    have first : d.1 = e.1 := Sum.inl.inj eq
    have second : d.2 = e.2 := by
      by_contra ne
      exact none d.2 ne (by rw [← first];exact hd)
    exact Prod.ext first second
  intro e he
  by_contra! none
  refine q (.inr ⟨e,he,?_,fun _ _ h => Sum.inl_ne_inr h⟩)
  intro d hd eq
  have same : d.1 * v d.2 = e.1 * v e.2 := Sum.inr.inj eq
  have second : d.2 = e.2 := Classical.byContradiction (fun ne => none d hd ne same)
  rw [second] at same
  exact Prod.ext (mul_right_cancel same) second

#print axioms edgeTag_slot
#print axioms ThetaLeaves.labels
#print axioms ThetaLeaves.free
#print axioms noTheta_of_closed

end Kourovka.«20.12»
