/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fork_colors

/-!
# Kourovka 20.12. The eleven surviving suffixes and a bound for the color of the identity
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

def forkInputs (x y v : G) : Finset G :=
  {1,y⁻¹*x,x⁻¹,x,y,x*(y⁻¹*x),y*x⁻¹,v,y⁻¹*x*v,y*v,x*(y⁻¹*x*v)}

theorem Fork.inputList (h : Fork x y u v (forkThree x y v))
    (high : 18 ≤ #(fiveGrid y x * forkThree x y v)) :
    mixedInputs x y u (forkThree x y v) = forkInputs x y v := by
  apply eq_of_subset_of_card_le
  · rw [h.inputs high]
    intro s hs
    obtain ⟨k,l⟩ := mem_sdiff.mp hs
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp k
    simp only [forkThree,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;>
      simp [forkInputs,mul_assoc] at l ⊢
  rw [(h.base.exact_inputs high).1]
  unfold forkInputs
  apply (card_insert_le _ _).trans
  repeat (apply Nat.add_le_add_right _ 1;apply (card_insert_le _ _).trans)
  simp

variable {f g : G → ℕ}

/-- All x and y moves between surviving inputs change the color. -/
def Toggles (x y : G) (T : Finset G) (f : G → ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ ({x,y} : Finset G), b*a ∈ T → f a + f (b*a) = 1

theorem Toggles.edge (h : Toggles x y T f) (ha : a ∈ T) (hb : b ∈ ({x,y} : Finset G))
    (ht : t ∈ T) (e : b*a = t) : f a + f t = 1 := e ▸ h a ha b hb (e.symm ▸ ht)

theorem Toggles.initial (h : Toggles x y (forkInputs x y v) f) :
    f (y⁻¹*x) = f 1 ∧ f (y*x⁻¹) = f 1 ∧ f x + f 1 = 1 ∧ f y + f 1 = 1 ∧
    f x⁻¹ + f 1 = 1 ∧ f (x*(y⁻¹*x)) + f 1 = 1 ∧
    f v + f (y*v) = 1 ∧ f (y⁻¹*x*v) + f (x*(y⁻¹*x*v)) = 1 := by
  have a := h.edge (a := 1) (b := x) (t := x) (by simp [forkInputs]) (by simp)
    (by simp [forkInputs]) (mul_one _)
  have b := h.edge (a := 1) (b := y) (t := y) (by simp [forkInputs]) (by simp)
    (by simp [forkInputs]) (mul_one _)
  have c := h.edge (a := x⁻¹) (b := x) (t := 1) (by simp [forkInputs]) (by simp)
    (by simp [forkInputs]) (mul_inv_cancel _)
  have d := h.edge (a := y⁻¹*x) (b := y) (t := x) (by simp [forkInputs]) (by simp)
    (by simp [forkInputs]) (mul_inv_cancel_left _ _)
  have e := h x⁻¹ (by simp [forkInputs]) y (by simp) (by simp [forkInputs])
  have i := h (y⁻¹*x) (by simp [forkInputs]) x (by simp) (by simp [forkInputs])
  exact ⟨by omega,by omega,by omega,by omega,c,by omega,
    h _ (by simp [forkInputs]) _ (by simp) (by simp [forkInputs]),
    h _ (by simp [forkInputs]) _ (by simp) (by simp [forkInputs])⟩

theorem Toggles.small (h : Toggles x y (forkInputs x y v) f) :
    #((forkInputs x y v).filter fun s => f s = f 1) ≤ 5 := by
  obtain ⟨_,_,a,b,c,d,e,i⟩ := h.initial
  let Q (a b : G) := ({a,b} : Finset G).filter fun s => f s = f 1
  have two {a b : G} (k : f a + f b = 1) : #(Q a b) ≤ 1 := by
    have ne : f a ≠ f b := by omega
    apply card_le_one.mpr
    intro r hr s hs
    simp only [Q,mem_filter,mem_insert,mem_singleton] at hr hs
    grind only
  let M : Finset G := {1,y⁻¹*x,y*x⁻¹}
  have p : #M ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  have sub : (forkInputs x y v).filter (fun s => f s = f 1) ⊆
      M ∪ Q v (y*v) ∪ Q (y⁻¹*x*v) (x*(y⁻¹*x*v)) := by
    intro s hs
    have nx : f x ≠ f 1 := by omega
    have ny : f y ≠ f 1 := by omega
    have nz : f x⁻¹ ≠ f 1 := by omega
    have nt : f (x*(y⁻¹*x)) ≠ f 1 := by omega
    simp only [forkInputs,M,Q,mem_union,mem_insert,mem_singleton,mem_filter] at hs ⊢
    grind only
  have j := (card_union_le M (Q v (y*v))).trans (Nat.add_le_add p (two e))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add j (two i)))

#print axioms Fork.inputList
#print axioms Toggles.edge
#print axioms Toggles.initial
#print axioms Toggles.small

end Kourovka.«20.12»
