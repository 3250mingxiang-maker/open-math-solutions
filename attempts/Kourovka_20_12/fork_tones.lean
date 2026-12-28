/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fork_input

/-!
# Kourovka 20.12. The two color classes and the products they contribute
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

def paleBase (x y : G) : Finset G := {1,y⁻¹*x,y*x⁻¹}
def darkBase (x y : G) : Finset G := {x⁻¹,x,y,x*(y⁻¹*x)}
def palePair (x y : G) : Finset G := {y,x*(y⁻¹*x)}
def darkPair (x y : G) : Finset G := {1,y⁻¹*x}

def paleInputs (x y v : G) := paleBase x y ∪ band (palePair x y) v
def darkInputs (x y v : G) := darkBase x y ∪ band (darkPair x y) v

theorem fork_inputs_split (x y v : G) :
    forkInputs x y v = paleInputs x y v ∪ darkInputs x y v := by
  ext t
  simp only [paleInputs,darkInputs,paleBase,darkBase,palePair,darkPair,band,
    image_insert,image_singleton,forkInputs,mem_insert,mem_singleton,mem_union,one_mul,mul_assoc]
  tauto

theorem Fork.painting (h : Fork x y u v (forkThree x y v))
    (wide : #(fiveGrid x y * forkThree x y v) = 17)
    (high : 18 ≤ #(fiveGrid y x * forkThree x y v)) :
    ∃ f, Toggles x y (forkInputs x y v) f ∧
      (∀ z ∈ paleInputs x y v, f z = f 1) ∧
      (∀ z ∈ darkInputs x y v, f z + f 1 = 1) := by
  obtain ⟨f,g,c⟩ := h.colors high
  have flip : Toggles x y (mixedInputs x y u (forkThree x y v)) f := by
    intro a ha b hb ht
    exact h.base.mixed.color_steps h.base.privateBlock c ha hb ht
  have p : Toggles x y (forkInputs x y v) f := h.inputList high ▸ flip
  have s := p.small
  rw [← h.inputList high] at s
  have a := h.force_left wide high c s
  have b := h.force_right high c s
  obtain ⟨i,j,k,l,m,n,t,r⟩ := p.initial
  have o : f 1 < 2 := ContactPartition.onInput c 1 (h.base.mixed.anchors h.pat.members.1)
  have light (z : G) (hz : z ∈ paleInputs x y v) : f z = f 1 := by
    simp only [paleInputs,paleBase,palePair,band,image_insert,image_singleton,
      mem_union,mem_insert,mem_singleton,mul_assoc] at hz
    simp only [mul_assoc] at r b
    rcases hz with (e|e|e)|e|e <;> rw [e] <;> omega
  refine ⟨f,p,light,?_⟩
  intro z hq
  simp only [darkInputs,darkBase,darkPair,band,image_insert,image_singleton,
    mem_union,mem_insert,mem_singleton,one_mul,mul_assoc] at hq
  simp only [mul_assoc] at n b r
  rcases hq with (d|d|d|d)|d|d <;> rw [d] <;> omega

#print axioms fork_inputs_split
#print axioms Fork.painting

end Kourovka.«20.12»
