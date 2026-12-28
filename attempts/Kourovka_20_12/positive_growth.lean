/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import tree_cases

/-!
# Kourovka 20.12. Counting the positive words in a ball of row ratios
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {S : Finset G} {n : ℕ}

def readPair (x y : G) (l : List Bool) : G :=
  (l.map (fun i => if i then y else x)).prod

theorem readPair.mem (hx : x ∈ S) (hy : y ∈ S) (l : List Bool) :
    readPair x y l ∈ S^l.length := by
  induction l with
  | nil => simp [readPair]
  | cons b l ih =>
    rw [List.length_cons,pow_succ']
    cases b
    · exact mul_mem_mul hx ih
    exact mul_mem_mul hy ih

def wordBall (x y : G) (n : ℕ) : Finset G :=
  (Finset.univ : Finset (Fin n → Bool)).image (fun f => readPair x y (List.ofFn f))

theorem PositivePair.card (h : PositivePair x y) (n : ℕ) : #(wordBall x y n) = 2^n := by
  unfold wordBall
  rw [card_image_of_injective _ (show Function.Injective (fun f : Fin n → Bool =>
    readPair x y (List.ofFn f)) from fun _ _ eq => List.ofFn_injective (h eq))]
  simp

theorem PositivePair.growth (h : PositivePair x y) (hx : x ∈ S) (hy : y ∈ S) (n : ℕ) :
    2^n ≤ #(S^n) := by
  rw [← h.card n]
  apply card_le_card
  intro w hw
  obtain ⟨f,_,rfl⟩ := mem_image.mp hw
  simpa only [List.length_ofFn] using readPair.mem hx hy (List.ofFn f)

theorem ShortPositive.growth (h : ShortPositive A) (n : ℕ) :
    2^n ≤ #((A*A⁻¹)^(3*n)) := by
  obtain ⟨x,hx,y,hy,f⟩ := h
  rw [pow_mul]
  exact f.growth hx hy _

theorem ordered_34_growth (h2 : HasUniqueNProd 2 G)
    (V : Fin 3 → Finset G) (ca : #(V 0) = 3) (cb : #(V 1) = 4) (hc : (V 2).Nonempty)
    (small : #((V 0 * (V 0)⁻¹)^(3*n)) < 2^n) :
    ∃ g, ∃! w : Fin 3 → G, (∀ i, w i ∈ V i) ∧ (List.ofFn w).prod = g := by
  apply Triple.ordered
  by_contra bad
  exact small.not_ge ((free_positive_34 h2 bad ca cb hc).growth _)

#print axioms readPair.mem
#print axioms PositivePair.card
#print axioms PositivePair.growth
#print axioms ShortPositive.growth
#print axioms ordered_34_growth

end Kourovka.«20.12»
