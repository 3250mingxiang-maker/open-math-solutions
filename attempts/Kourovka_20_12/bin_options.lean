/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mask_options

/-!
# Kourovka 20.12. Deriving mandatory disjunctions from the contact count
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i j : ℕ} {u v : G}

variable {Y : List Bin} {pairs triples : List ℕ} {F : Finset Alphabet} {V : ℕ → G}

def binOptions (Y : List Bin) := (excesses [] 1 Y).map atomMask

/-- Check the two bounds for one family. The list of compatible pairs
is computed, so it cannot omit a surviving pair. -/
def ValidBins (w : ℕ → Alphabet) (t : ℕ → ℕ) (k : ℕ) (F : Finset Alphabet)
    (Y : List Bin) (pairs triples : List ℕ) : Prop :=
  binWords w Y = F.val ∧
  verifyCaps w (Y.flatMap binPairs) pairs = true ∧
  verifyCaps w (excesses [] 2 Y) triples = true ∧
  ∀ s ∈ excesses [] 1 Y, ∀ i ∈ s, t i = k

instance (w : ℕ → Alphabet) (t : ℕ → ℕ) (k : ℕ) (F : Finset Alphabet)
    (Y : List Bin) (pairs triples : List ℕ) : Decidable (ValidBins w t k F Y pairs triples) := by
  unfold ValidBins
  infer_instance

theorem ValidBins.bound [DecidableEq G] (h : ValidBins w t k F Y pairs triples)
    (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy)) (v : G) :
    hits f v F.val ≤ 2 := by
  rw [← h.1]
  exact bin_limit (s := []) (by simp [Together])
    (verifyCaps_sound h2 dir h.2.1) (verifyCaps_sound h2 dir h.2.2.1)

theorem ValidBins.hits [DecidableEq G] (h : ValidBins w t k F Y pairs triples)
    (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (need : Kourovka.«20.12».hits f v F.val ≥ 2)
    (link : v = if k = 3 then 1 else V k) :
    AnyMask (Contact f V w t) (binOptions Y) := by
  by_contra e
  have r : Rejects (fun i => f (w i) = v) (excesses [] 1 Y) := by
    intro s hs q
    apply e
    refine ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,Together.mask_on ?_⟩
    intro i hi
    rw [Contact,h.2.2.2 s hs i hi,q i hi,link]
  have v := bin_limit (s := []) (by simp [Together]) (verifyCaps_sound h2 dir h.2.1) r
  rw [h.1] at v
  omega

#print axioms ValidBins.bound
#print axioms ValidBins.hits

end Kourovka.«20.12»
