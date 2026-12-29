import FormalConjecturesUtil

/-!
# A counting lemma for the torus argument in Kourovka 19.12
An exponent vector is projected by replacing coordinate i by zero.
-/

namespace Kourovka.«19.12»

variable {r t : ℕ}

/-- The set of projected monomials. -/
def shadow (D : Finset (Fin r → ℕ)) (i : Fin r) : Finset (Fin r → ℕ) :=
  D.image fun a => Function.update a i 0

/-- In a down-set smaller than a full box, every exponent misses the top
    of the box in some coordinate. -/
theorem small_coordinate {D : Finset (Fin r → ℕ)}
    (hd : ∀ a ∈ D, ∀ b, b ≤ a → b ∈ D) (ht : D.card < t ^ r) (a) (ha : a ∈ D) :
    ∃ i, a i < t := by
  classical
  by_contra! h
  let f (b : Fin r → Fin t) : ↥D :=
    ⟨fun i => (b i).val, hd a ha _ (fun i => (b i).isLt.le.trans (h i))⟩
  have hf : Function.Injective f := by
    intro x y e
    funext i
    exact Fin.ext (congrFun (congrArg Subtype.val e) i)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  exact ht.not_ge hcard

/-- At least one coordinate shadow has size at least |D|/(r t). -/
theorem large_shadow (hr : 0 < r) (D : Finset (Fin r → ℕ))
    (hd : ∀ a ∈ D, ∀ b, b ≤ a → b ∈ D) (ht : D.card < t ^ r) :
    ∃ i, D.card ≤ r * (t * (shadow D i).card) := by
  classical
  let slice (i : Fin r) := D.filter (fun a => a i < t)
  have sub : D ⊆ Finset.univ.biUnion slice := by
    intro a ha
    obtain ⟨i, hi⟩ := small_coordinate hd ht a ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hi⟩⟩
  have bound (i : Fin r) : (slice i).card ≤ t * (shadow D i).card := by
    let F (a : Fin r → ℕ) := (a i, Function.update a i 0)
    have h : (slice i).card ≤ (Finset.range t ×ˢ shadow D i).card := by
      apply Finset.card_le_card_of_injOn F
      · intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr h2, Finset.mem_image.mpr ⟨a, h1, rfl⟩⟩
      · intro a _ b _ e
        funext j
        by_cases hj : j = i
        · subst j
          exact congrArg Prod.fst e
        · have h' : Function.update a i 0 j = Function.update b i 0 j :=
            congrFun (congrArg Prod.snd e) j
          simpa only [Function.update_of_ne hj] using h'
    simpa only [Finset.card_product, Finset.card_range] using h
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun j => (shadow D j).card) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨i, (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)⟩
  have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin r))
    (fun j => (slice j).card) (t * (shadow D i).card)
    (fun j hj => (bound j).trans (Nat.mul_le_mul_left t (hi j hj)))
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hs

#print axioms small_coordinate
#print axioms large_shadow

end Kourovka.«19.12»
