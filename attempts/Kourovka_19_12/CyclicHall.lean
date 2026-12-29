import FormalConjecturesUtil

/-! The independent-set test for the remaining classes in linear_cyclic.md.
T is the set of unsplit cyclic vertices, U is the union of the primary
and split vertices, A is the part of U outside T, and E consists of
unsplit cyclic vertices with a simple rational root. -/
namespace Kourovka.«19.12».CyclicHall

variable {ι : Type*} [DecidableEq ι]

theorem cover (V T U A E : Finset ι) (R : ι → ι → Prop)
    (ht : T ⊆ V) (hu : U ⊆ V)
    (ha : ∀ i ∈ U, i ∉ T → i ∈ A)
    (hB : ∀ i ∈ V, i ∉ U → ∀ j ∈ T, R i j)
    (hP : ∀ i ∈ T, ∀ j ∈ V, j ∉ U → R i j)
    (hA : ∀ i ∈ A, ∀ j ∈ E, R i j)
    (tc : V.card ≤ 2*T.card) (uc : 2*U.card ≤ V.card) (ac : A.card ≤ E.card)
    (I N : Finset ι) (hi : I ⊆ V) (hind : ∀ i ∈ I, ∀ j ∈ I, ¬ R i j)
    (hn : ∀ i ∈ I, ∀ j, R i j → j ∈ N) : I.card ≤ N.card := by
  by_cases iu : I ⊆ U
  · by_cases it : ∃ i ∈ I, i ∈ T
    · obtain ⟨i, hii, hit⟩ := it
      have hsub : V \ U ⊆ N := by
        intro j hj
        obtain ⟨hv, hj'⟩ := Finset.mem_sdiff.mp hj
        exact hn i hii j (hP i hit j hv hj')
      have h1 := Finset.card_le_card iu
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hu] at h2
      omega
    · have hia : I ⊆ A := fun i h => ha i (iu h) (fun ht' => it ⟨i,h,ht'⟩)
      by_cases h : I.Nonempty
      · obtain ⟨i,hi'⟩ := h
        have hsub : E ⊆ N := fun j hj => hn i hi' j (hA i (hia hi') j hj)
        exact le_trans (Finset.card_le_card hia) (le_trans ac (Finset.card_le_card hsub))
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · obtain ⟨i,hii,hiu⟩ := Finset.not_subset.mp iu
    have h : ∀ j ∈ T, R i j := hB i (hi hii) hiu
    have hsub : T ⊆ N := fun j hj => hn i hii j (h j hj)
    have hdiff : I ⊆ V \ T := by
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨hi hj, fun he => hind i hii j hj (h j he)⟩
    have h1 := Finset.card_le_card hdiff
    rw [Finset.card_sdiff_of_subset ht] at h1
    have h2 := Finset.card_le_card hsub
    omega

/-- Each of the reserved swaps removes at most one vertex from T,
at least one from U, and at least as many from A as from E when counted
over all the swaps. -/
theorem deletion (v t u a e v' t' u' a' e' m : ℕ)
    (h1 : v ≤ 2*t) (h2 : 2*u ≤ v) (h3 : a ≤ e)
    (hv : v = v' + 2*m) (ht : t ≤ t' + m) (hu : u' + m ≤ u)
    (he : e + a' ≤ e' + a) :
    v' ≤ 2*t' ∧ 2*u' ≤ v' ∧ a' ≤ e' := by omega

#print axioms cover
#print axioms deletion

end Kourovka.«19.12».CyclicHall
