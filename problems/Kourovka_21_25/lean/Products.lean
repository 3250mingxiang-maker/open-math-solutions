import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Group-theoretic deductions used in the class product arguments. -/
namespace SylowProducts

open Finset Subgroup
open scoped Classical

theorem odd_fixed {α : Type} [Finite α] (T : Finset α) (f : α → α)
    (stable : ∀ x ∈ T, f x ∈ T) (inv : Function.Involutive f)
    (odd : Odd T.card) : ∃ x ∈ T, f x = x := by
  by_contra! none
  let := Fintype.ofFinite α
  let idx := Fintype.equivFin α
  let P := fun x => idx x < idx (f x)
  have hcard : (T.filter P).card = (T.filter (fun x => ¬ P x)).card := by
    apply card_bij (fun x _ => f x)
    · intro x hx
      obtain ⟨ht,hx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨stable x ht, ?_⟩
      dsimp [P] at *
      rw [inv x]
      exact not_lt.mpr hx.le
    · exact fun _ _ _ _ h => inv.injective h
    · intro x hx
      obtain ⟨ht,hx⟩ := mem_filter.mp hx
      refine ⟨f x, mem_filter.mpr ⟨stable x ht, ?_⟩, inv x⟩
      dsimp [P] at *
      rw [inv x]
      exact lt_of_le_of_ne (not_lt.mp hx) (fun e => none x ht (idx.injective e))
  have hc := card_filter_add_card_filter_not (s := T) P
  obtain ⟨k,hk⟩ := odd
  omega

variable {G : Type} [Group G] [Finite G] {p r : ℕ}

noncomputable def factorizations (A B : Set G) (z : G) : Finset (G × G) :=
  (Set.toFinite {t : G × G | t.1 ∈ A ∧ t.2 ∈ B ∧ t.1 * t.2 = z}).toFinset

@[simp] lemma mem_factorizations {A B : Set G} {z : G} {t : G × G} :
    t ∈ factorizations A B z ↔ t.1 ∈ A ∧ t.2 ∈ B ∧ t.1 * t.2 = z := by
  simp [factorizations]

/-- Odd class coefficients descend to the fixed points of an involution. -/
theorem descend {A B : Set G} {z : G} (σ : G ≃* G) (inv : Function.Involutive σ)
    (hA : ∀ x ∈ A, σ x ∈ A) (hB : ∀ y ∈ B, σ y ∈ B) (hz : σ z = z)
    (odd : Odd (factorizations A B z).card) :
    ∃ x ∈ A, ∃ y ∈ B, x * y = z ∧ σ x = x ∧ σ y = y := by
  let f := fun t : G × G => (σ t.1, σ t.2)
  have hf : Function.Involutive f := by
    rintro ⟨x,y⟩
    simp only [f, inv x, inv y]
  have hs : ∀ t ∈ factorizations A B z, f t ∈ factorizations A B z := by
    intro t ht
    obtain ⟨ha,hb,he⟩ := mem_factorizations.mp ht
    exact mem_factorizations.mpr ⟨hA _ ha,hB _ hb, by
      dsimp [f]
      rw [← map_mul,he,hz]⟩
  obtain ⟨t,ht,he⟩ := odd_fixed _ f hs hf odd
  obtain ⟨ha,hb,hz⟩ := mem_factorizations.mp ht
  exact ⟨t.1,ha,t.2,hb,hz,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- Lift any two suitable prime-power subgroups. Local exclusions may use the full
orders of the eventual Sylows, or the fact that they contain the given subgroups. -/
theorem from_overgroups {U V : Subgroup G} {z : G}
    (hu : IsPGroup p U) (hv : IsPGroup r V) (hz : z ∈ U ⊔ V)
    (avoid : ∀ M : Subgroup G, IsCoatom M → z ∈ M →
       ¬ (U ≤ M ∧ V ≤ M ∧ p ^ (Nat.card G).factorization p ∣ Nat.card M ∧
          r ^ (Nat.card G).factorization r ∣ Nat.card M))
    [Fact p.Prime] [Fact r.Prime] :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  obtain ⟨P,hP⟩ := hu.exists_le_sylow
  obtain ⟨R,hR⟩ := hv.exists_le_sylow
  refine ⟨P,R,?_⟩
  by_contra h
  obtain ⟨M,hm,hM⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
  obtain ⟨h1,h2⟩ := sup_le_iff.mp hM
  have huM := hP.trans h1
  have hvM := hR.trans h2
  exact avoid M hm ((sup_le huM hvM) hz)
    ⟨huM,hvM, P.card_eq_multiplicity ▸ card_dvd_of_le h1,
      R.card_eq_multiplicity ▸ card_dvd_of_le h2⟩

/-- A product with a prime missing from every maximal overgroup. -/
theorem missing_prime {x y : G} (hx : orderOf x = p) (hy : orderOf y = r)
    (avoid : ∀ M : Subgroup G, IsCoatom M → x * y ∈ M → ¬ p ∣ Nat.card M) :
    ∃ (P : Sylow p G) (R : Sylow r G), (P : Subgroup G) ⊔ (R : Subgroup G) = ⊤ := by
  have aux {z : G} {q : ℕ} (h : orderOf z = q) : ∃ P : Sylow q G, z ∈ P := by
    have hc : Nat.card (zpowers z) = q ^ 1 := by rw [Nat.card_zpowers,h,pow_one]
    obtain ⟨P,hP⟩ := (IsPGroup.of_card hc).exists_le_sylow
    exact ⟨P, hP (mem_zpowers z)⟩
  obtain ⟨P,hP⟩ := aux hx
  obtain ⟨R,hR⟩ := aux hy
  refine ⟨P,R,?_⟩
  by_contra h
  obtain ⟨M,hm,hM⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
  obtain ⟨h1,h2⟩ := sup_le_iff.mp hM
  exact avoid M hm (M.mul_mem (h1 hP) (h2 hR)) (hx ▸ M.orderOf_dvd_natCard (h1 hP))

end SylowProducts

#print axioms SylowProducts.descend
#print axioms SylowProducts.from_overgroups
#print axioms SylowProducts.missing_prime
