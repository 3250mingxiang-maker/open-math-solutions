import FormalConjecturesUtil

/-!
# Stabilizers in a finite linear action and its dual

Equality of all subgroup fixed-point counts determines the number of points
with each exact stabilizer. Averaging computes those counts for the dual.
-/

namespace SylowPairing

section Counting
variable {X Y I : Type} [Finite X] [Finite Y] [PartialOrder I]

theorem upper_count [Fintype I] [LocallyFiniteOrderTop I] (f : X → I) (a : I) :
    Nat.card {x // a ≤ f x} =
    ∑ i ∈ Finset.Ici a, Nat.card {x // f x = i} := by
  classical
  let := Fintype.ofFinite X
  let S := Finset.univ.filter (fun x => a ≤ f x)
  have he : (∑ x ∈ S, (1 : ℕ)) = Nat.card {x // a ≤ f x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [S]
  rw [← he, ← Finset.sum_fiberwise S f]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici a))
       (f := fun i => ∑ x ∈ S with f x = i, (1 : ℕ)) (by
    intro i _ hi
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hx
    exact (hi (Finset.mem_Ici.mpr (hf ▸ (Finset.mem_filter.mp hs).2))).elim)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hf : (S.filter fun x => f x = i) = (Finset.univ.filter fun x => f x = i) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro e
    exact e.symm ▸ Finset.mem_Ici.mp hi
  rw [hf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

theorem exact_count [Finite I] [OrderTop I] (f : X → I) (g : Y → I)
    (h : ∀ a : I, Nat.card {x // a ≤ f x} = Nat.card {y // a ≤ g y}) (a : I) :
    Nat.card {x // f x = a} = Nat.card {y // g y = a} := by
  classical
  let := Fintype.ofFinite I
  let : LocallyFiniteOrder I := Fintype.toLocallyFiniteOrder
  induction a using WellFoundedGT.induction with
  | ind a ih =>
    have he := h a
    rw [upper_count f a, upper_count g a, ← Finset.add_sum_erase _ _ (Finset.mem_Ici.mpr (le_refl a)),
      ← Finset.add_sum_erase (Finset.Ici a) (fun i => Nat.card {y // g y = i})
        (Finset.mem_Ici.mpr (le_refl a))] at he
    have ht : ∑ i ∈ (Finset.Ici a).erase a, Nat.card {x // f x = i} =
        ∑ i ∈ (Finset.Ici a).erase a, Nat.card {y // g y = i} := by
      refine Finset.sum_congr rfl fun i hi => ih i ?_
      obtain ⟨hne,hge⟩ := Finset.mem_erase.mp hi
      exact lt_of_le_of_ne (Finset.mem_Ici.mp hge) (Ne.symm hne)
    rw [ht] at he
    exact Nat.add_right_cancel he

end Counting

open Representation GroupAlgebra

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

def stab (ρ : Representation k G V) (v : V) : Subgroup G where
  carrier := {g | ρ g v = v}
  one_mem' := by change ρ 1 v = v; simp
  mul_mem' := by
    intro a b ha hb
    change ρ b v = v at hb
    change ρ (a * b) v = v
    rw [map_mul, mul_apply_eq_comp, hb]
    exact ha
  inv_mem' := by
    intro a ha
    change ρ a v = v at ha
    change ρ a⁻¹ v = v
    calc
      _ = ρ a⁻¹ (ρ a v) := congrArg (ρ a⁻¹) ha.symm
      _ = v := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl

section Average
variable (ρ : Representation k G V) [Fintype G] [Invertible (Fintype.card G : k)]

theorem average_mul (g : G) (v : V) : ρ.averageMap (ρ g v) = ρ.averageMap v := by
  rw [averageMap, ← asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul (asAlgebraHom ρ),
    mul_average_right]

theorem dual_average (φ : Module.Dual k V) (h : φ ∈ ρ.dual.invariants) (v : V) :
    φ (ρ.averageMap v) = φ v := by
  have he (g : G) : φ (ρ g v) = φ v := by
    have hf := h g⁻¹
    change φ.comp (ρ (g⁻¹)⁻¹) = φ at hf
    rw [inv_inv] at hf
    exact congrArg (fun u => u v) hf
  simp [averageMap, average, map_sum, he, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k _ (φ v)]
  exact inv_mul_cancel_left₀ (Invertible.ne_zero _) _

theorem dual_card [Finite V] :
    Nat.card ρ.invariants = Nat.card ρ.dual.invariants := by
  classical
  let res : ρ.dual.invariants → Module.Dual k ρ.invariants :=
    fun f => f.val.comp ρ.invariants.subtype
  have bij : Function.Bijective res := by
    constructor
    · intro f g he
      apply Subtype.ext
      ext v
      rw [← dual_average ρ f.val f.property v, ← dual_average ρ g.val g.property v]
      exact congrArg (fun u : Module.Dual k ρ.invariants =>
          u ⟨ρ.averageMap v,ρ.averageMap_invariant v⟩) he
    intro f
    let u := ρ.averageMap.codRestrict ρ.invariants ρ.averageMap_invariant
    refine ⟨⟨f.comp u,?_⟩,?_⟩
    · intro g
      ext v
      exact congrArg f (Subtype.ext (average_mul ρ g⁻¹ v))
    ext v
    exact congrArg f (Subtype.ext (ρ.averageMap_id v.val v.property))
  exact Nat.card_congr ((Module.Free.chooseBasis k ρ.invariants).toDualEquiv.toEquiv.trans
    (Equiv.ofBijective res bij).symm)

end Average

theorem fixed_as_upper (ρ : Representation k G V) (S : Subgroup G) :
    Nat.card {v // S ≤ stab ρ v} = Nat.card (invariants (ρ.comp S.subtype)) := by
  let e : {v // S ≤ stab ρ v} ≃ (invariants (ρ.comp S.subtype)) :=
    { toFun := fun x => ⟨x.val,fun g => x.property g.property⟩
      invFun := fun y => ⟨y.val,fun g hg => y.property ⟨g,hg⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

variable [Finite G] [Finite V] (ρ : Representation k G V)

/-- Equality for each *actual subgroup*, before grouping by conjugacy. -/
theorem dual_exact (hc : (Nat.card G : k) ≠ 0) (S : Subgroup G) :
    Nat.card {v // stab ρ v = S} = Nat.card {f // stab ρ.dual f = S} := by
  classical
  let : Finite (Module.Dual k V) := Finite.of_injective _
    (Module.Free.chooseBasis k V).toDualEquiv.symm.injective
  refine exact_count (stab ρ) (stab ρ.dual) (fun A => ?_) S
  rw [fixed_as_upper, fixed_as_upper]
  let := Fintype.ofFinite A
  have hn : (Fintype.card A : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨m,hm⟩ := Subgroup.card_subgroup_dvd_card A
    intro hz
    apply hc
    rw [hm, Nat.cast_mul, hz, zero_mul]
  let := invertibleOfNonzero hn
  exact dual_card (ρ.comp A.subtype)

theorem replace_by_dual (hc : (Nat.card G : k) ≠ 0) (v : V) :
    ∃ f : Module.Dual k V, stab ρ.dual f = stab ρ v := by
  have hn : Nonempty {w // stab ρ w = stab ρ v} := ⟨⟨v,rfl⟩⟩
  have hp : 0 < Nat.card {w // stab ρ w = stab ρ v} := Nat.card_pos
  rw [dual_exact ρ hc] at hp
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨f.val,f.property⟩

theorem regular_dual_pair (hc : (Nat.card G : k) ≠ 0)
    (h : ∃ v w, ∀ g : G, ρ g v = v → ρ g w = w → ρ g = 1) :
    ∃ v f, ∀ g : G, ρ g v = v → ρ.dual g f = f → ρ g = 1 := by
  obtain ⟨v,w,hvw⟩ := h
  obtain ⟨f,hf⟩ := replace_by_dual ρ hc w
  refine ⟨v,f,fun g hv hff => hvw g hv ?_⟩
  change g ∈ stab ρ w
  rw [← hf]
  exact hff

end SylowPairing

#print axioms SylowPairing.upper_count
#print axioms SylowPairing.exact_count
#print axioms SylowPairing.average_mul
#print axioms SylowPairing.dual_average
#print axioms SylowPairing.dual_card
#print axioms SylowPairing.fixed_as_upper
#print axioms SylowPairing.dual_exact
#print axioms SylowPairing.replace_by_dual
#print axioms SylowPairing.regular_dual_pair
