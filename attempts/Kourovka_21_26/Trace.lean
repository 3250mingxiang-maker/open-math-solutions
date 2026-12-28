import FormalConjecturesUtil

/-!
# Moving a subset under a 2-group

An inclusion-minimal marking, in the sense of setwise stabilizer containment,
has a disjoint translate. In fact the orbit induces every trace on the marking.
-/

open MulAction
open scoped Pointwise Classical

namespace SylowTrace

variable {G I : Type} [Group G] [MulAction G I] [DecidableEq I]

def Essential (G : Type) [Group G] [MulAction G I] (A : Finset I) : Prop :=
  ∀ B : Finset I, B ⊂ A → ¬ stabilizer G B ≤ stabilizer G A

/-- The orbit members which contain a given subset, with the latter's
setwise stabilizer acting on them. -/
def above (G : Type) [Group G] [MulAction G I] (A B : Finset I) :
    SubMulAction (stabilizer G B) (Finset I) where
  carrier := {X | X ∈ orbit G A ∧ B ⊆ X}
  smul_mem' := by
    intro h X hx
    change h.val • X ∈ orbit G A ∧ B ⊆ h.val • X
    obtain ⟨⟨g,rfl⟩,hsub⟩ := hx
    refine ⟨⟨h.val*g,mul_smul _ _ _⟩,?_⟩
    have ht := Finset.smul_finset_subset_smul_finset (a := h.val) hsub
    rwa [mem_stabilizer_iff.mp h.property] at ht

theorem incidence_even (hp : IsPGroup 2 G) {A B : Finset I} (h : Essential G A)
    (hs : B ⊂ A) : 2 ∣ Nat.card (above G A B) := by
  by_contra hn
  obtain ⟨X,hX⟩ := (hp.to_subgroup (stabilizer G B)).nonempty_fixed_point_of_prime_not_dvd_card
    (above G A B) hn
  have fixed : ∀ g ∈ stabilizer G B, g • X.val = X.val :=
    fun g hg => congrArg Subtype.val (mem_fixedPoints.mp hX ⟨g,hg⟩)
  obtain ⟨g,hg⟩ := X.property.1
  change g • A = X.val at hg
  have small : g⁻¹ • B ⊂ A := by
    refine ⟨Finset.smul_finset_subset_iff.mpr ?_,?_⟩
    · rw [inv_inv,hg]
      exact X.property.2
    intro inc
    have bad := Finset.card_le_card inc
    rw [Finset.card_smul_finset] at bad
    exact (Finset.card_lt_card hs).not_ge bad
  apply h _ small
  intro k hk
  have he : g*k*g⁻¹ ∈ stabilizer G B := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.mp hk, smul_inv_smul]
  have eq := fixed _ he
  rw [← hg, mul_smul, mul_smul, inv_smul_smul] at eq
  exact mem_stabilizer_iff.mpr (MulAction.injective g eq)

variable [Fintype I]

noncomputable def indicator {G : Type} [Group G] [MulAction G I] (A : Finset I) (B X : Finset I) : ZMod 2 :=
  if X ∈ orbit G A ∧ B ⊆ X then 1 else 0

theorem incidence (hp : IsPGroup 2 G) {A B : Finset I}
    (h : Essential G A) (hs : B ⊆ A) :
    ∑ X, indicator (G := G) A B X = if A ⊆ B then 1 else 0 := by
  by_cases h' : A ⊆ B
  · have e := Finset.Subset.antisymm h' hs
    subst B
    rw [ite_eq_left (Finset.Subset.refl _)]
    have one (X : Finset I) : indicator (G := G) A A X = if X = A then 1 else 0 := by
      have iff : X ∈ orbit G A ∧ A ⊆ X ↔ X = A := by
        constructor
        · rintro ⟨⟨g,rfl⟩,hAX⟩
          exact (Finset.eq_of_subset_of_card_le hAX (Finset.card_smul_finset g A).le).symm
        rintro rfl
        exact ⟨mem_orbit_self _,Finset.Subset.refl _⟩
      simp only [indicator,iff]
    simp [one]
  rw [ite_eq_right h']
  unfold indicator
  rw [Finset.sum_boole]
  let s := fun X : Finset I => X ∈ orbit G A ∧ B ⊆ X
  change ↑(Finset.univ.filter s).card = (0 : ZMod 2)
  rw [← Fintype.card_subtype s, ← Nat.card_eq_fintype_card, ZMod.natCast_eq_zero_iff]
  exact incidence_even hp h ⟨hs,h'⟩

theorem all_traces (hp : IsPGroup 2 G) {A : Finset I}
    (h : Essential G A) (C : Finset I) (hc : C ⊆ A) :
    ∃ g : G, A ∩ (g • A) = C := by
  by_contra hn
  push Not at hn
  have eq : (∑ B ∈ (A \ C).powerset, ∑ X, indicator (G := G) A (C ∪ B) X) = 1 := by
    have term (B : Finset I) (hb : B ∈ (A \ C).powerset) :
        ∑ X, indicator (G := G) A (C ∪ B) X = if B = A \ C then 1 else 0 := by
      have hb' := Finset.mem_powerset.mp hb
      rw [incidence hp h (Finset.union_subset hc (hb'.trans Finset.sdiff_subset))]
      have test : A ⊆ C ∪ B ↔ B = A \ C := by
        constructor
        · intro hab
          refine Finset.Subset.antisymm hb' ?_
          intro z hz
          exact (Finset.mem_union.mp (hab (Finset.mem_sdiff.mp hz).1)).resolve_left
            (Finset.mem_sdiff.mp hz).2
        rintro rfl
        exact fun z hz => Finset.mem_union.mpr (or_iff_not_imp_left.mpr
          (fun hh => Finset.mem_sdiff.mpr ⟨hz,hh⟩))
      simp only [test]
    rw [Finset.sum_congr rfl term]
    simp
  rw [Finset.sum_comm] at eq
  have zero (X : Finset I) : ∑ B ∈ (A \ C).powerset,
      indicator (G := G) A (C ∪ B) X = 0 := by
    by_cases ht : X ∈ orbit G A ∧ C ⊆ X
    · obtain ⟨g,hg⟩ := ht.1
      change g • A = X at hg
      have pos : 0 < ((A \ C) ∩ X).card := by
        apply Finset.card_pos.mpr
        by_contra he
        apply hn g
        rw [hg]
        refine Finset.Subset.antisymm ?_ (Finset.subset_inter hc ht.2)
        intro i hi
        by_contra hi'
        obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
        exact he ⟨i,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1,hi'⟩,h2⟩⟩
      unfold indicator
      simp only [ht.1,Finset.union_subset_iff,ht.2,true_and]
      rw [Finset.sum_boole]
      have sets : ((A \ C).powerset.filter (fun B => B ⊆ X)) =
          ((A \ C) ∩ X).powerset := by
        ext B
        simp
      rw [sets,Finset.card_powerset,ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self 2 pos.ne'
    apply Finset.sum_eq_zero
    intro B _
    exact ite_eq_right fun h' => ht ⟨h'.1,(Finset.union_subset_iff.mp h'.2).1⟩
  simp only [zero,Finset.sum_const_zero] at eq
  exact zero_ne_one eq

theorem disjoint_translate (hp : IsPGroup 2 G) {A : Finset I} (h : Essential G A) :
    ∃ g : G, Disjoint A (g • A) := by
  obtain ⟨g,hg⟩ := all_traces hp h ∅ (Finset.empty_subset _)
  exact ⟨g,Finset.disjoint_iff_inter_eq_empty.mpr hg⟩

end SylowTrace

#print axioms SylowTrace.incidence_even
#print axioms SylowTrace.incidence
#print axioms SylowTrace.all_traces
#print axioms SylowTrace.disjoint_translate
