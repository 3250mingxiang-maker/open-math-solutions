/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import least_up

/-!
# Kourovka 20.12. A simultaneous reduction for all arities
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type} [Group G] [Group D] {n : ℕ}
variable {A : Fin n → Finset G} {f : Fin n → G → D}

/-- One finite set which gives a set without an extreme point in
every action at every point moved by the group. -/
def BlocksActions (S : Finset G) : Prop :=
  S.Nonempty ∧ ∀ (X : Type) (_ : MulAction G X) (_ : DecidableEq X)
    (x : X), (∃ g : G, g • x ≠ x) →
      ∀ d ∈ S.image (· • x), ∃ u : G, u • d ∈ S.image (· • x) ∧
        u⁻¹ • d ∈ S.image (· • x) ∧ u • d ≠ d

/-- Group conditions which can be imposed simultaneously. -/
structure ReducedUP (G : Type) [Group G] : Prop where
  fg : Group.FG G
  maximal : NoProperUP G
  no_sample : ∀ _ : DecidableEq G, ¬ LeftFoelner G
  ab : Finite (Group.Abelianization G)
  uniform : ∃ S : Finset G, BlocksActions S

variable [DecidableEq G]

/-- A normalized globally least bad family, generating a maximal quotient. -/
structure CriticalInput (A : Fin n → Finset G) : Prop where
  least : LeastUP A
  one : ∀ i, 1 ∈ A i
  generates : tupleGroup A = ⊤
  maximal : NoProperUP G

omit [DecidableEq G] in
theorem critical_failure (p : HasUniqueNProd 2 G) (b : ¬ HasUniqueNProd n G) :
    ∃ (D : Type) (_ : Group D) (_ : DecidableEq D) (B : Fin n → Finset D), CriticalInput B := by
  classical
  obtain ⟨H,inst,A,m,one⟩ := least_over_up p b
  let _ := tupleGroup_fg A
  let _ := m.bad.support_nontrivial
  obtain ⟨N,h⟩ := maximal_up_kernel (m.up.subgroup (tupleGroup A))
  let _ := h.1.1
  have stop := maximal_quotient h
  let _ := stop.nt
  obtain ⟨mx,o,gen,_⟩ := m.project one (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) stop.up
  exact ⟨_,inferInstance,inferInstance,_,mx,o,gen,stop⟩

theorem CriticalInput.surj (h : CriticalInput A) :
    Function.Surjective (tupleGroup A).subtype :=
  fun g => ⟨⟨g,by rw [h.generates]; exact Subgroup.mem_top _⟩,rfl⟩

theorem CriticalInput.bound (h : CriticalInput A) :
    Finite (Group.Abelianization G) ∧
      Nat.card (Group.Abelianization G) ^ 2 * ∏ i, #(A i) ≤ (2*n)^excess A :=
  h.least.minimal.abelian_image h.one (Group.Abelianization.of.comp (tupleGroup A).subtype)
    ((Group.Abelianization.surjective_of G).comp h.surj)

theorem CriticalInput.blocks (h : CriticalInput A) : BlocksActions (values A) :=
  ⟨⟨_,mem_values.mpr ⟨fun _ => 1,h.one,rfl⟩⟩,fun _ _ _ _ moves =>
    h.least.minimal.no_extreme h.one h.generates moves⟩

theorem CriticalInput.reduced (h : CriticalInput A) (hn : 2 ≤ n) : ReducedUP G := by
  let _ := tupleGroup_fg A
  refine ⟨Group.fg_of_surjective h.surj,h.maximal,?_,h.bound.1,_,h.blocks⟩
  have bad := h.least.bad
  have up := h.least.up
  intro _ amen
  exact bad.2 (((foelner_iff amen hn).mpr up) A bad.1)

omit [DecidableEq G] in
theorem action_reduction :
    (∀ (G : Type) (_ : Group G) (n : ℕ), 2 ≤ n → (HasUniqueNProd n G ↔ HasUniqueNProd 2 G)) ↔
    (∀ (G : Type) (_ : Group G), ReducedUP G → ∀ n : ℕ, 2 ≤ n → HasUniqueNProd n G) := by
  classical
  constructor
  · intro h D inst r n hn
    exact (h D inst n hn).mpr r.maximal.up
  intro h D inst n hn
  refine ⟨down hn,fun p => ?_⟩
  by_contra b
  obtain ⟨K,j,d,B,c⟩ := critical_failure p b
  exact c.least.bad.2 (h K j (c.reduced hn) n hn B c.least.bad.1)

#print axioms critical_failure
#print axioms CriticalInput.surj
#print axioms CriticalInput.bound
#print axioms CriticalInput.blocks
#print axioms CriticalInput.reduced
#print axioms action_reduction

end Kourovka.«20.12»
