/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import maximal_reduction
public import abelian_volume

/-!
# Kourovka 20.12. A single finite obstruction in every nontrivial action
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}

variable [DecidableEq G] {X : Type*} [MulAction G X] [DecidableEq X] {x d : X}

/-- A nontrivial action on the base point cannot have even one extreme
point in the indicated finite orbit segment. -/
theorem MinimalTuple.fixed_on_orbit (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (hd : d ∈ tupleOrbit A x) (ext : ExtremeAt G (tupleOrbit A x) d) :
    ∀ g ∈ tupleGroup A, g • x = x := by
  classical
  let f : Fin n → G → G := fun _ y => y
  have eq : readSets A f = A := by funext i; simp [readSets,f]
  rw [← eq] at hd ext
  obtain ⟨u,hu,eu⟩ := mem_read_orbit.mp hd
  have c := h.extreme_collapse ((h.bad.keeps_hom (MonoidHom.id G)).paths x) ext hu eu
  let a : Fin n → G := fun _ => 1
  have z (j : ℕ) (hj : j ≤ n) : stateAt f x a j = x := by
    induction hj using Nat.decreasingInduction with
    | self => rw [state_end]
    | of_succ l lt ih =>
      let i : Fin n := ⟨l,lt⟩
      rw [← state_step f x a i,ih,show f i (a i) = 1 from rfl,one_smul]
  have inc : tupleGroup A ≤ MulAction.stabilizer G x := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    let b (j : Fin n) := if j = i then y else (1:G)
    have mb (j) : b j ∈ A j := by
      by_cases e : j = i
      · simpa [b,e] using hi
      simpa [b,e] using one j
    have both (k : ℕ) (hk : k ≤ n) : stateAt f x b k = x :=
      (c b mb k hk).trans ((c a one k hk).symm.trans (z k hk))
    have e := state_step f x b i
    rw [both _ i.isLt,both _ i.isLt.le,show f i (b i) = y by simp [f,b]] at e
    exact e
  exact fun _ hg => inc hg

/-- The set of products is a uniform obstruction to every action
which moves the base point, provided the normalized letters generate. -/
theorem MinimalTuple.no_extreme (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (gen : tupleGroup A = ⊤) (moves : ∃ g : G, g • x ≠ x) :
    ∀ d ∈ tupleOrbit A x, ∃ u : G, u • d ∈ tupleOrbit A x ∧
      u⁻¹ • d ∈ tupleOrbit A x ∧ u • d ≠ d := by
  intro y hy
  by_contra! no
  obtain ⟨g,mg⟩ := moves
  exact mg (h.fixed_on_orbit one hy no g (by rw [gen]; exact Subgroup.mem_top _))

omit [DecidableEq X] in
theorem MinimalTuple.trivial_action (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (gen : tupleGroup A = ⊤) (ord : DiffuseAction G X) (g : G) (x : X) : g • x = x := by
  classical
  have ne : (tupleOrbit A x).Nonempty :=
    ⟨_,mem_tupleOrbit.mpr ⟨fun _ => 1,one,rfl⟩⟩
  obtain ⟨y,hy,e⟩ := ord _ ne
  exact h.fixed_on_orbit one hy e g (by rw [gen]; exact Subgroup.mem_top _)

/-- A failure forces a finitely generated subquotient with a size bound
on its abelianization in terms of the original witness. -/
theorem quantitative_failure (hn : 2 ≤ n) (h2 : HasUniqueNProd 2 G) (bad : ¬ HasUniqueNProd n G) :
    ∃ A : Fin n → Finset G, LeastCost A ∧ (∀ i, 1 ∈ A i) ∧
    ∃ N : Subgroup (tupleGroup A), ∃ _ : N.Normal,
      let K := tupleGroup A ⧸ N
      Group.FG K ∧ NoProperUP K ∧ ¬ HasUniqueNProd n K ∧
        (∀ _ : DecidableEq K, ¬ LeftFoelner K) ∧ ¬ WeakDiffuse K ∧
        Finite (Group.Abelianization K) ∧
        Nat.card (Group.Abelianization K) ^ 2 * ∏ i, #(A i) ≤ (2*n)^excess A := by
  classical
  obtain ⟨A,m,one⟩ := normalized_failure bad
  let _ := tupleGroup_fg A
  let _ := m.bad.support_nontrivial
  obtain ⟨N,hN⟩ := maximal_up_kernel (h2.subgroup (tupleGroup A))
  let _ := hN.1.1
  let K := tupleGroup A ⧸ N
  have q : NoProperUP K := maximal_quotient hN
  have fail : ¬ HasUniqueNProd n K := m.minimal.quotient_failure one N hN.1.2.1
  refine ⟨A,m,one,N,inferInstance,inferInstance,q,fail,fun _ e => fail ((foelner_iff e hn).mpr q.up),
    fun e => fail (diffuse_all e n),?_⟩
  apply m.minimal.abelian_image one (Group.Abelianization.of.comp (QuotientGroup.mk' N))
  exact (Group.Abelianization.surjective_of _).comp (QuotientGroup.mk'_surjective N)

#print axioms MinimalTuple.fixed_on_orbit
#print axioms MinimalTuple.no_extreme
#print axioms MinimalTuple.trivial_action
#print axioms quantitative_failure

end Kourovka.«20.12»
