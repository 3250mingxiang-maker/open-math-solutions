import Reduction
import Power
import Completion

/-!
# Combining the odd-cover construction with the reduction

Build the prerequisite modules freshly with the Lean stage of verify.py.
The final theorem still has explicit hypotheses. In particular this file
does not prove the odd-order theorem, CFSG or the other local inputs.
-/

namespace SylowAssembly

open SylowTransfer

def OddOrderTheorem : Prop :=
  ∀ (T : Type) [Group T] [Finite T], ¬2 ∣ Nat.card T → Group.IsSolvable T

variable {G Q I ι : Type} [Group G] [Group Q]

/-- The two versions of the requirement on the auxiliary point agree
definitionally, including the orientation of the cosets. -/
theorem same_condition (f : G →* Q) : SylowPower.ClearPoint f = ClearPoint f := rfl

theorem clear_at_five [Finite I] (odd : OddOrderTheorem) (f : G →* Q)
    (e : (I → SylowPower.AltFive) ≃* f.ker) : ClearPoint f :=
  SylowPower.clear_point odd f e

def GuardPass (f : G →* Q) (D : Subgroup G → Prop) (B : Subgroup Q → Prop) :=
  ∀ (P R : Sylow 2 G) (x : G), B (shadow f P R x) →
    ∀ a : f.ker, D (hit P R (a.val * x))

def OddComm (pr : ι → ℕ) (H : Type) [Group H] : Prop :=
  Pairwise fun i j => ∀ u ∈ active (pr i) H, ∀ v ∈ active (pr j) H, Commute u v

theorem tested_at_five [Finite I] [Finite G] (odd : OddOrderTheorem) {f : G →* Q}
    (hf : Function.Surjective f) (e : (I → SylowPower.AltFive) ≃* f.ker)
    {pr : ι → ℕ} [∀ j, Fact (pr j).Prime] (hi : Function.Injective pr) (hn : ∀ j, pr j ≠ 2)
    {D : Subgroup G → Prop} {B : Subgroup Q → Prop}
    (hd : GuardPass f D B) (hc : OddComm pr Q) :
    Avoid f ∧ TestedStep pr f True D B :=
  tested_of_clear (clear_at_five odd f e)
    (SylowPower.fill_at_five hf e hi hn (SylowPower.regular_palette hi hn) hd hc)

/-- At a marked step one needs the power isomorphism, passage of the
guard, and commutation of the odd minima in the quotient. -/
def Inputs (pr : ι → ℕ) (gate : Guards) : Prop :=
  (∀ (G : Type) [Group G] [Subsingleton G] (H : Subgroup G), gate G H) ∧
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ ∧
      let f := QuotientGroup.mk' N
      FullStep pr f (gate G) (gate (G ⧸ N)) ∨
        (∃ (I : Type) (_ : Finite I) (_ : (I → SylowPower.AltFive) ≃* f.ker),
          GuardPass f (gate G) (gate (G ⧸ N)) ∧ OddComm pr (G ⧸ N))

theorem local_inputs (odd : OddOrderTheorem) {pr : ι → ℕ} {gate : Guards}
    (hi : Function.Injective pr) (hp : ∀ j, (pr j).Prime) (hn : ∀ j, pr j ≠ 2)
    (h : Inputs pr gate) : LocalInputs pr gate := by
  have : ∀ j, Fact (pr j).Prime := fun j => ⟨hp j⟩
  refine ⟨h.1,fun G _ _ _ => ?_⟩
  obtain ⟨N,hN,hne,hstep⟩ := h.2 G
  refine ⟨N,hN,hne,?_⟩
  rcases hstep with full | ⟨I,_,e,hd,hc⟩
  · exact Or.inl full
  exact Or.inr (tested_at_five odd (QuotientGroup.mk'_surjective N) e hi hn hd hc)

theorem diagonal (odd : OddOrderTheorem) {gate : Guards}
    (hn : ∀ (ι : Type) [Finite ι] (pr : ι → ℕ), Function.Injective pr →
      (∀ i, (pr i).Prime) → (∀ i, pr i ≠ 2) → Inputs pr gate) :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) :=
  diagonal_of_inputs (gate:=gate) fun ι _ pr hi hp ht => local_inputs odd hi hp ht (hn ι pr hi hp ht)

end SylowAssembly

#print axioms SylowAssembly.same_condition
#print axioms SylowAssembly.clear_at_five
#print axioms SylowAssembly.tested_at_five
#print axioms SylowAssembly.local_inputs
#print axioms SylowAssembly.diagonal
