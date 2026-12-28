/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import shift_layers
public import cyclic_layer

/-!
# Kourovka 20.12. Finite signed shifts in all nilpotent subgroups
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}


open scoped commutatorElement

theorem shifts_central_length (H : Subgroup G)
    (triv : H.lowerCentralSeries (n+1) = ⊥) : SupportsShifts H := by
  induction n generalizing H with
  | zero =>
    have ab : AbelianInside H := by
      intro a ha b hb
      have m : ⁅a,b⁆ ∈ H.lowerCentralSeries 1 :=
        Subgroup.commutator_mem_commutator ha hb
      rw [triv,Subgroup.mem_bot] at m
      exact commutatorElement_eq_one_iff_mul_comm.mp m
    exact ab.shifts
  | succ n ih =>
    apply shifts_of_cover
    intro d hd
    refine ⟨cyclicLayer hd,cyclicLayer_sub hd,fun _ hw => cyclicLayer_conj hd hw,ih _ ?_⟩
    exact eq_bot_iff.mpr ((cyclicLayer_series hd n).trans (le_of_eq triv))

theorem nilpotent_shifts (H : Subgroup G) [nil : Group.IsNilpotent H] :
    SupportsShifts H := by
  obtain ⟨n,hn⟩ := H.isNilpotent_iff_lowerCentralSeries.mp nil
  apply shifts_central_length (n := n)
  exact eq_bot_iff.mpr ((H.lowerCentralSeries_antitone (Nat.le_succ n)).trans (le_of_eq hn))

theorem local_nilpotent_shifts
    (localNil : ∀ D : Finset G, (∀ d ∈ D, d ∈ H) →
      ∃ J : Subgroup G, J ≤ H ∧ (∀ d ∈ D, d ∈ J) ∧ Group.IsNilpotent J) :
    SupportsShifts H := by
  intro D sub
  obtain ⟨J,le,m,nil⟩ := localNil D sub
  obtain ⟨Z,nz,sz,move⟩ := nilpotent_shifts J D m
  exact ⟨Z,nz,fun z hz => le (sz z hz),move⟩

#print axioms shifts_central_length
#print axioms nilpotent_shifts
#print axioms local_nilpotent_shifts


end Kourovka.«20.12»
