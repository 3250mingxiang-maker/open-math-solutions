/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Orbit3x5x5
public import Orbit3x25
public import SmallOrder

/-!
# The stricter noncyclic bound at the second exceptional order
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds Batch

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target75 (order : Fintype.card G = 75) : TargetExcluded G := by
  classical
  obtain ⟨f,h,ord,pf,⟨lab⟩⟩ := label_group G
  have mem : f ∈ types 75 := by
    rw [← order,← h]
    exact get_decomposition pf ord (by have := divisor_count pf; omega)
      (fun a ha => (pf a ha).two_le)
  rw [show types 75 = [[3,5,5],[3,25]] by decide +kernel] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  intro A size free
  unfold target at size
  rw [order,show candidate 75 = 12 by decide +kernel] at size
  rcases mem with rfl | rfl
  · obtain ⟨B,sub,eq⟩ := exists_subset_card_eq (show 12 ≤ A.card by split at size <;> omega)
    exact transferred3x5x5 G h lab B eq (fun S t => free S (t.trans sub))
  · have cy : IsAddCyclic G := by
      obtain ⟨l⟩ := change_groups (g := [75])
        (p := 0x4a31181749302f1648472e1514462d2c1345442b1211432a29104241280f0e4027260d3f3e250c0b3d24230a3c3b2209083a21200739381f0605371e1d0436351c0302341b1a0133321900) lab (by decide +kernel)
      exact single_label l
    rw [ite_eq_right (fun q => q.2 cy)] at size
    exact transferred3x25 G h lab A size free

#print axioms target75

end Arxiv.«2612.03591».Exhaust.Orbit
