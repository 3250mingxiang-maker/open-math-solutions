/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import VariableWidth
public import StartingFibre

/-!
# Restoring unused positions as additional free shifts
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u v t : ℤ}

theorem extend_position {i : G} (ways : FreeShift p S X f l u)
    (sub : X ⊆ S) (fresh : i ∉ S) (hp : p (f i).1 = ((f i).2 : ZMod q)) :
    FreeShift p (insert i S) (insert i X) f l u := by
  have new : i ∉ X := fun h => fresh (sub h)
  constructor
  · rw [weight_insert fresh,weight_insert new,ways.cost]
    omega
  intro R hR
  by_cases included : i ∈ R
  · have part : R.erase i ⊆ X := fun j hj =>
      (mem_insert.mp (hR (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    have h := (Coverage.append (ways.all _ part) fresh hp).2
    have eq := weight_insert (notMem_erase i R) f
    rw [insert_erase included] at eq
    rw [eq,← add_assoc,← add_assoc]
    exact h
  have sub' : R ⊆ X := by
    intro j hj
    exact (mem_insert.mp (hR hj)).resolve_left (by rintro rfl; contradiction)
  exact (Coverage.append (ways.all _ sub') fresh hp).1

theorem restore_shifts (box : Strip p A E f h L) (part : S ⊆ A)
    (sub : X ⊆ S ∩ E) (limit : (S ∩ E).card ≤ X.card+n)
    (ways : FreeShift p S X f l u) :
    ∃ Y ⊆ E, FreeShift p A Y f l u ∧ E.card ≤ Y.card+n := by
  let P := fun T => ∃ W ⊆ T ∩ E, FreeShift p T W f l u ∧ (T ∩ E).card ≤ W.card+n
  suffices P A by
    unfold P at this
    rwa [inter_eq_right.mpr box.part] at this
  refine restore_ordered (f := f) P part ⟨_,sub,ways,limit⟩ ?_
  intro T _ _ data i step
  obtain ⟨W,inside,hit,ct⟩ := data
  have old := inside.trans inter_subset_left
  have fresh := step.2.1
  have hp := box.diagram _ step.1
  by_cases exterior' : i ∈ E
  · have eq : insert i T ∩ E = insert i (T ∩ E) := by
      ext j
      simp only [mem_insert,mem_inter]
      by_cases same : j = i
      · simp [same,exterior']
      simp [same]
    refine ⟨insert i W,by rw [eq]; exact insert_subset_insert i inside,
      extend_position hit old fresh hp,?_⟩
    rw [eq,card_insert_of_notMem (fun h => fresh (mem_inter.mp h).1),
      card_insert_of_notMem (fun h => fresh (old h))]
    omega
  have eq : insert i T ∩ E = T ∩ E := by
    ext j
    simp only [mem_insert,mem_inter]
    by_cases same : j = i
    · simp [same,exterior']
    simp [same]
  have zero := outside_height box i (mem_sdiff.mpr ⟨step.1,exterior'⟩)
  refine ⟨W,by rwa [eq],⟨?_,?_⟩,by rwa [eq]⟩
  · rw [weight_insert fresh,zero,add_zero,hit.cost]
  intro R hR
  exact (Coverage.append (hit.all _ hR) fresh hp).1

#print axioms extend_position
#print axioms restore_shifts

end Arxiv.«2612.03591».Threshold
