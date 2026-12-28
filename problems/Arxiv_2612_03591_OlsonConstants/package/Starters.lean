/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BlockCover

/-!
# Averaging over the first term gives two triples in a dense level
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G}
  {f : G → G × ℤ} {z : G × ℤ} {q : ℕ} {p : G →+ ZMod q} {w : ℤ}

theorem small_fibre {X : Type} [DecidableEq X] (U : Finset X) (g : X → X)
    (hne : U.Nonempty) : ∃ a ∈ U, (U.filter fun y => g y = a).card ≤ 1 := by
  let V := U.filter (fun y => g y ∈ U)
  have eq := card_eq_sum_card_fiberwise (s := V) (t := U)
    (f := g) (fun _ h => (mem_filter.mp h).2)
  by_contra! h
  have more : U.card < V.card := by
    rw [eq]
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_lt_sum_of_nonempty hne (fun a ha => show 1 < (V.filter fun y => g y = a).card by
        have he : V.filter (fun y => g y = a) = U.filter (fun y => g y = a) := by
          ext y
          simp only [V,mem_filter]
          exact ⟨fun ⟨⟨h,_⟩,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨⟨h,e.symm ▸ ha⟩,e⟩⟩
        rw [he]
        exact h a ha))
  exact more.not_ge (card_le_card (filter_subset _ _))

theorem starter (hne : D.Nonempty) (z : G × ℤ) :
    ∃ i ∈ D, (diagonal (D.erase i) f (z-f i)).card ≤ 1 := by
  obtain ⟨a,ha,cap⟩ := small_fibre (D.image f) (fun y => z-(y+y)) (hne.image _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  refine ⟨i,hi,(card_le_card ?_).trans cap⟩
  intro y hy
  obtain ⟨hm,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨image_subset_image (erase_subset _ _) hm,by rw [he,sub_sub_cancel]⟩

theorem triple_cover [Fintype G] (onto : Function.Surjective p)
    (hp : Compatible p D f) (inj : Set.InjOn f D) (row : ∀ i ∈ D, (f i).2 = w)
    (enough : Nat.card p.ker+6 ≤ 2*D.card) :
    Covers p D f (3*w) (3*w) := by
  intro j lo hi x hx
  let z : G × ℤ := (x,j)
  obtain ⟨i,hi',diag⟩ := starter (f := f) (D := D) (card_pos.mp (by omega)) z
  have ep : Compatible p (D.erase i) f := fun k hk => hp k (mem_of_mem_erase hk)
  have hz : p (z-f i).1 = ((z-f i).2 : ZMod q) := by
    change p (x-(f i).1) = ((j-(f i).2 : ℤ) : ZMod q)
    rw [map_sub,hx,hp i hi',Int.cast_sub]
  have size := reflected_capacity (w := 1) (a := w) (b := w) onto ep
    (fun k hk => by rw [row _ (mem_of_mem_erase hk)]; exact ⟨le_rfl,le_rfl⟩)
    (z-f i) hz (by
      change w-w+1+|(j-(f i).2)-(w+w)| ≤ (1 : ℕ)
      rw [row i hi',show j-w-(w+w) = 0 by omega,abs_zero]
      omega)
  have ei : Set.InjOn f (D.erase i) :=
    fun _ h _ h' => inj (mem_of_mem_erase h) (mem_of_mem_erase h')
  have pair : 2 ≤ (reps (D.erase i) f (z-f i)).card :=
    pair_lemma ei (by rw [card_erase_of_mem hi']; omega)
  change 2 ≤ (reps D f z).card
  rw [← insert_erase hi',reps_insert (notMem_erase _ _)]
  exact pair.trans (Nat.le_add_left _ _)

#print axioms small_fibre
#print axioms starter
#print axioms triple_cover

end Arxiv.«2612.03591».Threshold
