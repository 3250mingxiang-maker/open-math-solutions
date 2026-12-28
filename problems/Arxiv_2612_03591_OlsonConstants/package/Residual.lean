/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Cover
public import SmallParity

/-!
# Cancelling repeated binary coordinates

In binary rank three one can choose signs so that the sum after
any character twist is at most three. Pair off repeated coordinates
before dealing with the remaining sign choices.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Parity

open Finset

variable {K G : Type*} [Field K] [DecidableEq K]

abbrev V3 := V (Fin 3)

def countNeg (A : Finset (V3 × G)) (z : V3 × G → K) (t : Finset (Fin 3)) : ℕ :=
  (A.filter fun x => z x * chi K t x.1 = -1).card

private theorem many_distinct (A : Finset (V3 × G)) (h2 : (2 : K) ≠ 0)
    (hinj : Set.InjOn Prod.fst (↑A : Set (V3 × G))) (h : 5 ≤ A.card)
    (t : Finset (Fin 3)) : A.card ≤ 2 * countNeg A (fun _ => (-1 : K)) t + 3 := by
  classical
  have ht := charge_bound (∅ : Finset V3) h2 ∅ t (by simp) (by simp [factor])
  have hv : Fintype.card V3 = 8 := by simp [V3,V,ZMod.card]
  rw [hv,card_empty] at ht
  let p := fun x : V3 × G => (-1 : K) * chi K t x.1 = -1
  have hsub : (A.filter fun x => ¬ p x).card ≤ (charged K ∅ ∅ t).card := by
    refine card_le_card_of_injOn Prod.fst ?_ (hinj.mono (filter_subset _ _))
    intro x hx
    have hm := (mem_filter.mp hx).2
    have hc : chi K t x.1 = -1 :=
      (sq_eq_one_iff.mp (chi_sq t x.1)).resolve_left (fun he => hm (by simp [p,he]))
    simp [charged,flip,hc,show chi K (∅ : Finset (Fin 3)) x.1 = 1 by simp [chi]]
  have hsum := card_filter_add_card_filter_not (s := A) p
  change A.card ≤ 2 * (A.filter p).card + 3
  omega


private theorem avoid_four (A : Finset (V3 × G)) (h : A.card = 4) :
    ∃ z : V3 × G → K, ∀ t : Finset (Fin 3), 0 < countNeg A z t := by
  classical
  let allowed := (univ : Finset (Finset (Fin 3))).image
    (fun t => A.filter fun x => chi K t x.1 = -1)
  have hsize : allowed.card ≤ 8 := by
    exact card_image_le.trans (by simp)
  have hn : ¬ A.powerset ⊆ allowed := by
    intro hs
    have hm := (card_le_card hs).trans hsize
    simp [h] at hm
  obtain ⟨D,hD,hd⟩ := not_subset.mp hn
  let z (x : V3 × G) : K := if x ∈ D then -1 else 1
  refine ⟨z,fun t => ?_⟩
  by_contra! hzero
  have hz (x) (hx : x ∈ A) : z x * chi K t x.1 ≠ -1 := by
    intro he
    have hn : 0 < countNeg A z t := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    omega
  apply hd
  refine mem_image.mpr ⟨t,mem_univ _,?_⟩
  ext x
  rw [mem_filter]
  by_cases hxd : x ∈ D
  · have hx := mem_powerset.mp hD hxd
    exact iff_of_true ⟨hx,(sq_eq_one_iff.mp (chi_sq t x.1)).resolve_left
      (fun he => hz _ hx (by simp [z,hxd,he]))⟩ hxd
  · exact iff_of_false (fun ⟨hx,he⟩ => hz _ hx (by simp [z,hxd,he])) hxd


private theorem lift_pair
    (A : Finset (V3 × G)) {a b : V3 × G} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (he : a.1 = b.1)
    [DecidableEq G]
    (z : V3 × G → K)
    (hz : ∀ t, ((A.erase a).erase b).card ≤ 2 * countNeg ((A.erase a).erase b) z t + 3) :
    ∃ z' : V3 × G → K, ∀ t, A.card ≤ 2 * countNeg A z' t + 3 := by
  let z' := fun x => if x = a then (1 : K) else if x = b then -1 else z x
  let B := (A.erase a).erase b
  have hb' : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have hsize : A.card = B.card + 2 := by
    have h₁ : B.card + 1 = (A.erase a).card := card_erase_add_one hb'
    have h₂ := card_erase_add_one ha
    omega
  refine ⟨z',fun t => ?_⟩
  let p := fun x => z' x * chi K t x.1 = -1
  have hfilter : B.filter p = B.filter (fun x => z x * chi K t x.1 = -1) := by
    refine filter_congr fun x hx => ?_
    obtain ⟨hxb,ha'⟩ := mem_erase.mp hx
    have hxa := (mem_erase.mp ha').1
    simp [p,z',hxa,hxb]
  have hneg : (B.filter p).card = countNeg B z t := by rw [hfilter]; rfl
  have hlarge : (B.filter p).card+1 ≤ (A.filter p).card := by
    have pick : ∃ x ∈ A, x ∉ B ∧ p x := by
      rcases sq_eq_one_iff.mp (chi_sq (K := K) t b.1) with hu | hu
      · exact ⟨b,hb,by simp [B],by simp [p,z',hab.symm,hu]⟩
      · exact ⟨a,ha,by simp [B],by simp [p,z',he,hu]⟩
    obtain ⟨x,hx,hxb,hp⟩ := pick
    rw [← card_insert_of_notMem (show x ∉ B.filter p from fun h => hxb (mem_filter.mp h).1)]
    exact card_le_card (insert_subset (mem_filter.mpr ⟨hx,hp⟩)
      (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _))))
  have bound : B.card ≤ 2 * countNeg B z t + 3 := hz t
  change A.card ≤ 2 * (A.filter p).card + 3
  omega


theorem rank_three_signs (h2 : (2 : K) ≠ 0) (A : Finset (V3 × G)) :
    ∃ z : V3 × G → K, ∀ t, A.card ≤ 2 * countNeg A z t + 3 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hi : Set.InjOn Prod.fst (↑A : Set (V3 × G))
    · rcases lt_trichotomy A.card 4 with hs | he | hl
      · exact ⟨fun _ => 1,fun t => by omega⟩
      · obtain ⟨z,hz⟩ := avoid_four (K := K) A he
        exact ⟨z,fun t => by have := hz t; omega⟩
      · exact ⟨fun _ => -1,many_distinct A h2 hi hl⟩
    · unfold Set.InjOn at hi
      push Not at hi
      obtain ⟨a,ha,b,hb,he,hab⟩ := hi
      have hlt : (A.erase a).erase b ⊂ A := (erase_subset _ _).trans_ssubset (erase_ssubset ha)
      obtain ⟨z,hz⟩ := ih _ hlt
      exact lift_pair A ha hb hab he z hz

#print axioms many_distinct
#print axioms avoid_four
#print axioms lift_pair
#print axioms rank_three_signs

end Arxiv.«2612.03591».Parity
