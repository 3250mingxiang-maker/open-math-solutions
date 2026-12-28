/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Mask

/-!
# Completeness of the two-mask search

Keep the elements of a hypothetical free set as indices. Their weights
are the preferred representatives. There is a uniquely represented sum
at every prefix, even when the representative changes a sign.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Finset Support Growth

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {f : List ℕ} (h : Labels f G) {A P : Finset G}

theorem positions {rs : List Row} {w : G → G}
    (inj : Set.InjOn (h.code ∘ w) (A : Set G))
    (keys : ∀ x ∈ A \ P, h.code (w x) ∈ rs.map Row.tag) :
    (A \ P).card ≤ rs.length := by
  have sub : (A \ P).image (h.code ∘ w) ⊆ (rs.map Row.tag).toFinset := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact List.mem_toFinset.mpr (keys x hx)
  have hi : Set.InjOn (h.code ∘ w) ((A \ P : Finset G) : Set G) :=
    fun _ hx _ hy => inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have hl := card_le_card sub
  rw [card_image_of_injOn hi] at hl
  simpa using hl.trans (List.toFinset_card_le _)

theorem follow {w : G → G} {rows : List Row} (ok : valid f rows = true)
    (inj : Set.InjOn (h.code ∘ w) (A : Set G))
    (one : ∀ B ⊆ A, ∃ x : G, (reps B w x).card = 1)
    {rs : List Row} {a u : ℕ} (inside : ∀ r ∈ rs, r ∈ rows)
    (sub : P ⊆ A) (state : Accounts h w P a u)
    (keys : ∀ x ∈ A \ P, h.code (w x) ∈ rs.map Row.tag) :
    excludes rs (A \ P).card a u = false := by
  have nonzero {B : Finset G} {s v : ℕ} (sb : B ⊆ A) (ac : Accounts h w B s v) :
      v ≠ 0 := by
    obtain ⟨x,hx⟩ := one B sb
    intro he
    have := (ac x).2.mpr hx
    simp [he] at this
  induction rs generalizing P a u with
  | nil =>
    have ht := positions h inj keys
    rw [List.length_nil] at ht
    simp [excludes,nonzero sub state,show (A \ P).card = 0 by omega]
  | cons r rs ih =>
    have ht := positions h inj keys
    rw [List.length_cons] at ht
    have tail (t : Row) (hm : t ∈ rs) : t ∈ rows :=
      inside t (List.mem_cons_of_mem _ hm)
    have nz := nonzero sub state
    rw [excludes,ite_eq_right (by simp [nz,not_lt.mpr ht])]
    split
    · rfl
    by_cases hit : ∃ i ∈ A \ P, r.tag = h.code (w i)
    · obtain ⟨i,hi,he⟩ := hit
      obtain ⟨ha,hp⟩ := mem_sdiff.mp hi
      have next := account_step h ok (inside r (by simp)) he hp state
      have avail : ∀ t ∈ A \ insert i P, h.code (w t) ∈ rs.map Row.tag := by
        intro t hmem
        simp only [mem_sdiff,mem_insert,not_or] at hmem
        have inp := keys t (mem_sdiff.mpr ⟨hmem.1,hmem.2.2⟩)
        rw [List.map_cons,List.mem_cons] at inp
        exact inp.resolve_left (fun eq => hmem.2.1 (inj hmem.1 ha (eq.trans he)))
      have hnew := ih tail (insert_subset ha sub) next avail
      rw [card_sdiff_of_subset (insert_subset ha sub),card_insert_of_notMem hp,
        show A.card-(P.card+1)=(A \ P).card-1 by rw [card_sdiff_of_subset sub];omega] at hnew
      exact Bool.and_eq_false_iff.mpr (Or.inr hnew)
    · have avail : ∀ t ∈ A \ P, h.code (w t) ∈ rs.map Row.tag := by
        intro t ht
        have inp := keys t ht
        rw [List.map_cons,List.mem_cons] at inp
        exact inp.resolve_left (fun eq => hit ⟨t,ht,eq.symm⟩)
      exact Bool.and_eq_false_iff.mpr (Or.inl (ih tail sub state avail))

def representative (x : G) : G :=
  if h.code (-x) < h.code x then -x else x

theorem rep_inj (hf : IsZeroSumFree A) :
    Set.InjOn (h.code ∘ representative h) (A : Set G) := by
  intro x hx y hy he
  have a : representative h x = representative h y := h.injective he
  by_cases eq : x = -y
  · have hn : -y ∈ A := eq ▸ hx
    exact eq.trans (pair_involution hf hy hn).symm
  unfold representative at a
  split at a <;> split at a <;> simp_all [neg_eq_iff_eq_neg]

theorem rep_unique (hf : IsZeroSumFree A) (B : Finset G) (hb : B ⊆ A) :
    ∃ z : G, (reps B (representative h) z).card = 1 := by
  let R := B.filter (fun x => h.code (-x) < h.code x)
  apply (some_signing_iff B (representative h)).mp
  refine ⟨R,filter_subset _ _,fun C hc hn => ?_⟩
  have eq : ∑ x ∈ C, signed R (representative h) x = ∑ x ∈ C, x := by
    apply sum_congr rfl
    intro x hx
    simp only [signed,R,mem_filter,hc hx,true_and,representative]
    split <;> simp
  rw [eq]
  exact hf C (hc.trans hb) hn

omit [DecidableEq G] in
theorem rep_keys (hf : IsZeroSumFree A) {rs : List Row} (ok : valid f rs = true)
    (x : G) (hx : x ∈ A) : h.code (representative h x) ∈ rs.map Row.tag := by
  apply valid_keys ok (h.finite _)
  · have ne : x ≠ 0 := fun e => not_isZeroSumFree_of_zero_mem (e ▸ hx) hf
    rw [← h.zero,ne_eq,h.injective.eq_iff]
    unfold representative
    split <;> simp [ne]
  · have sub (y : G) : subIndex f 0 (h.code y) = h.code (-y) := by
      simpa only [zero_sub,h.zero] using (h.sub 0 y).symm
    rw [sub]
    unfold representative
    split
    · rw [neg_neg]
      omega
    · omega

include h in
theorem mask_exclusion {rows : List Row} (ok : valid f rows = true) {k : ℕ}
    (proof : excludes rows k 1 1 = true) (size : A.card = k) : ¬IsZeroSumFree A := by
  intro hf
  have bad := follow h ok (rep_inj h hf) (rep_unique h hf) (rs := rows) (fun _ hx => hx)
    (empty_subset A) (account_empty h (representative h))
    (fun x hx => rep_keys h hf ok x (mem_sdiff.mp hx).1)
  rw [sdiff_empty,size,proof] at bad
  contradiction

theorem verified (h : Labels f G) {k : ℕ} (proof : passes f k = true)
    (A : Finset G) (size : A.card = k) : ¬IsZeroSumFree A := by
  obtain ⟨ok,done⟩ := Bool.and_eq_true_iff.mp proof
  exact mask_exclusion h ok done size

#print axioms positions
#print axioms follow
#print axioms rep_inj
#print axioms rep_unique
#print axioms rep_keys
#print axioms mask_exclusion
#print axioms verified

end Arxiv.«2612.03591».Exhaust
