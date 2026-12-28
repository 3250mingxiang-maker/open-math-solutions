/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Autocorrelation
public import Distances

/-!
# A kernel difference that nearly doubles small sets of attainable sums
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {q : ℕ} {p : G →+ ZMod q} {X : Finset G} {h : ℕ}

theorem good_shift (hk : h = Nat.card p.ker) (pos : 0 < X.card) (lt : X.card < h) :
    ∃ k : G, p k = 0 ∧ k ≠ 0 ∧ h*(X ∩ shift X k).card ≤ X.card*X.card := by
  let K := univ.filter fun x : G => p x = 0
  have size : K.card = h := by
    rw [hk,Nat.card_eq_fintype_card]
    change (univ.filter fun x : G => p x = 0).card = _
    rw [← Fintype.card_subtype]
    rfl
  have tot : (∑ g : G, Moment.overlap X g) = X.card*X.card := by
    simpa using Moment.count_differences X (fun _ => (1 : ℕ))
  have low : ∃ k ∈ K, h*Moment.overlap X k ≤ X.card*X.card := by
    by_contra! large
    have hn : K.Nonempty := card_pos.mp (by omega)
    have bad := sum_lt_sum_of_nonempty hn large
    rw [sum_const,smul_eq_mul,size,← mul_sum] at bad
    exact bad.not_ge (Nat.mul_le_mul_left h ((sum_le_sum_of_subset (subset_univ K)).trans tot.le))
  obtain ⟨k,ha,small⟩ := low
  refine ⟨k,(mem_filter.mp ha).2,?_,small⟩
  rintro rfl
  have he : shift X 0 = X := by ext; simp [mem_shift]
  rw [Moment.overlap,he,inter_self] at small
  exact (Nat.mul_lt_mul_of_pos_right lt pos).not_ge small

omit [Fintype G] in
theorem omitted_after_choice {k : G} (lt : X.card < h)
    (small : h*(X ∩ shift X k).card ≤ X.card*X.card)
    (le : (X ∪ shift X k).card ≤ h) :
    h*(h-(X ∪ shift X k).card) ≤ (h-X.card)*(h-X.card) := by
  have hc := card_inter_add_card_union X (shift X k)
  rw [shift_card] at hc
  have add : h-X.card+X.card = h := by omega
  have add' : h-(X ∪ shift X k).card+(X ∪ shift X k).card = h := by omega
  nlinarith [congrArg (fun x => h*x) hc,congrArg (fun x => x*x) add,
    congrArg (fun x => h*x) add',congrArg (fun x => X.card*x) add]

theorem row_difference {k : G} {D : Finset G} {f : G → G × ℤ} {w : ℤ}
    (hk : p k = 0) (nonzero : k ≠ 0) (hp : Compatible p D f)
    (inj : Set.InjOn (fun i => (f i).1) D)
    (row : ∀ i ∈ D, (f i).2 = w) (big : Nat.card p.ker < 2*D.card) :
    ∃ i ∈ D, ∃ j ∈ D, j ≠ i ∧ (f j).1 = k+(f i).1 := by
  let U := D.image (fun i => (f i).1)
  have hu : U.card = D.card := card_image_of_injOn inj
  have hit (x : G) (hx : x ∈ U) : p x = (w : ZMod q) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [hp i hi,row i hi]
  have cap : (U ∪ shift U k).card ≤ Nat.card p.ker := by
    rw [Nat.card_eq_fintype_card]
    refine (card_le_card ?_).trans (fibre_le_kernel p univ (w : ZMod q))
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with h|h
    · exact hit x h
    have := hit _ (mem_shift.mp h)
    rwa [map_sub,hk,sub_zero] at this
  have hc := card_inter_add_card_union U (shift U k)
  rw [shift_card] at hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U ∩ shift U k).card by omega)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h₁
  obtain ⟨a,ha,he⟩ := mem_image.mp h₂
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  refine ⟨i,hi,j,hj,?_,he.symm⟩
  rintro rfl
  exact nonzero (add_right_cancel (he.trans (zero_add _).symm))

#print axioms good_shift
#print axioms omitted_after_choice
#print axioms row_difference

end Arxiv.«2612.03591».Threshold
