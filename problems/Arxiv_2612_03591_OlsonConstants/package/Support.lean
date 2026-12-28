/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial

/-!
Support lemmas used in the exhaustive search and in the large-order argument.
The weights can be indexed by any finite set of positions, even with equal values.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Support

open Finset
open scoped Pointwise symmDiff

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]

/-- The unique-zero instance of the Scherk inequality. -/
theorem zero_sumset_card (X Y : Finset G) (hx : 0 ∈ X) (hy : 0 ∈ Y)
    (hu : ∀ x ∈ X, ∀ y ∈ Y, x+y = 0 → y = 0) :
    X.card + Y.card ≤ (X+Y).card + 1 := by
  induction Y using Finset.strongInductionOn generalizing X with
  | _ Y ih =>
    by_cases ht : ∀ y ∈ Y, y = 0
    · have hy' : Y ⊆ {0} := fun y h => mem_singleton.mpr (ht y h)
      have hx' : X ⊆ X+Y := fun x h => mem_add.mpr ⟨x,h,0,hy,add_zero x⟩
      exact Nat.add_le_add (card_le_card hx') ((card_le_card hy').trans (by simp))
    push Not at ht
    obtain ⟨a,ha,hne⟩ := ht
    have hmiss : ∃ x ∈ X, x+a ∉ X := by
      by_contra! h
      have hsub : X.image (· + a) ⊆ X := by
        rintro _ h'
        obtain ⟨x,hx',rfl⟩ := mem_image.mp h'
        exact h x hx'
      have he : X.image (· + a) = X :=
        eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ (add_left_injective a)])
      have hz : 0 ∈ X.image (· + a) := he.symm ▸ hx
      obtain ⟨x,hx',heq⟩ := mem_image.mp hz
      exact hne (hu x hx' a ha heq)
    obtain ⟨x,hx',hnot⟩ := hmiss
    let Z := Y.filter fun y => x+y ∈ X
    let T := Y.image (x + ·)
    let W := X ∪ T
    have hZ : Z ⊂ Y := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact hnot (mem_filter.mp (h ha)).2
    have h0 : 0 ∈ Z := mem_filter.mpr ⟨hy,by simpa⟩
    have huniq : ∀ w ∈ W, ∀ z ∈ Z, w+z = 0 → z = 0 := by
      intro w hw z hz hs
      obtain ⟨hzY,hxz⟩ := mem_filter.mp hz
      rcases mem_union.mp hw with hX | hT
      · exact hu w hX z hzY hs
      · obtain ⟨y,hy',rfl⟩ := mem_image.mp hT
        have hz0 := hu _ hxz y hy' (by rwa [add_right_comm])
        subst y
        rw [add_zero] at hs
        exact hu x hx' z hzY hs
    have hsmall : W + Z ⊆ X + Y := by
      intro v hv
      obtain ⟨w,hw,z,hz,rfl⟩ := mem_add.mp hv
      obtain ⟨hzY,hxz⟩ := mem_filter.mp hz
      rcases mem_union.mp hw with hX | hT
      · exact mem_add.mpr ⟨_,hX,_,hzY,rfl⟩
      · obtain ⟨y,hy',rfl⟩ := mem_image.mp hT
        exact mem_add.mpr ⟨_,hxz,_,hy',add_right_comm _ _ _⟩
    have hcard : W.card + Z.card = X.card + Y.card := by
      have he : X ∩ T = Z.image (x + ·) := by
        ext v
        constructor
        · intro hv
          obtain ⟨hvX,hvT⟩ := mem_inter.mp hv
          obtain ⟨y,hy',rfl⟩ := mem_image.mp hvT
          exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hy',hvX⟩,rfl⟩
        · intro hv
          obtain ⟨y,hy',rfl⟩ := mem_image.mp hv
          obtain ⟨hyY,hxy⟩ := mem_filter.mp hy'
          exact mem_inter.mpr ⟨hxy,mem_image.mpr ⟨_,hyY,rfl⟩⟩
      have h := card_union_add_card_inter X T
      rw [he, card_image_of_injective _ (add_right_injective x)] at h
      have hc : T.card = Y.card := card_image_of_injective _ (add_right_injective x)
      rw [hc] at h
      exact h
    have hrec := ih Z hZ W (mem_union_left _ hx) h0 huniq
    rw [← hcard]
    exact hrec.trans (Nat.add_le_add_right (card_le_card hsmall) _)

/-- Indexed subset sums, including zero. -/
def sums (B : Finset ι) (w : ι → G) : Finset G :=
  B.powerset.image fun S => ∑ i ∈ S, w i

omit [DecidableEq ι] in
theorem mem_sums {B : Finset ι} {w : ι → G} {x : G} :
    x ∈ sums B w ↔ ∃ S ⊆ B, ∑ i ∈ S, w i = x := by
  simp [sums]

omit [DecidableEq ι] in
theorem zero_mem_sums (B : Finset ι) (w : ι → G) : 0 ∈ sums B w :=
  mem_sums.mpr ⟨∅, empty_subset _,sum_empty⟩

/-- The prefix and complement both consume their entire nonempty support budget. -/
theorem prefix_card {A : Finset G} (ha : IsZeroSumFree A) {B : Finset G} (hb : B ⊆ A) :
    (sums B id).card + (sums (A \ B) id).card ≤ (sums A id).card + 1 := by
  let C := A \ B
  have hh {S T : Finset G} (hs : S ⊆ B) (ht : T ⊆ C) :
      S ∪ T ⊆ A ∧ Disjoint S T := by
    constructor
    · exact union_subset (hs.trans hb) (ht.trans sdiff_subset)
    · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ht hj)).2 (hs hi)
  have hsub : sums B id + sums C id ⊆ sums A id := by
    intro _ h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
    obtain ⟨T,ht,rfl⟩ := mem_sums.mp hy
    exact mem_sums.mpr ⟨S ∪ T,(hh hs ht).1,sum_union (hh hs ht).2⟩
  refine le_trans (zero_sumset_card _ _ (zero_mem_sums B id) (zero_mem_sums C id) ?_)
    (Nat.add_le_add_right (card_le_card hsub) _)
  intro x hx y hy hxy
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
  obtain ⟨T,ht,rfl⟩ := mem_sums.mp hy
  by_cases he : T = ∅
  · simp [he]
  have hn : (S ∪ T).Nonempty := (nonempty_iff_ne_empty.mpr he).mono subset_union_right
  exact (ha _ (hh hs ht).1 hn (by rw [sum_union (hh hs ht).2]; exact hxy)).elim

/-- Negate the terms in a set R of indices. -/
def signed (R : Finset ι) (w : ι → G) (i : ι) : G := if i ∈ R then -w i else w i

omit [DecidableEq G] in
theorem signed_sum (R S : Finset ι) (w : ι → G) :
    ∑ i ∈ S, signed R w i = (∑ i ∈ S ∆ R, w i) - ∑ i ∈ R, w i := by
  have hi : (∑ i ∈ S ∩ R, signed R w i) = -(∑ i ∈ S ∩ R, w i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i h => ite_eq_left (mem_inter.mp h).2
  have hd : (∑ i ∈ S \ R, signed R w i) = ∑ i ∈ S \ R, w i :=
    sum_congr rfl fun i h => ite_eq_right (mem_sdiff.mp h).2
  have hdis : Disjoint (S \ R) (R \ S) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [← sum_inter_add_sum_sdiff S R (signed R w), hi, hd, Finset.symmDiff_def,
    sum_union hdis, ← sum_inter_add_sum_sdiff R S w, inter_comm R S]
  abel

theorem signed_card {A R : Finset ι} (hr : R ⊆ A) (w : ι → G) :
    (sums A (signed R w)).card = (sums A w).card := by
  let f : G → G := fun x => x - ∑ i ∈ R, w i
  have he : sums A (signed R w) = (sums A w).image f := by
    ext v
    constructor
    · intro hv
      obtain ⟨S,hs,rfl⟩ := mem_sums.mp hv
      have hd : S ∆ R ⊆ A := symmDiff_subset_union.trans (union_subset hs hr)
      exact mem_image.mpr ⟨_,mem_sums.mpr ⟨_,hd,rfl⟩,(signed_sum R S w).symm⟩
    · intro hv
      obtain ⟨_,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
      have hd : S ∆ R ⊆ A := symmDiff_subset_union.trans (union_subset hs hr)
      refine mem_sums.mpr ⟨_,hd,?_⟩
      rw [signed_sum, symmDiff_symmDiff_cancel_right]
  rw [he, card_image_of_injective _ (show Function.Injective f from fun _ _ h => sub_left_inj.mp h)]

omit [DecidableEq G] in
/-- Unique representation is exactly the condition for the chosen signing to be free. -/
theorem signing_iff {A R : Finset ι} (hr : R ⊆ A) (w : ι → G) :
    (∀ S ⊆ A, S.Nonempty → ∑ i ∈ S, signed R w i ≠ 0) ↔
    (∀ T ⊆ A, (∑ i ∈ T, w i) = ∑ i ∈ R, w i → T = R) := by
  constructor
  · intro hf T ht he
    by_contra hne
    have hd : T ∆ R ⊆ A := symmDiff_subset_union.trans (union_subset ht hr)
    apply hf _ hd (symmDiff_nonempty.mpr hne)
    rw [signed_sum, symmDiff_symmDiff_cancel_right, he, sub_self]
  · intro hu S hs hn hz
    rw [signed_sum, sub_eq_zero] at hz
    have hd : S ∆ R ⊆ A := symmDiff_subset_union.trans (union_subset hs hr)
    have he := hu _ hd hz
    have he' : S = ∅ := by
      simpa using congrArg (fun T => T ∆ R) he
    exact hn.ne_empty he'


/-- The family of position sets with sum x, keeping distinct representations separate. -/
def reps (B : Finset ι) (w : ι → G) (x : G) : Finset (Finset ι) :=
  B.powerset.filter fun S => ∑ i ∈ S, w i = x

omit [DecidableEq ι] in
theorem mem_reps {B S : Finset ι} {w : ι → G} {x : G} :
    S ∈ reps B w x ↔ S ⊆ B ∧ ∑ i ∈ S, w i = x := by
  simp [reps]

omit [DecidableEq ι] in
theorem sums_iff_card_pos (B : Finset ι) (w : ι → G) (x : G) :
    x ∈ sums B w ↔ 0 < (reps B w x).card := by
  rw [mem_sums, card_pos]
  simp [Finset.Nonempty,mem_reps]

/-- Inserting a new index partitions each representation by whether it uses this index. -/
theorem reps_insert {B : Finset ι} {i : ι} (hi : i ∉ B) (w : ι → G) (x : G) :
    (reps (insert i B) w x).card = (reps B w x).card + (reps B w (x-w i)).card := by
  let R := reps B w (x-w i)
  have he : reps (insert i B) w x = reps B w x ∪ R.image (insert i) := by
    ext S
    rw [mem_reps,mem_union,mem_image,mem_reps]
    constructor
    · rintro ⟨hs,hx⟩
      by_cases h : i ∈ S
      · right
        refine ⟨S.erase i, mem_reps.mpr ⟨?_,?_⟩,insert_erase h⟩
        · intro j hj
          exact (mem_insert.mp (hs (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
        · rw [eq_sub_iff_add_eq, sum_erase_add _ _ h, hx]
      · left
        exact ⟨fun j hj => (mem_insert.mp (hs hj)).resolve_left
            (fun e => h (e ▸ hj)), hx⟩
    · rintro (⟨hs,hx⟩ | ⟨T,ht,rfl⟩)
      · exact ⟨hs.trans (subset_insert i B), hx⟩
      · obtain ⟨hT,he⟩ := mem_reps.mp ht
        refine ⟨insert_subset_insert i hT, ?_⟩
        rw [sum_insert (fun hh => hi (hT hh)), he]
        abel
  have hd : Disjoint (reps B w x) (R.image (insert i)) := by
    apply disjoint_left.mpr
    intro S hs ht
    obtain ⟨T,_,rfl⟩ := mem_image.mp ht
    exact hi ((mem_reps.mp hs).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (fun T : Finset ι => insert i T) R := by
    intro S hs T ht heq
    have hs' : i ∉ S := fun hh => hi ((mem_reps.mp hs).1 hh)
    have ht' : i ∉ T := fun hh => hi ((mem_reps.mp ht).1 hh)
    simpa [hs',ht'] using congrArg (fun A : Finset ι => A.erase i) heq
  rw [he, card_union_of_disjoint hd, card_image_of_injOn hinj]

theorem unique_insert_iff {B : Finset ι} {i : ι} (hi : i ∉ B) (w : ι → G) (x : G) :
    (reps (insert i B) w x).card = 1 ↔
    ((reps B w x).card = 1 ∧ x-w i ∉ sums B w) ∨
    ((reps B w (x-w i)).card = 1 ∧ x ∉ sums B w) := by
  rw [reps_insert hi, sums_iff_card_pos, sums_iff_card_pos]
  omega

/-- The exact sign-class criterion, including multiplicities of indexed sums. -/
theorem some_signing_iff (A : Finset ι) (w : ι → G) :
    (∃ R ⊆ A, ∀ S ⊆ A, S.Nonempty → ∑ i ∈ S, signed R w i ≠ 0) ↔
      ∃ x : G, (reps A w x).card = 1 := by
  constructor
  · rintro ⟨R,hr,h⟩
    have hu := (signing_iff hr w).mp h
    refine ⟨∑ i ∈ R, w i, card_eq_one.mpr ⟨R,?_⟩⟩
    ext T
    rw [mem_reps, mem_singleton]
    constructor
    · exact fun ht => hu T ht.1 ht.2
    · rintro rfl
      exact ⟨hr,rfl⟩
  · rintro ⟨x,hx⟩
    obtain ⟨R,he⟩ := card_eq_one.mp hx
    have hr : R ∈ reps A w x := by simp [he]
    obtain ⟨hR,hrx⟩ := mem_reps.mp hr
    refine ⟨R,hR,(signing_iff hR w).mpr ?_⟩
    intro T ht htR
    have hm : T ∈ reps A w x := mem_reps.mpr ⟨ht,htR.trans hrx⟩
    simpa [he] using hm

/-- A smallest violation of a profile must satisfy this inequality at every proper
prefix, regardless of the signs used for its representatives. -/
theorem prune {A : Finset G} (ha : IsZeroSumFree A) (f : ℕ → ℕ)
    (hbad : (sums A id).card ≤ f A.card)
    (hmin : ∀ T : Finset G, T.card < A.card → IsZeroSumFree T →
      f T.card < (sums T id).card)
    {B R : Finset G} (hb : B ⊆ A) (hne : B.Nonempty) (hr : R ⊆ B) :
    (sums B (signed R id)).card + f (A.card - B.card) ≤ f A.card := by
  rw [signed_card hr]
  have hsub : A \ B ⊆ A := sdiff_subset
  have hc := card_sdiff_of_subset hb
  have hp := card_pos.mpr hne
  have hle := card_le_card hb
  have hfi := hmin (A \ B) (by omega) (fun S hs => ha S (hs.trans hsub))
  have := prefix_card ha hb
  rw [hc] at hfi
  omega

#print axioms zero_sumset_card
#print axioms mem_sums
#print axioms zero_mem_sums
#print axioms prefix_card
#print axioms signed_sum
#print axioms signed_card
#print axioms signing_iff
#print axioms mem_reps
#print axioms sums_iff_card_pos
#print axioms reps_insert
#print axioms unique_insert_iff
#print axioms some_signing_iff
#print axioms prune

end Arxiv.«2612.03591».Support
