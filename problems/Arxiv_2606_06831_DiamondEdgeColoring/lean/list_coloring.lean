/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import solution

/-!
# Arbitrary lists for proper edge colorings with rainbow diamonds

This strengthens Wang's conjecture. A palette of any finite size is allowed.
If every edge has a list of at least (Δ+1 choose 2) colors, there is a D-coloring
choosing one color from each list. See Section 9 of solution.md.
The final section proves equality on every finite complete graph.

The only input from the original proof beyond the counting conventions and
the regular completion is the component analysis through `Host.Root.spare`.
In particular there is no need for any special choice of the colors outside
the component.
-/

@[expose] public section

/-! Hall's theorem and a bound on the union of the lists in a minimal obstruction. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {I C : Type*} {R : I → I → Prop} {A : Finset I} {L : I → Finset C}

/-- Colors may be elements of any common type. Only membership on the selected
vertices and separation of distinct conflicting vertices are required. -/
def RespectsLists (R : I → I → Prop) (A : Finset I) (L : I → Finset C) (c : I → C) : Prop :=
  (∀ x ∈ A, c x ∈ L x) ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → c x ≠ c y

def Fits (R : I → I → Prop) (A : Finset I) (L : I → Finset C) : Prop :=
  ∃ c : I → C, RespectsLists R A L c

variable [Nonempty C]

lemma representatives (A : Finset I) (L : I → Finset C)
    (h : ∀ B ⊆ A, B.card ≤ (B.biUnion L).card) :
    ∃ c : I → C, (∀ x ∈ A, c x ∈ L x) ∧ Set.InjOn c A := by
  have hh (S : Finset ↥A) : S.card ≤ (S.biUnion fun x => L x).card := by
    have hs : S.image Subtype.val ⊆ A := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact x.property
    have he := h _ hs
    rw [card_image_of_injective _ Subtype.val_injective] at he
    exact he.trans (card_le_card (by
      intro z hz
      obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨x,hx,hz⟩))
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun x : ↥A => L x)).mp hh
  refine ⟨fun x => if hx : x ∈ A then f ⟨x,hx⟩ else Classical.arbitrary C, ?_, ?_⟩
  · intro x hx
    simpa only [dite_eq_left hx] using hf ⟨x,hx⟩
  · intro x hx y hy he
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [dite_eq_left hx,dite_eq_left hy] at he
    exact congrArg Subtype.val (hi he)

/-- A proper subfamily of maximum Hall deficiency can be colored first.
The remaining vertices have distinct representatives avoiding its colors. -/
lemma small_union (hn : ¬ Fits R A L) (hm : ∀ B ⊂ A, Fits R B L) :
    (A.biUnion L).card < A.card := by
  by_contra! hb
  have hfail : ¬ ∀ B ⊆ A, B.card ≤ (B.biUnion L).card := by
    intro h
    obtain ⟨c,hc,hi⟩ := representatives A L h
    exact hn ⟨c,hc,fun _ hx _ hy hxy _ he => hxy (hi hx hy he)⟩
  push Not at hfail
  obtain ⟨D,hD,hd⟩ := hfail
  obtain ⟨B,hB,hmax⟩ := exists_max_image A.powerset
    (fun X => (X.card:ℤ) - (X.biUnion L).card) ⟨D,mem_powerset.mpr hD⟩
  have hsub := mem_powerset.mp hB
  have hss : B ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    have ht := hmax D (mem_powerset.mpr hD)
    intro he
    subst B
    omega
  let P := B.biUnion L
  have hall (U : Finset I) (hu : U ⊆ A \ B) :
      U.card ≤ (U.biUnion fun x => L x \ P).card := by
    have hdu : Disjoint B U := disjoint_sdiff.mono_right hu
    have hmax' := hmax (B ∪ U)
      (mem_powerset.mpr (union_subset hsub (hu.trans sdiff_subset)))
    rw [card_union_of_disjoint hdu,union_biUnion] at hmax'
    have he : P ∪ U.biUnion L = P ∪ (U.biUnion fun x => L x \ P) := by
      ext a
      simp only [mem_union,mem_biUnion,mem_sdiff]
      by_cases ha : a ∈ P <;> simp [ha]
    change ((B.card + U.card : ℕ) : ℤ) - (↑(P ∪ U.biUnion L).card : ℤ) ≤
      (B.card : ℤ) - P.card at hmax'
    have dis : Disjoint P (U.biUnion fun x => L x \ P) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      obtain ⟨_,_,h⟩ := mem_biUnion.mp hz'
      exact (mem_sdiff.mp h).2 hz
    rw [he,card_union_of_disjoint dis] at hmax'
    omega
  obtain ⟨c,hc,hi⟩ := representatives _ _ hall
  obtain ⟨d,hd,hs⟩ := hm B hss
  have hdiff (x : I) (hx : x ∈ B) (y : I) (hy : y ∈ A \ B) : d x ≠ c y :=
    fun he => (mem_sdiff.mp (hc y hy)).2 (he ▸ mem_biUnion.mpr ⟨x,hx,hd x hx⟩)
  apply hn
  refine ⟨fun x => if x ∈ B then d x else c x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact hd x ‹_›
    · exact (mem_sdiff.mp (hc x (mem_sdiff.mpr ⟨hx,‹_›⟩))).1
  · intro x hx y hy hne hr
    dsimp only
    split_ifs with h1 h2 h2
    · exact hs _ h1 _ h2 hne hr
    · exact hdiff _ h1 _ (mem_sdiff.mpr ⟨hy,h2⟩)
    · exact (hdiff _ h2 _ (mem_sdiff.mpr ⟨hx,h1⟩)).symm
    · exact fun he => hne (hi (mem_sdiff.mpr ⟨hx,h1⟩) (mem_sdiff.mpr ⟨hy,h2⟩) he)

end
end Diamond

/-! A sufficient condition for arbitrary list colorings of grouped vertices. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {I C : Type*} {R : I → I → Prop} {A B : Finset I} {g : I → ℕ}
  {L : I → Finset C}

/-- The vertices whose list is shorter than the number of groups. -/
def shortLists (A : Finset I) (g : I → ℕ) (L : I → Finset C) :=
  A.filter fun x => (L x).card < (A.image g).card

structure Enough (A : Finset I) (g : I → ℕ) (L : I → Finset C) : Prop where
  many : ∀ x ∈ A, (shortLists A g L).card ≤ (L x).card
  pair : ∀ x ∈ shortLists A g L, ∀ y ∈ A, x ≠ y → g x = g y →
    A.card ≤ (L x).card + (L y).card

lemma Groups.sub (h : Groups R A g) (hs : B ⊆ A) : Groups R B g :=
  ⟨fun j => (card_le_card (filter_subset_filter _ hs)).trans (h.small j),
    fun x hx y hy => h.sep x (hs hx) y (hs hy)⟩

lemma Groups.twice (h : Groups R A g) : A.card ≤ 2 * (A.image g).card := by
  have he := sum_fiberwise_of_maps_to (s := A) (t := A.image g) (g := g)
    (fun _ hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  have hl := sum_le_sum (s := A.image g) (fun i _ => h.small i)
  rw [he] at hl
  simpa only [sum_const,smul_eq_mul,mul_comm] using hl

lemma Enough.sub (h : Enough A g L) (hs : B ⊆ A) : Enough B g L := by
  have hm : shortLists B g L ⊆ shortLists A g L := by
    intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs hx,hl.trans_le (card_le_card (image_mono g hs))⟩
  exact ⟨fun x hx => (card_le_card hm).trans (h.many x (hs hx)),
    fun x hx y hy hn he => (card_le_card hs).trans (h.pair x (hm hx) y (hs hy) hn he)⟩

lemma Enough.positive (h : Enough A g L) {x : I} (hx : x ∈ A) : 0 < (L x).card := by
  by_cases hs : (L x).card < (A.image g).card
  · exact (card_pos.mpr (show (shortLists A g L).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,hs⟩⟩)).trans_le (h.many x hx)
  · exact (card_pos.mpr (show (A.image g).Nonempty from
      ⟨g x,mem_image_of_mem _ hx⟩)).trans_le (le_of_not_gt hs)

lemma Enough.pair_sum (h : Enough A g L) (hg : Groups R A g)
    {x y : I} (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) (he : g x = g y) :
    A.card ≤ (L x).card + (L y).card := by
  by_cases hs : (L x).card < (A.image g).card
  · exact h.pair x (mem_filter.mpr ⟨hx,hs⟩) y hy hn he
  by_cases ht : (L y).card < (A.image g).card
  · rw [add_comm]
    exact h.pair y (mem_filter.mpr ⟨hy,ht⟩) x hx hn.symm he.symm
  have := hg.twice
  omega

def fiber (A : Finset I) (g : I → ℕ) (i : ℕ) := A.filter fun x => g x = i

lemma Enough.common (h : Enough A g L) (hg : Groups R A g)
    (hp : (A.biUnion L).card < A.card) {x : I} (hx : x ∈ A) :
    ∃ c, ∀ y ∈ fiber A g (g x), c ∈ L y := by
  let F := fiber A g (g x)
  have hs : F ⊆ A := filter_subset _ _
  have hx' : x ∈ F := mem_filter.mpr ⟨hx,rfl⟩
  have hl : F.card ≤ 2 := hg.small _
  by_cases hh : F.card ≤ 1
  · obtain ⟨c,hc⟩ := card_pos.mp (h.positive hx)
    exact ⟨c,fun y hy => (card_le_one.mp hh _ hx' _ hy) ▸ hc⟩
  obtain ⟨y,z,hne,he⟩ := card_eq_two.mp (show F.card = 2 by omega)
  have hy : y ∈ F := he.symm ▸ mem_insert_self _ _
  have hz : z ∈ F := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hc := h.pair_sum hg (hs hy) (hs hz) hne
    ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  have hu : L y ∪ L z ⊆ A.biUnion L := by
    intro c hh
    rcases mem_union.mp hh with hh|hh
    · exact mem_biUnion.mpr ⟨y,hs hy,hh⟩
    · exact mem_biUnion.mpr ⟨z,hs hz,hh⟩
  have hu' := (card_le_card hu).trans_lt hp
  have := card_union_add_card_inter (L y) (L z)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (L y ∩ L z).card by omega)
  refine ⟨c,?_⟩
  intro w hw
  change w ∈ F at hw
  rw [he,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact (mem_inter.mp hc).1
  · exact (mem_inter.mp hc).2

end
end Diamond

/-! Preserve the list bounds on deleting a group that meets a short list.
If possible, choose a pair that meets a short list. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {I C : Type*} {R : I → I → Prop} {A B : Finset I} {g : I → ℕ}
  {L : I → Finset C}

structure Priority (A : Finset I) (g : I → ℕ) (L : I → Finset C) (x : I) : Prop where
  mem : x ∈ A
  first : (shortLists A g L).Nonempty → x ∈ shortLists A g L
  two : ∀ y ∈ shortLists A g L, ∀ z ∈ A, y ≠ z → g y = g z →
    2 ≤ (fiber A g (g x)).card

lemma exists_priority (ha : A.Nonempty) (g : I → ℕ) (L : I → Finset C) :
    ∃ x, Priority A g L x := by
  by_cases ht : ∃ y ∈ shortLists A g L, ∃ z ∈ A, y ≠ z ∧ g y = g z
  · obtain ⟨y,hy,z,hz,hn,he⟩ := ht
    have hy' := (mem_filter.mp hy).1
    have hh : 2 ≤ (fiber A g (g y)).card := by
      by_contra! h
      exact hn (card_le_one.mp (show (fiber A g (g y)).card ≤ 1 by omega)
        y (mem_filter.mpr ⟨hy',rfl⟩) z (mem_filter.mpr ⟨hz,he.symm⟩))
    exact ⟨y,hy',fun _ => hy,fun _ _ _ _ _ _ => hh⟩
  push Not at ht
  by_cases hn : (shortLists A g L).Nonempty
  · obtain ⟨x,hx⟩ := hn
    exact ⟨x,(mem_filter.mp hx).1,fun _ => hx,fun y hy z hz hne he => (ht y hy z hz hne he).elim⟩
  obtain ⟨x,hx⟩ := ha
  exact ⟨x,hx,fun h => (hn h).elim,fun y hy => (hn ⟨y,hy⟩).elim⟩

lemma card_drop {S : Finset C} {c : C} : S.card ≤ (S.erase c).card + 1 := by
  by_cases h : c ∈ S
  · exact (card_erase_add_one h).ge
  · rw [erase_eq_of_notMem h]
    omega

lemma Enough.remove (h : Enough A g L) {x : I} (hx : Priority A g L x) (c : C) :
    Enough (A \ fiber A g (g x)) g (fun y => (L y).erase c) := by
  let F := fiber A g (g x)
  let U := A \ F
  let M (y : I) := (L y).erase c
  have hmem : x ∈ F := mem_filter.mpr ⟨hx.mem,rfl⟩
  have hs : U ⊆ A := sdiff_subset
  have hi : U.image g ⊆ (A.image g).erase (g x) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hs hy,he⟩),
      mem_image_of_mem _ (hs hy)⟩
  have hk : (U.image g).card < (A.image g).card :=
    (card_le_card hi).trans_lt (card_erase_lt_of_mem (mem_image_of_mem _ hx.mem))
  have hsmall : shortLists U g M ⊆ (shortLists A g L).erase x := by
    intro y hy
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    have hne : y ≠ x := fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hmem)
    refine mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hs hy,?_⟩⟩
    have hl' : (L y).card ≤ (M y).card + 1 := card_drop
    omega
  change Enough U g M
  constructor
  · intro y hy
    have hh := card_le_card hsmall
    have hm := h.many y (hs hy)
    have he : (L y).card ≤ (M y).card + 1 := card_drop
    by_cases hn : (shortLists A g L).Nonempty
    · have := card_erase_add_one (hx.first hn)
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn] at hh
      simp only [erase_empty,card_empty] at hh
      exact hh.trans (Nat.zero_le _)
  · intro y hy z hz hn he
    have hy' := (mem_erase.mp (hsmall hy)).2
    have hp := h.pair y hy' z (hs hz) hn he
    have ht : 2 ≤ F.card := hx.two y hy' z (hs hz) hn he
    have hu : U.card + F.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hm : (L y).card ≤ (M y).card + 1 := card_drop
    have hl : (L z).card ≤ (M z).card + 1 := card_drop
    omega

end
end Diamond

/-! The list coloring criterion follows by induction on the selected vertices. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {I C : Type*} [Nonempty C] {R : I → I → Prop} {A : Finset I}
  {g : I → ℕ} {L : I → Finset C}

/-- A grouping into independent pairs and singletons permits arbitrary lists
if every list covers the number of short lists and each pair with a short
list has list sizes summing to at least the number of vertices. -/
theorem Groups.choose_lists (hg : Groups R A g) (h : Enough A g L) : Fits R A L := by
  induction A using Finset.strongInductionOn generalizing L with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · by_contra hno
      have hs := small_union hno (fun B hb => ih B hb (hg.sub hb.1) (h.sub hb.1))
      obtain ⟨x,hx⟩ := exists_priority hn g L
      let F := fiber A g (g x)
      have hm : x ∈ F := mem_filter.mpr ⟨hx.mem,rfl⟩
      have hb : A \ F ⊂ A := sdiff_ssubset (filter_subset _ _) ⟨x,hm⟩
      obtain ⟨c,hc⟩ := h.common hg hs hx.mem
      obtain ⟨d,hd,hi⟩ := ih _ hb (hg.sub hb.1) (h.remove hx c)
      apply hno
      refine ⟨fun y => if y ∈ F then c else d y, ?_, ?_⟩
      · intro y hy
        dsimp only
        split
        · exact hc y ‹_›
        · exact (mem_erase.mp (hd y (mem_sdiff.mpr ⟨hy,‹_›⟩))).2
      · intro y hy z hz hn hr
        dsimp only
        split_ifs with h1 h2 h2
        · exact (hg.sep y hy z hz hn hr
            ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)).elim
        · exact (mem_erase.mp (hd z (mem_sdiff.mpr ⟨hz,h2⟩))).1.symm
        · exact (mem_erase.mp (hd y (mem_sdiff.mpr ⟨hy,h1⟩))).1
        · exact hi _ (mem_sdiff.mpr ⟨hy,h1⟩) _ (mem_sdiff.mpr ⟨hz,h2⟩) hn hr
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => Classical.arbitrary C,by simp [RespectsLists]⟩

end
end Diamond

/-! The per-edge count and the total count yield the arbitrary list criterion. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V C : Type*} [Fintype V] {G : Host V} {F : Edges V} {u : V}

/-- On the root component the allowed lists can be arbitrary. Their sizes
need only cover the original palette size less the outside conflict counts. -/
theorem Root.choose_lists [Nonempty C] (h : G.Root F u) (L : Sym2 V → Finset C)
    (hl : ∀ e ∈ block F u, G.K ≤ sz (L e) + sz (G.closed (F \ block F u) e)) :
    Fits G.sees (block F u) L := by
  obtain ⟨g,hg,hm⟩ := min_groups G.sees (block F u)
  let A := block F u
  let T := shortLists A g L
  let k := (A.image g).card
  have hsize (x : Sym2 V) (hx : x ∈ A) : G.K - G.d^2/160 ≤ sz (L x) := by
    linarith only [hl x hx,h.exterior hx]
  have hcount : sz T ≤ 4/5*G.K := by
    by_cases ht : T.Nonempty
    · have hshort (x : Sym2 V) (hx : x ∈ T) : sz (L x)+1 ≤ (k:ℝ) := by
        have hlt : (L x).card < k := (mem_filter.mp hx).2
        unfold sz
        exact_mod_cast (show (L x).card + 1 ≤ k from hlt)
      obtain ⟨y,hy⟩ := ht
      have htight : G.Tight k := by
        unfold Tight
        linarith only [hsize y (mem_filter.mp hy).1,hshort y hy,sq_nonneg G.d]
      obtain ⟨hp,hs⟩ := h.spare htight hm
      have hpay (x : Sym2 V) (hx : x ∈ T) : G.K-k ≤ sz (G.closed (F \ block F u) x) := by
        linarith only [hl x (mem_filter.mp hx).1,hshort x hx]
      have hsum : sz T * (G.K-k) ≤ 4/5*(G.K-k)*G.K :=
        (sum_lower hpay).trans ((sum_le_sum_of_subset_of_nonneg
          (show T ⊆ block F u from filter_subset _ _) (fun _ _ _ => sz_nn _)).trans hs)
      apply le_of_mul_le_mul_right _ hp
      linarith only [hsum]
    · rw [not_nonempty_iff_eq_empty.mp ht,sz_empty,← G.cast_pal]
      positivity
  apply hg.choose_lists
  constructor
  · intro x hx
    have he : sz T ≤ sz (L x) := by
      have hk : 2*G.K = (G.d+1)*G.d := G.two_K
      linarith only [hk,hsize x hx,hcount,h.pos,sq_nonneg G.d]
    unfold sz at he
    exact_mod_cast he
  · intro x hx y hy _ _
    have he : sz (block F u) ≤ sz (L x) + sz (L y) := by
      linarith only [h.matching_room,hsize x (mem_filter.mp hx).1,hsize y hy,sq_nonneg G.d]
    unfold sz at he
    exact_mod_cast he

/-- In particular, arbitrary lists of size at least K-1 suffice at degree ≥ 13. -/
theorem Root.choose_one_less [Nonempty C] (h : G.Root F u) (hd : 13 ≤ G.d)
    (L : Sym2 V → Finset C) (hl : ∀ e ∈ block F u, G.pal ≤ (L e).card + 1) :
    Fits G.sees (block F u) L := by
  obtain ⟨g,hg,hm⟩ := min_groups G.sees (block F u)
  have hp : ((block F u).image g).card < G.pal := by
    by_contra! he
    have he' : G.K ≤ (((block F u).image g).card : ℝ) := by
      rw [← G.cast_pal]
      exact_mod_cast he
    have hk : G.Tight ((block F u).image g).card := by
      unfold Tight
      linarith only [he', pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13) hd 2]
    linarith only [he',(h.spare hk hm).1]
  have hs : shortLists (block F u) g L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have := hl x hx
    omega
  apply hg.choose_lists
  constructor <;> simp [hs]

end
end Diamond.Host

/-! Induct on the selection, preserving all the original lists. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V C : Type*} [Fintype V] [Nonempty C] {G : Host V} {F : Edges V} {u : V}
  {L : Sym2 V → Finset C}

/-- Extend any given list coloring outside the block, preserving all its choices. -/
theorem Root.extend_lists (h : G.Root F u) {c : Sym2 V → C}
    (hl : ∀ e ∈ F, G.pal ≤ (L e).card)
    (hc : RespectsLists G.sees (F \ block F u) L c) :
    ∃ f, RespectsLists G.sees F L f ∧ ∀ e ∈ F \ block F u, f e = c e := by
  obtain ⟨hc,hi⟩ := hc
  let bad (e : Sym2 V) := (G.closed (F \ block F u) e).image c
  let avail (e : Sym2 V) := L e \ bad e
  have hb (e : Sym2 V) (he : e ∈ block F u) :
      G.K ≤ sz (avail e) + sz (G.closed (F \ block F u) e) := by
    have h1 : (L e).card ≤ (avail e).card + (bad e).card := card_le_card_sdiff_add_card
    have h2 : (bad e).card ≤ (G.closed (F \ block F u) e).card := card_image_le
    have h3 := hl e (block_sub F u he)
    rw [← G.cast_pal]
    unfold sz
    exact_mod_cast (show G.pal ≤ (avail e).card + (G.closed (F \ block F u) e).card by omega)
  obtain ⟨f,hf,ha⟩ := h.choose_lists avail hb
  have cross (e : Sym2 V) (he : e ∈ block F u) (j : Sym2 V)
      (hj : j ∈ F \ block F u) (hs : G.sees e j) : f e ≠ c j := fun heq =>
    (mem_sdiff.mp (hf e he)).2 (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hs⟩,heq.symm⟩)
  refine ⟨fun e => if e ∈ block F u then f e else c e,⟨?_,?_⟩,
    fun e he => ite_eq_right (mem_sdiff.mp he).2⟩
  · intro e he
    dsimp only
    split
    · exact (mem_sdiff.mp (hf _ ‹_›)).1
    · exact hc _ (mem_sdiff.mpr ⟨he,‹_›⟩)
  · intro e he j hj hn hs
    dsimp only
    split_ifs with h1 h2 h2
    · exact ha _ h1 _ h2 hn hs
    · exact cross _ h1 _ (mem_sdiff.mpr ⟨hj,h2⟩) hs
    · exact (cross _ h2 _ (mem_sdiff.mpr ⟨he,h1⟩) (G.sees_sym hs)).symm
    · exact hi _ (mem_sdiff.mpr ⟨he,h1⟩) _ (mem_sdiff.mpr ⟨hj,h2⟩) hn hs

omit [Fintype V] [Nonempty C] in
lemma Valid.fit_one (h : G.Valid F) {e : Sym2 V} (he : e ∈ F)
    (hl : (G.closed F e).card ≤ (L e).card)
    (hc : Fits G.sees (F.erase e) L) : Fits G.sees F L := by
  obtain ⟨c,hc,hi⟩ := hc
  have hce : e ∈ G.closed F e := mem_filter.mpr ⟨he,h.refl he⟩
  have ht : (((G.closed F e).erase e).image c).card < (L e).card :=
    lt_of_le_of_lt card_image_le ((card_erase_lt_of_mem hce).trans_le hl)
  obtain ⟨d,hd,hne⟩ := exists_mem_notMem_of_card_lt_card ht
  have hm (x : Sym2 V) (hx : x ∈ F) (hn : x ≠ e) (hs : G.sees e x) :
      d ≠ c x := fun h1 =>
    hne (mem_image.mpr ⟨x,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hx,hs⟩⟩,h1.symm⟩)
  refine ⟨fun x => if x = e then d else c x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · subst x; exact hd
    · exact hc _ (mem_erase.mpr ⟨‹_›,hx⟩)
  · intro x hx y hy hn hs
    dsimp only
    split_ifs with h1 h2 h2
    · exact (hn (h1.trans h2.symm)).elim
    · subst x; exact hm y hy h2 hs
    · subst y; exact (hm x hx h1 (G.sees_sym hs)).symm
    · exact hi _ (mem_erase.mpr ⟨h1,hx⟩) _ (mem_erase.mpr ⟨h2,hy⟩) hn hs

theorem choose_all (h : G.Valid F) (hl : ∀ e ∈ F, G.pal ≤ (L e).card) :
    Fits G.sees F L := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · by_cases low : ∃ e ∈ F, (G.closed F e).card ≤ G.pal
      · obtain ⟨e,he,hlow⟩ := low
        apply h.fit_one he (hlow.trans (hl _ he))
        exact ih (F.erase e) (erase_ssubset he) (h.sub (erase_subset _ _))
          (fun x hx => hl x (mem_erase.mp hx).2)
      · push Not at low
        have core : G.Core F := by
          refine ⟨h, fun u v he => ?_⟩
          rw [← G.cast_pal,Host.h,sz]
          exact_mod_cast (show G.pal+1 ≤ (G.closed F s(u,v)).card from low _ he)
        obtain ⟨u,hr⟩ := core.exists_root hn
        have hs : F \ block F u ⊂ F := by
          obtain ⟨v,e⟩ := hr.edge
          exact ⟨sdiff_subset,fun he => (mem_sdiff.mp (he e)).2
            (mem_block.mpr ⟨e,root_mem _ _⟩)⟩
        obtain ⟨c,hc⟩ := ih _ hs (h.sub hs.1) (fun e he => hl e (hs.1 he))
        obtain ⟨f,hf,_⟩ := hr.extend_lists hl hc
        exact ⟨f,hf⟩
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => Classical.arbitrary C,by simp [RespectsLists]⟩

end
end Diamond.Host

/-! The list strengthening, using the exact original D-coloring predicate. -/
namespace Arxiv.«2606.06831»
open SimpleGraph
variable {V : Type*}

/-- From any finite palette, arbitrary lists of size at least (Δ+1 choose 2)
permit a D-coloring that uses a listed color at each edge. -/
theorem d_list_coloring [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (L : G.edgeSet → Finset (Fin k))
    (hl : ∀ e, (G.maxDegree + 1).choose 2 ≤ (L e).card) :
    ∃ f : G.edgeSet → Fin k, IsDColoring G f ∧ ∀ e, f e ∈ L e := by
  classical
  let S (x : V) := insert x (G.neighborFinset x)
  have hr (x : V) : x ∈ S x := Finset.mem_insert_self _ _
  have hs : Diamond.Sym S := by
    intro x y
    simp only [S, Finset.mem_insert, mem_neighborFinset]
    exact or_congr eq_comm (G.adj_comm x y)
  have hc (x : V) : (S x).card ≤ G.maxDegree + 1 := by
    rw [show S x = insert x (G.neighborFinset x) from rfl,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x), card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (G.degree_le_maxDegree x) _
  obtain ⟨W,fw,H,i,hd,hi,he⟩ := Diamond.complete G.maxDegree S hr hs hc
  have _ : Fintype W := fw
  have link {x y : V} (h : G.Adj x y) : i y ∈ H.S (i x) :=
    (he x y).mpr (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h))
  let j (e : G.edgeSet) := Sym2.map i e.val
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Sym2.map.injective hi h)
  let A := Finset.univ.image j
  have ha (e : G.edgeSet) : j e ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ e)
  have hv : H.Valid A := by
    intro x y h
    obtain ⟨⟨e,he'⟩,_,he⟩ := Finset.mem_image.mp h
    apply Diamond.Host.mem_edges.mp
    rw [← he]
    induction e using Sym2.ind with
    | _ u v =>
      have h := G.mem_edgeSet.mp he'
      exact Diamond.Host.mem_edges.mpr ⟨fun h1 => h.ne (hi h1),link h⟩
  let P (e : G.edgeSet) := (L e).image Fin.val
  let M := Function.extend j P (fun _ => ∅)
  have hj' (e : G.edgeSet) : M (j e) = P e := hj.extend_apply _ _ e
  have hm (a : Sym2 W) (ha : a ∈ A) : H.pal ≤ (M a).card := by
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    rw [hj']
    dsimp only [P]
    rw [Finset.card_image_of_injective _ Fin.val_injective, Diamond.Host.pal, hd]
    exact hl e
  obtain ⟨c,hc,hsep⟩ := Diamond.Host.choose_all hv hm
  have possible (e : G.edgeSet) : ∃ f ∈ L e, f.val = c (j e) := by
    have h := hc _ (ha e)
    rw [hj'] at h
    exact Finset.mem_image.mp h
  choose f hf hfc using possible
  have sep (a b x y : V) (hab : G.Adj a b) (hxy : G.Adj x y)
      (hne : s(a,b) ≠ s(x,y)) (hsee : H.sees s(i a,i b) s(i x,i y)) :
      f ⟨s(a,b),G.mem_edgeSet.mpr hab⟩ ≠ f ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩ := by
    intro h
    have hne' : s(i a,i b) ≠ s(i x,i y) := fun h1 => hne (Sym2.map.injective hi h1)
    have hh := congrArg Fin.val h
    rw [hfc,hfc] at hh
    exact hsep _ (ha ⟨_,G.mem_edgeSet.mpr hab⟩) _ (ha ⟨_,G.mem_edgeSet.mpr hxy⟩) hne' hsee hh
  refine ⟨f,⟨?_,?_⟩,hf⟩
  · intro u v w huv huw hn
    apply sep u v u w huv huw (by grind [Sym2.eq_iff])
    exact ⟨i u,i v,i u,i w,rfl,rfl,H.self _,link huv.symm,link huw⟩
  · intro a b x y hax hay hbx hby hab _
    have hn := hab.ne
    have hx := hbx.ne
    have hy := hby.ne
    constructor
    · apply sep a x b y hax hby (by grind [Sym2.eq_iff])
      exact ⟨i a,i x,i b,i y,rfl,rfl,link hab,link hbx.symm,link hay⟩
    · apply sep a y b x hay hbx (by grind [Sym2.eq_iff])
      exact ⟨i a,i y,i b,i x,rfl,rfl,link hab,link hby.symm,link hax⟩

#print axioms d_list_coloring
#print axioms Diamond.Groups.choose_lists
#print axioms Diamond.Host.Root.choose_one_less
#print axioms Diamond.Host.Root.choose_lists
#print axioms Diamond.Host.Root.extend_lists

end Arxiv.«2606.06831»

/-! Sharpness. Every two distinct edges of a complete graph have distinct colors. -/
namespace Arxiv.«2606.06831»
open SimpleGraph
variable {V : Type*}

lemma injective_on_complete {k : ℕ} {c : (⊤ : SimpleGraph V).edgeSet → Fin k}
    (hc : IsDColoring ⊤ c) : Function.Injective c := by
  let G : SimpleGraph V := ⊤
  let edge {x y : V} (h : G.Adj x y) : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr h⟩
  have swap {x y : V} (h : G.Adj x y) : edge h.symm = edge h :=
    Subtype.ext Sym2.eq_swap
  have star : ∀ (a b y : V) (h : G.Adj a b) (f : G.Adj a y), b ≠ y →
      c (edge h) ≠ c (edge f) := hc.1
  rintro ⟨e,he⟩ ⟨f,hf⟩
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ x y =>
      intro heq
      by_contra hn
      have he' := G.mem_edgeSet.mp he
      have hf' := G.mem_edgeSet.mp hf
      have hne : s(a,b) ≠ s(x,y) := fun h => hn (Subtype.ext h)
      change c (edge he') = c (edge hf') at heq
      by_cases hax : a = x
      · subst x
        exact star a b y he' hf' (by grind [Sym2.eq_iff]) heq
      by_cases hay : a = y
      · subst y
        rw [← swap hf'] at heq
        exact star a b x he' hf'.symm (by grind [Sym2.eq_iff]) heq
      by_cases hbx : b = x
      · subst x
        rw [← swap he'] at heq
        exact star b a y he'.symm hf' (by grind [Sym2.eq_iff]) heq
      by_cases hby : b = y
      · subst y
        rw [← swap he',← swap hf'] at heq
        exact star b a x he'.symm hf'.symm (by grind [Sym2.eq_iff]) heq
      exact (hc.2 a x b y he' ((top_adj _ _).mpr hay) ((top_adj _ _).mpr (Ne.symm hbx)) hf'
        ((top_adj _ _).mpr hax) hby).1 heq

/-- Equality at the complete graph of every order, including zero and one. -/
theorem d_chromatic_index_complete [Fintype V] :
    dChromaticIndex (⊤ : SimpleGraph V) = (Fintype.card V).choose 2 := by
  classical
  let G : SimpleGraph V := ⊤
  have hupper : (G.maxDegree + 1).choose 2 ≤ (Fintype.card V).choose 2 := by
    dsimp [G]
    rw [maxDegree_top]
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h|h
    · rw [h]
      decide
    · rw [Nat.sub_add_cancel h]
  refine le_antisymm ((d_chromatic_index_le G).trans hupper) ?_
  let k := (Fintype.card V).choose 2
  obtain ⟨c,hc,_⟩ := d_list_coloring G (fun _ => (Finset.univ : Finset (Fin k)))
    (fun _ => by rw [Finset.card_univ,Fintype.card_fin]; exact hupper)
  have hn : {n | ∃ f : G.edgeSet → Fin n, IsDColoring G f}.Nonempty := ⟨k,c,hc⟩
  obtain ⟨f,hf⟩ : ∃ f : G.edgeSet → Fin (dChromaticIndex G), IsDColoring G f := Nat.sInf_mem hn
  have ht := Fintype.card_le_of_injective f (injective_on_complete hf)
  rw [Fintype.card_fin, card_edgeSet] at ht
  exact (card_edgeFinset_top_eq_card_choose_two (V := V)).symm.trans_le ht

#print axioms d_chromatic_index_complete

end Arxiv.«2606.06831»
