/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import repeat_bounds
public import short435

@[expose] public section

/-!
## An integral bound using the occupied cosets only
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {E : Finset G} {k : ℕ}

omit [DecidableEq G] in
theorem site_representatives (J : Subgroup G) (C : Finset G) :
    ∃ V : Finset G, #V ≤ #(sites J C) ∧ ∀ p ∈ C, covered J V p := by
  classical
  have all (Z : Set G) (hZ : Z ∈ sites J C) := mem_sites.mp hZ
  choose! f hf eq using all
  refine ⟨(sites J C).image f,card_image_le,?_⟩
  intro p hp
  have h := at_site J hp
  exact ⟨_,mem_image_of_mem _ h,position_eq.mp (eq _ h).symm⟩

theorem sites_product (ha : ∀ a ∈ A, a ∈ J) (h : E ⊆ A*C) :
    sites J E ⊆ sites J C := by
  intro Z hz
  obtain ⟨p,hp,rfl⟩ := mem_sites.mp hz
  obtain ⟨a,h,c,hc,rfl⟩ := mem_mul.mp (h hp)
  rw [stable_site (ha _ h)]
  exact at_site _ hc

omit [DecidableEq G] in
theorem LeftRun.short_period (h : LeftRun E u k) (size : #(sites J E) ≤ k) :
    ∃ j, 0 < j ∧ j ≤ k ∧ u^j ∈ J := by
  obtain ⟨V,le,cov⟩ := site_representatives J E
  exact h.power_in (le.trans size) cov

/-- Either all runs have at most k points, or some power through k
belongs to J and its returns in D bound the surplus. -/
theorem run_surplus (sub : E ⊆ D) (size : #(sites J E) ≤ k)
    (cap : ∀ j : ℕ, 0 < j → j ≤ k → u^j ∈ J → #(returns (u^j) D) ≤ r) :
    #E ≤ k*(#E-#(returns u E)) + r := by
  by_cases run : LeftRun E u k
  · obtain ⟨j,lo,hi,inJ⟩ := run.short_period size
    have l := (returns_power u E j).trans (Nat.mul_le_mul_right _ hi)
    have b := (card_le_card (returns_mono (u^j) sub)).trans (cap j lo hi inJ)
    omega
  exact (run_count run).trans (Nat.le_add_right _ _)

theorem coset_run_limit (sub : P ⊆ D) (step : ∀ p ∈ P, u⁻¹*p ∈ D ∧ u*p ∈ D)
    (size : #(sites J D) ≤ k) (hk : 2 ≤ k)
    (cap : ∀ j : ℕ, 0 < j → j ≤ k → u^j ∈ J → #(returns (u^j) D) ≤ r) :
    #P ≤ (k-2)*((#D-#P)/2) + r := by
  obtain ⟨E,e,h⟩ := returns_interior sub step
  have le := (card_le_card (sites_mono J e)).trans size
  have surplus := run_surplus e le cap
  have exits := returns_le u E
  have bound := card_le_card e
  have small : #E - #(returns u E) ≤ (#D-#P)/2 := by omega
  have add : (k-2)*(#E - #(returns u E)) + 2*(#E - #(returns u E)) =
      k*(#E - #(returns u E)) := by rw [← add_mul,Nat.sub_add_cancel hk]
  have := Nat.mul_le_mul_left (k-2) small
  omega

theorem singles_run_limit (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (sub : ∀ a ∈ L*B, a ∈ J) (size : #(sites J C) ≤ k) (hk : 2 ≤ k)
    (cap : ∀ j : ℕ, 0 < j → j ≤ k → u^j ∈ J → #(returns (u^j) (L*B*C)) ≤ r) :
    #(singles L B C) ≤ (k-2)*((#(L*B*C)-#(singles L B C))/2) + r :=
  coset_run_limit singles_sub (fun _ h => (mem_singles.mp h).neighbors bad)
    ((card_le_card (sites_product sub (Subset.refl _))).trans size) hk cap

#print axioms site_representatives
#print axioms sites_product
#print axioms LeftRun.short_period
#print axioms run_surplus
#print axioms coset_run_limit
#print axioms singles_run_limit

end Kourovka.«20.12»

/-!
## Summing the block counts over the occupied cosets
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G}

open scoped Classical in
theorem site_union (J : Subgroup G) (P Q : Finset G) :
    sites J (P ∪ Q) = (sites J P) ∪ (sites J Q) := by
  classical
  unfold sites
  rw [image_union]

theorem ApartColumns.site_count (sep : ApartColumns J P Q) :
    #(sites J (P ∪ Q)) = #(sites J P) + #(sites J Q) := by
  classical
  rw [site_union,card_union_of_disjoint (separate_sites sep)]

omit [DecidableEq G] in
theorem SameColumn.site_count (l : SameColumn J P) (hp : P.Nonempty) :
    #(sites J P) = 1 := by
  classical
  obtain ⟨a,ha⟩ := hp
  apply card_eq_one.mpr
  refine ⟨position J a,?_⟩
  ext Z
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_sites.mp h
    exact mem_singleton.mpr (position_eq.mpr (l _ ht _ ha))
  intro h
  rw [mem_singleton.mp h]
  exact at_site J ha

theorem ApartColumns.no_shift (sep : ApartColumns J P Q) (sub : ∀ a ∈ A, a ∈ J)
    (ht : t ∈ J) : ∀ p ∈ A*P, t*p ∉ A*Q := by
  intro p hp h
  have p' := sites_product sub (Subset.refl _) (at_site J hp)
  have q' := sites_product sub (Subset.refl _) (at_site J h)
  rw [stable_site ht] at q'
  exact disjoint_left.mp (separate_sites sep) p' q'

theorem ApartColumns.return_bound (sep : ApartColumns J P Q) (sub : ∀ a ∈ A, a ∈ J)
    (ht : t ∈ J) : #(returns t (A*(P ∪ Q))) ≤ #(returns t (A*P)) + #(returns t (A*Q)) := by
  rw [mul_union,returns_split (sep.no_shift sub ht) (sep.symm.no_shift sub ht)]
  exact card_union_le _ _

/-- The terms are linear in the number of entries and in the number
of occupied cosets. No global index hypothesis occurs. -/
structure ColumnStats (J : Subgroup G) (L B C : Finset G) (u : G) : Prop where
  size : #C ≤ 2 * #(sites J C)
  count : #(L*B*C) = 3*#C + 2*#(sites J C)
  lower : #C + 3*#(sites J C) ≤ #(singles L B C)
  cap : ∀ j : ℕ, 0 < j → u^j ∈ J → #(returns (u^j) (L*B*C)) + #(sites J C) ≤ 2*#C

theorem ColumnStats.combine (l : ColumnStats J L B P u) (k : ColumnStats J L B Q u)
    (sep : ApartColumns J P Q) (sub : ∀ a ∈ L*B, a ∈ J) :
    ColumnStats J L B (P ∪ Q) u := by
  have apart : Disjoint P Q := disjoint_left.mpr fun a ha h => sep _ ha _ h (by simp)
  have diff := sep.products sub
  have cols := card_union_of_disjoint apart
  have sites' := sep.site_count
  refine ⟨?_,?_,?_,?_⟩
  · have a := l.size
    have b := k.size
    omega
  · rw [mul_union,card_union_of_disjoint diff,l.count,k.count]
    omega
  · have a := l.lower
    have b := k.lower
    have c := singles_separate diff
    omega
  intro j pos ret
  have h := sep.return_bound sub ret
  have a := l.cap j pos ret
  have b := k.cap j pos ret
  omega

theorem ColumnStats.each (sub : ∀ a ∈ L*B, a ∈ J) (ne : C.Nonempty)
    (ok : ∀ c ∈ C, ColumnStats J L B (column J C c) u) : ColumnStats J L B C u := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨c,hc⟩ := ne
    let P := column J C c
    let R := C \ P
    have eq : P ∪ R = C := union_sdiff_of_subset column_subset
    have d : ColumnStats J L B P u := ok _ hc
    rcases R.eq_empty_or_nonempty with e|hr
    · rw [e,union_empty] at eq
      exact eq ▸ d
    have lt : R ⊂ C :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hc)).2 (column_center J hc)⟩
    have f := ih R lt hr (fun v hv => by
      rw [column_disjoint hv]
      exact ok v (mem_sdiff.mp hv).1)
    have sep : ApartColumns J P R := fun _ ha _ hv k =>
      (mem_sdiff.mp hv).2 (column_link ha (mem_column.mpr ⟨(mem_sdiff.mp hv).1,k⟩))
    rw [← eq]
    exact d.combine f sep sub

#print axioms site_union
#print axioms ApartColumns.site_count
#print axioms SameColumn.site_count
#print axioms ApartColumns.no_shift
#print axioms ApartColumns.return_bound
#print axioms ColumnStats.combine
#print axioms ColumnStats.each

end Kourovka.«20.12»

/-!
## The integer restriction on paired and singleton columns
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {k : ℕ}

theorem TwoLayers.paired_card (d : TwoLayers x y u C) (p : Paired x y a P) : #P = 2 := by
  have count (z : G) (hz : z ≠ 1) : #({a,z⁻¹*a} : Finset G) = 2 := by
    have ne : a ≠ z⁻¹*a := fun h =>
      inv_ne_one.mpr hz (mul_right_cancel (h.symm.trans (one_mul _).symm))
    simp [ne]
  rcases p with e|e <;> rw [e]
  · exact count y d.yne
  simpa only [mul_inv_rev,inv_inv] using count _ d.tilt_ne

theorem TwoLayers.column_stats (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J) (p : AnchorColumn x y P) :
    ColumnStats J {1,x⁻¹} {1,x,y} P u := by
  obtain ⟨v,h|h⟩ := p
  · subst P
    have s := d.lone_stats hy v
    have sz := (SameColumn.single J v).site_count (by simp)
    refine ⟨by rw [sz,card_singleton];decide,by rw [sz,card_singleton,s.count],?_,?_⟩
    · rw [sz,card_singleton]
      have := s.unique_lower
      omega
    intro j pos _
    rw [sz,card_singleton]
    have := s.bound j pos
    omega
  have pair : Paired x y v P := h
  have size := d.paired_card pair
  have s := d.paired_stats hy pair
  have same : SameColumn J P := fun _ h _ k => middle_le hx hj (pair.same _ h _ k)
  have sz := same.site_count ⟨_,pair.mem⟩
  refine ⟨by rw [sz,size],by rw [sz,size,s.count],?_,?_⟩
  · rw [sz,size]
    have := s.unique_lower
    omega
  intro j pos _
  rw [sz,size]
  have := s.bound j pos
  omega

theorem ColumnStats.limit (d : ColumnStats J L B C u)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C) (sub : ∀ a ∈ L*B, a ∈ J)
    (size : #(sites J C) ≤ k) (hk : 2 ≤ k) :
    4*#(sites J C) ≤ #C + (k-2)*((2*#C-#(sites J C))/2) := by
  have cap (j : ℕ) (pos : 0 < j) (_ : j ≤ k) (ret : u^j ∈ J) :
      #(returns (u^j) (L*B*C)) ≤ 2*#C-#(sites J C) := by
    have := d.cap j pos ret
    omega
  have le := singles_run_limit bad sub size hk cap
  have count := d.count
  have low := d.lower
  have hi := sites_le J C
  have less : (#(L*B*C)-#(singles L B C))/2 ≤ (2*#C-#(sites J C))/2 := by omega
  have := Nat.mul_le_mul_left (k-2) less
  omega

theorem TwoLayers.anchor_stats (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J)
    (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) :
    ColumnStats J {1,x⁻¹} {1,x,y} C u :=
  ColumnStats.each (five_grid_mem hx hj) d.last (fun _ hc => d.column_stats hy hx hj (all _ hc))

theorem TwoLayers.anchor_limit (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J)
    (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) :
    4*#(sites J C) ≤ #C + (#(sites J C)-2)*((2*#C-#(sites J C))/2) := by
  have stats := d.anchor_stats hy hx hj all
  have k := stats.limit d.split (five_grid_mem hx hj)
    (le_max_right 2 #(sites J C)) (le_max_left _ _)
  rwa [show max 2 #(sites J C) - 2 = #(sites J C) - 2 by omega] at k

#print axioms TwoLayers.paired_card
#print axioms TwoLayers.column_stats
#print axioms ColumnStats.limit
#print axioms TwoLayers.anchor_stats
#print axioms TwoLayers.anchor_limit

end Kourovka.«20.12»

/-!
## Six entries force a different type of column
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {k : ℕ}

theorem small_anchor_count (pos : 0 < n) (small : n ≤ 7)
    (h : k ≤ n) (size : n ≤ 2*k)
    (le : 4*k ≤ n + (k-2)*((2*n-k)/2)) : n = 7 ∧ k = 4 := by
  have high : k ≤ 7 := h.trans small
  interval_cases k <;> norm_num at le <;> omega

theorem TwoLayers.seven_anchors (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J)
    (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) (small : #C ≤ 7) :
    #C = 7 ∧ #(sites J C) = 4 := by
  have k := d.anchor_stats hy hx hj all
  exact small_anchor_count (card_pos.mpr d.last) small (sites_le _ _) k.size
    (d.anchor_limit hy hx hj all)

theorem TwoLayers.six_heavy (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J) (small : #C ≤ 6) :
    ∃ c ∈ C, ¬ AnchorColumn x y (column J C c) := by
  by_contra! all
  have k := (d.seven_anchors hy hx hj all (by omega)).1
  omega

theorem TwoLayers.seven_period (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J)
    (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) (small : #C ≤ 7) :
    u^4 ∈ J ∧ 9 ≤ #(returns (u^4) (fiveGrid x y*C)) ∧
      #(returns (u^4) (fiveGrid x y*C)) ≤ 10 := by
  obtain ⟨size,sites'⟩ := d.seven_anchors hy hx hj all small
  have stat := d.anchor_stats hy hx hj all
  have count := stat.count
  have lower := stat.lower
  rw [size,sites'] at count lower
  have ret : ∃ j : ℕ, 0 < j ∧ j ≤ 4 ∧ u^j ∈ J ∧
      9 ≤ #(returns (u^j) ((({1,x⁻¹} : Finset G)*{1,x,y})*C)) := by
    by_contra! few
    have h := singles_run_limit d.split (five_grid_mem hx hj) sites'.le (by decide)
      (r := 8) (fun j pos hi hit => Nat.le_of_lt_succ (few _ pos hi hit))
    omega
  obtain ⟨j,pos,hi,hit,nine⟩ := ret
  have eq : j = 4 := by
    by_contra ne
    exact d.no_short_return hx hj hy all j pos (by omega) hit
  subst j
  have upper := stat.cap 4 pos hit
  rw [← five_grid]
  exact ⟨hit,nine,by omega⟩

#print axioms small_anchor_count
#print axioms TwoLayers.seven_anchors
#print axioms TwoLayers.six_heavy
#print axioms TwoLayers.seven_period

end Kourovka.«20.12»

/-!
## Two outer bands with an adjacent pair of sources
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

/-- If both points go into the other band, there is no reverse edge. -/
theorem reverse_band_gap (h2 : HasUniqueNProd 2 G) (hy : Beyond x y)
    (both : ∀ p ∈ band {1,x⁻¹} y, t*p ∈ band (axisThree x) y⁻¹) :
    ∀ q ∈ band (axisThree x) y⁻¹, t*q ∉ band {1,x⁻¹} y := by
  let M := Subgroup.zpowers x
  have hm : x ∈ M := Subgroup.mem_zpowers x
  obtain ⟨a,ha,e⟩ := mem_band.mp (both y (mem_band.mpr ⟨1,by simp,one_mul _⟩))
  obtain ⟨b,hb,f⟩ := mem_band.mp (both (x⁻¹*y) (mem_band.mpr ⟨_,by simp,rfl⟩))
  have step : t*x⁻¹*t⁻¹ = b*a⁻¹ := by
    calc
      _ = t*(x⁻¹*y)*(t*y)⁻¹ := by group
      _ = _ := by rw [← e,← f];group
  have back : t*x⁻¹*t⁻¹ ∈ M := step ▸ M.mul_mem (axis_sub x _ hb) (M.inv_mem (axis_sub x _ ha))
  have fw : t*x*t⁻¹ ∈ M := by simpa [mul_assoc] using M.inv_mem back
  intro q hq hit
  obtain ⟨c,hc,rfl⟩ := mem_band.mp hq
  obtain ⟨d,hd,g⟩ := mem_band.mp hit
  have co : t*c*t⁻¹ ∈ M := by
    rcases (show c = 1 ∨ c = x ∨ c = x⁻¹ by simpa [axisThree] using hc) with h|h|h <;> rw [h]
    · simp
    · exact fw
    exact back
  have dw : d ∈ M := by
    rcases (show d = 1 ∨ d = x⁻¹ by simpa using hd) with h|h <;> rw [h] <;> simp [hm]
  apply hy.no_power h2 (show 0 < 4 by decide)
  have eq : y^4 = d⁻¹*((t*c*t⁻¹)*a) := by
    calc
      y^4 = d⁻¹*(d*y)*y^3 := by group
      _ = d⁻¹*((t*c*t⁻¹)*(t*y)*y) := by
        rw [g]
        group
        rw [show (2 : ℤ) = 1+1 by decide,zpow_add,zpow_one,← mul_assoc]
      _ = _ := by rw [← e];group
  rw [eq]
  exact M.mul_mem (M.inv_mem dw) (M.mul_mem co (axis_sub x _ ha))

theorem cross_inverse_le (t : G) (A B : Finset G) :
    #(B.filter (fun p => t*p ∈ A)) ≤ #(A.filter (fun p => t⁻¹*p ∈ B)) := by
  apply card_le_card_of_injOn (t*·) _ (fun _ _ _ _ h => mul_left_cancel h)
  intro a ha
  obtain ⟨hb,h⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨h,by simpa⟩

theorem narrow_crossings (h2 : HasUniqueNProd 2 G) (hy : Beyond x y) (t : G) :
    #(crossings t (band {1,x⁻¹} y) (band (axisThree x) y⁻¹)) ≤ 2 := by
  let A := band {1,x⁻¹} y
  let B := band (axisThree x) y⁻¹
  have sz : #A ≤ 2 := card_image_le.trans card_le_two
  have cap (z : G) (big : 2 ≤ #(A.filter (fun p => z*p ∈ B))) :
      #(A.filter (fun p => z⁻¹*p ∈ B)) = 0 := by
    have all := eq_of_subset_of_card_le (filter_subset (fun p => z*p ∈ B) A) (sz.trans big)
    have gap := reverse_band_gap h2 hy (t := z)
      (fun p hp => (mem_filter.mp (show p ∈ A.filter (fun p => z*p ∈ B) by rwa [all])).2)
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact gap _ b (by simpa)
  have l := (card_filter_le A (fun p => t*p ∈ B)).trans sz
  have r := (card_filter_le A (fun p => t⁻¹*p ∈ B)).trans sz
  have k := cross_inverse_le t A B
  have f := cap t
  have b := cap t⁻¹
  rw [inv_inv] at b
  apply le_trans (card_union_le _ _)
  change #(A.filter (fun p => t*p ∈ B)) + #(B.filter (fun p => t*p ∈ A)) ≤ 2
  omega

#print axioms reverse_band_gap
#print axioms cross_inverse_le
#print axioms narrow_crossings

end Kourovka.«20.12»

/-!
## Three returns force generation by the axis and the shift
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G}

theorem exact_pair_bands (x y : G) :
    pairGrid x y =
      axisThree x ∪ (band {1,x⁻¹} y ∪ band (axisThree x) y⁻¹) := by
  rw [pairGrid,grid_last,five_bands]
  ext p
  simp only [mem_union,axisThree,mem_insert,mem_singleton]
  tauto

theorem few_outer_returns (h2 : HasUniqueNProd 2 G) (hy : Beyond x y)
    (h : AvoidStep x t) (hx : x ∈ J) (ht : t ∈ J) (out : y ∉ J) :
    #(returns t (pairGrid x y)) ≤ 2 := by
  let M := Subgroup.zpowers x
  let R := axisThree x
  let F : Finset G := {1,x⁻¹}
  have sub : ∀ a ∈ R, a ∈ J := by simp [R,axisThree,hx]
  have small : F ⊆ R := by simp [R,F,axisThree]
  have nf : ∀ a ∈ F, a ∈ M := fun a ha => axis_sub x a (small ha)
  have off : ∀ a ∈ band F y ∪ band R y⁻¹, a ∉ J :=
    fun a ha => (mem_union.mp ha).elim (off_band (fun i hi => sub i (small hi)) out a)
      (off_band sub (show y⁻¹ ∉ J by simpa) a)
  rw [exact_pair_bands,band_stable ht sub off]
  apply le_trans (card_union_le _ _)
  by_cases ax : t ∈ M
  · have ab : y⁻¹*y⁻¹ ∉ M := by
      intro k
      exact hy.no_power h2 (show 0 < 2 by decide) (by simpa [pow_two] using M.inv_mem k)
    have ba : y*(y⁻¹)⁻¹ ∉ M := by
      rw [inv_inv,← pow_two]
      exact hy.no_power h2 (by decide)
    have f : band F y ⊆ band R y := image_subset_image small
    have l : ∀ p ∈ band F y, t*p ∉ band R y⁻¹ :=
      fun p hp => band_separate ax (axis_sub x) ab p (f hp)
    have k : ∀ p ∈ band R y⁻¹, t*p ∉ band F y :=
      fun p hp q => band_separate ax (axis_sub x) ba p hp (f q)
    rw [returns_split l k]
    refine Nat.add_le_add (h.axis h2) (show _ ≤ 1 from ?_)
    apply le_trans (card_union_le _ _)
    rw [band_returns,band_returns,h.pair,zero_add]
    exact h.axis h2
  have z := band_change ax (axis_sub x) 1
  rw [band_one] at z
  have zero : #(returns t R) = 0 :=
    card_eq_zero.mpr (eq_empty_of_forall_notMem (fun a ha => z a
      (mem_returns.mp ha).1 (mem_returns.mp ha).2))
  rw [zero,zero_add]
  exact (card_le_card (pair_cross (band_change ax nf y)
    (band_change ax (axis_sub x) y⁻¹))).trans (narrow_crossings h2 hy t)

theorem TwoLayers.pair_generate (d : TwoLayers x y u C) (hy : Beyond x y)
    (hp : 0 < m) (p : Paired x y a P) (hx : x ∈ J) (ht : u^m ∈ J)
    (big : 3 ≤ #(returns (u^m) (fiveGrid x y * P))) : y ∈ J := by
  have test (i j : G) (h : Beyond i j) (step : AvoidStep i (u^m))
      (hi : i ∈ J) (size : 3 ≤ #(returns (u^m) (fiveGrid i j * {a,j⁻¹*a}))) :
      j ∈ J := by
    by_contra out
    have eq : ({a,j⁻¹*a} : Finset G) = band {1,j⁻¹} a := by simp [band]
    rw [eq,mul_band,band_returns,grid_pair_eq] at size
    have := few_outer_returns d.up h step hi ht out
    omega
  rcases p with e|e <;> rw [e] at big
  · exact test _ _ hy (d.avoid hp) hx big
  rw [grid_flip] at big
  have y' := test _ _ hy.shear.off_inv (d.flip.avoid hp) (J.inv_mem hx)
    (by simpa only [mul_inv_rev,inv_inv] using big)
  simpa only [mul_inv_cancel_left] using J.mul_mem hx y'

#print axioms exact_pair_bands
#print axioms few_outer_returns
#print axioms TwoLayers.pair_generate

end Kourovka.«20.12»
