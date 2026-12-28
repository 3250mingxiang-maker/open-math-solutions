/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import repeat_bounds
public import outside85
public import internal
public import short_relations

@[expose] public section

/-!
## The sizes, singles and return counts of the prescribed blocks
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

/-- There are n outputs, at most r exceptions to local uniqueness,
and at most r returns at each positive time. -/
structure LayerStats (L B C : Finset G) (u : G) (n r : ℕ) : Prop where
  count : #(L*B*C) = n
  unique_lower : n ≤ #(singles L B C) + r
  bound : ∀ m : ℕ, 0 < m → #(returns (u^m) (L*B*C)) ≤ r

theorem singles_exceptions (one : ∀ p ∈ L*B*C, p ∉ P → SingleAt L B C p)
    (le : #P ≤ r) : #(L*B*C) ≤ #(singles L B C) + r := by
  have sub : L*B*C ⊆ singles L B C ∪ P := by
    intro p hp
    by_cases e : p ∈ P
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_singles.mpr (one _ hp e))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl le))

theorem LayerStats.shift (d : LayerStats L B C u n r) (a : G) :
    LayerStats L B (band C a) u n r := by
  refine ⟨by rw [mul_band,card_band,d.count],by rw [singles_band,card_band];exact d.unique_lower,?_⟩
  intro m hm
  rw [mul_band,band_returns]
  exact d.bound m hm

theorem LayerStats.union (l : LayerStats L B P u n r) (k : LayerStats L B Q u m s)
    (sep : Disjoint (L*B*P) (L*B*Q)) :
    #(L*B*(P ∪ Q)) ≤ #(singles L B (P ∪ Q)) + (r+s) := by
  have a := l.unique_lower
  have b := k.unique_lower
  have c := singles_separate sep
  rw [mul_union,card_union_of_disjoint sep,l.count,k.count]
  omega

theorem TwoLayers.lone_stats (d : TwoLayers x y u C) (hy : Beyond x y) (a : G) :
    LayerStats {1,x⁻¹} {1,x,y} {a} u 5 1 := by
  have single : LayerStats {1,x⁻¹} {1,x,y} {1} u 5 1 := by
    have count : #((({1,x⁻¹} : Finset G)*{1,x,y})*{1}) = 5 := by
      rw [five_grid,show ({1} : Finset G) = 1 by rfl,mul_one,d.five_count]
    refine ⟨count,?_,?_⟩
    · rw [← count]
      apply singles_exceptions (P := {1}) _ (card_singleton _).le
      intro p hp off
      apply single_at_last d.only hp off
      exact fun _ _ _ ha _ _ _ hb _ _ => (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm
    intro m hm
    rw [five_grid,show ({1} : Finset G) = 1 by rfl,mul_one]
    exact five_returns d.up hy (d.avoid hm)
  simpa only [band,image_singleton,one_mul] using single.shift a

theorem TwoLayers.pair_stats (d : TwoLayers x y u C) (hy : Beyond x y)
    (w : L*B = fiveGrid x y) (one : ∀ g, Multiple L B g → g = 1) (a : G) :
    LayerStats L B {a,y⁻¹*a} u 8 3 := by
  have pair : LayerStats L B {1,y⁻¹} u 8 3 := by
    have count : #(L*B*{1,y⁻¹}) = 8 := by rw [w,grid_pair_eq,d.pair_count hy]
    refine ⟨count,?_,?_⟩
    · rw [← count]
      apply singles_exceptions (P := {1,x⁻¹,y⁻¹}) (fun _ hp off => d.pair_single hy w one hp off)
      exact (card_insert_le _ _).trans (Nat.add_le_add card_le_two (le_refl 1))
    intro m hm
    rw [w,grid_pair_eq]
    exact pair_returns d.up hy (d.avoid hm)
  simpa only [band,image_insert,image_singleton,one_mul] using pair.shift a

theorem TwoLayers.paired_stats (d : TwoLayers x y u C) (hy : Beyond x y)
    (p : Paired x y a P) : LayerStats {1,x⁻¹} {1,x,y} P u 8 3 := by
  rcases p with e|e <;> rw [e]
  · exact d.pair_stats hy (five_grid _ _) d.only _
  have h := d.flip.pair_stats hy.shear.off_inv ((five_grid x y).trans (grid_flip x y)) d.only a
  rwa [mul_inv_rev,inv_inv] at h

#print axioms singles_exceptions
#print axioms LayerStats.shift
#print axioms LayerStats.union
#print axioms TwoLayers.lone_stats
#print axioms TwoLayers.pair_stats
#print axioms TwoLayers.paired_stats

end Kourovka.«20.12»

/-!
## Two matched pairs and a singleton force an overlap
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {R : Finset G}

/-- The three pieces give disjoint products with W. -/
structure ApartThree (W P Q R : Finset G) : Prop where
  first : Disjoint (W*P) (W*(Q ∪ R))
  last : Disjoint (W*Q) (W*R)

theorem ApartThree.restrict (h : ApartThree D P Q R) (sub : B ⊆ D) : ApartThree B P Q R :=
  ⟨h.first.mono (mul_subset_mul sub (Subset.refl _)) (mul_subset_mul sub (Subset.refl _)),
   h.last.mono (mul_subset_mul sub (Subset.refl _)) (mul_subset_mul sub (Subset.refl _))⟩

theorem ApartThree.pairs (h : ApartThree D P Q R) : Disjoint (D*P) (D*Q) :=
  h.first.mono_right (mul_subset_mul (Subset.refl _) subset_union_left)

theorem ApartThree.swap (h : ApartThree D P Q R) : ApartThree D Q P R := by
  refine ⟨?_,h.first.mono_right (mul_subset_mul (Subset.refl _) subset_union_right)⟩
  rw [mul_union]
  exact disjoint_union_right.mpr ⟨h.pairs.symm,h.last⟩

theorem TwoLayers.apart_first (d : TwoLayers x y u C)
    (eq : C = {a,y⁻¹*a} ∪ (Q ∪ {w})) (qb : b ∈ Q) (q : #Q ≤ 2)
    (h : ApartThree (fiveGrid x y) {a,y⁻¹*a} Q {w}) (hy : Beyond x y) :
    4 ≤ #(sites (Subgroup.zpowers u) (fiveGrid x y * {a,y⁻¹*a})) := by
  have near := h.restrict (show ({1,x,y} : Finset G) ⊆ fiveGrid x y by simp [fiveGrid])
  have star := d.straight.separated_star eq qb q near.first near.last
  have pa : ({a,y⁻¹*a} : Finset G) = band {1,y⁻¹} a := by simp [band]
  rw [pa,mul_band,sites_band,grid_pair_eq]
  exact d.pair_sites hy star

theorem TwoLayers.apart_sites (d : TwoLayers x y u C)
    (eq : C = P ∪ (Q ∪ {w})) (p : Paired x y a P) (q : Paired x y b Q)
    (h : ApartThree (fiveGrid x y) P Q {w}) (hy : Beyond x y) :
    4 ≤ #(sites (Subgroup.zpowers u) (fiveGrid x y * P)) := by
  rcases p with e|e <;> subst P
  · exact d.apart_first eq q.mem q.le h hy
  rw [grid_flip,show y⁻¹*x = (x⁻¹*y)⁻¹ by rw [mul_inv_rev,inv_inv]]
  refine d.flip.apart_first (w := w) ?_ q.mem q.le ?_ hy.shear.off_inv
  · rwa [mul_inv_rev,inv_inv]
  rwa [← grid_flip,mul_inv_rev,inv_inv]

theorem TwoLayers.touch (d : TwoLayers x y u C) (hy : Beyond x y)
    (eq : C = P ∪ (Q ∪ {w})) (p : Paired x y a P) (q : Paired x y b Q) :
    ¬ ApartThree (fiveGrid x y) P Q {w} := by
  intro h
  have l := d.apart_sites eq p q h hy
  have k := d.apart_sites (by rw [eq,union_left_comm] : C = Q ∪ (P ∪ {w})) q p h.swap hy
  rw [← five_grid] at h l k
  have s := d.paired_stats hy p
  have t := (d.paired_stats hy q).union (d.lone_stats hy w) h.last
  have count := singles_separate h.first
  have cost := two_site_singles d.up d.une (Subgroup.mem_zpowers u) d.split
    (mul_subset_mul (Subset.refl _) (show P ⊆ C by rw [eq];exact subset_union_left))
    (mul_subset_mul (Subset.refl _) (show Q ⊆ C by
      rw [eq];exact subset_union_left.trans subset_union_right)) h.pairs
  have lim := s.unique_lower
  rw [eq,mul_union,card_union_of_disjoint h.first,s.count] at cost
  omega

#print axioms ApartThree.restrict
#print axioms ApartThree.pairs
#print axioms ApartThree.swap
#print axioms TwoLayers.apart_first
#print axioms TwoLayers.apart_sites
#print axioms TwoLayers.touch

end Kourovka.«20.12»

/-!
## Row bounds after joining contacting blocks
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem Paired.range (l : Paired x y a P) : InRange x y 1 P a := by
  rcases l with e|e
  · intro i hi
    rw [e] at hi
    rcases mem_insert.mp hi with h|h
    · rw [h]
      exact Reach.refl _
    have z : Reach x y 1 y 1 := Reach.one (middle_step_mem (by simp))
    rw [mem_singleton.mp h]
    simpa using z.inv.shift a
  rw [e]
  exact InRange.pair _ _ _

theorem Paired.anchor (l : Paired x y a P) : AnchorColumn x y P :=
  ⟨a,Or.inr l⟩

theorem flip_steps (x y : G) : ratioSteps x⁻¹ (x⁻¹*y) = ratioSteps x y := by
  have e : ({1,x⁻¹,x⁻¹*y} : Finset G) = {x⁻¹}*{1,x,y} := by
    ext z
    simp [mem_mul,eq_comm,or_comm,or_left_comm,or_assoc]
  unfold ratioSteps
  rw [e]
  ext t
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
    obtain ⟨c,hc,rfl⟩ := mem_inv.mp ha
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp hc
    obtain ⟨k,hk,l,hl,rfl⟩ := mem_mul.mp hb
    rw [mem_singleton.mp hi,mem_singleton.mp hk,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact ratio_step hj hl
  intro h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
  obtain ⟨c,hc,rfl⟩ := mem_inv.mp ha
  have v := mul_mem_mul (inv_mem_inv (mul_mem_mul (mem_singleton_self x⁻¹) hc))
    (mul_mem_mul (mem_singleton_self x⁻¹) hb)
  rwa [show (x⁻¹*c)⁻¹*(x⁻¹*b) = c⁻¹*b by group] at v

theorem Reach.flip_iff : Reach x⁻¹ (x⁻¹*y) r a b ↔ Reach x y r a b := by
  unfold Reach
  rw [flip_steps]

theorem Paired.diameter (p : Paired x y a P) : ColumnBound x y 1 P := by
  intro i hi j hj
  by_cases e : i = j
  · rw [e];exact Reach.refl _
  rcases two_after_erase p.le hi hj p.mem e with h|h
  · rw [h]
    exact (p.range _ hj).symm
  rw [h]
  exact p.range _ hi

theorem TwoLayers.merge_one (d : TwoLayers x y u C) (hy : Beyond x y)
    (eq : C = P ∪ {w}) (p : ColumnBound x y r P) (ne : P.Nonempty)
    (sep : Disjoint (fiveGrid x y*P) (fiveGrid x y*{w})) :
    Reach x y (r+2) u 1 := by
  by_contra out
  have a := d.exit eq sep p out
  rw [union_comm] at eq
  have b := d.exit eq sep.symm ((InRange.singleton x y w).diameter (by decide : 0+0 ≤ 0))
    (fun h => out (h.mono (by omega)))
  exact d.no_opposite_single hy a b ne

theorem TwoLayers.merge_first (d : TwoLayers x y u C) (hy : Beyond x y)
    (eq : C = P ∪ {v,y⁻¹*v}) (p : ColumnBound x y r P) (size : #P = 3)
    (sep : Disjoint (fiveGrid x y*P) (fiveGrid x y*{v,y⁻¹*v})) :
    Reach x y (r+2) u 1 := by
  by_contra out
  have k := d.exit eq sep p out
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp size
  rw [e] at k
  have lower := d.four_to_three hy ab bc ac.symm k
  have vv : ({v,y⁻¹*v} : Finset G) = band {1,y⁻¹} v := by simp [band]
  rw [vv,mul_band,band_returns,grid_pair_eq] at lower
  have upper := pair_returns d.up hy (d.avoid (by decide : 0 < 2))
  omega

theorem TwoLayers.merge_pair (d : TwoLayers x y u C) (hy : Beyond x y)
    (eq : C = P ∪ Q) (pair : Paired x y v Q)
    (p : ColumnBound x y r P) (size : #P = 3)
    (sep : Disjoint (fiveGrid x y*P) (fiveGrid x y*Q)) :
    Reach x y (r+2) u 1 := by
  rcases pair with l|l <;> subst Q
  · exact d.merge_first hy eq p size sep
  apply Reach.flip_iff.mp
  refine d.flip.merge_first hy.shear.off_inv (v := v) ?_ ?_ size ?_
  · rwa [mul_inv_rev,inv_inv]
  · exact fun i hi j hj => Reach.flip_iff.mpr (p i hi j hj)
  rwa [← grid_flip,mul_inv_rev,inv_inv]

theorem half_touch (h : ¬ Disjoint (fiveGrid x y*P) (fiveGrid x y*Q)) :
    ∃ i ∈ P, ∃ j ∈ Q, Reach x y 2 i j := by
  by_contra! no
  have gap : WideGap x y (0+2) P Q := no
  rw [← five_grid] at h
  exact h gap.layer.disjoint

theorem ColumnBound.connected (p : ColumnBound x y r P) (q : ColumnBound x y s Q)
    (h : ¬ Disjoint (fiveGrid x y*P) (fiveGrid x y*Q)) :
    ColumnBound x y (r+2+s) (P ∪ Q) := by
  obtain ⟨i,hi,j,hj,k⟩ := half_touch h
  exact p.join q hi hj k

#print axioms Paired.range
#print axioms Paired.anchor
#print axioms flip_steps
#print axioms Reach.flip_iff
#print axioms Paired.diameter
#print axioms TwoLayers.merge_one
#print axioms TwoLayers.merge_first
#print axioms TwoLayers.merge_pair
#print axioms half_touch
#print axioms ColumnBound.connected

end Kourovka.«20.12»

/-!
## A radius-ten bound for the repeated marking
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

/-- The first alternative is for connected blocks. In the second
alternative a contact through the other layer joins the last two pieces. -/
def Clustered (x y u : G) (C : Finset G) : Prop :=
  (Reach x y 8 u 1 ∧ ∃ e, InRange x y 4 C e) ∨
    (Reach x y 6 u 1 ∧ ∃ e, InRange x y 6 C e)

theorem ColumnBound.center_across (p : ColumnBound x y r P) (q : ColumnBound x y s Q)
    (hi : i ∈ P) (hj : j ∈ Q) (h : Reach x y n i j)
    (rs : r ≤ m) (ss : s ≤ m) (le : r+n+s ≤ 2*m) :
    ∃ t, InRange x y m (P ∪ Q) t := by
  obtain ⟨t,l,k⟩ := (h.mono (by omega : n ≤ (m-r)+(m-s))).split
  have a : InRange x y r P i := fun _ ha => p _ ha _ hi
  have b : InRange x y s Q j := fun _ hb => q _ hb _ hj
  exact ⟨t,((a.recenter l).widen (by omega)).join ((b.recenter k.symm).widen (by omega))⟩

theorem TwoLayers.cluster (d : TwoLayers x y u C) (eq : C = P ∪ Q)
    (p : ColumnBound x y r P) (q : ColumnBound x y s Q)
    (sm : r+s ≤ 4) (ne : Q.Nonempty) (le : #Q ≤ 3)
    (sep : Disjoint (fiveGrid x y*P) (fiveGrid x y*Q) → Reach x y 6 u 1) :
    Clustered x y u C := by
  by_cases away : Disjoint (fiveGrid x y*P) (fiveGrid x y*Q)
  · have hu := sep away
    have row : RowGrid x y x u C := ⟨d.up,d.bad,d.size,by simp⟩
    obtain ⟨j,hj,i,hi,h⟩ := row.crossing hu (by rw [eq,union_comm] : C = Q ∪ P) ne le
    exact .inr ⟨hu,by rw [eq]; exact p.center_across q hi hj h.symm (by omega) (by omega) (by omega)⟩
  obtain ⟨i,hi,j,hj,h⟩ := half_touch away
  have whole : ColumnBound x y (r+2+s) C := by rw [eq];exact p.join q hi hj h
  exact .inl ⟨(d.radius whole).mono (by omega),
    by rw [eq];exact p.center_across q hi hj h (by omega) (by omega) (by omega)⟩

theorem TwoLayers.cluster_pairs (d : TwoLayers x y u C) (hy : Beyond x y)
    (eq : C = P ∪ Q ∪ {w}) (p : Paired x y a P) (q : Paired x y b Q)
    (touch : ¬ Disjoint (fiveGrid x y*P) (fiveGrid x y*Q)) :
    Clustered x y u C := by
  have bound : ColumnBound x y 4 (P ∪ Q) := p.diameter.connected q.diameter touch
  exact d.cluster eq bound ((InRange.singleton _ _ _).diameter (by decide : 0+0 ≤ 0))
    (by decide) (by simp) (by simp)
    (d.merge_one hy eq bound ⟨a,mem_union_left _ p.mem⟩)

theorem TwoLayers.cluster_lone (d : TwoLayers x y u C) (hy : Beyond x y)
    (eq : C = P ∪ {w} ∪ Q) (p : Paired x y a P) (q : Paired x y b Q)
    (size : #C = 5) (touch : ¬ Disjoint (fiveGrid x y*P) (fiveGrid x y*{w})) :
    Clustered x y u C := by
  have bound : ColumnBound x y 3 (P ∪ {w}) :=
    p.diameter.connected ((InRange.singleton _ _ _).diameter (by decide : 0+0 ≤ 0)) touch
  have three : #(P ∪ {w}) = 3 := by
    have le := card_union_le (P ∪ {w}) Q
    have sm := card_union_le P {w}
    rw [← eq] at le
    rw [card_singleton] at sm
    have := p.le
    have := q.le
    omega
  exact d.cluster eq bound q.diameter (by decide) ⟨b,q.mem⟩ (le_trans q.le (by decide))
    (fun h => (d.merge_pair hy eq q bound three h).mono (by decide))

theorem TwoLayers.clustered (d : TwoLayers x y u C) (hy : Beyond x y)
    (eq : C = P ∪ (Q ∪ {w})) (p : Paired x y a P) (q : Paired x y b Q)
    (size : #C = 5) : Clustered x y u C := by
  by_cases a : Disjoint (fiveGrid x y*P) (fiveGrid x y*Q)
  · by_cases b : Disjoint (fiveGrid x y*P) (fiveGrid x y*{w})
    · refine d.cluster_lone hy (w := w) ?_ q p size ?_
      · rw [eq,union_comm P]
      intro c
      exact d.touch hy eq p q ⟨by rw [mul_union]; exact disjoint_union_right.mpr ⟨a,b⟩,c⟩
    exact d.cluster_lone hy (by rw [eq,union_assoc,union_comm Q] : C = P ∪ {w} ∪ Q) p q size b
  exact d.cluster_pairs hy (by rw [eq,union_assoc] : C = P ∪ Q ∪ {w}) p q a

theorem Clustered.fit (h : Clustered x y u C) (hz : z ∈ ({1,x,y} : Finset G)) :
    ∃ t e, Fits (ratioSteps x y) 10 (move t 1 {1,x⁻¹,u,u*z⁻¹}) {1,x,y} (move 1 e C) := by
  rcases h with ⟨hu,e,c⟩|⟨hu,e,c⟩
  · obtain ⟨t,k⟩ := fit_rows (r := 4) hu hz c (by decide : 4+1+4 ≤ 10) (by decide)
    exact ⟨t,e,k⟩
  obtain ⟨t,k⟩ := fit_rows (r := 3) hu hz c (by decide : 3+1+6 ≤ 10) (by decide)
  exact ⟨t,e,k⟩

theorem Clustered.bounds (h : Clustered x y u C) :
    Reach x y 8 u 1 ∧ ColumnBound x y 12 C := by
  rcases h with ⟨hu,e,c⟩|⟨hu,e,c⟩
  · exact ⟨hu,c.diameter (by decide)⟩
  exact ⟨hu.mono (by decide),c.diameter (by decide)⟩

#print axioms ColumnBound.center_across
#print axioms TwoLayers.cluster
#print axioms TwoLayers.cluster_pairs
#print axioms TwoLayers.cluster_lone
#print axioms TwoLayers.clustered
#print axioms Clustered.fit
#print axioms Clustered.bounds

end Kourovka.«20.12»

/-!
## Improving the radius for the mixed marking
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem WideGap.halves (gap : WideGap x y 2 P Q) : HalfApart x y y P Q := by
  have k : WideGap y x (0+2) P Q := fun _ i _ j h => gap _ i _ j h.swap
  have l := k.layer.disjoint
  rw [show ({1,y,x} : Finset G) = {1,x,y} by ext z;simp [or_comm]] at l
  exact ⟨(show WideGap x y (0+2) P Q from gap).layer.disjoint,l⟩

theorem ColumnBound.touch (p : ColumnBound x y r P) (q : ColumnBound x y s Q)
    (h : ¬ WideGap x y n P Q) : ColumnBound x y (r+n+s) (P ∪ Q) := by
  unfold WideGap at h
  push Not at h
  obtain ⟨i,hi,j,hj,k⟩ := h
  exact p.join q hi hj k

theorem ColumnBound.by_lone (p : ColumnBound x y r P)
    (h : ¬ WideGap x y n P {w}) : InRange x y (r+n) P w := by
  unfold WideGap at h
  push Not at h
  obtain ⟨i,hi,j,hj,k⟩ := h
  rw [mem_singleton.mp hj] at k
  exact fun _ hp => (p _ hp _ hi).trans k

theorem RowGrid.center_last (d : RowGrid x y z u C) (hu : Reach x y n u 1)
    (eq : C = P ∪ Q) (p : ColumnBound x y r P) (q : ColumnBound x y s Q)
    (ne : Q.Nonempty) (le : #Q ≤ 3) (rs : r ≤ m) (ss : s ≤ m) (l : r+n+2+s ≤ 2*m) :
    ∃ e, InRange x y m C e := by
  obtain ⟨j,hj,i,hi,h⟩ := d.crossing hu (by rw [eq,union_comm] : C = Q ∪ P) ne le
  rw [eq]
  exact p.center_across q hi hj h.symm rs ss (by omega)

theorem RowGrid.small_shift (d : RowGrid x y z u C) (hu : Reach x y 2 u 1)
    (eq : C = P ∪ Q ∪ {w}) (p : Paired x y a P) (q : Paired x y b Q) :
    ∃ e, InRange x y 6 C e := by
  obtain ⟨i,hi,j,hj,h⟩ := d.crossing hu (by rw [eq,union_assoc] : C = P ∪ (Q ∪ {w}))
    ⟨a,p.mem⟩ (p.le.trans (by decide))
  rcases mem_union.mp hj with g|g
  · have bound : ColumnBound x y 6 (P ∪ Q) := p.diameter.join q.diameter hi g h
    exact d.center_last hu eq bound ((InRange.singleton _ _ _).diameter (by decide : 0+0 ≤ 0))
      (by simp) (by simp) (by decide) (by decide) (by decide)
  have bound : ColumnBound x y 5 (P ∪ {w}) := p.diameter.join
    ((InRange.singleton _ _ _).diameter (by decide : 0+0 ≤ 0)) hi g h
  exact d.center_last hu (by rw [eq,union_assoc,union_assoc,union_comm Q] : C = P ∪ {w} ∪ Q)
    bound q.diameter ⟨b,q.mem⟩ (q.le.trans (by decide)) (by decide) (by decide) (by decide)

theorem MixedRows.pair_gap (d : MixedRows x y u C) (dir : Directions x y)
    (ends : PairedEnds x y C) (size : #C = 5) (out : ¬ Reach x y 2 u 1)
    (eq : C = ratioPair x y a ∪ (ratioPair x y b ∪ {w})) :
    ¬ WideGap x y 2 (ratioPair x y a) (ratioPair x y b ∪ {w}) := by
  intro gap
  have lower := dir.pair_three_total d.up eq gap.halves.total
  have inv : ¬ Reach y x 2 u⁻¹ 1 := fun h => out (by simpa using h.swap.inv)
  have upper := d.sum_from_active ends (d.live_far out) (d.swap.live_far inv)
  obtain ⟨n,k,v⟩ := dir.pair_three_savings d.up size eq
  omega

#print axioms WideGap.halves
#print axioms ColumnBound.touch
#print axioms ColumnBound.by_lone
#print axioms RowGrid.center_last
#print axioms RowGrid.small_shift
#print axioms MixedRows.pair_gap

end Kourovka.«20.12»

/-!
## A common bound for the three normalized grids
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem MixedRows.clustered (d : MixedRows x y u C) (dir : Directions x y)
    (ends : PairedEnds x y C) (size : #C = 5)
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) :
    Clustered x y u C := by
  have p : Paired x y a (ratioPair x y a) := .inr rfl
  have q : Paired x y b (ratioPair x y b) := .inr rfl
  by_cases hu : Reach x y 2 u 1
  · exact .inr ⟨hu.mono (by decide),d.row_grid.small_shift hu eq p q⟩
  have one := (InRange.singleton x y w).diameter (by decide : 0+0 ≤ 0)
  by_cases gap : WideGap x y 2 (ratioPair x y a) (ratioPair x y b)
  · have l := d.pair_gap dir ends size hu
      (by rw [eq,union_assoc] : C = ratioPair x y a ∪ (ratioPair x y b ∪ {w}))
    have k := d.pair_gap dir ends size hu
      (by rw [eq,union_comm (ratioPair x y a),union_assoc] :
        C = ratioPair x y b ∪ (ratioPair x y a ∪ {w}))
    have left := p.diameter.by_lone (w := w) (n := 2) (fun h => l (gap.combine h))
    have right := q.diameter.by_lone (w := w) (n := 2) (fun h => k (gap.symm.combine h))
    have r : InRange x y 3 C w := by
      rw [eq]
      exact (left.join right).join ((InRange.singleton _ _ _).widen (by decide))
    exact .inl ⟨d.radius (r.diameter (by decide : 3+3 ≤ 6)),w,r.widen (by decide)⟩
  have bound : ColumnBound x y 4 (ratioPair x y a ∪ ratioPair x y b) :=
    p.diameter.touch q.diameter gap
  by_cases far : WideGap x y 2 (ratioPair x y a ∪ ratioPair x y b) {w}
  · have cross := d.cross_four dir size eq far.halves
    have near : Reach x y 6 u 1 := by_contra (fun out => cross (bound.far out))
    exact .inr ⟨near,d.row_grid.center_last near eq bound one
      (by simp) (by simp) (by decide) (by decide) (by decide)⟩
  have all : ColumnBound x y 6 C := by rw [eq];exact bound.touch one far
  unfold WideGap at far
  push Not at far
  obtain ⟨i,hi,j,hj,k⟩ := far
  refine .inl ⟨d.radius all,?_⟩
  rw [eq]
  exact bound.center_across one hi hj k (by decide) (by decide) (by decide)

theorem cluster_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Clustered x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  apply d.clustered (directions_85 h2 g) (paired_85 _ _ _ _) g.cols (a := 1) (b := v) (w := w)
  ext i
  simp only [ratioPair,mem_union,mem_insert,mem_singleton,mul_one]
  tauto

theorem repeated_cluster (h2 : HasUniqueNProd 2 G)
    (g : MarkedWords x y x 1 i u v w) (hy : Beyond x y) (hi : i = 1 ∨ i = x) :
    Clustered x y u {1,y⁻¹*1,v,y⁻¹*i*v,w} := by
  have d : TwoLayers x y u {1,y⁻¹*1,v,y⁻¹*i*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  have p : Paired x y 1 {1,y⁻¹*1} := .inl rfl
  have q : Paired x y v {v,y⁻¹*i*v} := by
    rcases hi with h|h
    · exact .inl (by rw [h,mul_one])
    exact .inr (by rw [h])
  apply d.clustered hy _ p q g.cols (w := w)
  ext t
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem cluster_71 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y x 1 1 u v w) :
    Clustered x y u {1,y⁻¹*1,v,y⁻¹*1*v,w} :=
  repeated_cluster h2 g (g.internal h2 (middle_x _ _) (inside_71 h2 g)).beyond (.inl rfl)

theorem cluster_72 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y x 1 x u v w) :
    Clustered x y u {1,y⁻¹*1,v,y⁻¹*x*v,w} :=
  repeated_cluster h2 g (g.internal h2 (middle_x _ _) (inside_72 h2 g)).beyond (.inr rfl)

#print axioms MixedRows.clustered
#print axioms cluster_85
#print axioms repeated_cluster
#print axioms cluster_71
#print axioms cluster_72

end Kourovka.«20.12»

/-!
## Short normalized obstructions for both orientations
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

structure ShortGrid (x y u v w : G) : Prop extends InternalGrid x y u v w where
  row_bound : u ∈ ratioSteps x y ^ 8
  second_bound : v ∈ ratioSteps x y ^ 12
  last_bound : w ∈ ratioSteps x y ^ 12
  ball : Fitted x y 10

theorem MarkedWords.short_grid (g : MarkedWords x y z i j u v w)
    (h2 : HasUniqueNProd 2 G) (int : InternalGrid x y u v w)
    (hz : z ∈ ({1,x,y} : Finset G)) (h : Clustered x y u {1,y⁻¹*i,v,y⁻¹*j*v,w}) :
    ShortGrid x y u v w := by
  obtain ⟨hu,rad⟩ := h.bounds
  refine ⟨int,reach_unit.mp hu,reach_unit.mp (rad v (by simp) 1 (by simp)),
    reach_unit.mp (rad w (by simp) 1 (by simp)),h2,g.middle,?_⟩
  obtain ⟨t,e,k⟩ := h.fit hz
  have bad := move_bad g.bad t 1 1 e
  rw [show move 1 1 ({1,x,y} : Finset G) = {1,x,y} by simp [move]] at bad
  refine ⟨_,_,bad,(move_card _ _ _).trans g.rows,?_,k⟩
  exact card_pos.mp (by rw [move_card,g.cols];decide)

theorem normal_short_435 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    ∃ x y u v w : G, ShortGrid x y u v w ∧
      (MarkedWords x y x 1 1 u v w ∨ MarkedWords x y x 1 x u v w ∨
        MarkedWords x y y x x u v w) := by
  obtain ⟨x,y,u,v,w,k,g|g|g⟩ := normal_internal_435 h2 bad ca cb cc
  · exact ⟨x,y,u,v,w,g.short_grid h2 k (by simp) (cluster_71 h2 g),.inl g⟩
  · exact ⟨x,y,u,v,w,g.short_grid h2 k (by simp) (cluster_72 h2 g),.inr (.inl g)⟩
  exact ⟨x,y,u,v,w,g.short_grid h2 k (by simp) (cluster_85 h2 g),.inr (.inr g)⟩

theorem reduce_short_435 (h2 : HasUniqueNProd 2 G)
    (case71 : ∀ x y u v w : G, ShortGrid x y u v w → ¬ MarkedWords x y x 1 1 u v w)
    (case72 : ∀ x y u v w : G, ShortGrid x y u v w → ¬ MarkedWords x y x 1 x u v w)
    (case85 : ∀ x y u v w : G, ShortGrid x y u v w → ¬ MarkedWords x y y x x u v w)
    (V : Fin 3 → Finset G) (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g := by
  apply reduce_internal_435 h2 _ _ _ V cb ends
  · exact fun x y u v w k g => case71 x y u v w (g.short_grid h2 k (by simp) (cluster_71 h2 g)) g
  · exact fun x y u v w k g => case72 x y u v w (g.short_grid h2 k (by simp) (cluster_72 h2 g)) g
  exact fun x y u v w k g => case85 x y u v w (g.short_grid h2 k (by simp) (cluster_85 h2 g)) g

theorem ShortGrid.abelianization (k : ShortGrid x y u v w) :
    Finite (Group.Abelianization (middleGroup x y)) ∧
      Nat.card (Group.Abelianization (middleGroup x y)) ≤ 400 :=
  k.ball.abelian_quotient Group.Abelianization.of (Group.Abelianization.surjective_of _)

theorem ShortGrid.det (k : ShortGrid x y u v w) :
    ∃ a b c d : ℤ, ExpWord x y 20 a b ∧ ExpWord x y 20 c d ∧
      1 ≤ a*d-b*c ∧ a*d-b*c ≤ 400 := k.ball.determinant

variable {H : Type*} [Group H] [DecidableEq H] {f : G → H}

theorem ShortGrid.table (k : ShortGrid x y u v w) (h3 : HasUniqueNProd 3 H)
    (l : TableMap (ratioSteps x y ^ 7) f) : f x = 1 ∧ f y = 1 :=
  k.ball.table (by decide : 10+10 ≤ 7+7+7) h3 l

theorem local_table_435 (h2 : HasUniqueNProd 2 G) (h3 : HasUniqueNProd 3 H)
    (test : ∀ x y : G, Beyond x y → ¬ LeftFoelner (middleGroup x y) →
      ∃ f : G → H, TableMap (ratioSteps x y ^ 7) f ∧ (f x ≠ 1 ∨ f y ≠ 1))
    (V : Fin 3 → Finset G) (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g := by
  have none (x y u v w : G) (k : ShortGrid x y u v w) : False := by
    obtain ⟨f,l,e⟩ := test x y k.beyond k.expands
    obtain ⟨r,s⟩ := k.table h3 l
    exact e.elim (fun h => h r) (fun h => h s)
  exact reduce_short_435 h2 (fun _ _ _ _ _ k _ => none _ _ _ _ _ k)
    (fun _ _ _ _ _ k _ => none _ _ _ _ _ k) (fun _ _ _ _ _ k _ => none _ _ _ _ _ k) V cb ends

#print axioms MarkedWords.short_grid
#print axioms normal_short_435
#print axioms reduce_short_435
#print axioms ShortGrid.abelianization
#print axioms ShortGrid.det
#print axioms ShortGrid.table
#print axioms local_table_435

end Kourovka.«20.12»
