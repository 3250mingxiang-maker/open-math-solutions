/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import abelian_bounds
public import outside85

@[expose] public section

/-!
## A local separation theorem for two row layers
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

def WideGap (x y : G) (n : ℕ) (P Q : Finset G) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, ¬ Reach x y n i j

theorem WideGap.symm (gap : WideGap x y n P Q) : WideGap x y n Q P :=
  fun _ i _ j k => gap _ j _ i k.symm

theorem WideGap.weaken (gap : WideGap x y n P Q) (le : r ≤ n) : WideGap x y r P Q :=
  fun _ i _ j k => gap _ i _ j (k.mono le)

theorem WideGap.combine (gap : WideGap x y n P Q) (more : WideGap x y n P D) :
    WideGap x y n P (Q ∪ D) :=
  fun _ i _ j => (mem_union.mp j).elim (gap _ i _) (more _ i _)

theorem ColumnBound.join (p : ColumnBound x y r P) (q : ColumnBound x y s Q)
    (hi : i ∈ P) (hj : j ∈ Q) (near : Reach x y n i j) :
    ColumnBound x y (r+n+s) (P ∪ Q) := by
  have l : ColumnBound x y (r+n+s) P := fun a ha b hb => (p a ha b hb).mono (by omega)
  have k : ColumnBound x y (r+n+s) Q := fun a ha b hb => (q a ha b hb).mono (by omega)
  apply l.union k
  intro a ha b hb
  exact ((p a ha i hi).trans near).trans (q j hj b hb)

theorem ColumnBound.layer (p : ColumnBound x y r P) :
    ColumnBound x y (r+2) (({1,x⁻¹} : Finset G)*{1,x,y}*P) := by
  intro a ha b hb
  obtain ⟨s,hs,c,hc,rfl⟩ := mem_mul.mp ha
  obtain ⟨t,ht,d,hd,rfl⟩ := mem_mul.mp hb
  have l : Reach x y 1 (s*c) c := by
    simpa using (half_step (x := x) (y := y) (i := x) (by simp) hs).shift c
  have k : Reach x y 1 (t*d) d := by
    simpa using (half_step (x := x) (y := y) (i := x) (by simp) ht).shift d
  exact ((l.trans (p c hc d hd)).trans k.symm).mono (by omega)

theorem WideGap.layer (h : WideGap x y (n+2) P Q) :
    WideGap x y n (({1,x⁻¹} : Finset G)*{1,x,y}*P) (({1,x⁻¹} : Finset G)*{1,x,y}*Q) := by
  intro a ha b hb near
  obtain ⟨s,hs,c,hc,rfl⟩ := mem_mul.mp ha
  obtain ⟨t,ht,d,hd,rfl⟩ := mem_mul.mp hb
  have l : Reach x y 1 (s*c) c := by
    simpa using (half_step (x := x) (y := y) (i := x) (by simp) hs).shift c
  have k : Reach x y 1 (t*d) d := by
    simpa using (half_step (x := x) (y := y) (i := x) (by simp) ht).shift d
  exact h _ hc _ hd (((l.symm.trans near).trans k).mono (by omega))

theorem WideGap.disjoint (gap : WideGap x y n P Q) : Disjoint P Q :=
  disjoint_left.mpr fun a h k => gap _ h _ k (Reach.refl a)

theorem Reach.delta (h : Reach x y n (u*p) p) : Reach x y n u 1 := by
  simpa only [Reach,mul_inv_cancel_right,inv_one,mul_one] using h

theorem TwoLayers.radius (d : TwoLayers x y u C) (k : ColumnBound x y r C) :
    Reach x y (r+2) u 1 := by
  obtain ⟨p,hp⟩ := (commutative_left d.up (by simp : ({1,x⁻¹} : Finset G).Nonempty)
    (by simp : ({1,x,y} : Finset G).Nonempty) d.last (comm_pair _)).at_output
  exact (k.layer _ (hp.neighbors d.split).2 _ hp.mem).delta

theorem TwoLayers.exit (d : TwoLayers x y u C) (eq : C = P ∪ Q)
    (apart : Disjoint (fiveGrid x y*P) (fiveGrid x y*Q)) (size : ColumnBound x y r P)
    (out : ¬ Reach x y (r+2) u 1) : Across {1,x⁻¹} {1,x,y} P Q u := by
  rw [← five_grid] at apart
  intro p one
  have full : SingleAt {1,x⁻¹} {1,x,y} C p := by
    rw [eq]
    apply one.extend subset_union_left
    intro a ha t ht k
    exact (mem_union.mp ht).resolve_right fun h =>
      disjoint_left.mp apart one.mem (by rw [← k]; exact mul_mem_mul ha h)
  obtain ⟨back,fwd⟩ := full.neighbors d.split
  rw [eq,mul_union] at back fwd
  refine ⟨(mem_union.mp back).resolve_left ?_,(mem_union.mp fwd).resolve_left ?_⟩
  · intro t
    exact out (by simpa using (size.layer _ t _ one.mem).delta.inv)
  exact fun t => out (size.layer _ t _ one.mem).delta

#print axioms WideGap.symm
#print axioms WideGap.weaken
#print axioms WideGap.combine
#print axioms ColumnBound.join
#print axioms ColumnBound.layer
#print axioms WideGap.layer
#print axioms WideGap.disjoint
#print axioms Reach.delta
#print axioms TwoLayers.radius
#print axioms TwoLayers.exit

end Kourovka.«20.12»

/-!
## A count forcing consecutive translates
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem run_exit_from (h : ¬ ∀ j ≤ m, u^j*p ∈ D) (hp : p ∈ D) :
    ∃ j < m, u^j*p ∈ D \ returns u D := by
  induction m generalizing p with
  | zero => exact (h (fun i hi => by simp [Nat.eq_zero_of_le_zero hi,hp])).elim
  | succ m ih =>
    by_cases hit : u*p ∈ D
    · have off : ¬ ∀ j ≤ m, u^j*(u*p) ∈ D := by
        intro hh
        apply h
        intro i hi
        cases i with
        | zero => simpa
        | succ j => rw [pow_succ,mul_assoc];exact hh j (by omega)
      obtain ⟨j,hj,exit⟩ := ih off hit
      exact ⟨j+1,by omega,by rwa [pow_succ,mul_assoc]⟩
    refine ⟨0,by omega,?_⟩
    rw [pow_zero,one_mul]
    exact mem_sdiff.mpr ⟨hp,fun a => hit (mem_returns.mp a).2⟩

theorem run_count (h : ¬ LeftRun D u m) :
    #D ≤ m*(#D - #(returns u D)) := by
  let f : ℕ × G → G := fun t => (u^t.1)⁻¹*t.2
  have sub : D ⊆ (range m ×ˢ (D \ returns u D)).image f := by
    intro p hp
    obtain ⟨j,hj,exit⟩ := run_exit_from (u := u) (m := m) (fun r => h ⟨p,r⟩) hp
    exact mem_image.mpr ⟨(j,u^j*p),mem_product.mpr ⟨mem_range.mpr hj,exit⟩,inv_mul_cancel_left _ _⟩
  simpa only [card_product,card_range,returns,card_sdiff_of_subset (filter_subset _ _)]
    using (card_le_card sub).trans card_image_le

def RunDensity (L B C : Finset G) (m : ℕ) : Prop :=
  (m-2) * #(L*B*C) < m * #(singles L B C)

theorem RunDensity.run (d : RunDensity L B C m)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C) (hm : 2 ≤ m) :
    LeftRun (L*B*C) u m := by
  by_contra no
  apply Nat.not_le.mpr d
  obtain ⟨E,e,h⟩ := returns_interior (singles_sub (L := L) (B := B) (C := C))
    (fun _ hp => (mem_singles.mp hp).neighbors bad)
  have a : #(singles L B C) + 2 * (#E - #(returns u E)) ≤ #E := by
    have := returns_le u E
    omega
  have b := Nat.mul_le_mul_left m a
  rw [Nat.mul_add,mul_left_comm m 2] at b
  have out : ¬ LeftRun E u m := fun ⟨p,hp⟩ => no ⟨p,fun j hj => e (hp j hj)⟩
  have c := Nat.mul_le_mul_left 2 (run_count out)
  have eq : (m-2)*#E + 2*#E = m*#E := by rw [← add_mul,Nat.sub_add_cancel hm]
  exact le_trans (b := (m-2)*#E) (by omega) (Nat.mul_le_mul_left _ (card_le_card e))

theorem Deficit.dense (d : Deficit L B C t m) (hm : 2 ≤ m) : RunDensity L B C m := by
  obtain ⟨E,one,lt⟩ := d
  have sub : L*B*C ⊆ singles L B C ∪ E := by
    intro p hp
    by_cases e : p ∈ E
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_singles.mpr (one _ hp e))
  have le := Nat.mul_le_mul_left m ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.mul_add] at le
  have eq : (m-2)*#(L*B*C) + 2*#(L*B*C) = m*#(L*B*C) := by
    rw [← add_mul,Nat.sub_add_cancel hm]
  unfold RunDensity
  omega

theorem RunDensity.union (l : RunDensity L B P m) (k : RunDensity L B Q m)
    (apart : Disjoint (L*B*P) (L*B*Q)) : RunDensity L B (P ∪ Q) m := by
  unfold RunDensity at *
  rw [mul_union,card_union_of_disjoint apart,Nat.mul_add]
  apply lt_of_lt_of_le (Nat.add_lt_add l k)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (singles_separate apart)

#print axioms run_exit_from
#print axioms run_count
#print axioms RunDensity.run
#print axioms Deficit.dense
#print axioms RunDensity.union

end Kourovka.«20.12»

/-!
## Repeated packet visits along a run
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

omit [DecidableEq G] in
theorem LeftRun.revisit (h : LeftRun D u m) {R : G → G → Prop}
    (size : #P ≤ m) (cover : ∀ p ∈ D, ∃ a ∈ P, R p a) :
    ∃ j, 0 < j ∧ j ≤ m ∧ ∃ p ∈ D, u^j*p ∈ D ∧ ∃ a ∈ P, R p a ∧ R (u^j*p) a := by
  obtain ⟨g,run⟩ := h
  have hit (i : ℕ) (hi : i ≤ m) := cover _ (run i hi)
  choose! f hf within using hit
  have lt : #P < #(range (m+1)) := by rw [card_range];omega
  obtain ⟨i,hi,j,hj,n,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := f)
    lt (fun i hi => hf i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have step {i j : ℕ} (hj : j ∈ range (m+1)) (ij : i < j) (eq : f i = f j) :
      ∃ k, 0 < k ∧ k ≤ m ∧ ∃ p ∈ D, u^k*p ∈ D ∧ ∃ a ∈ P, R p a ∧ R (u^k*p) a := by
    have jm := Nat.le_of_lt_succ (mem_range.mp hj)
    have im := ij.le.trans jm
    refine ⟨j-i,by omega,by omega,_,run i im,?_⟩
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ij.le]
    exact ⟨run j jm,_,hf i im,within i im,by rw [eq];exact within j jm⟩
  rcases Nat.lt_or_gt_of_ne n with a|a
  · exact step hj a e
  exact step hi a e.symm

theorem LeftRun.short (h : LeftRun D u m) (size : #P ≤ m)
    (cover : ∀ p ∈ D, ∃ a ∈ P, Reach x y r p a) :
    ∃ j, 0 < j ∧ j ≤ m ∧ Reach x y (r+r) (u^j) 1 := by
  obtain ⟨j,lo,hi,p,_,_,a,_,l,k⟩ := h.revisit size cover
  exact ⟨j,lo,hi,(k.trans l.symm).delta⟩

omit [DecidableEq G] in
theorem LeftRun.power_in (h : LeftRun D u m) {J : Subgroup G} (size : #P ≤ m)
    (cover : ∀ p ∈ D, ∃ a ∈ P, p*a⁻¹ ∈ J) :
    ∃ j, 0 < j ∧ j ≤ m ∧ u^j ∈ J := by
  obtain ⟨j,lo,hi,p,_,_,a,_,l,k⟩ := h.revisit (R := fun p a => p*a⁻¹ ∈ J) size cover
  have r := J.mul_mem k (J.inv_mem l)
  rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right,mul_inv_cancel_right] at r
  exact ⟨j,lo,hi,r⟩

#print axioms LeftRun.revisit
#print axioms LeftRun.short
#print axioms LeftRun.power_in

end Kourovka.«20.12»

/-!
## A two-set bound for occupied cyclic cosets
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

/-- The right cosets of the subgroup J which meet a given finite set. -/
noncomputable def sites (J : Subgroup G) (D : Finset G) : Finset (Set G) := by
  classical
  exact D.image (position J)

variable {J : Subgroup G} {Z : Set G} {E : Finset G}

omit [DecidableEq G] in
theorem mem_sites : Z ∈ sites J D ↔ ∃ p ∈ D, position J p = Z := by
  classical
  exact mem_image

omit [DecidableEq G] in
theorem at_site (J : Subgroup G) (h : p ∈ D) : position J p ∈ sites J D :=
  mem_sites.mpr ⟨_,h,rfl⟩

omit [DecidableEq G] in
theorem sites_mono (J : Subgroup G) (h : P ⊆ D) : sites J P ⊆ sites J D := by
  intro Z hz
  obtain ⟨p,hp,rfl⟩ := mem_sites.mp hz
  exact at_site _ (h hp)

omit [DecidableEq G] in
theorem sites_le (J : Subgroup G) (D : Finset G) : #(sites J D) ≤ #D := by
  classical
  exact card_image_le

omit [DecidableEq G] in
theorem stable_site (h : u ∈ J) (p : G) : position J (u*p) = position J p :=
  position_eq.mpr (by rwa [mul_inv_cancel_right])

theorem sites_return_bound (h2 : HasUniqueNProd 2 G) (un : u ≠ 1) (hu : u ∈ J)
    (D : Finset G) : #(sites J D) ≤ #D - #(returns u D) := by
  classical
  have sub : sites J D ⊆ sites J (D \ returns u D) := by
    intro Z hz
    obtain ⟨p,hp,rfl⟩ := mem_sites.mp hz
    let E := D.filter (fun q => position J q = position J p)
    have ne : E.Nonempty := ⟨_,mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨q,hq,out⟩ := left_exit h2 (inv_ne_one.mpr un) ne
    rw [inv_inv] at out
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    refine mem_sites.mpr ⟨q,mem_sdiff.mpr ⟨hq,?_⟩,eq⟩
    exact fun h => out (mem_filter.mpr ⟨(mem_returns.mp h).2,(stable_site hu q).trans eq⟩)
  simpa only [returns,card_sdiff_of_subset (filter_subset _ _)] using
    (card_le_card sub).trans (sites_le _ _)

theorem sites_charge (J : Subgroup G) (P E : Finset G) :
    #(sites J P) ≤ #(sites J E) + #(P \ E) := by
  classical
  have sub : sites J P ⊆ sites J E ∪ sites J (P \ E) := by
    intro Z hz
    obtain ⟨p,hp,rfl⟩ := mem_sites.mp hz
    by_cases e : p ∈ E
    · exact mem_union_left _ (at_site _ e)
    exact mem_union_right _ (at_site _ (mem_sdiff.mpr ⟨hp,e⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (sites_le _ _)))

theorem two_site_cost (h2 : HasUniqueNProd 2 G) (un : u ≠ 1) (hu : u ∈ J)
    (inside : A ⊆ D) (step : ∀ p ∈ A, u⁻¹*p ∈ D ∧ u*p ∈ D)
    (sub : P ⊆ D) (other : Q ⊆ D) (apart : Disjoint P Q) :
    #A + #(sites J P) + #(sites J Q) ≤ #D := by
  obtain ⟨E,e,h⟩ := returns_interior inside step
  have l := sites_return_bound h2 un hu E
  have h1 := sites_charge J P E
  have h2' := sites_charge J Q E
  have k : (P \ E) ∪ (Q \ E) ⊆ D \ E :=
    union_subset (sdiff_subset_sdiff sub (Subset.refl E))
      (sdiff_subset_sdiff other (Subset.refl E))
  have s := card_le_card k
  rw [card_union_of_disjoint (apart.mono sdiff_subset sdiff_subset),card_sdiff_of_subset e] at s
  have incl := card_le_card e
  have := returns_le u E
  omega

theorem two_site_singles (h2 : HasUniqueNProd 2 G) (un : u ≠ 1) (hu : u ∈ J)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (sub : P ⊆ L*B*C) (other : Q ⊆ L*B*C) (apart : Disjoint P Q) :
    #(singles L B C) + #(sites J P) + #(sites J Q) ≤ #(L*B*C) :=
  two_site_cost h2 un hu singles_sub (fun _ h => (mem_singles.mp h).neighbors bad) sub other apart

#print axioms mem_sites
#print axioms at_site
#print axioms sites_mono
#print axioms sites_le
#print axioms stable_site
#print axioms sites_return_bound
#print axioms sites_charge
#print axioms two_site_cost
#print axioms two_site_singles

end Kourovka.«20.12»

/-!
## Growth of occupied cosets in a direction forced by a row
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

omit [DecidableEq G] in
theorem site_covered : position J a ∈ sites J P ↔ covered J P a := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := mem_sites.mp h
    exact ⟨b,hb,position_eq.mp e.symm⟩
  rintro ⟨b,hb,e⟩
  exact mem_sites.mpr ⟨b,hb,(position_eq.mpr e).symm⟩

omit [DecidableEq G] in
theorem closed_site_power (step : ∀ a ∈ P, position J (a*z) ∈ sites J P)
    (ha : position J a ∈ sites J P) (n : ℕ) : position J (a*z^n) ∈ sites J P := by
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨b,hb,e⟩ := mem_sites.mp ih
    rw [pow_succ,← mul_assoc,← right_position,← e,right_position]
    exact step b hb

omit [DecidableEq G] in
theorem closed_site_period (step : ∀ a ∈ P, position J (a*z) ∈ sites J P)
    (ha : position J a ∈ sites J P) : ∃ d : ℕ, 0 < d ∧ a*z^d*a⁻¹ ∈ J := by
  by_contra! no
  obtain ⟨k,_,out⟩ := ray_escapes no P
  exact out (site_covered.mp (closed_site_power step ha k))

theorem TurnList.expand_sites (l : TurnList L z) (origins : sites J L ⊆ sites J P)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (amen : LeftFoelner J) :
    ∃ a ∈ P, position J (a*z) ∉ sites J P := by
  by_contra! stay
  exact l.no_periods h2 hz (fun _ ha => closed_site_period stay (origins (at_site _ ha))) amen

theorem Isolates.noncommuting (h : Isolates A) : ¬ CommutingSet A := by
  intro comm
  obtain ⟨D,ne,_,_,mov⟩ := commuting_box comm
  obtain ⟨p,hp,s,hs,no⟩ := h _ ne
  rcases mov _ hp _ hs with f|f
  · exact one_ne_zero (no 1 (by simpa using f))
  have := no (-1) (by simpa using f)
  omega

omit [DecidableEq G] in
theorem cyclic_commute (hi : i ∈ Subgroup.zpowers u) (hj : j ∈ Subgroup.zpowers u) :
    Commute i j := by
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hi
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hj
  exact ((Commute.refl u).zpow_left m).zpow_right n

theorem TurnList.expand_cyclic (l : TurnList L z)
    (origins : sites (Subgroup.zpowers u) L ⊆ sites (Subgroup.zpowers u) P) :
    ∃ a ∈ P, position (Subgroup.zpowers u) (a*z) ∉ sites (Subgroup.zpowers u) P := by
  by_contra! stay
  obtain ⟨m,hm,all⟩ := common_period
    (L := L) (fun _ ha => closed_site_period stay (origins (at_site _ ha)))
  apply (l m hm).noncommuting
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact cyclic_commute (all a ha) (all b hb)

theorem SuffixStar.grow_cyclic (h : SuffixStar B C i j)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ha : A.Nonempty)
    (hb : B.Nonempty) (ij : i ≠ j)
    (origins : sites (Subgroup.zpowers u) A ⊆ sites (Subgroup.zpowers u) P) :
    ∃ a ∈ P, position (Subgroup.zpowers u) (a*(i*j⁻¹)) ∉ sites (Subgroup.zpowers u) P := by
  obtain ⟨L,sub,_,turn⟩ := h.first_turns h2 bad ha hb ij
  exact turn.expand_cyclic ((sites_mono _ sub).trans origins)

#print axioms site_covered
#print axioms closed_site_power
#print axioms closed_site_period
#print axioms TurnList.expand_sites
#print axioms Isolates.noncommuting
#print axioms cyclic_commute
#print axioms TurnList.expand_cyclic
#print axioms SuffixStar.grow_cyclic

end Kourovka.«20.12»

/-!
## A lower bound of four for a paired block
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

theorem sites_band (J : Subgroup G) (D : Finset G) (v : G) :
    #(sites J (band D v)) = #(sites J D) := by
  classical
  have eq : sites J (band D v) = (sites J D).image (rightPerm v) := by
    ext Z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_sites.mp h
      obtain ⟨q,hq,rfl⟩ := mem_band.mp hp
      exact mem_image.mpr ⟨_,at_site _ hq,right_position _ _ _⟩
    intro h
    obtain ⟨V,hV,rfl⟩ := mem_image.mp h
    obtain ⟨p,hp,rfl⟩ := mem_sites.mp hV
    rw [right_position]
    exact at_site _ (mem_image_of_mem _ hp)
  rw [eq,card_image_of_injective _ (rightPerm v).injective]

omit [DecidableEq G] in
theorem separate_sites (h : ApartColumns J P Q) : Disjoint (sites J P) (sites J Q) := by
  apply disjoint_left.mpr
  intro Z l k
  obtain ⟨a,ha,rfl⟩ := mem_sites.mp l
  obtain ⟨b,hb,e⟩ := mem_sites.mp k
  exact h _ ha _ hb (position_eq.mp e)

omit [DecidableEq G] in
theorem two_site_lower (h : ApartColumns J P Q) (l : P ⊆ D) (k : Q ⊆ D) :
    #(sites J P) + #(sites J Q) ≤ #(sites J D) := by
  classical
  rw [← card_union_of_disjoint (separate_sites h)]
  exact card_le_card (union_subset (sites_mono _ l) (sites_mono _ k))

theorem TwoLayers.axis_gap (d : TwoLayers x y u C) :
    x ∉ Subgroup.zpowers u ∧ x⁻¹ ∉ Subgroup.zpowers u := by
  have ne : x ∉ Subgroup.zpowers u := fun h =>
    d.not_commute (cyclic_commute (Subgroup.mem_zpowers _) h)
  exact ⟨ne,fun h => ne (by simpa using (Subgroup.zpowers u).inv_mem h)⟩

theorem axis_cover (x u : G) :
    sites (Subgroup.zpowers u) {1,x⁻¹,u,u*x⁻¹} ⊆ sites (Subgroup.zpowers u) (axisThree x) := by
  intro Z hz
  obtain ⟨a,ha,rfl⟩ := mem_sites.mp hz
  have one := at_site (Subgroup.zpowers u) (show (1 : G) ∈ axisThree x by simp [axisThree])
  have two := at_site (Subgroup.zpowers u) (show x⁻¹ ∈ axisThree x by simp [axisThree])
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with h|h|h|h <;> rw [h]
  · exact one
  · exact two
  · rw [show position (Subgroup.zpowers u) u = position (Subgroup.zpowers u) 1 by
      simpa using stable_site (Subgroup.mem_zpowers u) 1]
    exact one
  rw [stable_site (Subgroup.mem_zpowers u)]
  exact two

theorem TwoLayers.two_axis_sites (d : TwoLayers x y u C) :
    2 ≤ #(sites (Subgroup.zpowers u) (axisThree x)) := by
  classical
  have ne : position (Subgroup.zpowers u) x ≠ position (Subgroup.zpowers u) 1 :=
    fun e => d.axis_gap.1 (by simpa using position_eq.mp e)
  have sub : ({position (Subgroup.zpowers u) x,position (Subgroup.zpowers u) 1} : Finset _) ⊆
      sites (Subgroup.zpowers u) (axisThree x) := by
    intro Z hz
    rcases mem_insert.mp hz with h|h
    · rw [h]
      exact at_site _ (by simp [axisThree])
    rw [mem_singleton.mp h]
    exact at_site _ (by simp [axisThree])
  simpa [ne] using card_le_card sub

theorem TwoLayers.axis_sites (d : TwoLayers x y u C) (hx : x^2 ∉ Subgroup.zpowers u) :
    #(sites (Subgroup.zpowers u) (axisThree x)) = 3 := by
  classical
  have ne : position (Subgroup.zpowers u) x ≠ position (Subgroup.zpowers u) x⁻¹ :=
    fun e => hx (by simpa [pow_two] using position_eq.mp e)
  have a : position (Subgroup.zpowers u) 1 ≠ position (Subgroup.zpowers u) x :=
    fun e => d.axis_gap.1 (by simpa using position_eq.mp e.symm)
  have b : position (Subgroup.zpowers u) 1 ≠ position (Subgroup.zpowers u) x⁻¹ :=
    fun e => d.axis_gap.2 (by simpa using position_eq.mp e.symm)
  simp [sites,axisThree,ne,a,b]

theorem TwoLayers.pair_sites (d : TwoLayers x y u C) (hy : Beyond x y)
    (star : SuffixStar {1,x,y} C 1 y) : 4 ≤ #(sites (Subgroup.zpowers u) (pairGrid x y)) := by
  let J := Subgroup.zpowers u
  have left : axisThree x ⊆ pairGrid x y := by rw [pairGrid,five_bands];simp
  have right : band (axisThree x) y⁻¹ ⊆ pairGrid x y := by
    rw [pairGrid,grid_last]
    exact subset_union_left.trans subset_union_right
  by_cases sx : x^2 ∈ J
  · have sub : J ≤ powerGroup x := by
      intro t ht
      exact PowerRatio.mem (.inl (cyclic_commute sx ht).eq) (by decide) (by decide)
    have sep : ApartColumns J (axisThree x) (band (axisThree x) y⁻¹) := by
      intro i hi j hj v
      have z := (powerGroup x).mul_mem (sub v) (cyclic_axis (axis_sub x _ hi))
      rw [inv_mul_cancel_right] at z
      exact off_band (fun p hp => cyclic_axis (axis_sub x p hp)) hy.flip j hj z
    have h := two_site_lower sep left right
    rw [sites_band] at h
    have l : 2 ≤ #(sites J (axisThree x)) := d.two_axis_sites
    exact (Nat.add_le_add l l).trans h
  obtain ⟨a,ha,out⟩ := star.grow_cyclic d.up d.bad (by simp) (by simp) d.yne.symm (axis_cover x u)
  rw [one_mul] at out
  have tight : sites J (axisThree x) ⊂ sites J (pairGrid x y) :=
    ⟨sites_mono _ left,fun back => out (back (at_site _ (right (mem_image_of_mem _ ha))))⟩
  have h := card_lt_card tight
  exact lt_of_eq_of_lt (d.axis_sites sx).symm h

#print axioms sites_band
#print axioms separate_sites
#print axioms two_site_lower
#print axioms TwoLayers.axis_gap
#print axioms axis_cover
#print axioms TwoLayers.two_axis_sites
#print axioms TwoLayers.axis_sites
#print axioms TwoLayers.pair_sites

end Kourovka.«20.12»

/-!
## A prescribed suffix pair in a separated product
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem Multiple.on_one_side (d : Multiple B (P ∪ Q) p) (sep : Disjoint (B*P) (B*Q)) :
    Multiple B P p ∨ Multiple B Q p := by
  obtain ⟨i,hi,c,hc,j,hj,e,he,n,s,t⟩ := d
  have miss (x : G) (hx : x ∈ B) (y : G) (hy : y ∈ P)
      (z : G) (hz : z ∈ B) (w : G) (hw : w ∈ Q) (eq : x*y = z*w) : False :=
    disjoint_left.mp sep (mul_mem_mul hx hy) (by rw [eq];exact mul_mem_mul hz hw)
  rcases mem_union.mp hc with a|a <;> rcases mem_union.mp he with b|b
  · exact .inl ⟨_,hi,_,a,_,hj,_,b,n,s,t⟩
  · exact (miss _ hi _ a _ hj _ b (s.trans t.symm)).elim
  · exact (miss _ hj _ b _ hi _ a (t.trans s.symm)).elim
  exact .inr ⟨_,hi,_,a,_,hj,_,b,n,s,t⟩

omit [Group G] in
theorem two_after_erase (size : #P ≤ 2) (ha : a ∈ P) (hb : b ∈ P)
    (hi : i ∈ P) (ab : a ≠ b) : a = i ∨ b = i := by
  by_contra! out
  have le : #(P.erase i) ≤ 1 := by rw [card_erase_of_mem hi];omega
  exact ab (card_le_one.mp le _ (mem_erase.mpr ⟨out.1,ha⟩) _ (mem_erase.mpr ⟨out.2,hb⟩))

omit [DecidableEq G] in
theorem Multiple.small_uses (d : Multiple B P p) (size : #P ≤ 2)
    (ha : a ∈ P) (sub : P ⊆ C) : Uses B C p a := by
  classical
  obtain ⟨i,hi,c,hc,j,hj,e,he,n,s,t⟩ := d
  have ne : c ≠ e := by rintro rfl;exact n (mul_right_cancel (s.trans t.symm))
  rcases two_after_erase size hc he ha ne with eq|eq
  · exact ⟨sub ha,_,hi,eq ▸ s⟩
  exact ⟨sub ha,_,hj,eq ▸ t⟩

omit [DecidableEq G] in
theorem StraightGrid.inverse_swap (d : StraightGrid x y) : StraightGrid y⁻¹ x⁻¹ := by
  refine ⟨d.up,?_⟩
  rintro z ⟨hy,hx⟩
  exact d.not_cyclic z ⟨by simpa using (Subgroup.zpowers z).inv_mem hx,
    by simpa using (Subgroup.zpowers z).inv_mem hy⟩

theorem StraightGrid.suffix_pair (d : StraightGrid x y)
    (h : Multiple {1,x,y} {a,y⁻¹*a} p) : p = a := by
  have right (t : G) (ht : t ∈ ({a,y⁻¹*a} : Finset G)) :
      a*t⁻¹ ∈ ({1,(y⁻¹)⁻¹} : Finset G) := by
    rcases mem_insert.mp ht with e|e
    · simp [e]
    simp [mem_singleton.mp e]
  have left (t : G) (ht : t ∈ ({1,x,y} : Finset G)) :
      t⁻¹ ∈ ({1,y⁻¹,x⁻¹} : Finset G) := by
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with e|e|e <;> simp [e]
  obtain ⟨i,hi,c,hc,j,hj,e,he,n,s,t⟩ := h
  have ne : a*c⁻¹ ≠ a*e⁻¹ := by
    intro eq
    have ce := inv_injective (mul_left_cancel eq)
    rw [ce] at s
    exact n (mul_right_cancel (s.trans t.symm))
  have v := d.inverse_swap.only (a*p⁻¹)
    ⟨_,right _ hc,_,left _ hi,_,right _ he,_,left _ hj,ne,
      by rw [← s,mul_inv_rev,mul_assoc],by rw [← t,mul_inv_rev,mul_assoc]⟩
  exact (mul_inv_eq_one.mp v).symm

theorem StraightGrid.separated_star (d : StraightGrid x y)
    (eq : C = {a,y⁻¹*a} ∪ (Q ∪ {w})) (qb : b ∈ Q) (q : #Q ≤ 2)
    (sep : Disjoint (({1,x,y} : Finset G)*{a,y⁻¹*a}) ({1,x,y}*(Q ∪ {w})))
    (apart : Disjoint (({1,x,y} : Finset G)*Q) ({1,x,y}*{w})) :
    SuffixStar {1,x,y} C 1 y := by
  rw [eq]
  have sub : Q ⊆ ({a,y⁻¹*a} : Finset G) ∪ (Q ∪ {w}) := subset_union_left.trans subset_union_right
  refine ⟨b,sub qb,?_⟩
  intro p mult avoid
  rcases mult.on_one_side sep with h|h
  · rw [d.suffix_pair h]
    exact ⟨mem_rowSet.mpr ⟨by simp,a,by simp,one_mul _⟩,
      mem_rowSet.mpr ⟨by simp,y⁻¹*a,by simp,mul_inv_cancel_left _ _⟩⟩
  rcases h.on_one_side apart with g|g
  · exact (avoid (g.small_uses q qb sub)).elim
  obtain ⟨i,_,c,hc,j,_,e,he,n,s,t⟩ := g
  rw [mem_singleton.mp hc] at s
  rw [mem_singleton.mp he] at t
  exact (n (mul_right_cancel (s.trans t.symm))).elim

#print axioms Multiple.on_one_side
#print axioms two_after_erase
#print axioms Multiple.small_uses
#print axioms StraightGrid.inverse_swap
#print axioms StraightGrid.suffix_pair
#print axioms StraightGrid.separated_star

end Kourovka.«20.12»
