/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import endpoint_counts

@[expose] public section

/-!
## The two coset orbits through the forward and backward shifts
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {c : G}

def axisPoint (J : Subgroup G) (x t : G) (i : ℕ) : Set G := position J (t*(x⁻¹*x^i))

omit [DecidableEq G] in
theorem axis_zero (J : Subgroup G) (x t : G) :
    axisPoint J x t 0 = position J (t*x⁻¹) := by simp [axisPoint]

omit [DecidableEq G] in
theorem axis_one (J : Subgroup G) (x t : G) :
    axisPoint J x t 1 = position J t := by simp [axisPoint]

omit [DecidableEq G] in
theorem axis_succ (J : Subgroup G) (x t : G) (i : ℕ) :
    axisPoint J x t (i+1) = position J (t*x^i) := by
  rw [axisPoint,pow_succ',inv_mul_cancel_left]

omit [DecidableEq G] in
theorem axis_two (J : Subgroup G) (x t : G) :
    axisPoint J x t 2 = position J (t*x) := by simpa using axis_succ J x t 1

omit [DecidableEq G] in
theorem axis_forward (J : Subgroup G) (x t : G) (i : ℕ) :
    rightPerm x (axisPoint J x t i) = axisPoint J x t (i+1) := by
  simp only [axisPoint,right_position,pow_succ,mul_assoc]

theorem TwoLayers.orbit_inj (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (ht : t = u ∨ t = u⁻¹) : Function.Injective (axisPoint (middleGroup x y) x t) := by
  intro i j e
  have sub (k : ℕ) : x⁻¹*x^k ∈ Subgroup.zpowers x :=
    (Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers _))
      ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) _)
  exact powers_equal d.up d.xne
    (mul_left_cancel (ray_inj (d.skew_both hy ht) (sub i) (sub j) e))

theorem TwoLayers.twin_orbit (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y) : PairedOrbit (rightPerm x)
      (axisPoint (middleGroup x y) x u) (axisPoint (middleGroup x y) x u⁻¹) := by
  refine ⟨d.orbit_inj hy (.inl rfl),d.orbit_inj hy (.inr rfl),
    axis_forward _ _ _,axis_forward _ _ _,?_⟩
  rw [axis_one,axis_one]
  exact fun eq => per (by simpa only [pow_two,inv_inv] using position_eq.mp eq)

open scoped Classical in
noncomputable def awaySites (J : Subgroup G) (C : Finset G) (c : G) :=
  (sites J (band C c⁻¹)).erase (position J 1)

theorem away_count (J : Subgroup G) (hc : c ∈ C) :
    #(awaySites J C c) + 1 = #(sites J C) := by
  classical
  have one : position J 1 ∈ sites J (band C c⁻¹) :=
    at_site J (mem_band.mpr ⟨_,hc,mul_inv_cancel _⟩)
  exact (card_erase_add_one one).trans (sites_band J _ _)

theorem TwoLayers.away (d : TwoLayers x y u C) (per : u^2 ∉ J)
    (hx : x ∈ J) (hy : y ∈ J) (ht : t = u ∨ t = u⁻¹)
    (h : SingleAt {1,x⁻¹} {1,x,y} (column J C c) (p*c)) :
    position J (t*p) ∈ awaySites J C c := by
  classical
  have mem := (h.in_column (five_grid_mem hx hy)).1
  refine mem_erase.mpr ⟨?_,single_visit h (five_grid_mem hx hy) d.split ht⟩
  intro eq
  have h1 : t*p ∈ J := by simpa using position_eq.mp eq
  have h2 : t ∈ J := by simpa only [mul_inv_cancel_right] using J.mul_mem h1 (J.inv_mem mem)
  apply per
  rcases ht with h|h <;> rw [h] at h2
  · exact J.pow_mem h2 _
  exact J.pow_mem (by simpa using J.inv_mem h2) _

#print axioms axis_zero
#print axioms axis_one
#print axioms axis_succ
#print axioms axis_two
#print axioms axis_forward
#print axioms TwoLayers.orbit_inj
#print axioms TwoLayers.twin_orbit
#print axioms away_count
#print axioms TwoLayers.away

end Kourovka.«20.12»

/-!
## A singleton and a maximal pair force five and six occupied cosets
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {c : G}

theorem TwoLayers.lone_five (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y) (hc : c ∈ C)
    (eq : column (middleGroup x y) C c = {c}) : 5 ≤ #(sites (middleGroup x y) C) := by
  let J := middleGroup x y
  have reach (t : G) (ht : t = u ∨ t = u⁻¹) (p : G) (hp : p ∈ fourOuter x y) :
      position J (t*p) ∈ awaySites J C c := by
    apply d.away per (middle_x x y) (middle_y x y) ht
    rw [eq]
    exact d.single_cell _ (four_sub _ _ hp) (d.outer_ne hp)
  rw [← away_count J hc]
  apply Nat.add_le_add_right (show 4 ≤ #(awaySites J C c) from ?_) 1
  apply (d.twin_orbit hy per).singleton (rightPerm y)
  · rw [axis_zero];exact reach _ (.inl rfl) _ (by simp [fourOuter])
  · rw [axis_two];exact reach _ (.inl rfl) _ (by simp [fourOuter])
  · rw [axis_zero];exact reach _ (.inr rfl) _ (by simp [fourOuter])
  · rw [axis_two];exact reach _ (.inr rfl) _ (by simp [fourOuter])
  · rw [axis_zero,right_position,mul_assoc];exact reach _ (.inl rfl) _ (by simp [fourOuter])
  · rw [axis_one,right_position];exact reach _ (.inl rfl) _ (by simp [fourOuter])
  · rw [axis_zero,right_position,mul_assoc];exact reach _ (.inr rfl) _ (by simp [fourOuter])
  rw [axis_one,right_position];exact reach _ (.inr rfl) _ (by simp [fourOuter])

theorem TwoLayers.max_pattern (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (le : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ pairCap x y) :
    ∃ i j : ℕ, i ≠ j+1 ∧ ∀ t, t = u ∨ t = u⁻¹ →
      rightPerm y (axisPoint (middleGroup x y) x t 0) = axisPoint (middleGroup x y) x t j ∧
      rightPerm y (axisPoint (middleGroup x y) x t 1) = axisPoint (middleGroup x y) x t i := by
  let J := middleGroup x y
  have hx : x ∈ J := middle_x x y
  have hj : y ∈ J := middle_y x y
  have m := J.inv_mem hx
  have k := J.mul_mem m hj
  by_cases sq : y^2 = x^2
  · have e := d.square_tip sq hy (by simpa [pairCap,sq] using le)
    refine ⟨0,3,by decide,?_⟩
    intro t ht
    have g := shift_cyclic_match e hj m ht
    rw [axis_zero,axis_one,axis_succ _ _ _ 2,right_position,right_position]
    refine ⟨?_,g⟩
    calc
      _ = position J (t*y*y) := pos_shift g.symm y
      _ = _ := by rw [mul_assoc,← pow_two,sq]
  rw [pairCap,ite_eq_right sq] at le
  rcases d.tips le with ⟨e,g⟩|⟨e,g⟩
  · refine ⟨2,0,by decide,?_⟩
    intro t ht
    rw [axis_zero,axis_one,axis_two,right_position,right_position,mul_assoc]
    exact ⟨shift_cyclic_match g k m ht,shift_cyclic_match e hj hx ht⟩
  refine ⟨0,2,by decide,?_⟩
  intro t ht
  rw [axis_zero,axis_one,axis_two,right_position,right_position,mul_assoc]
  exact ⟨shift_cyclic_match g k hx ht,shift_cyclic_match e hj m ht⟩

theorem TwoLayers.max_reach (d : TwoLayers x y u C) (per : u^2 ∉ middleGroup x y)
    (eq : column (middleGroup x y) C c = {c,y⁻¹*c})
    (le : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ pairCap x y)
    (ht : t = u ∨ t = u⁻¹) :
    ∀ n ≤ 2, axisPoint (middleGroup x y) x t n ∈ awaySites (middleGroup x y) C c := by
  let J := middleGroup x y
  have hx : x ∈ J := middle_x x y
  have hj : y ∈ J := middle_y x y
  have move (a : G) (ha : a ∈ axisThree x) :
      position J (t*a) ∈ awaySites J C c := by
    obtain ⟨p,hp,e⟩ := d.at_tips le _ ha
    have k : SingleAt {1,x⁻¹} {1,x,y} (column J C c) (p*c) := by
      rw [show column J C c = _ from eq]
      exact single_pair_shift c hp
    have m := (k.in_column (five_grid_mem hx hj)).1
    have ax : ∀ a ∈ axisThree x, a ∈ J := by simp [axisThree,hx]
    rw [← shift_cyclic_match e m (ax _ ha) ht]
    exact d.away per hx hj ht k
  intro n hn
  interval_cases n
  · rw [axis_zero];exact move _ (by simp [axisThree])
  · rw [axis_one];simpa only [mul_one] using move 1 (by simp [axisThree])
  rw [axis_two];exact move _ (by simp [axisThree])

theorem TwoLayers.max_pair_six (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y) (hc : c ∈ C)
    (eq : column (middleGroup x y) C c = {c,y⁻¹*c})
    (le : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ pairCap x y) :
    6 ≤ #(sites (middleGroup x y) C) := by
  obtain ⟨i,j,ne,move⟩ := d.max_pattern hy le
  have l := move _ (.inl rfl)
  have r := move _ (.inr rfl)
  rw [← away_count (middleGroup x y) hc]
  exact Nat.add_le_add_right ((d.twin_orbit hy per).five (rightPerm y) ne l.1 l.2 r.1 r.2
    (d.max_reach per eq le (.inl rfl)) (d.max_reach per eq le (.inr rfl))) 1

#print axioms TwoLayers.lone_five
#print axioms TwoLayers.max_pattern
#print axioms TwoLayers.max_reach
#print axioms TwoLayers.max_pair_six

end Kourovka.«20.12»

/-!
## At most five occupied cosets save a repeated output in every pair
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {c : G}

omit [DecidableEq G] in
theorem power_flip (hy : y ∈ powerGroup x) : x⁻¹*y ∈ powerGroup x⁻¹ := by
  by_contra no
  have off : Beyond x (x⁻¹*y) := by simpa only [inv_inv] using (Beyond.off_inv no)
  exact off ((powerGroup x).mul_mem ((powerGroup x).inv_mem (powerGroup_self _)) hy)

theorem TwoLayers.unshifted_bound (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y) (hc' : column (middleGroup x y) C c = {a,y⁻¹*a})
    (w : L*B = fiveGrid x y) (one : ∀ g, Multiple L B g → g = 1) :
    4 ≤ #(sites (middleGroup x y) C) ∧
    (#(sites (middleGroup x y) C) ≤ 5 →
      shortfall L B {a,y⁻¹*a} < #(sites (Subgroup.zpowers u) (fiveGrid x y))) := by
  have ha : a ∈ column (middleGroup x y) C c := by rw [hc'];simp
  obtain ⟨mem,eq⟩ := column_base ha
  have pair := eq.trans hc'
  refine ⟨d.pair_four hy per mem pair,?_⟩
  intro small
  by_contra! high
  have big := d.max_pair_six hy per mem pair (high.trans (d.cap_load w one a))
  omega

theorem TwoLayers.paired_column (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y)
    (p : Paired x y a (column (middleGroup x y) C c)) :
    4 ≤ #(sites (middleGroup x y) C) ∧
    (#(sites (middleGroup x y) C) ≤ 5 →
      shortfall {1,x⁻¹} {1,x,y} (column (middleGroup x y) C c) <
        #(sites (Subgroup.zpowers u) (fiveGrid x y))) := by
  rcases p with e|e <;> rw [e]
  · exact d.unshifted_bound hy per e (five_grid _ _) d.only
  have h := d.flip.unshifted_bound (power_flip hy) (by rwa [middle_flip]) (c := c) (a := a)
    (by rwa [middle_flip,mul_inv_rev,inv_inv]) ((five_grid x y).trans (grid_flip x y)) d.only
  rwa [middle_flip,mul_inv_rev,inv_inv,← grid_flip] at h

theorem TwoLayers.at_least_four (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (all : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c)) :
    4 ≤ #(sites (middleGroup x y) C) := by
  have xx := middle_x x y
  have yy := middle_y x y
  have per := d.no_two_period xx yy all
  obtain ⟨c,hc⟩ := d.last
  obtain ⟨a,ha,_,sz⟩ := avoid_column_pair d.up d.bad (by simp) (by simp) hc
    (J := middleGroup x y) (by simp [xx,yy]) (fun _ h => (all _ h).small)
  obtain ⟨v,p⟩ := (all _ ha).pair_of_two sz
  exact (d.paired_column hy per p).1

theorem TwoLayers.five_load (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (all : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c))
    (small : #(sites (middleGroup x y) C) ≤ 5) :
    shortfall {1,x⁻¹} {1,x,y} C ≤ #(sites (middleGroup x y) C) +
      (#C-#(sites (middleGroup x y) C))*(#(sites (Subgroup.zpowers u) (fiveGrid x y))-2) := by
  have xx := middle_x x y
  have yy := middle_y x y
  have per := d.no_two_period xx yy all
  apply column_account (five_grid_mem xx yy)
  intro c hc
  obtain ⟨a,e|e⟩ := all _ hc
  · rw [e,card_singleton,Nat.sub_self,zero_mul,add_zero]
    exact d.lone_load _
  have p : Paired x y a (column (middleGroup x y) C c) := e
  have lt := (d.paired_column hy per p).2 small
  rw [d.paired_card p,show 2-1 = 1 by decide,one_mul]
  omega

#print axioms power_flip
#print axioms TwoLayers.unshifted_bound
#print axioms TwoLayers.paired_column
#print axioms TwoLayers.at_least_four
#print axioms TwoLayers.five_load

end Kourovka.«20.12»

/-!
## At most six entries without a commensurability hypothesis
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

theorem TwoLayers.six_power (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (all : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c)) : 7 ≤ #C := by
  by_contra! small
  have l := d.at_least_four hy all
  obtain ⟨le,k⟩ := d.two_costs (middle_x x y) (middle_y x y) all
  have eq : #(sites (middleGroup x y) C) = 4 := by omega
  have diff : #C - #(sites (middleGroup x y) C) = 2 := by omega
  have cap := d.five_load hy all (by omega)
  rw [diff,eq] at cap
  have := d.five_sites
  omega

theorem TwoLayers.light_limit (d : TwoLayers x y u C)
    (hx : x ∈ J) (hy : y ∈ J) (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) :
    7 ≤ #C ∧ (#C = 7 → y ∈ powerGroup x) := by
  have narrow (c : G) (hc : c ∈ C) : AnchorColumn x y (column (middleGroup x y) C c) :=
    (all c hc).shrink (middle_le hx hy) (middle_x x y) (middle_y x y) hc
  by_cases off : y ∈ powerGroup x
  · exact ⟨d.six_power off narrow,fun _ => off⟩
  have big : 7 < #C := by
    by_contra! small
    obtain ⟨c,hc,no⟩ := d.seven_heavy off hx hy small
    exact no (all _ hc)
  exact ⟨big.le,fun h => (big.ne h.symm).elim⟩

theorem TwoLayers.six_obstruction (d : TwoLayers x y u C)
    (hx : x ∈ J) (hy : y ∈ J) (small : #C ≤ 6) :
    ∃ c ∈ C, ¬ AnchorColumn x y (column J C c) := by
  by_contra! all
  have l := (d.light_limit hx hy all).1
  omega

#print axioms TwoLayers.six_power
#print axioms TwoLayers.light_limit
#print axioms TwoLayers.six_obstruction

end Kourovka.«20.12»

/-!
## At least eight entries in separated anchor columns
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
theorem find_single_column (small : #C < 2*#(sites J C)) :
    ∃ c ∈ C, column J C c = {c} := by
  classical
  obtain ⟨Z,hZ,lt⟩ := exists_card_fiber_lt_of_card_lt_mul (f := position J)
    (show #C < #(sites J C) * 2 by rwa [mul_comm])
  obtain ⟨c,hc,rfl⟩ := mem_sites.mp hZ
  rw [position_fiber] at lt
  refine ⟨c,hc,?_⟩
  ext a
  have m := column_center J hc
  have k : #(column J C c) ≤ 1 := by omega
  exact ⟨fun h => mem_singleton.mpr (card_le_one.mp k _ h _ m),
    fun h => (mem_singleton.mp h).symm ▸ m⟩

theorem TwoLayers.extra_pair (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (all : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c))
    (small : #(sites (middleGroup x y) C) ≤ 5) :
    #(sites (middleGroup x y) C) + 3 ≤ #C := by
  by_contra! low
  obtain ⟨le,k⟩ := d.two_costs (middle_x x y) (middle_y x y) all
  have diff : #C - #(sites (middleGroup x y) C) = 2 := by omega
  have cap := d.five_load hy all small
  rw [diff] at cap
  have := d.five_sites
  omega

theorem TwoLayers.eight_power (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (all : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c)) : 8 ≤ #C := by
  by_contra! small
  have l := d.at_least_four hy all
  have k := (d.two_costs (middle_x x y) (middle_y x y) all).1
  have extra := d.extra_pair hy all (by omega)
  obtain ⟨c,hc,eq⟩ := find_single_column (J := middleGroup x y) (C := C) (by omega)
  have high := d.lone_five hy (d.no_two_period (middle_x _ _) (middle_y _ _) all) hc eq
  omega

/-- This restriction needs no index, order or commensurability assumption. -/
theorem TwoLayers.eight_light (d : TwoLayers x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) : 8 ≤ #C := by
  by_contra! low
  have k := d.light_limit hx hy all
  have high := d.eight_power (k.2 (by omega))
    (fun c hc => (all _ hc).shrink (middle_le hx hy) (middle_x _ _) (middle_y _ _) hc)
  omega

theorem TwoLayers.seven_obstruction (d : TwoLayers x y u C)
    (hx : x ∈ J) (hy : y ∈ J) (small : #C ≤ 7) :
    ∃ c ∈ C, ¬ AnchorColumn x y (column J C c) := by
  by_contra! all
  have h := d.eight_light hx hy all
  omega

#print axioms find_single_column
#print axioms TwoLayers.extra_pair
#print axioms TwoLayers.eight_power
#print axioms TwoLayers.eight_light
#print axioms TwoLayers.seven_obstruction

end Kourovka.«20.12»
