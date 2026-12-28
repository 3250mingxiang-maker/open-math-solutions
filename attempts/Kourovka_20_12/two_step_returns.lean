/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relative_axis

@[expose] public section

/-!
## The only possible three-site configuration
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

/-- A match between one off-axis letter and an axis entry forces
the axis generator outside the commensurator of the shift. -/
theorem TwoLayers.axis_beyond (d : TwoLayers x y u C)
    (h : position (Subgroup.zpowers u) y ∈ sites (Subgroup.zpowers u) (axisThree x)) :
    Beyond u x := by
  obtain ⟨a,ha,e⟩ := mem_sites.mp h
  intro hx
  have v : ∀ i ∈ axisThree x, i ∈ powerGroup u := by simp [axisThree,hx]
  have k := (powerGroup u).mul_mem (cyclic_axis (position_eq.mp e.symm)) (v a ha)
  rw [inv_mul_cancel_right] at k
  exact d.translation_gap hx k

theorem TwoLayers.three_axis (d : TwoLayers x y u C)
    (sz : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ 3) :
    sites (Subgroup.zpowers u) (fiveGrid x y) = sites (Subgroup.zpowers u) (axisThree x) := by
  have gap : x^2 ∉ Subgroup.zpowers u := fun e => (by
    have := d.axis_large e
    omega)
  symm
  apply eq_of_subset_of_card_le (sites_mono _ (by rw [five_bands];exact subset_union_left))
  rwa [d.axis_sites gap]

theorem TwoLayers.y_off (d : TwoLayers x y u C)
    (sz : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ 3) :
    y ∉ Subgroup.zpowers u := by
  let U := Subgroup.zpowers u
  have l : position U y ∈ sites U (axisThree x) := by
    rw [← d.three_axis sz]
    exact at_site _ (by simp [fiveGrid])
  have k : position U (x⁻¹*y) ∈ sites U (axisThree x) := by
    rw [← d.three_axis sz]
    exact at_site _ (by simp [fiveGrid])
  have off := (d.axis_beyond l).flip
  obtain ⟨a,ha,eq⟩ := mem_sites.mp k
  intro hy
  let b := x⁻¹*y*a⁻¹
  have hb : b ∈ U := position_eq.mp eq.symm
  have e : x⁻¹*y = b*a := (inv_mul_cancel_right _ _).symm
  simp only [axisThree,mem_insert,mem_singleton] at ha
  rcases ha with h|h|h <;> subst a
  · exact off.off (by simpa [b] using U.mul_mem hb (U.inv_mem hy))
  · exact off.opposite d.up hy hb U.one_mem U.one_mem e (by simp)
  exact d.yne (off.parallel hy hb U.one_mem U.one_mem e (by simp))

theorem TwoLayers.axis_tip (d : TwoLayers x y u C)
    (sz : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ 3) :
    position (Subgroup.zpowers u) y = position (Subgroup.zpowers u) x ∨
    position (Subgroup.zpowers u) y = position (Subgroup.zpowers u) x⁻¹ := by
  let U := Subgroup.zpowers u
  have l : position U y ∈ sites U (axisThree x) := by
    rw [← d.three_axis sz]
    exact at_site _ (by simp [fiveGrid])
  obtain ⟨a,ha,e⟩ := mem_sites.mp l
  simp only [axisThree,mem_insert,mem_singleton] at ha
  rcases ha with h|h|h <;> rw [h] at e
  · exact (d.y_off sz (by simpa using position_eq.mp e.symm)).elim
  · exact .inl e.symm
  exact .inr e.symm

def BothTips (U : Subgroup G) (x y : G) : Prop :=
  (position U y = position U x ∧ position U (x⁻¹*y) = position U x⁻¹) ∨
  (position U y = position U x⁻¹ ∧ position U (x⁻¹*y) = position U x)

theorem TwoLayers.tips (d : TwoLayers x y u C)
    (sz : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ 3) :
    BothTips (Subgroup.zpowers u) x y := by
  have other := d.flip.axis_tip (by rwa [← grid_flip])
  rw [inv_inv] at other
  have e : position (Subgroup.zpowers u) y ≠ position (Subgroup.zpowers u) (x⁻¹*y) :=
    fun h => d.axis_gap.2 (by simpa only [mul_inv_cancel_right] using position_eq.mp h.symm)
  unfold BothTips
  rcases d.axis_tip sz with a|a <;> rcases other with b|b
  · exact .inl ⟨a,b⟩
  · exact (e (a.trans b.symm)).elim
  · exact (e (a.trans b.symm)).elim
  exact .inr ⟨a,b⟩

#print axioms TwoLayers.axis_beyond
#print axioms TwoLayers.three_axis
#print axioms TwoLayers.y_off
#print axioms TwoLayers.axis_tip
#print axioms TwoLayers.tips

end Kourovka.«20.12»

/-!
## The cyclic cosets in the equal-square case
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem TwoLayers.square_gap (d : TwoLayers x y u C) (hy : y ∈ powerGroup x) :
    x^2 ∉ Subgroup.zpowers u := by
  intro hit
  exact d.power_out hy (PowerRatio.mem (.inl (cyclic_commute hit (Subgroup.mem_zpowers u)).eq)
    (by decide : 0 < 2) (by decide))

omit [DecidableEq G] in
theorem square_tilt (e : y^2 = x^2) : x⁻¹*y = x*y⁻¹ := by
  calc
    x⁻¹*y = x⁻¹*y^2*y⁻¹ := by rw [pow_two];group
    _ = _ := by rw [e,pow_two];group

theorem TwoLayers.tilt_out (d : TwoLayers x y u C) (e : y^2 = x^2) :
    x⁻¹*y ∉ Subgroup.zpowers u := by
  intro h
  have inv : x*(x⁻¹*y) = (x⁻¹*y)⁻¹*x := by
    calc
      _ = (x*y⁻¹)⁻¹*x := by group
      _ = _ := by rw [← square_tilt e]
  have hx := cyclic_transport h ((Subgroup.zpowers u).inv_mem h) d.tilt_ne inv
  have hy := (powerGroup u).mul_mem hx (cyclic_axis h)
  exact d.translation_gap hx (by simpa only [mul_inv_cancel_left] using hy)

theorem TwoLayers.tilt_axis (d : TwoLayers x y u C) (e : y^2 = x^2)
    (no : x^2 ∉ Subgroup.zpowers u) :
    position (Subgroup.zpowers u) (x⁻¹*y) ∉ sites (Subgroup.zpowers u) (axisThree x) := by
  let U := Subgroup.zpowers u
  intro h
  obtain ⟨a,ha,k⟩ := mem_sites.mp h
  have mem := position_eq.mp k.symm
  have sq := U.pow_mem mem 2
  simp only [axisThree,mem_insert,mem_singleton] at ha
  rcases ha with f|f|f <;> subst a
  · exact d.tilt_out e (by simpa using mem)
  · rw [square_tilt e,conj_pow,inv_pow,e] at sq
    apply no
    have eq : (x*(x^2)⁻¹*x⁻¹)⁻¹ = x^2 := by group
    exact eq ▸ U.inv_mem sq
  rw [conj_pow,e] at sq
  exact no (by simpa only [show x⁻¹*x^2*(x⁻¹)⁻¹ = x^2 by group] using sq)

theorem TwoLayers.four_square_sites (d : TwoLayers x y u C) (e : y^2 = x^2)
    (hy : y ∈ powerGroup x) :
    4 ≤ #(sites (Subgroup.zpowers u) (fiveGrid x y)) := by
  by_contra! small
  apply d.tilt_axis e (d.square_gap hy)
  rw [← d.three_axis (by omega)]
  exact at_site _ (by simp [fiveGrid])

theorem TwoLayers.square_tip (d : TwoLayers x y u C) (e : y^2 = x^2)
    (hy : y ∈ powerGroup x) (sz : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ 4) :
    position (Subgroup.zpowers u) y = position (Subgroup.zpowers u) x⁻¹ := by
  classical
  let U := Subgroup.zpowers u
  have gap := d.square_gap hy
  have sub : insert (position U (x⁻¹*y)) (sites U (axisThree x)) ⊆ sites U (fiveGrid x y) :=
    insert_subset_iff.mpr ⟨at_site _ (by simp [fiveGrid]),sites_mono _ (by
      rw [five_bands];exact subset_union_left)⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (d.tilt_axis e gap),d.axis_sites gap]
    exact sz)
  have hit : position U y ∈ sites U (fiveGrid x y) := at_site _ (by simp [fiveGrid])
  rw [← eq] at hit
  have off : position U y ≠ position U (x⁻¹*y) :=
    fun h => d.axis_gap.2 (by simpa only [mul_inv_cancel_right] using position_eq.mp h.symm)
  obtain ⟨a,ha,k⟩ := mem_sites.mp ((mem_insert.mp hit).resolve_left off)
  have mem := position_eq.mp k.symm
  simp only [axisThree,mem_insert,mem_singleton] at ha
  rcases ha with f|f|f <;> subst a
  · exact (gap (by rw [← e];exact U.pow_mem (by simpa using mem) _)).elim
  · exact (d.tilt_out e (by rw [square_tilt e];simpa using U.inv_mem mem)).elim
  exact k.symm

#print axioms TwoLayers.square_gap
#print axioms square_tilt
#print axioms TwoLayers.tilt_out
#print axioms TwoLayers.tilt_axis
#print axioms TwoLayers.four_square_sites
#print axioms TwoLayers.square_tip

end Kourovka.«20.12»

/-!
## A bound on failures of uniqueness within a separated block
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

noncomputable def shortfall (L B P : Finset G) : ℕ := #(L*B*P) - #(singles L B P)

theorem shortfall_bound (one : ∀ p ∈ L*B*P, p ∉ D → SingleAt L B P p)
    (le : #D ≤ r) : shortfall L B P ≤ r := by
  have h := singles_exceptions one le
  unfold shortfall
  omega

theorem shortfall_band (L B P : Finset G) (v : G) :
    shortfall L B (band P v) = shortfall L B P := by
  rw [shortfall,mul_band,card_band,singles_band,card_band,shortfall]

theorem shortfall_union (sep : Disjoint (L*B*P) (L*B*Q)) :
    shortfall L B (P ∪ Q) ≤ shortfall L B P + shortfall L B Q := by
  have k := singles_separate sep
  unfold shortfall
  rw [mul_union,card_union_of_disjoint sep]
  omega

theorem shortfall_deficit (h2 : HasUniqueNProd 2 G) (un : u ≠ 1)
    (low : shortfall L B P < #(sites (Subgroup.zpowers u) (L*B*P))) :
    Deficit L B P (u^2) 2 := by
  have h := sites_return_bound h2 (positive_power_ne h2 un (by decide : 0 < 2))
    ((Subgroup.zpowers u).pow_mem (Subgroup.mem_zpowers u) 2) (L*B*P)
  refine ⟨(L*B*P) \ singles L B P,fun p hp no => mem_singles.mp
    (Classical.byContradiction fun off => no (mem_sdiff.mpr ⟨hp,off⟩)),?_⟩
  rw [card_sdiff_of_subset singles_sub]
  unfold shortfall at low
  omega

theorem TwoLayers.lone_load (d : TwoLayers x y u C) (a : G) :
    shortfall {1,x⁻¹} {1,x,y} {a} ≤ 1 := by
  apply shortfall_bound (D := {a}) _ (card_singleton _).le
  intro p hp off
  exact single_at_last d.only hp off (fun _ _ _ ha _ _ _ hb _ _ =>
    (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm)

theorem TwoLayers.pair_load (d : TwoLayers x y u C) (w : L*B = fiveGrid x y)
    (one : ∀ g, Multiple L B g → g = 1) (a : G) :
    shortfall L B {a,y⁻¹*a} ≤ 4 ∧ (y^2 ≠ x^2 → shortfall L B {a,y⁻¹*a} ≤ 3) := by
  rw [show ({a,y⁻¹*a} : Finset G) = band {1,y⁻¹} a by simp [band],shortfall_band]
  constructor
  · apply shortfall_bound (D := {1,x⁻¹,y⁻¹,x⁻¹*y})
      _ ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_le_two 1)) 1))
    intro p hp off
    have no : p ∈ fiveGrid x y → p ∈ band (fiveGrid x y) y⁻¹ → False := by
      intro h k
      rcases d.two_copies h k with e|⟨e,_,_⟩
      · simp only [mem_insert,mem_singleton] at e off
        tauto
      exact off (by simp [e])
    apply single_at_last one hp (fun e => off (by
      simp only [mem_insert,mem_singleton] at e ⊢
      tauto))
    rw [w]
    intro i hi c hc j hj v hv e f
    simp only [mem_insert,mem_singleton] at hc hv
    rcases hc with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact (no (by rw [← e,mul_one];exact hi) (mem_band.mpr ⟨_,hj,f⟩)).elim
    · exact (no (by rw [← f,mul_one];exact hj) (mem_band.mpr ⟨_,hi,e⟩)).elim
    · rfl
  intro sq
  exact shortfall_bound (fun _ => plain_pair_single (d.straight.ordinary sq) w one)
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))

#print axioms shortfall_bound
#print axioms shortfall_band
#print axioms shortfall_union
#print axioms shortfall_deficit
#print axioms TwoLayers.lone_load
#print axioms TwoLayers.pair_load

end Kourovka.«20.12»

/-!
## No return at time two for separated anchor columns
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

def pairCap (x y : G) : ℕ := if y^2 = x^2 then 4 else 3

theorem TwoLayers.cap_le_sites (d : TwoLayers x y u C) :
    pairCap x y ≤ #(sites (Subgroup.zpowers u) (fiveGrid x y)) := by
  unfold pairCap
  split
  next e =>
      have off : y ∈ powerGroup x := by
        by_contra h
        exact Beyond.square h (by decide : 0 < 2) e
      exact d.four_square_sites e off
  · exact d.five_sites

theorem TwoLayers.cap_load (d : TwoLayers x y u C) (w : L*B = fiveGrid x y)
    (one : ∀ g, Multiple L B g → g = 1) (a : G) :
    shortfall L B {a,y⁻¹*a} ≤ pairCap x y := by
  unfold pairCap
  split
  · exact (d.pair_load w one a).1
  next h => exact (d.pair_load w one a).2 h

theorem TwoLayers.paired_load (d : TwoLayers x y u C) (p : Paired x y a P) :
    shortfall {1,x⁻¹} {1,x,y} P ≤ #(sites (Subgroup.zpowers u) (fiveGrid x y)) := by
  rcases p with e|e <;> rw [e]
  · exact (d.cap_load (five_grid _ _) d.only a).trans d.cap_le_sites
  have h := (d.flip.cap_load ((five_grid x y).trans (grid_flip x y)) d.only a).trans
    d.flip.cap_le_sites
  rwa [mul_inv_rev,inv_inv,← grid_flip] at h

theorem TwoLayers.anchor_two (d : TwoLayers x y u C) (p : AnchorColumn x y P) :
    Deficit {1,x⁻¹} {1,x,y} P (u^2) 2 := by
  apply shortfall_deficit d.up d.une
  rw [five_grid]
  obtain ⟨a,e|h⟩ := p
  · rw [e,show ({a} : Finset G) = band {1} a by simp [band],mul_band,sites_band,
      show ({1} : Finset G) = 1 by rfl,mul_one,shortfall_band]
    exact lt_of_le_of_lt (d.lone_load 1) (lt_of_lt_of_le (by decide : 1 < 3) d.five_sites)
  have k : Paired x y a P := h
  exact lt_of_le_of_lt (d.paired_load k) (d.paired_gain k)

theorem TwoLayers.no_two_period (d : TwoLayers x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) : u^2 ∉ J := by
  intro hit
  have l := Deficit.columns hit (five_grid_mem hx hy) d.last
    (fun c hc => d.anchor_two (all c hc))
  exact d.split (l.triple (by decide))

#print axioms TwoLayers.cap_le_sites
#print axioms TwoLayers.cap_load
#print axioms TwoLayers.paired_load
#print axioms TwoLayers.anchor_two
#print axioms TwoLayers.no_two_period

end Kourovka.«20.12»

/-!
## Two different translates of a finite segment on an infinite coset orbit
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {F : Finset (Set G)}

omit [DecidableEq G] in
theorem ray_inj (no : ∀ n : ℕ, 0 < n → u*x^n*u⁻¹ ∉ J) (ha : a ∈ Subgroup.zpowers x)
    (hb : b ∈ Subgroup.zpowers x) (e : position J (u*a) = position J (u*b)) :
    a = b := by
  by_contra different
  let t := a*b⁻¹
  have nt : t ≠ 1 := fun h => different (mul_inv_eq_one.mp h)
  obtain ⟨k,hk,e'⟩ := cyclic_sign
    ((Subgroup.zpowers x).mul_mem ha ((Subgroup.zpowers x).inv_mem hb)) nt
  have mem : u*(a*b⁻¹)*u⁻¹ ∈ J := by
    simpa only [mul_inv_rev,mul_assoc] using position_eq.mp e
  rcases e' with h|h <;> rw [h] at mem
  · exact no _ hk mem
  exact no _ hk (by simpa only [mul_inv_rev,inv_inv,mul_assoc] using J.inv_mem mem)

omit [DecidableEq G] in
theorem two_axis_images (h2 : HasUniqueNProd 2 G)
    (no : ∀ n : ℕ, 0 < n → u*x^n*u⁻¹ ∉ J) (sep : position J u ≠ position J v)
    (ne : A.Nonempty) (sub : ∀ a ∈ A, a ∈ Subgroup.zpowers x)
    (l : ∀ a ∈ A, position J (u*a) ∈ F) (r : ∀ a ∈ A, position J (v*a) ∈ F) :
    #A < #F := by
  classical
  let T := A.image (fun a => position J (u*a))
  have inj : ∀ a ∈ A, ∀ b ∈ A, position J (u*a) = position J (u*b) → a = b :=
    fun _ ha _ hb => ray_inj no (sub _ ha) (sub _ hb)
  have sz : #T = #A := card_image_of_injOn (fun _ ha _ hb => inj _ ha _ hb)
  have inc : T ⊆ F := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact l a ha
  by_contra! small
  have eq := eq_of_subset_of_card_le inc (small.trans sz.ge)
  have find (a : G) (ha : a ∈ A) : ∃ b ∈ A, position J (u*b) = position J (v*a) :=
    mem_image.mp (show position J (v*a) ∈ T by rw [eq];exact r _ ha)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,e⟩ := find _ ha
  let t := b*a⁻¹
  have mem : t ∈ Subgroup.zpowers x :=
    (Subgroup.zpowers x).mul_mem (sub b hb) ((Subgroup.zpowers x).inv_mem (sub a ha))
  have move : position J (u*t) = position J v := by
    simpa only [t,← mul_assoc,mul_inv_cancel_right] using pos_shift e a⁻¹
  have nt : t ≠ 1 := fun h => sep (by simpa [h] using move)
  obtain ⟨p,hp,exit⟩ := left_exit h2 (inv_ne_one.mpr nt) ⟨a,ha⟩
  rw [inv_inv] at exit
  obtain ⟨q,hq,k⟩ := find _ hp
  have h : t*p = q :=
    ray_inj no ((Subgroup.zpowers x).mul_mem mem (sub p hp)) (sub q hq) (by
      rw [← mul_assoc,pos_shift move,k])
  exact exit (h.symm ▸ hq)

#print axioms ray_inj
#print axioms two_axis_images

end Kourovka.«20.12»

/-!
## A lower bound from the two shifted copies of a finite set of powers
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

theorem single_visit (h : SingleAt L B (column J C c) (p*c))
    (sub : ∀ a ∈ L*B, a ∈ J) (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (ht : t = u ∨ t = u⁻¹) : position J (t*p) ∈ sites J (band C c⁻¹) := by
  have steps := (h.in_column sub).2.neighbors bad
  have q : t*(p*c) ∈ L*B*C := ht.elim (fun e => e.symm ▸ steps.2) (fun e => e.symm ▸ steps.1)
  obtain ⟨i,hi,a,ha,eq⟩ := mem_mul.mp q
  have move : i*(a*c⁻¹) = t*p := by rw [← mul_assoc,eq,← mul_assoc,mul_inv_cancel_right]
  rw [← move,stable_site (sub _ hi)]
  exact at_site _ (mem_band.mpr ⟨_,ha,rfl⟩)

theorem shifted_axis_size (h2 : HasUniqueNProd 2 G)
    (no : ∀ n : ℕ, 0 < n → u*x^n*u⁻¹ ∉ J) (hx : x ∈ J)
    (out : u ∉ J) (per : u^2 ∉ J) (hc : c ∈ C)
    (ne : A.Nonempty) (sub : ∀ a ∈ A, a ∈ Subgroup.zpowers x)
    (step : ∀ t, t = u ∨ t = u⁻¹ → ∀ a ∈ A,
      position J (t*a) ∈ sites J (band C c⁻¹)) :
    #A + 2 ≤ #(sites J C) := by
  classical
  let S := sites J (band C c⁻¹)
  have key : position J 1 ∈ S := at_site _ (mem_band.mpr ⟨_,hc,mul_inv_cancel _⟩)
  have sep : position J u ≠ position J u⁻¹ := fun e =>
    per (by simpa only [inv_inv,pow_two] using position_eq.mp e)
  have inside (t : G) (ht : t = u ∨ t = u⁻¹) (a : G) (ha : a ∈ A) :
      position J (t*a) ∈ S.erase (position J 1) := by
    apply mem_erase.mpr
    refine ⟨?_,step t ht a ha⟩
    intro e
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (sub a ha)
    have ax : a ∈ J := hk ▸ J.zpow_mem hx k
    have hit : t*a ∈ J := by simpa using position_eq.mp e
    have tin : t ∈ J := by simpa only [mul_inv_cancel_right] using J.mul_mem hit (J.inv_mem ax)
    rcases ht with rfl|rfl
    · exact out tin
    exact out (by simpa using J.inv_mem tin)
  have high := two_axis_images h2 no sep ne sub (inside _ (.inl rfl)) (inside _ (.inr rfl))
  rw [card_erase_of_mem key,show #S = #(sites J C) from sites_band _ _ _] at high
  omega

theorem TwoLayers.axis_size (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y) (hc : c ∈ C)
    (ne : A.Nonempty) (sub : ∀ a ∈ A, a ∈ Subgroup.zpowers x)
    (step : ∀ t, t = u ∨ t = u⁻¹ → ∀ a ∈ A,
      position (middleGroup x y) (t*a) ∈ sites (middleGroup x y) (band C c⁻¹)) :
    #A + 2 ≤ #(sites (middleGroup x y) C) := by
  have out : u ∉ middleGroup x y := fun h => per ((middleGroup x y).pow_mem h _)
  exact shifted_axis_size d.up (fun _ pos => d.skew hy out pos)
    (middle_x _ _) out per hc ne sub step

#print axioms single_visit
#print axioms shifted_axis_size
#print axioms TwoLayers.axis_size

end Kourovka.«20.12»

/-!
## Three axis contacts forced by a pair with the maximum shortfall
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

omit [DecidableEq G] in
theorem shift_cyclic_match (e : position (Subgroup.zpowers u) p =
    position (Subgroup.zpowers u) q) (hp : p ∈ J) (hq : q ∈ J)
    (ht : t = u ∨ t = u⁻¹) : position J (t*p) = position J (t*q) := by
  have mem : t ∈ Subgroup.zpowers u :=
    ht.elim (fun k => by rw [k];exact Subgroup.mem_zpowers u)
      (fun k => by rw [k];exact (Subgroup.zpowers u).inv_mem (Subgroup.mem_zpowers _))
  have comm := cyclic_commute mem (position_eq.mp e)
  apply position_eq.mpr
  rw [show t*p*(t*q)⁻¹ = t*(p*q⁻¹)*t⁻¹ by group,comm.eq,mul_inv_cancel_right]
  exact J.mul_mem hp (J.inv_mem hq)

theorem TwoLayers.pair_visit (d : TwoLayers x y u C)
    (eq : column (middleGroup x y) C c = {c,y⁻¹*c}) (ht : t = u ∨ t = u⁻¹)
    (h : SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} p) :
    position (middleGroup x y) (t*p) ∈ sites (middleGroup x y) (band C c⁻¹) := by
  apply single_visit _ (five_grid_mem (middle_x x y) (middle_y x y)) d.split ht
  rw [eq]
  exact single_pair_shift _ h

theorem TwoLayers.at_tips (d : TwoLayers x y u C)
    (le : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ pairCap x y) :
    ∀ a ∈ axisThree x, ∃ p, SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} p ∧
      position (Subgroup.zpowers u) p = position (Subgroup.zpowers u) a := by
  let U := Subgroup.zpowers u
  have core (p : G) (h : p ∈ pairSingles x y) := d.core h
  have back (e : position U y = position U x⁻¹) :
      ∀ a ∈ axisThree x, ∃ p, SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} p ∧
        position U p = position U a := by
    intro a ha
    simp only [axisThree,mem_insert,mem_singleton] at ha
    rcases ha with k|k|k <;> subst a
    · exact ⟨_,core (x⁻¹*y⁻¹) (by simp [pairSingles]),
        by simpa only [mul_inv_cancel] using pos_shift e.symm y⁻¹⟩
    · exact ⟨x,core x (by simp [pairSingles]),rfl⟩
    exact ⟨y,core y (by simp [pairSingles]),e⟩
  by_cases sq : y^2 = x^2
  · apply back
    exact d.square_tip sq (by
      by_contra k
      exact Beyond.square k (by decide : 0 < 2) sq) (by simpa [pairCap,sq] using le)
  rw [pairCap,ite_eq_right sq] at le
  rcases d.tips le with ⟨e,f⟩|⟨e,_⟩
  · intro a ha
    simp only [axisThree,mem_insert,mem_singleton] at ha
    rcases ha with k|k|k <;> subst a
    · exact ⟨_,(d.rest sq).2,by simpa only [mul_inv_cancel] using pos_shift e.symm y⁻¹⟩
    · exact ⟨x,core x (by simp [pairSingles]),rfl⟩
    exact ⟨_,(d.rest sq).1,f⟩
  exact back e

theorem TwoLayers.max_pair_five (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y) (hc : c ∈ C)
    (eq : column (middleGroup x y) C c = {c,y⁻¹*c})
    (le : #(sites (Subgroup.zpowers u) (fiveGrid x y)) ≤ pairCap x y) :
    5 ≤ #(sites (middleGroup x y) C) := by
  let J := middleGroup x y
  have hx : x ∈ J := middle_x x y
  have hj : y ∈ J := middle_y x y
  have sz := (d.axis_sites (d.square_gap hy)).ge.trans (sites_le _ _)
  apply le_trans (show 5 ≤ #(axisThree x) + 2 by omega)
  refine d.axis_size hy per hc ⟨1,by simp [axisThree]⟩ (axis_sub x) ?_
  intro t ht a ha
  obtain ⟨p,hp,e⟩ := d.at_tips le a ha
  have pa : p ∈ J := by
    obtain ⟨q,hq,b,hb,rfl⟩ := mem_mul.mp hp.mem
    exact J.mul_mem (five_grid_mem hx hj _ hq) (by
      rcases mem_insert.mp hb with k|k
      · rw [k];simp
      rw [mem_singleton.mp k];exact J.inv_mem hj)
  have ax : a ∈ J := by
    obtain ⟨i,k⟩ := Subgroup.mem_zpowers_iff.mp (axis_sub x _ ha)
    exact k ▸ J.zpow_mem hx _
  rw [← shift_cyclic_match e pa ax ht]
  exact d.pair_visit eq ht hp

#print axioms shift_cyclic_match
#print axioms TwoLayers.pair_visit
#print axioms TwoLayers.at_tips
#print axioms TwoLayers.max_pair_five

end Kourovka.«20.12»

/-!
## Two destinations for the singles of a prescribed pair
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {c : G} {F : Finset (Set G)}

theorem TwoLayers.skew_both (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (ht : t = u ∨ t = u⁻¹) (n : ℕ) (pos : 0 < n) :
    t*x^n*t⁻¹ ∉ middleGroup x y := by
  have out : u ∉ middleGroup x y := fun k => d.power_out hy (middle_le (powerGroup_self x) hy k)
  rcases ht with h|h <;> rw [h]
  · exact d.skew hy out pos
  exact d.reverse.skew hy (fun k => out (by simpa using (middleGroup x y).inv_mem k)) pos

theorem TwoLayers.small_pair_sites (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (eq : column (middleGroup x y) C c = {c,y⁻¹*c})
    (hc : c ∈ C) (small : #(sites (middleGroup x y) C) ≤ 3)
    (ht : t = u ∨ t = u⁻¹) :
    ∃ F : Finset (Set G), F ⊆ sites (middleGroup x y) (band C c⁻¹) ∧ #F ≤ 2 ∧
      ∀ p, SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} p → position (middleGroup x y) (t*p) ∈ F := by
  classical
  let J := middleGroup x y
  have out : t ∉ J := by
    have h : u ∉ J := fun k => d.power_out hy (middle_le (powerGroup_self x) hy k)
    rcases ht with a|a <;> rw [a]
    · exact h
    exact fun k => h (by simpa using J.inv_mem k)
  let S := sites J (band C c⁻¹)
  have base : position J 1 ∈ S := at_site _ (mem_band.mpr ⟨_,hc,mul_inv_cancel _⟩)
  refine ⟨S.erase (position J 1),erase_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem base,show #S = #(sites J C) from sites_band _ _ _]
    change #(sites J C) ≤ 3 at small
    omega
  intro p hp
  refine mem_erase.mpr ⟨?_,d.pair_visit eq ht hp⟩
  intro e
  have k : t*p ∈ J := by simpa using position_eq.mp e
  have a : SingleAt {1,x⁻¹} {1,x,y} (column J C c) (p*c) := by
    rw [show column J C c = _ from eq];exact single_pair_shift c hp
  have m := (a.in_column (five_grid_mem (middle_x x y) (middle_y x y))).1
  exact out (by simpa only [mul_inv_cancel_right] using J.mul_mem k (J.inv_mem m))

omit [DecidableEq G] in
theorem moving_centre (no : ∀ n : ℕ, 0 < n → t*x^n*t⁻¹ ∉ J) (le : #F ≤ 2)
    (a : position J (t*x) ∈ F) (b : position J (t*y) ∈ F)
    (c : position J (t*(x⁻¹*y)) ∈ F) (e : position J (t*(x*y⁻¹)) ∈ F)
    (g : position J (t*(x⁻¹*y⁻¹)) ∈ F) : position J t ∈ F := by
  have l : position J (t*y) ≠ position J (t*(x⁻¹*y)) := by
    intro h
    apply no 1 (by decide)
    simpa only [pow_one,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using position_eq.mp h
  have r : position J (t*x) ≠ position J (t*x⁻¹) := fun h =>
    no 2 (by decide) (by simpa only [pow_two,mul_inv_rev,inv_inv,mul_assoc] using position_eq.mp h)
  rw [← mul_assoc] at e g c
  rcases at_most_pair le b c (by rwa [mul_assoc]) a with h|h
  · rw [pos_shift h,mul_inv_cancel_right] at e
    exact e
  rw [pos_shift h,mul_inv_cancel_right] at e
  have k := (at_most_pair le b c (by rwa [mul_assoc]) e).resolve_right
    (fun r' => r (h.trans r'.symm))
  rw [pos_shift k,mul_inv_cancel_right] at g
  exact g

#print axioms TwoLayers.skew_both
#print axioms TwoLayers.small_pair_sites
#print axioms moving_centre

end Kourovka.«20.12»
