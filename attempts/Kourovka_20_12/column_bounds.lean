/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import word_separation
public import repeated_layers
public import action_cycles
public import relative_powers

@[expose] public section

/-!
## Shifts between two right cosets of a cyclic subgroup

Outside the commensurator, even the two opposite crossings
cannot both occur in a torsion-free group.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y t a b c d r s : G} {m : ℕ}

omit [DecidableEq G] in
theorem cyclic_sign (h : a ∈ Subgroup.zpowers x) (ne : a ≠ 1) :
    ∃ i : ℕ, 0 < i ∧ (a = x^i ∨ a = (x^i)⁻¹) := by
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  have nz : n ≠ 0 := by rintro rfl; simp at ne
  rcases lt_or_gt_of_ne nz with neg|pos
  · refine ⟨(-n).toNat,by omega,.inr ?_⟩
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -n),zpow_neg,inv_inv]
  · refine ⟨n.toNat,by omega,.inl ?_⟩
    rw [← zpow_natCast,Int.toNat_of_nonneg pos.le]

omit [DecidableEq G] in
theorem cyclic_transport (hr : r ∈ Subgroup.zpowers x) (hs : s ∈ Subgroup.zpowers x)
    (nr : r ≠ 1) (e : t*r = s*t) : t ∈ powerGroup x := by
  have ns : s ≠ 1 := by
    intro h
    rw [h,one_mul] at e
    exact nr (mul_left_cancel (e.trans (mul_one t).symm))
  obtain ⟨a,ha,u⟩ := cyclic_sign hr nr
  obtain ⟨b,hb,v⟩ := cyclic_sign hs ns
  apply PowerRatio.mem _ hb ha
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact .inl e.symm
  · right
    calc
      x^b*t = x^b*(t*x^a)*(x^a)⁻¹ := by group
      _ = _ := by rw [e,mul_inv_cancel_left]
  · exact .inr e.symm
  · left
    calc
      x^b*t = x^b*(t*(x^a)⁻¹)*x^a := by group
      _ = _ := by rw [e,mul_inv_cancel_left]

omit [DecidableEq G] in
theorem cyclic_axis (ha : a ∈ Subgroup.zpowers x) : a ∈ powerGroup x := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  exact (powerGroup x).zpow_mem (powerGroup_self x) _

omit [DecidableEq G] in
theorem Beyond.off (h : Beyond x t) : t ∉ Subgroup.zpowers x := fun e => h (cyclic_axis e)

theorem Beyond.no_power (h : Beyond x t) (h2 : HasUniqueNProd 2 G)
    (hm : 0 < m) : t^m ∉ Subgroup.zpowers x := by
  intro e
  exact h (cyclic_transport e e (positive_power_ne h2 h.ne_one hm)
    ((Commute.refl t).pow_right m).eq)

omit [DecidableEq G] in
theorem Beyond.offset (h : Beyond x t) (ha : a ∈ Subgroup.zpowers x)
    (hb : b ∈ Subgroup.zpowers x) : Beyond x (t*a*b⁻¹) := by
  intro p
  apply h
  simpa only [inv_mul_cancel_right,mul_inv_cancel_right] using (powerGroup x).mul_mem
    ((powerGroup x).mul_mem p (cyclic_axis hb)) ((powerGroup x).inv_mem (cyclic_axis ha))

omit [DecidableEq G] in
theorem Beyond.parallel (h : Beyond x t)
    (ha : a ∈ Subgroup.zpowers x) (hb : b ∈ Subgroup.zpowers x)
    (hc : c ∈ Subgroup.zpowers x) (hd : d ∈ Subgroup.zpowers x)
    (e : t*a = b*y) (f : t*c = d*y) : a = c := by
  by_contra ne
  apply h
  refine cyclic_transport ((Subgroup.zpowers x).mul_mem ha ((Subgroup.zpowers x).inv_mem hc))
    ((Subgroup.zpowers x).mul_mem hb ((Subgroup.zpowers x).inv_mem hd))
    (fun g => ne (mul_inv_eq_one.mp g)) ?_
  calc
    t*(a*c⁻¹) = (t*a)*(t*c)⁻¹*t := by group
    _ = _ := by rw [e,f];group

theorem Beyond.opposite (h : Beyond x t) (h2 : HasUniqueNProd 2 G)
    (ha : a ∈ Subgroup.zpowers x) (hb : b ∈ Subgroup.zpowers x)
    (hc : c ∈ Subgroup.zpowers x) (hd : d ∈ Subgroup.zpowers x)
    (e : t*a = b*y) (f : t*c*y = d) : False := by
  have key : (t*a*d⁻¹)^2 = b*c⁻¹*a*d⁻¹ := by
    calc
      (t*a*d⁻¹)^2 = t*a*d⁻¹ * (t*c*y)*y⁻¹*c⁻¹*a*d⁻¹ := by rw [pow_two];group
      _ = _ := by rw [f,inv_mul_cancel_right,e];group
  apply (h.offset ha hd).no_power h2 (show 0 < 2 by decide)
  rw [key]
  let M := Subgroup.zpowers x
  exact M.mul_mem (M.mul_mem (M.mul_mem hb (M.inv_mem hc)) ha) (M.inv_mem hd)

variable {R V : Finset G}

def crossings (t : G) (R V : Finset G) : Finset G :=
  (R.filter (fun p => t*p ∈ V)) ∪ (V.filter (fun p => t*p ∈ R))

theorem crossing_count (h2 : HasUniqueNProd 2 G) (h : Beyond x t)
    (sub : ∀ a ∈ R, a ∈ Subgroup.zpowers x) (v w : G) :
    #(crossings t (R.image (·*v)) (R.image (·*w))) ≤ 1 := by
  have same (i j : G) (a b : G) (ha : a ∈ (R.image (·*i)).filter (fun p => t*p ∈ R.image (·*j)))
      (hb : b ∈ (R.image (·*i)).filter (fun p => t*p ∈ R.image (·*j))) : a = b := by
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,e⟩ := mem_image.mp ha'
    obtain ⟨s,hs,f⟩ := mem_image.mp hb'
    have eq : p = q := h.parallel (y := j*i⁻¹) (sub _ hp) (sub _ hr) (sub _ hq) (sub _ hs)
      (by rw [← mul_assoc r,e];group) (by rw [← mul_assoc s,f];group)
    rw [eq]
  have opp (a b : G) (ha : a ∈ (R.image (·*v)).filter (fun p => t*p ∈ R.image (·*w)))
      (hb : b ∈ (R.image (·*w)).filter (fun p => t*p ∈ R.image (·*v))) : False := by
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,e⟩ := mem_image.mp ha'
    obtain ⟨s,hs,f⟩ := mem_image.mp hb'
    exact h.opposite (y := w*v⁻¹) h2 (sub _ hp) (sub _ hr) (sub _ hq) (sub _ hs)
      (by rw [← mul_assoc r,e];group)
      (by rw [← mul_assoc,mul_assoc t q,← f,mul_inv_cancel_right])
  apply card_le_one.mpr
  intro a ha b hb
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact same v w a b ha hb
  · exact (opp a b ha hb).elim
  · exact (opp b a hb ha).elim
  · exact same w v a b ha hb

#print axioms cyclic_sign
#print axioms cyclic_transport
#print axioms cyclic_axis
#print axioms Beyond.off
#print axioms Beyond.no_power
#print axioms Beyond.offset
#print axioms Beyond.parallel
#print axioms Beyond.opposite
#print axioms crossing_count

end Kourovka.«20.12»

/-!
## Counting a shift in three columns

Write the columns as copies of a subset of a cyclic group.
Their ambient cosets may lie in a group of arbitrary index.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x t y p : G} {A B D R : Finset G}

def band (R : Finset G) (v : G) := R.image (·*v)

theorem mem_band : p ∈ band R y ↔ ∃ a ∈ R, a*y = p := mem_image

theorem band_one (R : Finset G) : band R 1 = R := by simp [band]

theorem returns_split (h : ∀ a ∈ A, t*a ∉ B) (k : ∀ b ∈ B, t*b ∉ A) :
    returns t (A ∪ B) = returns t A ∪ returns t B := by
  ext a
  simp only [mem_union,mem_returns]
  specialize h a
  specialize k a
  tauto

theorem band_returns (t : G) (R : Finset G) (v : G) :
    #(returns t (band R v)) = #(returns t R) := by
  have eq : returns t (band R v) = band (returns t R) v := by
    ext p
    simp only [mem_returns,mem_band]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,b,hb,e⟩
      rw [← mul_assoc] at e
      exact ⟨a,⟨ha,(mul_right_cancel e) ▸ hb⟩,rfl⟩
    rintro ⟨a,⟨ha,k⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,_,k,mul_assoc _ _ _⟩
  rw [eq,band,card_image_of_injective _ (fun _ _ e => mul_right_cancel e)]

theorem band_stable {J : Subgroup G} (ht : t ∈ J) (sub : ∀ a ∈ A, a ∈ J)
    (no : ∀ a ∈ B, a ∉ J) : returns t (A ∪ B) = returns t A ∪ returns t B := by
  apply returns_split
  · exact fun a ha hb => no _ hb (J.mul_mem ht (sub _ ha))
  exact fun b hb ha => no b hb (by simpa using J.mul_mem (J.inv_mem ht) (sub _ ha))

theorem off_band {J : Subgroup G} (sub : ∀ a ∈ R, a ∈ J) (out : y ∉ J) :
    ∀ a ∈ band R y, a ∉ J := by
  intro a ha q
  obtain ⟨i,hi,rfl⟩ := mem_band.mp ha
  exact out (by simpa using J.mul_mem (J.inv_mem (sub _ hi)) q)

theorem band_separate {J : Subgroup G} (ht : t ∈ J) (sub : ∀ a ∈ R, a ∈ J)
    {v w : G} (out : w*v⁻¹ ∉ J) :
    ∀ a ∈ band R v, t*a ∉ band R w := by
  intro a ha h
  obtain ⟨i,hi,rfl⟩ := mem_band.mp ha
  obtain ⟨j,hj,e⟩ := mem_band.mp h
  apply out
  rw [show w*v⁻¹ = j⁻¹*(t*i) by rw [show j⁻¹*(t*i) = j⁻¹*(t*(i*v))*v⁻¹ by group,← e]; group]
  exact J.mul_mem (J.inv_mem (sub _ hj)) (J.mul_mem ht (sub _ hi))

theorem band_change {J : Subgroup G} (ht : t ∉ J) (sub : ∀ a ∈ R, a ∈ J) (v : G) :
    ∀ a ∈ band R v, t*a ∉ band R v := by
  intro a ha h
  obtain ⟨i,hi,rfl⟩ := mem_band.mp ha
  obtain ⟨j,hj,e⟩ := mem_band.mp h
  rw [← mul_assoc] at e
  apply ht
  simpa only [mul_right_cancel e,mul_inv_cancel_right] using
    J.mul_mem (sub _ hj) (J.inv_mem (sub _ hi))

theorem pair_cross (ha : ∀ a ∈ A, t*a ∉ A) (hb : ∀ b ∈ B, t*b ∉ B) :
    returns t (A ∪ B) ⊆ crossings t A B := by
  intro p hp
  simp only [mem_returns,mem_union] at hp
  simp only [crossings,mem_union,mem_filter]
  specialize ha p
  specialize hb p
  tauto

theorem triple_cross (ha : ∀ a ∈ A, t*a ∉ A) (hb : ∀ b ∈ B, t*b ∉ B)
    (hd : ∀ a ∈ D, t*a ∉ D) :
    returns t (A ∪ (B ∪ D)) ⊆ crossings t A B ∪ crossings t A D ∪ crossings t B D := by
  intro p hp
  simp only [mem_returns,mem_union] at hp
  simp only [crossings,mem_union,mem_filter]
  specialize ha p
  specialize hb p
  specialize hd p
  tauto

theorem three_crossings (h2 : HasUniqueNProd 2 G) (h : Beyond x t)
    (sub : ∀ a ∈ R, a ∈ Subgroup.zpowers x) (v w z : G) :
    #(returns t (band R v ∪ (band R w ∪ band R z))) ≤ 3 := by
  have no := band_change h.off sub
  have le := card_le_card (triple_cross (no v) (no w) (no z))
  refine le.trans ((card_union_le _ _).trans ?_)
  have H (i j : G) : #(crossings t (band R i) (band R j)) ≤ 1 :=
    crossing_count h2 h sub i j
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (H v w) (H v z))) (H w z)

theorem two_directions (h2 : HasUniqueNProd 2 G) (hy : Beyond x y)
    (sub : ∀ a ∈ R, a ∈ Subgroup.zpowers x) (t : G) :
    #(crossings t (band R y) (band R y⁻¹)) ≤ #R := by
  let f := fun a => if t*(a*y) ∈ band R y⁻¹ then a*y else a*y⁻¹
  suffices h : crossings t (band R y) (band R y⁻¹) ⊆ R.image f from
    (card_le_card h).trans card_image_le
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨hp,q⟩ := mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_band.mp hp
    exact mem_image.mpr ⟨_,ha,ite_eq_left q⟩
  obtain ⟨hp,q⟩ := mem_filter.mp h
  obtain ⟨a,ha,rfl⟩ := mem_band.mp hp
  refine mem_image.mpr ⟨a,ha,ite_eq_right ?_⟩
  intro opposite
  obtain ⟨b,hb,e⟩ := mem_band.mp opposite
  obtain ⟨c,hc,k⟩ := mem_band.mp q
  apply hy.no_power h2 (show 0 < 4 by decide)
  have e' : b = t*a*y^2 := by
    rw [← mul_inv_cancel_right b y⁻¹,e,inv_inv,pow_two];group
  have k' : c*y^2 = t*a := by rw [pow_two,← mul_assoc,k];group
  have z : y^4 = c⁻¹*b := by
    rw [e',← k',← mul_assoc,inv_mul_cancel_left,← pow_add]
  rw [z]
  exact (Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem (sub _ hc)) (sub _ hb)

#print axioms mem_band
#print axioms band_one
#print axioms returns_split
#print axioms band_returns
#print axioms band_stable
#print axioms off_band
#print axioms band_separate
#print axioms band_change
#print axioms pair_cross
#print axioms triple_cross
#print axioms three_crossings
#print axioms two_directions

end Kourovka.«20.12»

/-!
## Return bounds of one and three on the contact grids
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {x t y p : G}
variable {C R : Finset G} {u : G} {m : ℕ}

def axisThree (x : G) : Finset G := {1,x,x⁻¹}

def pairGrid (x y : G) : Finset G := fiveGrid x y ∪ band (fiveGrid x y) y⁻¹

structure AvoidStep (x t : G) : Prop where
  ne : t ≠ 1
  fwd : t ≠ x
  back : t ≠ x⁻¹

theorem TwoLayers.avoid (d : TwoLayers x y u C) (hm : 0 < m) : AvoidStep x (u^m) := by
  have co := (Commute.refl u).pow_right m
  refine ⟨positive_power_ne d.up d.une hm,fun e => d.not_commute (e ▸ co),?_⟩
  intro e
  rw [e] at co
  exact d.not_commute (by simpa using co.inv_right)

theorem AvoidStep.axis (h : AvoidStep x t) (h2 : HasUniqueNProd 2 G) :
    #(returns t (axisThree x)) ≤ 1 := by
  have ok (v : G) (hv : v ∈ returns t (axisThree x)) :
      (v = x ∧ t = x⁻¹*x⁻¹) ∨ (v = x⁻¹ ∧ t = x*x) := by
    obtain ⟨hv,hv'⟩ := mem_returns.mp hv
    simp only [axisThree,mem_insert,mem_singleton] at hv hv'
    rcases hv with v0|v1|v2 <;> subst v
    · rw [mul_one] at hv'
      exact (hv'.elim h.ne (fun p => p.elim h.fwd h.back)).elim
    · rcases hv' with e|e|e
      · exact (h.back (eq_inv_of_mul_eq_one_left e)).elim
      · exact (h.ne (mul_right_cancel (e.trans (one_mul _).symm))).elim
      exact .inl ⟨rfl,by rw [← mul_inv_cancel_right t x,e]⟩
    rcases hv' with e|e|e
    · exact (h.fwd (by simpa using eq_inv_of_mul_eq_one_left e)).elim
    · exact .inr ⟨rfl,by rw [← inv_mul_cancel_right t x,e]⟩
    exact (h.ne (mul_right_cancel (e.trans (one_mul _).symm))).elim
  have no (a : G) (e : t = a⁻¹*a⁻¹) (f : t = a*a) : False :=
    up_inv_ne h2 h.ne (by rw [e,mul_inv_rev,inv_inv,← f,e])
  apply card_le_one.mpr
  intro a ha b hb
  rcases ok a ha with ⟨ea,e⟩|⟨ea,e⟩ <;> rcases ok b hb with ⟨eb,f⟩|⟨eb,f⟩ <;>
    subst a <;> subst b
  · rfl
  · exact (no x e f).elim
  · exact (no x f e).elim
  · rfl

theorem AvoidStep.pair (h : AvoidStep x t) :
    #(returns t {1,x⁻¹}) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hv,hv'⟩ := mem_returns.mp ha
  simp only [mem_insert,mem_singleton] at hv hv'
  rcases hv with rfl|rfl
  · rw [mul_one] at hv'
    exact hv'.elim h.ne h.back
  rcases hv' with e|e
  · exact h.fwd (by simpa using eq_inv_of_mul_eq_one_left e)
  exact h.ne (mul_right_cancel (e.trans (one_mul _).symm))

theorem axis_sub (x : G) : ∀ v ∈ axisThree x, v ∈ Subgroup.zpowers x := by
  simp [axisThree,Subgroup.mem_zpowers x]

theorem five_bands (x y : G) :
    fiveGrid x y = axisThree x ∪ band {1,x⁻¹} y := by
  ext a
  simp [fiveGrid,axisThree,band]
  tauto

theorem five_returns (h2 : HasUniqueNProd 2 G) (hy : Beyond x y) (h : AvoidStep x t) :
    #(returns t (fiveGrid x y)) ≤ 1 := by
  rw [five_bands]
  have sub : ∀ v ∈ axisThree x, v ∈ powerGroup x := fun _ hv => cyclic_axis (axis_sub x _ hv)
  by_cases inx : t ∈ powerGroup x
  · have s : ∀ v ∈ ({1,x⁻¹} : Finset G), v ∈ powerGroup x := by
      simp [(powerGroup x).inv_mem (powerGroup_self x)]
    rw [band_stable inx sub (off_band s hy)]
    refine (card_union_le _ _).trans ?_
    rw [band_returns,h.pair,add_zero]
    exact h.axis h2
  have no := band_change (J := powerGroup x) inx sub
  have big : axisThree x ∪ band {1,x⁻¹} y ⊆ band (axisThree x) 1 ∪ band (axisThree x) y := by
    rw [band_one]
    exact union_subset_union (Subset.refl _) (image_subset_image (by simp [axisThree]))
  exact (card_le_card (returns_mono _ big)).trans
    ((card_le_card (pair_cross (no 1) (no y))).trans (crossing_count h2 inx (axis_sub x) _ _))

theorem pair_bands (x y : G) :
    pairGrid x y ⊆ axisThree x ∪ (band (axisThree x) y ∪ band (axisThree x) y⁻¹) := by
  intro a ha
  simp [pairGrid,fiveGrid,axisThree,band] at ha ⊢
  tauto

theorem pair_returns (h2 : HasUniqueNProd 2 G) (hy : Beyond x y) (h : AvoidStep x t) :
    #(returns t (pairGrid x y)) ≤ 3 := by
  apply le_trans (card_le_card (returns_mono t (pair_bands x y)))
  let R := axisThree x
  let K := powerGroup x
  let M := Subgroup.zpowers x
  have sub : ∀ a ∈ R, a ∈ K := fun _ ha => cyclic_axis (axis_sub x _ ha)
  by_cases inx : t ∈ K
  · have out : ∀ a ∈ band R y ∪ band R y⁻¹, a ∉ K := by
      intro a ha
      exact (mem_union.mp ha).elim (off_band sub hy a) (off_band sub hy.flip a)
    rw [band_stable inx sub out]
    refine (card_union_le _ _).trans ?_
    by_cases axi : t ∈ M
    · have ab : y⁻¹*y⁻¹ ∉ M := by
        intro k
        exact hy.no_power h2 (show 0 < 2 by decide) (by simpa [pow_two] using M.inv_mem k)
      have ba : y*(y⁻¹)⁻¹ ∉ M := by
        rw [inv_inv,← pow_two]
        exact hy.no_power h2 (by decide)
      rw [returns_split (band_separate axi (axis_sub x) ab) (band_separate axi (axis_sub x) ba)]
      refine Nat.add_le_add (h.axis h2) (show _ ≤ 2 from ?_)
      apply le_trans (card_union_le _ _)
      rw [band_returns,band_returns]
      exact Nat.add_le_add (h.axis h2) (h.axis h2)
    have no := band_change axi (axis_sub x)
    have zero : #(returns t (axisThree x)) = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro a ha
      have k := no 1
      rw [band_one] at k
      exact k a (mem_returns.mp ha).1 (mem_returns.mp ha).2
    rw [zero,zero_add]
    have r : #(axisThree x) ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
    exact (card_le_card (pair_cross (no y) (no y⁻¹))).trans
      ((two_directions h2 hy (axis_sub x) t).trans r)
  simpa only [band_one] using three_crossings h2 inx (axis_sub x) 1 y y⁻¹

#print axioms TwoLayers.avoid
#print axioms AvoidStep.axis
#print axioms AvoidStep.pair
#print axioms axis_sub
#print axioms five_bands
#print axioms five_returns
#print axioms pair_bands
#print axioms pair_returns

end Kourovka.«20.12»

/-!
## Adding the local return inequalities

We can overestimate the set of outputs which fail to be unique.
Its cost is proportional to the return time.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {L B C V E F P : Finset G} {t u v p : G} {m : ℕ}

def Deficit (L B C : Finset G) (t : G) (m : ℕ) : Prop :=
  ∃ E : Finset G, (∀ p ∈ L*B*C, p ∉ E → SingleAt L B C p) ∧
    m * #E + 2 * #(returns t (L*B*C)) < 2 * #(L*B*C)

theorem Deficit.triple (d : Deficit L B C (u^m) m) (hm : 2 ≤ m) :
    Triple (({1,u} : Finset G)*L) B C := by
  by_contra bad
  obtain ⟨E,ok,lt⟩ := d
  let D := L*B*C
  have one (p : G) (hp : p ∈ D \ E) := ok p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have h := SingleAt.count one bad m hm
  have sub : D ⊆ D \ E ∪ E := by
    intro p hp
    by_cases e : p ∈ E
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,e⟩)
  have le := Nat.mul_le_mul_left m ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.mul_add] at le
  have eq : (m-2)*#D + 2*#D = m*#D := by rw [← add_mul,Nat.sub_add_cancel hm]
  dsimp only [D] at le eq h
  omega

theorem SingleAt.band (h : SingleAt L B C p) (v : G) : SingleAt L B (band C v) (p*v) := by
  obtain ⟨a,ha,b,hb,c,hc,rfl,one⟩ := h
  refine ⟨_,ha,_,hb,c*v,mem_image_of_mem _ hc,(mul_assoc _ _ _).symm,?_⟩
  intro i hi j hj k hk e
  obtain ⟨w,hw,rfl⟩ := mem_band.mp hk
  rw [← mul_assoc (i*j)] at e
  obtain ⟨e1,e2,e3⟩ := one _ hi _ hj _ hw (mul_right_cancel e)
  exact ⟨e1,e2,by rw [e3]⟩

theorem card_band (C : Finset G) (v : G) : #(band C v) = #C :=
  card_image_of_injective _ (fun _ _ eq => mul_right_cancel eq)

theorem mul_band (P C : Finset G) (v : G) : P*band C v = band (P*C) v := by
  ext p
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
    obtain ⟨c,hc,rfl⟩ := mem_band.mp hb
    exact mem_band.mpr ⟨_,mul_mem_mul ha hc,mul_assoc _ _ _⟩
  intro h
  obtain ⟨a,ha,rfl⟩ := mem_band.mp h
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp ha
  exact mem_mul.mpr ⟨b,hb,c*v,mem_image_of_mem _ hc,(mul_assoc _ _ _).symm⟩

theorem Deficit.shift (h : Deficit L B C t m) (v : G) : Deficit L B (band C v) t m := by
  obtain ⟨E,one,lt⟩ := h
  refine ⟨band E v,?_,by rwa [mul_band,card_band,card_band,band_returns]⟩
  intro p hp off
  rw [mul_band] at hp
  obtain ⟨q,hq,rfl⟩ := mem_band.mp hp
  exact (one q hq (fun e => off (mem_image_of_mem _ e))).band v

theorem Deficit.union (h : Deficit L B C t m) (k : Deficit L B V t m)
    (apart : Disjoint (L*B*C) (L*B*V))
    (fwd : ∀ p ∈ L*B*C, t*p ∉ L*B*V) (back : ∀ p ∈ L*B*V, t*p ∉ L*B*C) :
    Deficit L B (C ∪ V) t m := by
  obtain ⟨E,one,a⟩ := h
  obtain ⟨F,two,b⟩ := k
  refine ⟨E ∪ F,?_,?_⟩
  · intro p hp off
    rw [mul_union] at hp
    rcases mem_union.mp hp with s|s
    · apply (one _ s (fun e => off (mem_union_left _ e))).extend subset_union_left
      intro w hw c hc e
      exact (mem_union.mp hc).resolve_right (fun v =>
        disjoint_left.mp apart s (e ▸ mul_mem_mul hw v))
    apply (two _ s (fun e => off (mem_union_right _ e))).extend subset_union_right
    intro w hw c hc e
    exact (mem_union.mp hc).resolve_left (fun v =>
      disjoint_left.mp apart (e ▸ mul_mem_mul hw v) s)
  rw [mul_union,returns_split fwd back,card_union_of_disjoint apart,mul_add]
  have size := Nat.mul_le_mul_left m (card_union_le E F)
  rw [Nat.mul_add] at size
  have cells := card_union_le (returns t (L*B*C)) (returns t (L*B*V))
  omega

theorem Deficit.separate (h : Deficit L B C t m) (k : Deficit L B V t m)
    (ht : t ∈ J) (sub : ∀ p ∈ L*B, p ∈ J)
    (ne : ∀ c ∈ C, ∀ v ∈ V, v*c⁻¹ ∉ J) : Deficit L B (C ∪ V) t m := by
  have sep (p : G) (hp : p ∈ L*B*C) (q : G) (hq : q ∈ L*B*V) : q*p⁻¹ ∉ J := by
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_mul.mp hp
    obtain ⟨b,hb,v,hv,rfl⟩ := mem_mul.mp hq
    intro e
    apply ne c hc v hv
    have key := J.mul_mem (J.mul_mem (J.inv_mem (sub _ hb)) e) (sub _ ha)
    rw [show v*c⁻¹ = b⁻¹*(b*v*(a*c)⁻¹)*a by group]
    exact key
  refine h.union k (disjoint_left.mpr (fun p hp hq => sep p hp p hq (by simp)))
    (fun p hp hq => sep _ hp _ hq (by simpa only [mul_inv_cancel_right] using ht)) ?_
  intro q hq hp
  exact sep _ hp _ hq (by rw [show q*(t*q)⁻¹ = t⁻¹ by group]; exact J.inv_mem ht)

#print axioms Deficit.triple
#print axioms SingleAt.band
#print axioms card_band
#print axioms mul_band
#print axioms Deficit.shift
#print axioms Deficit.union
#print axioms Deficit.separate

end Kourovka.«20.12»

/-!
## Unique outputs and the return count on a single column
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y t v p u : G} {C L B R : Finset G} {m : ℕ}

omit [DecidableEq G] in
theorem Beyond.off_inv (h : Beyond x y) : Beyond x⁻¹ y := by
  intro k
  apply h
  obtain ⟨i,j,hi,hj,r⟩ := mem_powerGroup.mp k
  refine mem_powerGroup.mpr ⟨i,j,hi,hj,?_⟩
  unfold PowerRatio at r ⊢
  rw [inv_pow,inv_pow,inv_inv] at r
  rcases r with e|e
  · left
    calc
      x^i*y = x^i*(y*(x^j)⁻¹)*x^j := by group
      _ = _ := by rw [← e];group
  · right
    calc
      x^i*y = x^i*(y*x^j)*(x^j)⁻¹ := by group
      _ = _ := by rw [← e];group

theorem grid_flip (x y : G) : fiveGrid x y = fiveGrid x⁻¹ (x⁻¹*y) := by
  ext a
  simp [fiveGrid]
  tauto

structure StraightGrid (x y : G) : Prop where
  up : HasUniqueNProd 2 G
  not_cyclic : ∀ z : G, ¬ (x ∈ Subgroup.zpowers z ∧ y ∈ Subgroup.zpowers z)

omit [DecidableEq G] in
theorem StraightGrid.off_axis (d : StraightGrid x y) : y ∉ Subgroup.zpowers x :=
  fun h => d.not_cyclic x ⟨Subgroup.mem_zpowers x,h⟩

omit [DecidableEq G] in
theorem StraightGrid.other_off (d : StraightGrid x y) : x ∉ Subgroup.zpowers y :=
  fun h => d.not_cyclic y ⟨h,Subgroup.mem_zpowers y⟩

omit [DecidableEq G] in
theorem StraightGrid.xne (d : StraightGrid x y) : x ≠ 1 :=
  fun h => d.other_off (by rw [h];exact (Subgroup.zpowers y).one_mem)

omit [DecidableEq G] in
theorem StraightGrid.yne (d : StraightGrid x y) : y ≠ 1 :=
  fun h => d.off_axis (by rw [h];exact (Subgroup.zpowers x).one_mem)

theorem TwoLayers.straight (d : TwoLayers x y u C) : StraightGrid x y :=
  ⟨d.up,d.not_cyclic⟩

theorem StraightGrid.five_count (d : StraightGrid x y) :
    #(fiveGrid x y) = 5 := by
  have axis := axis_sub x
  have dis : Disjoint (axisThree x) (band {1,x⁻¹} y) := by
    apply disjoint_left.mpr
    intro a ha k
    exact off_band (R := {1,x⁻¹}) (by simp [Subgroup.mem_zpowers x]) d.off_axis a k (axis a ha)
  rw [five_bands,card_union_of_disjoint dis,card_band]
  simp [axisThree,Ne.symm d.xne,Ne.symm (inv_ne_one.mpr d.xne),
    Ne.symm (up_inv_ne d.up d.xne)]

theorem TwoLayers.five_count (d : TwoLayers x y u C) : #(fiveGrid x y) = 5 :=
  d.straight.five_count

theorem grid_last (x y : G) : band (fiveGrid x y) y⁻¹ =
    band (axisThree x) y⁻¹ ∪ {1,x⁻¹} := by
  ext a
  simp [band,fiveGrid,axisThree]
  tauto

theorem grid_pair_eq (x y : G) :
    fiveGrid x y * {1,y⁻¹} = pairGrid x y := by
  ext a
  simp only [pairGrid,mem_union,mem_band,mem_mul,mem_insert,mem_singleton]
  constructor
  · rintro ⟨p,hp,v,e,rfl⟩
    rcases e with rfl|rfl
    · exact .inl (by simpa)
    exact .inr ⟨_,hp,rfl⟩
  rintro (h|⟨p,hp,rfl⟩)
  · exact ⟨_,h,1,.inl rfl,mul_one _⟩
  exact ⟨_,hp,_,.inr rfl,rfl⟩

theorem TwoLayers.pair_disjoint (d : TwoLayers x y u C) (hy : Beyond x y) :
    Disjoint (fiveGrid x y) (band (axisThree x) y⁻¹) := by
  let M := Subgroup.zpowers x
  have sep : y⁻¹*y⁻¹ ∉ M := by
    intro k
    exact hy.no_power d.up (show 0 < 2 by decide) (by simpa [pow_two] using M.inv_mem k)
  have all := band_separate M.one_mem (axis_sub x) sep
  apply disjoint_left.mpr
  intro a h b
  rw [five_bands] at h
  rcases mem_union.mp h with k|k
  · exact off_band (axis_sub x) hy.flip.off a b (axis_sub x a k)
  have k' : a ∈ band (axisThree x) y :=
    image_subset_image (show ({1,x⁻¹} : Finset G) ⊆ axisThree x by simp [axisThree]) k
  exact all a k' (by simpa using b)

theorem StraightGrid.pair_count (d : StraightGrid x y)
    (sep : Disjoint (fiveGrid x y) (band (axisThree x) y⁻¹)) :
    #(pairGrid x y) = 8 := by
  have eq : pairGrid x y = fiveGrid x y ∪ band (axisThree x) y⁻¹ := by
    rw [pairGrid,grid_last]
    ext a
    simp only [fiveGrid,mem_insert,mem_singleton,mem_union]
    tauto
  rw [eq,card_union_of_disjoint sep,d.five_count,card_band]
  simp [axisThree,Ne.symm d.xne,Ne.symm (inv_ne_one.mpr d.xne),
    Ne.symm (up_inv_ne d.up d.xne)]

theorem TwoLayers.pair_count (d : TwoLayers x y u C) (hy : Beyond x y) :
    #(pairGrid x y) = 8 := d.straight.pair_count (d.pair_disjoint hy)

theorem single_at_last (one : ∀ g, Multiple L B g → g = 1)
    (hp : p ∈ L*B*R) (off : p ∉ R)
    (agree : ∀ a ∈ L*B, ∀ c ∈ R, ∀ b ∈ L*B, ∀ v ∈ R,
      a*c = p → b*v = p → v = c) : SingleAt L B R p := by
  obtain ⟨q,hq,c,hc,rfl⟩ := mem_mul.mp hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hq
  refine ⟨a,ha,b,hb,c,hc,rfl,?_⟩
  intro i hi j hj v hv e
  have k := agree _ (mul_mem_mul ha hb) _ hc _ (mul_mem_mul hi hj) _ hv rfl e
  rw [k] at e
  have h := mul_right_cancel e
  have l : i = a := by
    by_contra ne
    exact off (by rw [one _ ⟨i,hi,j,hj,a,ha,b,hb,ne,h,rfl⟩,one_mul]; exact hc)
  exact ⟨l,mul_left_cancel (l ▸ h : a*j = a*b),k⟩

theorem plain_pair_single (sep : Disjoint (fiveGrid x y) (band (axisThree x) y⁻¹))
    (w : L*B = fiveGrid x y) (one : ∀ g, Multiple L B g → g = 1)
    (hp : p ∈ L*B*{1,y⁻¹}) (off : p ∉ ({1,x⁻¹,y⁻¹} : Finset G)) :
    SingleAt L B {1,y⁻¹} p := by
  have no : p ∈ fiveGrid x y → p ∈ band (fiveGrid x y) y⁻¹ → False := by
    intro a h
    rw [grid_last] at h
    rcases mem_union.mp h with b|b
    · exact disjoint_left.mp sep a b
    simp only [mem_insert,mem_singleton] at b off
    tauto
  apply single_at_last one hp (fun e => off (by
    simp only [mem_insert,mem_singleton] at e ⊢
    tauto))
  rw [w]
  intro a ha c hc b hb v hv e f
  simp only [mem_insert,mem_singleton] at hc hv
  rcases hc with rfl|rfl <;> rcases hv with rfl|rfl
  · rfl
  · exact (no (by rw [← e,mul_one];exact ha) (mem_band.mpr ⟨_,hb,f⟩)).elim
  · exact (no (by rw [← f,mul_one];exact hb) (mem_band.mpr ⟨_,ha,e⟩)).elim
  · rfl

theorem TwoLayers.pair_single (d : TwoLayers x y u C) (hy : Beyond x y)
    (w : L*B = fiveGrid x y) (one : ∀ g, Multiple L B g → g = 1)
    (hp : p ∈ L*B*{1,y⁻¹}) (off : p ∉ ({1,x⁻¹,y⁻¹} : Finset G)) :
    SingleAt L B {1,y⁻¹} p := plain_pair_single (d.pair_disjoint hy) w one hp off

#print axioms Beyond.off_inv
#print axioms grid_flip
#print axioms StraightGrid.off_axis
#print axioms StraightGrid.other_off
#print axioms StraightGrid.xne
#print axioms StraightGrid.yne
#print axioms TwoLayers.straight
#print axioms StraightGrid.five_count
#print axioms TwoLayers.five_count
#print axioms grid_last
#print axioms grid_pair_eq
#print axioms TwoLayers.pair_disjoint
#print axioms StraightGrid.pair_count
#print axioms TwoLayers.pair_count
#print axioms single_at_last
#print axioms plain_pair_single
#print axioms TwoLayers.pair_single

end Kourovka.«20.12»

/-!
## Column partitions without an index assumption
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u t c v : G} {L A B C T : Finset G} {m : ℕ} {J : Subgroup G}

noncomputable def column (J : Subgroup G) (C : Finset G) (c : G) : Finset G := by
  classical
  exact C.filter (fun v => v*c⁻¹ ∈ J)

omit [DecidableEq G] in
theorem mem_column : v ∈ column J C c ↔ v ∈ C ∧ v*c⁻¹ ∈ J := by
  classical
  exact mem_filter

omit [DecidableEq G] in
theorem column_center (J : Subgroup G) (hc : c ∈ C) : c ∈ column J C c :=
  mem_column.mpr ⟨hc,by simp⟩

omit [DecidableEq G] in
theorem column_subset : column J C c ⊆ C := fun _ hv => (mem_column.mp hv).1

omit [DecidableEq G] in
theorem column_link {q : G} (hv : v ∈ column J C c) (hq : q ∈ column J C v) :
    q ∈ column J C c := by
  refine mem_column.mpr ⟨(mem_column.mp hq).1,?_⟩
  simpa only [← mul_assoc,inv_mul_cancel_right] using
    J.mul_mem (mem_column.mp hq).2 (mem_column.mp hv).2

theorem column_disjoint (hv : v ∈ C \ column J C c) :
    column J (C \ column J C c) v = column J C v := by
  ext a
  simp only [mem_column,mem_sdiff]
  obtain ⟨_,out⟩ := mem_sdiff.mp hv
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun k =>
    out (column_link (mem_column.mpr k)
      (mem_column.mpr ⟨(mem_sdiff.mp hv).1,by simpa only [mul_inv_rev,inv_inv] using J.inv_mem h.2⟩))⟩,h.2⟩⟩

omit [DecidableEq G] in
theorem bad_column (bad : ¬ Triple A B C) (J : Subgroup G)
    (ha : ∀ a ∈ A, a ∈ J) (hb : ∀ b ∈ B, b ∈ J) (v : G) :
    ¬ Triple A B (column J C v) := by
  rintro ⟨a,aa,b,bb,c,cc,one⟩
  obtain ⟨hc,cJ⟩ := mem_column.mp cc
  apply bad
  refine ⟨a,aa,b,bb,c,hc,?_⟩
  intro i hi j hj k hk e
  have h := J.mul_mem (J.inv_mem (J.mul_mem (ha _ hi) (hb _ hj)))
    (J.mul_mem (J.mul_mem (ha _ aa) (hb _ bb)) cJ)
  rw [← mul_assoc (a*b),← e,mul_assoc (i*j),inv_mul_cancel_left] at h
  exact one _ hi _ hj _ (mem_column.mpr ⟨hk,h⟩) e

theorem Deficit.columns (ht : t ∈ J) (sub : ∀ p ∈ L*B, p ∈ J)
    (hc : C.Nonempty) (all : ∀ v ∈ C, Deficit L B (column J C v) t m) :
    Deficit L B C t m := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨c,hc⟩ := hc
    let P := column J C c
    let R := C \ P
    have p : P ⊆ C := column_subset
    have eq : P ∪ R = C := union_sdiff_of_subset p
    have d := all _ hc
    change Deficit L B P t m at d
    rcases R.eq_empty_or_nonempty with e|ne
    · rw [e,union_empty] at eq
      exact eq ▸ d
    have lt : R ⊂ C :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hc)).2 (column_center J hc)⟩
    have f := ih R lt ne (fun v hv => by
      rw [column_disjoint hv]
      exact all v (mem_sdiff.mp hv).1)
    have sep (a : G) (ha : a ∈ P) (v : G) (hv : v ∈ R) : v*a⁻¹ ∉ J :=
      fun k => (mem_sdiff.mp hv).2
        (column_link ha (mem_column.mpr ⟨(mem_sdiff.mp hv).1,k⟩))
    rw [← eq]
    exact d.separate f ht sub sep

def AnchorColumn (x y : G) (V : Finset G) : Prop :=
  ∃ v : G, V = {v} ∨ V = {v,y⁻¹*v} ∨ V = {v,y⁻¹*x*v}

theorem AnchorColumn.small (h : AnchorColumn x y T) : #T ≤ 2 := by
  obtain ⟨v,e|e|e⟩ := h
  · rw [e];simp
  · rw [e];exact (card_insert_le _ _).trans (by simp)
  rw [e];exact (card_insert_le _ _).trans (by simp)

theorem TwoLayers.single_deficit (d : TwoLayers x y u C) (hy : Beyond x y)
    (hm : 2 ≤ m) (small : m ≤ 7) :
    Deficit {1,x⁻¹} {1,x,y} {1} (u^m) m := by
  refine ⟨{1},fun p hp off => single_at_last d.only hp off ?_,?_⟩
  · exact fun _ _ _ ha _ _ _ hb _ _ => (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm
  have c := five_returns d.up hy (d.avoid (show 0 < m by omega))
  rw [five_grid,show ({1} : Finset G) = 1 by rfl,mul_one,card_one,d.five_count]
  omega

theorem TwoLayers.pair_deficit (d : TwoLayers x y u C) (hy : Beyond x y)
    (hm : 2 ≤ m) (small : m ≤ 3)
    (w : L*B = fiveGrid x y) (one : ∀ g, Multiple L B g → g = 1) :
    Deficit L B {1,y⁻¹} (u^m) m := by
  refine ⟨{1,x⁻¹,y⁻¹},fun _ hp off => d.pair_single hy w one hp off,?_⟩
  have c := pair_returns d.up hy (d.avoid (show 0 < m by omega))
  have r : #({1,x⁻¹,y⁻¹} : Finset G) ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  have n := Nat.mul_le_mul small r
  rw [w,grid_pair_eq,d.pair_count hy]
  omega

theorem TwoLayers.anchor_deficit (d : TwoLayers x y u C) (hy : Beyond x y)
    (hm : 2 ≤ m) (small : m ≤ 3) (anchor : AnchorColumn x y T) :
    Deficit {1,x⁻¹} {1,x,y} T (u^m) m := by
  obtain ⟨v,h|h|h⟩ := anchor <;> subst T
  · simpa only [band,image_singleton,one_mul] using (d.single_deficit hy hm (by omega)).shift v
  · simpa only [band,image_insert,image_singleton,one_mul] using
      (d.pair_deficit hy hm small (five_grid x y) d.only).shift v
  have j := d.flip.pair_deficit hy.shear.off_inv hm small
    ((five_grid x y).trans (grid_flip x y)) d.only
  simpa only [band,image_insert,image_singleton,one_mul,mul_inv_rev,inv_inv] using j.shift v

theorem TwoLayers.heavy (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J) (hm : 2 ≤ m) (small : m ≤ 3) (per : u^m ∈ J) :
    ∃ c ∈ C, ¬ AnchorColumn x y (column J C c) := by
  by_contra! ok
  have g := Deficit.columns per (five_grid_mem hx hj) d.last
    (fun c hc => d.anchor_deficit hy hm small (ok c hc))
  exact d.split (g.triple hm)

#print axioms mem_column
#print axioms column_center
#print axioms column_subset
#print axioms column_link
#print axioms column_disjoint
#print axioms bad_column
#print axioms Deficit.columns
#print axioms AnchorColumn.small
#print axioms TwoLayers.single_deficit
#print axioms TwoLayers.pair_deficit
#print axioms TwoLayers.anchor_deficit
#print axioms TwoLayers.heavy

end Kourovka.«20.12»

/-!
## Four distinct right cosets from the two anchor shapes

All occupied cosets are singletons or have one of the two prescribed
ratios. There is no bound on the size of the last set.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u : G} {C V : Finset G} {J : Subgroup G}

def middleGroup (x y : G) : Subgroup G := Subgroup.closure ({x,y} : Set G)

omit [DecidableEq G] in
theorem middle_x (x y : G) : x ∈ middleGroup x y := Subgroup.subset_closure (by simp)

omit [DecidableEq G] in
theorem middle_y (x y : G) : y ∈ middleGroup x y := Subgroup.subset_closure (by simp)

omit [DecidableEq G] in
theorem middle_le (hx : x ∈ J) (hy : y ∈ J) : middleGroup x y ≤ J :=
  (Subgroup.closure_le J).mpr (by simp [Set.insert_subset_iff,hx,hy])

theorem TwoLayers.full (d : TwoLayers x y u C) :
    #({1,x⁻¹,u,u*x⁻¹} : Finset G) = 4 :=
  (full_grid d.up d.bad (by simp) (by simp) d.last
    ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)) d.size.le).1

theorem TwoLayers.separate (d : TwoLayers x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (light : ∀ c ∈ C, AnchorColumn x y (column J C c)) : u ∉ J := by
  intro hu
  obtain ⟨c,hc⟩ := d.last
  have bad := bad_column d.bad J (by simp [J.inv_mem hx,hu,J.mul_mem hu (J.inv_mem hx)])
    (by simp [hx,hy]) c
  have le := (full_grid d.up bad (by simp) (by simp)
    ⟨_,column_center J hc⟩ d.full.le d.size.le).2.2
  have small := (light c hc).small
  omega

theorem TwoLayers.live (d : TwoLayers x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (sep : u ∉ J) :
    ActiveIn (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) C {1,u} := by
  have hl : ∀ v ∈ ({1,x⁻¹} : Finset G), v ∈ J := by simp [J.inv_mem hx]
  apply block_active d.bad sep hl hl (by simp [hx,hy]) _ d.only d.only
  intro a ha
  rw [← four_ordered] at ha
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp ha
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact .inl (by rw [one_mul];exact hw)
  exact .inr ⟨_,hw,rfl⟩

theorem TwoLayers.marks (d : TwoLayers x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (sep : u ∉ J) : Marking {1,x⁻¹,u,u*x⁻¹} {1,x,y} C 1 u := by
  have h (p : G) (hp : Active {1,x⁻¹,u,u*x⁻¹} {1,x,y} C p) : p = 1 ∨ p = u := by
    obtain ⟨hp,c,hc,one⟩ := hp
    simpa only [mem_insert,mem_singleton] using d.live hx hy sep p hp c hc one
  obtain ⟨a,b,g⟩ := marking_exists d.up d.bad d.full d.size d.last
  have ne := g.ne
  rcases h a g.first with w|w <;> rcases h b g.second with v|v
  · exact (ne (w.trans v.symm)).elim
  · rwa [w,v] at g
  · rw [w,v] at g
    exact g.symm
  exact (ne (w.trans v.symm)).elim

theorem TwoLayers.ray (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (sep : u ∉ middleGroup x y) (V : Finset G) :
    ∃ k : ℕ, k ≤ #V ∧ ¬ covered (middleGroup x y) V (u*x^k) := by
  have g := d.marks (middle_x x y) (middle_y x y) sep
  have h := g.infinite_middle_index d.up d.bad d.full d.size d.last
    (i := 1) (j := x)
    ⟨by simp,1,by simp,by simp⟩ ⟨by simp,x⁻¹,by simp,by simp⟩ d.xne.symm
    ⟨by simp,u,by simp,by simp⟩ ⟨by simp,u*x⁻¹,by simp,by simp⟩
    (by simp [powerGroup_self x,hy]) (J := middleGroup x y)
    (by simpa only [inv_one,one_mul] using middle_le (powerGroup_self x) hy) V
  simpa only [inv_one,one_mul] using h

theorem TwoLayers.no_short_return (d : TwoLayers x y u C)
    (hx : x ∈ J) (hy : y ∈ J) (away : Beyond x y)
    (light : ∀ c ∈ C, AnchorColumn x y (column J C c))
    (m : ℕ) (pos : 0 < m) (small : m ≤ 3) : u^m ∉ J := by
  intro per
  by_cases h : m = 1
  · rw [h,pow_one] at per
    exact d.separate hx hy light per
  obtain ⟨c,hc,no⟩ := d.heavy away hx hy (by omega) small per
  exact no (light c hc)

omit [DecidableEq G] in
theorem small_period (cov : ∀ k : ℕ, k ≤ #V → covered J V (u^k)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ #V ∧ u^m ∈ J := by
  by_contra! no
  choose! f hf hit using cov
  have lt : #V < #(range (#V+1)) := by simp
  obtain ⟨a,ha,b,hb,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := f)
    lt (fun k hk => hf _ (Nat.le_of_lt_succ (mem_range.mp hk)))
  have diff {i j : ℕ} (hi : i ∈ range (#V+1)) (hj : j ∈ range (#V+1))
      (ij : i < j) (eq : f i = f j) : False := by
    have si := hit i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have sj := hit j hj'
    rw [eq] at si
    apply no (j-i) (by omega) (by omega)
    convert J.mul_mem sj (J.inv_mem si) using 1
    rw [show u^j = u^(j-i)*u^i by rw [← pow_add,Nat.sub_add_cancel ij.le]]
    group
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact diff ha hb h e
  · exact diff hb ha h e.symm

theorem TwoLayers.four_cosets (d : TwoLayers x y u C)
    (light : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c))
    (V : Finset G) (le : #V ≤ 3) :
    ∃ k : ℕ, k ≤ #V ∧
      (¬ covered (middleGroup x y) V (u^k) ∨ ¬ covered (middleGroup x y) V (u*x^k)) := by
  by_contra! cover
  by_cases hy : y ∈ powerGroup x
  · obtain ⟨k,hk,out⟩ := d.ray hy (d.separate (middle_x x y) (middle_y x y) light) V
    exact out (cover k hk).2
  obtain ⟨m,hm,sm,per⟩ := small_period (V := V) (fun k hk => (cover k hk).1)
  exact d.no_short_return (middle_x x y) (middle_y x y) hy light m hm (sm.trans le) per

#print axioms middle_x
#print axioms middle_y
#print axioms middle_le
#print axioms TwoLayers.full
#print axioms TwoLayers.separate
#print axioms TwoLayers.live
#print axioms TwoLayers.marks
#print axioms TwoLayers.ray
#print axioms TwoLayers.no_short_return
#print axioms small_period
#print axioms TwoLayers.four_cosets

end Kourovka.«20.12»
