/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import translated_paths
public import marked_grids
public import relative_powers

@[expose] public section

/-!
## Runs through singleton cosets

We use right cosets Jc and left multiplication by u. No normality
or finite index condition on J is needed.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {W C S D : Finset G} {g u c : G} {m : ℕ}

/-- C meets Jc only at c, for each c in S. -/
structure LoneColumns (J : Subgroup G) (C S : Finset G) : Prop where
  sub : S ⊆ C
  alone : ∀ c ∈ S, ∀ v ∈ C, v*c⁻¹ ∈ J → v = c

theorem LoneColumns.read (s : LoneColumns J C S) (w : ∀ v ∈ W, v ∈ J)
    (hc : c ∈ S) (hj : g*c⁻¹ ∈ J) (hg : g ∈ W*C) : g*c⁻¹ ∈ W := by
  obtain ⟨p,hp,v,hv,rfl⟩ := mem_mul.mp hg
  rw [mul_assoc] at hj
  have h := J.mul_mem (J.inv_mem (w p hp)) hj
  rw [inv_mul_cancel_left] at h
  rwa [s.alone c hc v hv h,mul_inv_cancel_right]

theorem LoneColumns.keep (s : LoneColumns J C S) (w : ∀ v ∈ W, v ∈ J)
    {p : G} (hp : p ∈ W*S) (hj : g*p⁻¹ ∈ J) (hg : g ∈ W*C) : g ∈ W*S := by
  obtain ⟨v,hv,c,hc,rfl⟩ := mem_mul.mp hp
  have h := J.mul_mem hj (w _ hv)
  rw [mul_inv_rev,← mul_assoc,inv_mul_cancel_right] at h
  exact mem_mul.mpr ⟨_,s.read w hc h hg,_,hc,inv_mul_cancel_right _ _⟩

def LeftRun (D : Finset G) (u : G) (m : ℕ) : Prop :=
  ∃ g : G, ∀ i : ℕ, i ≤ m → u^i*g ∈ D

omit [DecidableEq G] in
theorem LeftRun.flip (h : LeftRun D u m) : LeftRun D u⁻¹ m := by
  obtain ⟨g,hg⟩ := h
  refine ⟨u^m*g,fun i hi => ?_⟩
  rw [inv_pow,show u^m = u^i*u^(m-i) by rw [← pow_add,Nat.add_sub_of_le hi],
    ← mul_assoc,inv_mul_cancel_left]
  exact hg (m-i) (by omega)

theorem left_exit (h2 : HasUniqueNProd 2 G) (hu : u ≠ 1) (hd : D.Nonempty) :
    ∃ g ∈ D, u⁻¹*g ∉ D := by
  obtain ⟨x,hx,out⟩ := shift_exit h2 hu hd.inv
  refine ⟨x⁻¹,mem_inv.mp hx |>.elim (fun v h => ?_),?_⟩
  · obtain ⟨hv,rfl⟩ := h
    simpa
  · intro h
    exact out (mem_inv.mpr ⟨_,h,by group⟩)

theorem LeftRun.start (h : LeftRun D u m) (h2 : HasUniqueNProd 2 G) (hu : u ≠ 1) :
    ∃ g ∈ D, u⁻¹*g ∉ D ∧ ∀ i : ℕ, i ≤ m → u^i*g ∈ D := by
  classical
  let E := D.filter fun p => ∀ i : ℕ, i ≤ m → u^i*p ∈ D
  obtain ⟨v,hv⟩ := h
  have ne : E.Nonempty := ⟨v,mem_filter.mpr ⟨by simpa using hv 0 (by omega),hv⟩⟩
  obtain ⟨g,hg,out⟩ := left_exit h2 hu ne
  obtain ⟨hd,run⟩ := mem_filter.mp hg
  refine ⟨g,hd,?_,run⟩
  intro prev
  apply out
  refine mem_filter.mpr ⟨prev,fun i hi => ?_⟩
  cases i with
  | zero => simpa
  | succ i =>
    rw [pow_succ,mul_assoc,mul_inv_cancel_left]
    exact run _ (by omega)

theorem LeftRun.endpoint (h : LeftRun (W*S) u m)
    (h2 : HasUniqueNProd 2 G) (hu : u ≠ 1) (hm : 0 < m) (per : u^m ∈ J)
    (s : LoneColumns J C S) (w : ∀ v ∈ W, v ∈ J)
    (prev : ∀ p ∈ W*S, p ∉ S → u⁻¹*p ∈ W*C) :
    u^m ∈ W := by
  obtain ⟨v,hv,out,run⟩ := h.start h2 hu
  have center : v ∈ S := by
    by_contra off
    apply out
    apply s.keep w (run (m-1) (by omega)) _ (prev _ hv off)
    have p := J.inv_mem per
    rw [show u⁻¹*v*(u^(m-1)*v)⁻¹ = (u^m)⁻¹ by
      conv => rhs; rw [← Nat.sub_add_cancel hm,pow_succ]
      group]
    exact p
  have last := (mul_subset_mul (Subset.refl W) s.sub) (run m le_rfl)
  simpa only [mul_inv_cancel_right] using
    s.read w center (by simpa only [mul_inv_cancel_right] using per) last

theorem LeftRun.powers (h : LeftRun (W*S) u m)
    (h2 : HasUniqueNProd 2 G) (hu : u ≠ 1) (hm : 0 < m) (per : u^m ∈ J)
    (s : LoneColumns J C S) (w : ∀ v ∈ W, v ∈ J)
    (step : ∀ p ∈ W*S, p ∉ S → u⁻¹*p ∈ W*C ∧ u*p ∈ W*C) :
    u^m ∈ W ∧ (u^m)⁻¹ ∈ W := by
  have a := h.endpoint h2 hu hm per s w (fun _ hp e => (step _ hp e).1)
  have b := h.flip.endpoint h2 (inv_ne_one.mpr hu) hm (by rw [inv_pow]; exact J.inv_mem per)
    s w (fun _ hp e => by rw [inv_inv]; exact (step _ hp e).2)
  exact ⟨a,by rwa [inv_pow] at b⟩

#print axioms LoneColumns.read
#print axioms LoneColumns.keep
#print axioms LeftRun.flip
#print axioms left_exit
#print axioms LeftRun.start
#print axioms LeftRun.endpoint
#print axioms LeftRun.powers

end Kourovka.«20.12»

/-!
## Two copies of a layer

A unique local output forces two neighbors in the unshifted layer.
The translated layers may overlap even on the first coordinate.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {L B W C S D : Finset G} {g u v c : G} {m : ℕ}

def SingleAt (L B C : Finset G) (g : G) : Prop :=
  ∃ a ∈ L, ∃ b ∈ B, ∃ c ∈ C, a*b*c = g ∧
    ∀ i ∈ L, ∀ j ∈ B, ∀ k ∈ C, i*j*k = g → i = a ∧ j = b ∧ k = c

theorem SingleAt.opposite (h : SingleAt L B C g)
    (bad : ¬ Triple (({u,v} : Finset G)*L) B C) : v⁻¹*(u*g) ∈ L*B*C := by
  obtain ⟨a,ha,b,hb,k,hk,rfl,one⟩ := h
  by_contra out
  apply bad
  refine ⟨u*a,mul_mem_mul (by simp) ha,b,hb,k,hk,?_⟩
  intro z hz i hi j hj eq
  obtain ⟨t,ht,p,hp,rfl⟩ := mem_mul.mp hz
  rw [mul_assoc t,mul_assoc t,mul_assoc u,mul_assoc u] at eq
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · obtain ⟨e1,e2,e3⟩ := one p hp i hi j hj (mul_left_cancel eq)
    exact ⟨by rw [e1],e2,e3⟩
  · exfalso
    apply out
    rw [←eq,inv_mul_cancel_left]
    exact mul_mem_mul (mul_mem_mul hp hi) hj

theorem SingleAt.neighbors (h : SingleAt L B C g)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C) :
    u⁻¹*g ∈ L*B*C ∧ u*g ∈ L*B*C := by
  have rev : ¬ Triple (({u,1} : Finset G)*L) B C := by rwa [pair_comm]
  exact ⟨by simpa using h.opposite bad,by simpa using h.opposite rev⟩

theorem SingleAt.extend (h : SingleAt L B S g) (sub : S ⊆ C)
    (stay : ∀ p ∈ L*B, ∀ c ∈ C, p*c = g → c ∈ S) : SingleAt L B C g := by
  obtain ⟨a,ha,b,hb,k,hk,rfl,one⟩ := h
  exact ⟨a,ha,b,hb,k,sub hk,rfl,fun i hi j hj v hv eq =>
    one i hi j hj v (stay _ (mul_mem_mul hi hj) v hv eq) eq⟩

theorem LoneColumns.single (s : LoneColumns J C S) (w : ∀ v ∈ L*B, v ∈ J)
    (one : ∀ p, Multiple L B p → p = 1) (hp : g ∈ L*B*S) (off : g ∉ S) :
    SingleAt L B C g := by
  obtain ⟨p,hp0,c,hc,rfl⟩ := mem_mul.mp hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp0
  refine ⟨a,ha,b,hb,c,s.sub hc,rfl,?_⟩
  intro i hi j hj k hk eq
  have key := J.mul_mem (J.inv_mem (w _ (mul_mem_mul hi hj))) (w _ (mul_mem_mul ha hb))
  have ek : k = c := by
    apply s.alone c hc k hk
    rw [show k*c⁻¹ = (i*j)⁻¹*(a*b) by
      rw [show a*b = i*j*k*c⁻¹ by rw [eq,mul_inv_cancel_right]]
      group]
    exact key
  rw [ek] at eq
  have e := mul_right_cancel eq
  have ea : i = a := by
    by_contra ne
    exact off (by rw [one _ ⟨i,hi,j,hj,a,ha,b,hb,ne,e,rfl⟩,one_mul]; exact hc)
  exact ⟨ea,mul_left_cancel (ea ▸ e : a*j = a*b),ek⟩

theorem LoneColumns.powers (s : LoneColumns J C S) (w : ∀ v ∈ L*B, v ∈ J)
    (one : ∀ p, Multiple L B p → p = 1)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (h2 : HasUniqueNProd 2 G) (hu : u ≠ 1) (hm : 0 < m) (per : u^m ∈ J)
    (run : LeftRun (L*B*S) u m) :
    u^m ∈ L*B ∧ (u^m)⁻¹ ∈ L*B :=
  run.powers h2 hu hm per s w (fun _ hp off => (s.single w one hp off).neighbors bad)

theorem LoneColumns.cross (s : LoneColumns J C S) (w : ∀ v ∈ L*B, v ∈ J)
    (one : ∀ p, Multiple L B p → p = 1)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (h2 : HasUniqueNProd 2 G) (hu : u ≠ 1) (per : u^2 ∈ J)
    (no : ¬ (u^2 ∈ L*B ∧ (u^2)⁻¹ ∈ L*B)) (hp : g ∈ L*B*S) (off : g ∉ S) :
    u⁻¹*g ∈ ((L*B*C) \ (L*B*S)) ∧ u*g ∈ ((L*B*C) \ (L*B*S)) := by
  obtain ⟨back,fwd⟩ := (s.single w one hp off).neighbors bad
  have miss : ¬ (u⁻¹*g ∈ L*B*S ∧ u*g ∈ L*B*S) := by
    rintro ⟨b,f⟩
    apply no
    apply s.powers w one bad h2 hu (by decide) per
    refine ⟨u⁻¹*g,fun i h => ?_⟩
    interval_cases i
    · simpa
    · simpa
    · rw [pow_two,mul_assoc u,mul_inv_cancel_left]
      exact f
  have e : u*g*(u⁻¹*g)⁻¹ ∈ J := by rw [show u*g*(u⁻¹*g)⁻¹ = u^2 by rw [pow_two]; group]; exact per
  have e' : u⁻¹*g*(u*g)⁻¹ ∈ J := by simpa only [mul_inv_rev,inv_inv] using J.inv_mem e
  exact ⟨mem_sdiff.mpr ⟨back,fun b => miss ⟨b,s.keep w b e fwd⟩⟩,
         mem_sdiff.mpr ⟨fwd,fun f => miss ⟨s.keep w f e' back,f⟩⟩⟩

#print axioms SingleAt.opposite
#print axioms SingleAt.neighbors
#print axioms SingleAt.extend
#print axioms LoneColumns.single
#print axioms LoneColumns.powers
#print axioms LoneColumns.cross

end Kourovka.«20.12»

/-!
## Cyclic middle factors with at least three letters
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {z a b : G}

theorem segment_triple (h2 : HasUniqueNProd 2 G)
    (ha : A.Nonempty) (hc : C.Nonempty) (hz : z ≠ 1) (n : ℕ)
    (h0 : 1 ∈ B) (hn : z ^ (n + 2) ∈ B)
    (all : ∀ b ∈ B, ∃ j ≤ n + 2, z ^ j = b) : Triple A B C := by
  obtain ⟨g,w,⟨⟨ha',hb',hc'⟩,hg⟩,one⟩ := power_segment_middle h2 ha hc hz n h0 hn all
  refine ⟨w 0,ha',w 1,hb',w 2,hc',?_⟩
  intro i hi j hj k hk e
  have eq : (![i,j,k] : Fin 3 → G) = w := by
    apply one
    refine ⟨⟨hi,hj,hk⟩,?_⟩
    rw [← hg]
    simpa [List.ofFn_succ,mul_assoc] using e
  exact ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2⟩

theorem cyclic_middle (h2 : HasUniqueNProd 2 G)
    (ha : A.Nonempty) (cb : 3 ≤ #B) (hc : C.Nonempty)
    (sub : ∀ b ∈ B, b ∈ Subgroup.zpowers z) : Triple A B C := by
  have hb : B.Nonempty := card_pos.mp (by omega)
  have ex : ∀ b ∈ B, ∃ j : ℤ, z^j = b :=
    fun b h => Subgroup.mem_zpowers_iff.mp (sub b h)
  choose! f hf using ex
  obtain ⟨p,hp,low⟩ := exists_min_image B f hb
  obtain ⟨q,hq,high⟩ := exists_max_image B f hb
  let t := (z^f p)⁻¹
  let n := (f q - f p).toNat
  have small (b : G) (h : b ∈ B) : z^(f b - f p).toNat = t*b*1⁻¹ := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (low b h)),
        sub_eq_neg_add,zpow_add,zpow_neg,hf b h,inv_one,mul_one]
  have loc : ∀ b ∈ move t 1 B, ∃ j ≤ n, z^j = b := by
    intro b h
    obtain ⟨v,hv,rfl⟩ := mem_move.mp h
    exact ⟨_,by have := high v hv; unfold n; omega,small v hv⟩
  have size : 3 ≤ #(move t 1 B) := by rwa [move_card]
  have hz : z ≠ 1 := by
    intro he
    have s : move t 1 B ⊆ {1} := by
      intro v hv
      obtain ⟨i,_,e⟩ := loc v hv
      simp [← e,he]
    have := card_le_card s
    rw [card_singleton] at this
    omega
  have count : 2 ≤ n := by
    have s : move t 1 B ⊆ (range (n+1)).image (fun i => z^i) := by
      intro b h
      obtain ⟨i,hi,e⟩ := loc b h
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩
    have c := (card_le_card s).trans card_image_le
    rw [card_range] at c
    omega
  have start : 1 ∈ move t 1 B := mem_move.mpr ⟨p,hp,by simp [t,hf p hp]⟩
  have last : z^n ∈ move t 1 B := mem_move.mpr ⟨q,hq,(small q hq).symm⟩
  by_contra bad
  apply move_bad bad 1 t 1 1
  apply segment_triple h2 (ha.image _) (hc.image _) hz (n-2) start
  · rwa [Nat.sub_add_cancel count]
  · rwa [Nat.sub_add_cancel count]

theorem noncyclic_three (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A {1,a,b} C) (ha : A.Nonempty) (cb : #({1,a,b} : Finset G) = 3)
    (hc : C.Nonempty) (z : G) :
    ¬ (a ∈ Subgroup.zpowers z ∧ b ∈ Subgroup.zpowers z) := by
  rintro ⟨pa,pb⟩
  exact bad (cyclic_middle (z := z) h2 ha cb.ge hc (by simp [pa,pb]))

#print axioms segment_triple
#print axioms cyclic_middle
#print axioms noncyclic_three

end Kourovka.«20.12»

/-!
## The repeated left ratio in grids 71 and 72
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {x y u c p : G} {C S : Finset G} {m : ℕ}

def fiveGrid (x y : G) : Finset G := {1,x,x⁻¹,y,x⁻¹*y}

def fourOuter (x y : G) : Finset G := {x,x⁻¹,y,x⁻¹*y}

theorem five_grid (x y : G) :
    ({1,x⁻¹} : Finset G)*{1,x,y} = fiveGrid x y := by
  ext g
  simp [fiveGrid,mem_mul,eq_comm]
  tauto

theorem four_ordered (x u : G) :
    ({1,u} : Finset G)*{1,x⁻¹} = {1,x⁻¹,u,u*x⁻¹} := by
  ext g
  simp [mem_mul,eq_comm]
  tauto

structure TwoLayers (x y u : G) (C : Finset G) : Prop where
  up : HasUniqueNProd 2 G
  bad : ¬ Triple {1,x⁻¹,u,u*x⁻¹} {1,x,y} C
  size : #({1,x,y} : Finset G) = 3
  last : C.Nonempty

theorem TwoLayers.split (d : TwoLayers x y u C) :
    ¬ Triple (({1,u} : Finset G)*{1,x⁻¹}) {1,x,y} C := by
  rw [four_ordered]
  exact d.bad

theorem TwoLayers.flip (d : TwoLayers x y u C) : TwoLayers x⁻¹ (x⁻¹*y) u C := by
  have a : move 1 x⁻¹ ({1,x⁻¹,u,u*x⁻¹} : Finset G) = {1,(x⁻¹)⁻¹,u,u*(x⁻¹)⁻¹} := by
    ext v
    simp [move,image_insert,image_singleton]
    tauto
  have b : move x⁻¹ 1 ({1,x,y} : Finset G) = {1,x⁻¹,x⁻¹*y} := by
    ext v
    simp [move,image_insert,image_singleton]
    tauto
  have h := move_bad d.bad 1 x⁻¹ 1 1
  rw [a,b,show move 1 1 C = C by simp [move]] at h
  exact ⟨d.up,h,by rw [← b,move_card,d.size],d.last⟩

theorem TwoLayers.not_cyclic (d : TwoLayers x y u C) (z : G) :
    ¬ (x ∈ Subgroup.zpowers z ∧ y ∈ Subgroup.zpowers z) :=
  noncyclic_three d.up d.bad (by simp) d.size d.last z

theorem TwoLayers.off_axis (d : TwoLayers x y u C) : y ∉ Subgroup.zpowers x :=
  fun h => d.not_cyclic x ⟨Subgroup.mem_zpowers x,h⟩

theorem TwoLayers.not_commute (d : TwoLayers x y u C) : ¬ Commute u x := by
  intro h
  apply d.bad
  apply commutative_left d.up (by simp) (by simp) d.last
  intro a ha b hb
  simp only [mem_insert,mem_singleton] at ha hb
  have yx := h.inv_right
  have p := (Commute.refl u).mul_right yx
  have q := yx.symm.mul_right (Commute.refl x⁻¹)
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
    first | exact Commute.one_left _ | exact Commute.one_right _ | exact Commute.refl _
          | exact yx | exact yx.symm | exact p | exact q | exact p.symm | exact q.symm

theorem TwoLayers.une (d : TwoLayers x y u C) : u ≠ 1 :=
  fun e => d.not_commute (by rw [e];exact Commute.one_left _)

theorem TwoLayers.xne (d : TwoLayers x y u C) : x ≠ 1 :=
  fun e => d.not_commute (by rw [e];exact Commute.one_right _)

theorem up_inv_ne (h2 : HasUniqueNProd 2 G) (hp : p ≠ 1) : p⁻¹ ≠ p :=
  fun e => positive_power_ne h2 hp (show 0 < 2 by decide)
    (by rw [pow_two]; exact (congrArg (p*·) e.symm).trans (mul_inv_cancel p))

theorem TwoLayers.only (d : TwoLayers x y u C) (p : G)
    (h : Multiple {1,x⁻¹} {1,x,y} p) : p = 1 :=
  small_block (up_inv_ne d.up d.xne) d.off_axis h

theorem TwoLayers.no_pair (d : TwoLayers x y u C) (hm : 0 < m) :
    ¬ (u^m ∈ fiveGrid x y ∧ (u^m)⁻¹ ∈ fiveGrid x y) := by
  have pos := positive_power_ne d.up d.une hm
  have ne := up_inv_ne d.up pos
  have tail (z : G) (nz : z ≠ 1) (c : Commute u z) (hz : z ∈ fiveGrid x y) :
      z = y ∨ z = x⁻¹*y := by
    simp only [fiveGrid,mem_insert,mem_singleton] at hz
    rcases hz with h|rfl|rfl|h
    · exact (nz h).elim
    · exact (d.not_commute c).elim
    · exact (d.not_commute (by simpa using c.inv_right)).elim
    · exact h
  have all (a b : G) (ca : Commute u a) (cb : Commute u b)
      (ea : a = y) (eb : b = x⁻¹*y) : False := by
    apply d.not_commute
    rw [ea] at ca
    rw [eb] at cb
    simpa [mul_assoc] using ca.mul_right cb.inv_right
  rintro ⟨in1,in2⟩
  have co := (Commute.refl u).pow_right m
  rcases tail _ pos co in1 with e|e <;>
    rcases tail _ (inv_ne_one.mpr pos) co.inv_right in2 with f|f
  · exact ne (f.trans e.symm)
  · exact all _ _ co co.inv_right e f
  · exact all _ _ co.inv_right co f e
  · exact ne (f.trans e.symm)

theorem five_grid_mem (hx : x ∈ J) (hy : y ∈ J) :
    ∀ v ∈ ({1,x⁻¹} : Finset G)*{1,x,y}, v ∈ J := by
  rw [five_grid]
  simp [fiveGrid,hx,hy,J.inv_mem hx,J.mul_mem (J.inv_mem hx) hy]

theorem TwoLayers.no_run (d : TwoLayers x y u C) (s : LoneColumns J C S)
    (hx : x ∈ J) (hy : y ∈ J) (hm : 0 < m) (per : u^m ∈ J) :
    ¬ LeftRun (fiveGrid x y*S) u m := by
  rw [← five_grid]
  have no := d.no_pair hm
  rw [← five_grid] at no
  exact fun run => no (s.powers (five_grid_mem hx hy) d.only d.split d.up d.une hm per run)

theorem TwoLayers.cross (d : TwoLayers x y u C) (s : LoneColumns J C S)
    (hx : x ∈ J) (hy : y ∈ J) (per : u^2 ∈ J)
    (hp : p ∈ fiveGrid x y*S) (off : p ∉ S) :
    u⁻¹*p ∈ ((fiveGrid x y*C) \ (fiveGrid x y*S)) ∧
    u*p ∈ ((fiveGrid x y*C) \ (fiveGrid x y*S)) := by
  have no := d.no_pair (show 0 < 2 by decide)
  rw [← five_grid] at hp no ⊢
  exact s.cross (five_grid_mem hx hy) d.only d.split d.up d.une per no hp off

#print axioms five_grid
#print axioms four_ordered
#print axioms TwoLayers.split
#print axioms TwoLayers.flip
#print axioms TwoLayers.not_cyclic
#print axioms TwoLayers.off_axis
#print axioms TwoLayers.not_commute
#print axioms TwoLayers.une
#print axioms TwoLayers.xne
#print axioms up_inv_ne
#print axioms TwoLayers.only
#print axioms TwoLayers.no_pair
#print axioms five_grid_mem
#print axioms TwoLayers.no_run
#print axioms TwoLayers.cross

end Kourovka.«20.12»

/-!
## Counting contacts from singleton columns

The two ends of a forced contact live in one right coset after the
common left translation by u. This keeps the count additive.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {x y u t v c p : G} {C S D W : Finset G}

def doubled (t : G) (S : Finset G) := S ∪ S.image (t*·)

theorem mem_doubled : p ∈ doubled t S ↔ p ∈ S ∨ ∃ g ∈ S, t*g = p := by
  simp only [doubled,mem_union,mem_image]

theorem doubled_mem (ht : t ∈ J) (sub : ∀ a ∈ S, a ∈ J) :
    ∀ a ∈ doubled t S, a ∈ J := by
  intro a h
  rcases mem_doubled.mp h with m|⟨b,hb,rfl⟩
  · exact sub a m
  exact J.mul_mem ht (sub b hb)

theorem doubled_union (t : G) (C S : Finset G) :
    doubled t (C ∪ S) = doubled t C ∪ doubled t S := by
  ext a
  simp only [doubled,image_union,mem_union]
  tauto

theorem doubled_grows (h2 : HasUniqueNProd 2 G) (ht : t ≠ 1) (hs : S.Nonempty) :
    #S + 1 ≤ #(doubled t S) := by
  obtain ⟨v,hv,out⟩ := left_exit h2 (inv_ne_one.mpr ht) hs
  rw [inv_inv] at out
  have sub : insert (t*v) S ⊆ doubled t S :=
    insert_subset (mem_doubled.mpr (.inr ⟨_,hv,rfl⟩)) (fun _ h => mem_doubled.mpr (.inl h))
  simpa only [card_insert_of_notMem out] using card_le_card sub

theorem doubled_two (h2 : HasUniqueNProd 2 G) (ht : t ≠ 1)
    (h : G → Prop) (invar : ∀ a, h (t*a) ↔ h a)
    (hx : x ∈ S) (hy : y ∈ S) (yes : h x) (no : ¬ h y) :
    #S + 2 ≤ #(doubled t S) := by
  classical
  let P := S.filter h
  let Q := S.filter fun a => ¬ h a
  have split : S = P ∪ Q := by
    ext a
    simp only [P,Q,mem_filter,mem_union]
    tauto
  have gap : Disjoint (doubled t P) (doubled t Q) := by
    apply disjoint_left.mpr
    intro a b d
    have pos : h a := by
      rcases mem_doubled.mp b with m|⟨v,hv,rfl⟩
      · exact (mem_filter.mp m).2
      exact (invar _).mpr (mem_filter.mp hv).2
    rcases mem_doubled.mp d with m|⟨v,hv,rfl⟩
    · exact (mem_filter.mp m).2 pos
    exact (mem_filter.mp hv).2 ((invar _).mp pos)
  have pa := doubled_grows h2 ht (show P.Nonempty from ⟨_,mem_filter.mpr ⟨hx,yes⟩⟩)
  have qa := doubled_grows h2 ht (show Q.Nonempty from ⟨_,mem_filter.mpr ⟨hy,no⟩⟩)
  rw [split,doubled_union,card_union_of_disjoint gap]
  have := card_union_le P Q
  omega

theorem TwoLayers.four_card (d : TwoLayers x y u C) : #(fourOuter x y) = 4 := by
  have hx := Subgroup.mem_zpowers x
  let K := Subgroup.zpowers x
  have hxy : x⁻¹*y ∉ K := by
    intro h
    apply d.off_axis
    simpa using K.mul_mem hx h
  have xl : x ≠ x⁻¹ := (up_inv_ne d.up d.xne).symm
  have a : x ≠ y := fun e => d.off_axis (e ▸ hx)
  have b : x ≠ x⁻¹*y := fun e => hxy (e ▸ hx)
  have c : x⁻¹ ≠ y := fun e => d.off_axis (e ▸ K.inv_mem hx)
  have e : x⁻¹ ≠ x⁻¹*y := fun f => hxy (f ▸ K.inv_mem hx)
  have f : y ≠ x⁻¹*y :=
    fun g => inv_ne_one.mpr d.xne (mul_right_cancel (g.symm.trans (one_mul _).symm))
  simp [fourOuter,xl,a,b,c,e,f]

theorem TwoLayers.six (d : TwoLayers x y u C) :
    6 ≤ #(doubled (u^2) (fourOuter x y)) := by
  let h : G → Prop := fun a => Commute u (a*y⁻¹)
  have stab (a : G) : h (u^2*a) ↔ h a := by
    dsimp only [h]
    rw [mul_assoc]
    have q := (Commute.refl u).pow_right 2
    refine ⟨fun c => ?_,q.mul_right⟩
    simpa only [inv_mul_cancel_left] using q.inv_right.mul_right c
  have yes : h y := by simp [h]
  have no : ¬ h (x⁻¹*y) := by
    intro k
    have e : Commute u x⁻¹ := by simpa only [h,mul_inv_cancel_right] using k
    exact d.not_commute (by simpa using e.inv_right)
  have b := doubled_two d.up (positive_power_ne d.up d.une (show 0 < 2 by decide)) h stab
    (show y ∈ fourOuter x y by simp [fourOuter])
    (show x⁻¹*y ∈ fourOuter x y by simp [fourOuter]) yes no
  rwa [d.four_card] at b

theorem LoneColumns.card (s : LoneColumns J C S) (w : ∀ v ∈ W, v ∈ J) :
    #(W*S) = #W * #S := by
  have eq : W*S = (W ×ˢ S).image (fun p => p.1*p.2) := by
    ext g
    simp only [mem_mul,mem_image,mem_product,Prod.exists]
    exact ⟨fun ⟨a,ha,b,hb,e⟩ => ⟨a,b,⟨ha,hb⟩,e⟩,
      fun ⟨a,b,⟨ha,hb⟩,e⟩ => ⟨a,ha,b,hb,e⟩⟩
  rw [eq,card_image_iff.mpr,card_product]
  rintro ⟨a,c⟩ h ⟨b,v⟩ k e
  obtain ⟨ha,hc⟩ := mem_product.mp h
  obtain ⟨hb,hv⟩ := mem_product.mp k
  change a*c = b*v at e
  have vc : v = c := by
    apply s.alone c hc v (s.sub hv)
    rw [show v*c⁻¹ = b⁻¹*a by rw [show a = b*v*c⁻¹ by rw [← e,mul_inv_cancel_right]]; group]
    exact J.mul_mem (J.inv_mem (w b hb)) (w a ha)
  rw [vc] at e
  exact Prod.ext (mul_right_cancel e) vc.symm

theorem TwoLayers.outside (d : TwoLayers x y u C) (s : LoneColumns J C S)
    (hx : x ∈ J) (hy : y ∈ J) (per : u^2 ∈ J) :
    6 * #S ≤ #((fiveGrid x y*C) \ (fiveGrid x y*S)) := by
  let V := fourOuter x y
  let W := fiveGrid x y
  have vj : ∀ a ∈ V, a ∈ J := by
    simp [V,fourOuter,hx,hy,J.inv_mem hx,J.mul_mem (J.inv_mem hx) hy]
  have sub : V ⊆ W := by
    intro a ha
    exact mem_insert_of_mem ha
  have no : 1 ∉ V := by
    have n : y ≠ 1 := fun e => d.off_axis (e.symm ▸ (Subgroup.zpowers x).one_mem)
    have r : x⁻¹*y ≠ 1 := fun e => d.off_axis ((inv_mul_eq_one.mp e) ▸ Subgroup.mem_zpowers x)
    simp [V,fourOuter,Ne.symm d.xne,Ne.symm (inv_ne_one.mpr d.xne),Ne.symm n,Ne.symm r]
  have both (a : G) (ha : a ∈ V) (c : G) (hc : c ∈ S) :
      u⁻¹*(a*c) ∈ ((W*C) \ (W*S)) ∧ u*(a*c) ∈ ((W*C) \ (W*S)) := by
    apply d.cross s hx hy per (mul_mem_mul (sub ha) hc)
    intro h
    have key : a*c*c⁻¹ ∈ J := by rw [mul_inv_cancel_right]; exact vj a ha
    have e := s.alone c hc _ (s.sub h) key
    exact no ((mul_right_cancel (e.trans (one_mul c).symm)) ▸ ha)
  calc
    6 * #S ≤ #(doubled (u^2) V) * #S := Nat.mul_le_mul_right _ d.six
    _ = #(doubled (u^2) V * S) := (s.card (doubled_mem per vj)).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (u⁻¹*·) _ (fun _ _ _ _ e => mul_left_cancel e)
      intro g hg
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp hg
      rcases mem_doubled.mp hb with h|⟨a,ha,rfl⟩
      · exact (both b h c hc).1
      change u⁻¹*(u^2*a*c) ∈ ((W*C) \ (W*S))
      rw [show u⁻¹*(u^2*a*c) = u*(a*c) by rw [pow_two]; group]
      exact (both a ha c hc).2

theorem TwoLayers.density (d : TwoLayers x y u C) (s : LoneColumns J C S)
    (hx : x ∈ J) (hy : y ∈ J) (per : u^2 ∈ J) :
    11 * #S ≤ 5 * #C := by
  have sub : ((fiveGrid x y*C) \ (fiveGrid x y*S)) ⊆ fiveGrid x y*(C \ S) := by
    intro g h
    obtain ⟨hg,no⟩ := mem_sdiff.mp h
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_mul.mp hg
    exact mul_mem_mul ha (mem_sdiff.mpr ⟨hc,fun hs => no (mul_mem_mul ha hs)⟩)
  have size : #(fiveGrid x y) ≤ 5 := by
    change #(insert 1 (fourOuter x y)) ≤ 5
    exact (card_insert_le _ _).trans (by rw [d.four_card])
  have h := (d.outside s hx hy per).trans
    ((card_le_card sub).trans (card_mul_le.trans (Nat.mul_le_mul_right _ size)))
  rw [card_sdiff_of_subset s.sub] at h
  have := card_le_card s.sub
  omega

#print axioms mem_doubled
#print axioms doubled_mem
#print axioms doubled_union
#print axioms doubled_grows
#print axioms doubled_two
#print axioms TwoLayers.four_card
#print axioms TwoLayers.six
#print axioms LoneColumns.card
#print axioms TwoLayers.outside
#print axioms TwoLayers.density

end Kourovka.«20.12»

/-!
## A count at any return time

Count starts whose endpoint at distance m is still present.
The intervening points need not belong to the set.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {L B C S D E : Finset G} {u t p : G}

def returns (t : G) (D : Finset G) : Finset G := D.filter (fun p => t*p ∈ D)

theorem mem_returns : p ∈ returns t D ↔ p ∈ D ∧ t*p ∈ D := mem_filter

theorem returns_mono (t : G) (sub : E ⊆ D) : returns t E ⊆ returns t D := by
  intro a h
  obtain ⟨ha,hb⟩ := mem_returns.mp h
  exact mem_returns.mpr ⟨sub ha,sub hb⟩

theorem returns_le (t : G) (E : Finset G) : #(returns t E) ≤ #E :=
  card_le_card (filter_subset _ _)

theorem returns_inv (t : G) (E : Finset G) :
    #(returns t⁻¹ E) = #(returns t E) := by
  have rel (s : G) : #(returns s E) ≤ #(returns s⁻¹ E) := by
    apply card_le_card_of_injOn (s*·) _ (fun _ _ _ _ h => mul_left_cancel h)
    intro v hv
    obtain ⟨a,b⟩ := mem_returns.mp hv
    exact mem_returns.mpr ⟨b,by rw [inv_mul_cancel_left];exact a⟩
  exact le_antisymm (by simpa only [inv_inv] using rel t⁻¹) (rel t)

theorem return_loss (t u : G) (E : Finset G) :
    #E - #(returns (t*u) E) ≤ (#E - #(returns u E)) + (#E - #(returns t E)) := by
  have sub : E \ returns (t*u) E ⊆
      (E \ returns u E) ∪ (E \ returns t E).image (u⁻¹*·) := by
    intro a h
    obtain ⟨ha,out⟩ := mem_sdiff.mp h
    by_cases hu : a ∈ returns u E
    · apply mem_union_right
      refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨(mem_returns.mp hu).2,?_⟩,inv_mul_cancel_left _ _⟩
      exact fun hit => out (mem_returns.mpr ⟨ha,by rw [mul_assoc];exact (mem_returns.mp hit).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hu⟩)
  have le := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simpa only [returns,card_sdiff_of_subset (filter_subset _ _)] using le

theorem returns_power (u : G) (E : Finset G) (m : ℕ) :
    #E - #(returns (u^m) E) ≤ m*(#E - #(returns u E)) := by
  induction m with
  | zero =>
    have h : returns (u^0) E = E := by ext a; simp [returns]
    rw [h,Nat.sub_self,zero_mul]
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul,add_comm (m*_) _]
    exact (return_loss _ _ _).trans (Nat.add_le_add le_rfl ih)

theorem returns_interior (sub : S ⊆ D)
    (step : ∀ p ∈ S, u⁻¹*p ∈ D ∧ u*p ∈ D) :
    ∃ E ⊆ D, #E + #S ≤ 2 * #(returns u E) := by
  let E := S ∪ S.image (u*·) ∪ S.image (u⁻¹*·)
  have inside : E ⊆ D := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · rcases mem_union.mp h with s|f
      · exact sub s
      obtain ⟨v,hv,rfl⟩ := mem_image.mp f
      exact (step v hv).2
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (step v hv).1
  have middle (p : G) (hp : p ∈ S) :
      p ∈ returns u E ∩ returns u⁻¹ E := by
    have h : p ∈ E := mem_union_left _ (mem_union_left _ hp)
    exact mem_inter.mpr
      ⟨mem_returns.mpr ⟨h,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))⟩,
       mem_returns.mpr ⟨h,mem_union_right _ (mem_image_of_mem _ hp)⟩⟩
  have all : E ⊆ returns u E ∪ returns u⁻¹ E := by
    intro p hp
    have ep := hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with s|f
      · exact mem_union_left _ (mem_inter.mp (middle _ s)).1
      obtain ⟨a,ha,rfl⟩ := mem_image.mp f
      exact mem_union_right _ (mem_returns.mpr ⟨ep,by rw [inv_mul_cancel_left];exact mem_union_left _ (mem_union_left _ ha)⟩)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (mem_returns.mpr ⟨ep,by rw [mul_inv_cancel_left];exact mem_union_left _ (mem_union_left _ ha)⟩)
  refine ⟨E,inside,?_⟩
  have h := Nat.add_le_add (card_le_card all)
    (card_le_card (show S ⊆ returns u E ∩ returns u⁻¹ E from fun _ hp => middle _ hp))
  rwa [card_union_add_card_inter,returns_inv,← two_mul] at h

theorem returns_bound (sub : S ⊆ D)
    (step : ∀ p ∈ S, u⁻¹*p ∈ D ∧ u*p ∈ D) (m : ℕ) (hm : 2 ≤ m) :
    m * #S ≤ (m-2) * #D + 2 * #(returns (u^m) D) := by
  obtain ⟨E,e,h⟩ := returns_interior sub step
  have a : #S + 2 * (#E - #(returns u E)) ≤ #E := by
    have := returns_le u E
    omega
  have b := Nat.mul_le_mul_left m a
  rw [Nat.mul_add,mul_left_comm m 2] at b
  have c := Nat.mul_le_mul_left 2 (returns_power u E m)
  have eq : (m-2)*#E + 2*#E = m*#E := by rw [← add_mul,Nat.sub_add_cancel hm]
  refine le_trans (b := (m-2)*#E + 2*#(returns (u^m) E)) ?_
    (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card e))
      (Nat.mul_le_mul_left 2 (card_le_card (returns_mono _ e))))
  omega

theorem SingleAt.count (all : ∀ p ∈ S, SingleAt L B C p)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (m : ℕ) (hm : 2 ≤ m) :
    m * #S ≤ (m-2) * #(L*B*C) + 2 * #(returns (u^m) (L*B*C)) := by
  apply returns_bound _ (fun p hp => (all p hp).neighbors bad) m hm
  intro p hp
  obtain ⟨a,ha,b,hb,c,hc,rfl,_⟩ := all p hp
  exact mul_mem_mul (mul_mem_mul ha hb) hc

#print axioms mem_returns
#print axioms returns_mono
#print axioms returns_le
#print axioms returns_inv
#print axioms return_loss
#print axioms returns_power
#print axioms returns_interior
#print axioms returns_bound
#print axioms SingleAt.count

end Kourovka.«20.12»
