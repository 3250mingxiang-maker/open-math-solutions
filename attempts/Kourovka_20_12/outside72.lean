/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import return_counts
public import round3
public import marked_grids

@[expose] public section

/-!
## Excluding the partition into a prescribed pair and an arbitrary triple
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {C V : Finset G} {x y u v p : G}

omit [DecidableEq G] in
theorem middle_flip (x y : G) : middleGroup x⁻¹ (x⁻¹*y) = middleGroup x y := by
  apply le_antisymm
  · have a := (middleGroup x y).inv_mem (middle_x x y)
    exact middle_le a ((middleGroup x y).mul_mem a (middle_y x y))
  let J := middleGroup x⁻¹ (x⁻¹*y)
  have b : x ∈ J := by simpa only [inv_inv] using J.inv_mem (middle_x x⁻¹ (x⁻¹*y))
  exact middle_le b (by simpa using J.mul_mem b (middle_y x⁻¹ (x⁻¹*y)))

theorem same_pair (x y v : G) : SameColumn (middleGroup x y) {v,y⁻¹*v} := by
  intro a ha b hb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b
  · simp
  · rw [show v*(y⁻¹*v)⁻¹ = y by group];exact middle_y _ _
  · rw [mul_inv_cancel_right];exact (middleGroup x y).inv_mem (middle_y _ _)
  simp

theorem single_pair_shift (v : G) {L B : Finset G} (h : SingleAt L B {1,y⁻¹} p) :
    SingleAt L B {v,y⁻¹*v} (p*v) := by
  simpa only [band,image_insert,image_singleton,one_mul] using h.band v

theorem TwoLayers.pair_cross_power (d : TwoLayers x y u C)
    (across : Across {1,x⁻¹} {1,x,y} {v,y⁻¹*v} V u)
    (same : SameColumn (middleGroup x y) V) :
    ∃ n : ℕ, 0 < n ∧ u*x^n*u⁻¹ ∈ middleGroup x y := by
  let J := middleGroup x y
  have col := same.mul (five_grid_mem (middle_x x y) (middle_y x y))
  have step (a b : G)
      (ha : SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} a)
      (hb : SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} b) : u*(a*b⁻¹)*u⁻¹ ∈ J := by
    have f := col _ (across _ (single_pair_shift v ha)).2 _ (across _ (single_pair_shift v hb)).2
    rw [show u*(a*b⁻¹)*u⁻¹ = u*(a*v)*(u*(b*v))⁻¹ by group]
    exact f
  by_cases sq : y^2 = x^2
  · have h := step x (x⁻¹*y⁻¹) (d.core (by simp [pairSingles])) (d.core (by simp [pairSingles]))
    have k := J.pow_mem h 2
    have e : (x*(x⁻¹*y⁻¹)⁻¹)^2 = x^6 := by
      calc
        _ = x*y*x^2*y*x := by rw [pow_two,pow_two];group
        _ = x*y^4*x := by rw [← sq];group
        _ = x^6 := by rw [show y^4 = (y^2)^2 by rw [← pow_mul],sq];group
    rw [show (u*(x*(x⁻¹*y⁻¹)⁻¹)*u⁻¹)^2 = u*(x*(x⁻¹*y⁻¹)⁻¹)^2*u⁻¹ by
      rw [pow_two,pow_two];group,e] at k
    exact ⟨6,by decide,k⟩
  have h := step y (x⁻¹*y) (d.core (by simp [pairSingles])) (d.rest sq).1
  rw [show y*(x⁻¹*y)⁻¹ = x^1 by rw [pow_one];group] at h
  exact ⟨1,by decide,h⟩

theorem TwoLayers.pair_opposite (d : TwoLayers x y u C)
    (eq : C = {v,y⁻¹*v} ∪ V) (same : SameColumn (middleGroup x y) V)
    (sep : ApartColumns (middleGroup x y) {v,y⁻¹*v} V) :
    Beyond x y ∧ Across {1,x⁻¹} {1,x,y} V {v,y⁻¹*v} u ∧
    #(returns (u^2) (fiveGrid x y * {v,y⁻¹*v})) ≤ 3 := by
  obtain ⟨out,a,b⟩ := d.two_blocks (middle_x x y) (middle_y x y) (same_pair x y v) same
    eq sep (by simp) ((card_insert_le _ _).trans (by simp))
  obtain ⟨n,pos,h⟩ := d.pair_cross_power a same
  have hy : Beyond x y := fun e => d.skew e out pos h
  refine ⟨hy,b,?_⟩
  have vv : ({v,y⁻¹*v} : Finset G) = band {1,y⁻¹} v := by simp [band]
  rw [vv,mul_band,band_returns,grid_pair_eq]
  exact pair_returns d.up hy (d.avoid (by decide))

theorem TwoLayers.no_pair_three (d : TwoLayers x y u C)
    (eq : C = {v,y⁻¹*v} ∪ V) (same : SameColumn (middleGroup x y) V)
    (sep : ApartColumns (middleGroup x y) {v,y⁻¹*v} V) (size : #V = 3) : False := by
  obtain ⟨hy,b,le⟩ := d.pair_opposite eq same sep
  obtain ⟨a,b',c,ab,ac,bc,k⟩ := card_eq_three.mp size
  rw [k] at b
  have bound := d.four_to_three hy ab bc ac.symm b
  omega

theorem TwoLayers.no_second_three (d : TwoLayers x y u C)
    (eq : C = {v,y⁻¹*x*v} ∪ V) (same : SameColumn (middleGroup x y) V)
    (sep : ApartColumns (middleGroup x y) {v,y⁻¹*x*v} V) (size : #V = 3) : False := by
  apply d.flip.no_pair_three (v := v) (V := V) _ _ _ size
  · rwa [mul_inv_rev,inv_inv]
  · rwa [middle_flip]
  · rwa [middle_flip,mul_inv_rev,inv_inv]

#print axioms middle_flip
#print axioms same_pair
#print axioms single_pair_shift
#print axioms TwoLayers.pair_cross_power
#print axioms TwoLayers.pair_opposite
#print axioms TwoLayers.no_pair_three
#print axioms TwoLayers.no_second_three

end Kourovka.«20.12»

/-!
## A right action and finite sets of destinations
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {J : Subgroup G} {x y u g v h : G}
variable {F : Finset (Set G)}

def position (J : Subgroup G) (g : G) : Set G := {t | t*g⁻¹ ∈ J}

theorem position_eq : position J g = position J h ↔ g*h⁻¹ ∈ J := by
  constructor
  · intro e
    have k : g ∈ position J g := by simp [position]
    rw [e] at k
    exact k
  intro f
  ext t
  constructor
  · intro k
    simpa [position,← mul_assoc] using J.mul_mem (show t*g⁻¹ ∈ J from k) f
  intro k
  simpa [position,← mul_assoc] using J.mul_mem (show t*h⁻¹ ∈ J from k) (J.inv_mem f)

def rightPerm (x : G) : Equiv.Perm (Set G) where
  toFun S := {z | z*x⁻¹ ∈ S}
  invFun S := {z | z*x ∈ S}
  left_inv S := by ext z; simp
  right_inv S := by ext z; simp

theorem right_position (x : G) (J : Subgroup G) (g : G) :
    rightPerm x (position J g) = position J (g*x) := by
  ext t
  simp [rightPerm,position,mul_assoc]

theorem back_position (x : G) (J : Subgroup G) (g : G) :
    (rightPerm x).symm (position J g) = position J (g*x⁻¹) := by
  ext t
  simp [rightPerm,position,mul_assoc]

theorem perm_back {Ω : Type*} {P : Finset Ω} {a : Equiv.Perm Ω}
    (forward : ∀ t ∈ P, a t ∈ P) (z : Ω) (hz : z ∈ P) : a.symm z ∈ P := by
  classical
  have eq : P.image a = P := eq_of_subset_of_card_le
    (by intro w hw;obtain ⟨t,ht,rfl⟩ := mem_image.mp hw; exact forward t ht)
    (by rw [card_image_of_injective _ a.injective])
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (eq.symm ▸ hz : z ∈ P.image a)
  simpa using ht

theorem ClosedPair.stays (pair : ClosedPair (rightPerm x) (rightPerm y) F)
    (start : position J u ∈ F) (hh : h ∈ middleGroup x y) : position J (u*h) ∈ F := by
  unfold middleGroup at hh
  induction hh using Subgroup.closure_induction_right with
  | one => simpa using start
  | mul_right t _ b hb ih =>
    rw [← mul_assoc,← right_position]
    rcases Set.mem_insert_iff.mp hb with e|e
    · exact e.symm ▸ (pair _ ih).1
    exact (Set.mem_singleton_iff.mp e).symm ▸ (pair _ ih).2
  | mul_inv_cancel t _ b hb ih =>
    rw [← mul_assoc,← back_position]
    apply perm_back _ _ ih
    rcases Set.mem_insert_iff.mp hb with e|e
    · rw [e]; exact fun z hz => (pair z hz).1
    rw [Set.mem_singleton_iff.mp e]
    exact fun z hz => (pair z hz).2

variable [DecidableEq G] {V : Finset G}

noncomputable def destinations (J : Subgroup G) (V : Finset G) (v : G) : Finset (Set G) := by
  classical
  exact (V.erase v).image (fun w => position J (w*v⁻¹))

theorem destinations_small (hv : v ∈ V) (le : #V ≤ 3) (J : Subgroup G) :
    #(destinations J V v) ≤ 2 := by
  classical
  unfold destinations
  exact card_image_le.trans (by rw [card_erase_of_mem hv];omega)

theorem mem_destinations :
    position J g ∈ destinations J V v ↔ ∃ w ∈ V, w ≠ v ∧ (g*v)*w⁻¹ ∈ J := by
  classical
  unfold destinations
  constructor
  · intro k
    obtain ⟨w,hw,e⟩ := mem_image.mp k
    have h := position_eq.mp e.symm
    exact ⟨w,(mem_erase.mp hw).2,(mem_erase.mp hw).1,by simpa [mul_assoc] using h⟩
  rintro ⟨w,hw,ne,q⟩
  exact mem_image.mpr ⟨w,mem_erase.mpr ⟨ne,hw⟩,position_eq.mpr (by
    simpa [mul_assoc] using J.inv_mem q)⟩

theorem in_destinations (out : g ∉ J) (hv : covered J V (g*v)) :
    position J g ∈ destinations J V v := by
  obtain ⟨w,hw,h⟩ := hv
  exact mem_destinations.mpr ⟨w,hw,by rintro rfl; apply out;simpa using h,h⟩

theorem covered_destinations (h : position J g ∈ destinations J V v) :
    covered J V (g*v) := by
  obtain ⟨w,hw,_,k⟩ := mem_destinations.mp h
  exact ⟨w,hw,k⟩

#print axioms position_eq
#print axioms right_position
#print axioms back_position
#print axioms perm_back
#print axioms ClosedPair.stays
#print axioms destinations_small
#print axioms mem_destinations
#print axioms in_destinations
#print axioms covered_destinations

end Kourovka.«20.12»

/-!
## From unique local products to finite right orbits
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v p : G} {C V L B : Finset G} {J : Subgroup G}

omit [DecidableEq G] in
theorem linked_columns (link : p*v⁻¹ ∈ J) (C : Finset G) :
    column J C p = column J C v := by
  ext a
  rw [mem_column,mem_column]
  have eq := position_eq.mpr link
  exact and_congr_right fun _ => show (a ∈ position J p ↔ a ∈ position J v) by rw [eq]

theorem SingleAt.in_column (s : SingleAt L B (column J C v) (p*v))
    (sub : ∀ g ∈ L*B, g ∈ J) : p ∈ J ∧ SingleAt L B C (p*v) := by
  obtain ⟨i,hi,k,hk,e⟩ := mem_mul.mp s.mem
  have hp : p ∈ J := by
    rw [show p = i*(k*v⁻¹) by rw [← mul_assoc,e,mul_inv_cancel_right]]
    exact J.mul_mem (sub _ hi) (mem_column.mp hk).2
  refine ⟨hp,s.extend column_subset ?_⟩
  intro a ha c hc f
  refine mem_column.mpr ⟨hc,?_⟩
  rw [show c*v⁻¹ = a⁻¹*p by rw [show p = a*c*v⁻¹ by rw [f,mul_inv_cancel_right]];group]
  exact J.mul_mem (J.inv_mem (sub _ ha)) hp

theorem SingleAt.destination (s : SingleAt L B (column J C v) (p*v))
    (sub : ∀ g ∈ L*B, g ∈ J) (out : u ∉ J) (cover : ∀ c ∈ C, covered J V c)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C) :
    position J (u*p) ∈ destinations J V v := by
  obtain ⟨hp,full⟩ := s.in_column sub
  apply in_destinations
  · intro mem; apply out;simpa using J.mul_mem mem (J.inv_mem hp)
  obtain ⟨a,ha,c,hc,e⟩ := mem_mul.mp (full.neighbors bad).2
  obtain ⟨w,hw,rel⟩ := cover c hc
  exact ⟨w,hw,by rw [mul_assoc u,← e,mul_assoc];exact J.mul_mem (sub _ ha) rel⟩

theorem TwoLayers.arrive (d : TwoLayers x y u C)
    (out : u ∉ middleGroup x y) (cover : ∀ c ∈ C, covered (middleGroup x y) V c)
    (s : SingleAt {1,x⁻¹} {1,x,y} (column (middleGroup x y) C v) (p*v)) :
    position (middleGroup x y) (u*p) ∈ destinations (middleGroup x y) V v :=
  s.destination (five_grid_mem (middle_x _ _) (middle_y _ _)) out cover d.split

theorem TwoLayers.misses (d : TwoLayers x y u C)
    (light : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c))
    (h1 : (1 : G) ∈ V) (le : #V ≤ 3)
    (step : ∀ v ∈ V, ∀ h ∈ middleGroup x y,
      position (middleGroup x y) (u*h) ∈ destinations (middleGroup x y) V v) : False := by
  let J := middleGroup x y
  have mul : ∀ g, covered J V g → covered J V (u*g) := by
    rintro g ⟨v,hv,hg⟩
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      covered_destinations (step _ hv _ hg)
  have base (t : G) (ht : t ∈ J) : covered J V t := ⟨1,h1,by simpa using ht⟩
  obtain ⟨k,hk,fail⟩ := d.four_cosets light V le
  rcases fail with f|f
  · apply f
    clear hk f
    induction k with
    | zero => rw [pow_zero]; exact base _ J.one_mem
    | succ n ih => rw [pow_succ'];exact mul _ ih
  exact f (mul _ (base _ (J.pow_mem (middle_x x y) _)))

theorem TwoLayers.no_closed (d : TwoLayers x y u C)
    (light : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c))
    (h1 : (1 : G) ∈ V) (le : #V ≤ 3) {P : Finset (Set G)}
    (start : position (middleGroup x y) u ∈ P)
    (pair : ClosedPair (rightPerm x) (rightPerm y) P)
    (all : ∀ v ∈ V, P ⊆ destinations (middleGroup x y) V v) : False :=
  d.misses light h1 le fun v hv _ he => all v hv (pair.stays start he)

#print axioms linked_columns
#print axioms SingleAt.in_column
#print axioms SingleAt.destination
#print axioms TwoLayers.arrive
#print axioms TwoLayers.misses
#print axioms TwoLayers.no_closed

end Kourovka.«20.12»

/-!
## Positions of the four outer products
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {Ω : Type*} {a b : Equiv.Perm Ω} {o i j z : Ω} {F R T : Finset Ω}

theorem at_most_pair (le : #F ≤ 2) (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j)
    (hz : z ∈ F) : z = i ∨ z = j := by
  have two : #F = 2 := le_antisymm le (by
    by_contra! small
    exact ne (card_le_one.mp (by omega : #F ≤ 1) _ hi _ hj))
  exact pair_members two hi hj ne hz

structure OuterSites (a b : Equiv.Perm Ω) (o : Ω) (F : Finset Ω) : Prop where
  size : #F ≤ 2
  p : a o ∈ F
  q : a.symm o ∈ F
  r : b o ∈ F
  s : b (a.symm o) ∈ F

structure FirstSites (a b : Equiv.Perm Ω) (o : Ω) (R : Finset Ω) : Prop where
  size : #R ≤ 2
  p : a o ∈ R
  r : b o ∈ R
  s : b (a.symm o) ∈ R
  t : b.symm (a o) ∈ R
  u : b.symm (a.symm o) ∈ R

structure LastSites (a b : Equiv.Perm Ω) (o : Ω) (T : Finset Ω) : Prop where
  size : #T ≤ 2
  q : a.symm o ∈ T
  r : b o ∈ T
  s : b (a.symm o) ∈ T
  t : turn a b (a o) ∈ T
  u : turn a b (a.symm o) ∈ T

theorem OuterSites.straight (f : OuterSites a b o F)
    (h : FirstSites a b o R ∨ ∀ t, b (b t) = a (a t)) : a o = a.symm o := by
  by_contra ne
  have po : o ≠ a o := by
    intro e
    exact ne (by rw [← e];simpa using (congrArg a.symm e).symm)
  have qo : o ≠ a.symm o := by
    intro e
    exact po (by simpa using (congrArg a e).symm)
  have rs := b.injective.ne qo
  have cf : ∀ {t}, t ∈ F → t = a o ∨ t = a.symm o :=
    fun ht => at_most_pair f.size f.p f.q ne ht
  rcases h with d|sq
  · have hin : o ∈ R := by
      rcases cf f.r with e|e
      · simpa only [← e,b.symm_apply_apply] using d.t
      simpa only [← e,b.symm_apply_apply] using d.u
    have mem : o ∈ F := by
      rcases at_most_pair d.size d.r d.s rs hin with e|e
      · exact e.symm ▸ f.r
      exact e.symm ▸ f.s
    exact qo ((cf mem).resolve_left po)
  rcases cf f.r with e|e
  · have qfix := (cf f.s).resolve_left fun k => rs (e.trans k.symm)
    apply ne
    simpa only [qfix,a.apply_symm_apply] using (sq (a.symm o)).symm
  have sfix := (cf f.s).resolve_right fun k => rs (e.trans k.symm)
  apply po
  apply a.injective
  rw [← sq,e,sfix]

theorem OuterSites.has_base (f : OuterSites a b o F) (d : FirstSites a b o R)
    (e : LastSites a b o T) (eq : a o = a.symm o) (ne : o ≠ a o) :
    o = b o ∨ o = b (a.symm o) := by
  have rs := b.injective.ne (show o ≠ a.symm o by rwa [← eq])
  rcases at_most_pair f.size f.r f.s rs f.p with k|k
  · have m := d.t
    rw [k,b.symm_apply_apply] at m
    exact at_most_pair d.size d.r d.s rs m
  have m := e.t
  unfold turn at m
  rw [k,b.symm_apply_apply,a.apply_symm_apply] at m
  exact at_most_pair e.size e.r e.s rs m

theorem common_pair (hi : i ∈ F ∧ i ∈ R ∧ i ∈ T) (hj : j ∈ F ∧ j ∈ R ∧ j ∈ T)
    (ai : a i = i ∨ a i = j) (aj : a j = i ∨ a j = j)
    (bi : b i = i ∨ b i = j) (bj : b j = i ∨ b j = j) :
    ∃ P : Finset Ω, i ∈ P ∧ ClosedPair a b P ∧ P ⊆ F ∧ P ⊆ R ∧ P ⊆ T := by
  classical
  have sub {P : Finset Ω} (u : i ∈ P) (v : j ∈ P) : ({i,j} : Finset Ω) ⊆ P := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact u
    exact v
  refine ⟨{i,j},by simp,?_,sub hi.1 hj.1,sub hi.2.1 hj.2.1,sub hi.2.2 hj.2.2⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz ⊢
  rcases hz with rfl|rfl
  · exact ⟨ai,bi⟩
  exact ⟨aj,bj⟩

theorem OuterSites.closed (f : OuterSites a b o F) (d : FirstSites a b o R)
    (e : LastSites a b o T) :
    ∃ P : Finset Ω, o ∈ P ∧ ClosedPair a b P ∧ P ⊆ F ∧ P ⊆ R ∧ P ⊆ T := by
  have eq := f.straight (.inl d)
  have p : a o ∈ F ∧ a o ∈ R ∧ a o ∈ T := ⟨f.p,d.p,by rw [eq];exact e.q⟩
  have r : b o ∈ F ∧ b o ∈ R ∧ b o ∈ T := ⟨f.r,d.r,e.r⟩
  have s : b (a.symm o) ∈ F ∧ b (a.symm o) ∈ R ∧ b (a.symm o) ∈ T := ⟨f.s,d.s,e.s⟩
  by_cases po : o = a o
  · rw [← po] at p
    have back : b.symm (a o) = b o := by
      by_cases h : o = b o
      · rw [← po,← h]; simpa using congrArg b.symm h
      refine (at_most_pair d.size p.2.1 d.r h d.t).resolve_left ?_
      intro k
      exact h (by simpa [← po] using congrArg b k)
    apply common_pair p r (.inl po.symm) _ (.inr rfl)
    · left; rw [← back,b.apply_symm_apply,← po]
    have ht := e.t
    unfold turn at ht
    rw [back] at ht
    by_cases h : o = b o
    · left; rw [← h,← po]
    exact at_most_pair e.size p.2.2 e.r h ht
  have base : o ∈ F ∧ o ∈ R ∧ o ∈ T := by
    rcases f.has_base d e eq po with h|h
    · exact h.symm ▸ r
    exact h.symm ▸ s
  exact common_pair base p (.inr rfl) (.inl (by rw [eq,a.apply_symm_apply]))
    (at_most_pair f.size base.1 f.p po f.r)
    (at_most_pair f.size base.1 f.p po (by rw [eq]; exact f.s))

#print axioms at_most_pair
#print axioms OuterSites.straight
#print axioms OuterSites.has_base
#print axioms common_pair
#print axioms OuterSites.closed

end Kourovka.«20.12»

/-!
## Orbit constraints from a full column and its two possible neighbors
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w : G} {C V : Finset G}

structure FewColumns (x y u : G) (C V : Finset G) : Prop where
  out : u ∉ middleGroup x y
  cover : ∀ c ∈ C, covered (middleGroup x y) V c
  small : #V ≤ 3

omit [DecidableEq G] in
theorem FewColumns.flip (k : FewColumns x y u C V) : FewColumns x⁻¹ (x⁻¹*y) u C V :=
  ⟨by rw [middle_flip];exact k.out,by rw [middle_flip];exact k.cover,k.small⟩

theorem TwoLayers.reverse (d : TwoLayers x y u C) : TwoLayers x y u⁻¹ C := by
  have h := move_bad d.bad u⁻¹ 1 1 1
  have eq : move u⁻¹ 1 ({1,x⁻¹,u,u*x⁻¹} : Finset G) = {1,x⁻¹,u⁻¹,u⁻¹*x⁻¹} := by
    ext a
    simp [move,image_insert,image_singleton]
    tauto
  rw [eq,show move 1 1 ({1,x,y} : Finset G) = {1,x,y} by simp [move],
    show move 1 1 C = C by simp [move]] at h
  exact ⟨d.up,h,d.size,d.last⟩

omit [DecidableEq G] in
theorem FewColumns.reverse (k : FewColumns x y u C V) : FewColumns x y u⁻¹ C V :=
  ⟨fun t => k.out (by simpa using (middleGroup x y).inv_mem t),k.cover,k.small⟩

theorem TwoLayers.outer_sites (d : TwoLayers x y u C) (k : FewColumns x y u C V)
    (hw : w ∈ V) (lone : column (middleGroup x y) C w = {w}) :
    OuterSites (rightPerm x) (rightPerm y) (position (middleGroup x y) u)
      (destinations (middleGroup x y) V w) := by
  have m (p : G) (hp : p ∈ fourOuter x y) :
      position (middleGroup x y) (u*p) ∈ destinations (middleGroup x y) V w := by
    apply d.arrive k.out k.cover
    rw [lone]
    exact d.single_cell w (four_sub _ _ hp) (d.outer_ne hp)
  refine ⟨destinations_small hw k.small _,?_,?_,?_,?_⟩
  · rw [right_position];exact m _ (by simp [fourOuter])
  · rw [back_position];exact m _ (by simp [fourOuter])
  · rw [right_position];exact m _ (by simp [fourOuter])
  rw [back_position,right_position,mul_assoc]
  exact m _ (by simp [fourOuter])

theorem TwoLayers.first_sites (d : TwoLayers x y u C) (k : FewColumns x y u C V)
    (hv : v ∈ V) (pair : column (middleGroup x y) C v = {v,y⁻¹*v})
    (ord : y^2 ≠ x^2) :
    FirstSites (rightPerm x) (rightPerm y) (position (middleGroup x y) u)
      (destinations (middleGroup x y) V v) := by
  have m (p : G) (hp : SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} p) :
      position (middleGroup x y) (u*p) ∈ destinations (middleGroup x y) V v := by
    apply d.arrive k.out k.cover
    rw [pair]
    exact single_pair_shift v hp
  refine ⟨destinations_small hv k.small _,?_,?_,?_,?_,?_⟩
  · rw [right_position];exact m _ (d.core (by simp [pairSingles]))
  · rw [right_position];exact m _ (d.core (by simp [pairSingles]))
  · rw [back_position,right_position,mul_assoc];exact m _ (d.rest ord).1
  · rw [right_position,back_position,mul_assoc];exact m _ (d.rest ord).2
  rw [back_position,back_position,mul_assoc]
  exact m _ (d.core (by simp [pairSingles]))

theorem TwoLayers.last_sites (d : TwoLayers x y u C) (k : FewColumns x y u C V)
    (hv : v ∈ V) (pair : column (middleGroup x y) C v = {v,y⁻¹*x*v})
    (ord : (x⁻¹*y)^2 ≠ (x⁻¹)^2) :
    LastSites (rightPerm x) (rightPerm y) (position (middleGroup x y) u)
      (destinations (middleGroup x y) V v) := by
  have t := d.flip.first_sites k.flip hv (by rwa [middle_flip,mul_inv_rev,inv_inv]) ord
  rw [middle_flip] at t
  obtain ⟨le,p,r,s,f,g⟩ := t
  simp only [right_position,back_position,mul_inv_rev,inv_inv,mul_assoc,
    mul_inv_cancel_left] at p r s f g
  constructor
  · exact le
  · rw [back_position];exact p
  · rw [right_position];exact s
  · rw [back_position,right_position,mul_assoc];exact r
  · unfold turn
    rw [right_position,back_position,right_position,mul_assoc,mul_assoc]
    exact g
  unfold turn
  rw [back_position,back_position,right_position,mul_assoc,mul_assoc]
  exact f

#print axioms FewColumns.flip
#print axioms TwoLayers.reverse
#print axioms FewColumns.reverse
#print axioms TwoLayers.outer_sites
#print axioms TwoLayers.first_sites
#print axioms TwoLayers.last_sites

end Kourovka.«20.12»

/-!
## Closing the three positions of pattern 72
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a : G} {C V : Finset G}

omit [DecidableEq G] in
theorem same_square_perm (sq : y^2 = x^2) (t : Set G) :
    rightPerm y (rightPerm y t) = rightPerm x (rightPerm x t) := by
  ext g
  change g*y⁻¹*y⁻¹ ∈ t ↔ g*x⁻¹*x⁻¹ ∈ t
  have e : y⁻¹*y⁻¹ = x⁻¹*x⁻¹ := by simpa [pow_two] using congrArg Inv.inv sq
  rw [mul_assoc,mul_assoc,e]

theorem TwoLayers.transports (d : TwoLayers x y u C) (k : FewColumns x y u C V)
    (hw : w ∈ V) (lone : column (middleGroup x y) C w = {w})
    (hv : v ∈ V) (pair : column (middleGroup x y) C v = {v,y⁻¹*v}) :
    u*x^2*u⁻¹ ∈ middleGroup x y := by
  have either : FirstSites (rightPerm x) (rightPerm y) (position (middleGroup x y) u)
      (destinations (middleGroup x y) V v) ∨
      ∀ t, rightPerm y (rightPerm y t) = rightPerm x (rightPerm x t) := by
    by_cases sq : y^2 = x^2
    · exact .inr (same_square_perm sq)
    exact .inl (d.first_sites k hv pair sq)
  have h := (d.outer_sites k hw lone).straight either
  rw [right_position,back_position,position_eq] at h
  simpa only [pow_two,mul_inv_rev,inv_inv,mul_assoc] using h

theorem TwoLayers.transports_both (d : TwoLayers x y u C) (k : FewColumns x y u C V)
    (hw : w ∈ V) (lone : column (middleGroup x y) C w = {w})
    (hv : v ∈ V) (pair : column (middleGroup x y) C v = {v,y⁻¹*v}) :
    Beyond x y ∧ u*x^2*u⁻¹ ∈ middleGroup x y ∧ u⁻¹*x^2*u ∈ middleGroup x y := by
  have h := d.transports k hw lone hv pair
  exact ⟨fun e => d.skew e k.out (by decide : 0 < 2) h,h,
    by simpa only [inv_inv] using d.reverse.transports k.reverse hw lone hv pair⟩

theorem TwoLayers.no_three_positions (d : TwoLayers x y u C)
    (cover : ∀ c ∈ C, covered (middleGroup x y) {1,v,w} c)
    (lone : column (middleGroup x y) C w = {w})
    (first : column (middleGroup x y) C 1 = {1,y⁻¹})
    (second : column (middleGroup x y) C v = {v,y⁻¹*x*v}) : False := by
  let V : Finset G := {1,v,w}
  have le : #V ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (by simp)) 1)
  have light : ∀ c ∈ C, AnchorColumn x y (column (middleGroup x y) C c) := by
    intro c hc
    obtain ⟨t,ht,h⟩ := cover c hc
    rw [linked_columns h]
    refine ⟨t,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with h|h|h <;> subst t
    · exact .inr (.inl (by simpa using first))
    · exact .inr (.inr second)
    exact .inl lone
  have k : FewColumns x y u C V :=
    ⟨d.separate (middle_x _ _) (middle_y _ _) light,cover,le⟩
  have o : (1 : G) ∈ V := by simp [V]
  have i : v ∈ V := by simp [V]
  have j : w ∈ V := by simp [V]
  have f := d.outer_sites k j lone
  rw [← mul_one y⁻¹] at first
  have hy := (d.transports_both k j lone o first).1
  have r := d.first_sites k o first (hy.square (by decide : 0 < 2))
  have t := d.last_sites k i second (hy.shear.off_inv.square (by decide : 0 < 2))
  obtain ⟨P,start,pair,pw,p1,pv⟩ := f.closed r t
  apply d.no_closed light o le start pair
  intro z hz
  simp only [V,mem_insert,mem_singleton] at hz
  rcases hz with h|h|h <;> subst z
  · exact p1
  · exact pv
  exact pw

#print axioms same_square_perm
#print axioms TwoLayers.transports
#print axioms TwoLayers.transports_both
#print axioms TwoLayers.no_three_positions

end Kourovka.«20.12»

/-!
## The possible mergers of three prescribed blocks
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u a b w : G} {C P Q : Finset G} {J : Subgroup G}

omit [DecidableEq G] in
theorem SameColumn.at_pos (p : SameColumn J P) (ha : a ∈ P) :
    ∀ t ∈ P, position J t = position J a := fun t ht => position_eq.mpr (p t ht a ha)

theorem SameColumn.join (p : SameColumn J P) (q : SameColumn J Q)
    (ha : a ∈ P) (hb : b ∈ Q) (same : position J a = position J b) :
    SameColumn J (P ∪ Q) := by
  have f : ∀ t ∈ P ∪ Q, position J t = position J a := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact p.at_pos ha t h
    exact (q.at_pos hb t h).trans same.symm
  exact fun i hi j hj => position_eq.mp ((f i hi).trans (f j hj).symm)

omit [DecidableEq G] in
theorem SameColumn.away (p : SameColumn J P) (q : SameColumn J Q)
    (ha : a ∈ P) (hb : b ∈ Q) (diff : position J a ≠ position J b) :
    ApartColumns J P Q := by
  intro i hi j hj hit
  apply diff
  rw [← p.at_pos ha _ hi,← q.at_pos hb _ hj]
  exact (position_eq.mpr hit).symm

theorem ApartColumns.union_right {R : Finset G} (p : ApartColumns J P Q)
    (q : ApartColumns J P R) : ApartColumns J P (Q ∪ R) := by
  intro i hi j hj
  exact (mem_union.mp hj).elim (p _ hi _) (q _ hi _)

theorem TwoLayers.one_column (d : TwoLayers x y u C) (same : SameColumn J C)
    (hx : x ∈ J) (hy : y ∈ J) : u ∈ J := by
  obtain ⟨p,hp⟩ := (commutative_left d.up (by simp : ({1,x⁻¹} : Finset G).Nonempty)
    (by simp : ({1,x,y} : Finset G).Nonempty) d.last (comm_pair _)).at_output
  have h := (same.mul (five_grid_mem hx hy)) _ (hp.neighbors d.split).2 _ hp.mem
  simpa using h

def Paired (x y a : G) (P : Finset G) : Prop :=
  P = {a,y⁻¹*a} ∨ P = {a,y⁻¹*x*a}

theorem Paired.same (h : Paired x y a P) : SameColumn (middleGroup x y) P := by
  rcases h with rfl|rfl
  · exact same_pair _ _ _
  simpa only [middle_flip,mul_inv_rev,inv_inv] using same_pair x⁻¹ (x⁻¹*y) a

theorem Paired.mem (h : Paired x y a P) : a ∈ P := by rcases h with rfl|rfl <;> simp

theorem Paired.le (h : Paired x y a P) : #P ≤ 2 :=
  AnchorColumn.small (show AnchorColumn x y P from ⟨a,.inr h⟩)

theorem TwoLayers.no_merge (d : TwoLayers x y u C) (size : #C = 5)
    (eq : C = P ∪ (Q ∪ {w})) (p : Paired x y a P) (q : Paired x y b Q)
    (ne : position (middleGroup x y) a ≠ position (middleGroup x y) b)
    (link : position (middleGroup x y) b = position (middleGroup x y) w) : False := by
  have other := q.same.join (SameColumn.single _ w) q.mem (by simp) link
  have sep := p.same.away other p.mem (mem_union_left _ q.mem) ne
  have n : #(Q ∪ {w}) = 3 := by
    have le := card_union_le P (Q ∪ {w})
    rw [← eq] at le
    have le' := card_union_le Q {w}
    have a1 := p.le
    have b1 := q.le
    rw [card_singleton] at le'
    omega
  rcases p with rfl|rfl
  · exact d.no_pair_three eq other sep n
  exact d.no_second_three eq other sep n

theorem TwoLayers.no_joint (d : TwoLayers x y u C)
    (out : u ∉ middleGroup x y) (eq : C = P ∪ (Q ∪ {w}))
    (p : Paired x y a P) (q : Paired x y b Q)
    (link : position (middleGroup x y) a = position (middleGroup x y) b) : False := by
  have both := p.same.join q.same p.mem q.mem link
  have base : a ∈ P ∪ Q := mem_union_left _ p.mem
  rw [← union_assoc] at eq
  by_cases e : position (middleGroup x y) a = position (middleGroup x y) w
  · apply out
    apply d.one_column _ (middle_x x y) (middle_y x y)
    rw [eq]
    exact both.join (SameColumn.single _ w) base (by simp) e
  rw [union_comm] at eq
  exact d.no_lone eq both (both.away (SameColumn.single _ w) base (by simp) e).symm ⟨_,base⟩

#print axioms SameColumn.at_pos
#print axioms SameColumn.join
#print axioms SameColumn.away
#print axioms ApartColumns.union_right
#print axioms TwoLayers.one_column
#print axioms Paired.same
#print axioms Paired.mem
#print axioms Paired.le
#print axioms TwoLayers.no_merge
#print axioms TwoLayers.no_joint

end Kourovka.«20.12»

/-!
## The outside-subgroup branch of 72
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v a b w : G} {C P Q : Finset G}

theorem TwoLayers.outside_columns (d : TwoLayers x y u C)
    (out : u ∉ middleGroup x y) (size : #C = 5) (eq : C = P ∪ (Q ∪ {w}))
    (p : Paired x y a P) (q : Paired x y b Q) :
    FewColumns x y u C {a,b,w} ∧ column (middleGroup x y) C w = {w} ∧
      column (middleGroup x y) C a = P ∧ column (middleGroup x y) C b = Q := by
  let J := middleGroup x y
  have eq' : C = Q ∪ (P ∪ {w}) := by rw [eq,union_left_comm]
  have n : position J a ≠ position J b := fun f => d.no_joint out eq p q f
  have nw : position J a ≠ position J w := fun f => d.no_merge size eq' q p n.symm f
  have bn : position J b ≠ position J w := fun f => d.no_merge size eq p q n f
  have sep := p.same.away q.same p.mem q.mem n
  have lone := SameColumn.single J w
  have pw := p.same.away lone p.mem (by simp) nw
  have qw := q.same.away lone q.mem (by simp) bn
  have le : #({a,b,w} : Finset G) ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (by simp)) 1)
  refine ⟨⟨out,?_,le⟩,?_,p.same.is_column (sep.union_right pw) eq p.mem,
    q.same.is_column (sep.symm.union_right qw) eq' q.mem⟩
  · intro c hc
    rw [eq,mem_union,mem_union] at hc
    rcases hc with h|h|h
    · exact ⟨a,by simp,p.same _ h _ p.mem⟩
    · exact ⟨b,by simp,q.same _ h _ q.mem⟩
    exact ⟨w,by simp,lone _ h _ (by simp)⟩
  exact lone.is_column (pw.symm.union_right qw.symm)
    (by rw [eq,← union_assoc,union_comm]) (by simp)

theorem TwoLayers.inside72 (d : TwoLayers x y u C) (size : #C = 5)
    (eq : C = {1,y⁻¹,v,y⁻¹*x*v,w}) : u ∈ middleGroup x y := by
  by_contra out
  have p : Paired x y 1 {1,y⁻¹} := .inl (by rw [mul_one])
  have q : Paired x y v {v,y⁻¹*x*v} := .inr rfl
  have shape : C = {1,y⁻¹} ∪ ({v,y⁻¹*x*v} ∪ {w}) := by
    rw [eq]
    ext c
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  obtain ⟨k,lone,first,second⟩ := d.outside_columns out size shape p q
  exact d.no_three_positions k.cover lone first second

theorem inside_72 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y x 1 x u v w) :
    u ∈ middleGroup x y := by
  unfold MarkedWords at g
  rw [mul_one] at g
  exact (show TwoLayers x y u {1,y⁻¹,v,y⁻¹*x*v,w} from
    ⟨h2,g.bad,g.middle,by simp⟩).inside72 g.cols rfl

theorem no_outside_72 (h2 : HasUniqueNProd 2 G) (out : u ∉ middleGroup x y) :
    ¬ MarkedWords x y x 1 x u v w := fun g => out (inside_72 h2 g)

#print axioms TwoLayers.outside_columns
#print axioms TwoLayers.inside72
#print axioms inside_72
#print axioms no_outside_72

end Kourovka.«20.12»
