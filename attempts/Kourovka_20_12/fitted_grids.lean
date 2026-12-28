/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import quotient_maps
public import middle_distances

@[expose] public section

/-!
## Arbitrary labelings that respect the triple collisions
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C : Finset G} {f g h : G → D}

/-- Equality of products in a single grid need only be preserved in one direction. -/
def GridMap (A B C : Finset G) (f g h : G → D) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C,
    i*j*k = a*b*c → f i*g j*h k = f a*g b*h c

def FlatOn (A : Finset G) (f : G → D) : Prop := ∀ i ∈ A, ∀ j ∈ A, f i = f j

omit [DecidableEq G] in
theorem GridMap.fiber (m : GridMap A B C f g h) (bad : ¬ Triple A B C)
    {p q r : D} (one : ∀ s ∈ A.image f, ∀ t ∈ B.image g, ∀ v ∈ C.image h,
      s*t*v = p*q*r → s = p ∧ t = q ∧ v = r) :
    ¬ Triple (A.filter fun i => f i = p) (B.filter fun i => g i = q)
      (C.filter fun i => h i = r) := by
  rintro ⟨a,ha,b,hb,c,hc,k⟩
  obtain ⟨aa,ea⟩ := mem_filter.mp ha
  obtain ⟨bb,eb⟩ := mem_filter.mp hb
  obtain ⟨cc,ec⟩ := mem_filter.mp hc
  apply bad
  refine ⟨a,aa,b,bb,c,cc,?_⟩
  intro i hi j hj t ht e
  have z := m _ aa _ bb _ cc _ hi _ hj _ ht e
  rw [ea,eb,ec] at z
  obtain ⟨ei,ej,et⟩ := one _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)
    _ (mem_image_of_mem _ ht) z
  exact k _ (mem_filter.mpr ⟨hi,ei⟩) _ (mem_filter.mpr ⟨hj,ej⟩)
    _ (mem_filter.mpr ⟨ht,et⟩) e

omit [DecidableEq G] [Group G] [Group D] in
theorem color_nonempty {p : D} (hp : p ∈ A.image f) : (A.filter fun i => f i = p).Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

omit [DecidableEq G] [Group G] [Group D] in
theorem flat_of_full {p : D} (k : #A ≤ #(A.filter fun i => f i = p)) : FlatOn A f := by
  have full := eq_of_subset_of_card_le (filter_subset _ _) k
  intro i hi j hj
  rw [← full] at hi hj
  exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

theorem GridMap.flat (m : GridMap A B C f g h) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A ≤ 4) (cb : #B ≤ 3)
    (hit : Triple (A.image f) (B.image g) (C.image h)) : FlatOn A f ∧ FlatOn B g := by
  obtain ⟨p,hp,q,hq,r,hr,u⟩ := hit
  obtain ⟨a,b,_⟩ := full_grid h2 (m.fiber bad u) (color_nonempty hp)
    (color_nonempty hq) (color_nonempty hr) ((card_filter_le _ _).trans ca)
    ((card_filter_le _ _).trans cb)
  exact ⟨flat_of_full (ca.trans a.ge),flat_of_full (cb.trans b.ge)⟩

theorem GridMap.three (m : GridMap A B C f g h) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (h3 : HasUniqueNProd 3 D) : FlatOn A f ∧ FlatOn B g := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  exact m.flat h2 bad ca.le cb.le (triple_of_three h3 (ha.image _) (hb.image _) (hc.image _))

theorem GridMap.detect (m : GridMap A B C f g h) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (up : HasUniqueNProd 2 D) (det : ¬ (FlatOn A f ∧ FlatOn B g)) :
    #(A.image f) = 4 ∧ #(B.image g) = 3 ∧ 4 ≤ #(C.image h) := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  exact full_grid up (fun hit => det (m.flat h2 bad ca.le cb.le hit)) (ha.image f)
    (hb.image g) (hc.image h) (card_image_le.trans ca.le) (card_image_le.trans cb.le)

theorem GridMap.last_count (m : GridMap A B C f g h) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3)
    (l : FlatOn A f) (r : FlatOn B g) {c : G} (hc : c ∈ C) :
    4 ≤ #(C.filter fun i => h i = h c) := by
  have no : ¬ Triple A B (C.filter fun i => h i = h c) := by
    rintro ⟨a,ha,b,hb,t,ht,one⟩
    obtain ⟨mem,e⟩ := mem_filter.mp ht
    apply bad
    refine ⟨a,ha,b,hb,t,mem,?_⟩
    intro i hi j hj k hk eq
    have p := m _ ha _ hb _ mem _ hi _ hj _ hk eq
    rw [l _ hi _ ha,r _ hj _ hb,e] at p
    exact one _ hi _ hj _ (mem_filter.mpr ⟨hk,mul_left_cancel p⟩) eq
  exact (full_grid h2 no (card_pos.mp (by omega)) (card_pos.mp (by omega))
    ⟨c,mem_filter.mpr ⟨hc,rfl⟩⟩ ca.le cb.le).2.2

theorem GridMap.last_flat (m : GridMap A B C f g h) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (cc : #C ≤ 7)
    (l : FlatOn A f) (r : FlatOn B g) : FlatOn C h := by
  intro a ha b hb
  by_contra ne
  have low := m.last_count h2 bad ca cb l r ha
  have high := m.last_count h2 bad ca cb l r hb
  have sub : (C.filter fun i => h i = h a) ∪ (C.filter fun i => h i = h b) ⊆ C :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have sep : Disjoint (C.filter fun i => h i = h a) (C.filter fun i => h i = h b) :=
    disjoint_left.mpr fun _ i j => ne ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)
  have k := card_le_card sub
  rw [card_union_of_disjoint sep] at k
  omega

#print axioms GridMap.fiber
#print axioms color_nonempty
#print axioms flat_of_full
#print axioms GridMap.flat
#print axioms GridMap.three
#print axioms GridMap.detect
#print axioms GridMap.last_count
#print axioms GridMap.last_flat

end Kourovka.«20.12»

/-!
## Recentering row and column products
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

theorem Reach.split (h : Reach x y (r+s) a b) :
    ∃ c, Reach x y r a c ∧ Reach x y s c b := by
  unfold Reach at h
  rw [pow_add] at h
  obtain ⟨p,hp,q,hq,e⟩ := mem_mul.mp h
  refine ⟨q*b,?_,?_⟩
  · unfold Reach
    rw [mul_inv_rev,← mul_assoc,← e,mul_inv_cancel_right]
    exact hp
  unfold Reach
  rw [mul_inv_cancel_right]
  exact hq

theorem Reach.balance (h : Reach x y (r+r) u 1) :
    ∃ t, Reach x y r t 1 ∧ Reach x y r (t*u) 1 := by
  obtain ⟨c,hc,k⟩ := h.split
  refine ⟨(u*c⁻¹)⁻¹,(reach_unit.mpr hc).inv,?_⟩
  rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

theorem InRange.recenter (l : InRange x y r P a) (k : Reach x y s a b) :
    InRange x y (r+s) P b := fun i hi => (l i hi).trans k

theorem InRange.join (l : InRange x y r P a) (k : InRange x y r Q a) :
    InRange x y r (P ∪ Q) a := fun i hi => (mem_union.mp hi).elim (l i) (k i)

theorem InRange.widen (l : InRange x y r P a) (le : r ≤ s) :
    InRange x y s P a := fun i hi => (l i hi).mono le

theorem InRange.translate (l : InRange x y r P a) : move 1 a P ⊆ ratioSteps x y ^ r := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_move.mp hi
  rw [one_mul]
  exact l t ht

theorem TwoPackets.base (l : TwoPackets x y P Q a b)
    (dist : Reach x y r a b) : InRange x y (1+r) (P ∪ Q) a :=
  (l.one.widen (by omega)).join (l.two.recenter dist.symm)

theorem TwoPackets.tight (l : TwoPackets x y P Q a b) (dist : Reach x y r a b)
    (lo : Reach x y n a w) (le : 1+r ≤ n) : InRange x y n (P ∪ Q ∪ {w}) a := by
  apply ((l.base dist).widen le).join
  intro i hi
  rw [mem_singleton.mp hi]
  exact lo.symm

theorem TwoPackets.between (l : TwoPackets x y P Q a b) (ab : Reach x y 4 a b)
    (aw : Reach x y 11 a w) : ∃ t, InRange x y 8 (P ∪ Q ∪ {w}) t := by
  have path : Reach x y (3+8) a w := aw.mono (by decide)
  obtain ⟨t,ha,hw⟩ := path.split
  refine ⟨t,((l.base ab).recenter ha |>.widen (by decide)).join ?_⟩
  intro i hi
  rw [mem_singleton.mp hi]
  exact hw.symm

theorem Reach.balance_rows (h : Reach x y (r+r) u 1) (hz : z ∈ ({1,x,y} : Finset G)) :
    ∃ t, move t 1 {1,x⁻¹,u,u*z⁻¹} * ({1,x,y} : Finset G) ⊆ ratioSteps x y ^ (r+1) := by
  obtain ⟨t,ht,hu⟩ := h.balance
  refine ⟨t,?_⟩
  intro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
  obtain ⟨c,hc,rfl⟩ := mem_move.mp ha
  obtain ⟨i,hi,j,hj,e⟩ := block_form hz (mul_mem_mul hc hb :
    c*b ∈ ({1,x⁻¹,u,u*z⁻¹} : Finset G)*{1,x,y})
  have k : Reach x y r (t*i) 1 := by
    rcases mem_insert.mp hi with z|z
    · rwa [z,mul_one]
    rwa [mem_singleton.mp z]
  rw [inv_one,mul_one,mul_assoc,e,← mul_assoc]
  exact reach_unit.mp (k.put hj)

#print axioms Reach.split
#print axioms Reach.balance
#print axioms InRange.recenter
#print axioms InRange.join
#print axioms InRange.widen
#print axioms InRange.translate
#print axioms TwoPackets.base
#print axioms TwoPackets.tight
#print axioms TwoPackets.between
#print axioms Reach.balance_rows

end Kourovka.«20.12»

/-!
## Putting all products of case 85 in a ball of radius thirteen
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

/-- Both prefix and column radii count towards the same budget. -/
def Fits (S : Finset G) (n : ℕ) (A B C : Finset G) : Prop :=
  1 ∈ B ∧ B ⊆ S ∧ ∃ r s : ℕ, 1 ≤ r ∧ r < n ∧ r+s ≤ n ∧ A*B ⊆ S^r ∧ C ⊆ S^s

theorem fit_rows (hu : Reach x y (r+r) u 1) (hz : z ∈ ({1,x,y} : Finset G))
    (col : InRange x y s C a) (le : r+1+s ≤ n) (pos : 0 < s) :
    ∃ t, Fits (ratioSteps x y) n (move t 1 {1,x⁻¹,u,u*z⁻¹}) {1,x,y} (move 1 a C) := by
  obtain ⟨t,pr⟩ := hu.balance_rows hz
  refine ⟨t,by simp,?_,r+1,s,by omega,by omega,le,pr,col.translate⟩
  intro i hi
  simpa only [inv_one,one_mul] using ratio_step (by simp : (1 : G) ∈ _) hi

theorem TwoPackets.fit (l : TwoPackets x y P Q a b) (hz : z ∈ ({1,x,y} : Finset G))
    (cases : SpanBox x y u a b w 2 10 11 ∨ SpanBox x y u a b w 10 6 7 ∨
      (SpanBox x y u a b w 8 4 15 ∧ (Reach x y 11 a w ∨ Reach x y 11 b w))) :
    ∃ t e, Fits (ratioSteps x y) 13 (move t 1 {1,x⁻¹,u,u*z⁻¹}) {1,x,y}
      (move 1 e (P ∪ Q ∪ {w})) := by
  rcases cases with ⟨hu,ab,aw,_⟩|⟨hu,ab,aw,_⟩|⟨⟨hu,ab,_,_⟩,h⟩
  · obtain ⟨t,k⟩ := fit_rows (r := 1) (hu.mono (by decide)) hz (l.tight ab aw (by decide))
      (by decide : 1+1+11 ≤ 13) (by decide)
    exact ⟨t,a,k⟩
  · obtain ⟨t,k⟩ := fit_rows (r := 5) (hu.mono (by decide)) hz (l.tight ab aw (by decide))
      (by decide : 5+1+7 ≤ 13) (by decide)
    exact ⟨t,a,k⟩
  have hmid : ∃ t, InRange x y 8 (P ∪ Q ∪ {w}) t := by
    rcases h with h|h
    · exact l.between ab h
    rw [union_comm P Q]
    exact l.swap.between ab.symm h
  obtain ⟨e,col⟩ := hmid
  obtain ⟨t,k⟩ := fit_rows (r := 4) (hu.mono (by decide)) hz col (by decide : 4+1+8 ≤ 13) (by decide)
  exact ⟨t,e,k⟩

theorem fit_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    ∃ A C : Finset G, ¬ Triple A {1,x,y} C ∧ #A = 4 ∧ #C = 5 ∧
      Fits (ratioSteps x y) 13 A {1,x,y} C := by
  obtain ⟨t,e,k⟩ := (ratio_packets x y 1 v).fit (by simp : y ∈ _) (span_cases_85 h2 g)
  have eq : ratioPair x y 1 ∪ ratioPair x y v ∪ {w} = {1,y⁻¹*x,v,y⁻¹*x*v,w} := by
    ext j
    simp only [ratioPair,mem_union,mem_insert,mem_singleton,mul_one]
    tauto
  rw [eq] at k
  have bad := move_bad g.bad t 1 1 e
  rw [show move 1 1 ({1,x,y} : Finset G) = {1,x,y} by simp [move]] at bad
  exact ⟨_,_,bad,(move_card _ _ _).trans g.rows,(move_card _ _ _).trans g.cols,k⟩

/-- A normalized obstruction supported on a finite ball. -/
structure Fitted (x y : G) (n : ℕ) : Prop where
  up : HasUniqueNProd 2 G
  middle : #({1,x,y} : Finset G) = 3
  grid : ∃ A C : Finset G, ¬ Triple A {1,x,y} C ∧ #A = 4 ∧ C.Nonempty ∧
    Fits (ratioSteps x y) n A {1,x,y} C

theorem Fitted.widen (g : Fitted x y r) (le : r ≤ n) : Fitted x y n := by
  obtain ⟨A,C,bad,ca,hc,b,h,i,j,pos,lt,c,k,l⟩ := g.grid
  exact ⟨g.up,g.middle,A,C,bad,ca,hc,b,h,i,j,pos,lt_of_lt_of_le lt le,c.trans le,k,l⟩

theorem fitted_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Fitted x y 13 := by
  obtain ⟨A,C,bad,ca,cc,k⟩ := fit_85 h2 g
  exact ⟨h2,g.middle,A,C,bad,ca,card_pos.mp (by omega),k⟩

#print axioms fit_rows
#print axioms TwoPackets.fit
#print axioms fit_85
#print axioms Fitted.widen
#print axioms fitted_85

end Kourovka.«20.12»

/-!
## Lifting a finite ball using only short relations
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {x y u v w a b c i j k : G} {p q : D} {r s n : ℕ}
variable {A B C S : Finset G} {T : Finset (G × D)} {f : G → D}

/-- T assigns group labels to generators, possibly with more than one
choice of label. The identity pair permits padding words. -/
structure LabelSet (S : Finset G) (T : Finset (G × D)) : Prop where
  unit : (1 : G × D) ∈ T
  cover : ∀ a ∈ S, ∃ p, (a,p) ∈ T

/-- Every word of the given length over the identity has trivial label. -/
def ReadsLoops (T : Finset (G × D)) (n : ℕ) : Prop := ∀ p, ((1 : G),p) ∈ T^n → p = 1

structure LiftsBall (S : Finset G) (T : Finset (G × D)) (n : ℕ) : Prop
    extends LabelSet S T where
  reflect : ∀ a ∈ S^n, a⁻¹ ∈ S^n
  loops : ReadsLoops T (n+n)

theorem LabelSet.lift (l : LabelSet S T) (h : a ∈ S^n) : ∃ p, (a,p) ∈ T^n := by
  induction n generalizing a with
  | zero =>
    simp at h
    exact ⟨1,by rw [h,pow_zero,mem_one];rfl⟩
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp h
    obtain ⟨p,hp⟩ := ih hi
    obtain ⟨q,hq⟩ := l.cover j hj
    exact ⟨p*q,mul_mem_mul hp hq⟩

theorem LiftsBall.unique (l : LiftsBall S T n) (h : a ∈ S^n)
    (hp : (a,p) ∈ T^n) (hq : (a,q) ∈ T^n) : p = q := by
  obtain ⟨t,ht⟩ := l.lift (l.reflect _ h)
  have back {u : D} (k : (a,u) ∈ T^n) : u*t = 1 := by
    apply l.loops
    have z : (a*a⁻¹,u*t) ∈ T^n*T^n := mul_mem_mul k ht
    rwa [mul_inv_cancel,← pow_add] at z
  exact mul_right_cancel ((back hp).trans (back hq).symm)

theorem LiftsBall.small (l : LiftsBall S T n) (h1 : 1 ∈ S) (le : r ≤ n)
    (h : a ∈ S^r) (hp : (a,p) ∈ T^n) : (a,p) ∈ T^r := by
  obtain ⟨q,hq⟩ := l.lift h
  have e := l.unique (pow_subset_pow_right h1 le h) hp (pow_subset_pow_right l.unit le hq)
  rwa [e]

theorem LiftsBall.read (l : LiftsBall S T n) (h1 : 1 ∈ S) :
    ∃ f : G → D, f 1 = 1 ∧ ∀ r ≤ n, ∀ a ∈ S^r, (a,f a) ∈ T^r := by
  classical
  let f (a : G) : D := if k : a ∈ S^n then (l.lift k).choose else 1
  have hf (a : G) (k : a ∈ S^n) : (a,f a) ∈ T^n := by
    simp only [f,dite_eq_left k]
    exact (l.lift k).choose_spec
  refine ⟨f,l.unique (keep_one h1 n) (hf _ (keep_one h1 n)) (keep_one l.unit n),?_⟩
  exact fun r le a h => l.small h1 le h (hf _ (pow_subset_pow_right h1 le h))

theorem LiftsBall.product (l : LiftsBall S T n) (h1 : 1 ∈ S)
    (read : ∀ r ≤ n, ∀ a ∈ S^r, (a,f a) ∈ T^r)
    (ha : a ∈ S^r) (hb : b ∈ S^s) (le : r+s ≤ n) :
    f (a*b) = f a * f b := by
  have ab : a*b ∈ S^(r+s) := by rw [pow_add]; exact mul_mem_mul ha hb
  have prod : (a*b,f a*f b) ∈ T^(r+s) := by
    rw [pow_add]
    exact mul_mem_mul (read r (by omega) _ ha) (read s (by omega) _ hb)
  exact l.unique (pow_subset_pow_right h1 le ab)
    (read n le_rfl _ (pow_subset_pow_right h1 le ab)) (pow_subset_pow_right l.unit le prod)

#print axioms LabelSet.lift
#print axioms LiftsBall.unique
#print axioms LiftsBall.small
#print axioms LiftsBall.read
#print axioms LiftsBall.product

end Kourovka.«20.12»

/-!
## Short relations forcing constant middle labels
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {x y u v w a b c i j k : G} {p q : D} {r s n : ℕ}
variable {A B C S : Finset G} {T : Finset (G × D)} {f : G → D}

theorem Fits.unit (k : Fits S n A B C) : (1 : G) ∈ S := k.2.1 k.1

theorem LiftsBall.table (l : LiftsBall S T n) (k : Fits S n A B C)
    (read : ∀ r ≤ n, ∀ a ∈ S^r, (a,f a) ∈ T^r)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) : f (a*b*c) = f a*f b*f c := by
  obtain ⟨h,sub,r,s,_,lt,le,ab,col⟩ := k
  have h1 := sub h
  have ar : a ∈ S^r := by simpa using ab (mul_mem_mul ha h)
  have bs : b ∈ S^1 := by simpa using sub hb
  rw [l.product h1 read (ab (mul_mem_mul ha hb)) (col hc) le,
    l.product h1 read ar bs (by omega)]

theorem LiftsBall.labeling (l : LiftsBall S T n) (k : Fits S n A B C)
    (read : ∀ r ≤ n, ∀ a ∈ S^r, (a,f a) ∈ T^r) : GridMap A B C f f f := by
  intro a ha b hb c hc i hi j hj t ht e
  rw [← l.table k read hi hj ht,e,l.table k read ha hb hc]

theorem LiftsBall.flat (l : LiftsBall S T n) (k : Fits S n A B C)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ca : #A = 4)
    (cb : #B = 3) (hc : C.Nonempty) (h3 : HasUniqueNProd 3 D)
    (hb : b ∈ B) (hp : (b,p) ∈ T) : p = 1 := by
  obtain ⟨f,hf,read⟩ := l.read k.unit
  have m := l.labeling k read
  have p1 := (m.three h2 bad ca cb hc h3).2 _ hb _ k.1
  have one : 1 ≤ n := by
    obtain ⟨_,_,r,s,_,_,_,_,_⟩ := k
    omega
  have step : b ∈ S^1 := by simpa using k.2.1 hb
  have t : (b,p) ∈ T^1 := by simpa using hp
  have h := pow_subset_pow_right k.unit one step
  exact (l.unique h (pow_subset_pow_right l.unit one t) (read _ le_rfl _ h)).trans (p1.trans hf)

theorem Fitted.read (g : Fitted x y n)
    (l : LabelSet (ratioSteps x y) T) (loops : ReadsLoops T (n+n))
    (h3 : HasUniqueNProd 3 D) (hb : b ∈ ({1,x,y} : Finset G)) (hp : (b,p) ∈ T) :
    p = 1 := by
  obtain ⟨A,C,bad,ca,hc,k⟩ := g.grid
  have lift : LiftsBall (ratioSteps x y) T n := ⟨l,fun _ h => steps_inverse h,loops⟩
  exact lift.flat k g.up bad ca g.middle hc h3 hb hp

theorem read_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (l : LabelSet (ratioSteps x y) T) (loops : ReadsLoops T 26)
    (h3 : HasUniqueNProd 3 D) (hb : b ∈ ({1,x,y} : Finset G)) (hp : (b,p) ∈ T) :
    p = 1 := (fitted_85 h2 g).read l loops h3 hb hp

#print axioms Fits.unit
#print axioms LiftsBall.table
#print axioms LiftsBall.labeling
#print axioms LiftsBall.flat
#print axioms Fitted.read
#print axioms read_85

end Kourovka.«20.12»

/-!
## Partial multiplication tables and short relations
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {x y u v w a b c i j k : G} {p q : D} {r s n : ℕ}
variable {A B C S : Finset G} {T : Finset (G × D)} {f : G → D}

/-- Only products staying inside the indicated set are required. -/
def TableMap (P : Finset G) (f : G → D) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a*b ∈ P → f (a*b) = f a * f b

def edgeLabels (S : Finset G) (f : G → D) : Finset (G × D) := S.image fun a => (a,f a)

omit [DecidableEq G] [DecidableEq D] in
theorem TableMap.unit (l : TableMap S f) (h : 1 ∈ S) : f 1 = 1 := by
  have p := l _ h _ h (by simpa using h)
  rw [one_mul] at p
  exact mul_left_cancel ((mul_one _).trans p).symm

omit [Group G] [Group D] in
theorem edge_mem (f : G → D) (h : a ∈ S) : (a,f a) ∈ edgeLabels S f :=
  mem_image_of_mem _ h

theorem edge_cover (h : 1 ∈ S) (h1 : f 1 = 1) : LabelSet S (edgeLabels S f) := by
  refine ⟨?_,fun _ k => ⟨_,edge_mem f k⟩⟩
  have p := edge_mem f h
  rw [h1] at p
  exact p

theorem TableMap.pow (l : TableMap (S^n) f) (h : 1 ∈ S) (le : r ≤ n)
    (m : (a,p) ∈ edgeLabels S f ^ r) : a ∈ S^r ∧ f a = p := by
  induction r generalizing a p with
  | zero =>
    rw [pow_zero,mem_one] at m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,p) = (1,1) from m)
    exact ⟨keep_one h _,l.unit (keep_one h _)⟩
  | succ r ih =>
    rw [pow_succ] at m
    obtain ⟨⟨b,q⟩,hb,z,hz,e⟩ := mem_mul.mp m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (b*i,q*f i) = (a,p) from e)
    obtain ⟨j,k⟩ := ih (by omega) hb
    have v : b*i ∈ S^(r+1) := by rw [pow_succ]; exact mul_mem_mul j hi
    refine ⟨v,?_⟩
    rw [l _ (pow_subset_pow_right h (by omega : r ≤ n) j)
      _ (subset_pow h (by omega : n ≠ 0) hi) (pow_subset_pow_right h le v),k]

theorem TableMap.read (l : TableMap (S^n) f) (h : 1 ∈ S)
    (sym : ∀ a ∈ S^n, a⁻¹ ∈ S^n) : ReadsLoops (edgeLabels S f) (n+n+n) := by
  intro p hp
  rw [pow_add,pow_add] at hp
  obtain ⟨z,hz,⟨c,t⟩,hc,e⟩ := mem_mul.mp hp
  obtain ⟨⟨a,q⟩,ha,⟨b,r⟩,hb,rfl⟩ := mem_mul.mp hz
  obtain ⟨one,rfl⟩ := Prod.mk.inj (show (a*b*c,q*r*t) = (1,p) from e)
  obtain ⟨a1,a2⟩ := l.pow h le_rfl ha
  obtain ⟨b1,b2⟩ := l.pow h le_rfl hb
  obtain ⟨c1,c2⟩ := l.pow h le_rfl hc
  have ab : a*b ∈ S^n := by rw [eq_inv_of_mul_eq_one_left one]; exact sym _ c1
  have k : a*b*c ∈ S^n := by rw [one]; exact keep_one h _
  rw [← a2,← b2,← c2,← l _ a1 _ b1 ab,← l _ ab _ c1 k,one,l.unit (keep_one h n)]

theorem ReadsLoops.mono (h : ReadsLoops T n) (unit : 1 ∈ T) (le : r ≤ n) : ReadsLoops T r :=
  fun p hp => h p (pow_subset_pow_right unit le hp)

theorem reads_26 (l : TableMap (ratioSteps x y ^ 9) f) :
    ReadsLoops (edgeLabels (ratioSteps x y) f) 26 := by
  have e := edge_cover (step_unit x y) (l.unit (keep_one (step_unit x y) _))
  have r := l.read (step_unit x y) (fun _ h => steps_inverse h)
  exact r.mono e.unit (by decide)

theorem Fitted.table (g : Fitted x y n) (le : n+n ≤ r+r+r)
    (h3 : HasUniqueNProd 3 D) (l : TableMap (ratioSteps x y ^ r) f) :
    f x = 1 ∧ f y = 1 := by
  have e := edge_cover (step_unit x y) (l.unit (keep_one (step_unit x y) _))
  have full := l.read (step_unit x y) (fun _ h => steps_inverse h)
  have read (b : G) (hb : b ∈ ({1,x,y} : Finset G)) : f b = 1 := by
    have h : b ∈ ratioSteps x y := by
      simpa only [inv_one,one_mul] using ratio_step (by simp : (1 : G) ∈ _) hb
    exact g.read e (full.mono e.unit le) h3 hb (edge_mem f h)
  exact ⟨read x (by simp),read y (by simp)⟩

theorem table_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (h3 : HasUniqueNProd 3 D) (l : TableMap (ratioSteps x y ^ 9) f) :
    f x = 1 ∧ f y = 1 := (fitted_85 h2 g).table (by decide : 13+13 ≤ 9+9+9) h3 l

#print axioms TableMap.unit
#print axioms edge_mem
#print axioms edge_cover
#print axioms TableMap.pow
#print axioms TableMap.read
#print axioms ReadsLoops.mono
#print axioms reads_26
#print axioms Fitted.table
#print axioms table_85

end Kourovka.«20.12»
