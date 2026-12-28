/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import private_contacts
public import translated_paths
public import outside72
public import relative_powers

@[expose] public section

/-!
## Transfers between two right cosets for differing row ratios
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g t u v p z x y : G} {C L B P Q : Finset G} {J : Subgroup G}

def Sends (J : Subgroup G) (g : G) (L B P Q : Finset G) : Prop :=
  ∀ p, SingleAt L B P p → covered J Q (g*p)

omit [DecidableEq G] in
theorem SameColumn.represent (q : SameColumn J Q) (hz : z ∈ Q) (ht : covered J Q t) :
    t*z⁻¹ ∈ J := by
  obtain ⟨v,hv,h⟩ := ht
  simpa only [mul_assoc,inv_mul_cancel_left] using J.mul_mem h (q v hv z hz)

omit [DecidableEq G] in
theorem Sends.compare (h : Sends J g L B P Q) (q : SameColumn J Q)
    (a : SingleAt L B P (x*v)) (b : SingleAt L B P (y*v)) :
    position J (g*x) = position J (g*y) := by
  obtain ⟨w,hw,eq⟩ := h _ a
  have k := q.represent hw (h _ b)
  apply position_eq.mpr
  convert J.mul_mem eq (J.inv_mem k) using 1
  group

theorem MixedRows.sends_exact (d : MixedRows x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (out : u ∉ J) (eq : C = P ∪ Q) (same : SameColumn J P)
    (apart : ApartColumns J P Q) :
    ∀ p, SingleAt {1,x⁻¹} {1,x,y} P p → u⁻¹*p ∈ ({1,y⁻¹} : Finset G)*{1,x,y}*Q := by
  intro p one
  obtain ⟨b,hb,z,hz,e⟩ := mem_mul.mp one.mem
  have dis := apart.products (five_grid_mem hx hy)
  have full : SingleAt {1,x⁻¹} {1,x,y} C p := by
    rw [eq]
    apply one.extend subset_union_left
    intro a ha t ht k
    exact (mem_union.mp ht).resolve_right fun h =>
      disjoint_left.mp dis one.mem (by rw [←k];exact mul_mem_mul ha h)
  have other := (mem_inter.mp (full.both d.bad (MixedRows.parts x y u))).2
  obtain ⟨a,ha,j,hj,f⟩ := mem_mul.mp other
  obtain ⟨i,hi,c,hc,rfl⟩ := mem_mul.mp hj
  have row : u⁻¹*a ∈ ({1,y⁻¹} : Finset G) := by
    rcases mem_insert.mp ha with h|h
    · simp [h]
    rw [mem_singleton.mp h,inv_mul_cancel_left]
    simp
  have inJ : u⁻¹*a ∈ J :=
    (show ∀ g ∈ ({1,y⁻¹} : Finset G), g ∈ J from by simp [J.inv_mem hy]) _ row
  have ji : i ∈ J :=
    (show ∀ g ∈ ({1,x,y} : Finset G), g ∈ J from by simp [hx,hy]) i hi
  have cross : u⁻¹*p*c⁻¹ ∈ J := by
    rw [← f,← mul_assoc a,← mul_assoc,mul_inv_cancel_right,← mul_assoc]
    exact J.mul_mem inJ ji
  rw [eq,mem_union] at hc
  refine mem_mul.mpr ⟨_,mul_mem_mul row hi,c,hc.resolve_left ?_,?_⟩
  case refine_2 => rw [← f];group
  intro cp
  have left : p*c⁻¹ ∈ J := by
    rw [←e,mul_assoc]
    exact J.mul_mem (five_grid_mem hx hy _ hb) (same _ hz _ cp)
  apply out
  convert J.mul_mem left (J.inv_mem cross) using 1
  group

theorem MixedRows.sends (d : MixedRows x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (out : u ∉ J) (eq : C = P ∪ Q) (same : SameColumn J P)
    (apart : ApartColumns J P Q) : Sends J u⁻¹ {1,x⁻¹} {1,x,y} P Q := by
  intro p one
  obtain ⟨b,hb,c,hc,e⟩ := mem_mul.mp (d.sends_exact hx hy out eq same apart p one)
  refine ⟨c,hc,?_⟩
  rw [← e,mul_inv_cancel_right]
  rw [show ({1,x,y} : Finset G) = {1,y,x} by ext z;simp [or_comm]] at hb
  exact five_grid_mem hy hx _ hb

theorem StraightGrid.previous (d : StraightGrid x y) (ord : (x⁻¹*y)^2 ≠ (x⁻¹)^2)
    (p : G) (hp : p ∈ ({x⁻¹,y,x⁻¹*y} : Finset G)) :
    SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹*x} p := by
  have ne : x⁻¹*y ≠ 1 := d.shear.yne
  have nx : x⁻¹*y ≠ x := fun e => d.off_axis (by
    rw [show y = x*x by calc
      _ = x*(x⁻¹*y) := by group
      _ = _ := by rw [e]]
    exact (Subgroup.zpowers x).mul_mem (Subgroup.mem_zpowers x) (Subgroup.mem_zpowers x))
  have off : p ∉ ({1,(x⁻¹)⁻¹,(x⁻¹*y)⁻¹} : Finset G) := by
    have uy := d.shear.other_off
    have u : x⁻¹ ≠ (x⁻¹*y)⁻¹ := fun e =>
      uy ((congrArg (fun z => z ∈ Subgroup.zpowers (x⁻¹*y)) e).mpr
        ((Subgroup.zpowers (x⁻¹*y)).inv_mem (Subgroup.mem_zpowers _)))
    have yy : y ≠ (x⁻¹*y)⁻¹ := fun e => d.other_off (by
      have eq : x = y*y := by
        calc
          _ = y*(x⁻¹*y)⁻¹ := by group
          _ = _ := by rw [← e]
      rw [eq];exact (Subgroup.zpowers y).mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _))
    have ex : y ≠ x := fun e => d.off_axis (e.symm ▸ Subgroup.mem_zpowers x)
    simp only [mem_insert,mem_singleton,inv_inv] at hp ⊢
    rcases hp with h|h|h <;> subst p
    · exact not_or.mpr ⟨inv_ne_one.mpr d.xne,not_or.mpr ⟨up_inv_ne d.up d.xne,u⟩⟩
    · exact not_or.mpr ⟨d.yne,not_or.mpr ⟨ex,yy⟩⟩
    exact not_or.mpr ⟨ne,not_or.mpr ⟨nx,(up_inv_ne d.up ne).symm⟩⟩
  rw [show y⁻¹*x = (x⁻¹*y)⁻¹ by group]
  apply plain_pair_single (d.shear.ordinary ord)
    ((five_grid x y).trans (grid_flip x y)) d.only _ off
  exact mem_mul.mpr ⟨p,by
    rw [five_grid]
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h|h <;> rw [h] <;> simp [fiveGrid],1,by simp,mul_one _⟩

theorem StraightGrid.directed (d : StraightGrid x y) (ord : (x⁻¹*y)^2 ≠ (x⁻¹)^2)
    (small : RatioBlock x y P) :
    ∃ v : G, ∀ p ∈ ({x⁻¹,y,x⁻¹*y} : Finset G), SingleAt {1,x⁻¹} {1,x,y} P (p*v) := by
  obtain ⟨v,h|h⟩ := small
  · rw [h]
    refine ⟨v,?_⟩
    intro p hp
    have m : p ∈ fiveGrid x y := by
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with k|k|k <;> rw [k] <;> simp [fiveGrid]
    have n : p ≠ 1 := by
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with k|k|k <;> rw [k]
      · exact inv_ne_one.mpr d.xne
      · exact d.yne
      exact d.shear.yne
    apply single_at_last d.only
    · exact mul_mem_mul (by rw [five_grid];exact m) (by simp)
    · exact fun k => n (mul_right_cancel ((mem_singleton.mp k).trans (one_mul v).symm))
    exact fun _ _ _ ha _ _ _ hb _ _ => (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm
  rw [h]
  refine ⟨v,fun p hp => ?_⟩
  simpa only [band,image_insert,image_singleton,one_mul] using (d.previous ord p hp).band v

#print axioms SameColumn.represent
#print axioms Sends.compare
#print axioms MixedRows.sends_exact
#print axioms MixedRows.sends
#print axioms StraightGrid.previous
#print axioms StraightGrid.directed

end Kourovka.«20.12»

/-!
## The index-two action forced by one direction of contact
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {J : Subgroup G} {x y u v w g : G}

def Enters (J : Subgroup G) (g : G) : Prop := ∀ t ∈ J, g*t*g⁻¹ ∈ J

structure DoubleStep (J : Subgroup G) (g : G) : Prop where
  out : g ∉ J
  into : Enters J g
  period : g^2 ∈ J

theorem enters_middle (hx : g*x*g⁻¹ ∈ middleGroup x y) (hy : g*y*g⁻¹ ∈ middleGroup x y) :
    Enters (middleGroup x y) g := by
  have h : middleGroup x y ≤ (middleGroup x y).comap (MulAut.conj g).toMonoidHom :=
    middle_le hx hy
  exact fun _ ht => h ht

theorem DoubleStep.reverse (h : DoubleStep J g) : DoubleStep J g⁻¹ := by
  refine ⟨fun e => h.out (by simpa using J.inv_mem e),?_,by rw [inv_pow];exact J.inv_mem h.period⟩
  intro t ht
  convert J.mul_mem (J.mul_mem (J.inv_mem h.period) (h.into t ht)) h.period using 1
  group

theorem DoubleStep.cover (h : DoubleStep J g) :
    ∀ t ∈ Subgroup.closure ((J : Set G) ∪ {g}), t ∈ J ∨ t*g⁻¹ ∈ J := by
  let p : G → Prop := fun t => t ∈ J ∨ t*g⁻¹ ∈ J
  have stay {a : G} (ha : a ∈ J) (b : G) (hb : p b) : p (a*b) := by
    rcases hb with k|k
    · exact .inl (J.mul_mem ha k)
    exact .inr (by rw [mul_assoc];exact J.mul_mem ha k)
  have forward (b : G) (hb : p b) : p (g*b) := by
    rcases hb with k|k
    · exact .inr (h.into _ k)
    left
    convert J.mul_mem (h.into _ k) h.period using 1
    group
  intro t ht
  induction ht using Subgroup.closure_induction_left with
  | one => exact .inl J.one_mem
  | mul_left a ha b _ hb =>
    rcases ha with k|k
    · exact stay k _ hb
    rw [Set.mem_singleton_iff.mp k]
    exact forward _ hb
  | inv_mul_cancel a ha b _ hb =>
    rcases ha with k|k
    · exact stay (J.inv_mem k) _ hb
    rw [Set.mem_singleton_iff.mp k]
    rw [show g⁻¹*b = (g^2)⁻¹*(g*b) by group]
    exact stay (J.inv_mem h.period) _ (forward _ hb)

variable [DecidableEq G] {P Q C : Finset G}

theorem Sends.enters (s : Sends (middleGroup x y) g {1,x⁻¹} {1,x,y} P Q)
    (q : SameColumn (middleGroup x y) Q) (d : StraightGrid x y)
    (ord : (x⁻¹*y)^2 ≠ (x⁻¹)^2) (small : RatioBlock x y P) :
    Enters (middleGroup x y) g := by
  obtain ⟨v,h⟩ := d.directed ord small
  have a := s.compare q (h y (by simp)) (h (x⁻¹*y) (by simp))
  have b := s.compare q (h (x⁻¹*y) (by simp)) (h x⁻¹ (by simp))
  have c : g*x*g⁻¹ ∈ middleGroup x y := by
    convert position_eq.mp a using 1
    group
  refine enters_middle c ?_
  have e := position_eq.mp b
  convert (middleGroup x y).mul_mem ((middleGroup x y).mul_mem c e)
    ((middleGroup x y).inv_mem c) using 1
  group

theorem Sends.between (s : Sends J g {1,x⁻¹} {1,x,y} P Q) (h2 : HasUniqueNProd 2 G)
    (hx : x ∈ J) (hy : y ∈ J) (into : Enters J g) (p : SameColumn J P)
    (q : SameColumn J Q) (hv : v ∈ P) (hw : w ∈ Q) : g*v*w⁻¹ ∈ J := by
  obtain ⟨z,hz⟩ := (commutative_left h2 (by simp : ({1,x⁻¹} : Finset G).Nonempty)
    (by simp : ({1,x,y} : Finset G).Nonempty) ⟨_,hv⟩ (comm_pair _)).at_output
  obtain ⟨i,hi,t,ht,f⟩ := mem_mul.mp hz.mem
  have j : z*v⁻¹ ∈ J := by
    rw [← f,mul_assoc]
    exact J.mul_mem (five_grid_mem hx hy _ hi) (p t ht v hv)
  convert J.mul_mem (J.inv_mem (into _ j)) (q.represent hw (s _ hz)) using 1
  group

theorem MixedRows.double_ordinary (d : MixedRows x y u C) (out : u ∉ middleGroup x y)
    (eq : C = P ∪ Q) (p : SameColumn (middleGroup x y) P)
    (q : SameColumn (middleGroup x y) Q) (sep : ApartColumns (middleGroup x y) P Q)
    (small : RatioBlock x y P) (np : P.Nonempty) (nq : Q.Nonempty)
    (ord : (x⁻¹*y)^2 ≠ (x⁻¹)^2) : DoubleStep (middleGroup x y) u := by
  let J := middleGroup x y
  have hx := middle_x x y
  have hy := middle_y x y
  have a := d.sends hx hy out eq p sep
  have b := d.sends hx hy out (eq.trans (union_comm _ _)) q sep.symm
  have into := a.enters q d.grid ord small
  obtain ⟨v,hv⟩ := np
  obtain ⟨w,hw⟩ := nq
  have i := a.between d.up hx hy into p q hv hw
  have j := b.between d.up hx hy into q p hw hv
  have per : (u⁻¹)^2 ∈ J := by
    convert J.mul_mem (into _ j) i using 1
    group
  have k : DoubleStep J u⁻¹ := ⟨fun e => out (by simpa using J.inv_mem e),into,per⟩
  simpa only [inv_inv] using k.reverse

omit [DecidableEq G] in
theorem middle_swap (x y : G) : middleGroup y x = middleGroup x y :=
  le_antisymm (middle_le (middle_y _ _) (middle_x _ _)) (middle_le (middle_y _ _) (middle_x _ _))

theorem MixedRows.double (d : MixedRows x y u C) (out : u ∉ middleGroup x y)
    (eq : C = P ∪ Q) (p : SameColumn (middleGroup x y) P)
    (q : SameColumn (middleGroup x y) Q) (sep : ApartColumns (middleGroup x y) P Q)
    (small : RatioBlock x y P) (np : P.Nonempty) (nq : Q.Nonempty) :
    DoubleStep (middleGroup x y) u := by
  rcases d.grid.one_ordinary with ord|ord
  · exact d.double_ordinary out eq p q sep small np nq ord
  have k := d.swap.double_ordinary
    (by rw [middle_swap];exact fun h => out (by simpa using (middleGroup x y).inv_mem h))
    eq (by rwa [middle_swap]) (by rwa [middle_swap]) (by rwa [middle_swap])
    small.swap np nq ord
  simpa only [middle_swap y x,inv_inv] using k.reverse

#print axioms enters_middle
#print axioms DoubleStep.reverse
#print axioms DoubleStep.cover
#print axioms Sends.enters
#print axioms Sends.between
#print axioms MixedRows.double_ordinary
#print axioms middle_swap
#print axioms MixedRows.double

end Kourovka.«20.12»

/-!
## Only index two can remain outside the middle subgroup in 85
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y v w a b u : G} {C P Q : Finset G} {J : Subgroup G}

structure TwoCosets (J : Subgroup G) (C P Q : Finset G) : Prop where
  eq : C = P ∪ Q
  left : SameColumn J P
  right : SameColumn J Q
  apart : ApartColumns J P Q
  np : P.Nonempty
  nq : Q.Nonempty

theorem TwoCosets.symm (h : TwoCosets J C P Q) : TwoCosets J C Q P :=
  ⟨h.eq.trans (union_comm _ _),h.right,h.left,h.apart.symm,h.nq,h.np⟩

theorem MixedRows.not_one (d : MixedRows x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (out : u ∉ J) : ¬ SameColumn J C := by
  intro h
  have s := d.sends hx hy out (P := C) (Q := ∅) (by simp) h (by simp [ApartColumns])
  obtain ⟨z,hz⟩ := (commutative_left d.up (by simp : ({1,x⁻¹} : Finset G).Nonempty)
    (by simp : ({1,x,y} : Finset G).Nonempty) d.last (comm_pair _)).at_output
  obtain ⟨i,hi,_⟩ := s _ hz
  simp at hi

/-- Both possible mergers, retaining their actual last blocks. -/
def Merged (x y : G) (P Q : Finset G) : Prop :=
  ∃ a b w : G,
    (P = {w} ∧ Q = {a,y⁻¹*x*a} ∪ {b,y⁻¹*x*b}) ∨
    (P = {a,y⁻¹*x*a} ∧ Q = {b,y⁻¹*x*b} ∪ {w})

theorem Merged.left (h : Merged x y P Q) : RatioBlock x y P := by
  obtain ⟨a,b,w,⟨p,_⟩|⟨p,_⟩⟩ := h
  · exact ⟨w,.inl p⟩
  exact ⟨a,.inr p⟩

theorem MixedRows.attach85 (x y a b w : G) (eq : C = {a,y⁻¹*x*a} ∪ ({b,y⁻¹*x*b} ∪ {w}))
    (diff : position (middleGroup x y) a ≠ position (middleGroup x y) b)
    (link : position (middleGroup x y) b = position (middleGroup x y) w) :
    ∃ P Q, TwoCosets (middleGroup x y) C P Q ∧ Merged x y P Q := by
  let J := middleGroup x y
  have p := same_second x y a
  have q := (same_second x y b).join (SameColumn.single J w) (by simp) (by simp) link
  have f := p.away q (by simp) (by simp) diff
  exact ⟨_,_,⟨eq,p,q,f,by simp,by simp⟩,a,b,w,.inr ⟨rfl,rfl⟩⟩

theorem MixedRows.two85 (d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w})
    (out : u ∉ middleGroup x y) :
    ∃ P Q, TwoCosets (middleGroup x y) {1,y⁻¹*x,v,y⁻¹*x*v,w} P Q ∧ Merged x y P Q := by
  let J := middleGroup x y
  have eq := shape_85 x y v w
  by_cases link : position J 1 = position J v
  · have q := (same_second x y 1).join (same_second x y v) (by simp) (by simp) link
    rw [← union_assoc,union_comm] at eq
    have h : position J w ≠ position J 1 := by
      intro e
      apply d.not_one (middle_x x y) (middle_y x y) out
      rw [eq]
      exact (SameColumn.single J w).join q (by simp) (by simp) e
    have sep := (SameColumn.single J w).away q (by simp) (by simp) h
    exact ⟨_,_,⟨eq,SameColumn.single J w,q,sep,by simp,by simp⟩,1,v,w,.inl ⟨rfl,rfl⟩⟩
  rcases d.merge85.resolve_left link with k|k
  · rw [union_left_comm] at eq
    exact MixedRows.attach85 _ _ v 1 w eq (Ne.symm link) k
  exact MixedRows.attach85 _ _ 1 v w eq link k

theorem MixedRows.two_step85 (d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w})
    (out : u ∉ middleGroup x y) : DoubleStep (middleGroup x y) u := by
  obtain ⟨P,Q,h,k⟩ := d.two85 out
  exact d.double out h.eq h.left h.right h.apart k.left h.np h.nq

theorem index_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    u ∈ middleGroup x y ∨ DoubleStep (middleGroup x y) u := by
  by_cases h : u ∈ middleGroup x y
  · exact .inl h
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  exact .inr (d.two_step85 h)

#print axioms TwoCosets.symm
#print axioms MixedRows.not_one
#print axioms Merged.left
#print axioms MixedRows.attach85
#print axioms MixedRows.two85
#print axioms MixedRows.two_step85
#print axioms index_85

end Kourovka.«20.12»

/-!
## Finite conjugacy classes and commuting powers
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {H : Subgroup G} {S : Finset G}
variable {z t g : G} {m : ℕ}

/-- A specified finite set invariant under conjugation by H. -/
def ConjClosed (H : Subgroup G) (S : Finset G) : Prop :=
  ∀ g ∈ H, ∀ t ∈ S, g*t*g⁻¹ ∈ S

def FiniteClass (H : Subgroup G) (t : G) : Prop :=
  ∃ S : Finset G, ∀ g ∈ H, g*t*g⁻¹ ∈ S

theorem FiniteClass.closed (c : FiniteClass H t) (ht : t ∈ H) :
    ∃ S : Finset G, t ∈ S ∧ (∀ a ∈ S, a ∈ H) ∧ ConjClosed H S := by
  classical
  obtain ⟨F,k⟩ := c
  let S := F.filter (fun a => ∃ g ∈ H, g*t*g⁻¹ = a)
  have hit (g : G) (hg : g ∈ H) : g*t*g⁻¹ ∈ S := mem_filter.mpr ⟨k g hg,g,hg,rfl⟩
  refine ⟨S,by simpa using hit 1 H.one_mem,?_,?_⟩
  · intro a ha
    obtain ⟨g,hg,rfl⟩ := (mem_filter.mp ha).2
    exact H.mul_mem (H.mul_mem hg ht) (H.inv_mem hg)
  intro a ha b hb
  obtain ⟨g,hg,rfl⟩ := (mem_filter.mp hb).2
  simpa only [mul_inv_rev,mul_assoc] using hit _ (H.mul_mem ha hg)

theorem conj_power (g t : G) (n : ℕ) : (g*t*g⁻¹)^n = g*t^n*g⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,pow_succ];group

theorem ConjClosed.commute (h : ConjClosed H S) (hg : g ∈ H) (ht : t ∈ S) :
    Commute (g^(Nat.factorial #S)) t := by
  classical
  let f := fun i : ℕ => g^i*t*(g^i)⁻¹
  have lt : #S < #(range (#S+1)) := by simp
  obtain ⟨i,hi,j,hj,n,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := f)
    lt (fun i _ => h _ (H.pow_mem hg i) _ ht)
  have step {i j : ℕ} (hj : j ∈ range (#S+1)) (ij : i < j) (eq : f i = f j) :
      Commute (g^(Nat.factorial #S)) t := by
    have a : g^j = g^i*g^(j-i) := by rw [← pow_add,Nat.add_sub_of_le ij.le]
    have co : Commute (g^(j-i)) t := by
      dsimp only [f] at eq
      rw [a,mul_inv_rev] at eq
      have r : t = g^(j-i)*t*(g^(j-i))⁻¹ := by
        apply mul_left_cancel (a := g^i)
        apply mul_right_cancel (b := (g^i)⁻¹)
        exact eq.trans (by group)
      exact (eq_mul_inv_iff_mul_eq.mp r).symm
    have b : j ≤ #S := Nat.le_of_lt_succ (mem_range.mp hj)
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (by omega : 0 < j-i) (by omega : j-i ≤ #S)
    rw [hk,pow_mul]
    exact co.pow_left k
  rcases Nat.lt_or_gt_of_ne n with a|a
  · exact step hj a e
  exact step hi a e.symm

variable [DecidableEq G]

theorem ConjClosed.powers (h : ConjClosed H S) (k : ℕ) :
    ConjClosed H (S.image fun t => t^k) := by
  intro g hg t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨_,h g hg i hi,conj_power _ _ _⟩

theorem FiniteClass.powers (c : FiniteClass H (z^m)) (hz : z ∈ H) (hm : 0 < m) :
    ∃ S : Finset G, ConjClosed H S ∧ CommutingSet S ∧
      ∃ n : ℕ, 2 ≤ n ∧ z^n ∈ S := by
  obtain ⟨F,hzF,sub,closed⟩ := c.closed (H.pow_mem hz m)
  let k := (Nat.factorial #F)*2
  refine ⟨F.image fun g => g^k,closed.powers k,?_,m*k,?_,by
    rw [pow_mul];exact mem_image_of_mem _ hzF⟩
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (show Commute (i^k) j by
      rw [show k = (Nat.factorial #F)*2 from rfl,pow_mul]
      exact (closed.commute (sub _ hi) hj).pow_left _).pow_right _
  rw [show k = (Nat.factorial #F)*2 from rfl,← mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hm (Nat.factorial_pos _))

#print axioms FiniteClass.closed
#print axioms conj_power
#print axioms ConjClosed.commute
#print axioms ConjClosed.powers
#print axioms FiniteClass.powers

end Kourovka.«20.12»

/-!
## Row avoidance for directions having a power of finite conjugacy class
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {H : Subgroup G}
variable {P S C F A B : Finset G} {t z g s a : G} {m : ℕ}

theorem ConjClosed.gap (closed : ConjClosed H F) (comm : CommutingSet F)
    (hz : z ≠ 1) (hm : 2 ≤ m) (shift : z^m ∈ F)
    (h2 : HasUniqueNProd 2 G) (hp : P.Nonempty) (hc : C.Nonempty)
    (sub : ∀ p ∈ P, p ∈ H) (hs : s ∈ H) (ne : s ≠ 1) :
    ∃ p ∈ P, ∃ c ∈ C, EdgePair z P C p c ∧ Gap P (s^(Nat.factorial #F)) p := by
  let t := s^(Nat.factorial #F)
  have tn : t ≠ 1 := positive_power_ne h2 ne (Nat.factorial_pos _)
  obtain ⟨X,hx,_,cent,step⟩ := commuting_box comm
  have lines : ∀ g ∈ X*P, Along (X*P) z g := by
    intro g hg
    obtain ⟨x,ix,p,ip,rfl⟩ := mem_mul.mp hg
    have st : StepAt (p*z^m*p⁻¹) z p := ⟨m,hm,.inl (inv_mul_cancel_right _ _)⟩
    rcases step x ix _ (closed _ (sub _ ip) _ shift) with k|k
    · exact st.forward (n := 1) ip le_rfl (by rwa [pow_one])
    exact st.inv.forward (n := 1) ip le_rfl (by rwa [pow_one])
  obtain ⟨w,hw,c,hc',un,out,gap⟩ := run_gaps h2 hz tn (hx.mul hp) hc lines
  obtain ⟨x,ix,p,ip,rfl⟩ := mem_mul.mp hw
  have e : Commute t x := (cent x ix t (fun _ h => (closed.commute hs h).symm)).symm
  refine ⟨p,ip,c,hc',EdgePair.drop ix ⟨un,out⟩,?_⟩
  rcases gap with l|r
  · exact .inl (fun h => l (by rw [← mul_assoc,e.eq,mul_assoc]; exact mul_mem_mul ix h))
  exact .inr (fun h => r (by rw [← mul_assoc,e.inv_left.eq,mul_assoc]; exact mul_mem_mul ix h))

theorem FiniteClass.escape (fc : FiniteClass H (z^m)) (h2 : HasUniqueNProd 2 G)
    (zm : z ∈ H) (hz : z ≠ 1) (hm : 0 < m) (hp : P.Nonempty) (hc : C.Nonempty)
    (h1 : (1 : G) ∈ S) (inS : ∀ s ∈ S, s ∈ H) (inP : ∀ p ∈ P, p ∈ H) :
    RightEscape S P C z := by
  obtain ⟨F,closed,comm,n,hn,shift⟩ := fc.powers zm hm
  have sub (k : ℕ) : ∀ t ∈ S^k, t ∈ H := by
    induction k with
    | zero =>
      intro t ht
      have eq : t = 1 := by simpa using ht
      rw [eq];exact H.one_mem
    | succ k ih =>
      intro t ht
      rw [pow_succ] at ht
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp ht
      exact H.mul_mem (ih a ha) (inS b hb)
  have gap (s : G) (hs : s ∈ H) (ne : s ≠ 1) (k : ℕ) :
      ∃ p ∈ S^k*P, ∃ c ∈ C, EdgePair z (S^k*P) C p c ∧ Gap (S^k*P) (s^(Nat.factorial #F)) p := by
    apply closed.gap comm hz hn shift h2 ((show (S^k).Nonempty from ⟨1,keep_one h1 k⟩).mul hp)
      hc _ hs ne
    intro p h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
    exact H.mul_mem (sub k a ha) (inP b hb)
  intro stable
  refine escape_with_gaps h1 stable ?_ (fun s hs ne =>
    ⟨Nat.factorial #F,gap s (inS _ hs) ne⟩)
  obtain ⟨p,ip,c,ic,e,_⟩ := gap z zm hz #P
  exact ⟨p,ip,c,ic,e⟩

theorem FiniteClass.avoid (fc : FiniteClass H (z^m)) (h2 : HasUniqueNProd 2 G)
    (zm : z ∈ H) (hz : z ≠ 1) (hm : 0 < m) (bad : ¬ Triple A B C)
    (ha : a ∈ A) (hb : B.Nonempty) (hc : C.Nonempty)
    (ra : ∀ i ∈ A, i ∈ H) (rb : ∀ j ∈ B, j ∈ H) :
    ∃ p ∈ A*B, ∃ c ∈ C, EdgePair z (A*B) C p c ∧ a ∉ rowSet A B p := by
  apply avoid_from_escape bad ha
  apply fc.escape h2 zm hz hm ((show A.Nonempty from ⟨_,ha⟩).mul hb) hc
    (mem_image.mpr ⟨a,ha,mul_inv_cancel _⟩)
  · intro s hs
    obtain ⟨b,k,rfl⟩ := mem_image.mp hs
    exact H.mul_mem (ra _ k) (H.inv_mem (ra _ ha))
  intro p hp
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp hp
  exact H.mul_mem (ra _ hi) (rb _ hj)

theorem Marking.infinite_class {p q i j : G} (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ra : ∀ a ∈ A, a ∈ H) (rb : ∀ b ∈ B, b ∈ H)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j) (hm : 0 < m) :
    ¬ FiniteClass H ((i⁻¹*j)^m) := by
  intro fc
  obtain ⟨a,ha,via⟩ := d.pivot h2 bad ca cb hc
  have zm := H.mul_mem (H.inv_mem (rb _ pi.1)) (rb _ pj.1)
  obtain ⟨r,hr,c,cc,u,out⟩ := fc.avoid h2 zm (fun e => ij (inv_mul_eq_one.mp e)) hm
    bad (rowSet_subset ha) (card_pos.mp (by omega)) hc ra rb
  by_cases e : r = p
  · subst r;exact u.2 (pi.interior pj)
  exact out (via _ (multiple_left bad hr cc u.1) e)

#print axioms ConjClosed.gap
#print axioms FiniteClass.escape
#print axioms FiniteClass.avoid
#print axioms Marking.infinite_class

end Kourovka.«20.12»

/-!
## Finite covers of the middle subgroup and forbidden power relations
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {H J : Subgroup G}
variable {V : Finset G} {t x y u v w g : G} {m : ℕ}

theorem FiniteClass.larger (c : FiniteClass J t)
    (cover : ∀ g ∈ H, covered J V g) : FiniteClass H t := by
  classical
  obtain ⟨S,h⟩ := c
  refine ⟨V.biUnion (fun a => S.image (fun z => a⁻¹*z*a)),?_⟩
  intro b hb
  obtain ⟨a,ha,hit⟩ := cover _ (H.inv_mem hb)
  exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨_,h _ (J.inv_mem hit),by group⟩⟩

theorem FiniteClass.switch (h : ∀ a ∈ J, Preserves t a) : FiniteClass J t := by
  classical
  refine ⟨{t,t⁻¹},?_⟩
  intro a ha
  simp only [mem_insert,mem_singleton]
  rcases h _ (J.inv_mem ha) with e|e
  · left;rw [mul_assoc,e,mul_inv_cancel_left]
  right; rw [mul_assoc,e,mul_inv_cancel_left]

theorem preserves_middle (hy : Preserves (x^m) y) :
    ∀ a ∈ middleGroup x y, Preserves (x^m) a := by
  intro a ha
  unfold middleGroup at ha
  induction ha using Subgroup.closure_induction with
  | mem a h =>
    rcases Set.mem_insert_iff.mp h with e|e
    · rw [e];exact .inl ((Commute.refl x).pow_left m).eq
    rw [Set.mem_singleton_iff.mp e];exact hy
  | one => exact .inl (by simp)
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv

theorem DoubleStep.finite_class (d : DoubleStep J u) (c : FiniteClass J t) :
    FiniteClass (Subgroup.closure ((J : Set G) ∪ {u})) t := by
  classical
  apply c.larger (V := {1,u})
  intro g hg
  rcases d.cover g hg with k|k
  · exact ⟨1,by simp,by simpa using k⟩
  exact ⟨u,by simp,k⟩

variable [DecidableEq G] {A B C : Finset G} {p q i j : G}

theorem Marking.no_finite_index (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ra : ∀ a ∈ A, a ∈ H) (rb : ∀ b ∈ B, b ∈ H)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j) (hm : 0 < m)
    (c : FiniteClass J ((i⁻¹*j)^m)) (cover : ∀ g ∈ H, covered J V g) : False :=
  d.infinite_class h2 bad ca cb hc ra rb pi pj ij hm (c.larger cover)

/-- No positive power commutes with the other generator or is inverted by it. -/
def NoSwitch (x y : G) : Prop := ∀ m : ℕ, 0 < m → ¬ Preserves (x^m) y

theorem MixedRows.no_switch (d : MixedRows x y u C)
    (marks : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u)
    (idx : u ∈ middleGroup x y ∨ DoubleStep (middleGroup x y) u) :
    NoSwitch x y ∧ NoSwitch y x := by
  let J := middleGroup x y
  let H := Subgroup.closure ((J : Set G) ∪ {u})
  have sub : J ≤ H := fun _ ha => Subgroup.subset_closure (.inl ha)
  have hu : u ∈ H := Subgroup.subset_closure (.inr (by simp))
  have hx := sub (middle_x x y)
  have hy := sub (middle_y x y)
  have lift : ∀ t : G, FiniteClass J t → FiniteClass H t := by
    intro t ht
    rcases idx with mem|step
    · have le : H ≤ J := (Subgroup.closure_le J).mpr (by
        rw [Set.union_subset_iff]
        exact ⟨fun _ h => h,Set.singleton_subset_iff.mpr mem⟩)
      obtain ⟨F,h⟩ := ht
      exact ⟨F,fun _ hg => h _ (le hg)⟩
    exact step.finite_class ht
  have ra : ∀ a ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G), a ∈ H := by
    simp [hu,H.inv_mem hx,H.mul_mem hu (H.inv_mem hy)]
  have rb : ∀ b ∈ ({1,x,y} : Finset G), b ∈ H := by simp [hx,hy]
  constructor
  · intro m hm e
    have c := lift _ (FiniteClass.switch (preserves_middle e))
    apply marks.infinite_class d.up d.bad d.full d.size d.last ra rb
      (i := 1) (j := x) ⟨by simp,1,by simp,by simp⟩
      ⟨by simp,x⁻¹,by simp,by simp⟩ d.grid.xne.symm hm
    simpa using c
  intro m hm e
  have c : FiniteClass J (y^m) := by
    unfold J
    rw [← middle_swap x y]
    exact FiniteClass.switch (preserves_middle e)
  apply marks.symm.infinite_class d.up d.bad d.full d.size d.last ra rb
    (i := 1) (j := y) ⟨by simp,u,by simp,by simp⟩
    ⟨by simp,u*y⁻¹,by simp,by simp⟩ d.grid.yne.symm hm
  simpa using lift _ c

theorem no_switch_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    NoSwitch x y ∧ NoSwitch y x :=
  (show MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} from
    ⟨h2,g.bad,g.middle,by simp⟩).no_switch g.left (index_85 h2 g)

#print axioms FiniteClass.larger
#print axioms FiniteClass.switch
#print axioms preserves_middle
#print axioms DoubleStep.finite_class
#print axioms Marking.no_finite_index
#print axioms MixedRows.no_switch
#print axioms no_switch_85

end Kourovka.«20.12»
