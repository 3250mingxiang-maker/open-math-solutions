/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import outside85

@[expose] public section

/-!
## Measuring contact distances by middle ratios
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

/-- The symmetric generating set of middle ratios, including the identity. -/
def ratioSteps (x y : G) : Finset G := ({1,x,y} : Finset G)⁻¹ * {1,x,y}

/-- At most n middle ratios take b to a by left multiplication. -/
def Reach (x y : G) (n : ℕ) (a b : G) : Prop := a*b⁻¹ ∈ ratioSteps x y ^ n

theorem ratio_step (hi : i ∈ ({1,x,y} : Finset G)) (hj : j ∈ ({1,x,y} : Finset G)) :
    i⁻¹*j ∈ ratioSteps x y := mul_mem_mul (inv_mem_inv hi) hj

theorem step_unit (x y : G) : (1 : G) ∈ ratioSteps x y := by
  simpa using ratio_step (by simp : (1 : G) ∈ ({1,x,y} : Finset G)) (by simp : (1 : G) ∈ _)

theorem steps_inverse (h : z ∈ ratioSteps x y ^ n) : z⁻¹ ∈ ratioSteps x y ^ n := by
  induction n generalizing z with
  | zero =>
    simp at h
    simp [h]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hq
    obtain ⟨i,hi,rfl⟩ := mem_inv.mp ha
    rw [pow_succ',mul_inv_rev,mul_inv_rev,inv_inv]
    exact mul_mem_mul (ratio_step hb hi) (ih hp)

theorem Reach.symm (h : Reach x y n a b) : Reach x y n b a := by
  unfold Reach
  simpa only [mul_inv_rev,inv_inv] using steps_inverse h

theorem Reach.mono (h : Reach x y r a b) (le : r ≤ s) : Reach x y s a b :=
  pow_subset_pow_right (step_unit x y) le h

theorem Reach.refl (a : G) : Reach x y n a a := by
  apply Reach.mono (r := 0) _ (Nat.zero_le n)
  simp [Reach]

theorem Reach.trans (h : Reach x y r a b) (k : Reach x y s b z) :
    Reach x y (r+s) a z := by
  unfold Reach
  rw [pow_add,← inv_mul_cancel_left b z⁻¹,← mul_assoc]
  exact mul_mem_mul h k

theorem Reach.one (h : a ∈ ratioSteps x y) : Reach x y 1 a 1 := by
  simpa [Reach] using h

theorem reach_unit : Reach x y n a 1 ↔ a ∈ ratioSteps x y ^ n := by simp [Reach]

theorem Reach.inv (h : Reach x y n a 1) : Reach x y n a⁻¹ 1 :=
  reach_unit.mpr (steps_inverse (reach_unit.mp h))

theorem Reach.shift (h : Reach x y n a b) (t : G) : Reach x y n (a*t) (b*t) := by
  simpa only [Reach,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using h

theorem Reach.put (h : Reach x y r a 1) (k : Reach x y s b z) :
    Reach x y (r+s) (a*b) z := by
  have j := h.shift b
  rw [one_mul] at j
  exact j.trans k

#print axioms ratio_step
#print axioms step_unit
#print axioms steps_inverse
#print axioms Reach.symm
#print axioms Reach.mono
#print axioms Reach.refl
#print axioms Reach.trans
#print axioms Reach.one
#print axioms reach_unit
#print axioms Reach.inv
#print axioms Reach.shift
#print axioms Reach.put

end Kourovka.«20.12»

/-!
## The two halves of a four-row product
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

def InRange (x y : G) (r : ℕ) (P : Finset G) (a : G) : Prop := ∀ t ∈ P, Reach x y r t a

/-- The two column blocks have disjoint outputs on each of the two halves. -/
def HalfApart (x y z : G) (P Q : Finset G) : Prop :=
  Disjoint (({1,x⁻¹} : Finset G)*{1,x,y}*P) (({1,x⁻¹} : Finset G)*{1,x,y}*Q) ∧
  Disjoint (({1,z⁻¹} : Finset G)*{1,x,y}*P) (({1,z⁻¹} : Finset G)*{1,x,y}*Q)

theorem half_step (hi : i ∈ ({1,x,y} : Finset G))
    (hp : p ∈ ({1,i⁻¹} : Finset G)*{1,x,y}) : Reach x y 1 p 1 := by
  obtain ⟨s,hs,j,hj,rfl⟩ := mem_mul.mp hp
  apply Reach.one
  apply mul_mem_mul _ hj
  rw [mem_inv']
  rcases mem_insert.mp hs with e|e
  · simp [e]
  rw [mem_singleton.mp e,inv_inv]
  exact hi

theorem InRange.half (h : InRange x y r P a) (hi : i ∈ ({1,x,y} : Finset G)) :
    InRange x y (1+r) (({1,i⁻¹} : Finset G)*{1,x,y}*P) a := by
  intro g hg
  obtain ⟨p,hp,t,ht,rfl⟩ := mem_mul.mp hg
  exact (half_step hi hp).put (h _ ht)

theorem InRange.singleton (x y a : G) : InRange x y 0 {a} a := by
  intro t ht
  rw [mem_singleton.mp ht]
  exact Reach.refl _

theorem InRange.pair (x y a : G) : InRange x y 1 (ratioPair x y a) a := by
  intro t ht
  rcases mem_insert.mp ht with h|h
  · rw [h]
    exact Reach.refl _
  rw [mem_singleton.mp h]
  have p : Reach x y 1 (y⁻¹*x) 1 :=
    Reach.one (ratio_step (by simp) (by simp))
  simpa using p.shift a

theorem InRange.separate (h : InRange x y r P a) (k : InRange x y s Q b)
    (d : ¬ Reach x y (r+s) a b) : Disjoint P Q :=
  disjoint_left.mpr fun _ hp hq => d ((h _ hp).symm.trans (k _ hq))

theorem InRange.apart (h : InRange x y r P a) (k : InRange x y s Q b)
    (hz : z ∈ ({1,x,y} : Finset G)) (d : ¬ Reach x y (1+r+(1+s)) a b) :
    HalfApart x y z P Q :=
  ⟨(h.half (by simp)).separate (k.half (by simp)) d,(h.half hz).separate (k.half hz) d⟩

theorem HalfApart.symm (h : HalfApart x y z P Q) :
    HalfApart x y z Q P := ⟨h.1.symm,h.2.symm⟩

theorem HalfApart.join (h : HalfApart x y z P Q) (k : HalfApart x y z P D) :
    HalfApart x y z P (Q ∪ D) := by
  unfold HalfApart
  rw [mul_union,mul_union,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨h.1,k.1⟩,⟨h.2,k.2⟩⟩

theorem HalfApart.total (h : HalfApart x y z P Q) :
    totalSingles {1,x⁻¹} {1,z⁻¹} {1,x,y} P + totalSingles {1,x⁻¹} {1,z⁻¹} {1,x,y} Q ≤
      totalSingles {1,x⁻¹} {1,z⁻¹} {1,x,y} (P ∪ Q) := by
  have l := singles_separate h.1
  have t := singles_separate h.2
  unfold totalSingles
  omega

#print axioms half_step
#print axioms InRange.half
#print axioms InRange.singleton
#print axioms InRange.pair
#print axioms InRange.separate
#print axioms InRange.apart
#print axioms HalfApart.symm
#print axioms HalfApart.join
#print axioms HalfApart.total

end Kourovka.«20.12»

/-!
## Any small packet of columns must meet its complement
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

/-- Existence of a contact across a cut of the last factor. -/
theorem cut_last (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (ca : #A ≤ 4) (cb : #B ≤ 3)
    (eq : C = P ∪ Q) (hp : P.Nonempty) (cp : #P ≤ 3) :
    ∃ p ∈ A*B, ∃ q ∈ A*B, ∃ i ∈ P, ∃ j ∈ Q, p*i = q*j := by
  have good : Triple A B P := by
    by_contra no
    have := (full_grid h2 no ha hb hp ca cb).2.2
    omega
  obtain ⟨a,ha,b,hb,c,hc,k⟩ := good
  by_contra h
  apply bad
  rw [eq]
  refine ⟨a,ha,b,hb,c,mem_union_left _ hc,?_⟩
  intro s hs t ht z hz e
  rcases mem_union.mp hz with v|v
  · exact k _ hs _ ht _ v e
  exact (h ⟨_,mul_mem_mul ha hb,_,mul_mem_mul hs ht,c,hc,z,v,e.symm⟩).elim

theorem block_form (hz : z ∈ ({1,x,y} : Finset G))
    (hp : p ∈ ({1,x⁻¹,u,u*z⁻¹} : Finset G)*{1,x,y}) :
    ∃ i ∈ ({1,u} : Finset G), ∃ j, Reach x y 1 j 1 ∧ p = i*j := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
  have r (i : G) (hi : i ∈ ({1,x,y} : Finset G)) :
      Reach x y 1 (i⁻¹*b) 1 := Reach.one (ratio_step hi hb)
  have s : Reach x y 1 b 1 := by simpa using r 1 (by simp)
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with e|e|e|e <;> rw [e]
  · exact ⟨1,by simp,b,s,rfl⟩
  · exact ⟨1,by simp,_,r x (by simp),(one_mul _).symm⟩
  · exact ⟨u,by simp,b,s,rfl⟩
  exact ⟨u,by simp,_,r z hz,mul_assoc _ _ _⟩

theorem Reach.corner (h : Reach x y n u 1) (hi : i ∈ ({1,u} : Finset G))
    (hj : j ∈ ({1,u} : Finset G)) : Reach x y n (i⁻¹*j) 1 := by
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with e|e <;> rcases hj with f|f <;> rw [e,f]
  · simpa using (Reach.refl (x := x) (y := y) (n := n) (1 : G))
  · simpa using h
  · simpa using h.inv
  rw [inv_mul_cancel]
  exact Reach.refl _

theorem Reach.from_contact (hu : Reach x y n u 1) (hz : z ∈ ({1,x,y} : Finset G))
    (hp : p ∈ ({1,x⁻¹,u,u*z⁻¹} : Finset G)*{1,x,y})
    (hq : q ∈ ({1,x⁻¹,u,u*z⁻¹} : Finset G)*{1,x,y}) (eq : p*a = q*b) :
    Reach x y (1+(n+1)) a b := by
  obtain ⟨i,hi,v,hv,rfl⟩ := block_form hz hp
  obtain ⟨j,hj,w,hw,rfl⟩ := block_form hz hq
  have r := hv.inv.put ((hu.corner hi hj).put hw)
  have e : a*b⁻¹ = v⁻¹*(i⁻¹*j*w) := by
    rw [← inv_mul_cancel_left (i*v) a,eq]
    group
  unfold Reach
  rw [e]
  exact reach_unit.mp r

structure RowGrid (x y z u : G) (C : Finset G) : Prop where
  up : HasUniqueNProd 2 G
  bad : ¬ Triple {1,x⁻¹,u,u*z⁻¹} {1,x,y} C
  size : #({1,x,y} : Finset G) = 3
  mark : z ∈ ({1,x,y} : Finset G)

theorem RowGrid.crossing (d : RowGrid x y z u C) (hu : Reach x y n u 1)
    (eq : C = P ∪ Q) (hp : P.Nonempty) (cp : #P ≤ 3) :
    ∃ i ∈ P, ∃ j ∈ Q, Reach x y (1+(n+1)) i j := by
  have sz : #({1,x⁻¹,u,u*z⁻¹} : Finset G) ≤ 4 := by
    have a := card_insert_le (1 : G) ({x⁻¹,u,u*z⁻¹} : Finset G)
    have b := card_insert_le x⁻¹ ({u,u*z⁻¹} : Finset G)
    have c := card_insert_le u ({u*z⁻¹} : Finset G)
    rw [card_singleton] at c
    omega
  obtain ⟨p,hp,q,hq,i,hi,j,hj,e⟩ := cut_last d.up d.bad (by simp) (by simp) sz d.size.le eq hp cp
  exact ⟨i,hi,j,hj,hu.from_contact d.mark hp hq e⟩

#print axioms cut_last
#print axioms block_form
#print axioms Reach.corner
#print axioms Reach.from_contact
#print axioms RowGrid.crossing

end Kourovka.«20.12»

/-!
## Three packets and the contact tree
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

theorem InRange.center (l : InRange x y r P a) (m : InRange x y s Q b)
    (hi : i ∈ P) (hj : j ∈ Q) (c : Reach x y n i j) : Reach x y (r+n+s) a b :=
  ((l _ hi).symm.trans c).trans (m _ hj)

structure TwoPackets (x y : G) (P Q : Finset G) (a b : G) : Prop where
  one : InRange x y 1 P a
  two : InRange x y 1 Q b
  pa : 0 < #P ∧ #P ≤ 2
  qb : 0 < #Q ∧ #Q ≤ 2

theorem TwoPackets.swap (l : TwoPackets x y P Q a b) : TwoPackets x y Q P b a :=
  ⟨l.two,l.one,l.qb,l.pa⟩

theorem TwoPackets.outgoing (l : TwoPackets x y P Q a b)
    (d : RowGrid x y z u C) (hu : Reach x y n u 1) (eq : C = P ∪ Q ∪ {w}) :
    Reach x y (n+4) a b ∨ Reach x y (n+3) a w := by
  rw [union_assoc] at eq
  obtain ⟨i,hi,j,hj,k⟩ := d.crossing hu eq (card_pos.mp l.pa.1) (l.pa.2.trans (by decide))
  rcases mem_union.mp hj with h|h
  · exact .inl ((l.one.center l.two hi h k).mono (by omega))
  rw [mem_singleton.mp h] at k
  exact .inr (((l.one _ hi).symm.trans k).mono (by omega))

theorem TwoPackets.lone (l : TwoPackets x y P Q a b) (d : RowGrid x y z u C)
    (hu : Reach x y n u 1) (eq : C = P ∪ Q ∪ {w}) :
    Reach x y (n+3) a w ∨ Reach x y (n+3) b w := by
  rw [union_comm _ {w}] at eq
  obtain ⟨i,hi,j,hj,k⟩ := d.crossing hu eq (by simp) (by simp)
  rw [mem_singleton.mp hi] at k
  rcases mem_union.mp hj with h|h
  · exact .inl ((k.trans (l.one _ h)).symm.mono (by omega))
  exact .inr ((k.trans (l.two _ h)).symm.mono (by omega))

theorem TwoPackets.span (l : TwoPackets x y P Q a b) (d : RowGrid x y z u C)
    (hu : Reach x y n u 1) (eq : C = P ∪ Q ∪ {w}) :
    Reach x y (2*n+6) a b ∧ Reach x y (2*n+7) a w ∧ Reach x y (2*n+7) b w := by
  have left := l.outgoing d hu eq
  have right := l.swap.outgoing d hu (by rw [union_comm Q P,eq] : C = Q ∪ P ∪ {w})
  have lone := l.lone d hu eq
  refine ⟨?_,?_,?_⟩
  · rcases left with k|k
    · exact k.mono (by omega)
    rcases right with e|e
    · exact e.symm.mono (by omega)
    exact (k.trans e.symm).mono (by omega)
  · rcases lone with e|e
    · exact e.mono (by omega)
    rcases left with k|k
    · exact (k.trans e).mono (by omega)
    exact k.mono (by omega)
  rcases lone with e|e
  · rcases right with k|k
    · exact (k.trans e).mono (by omega)
    exact k.mono (by omega)
  exact e.mono (by omega)

theorem ratio_packets (x y a b : G) :
    TwoPackets x y (ratioPair x y a) (ratioPair x y b) a b := by
  have bounds (i : G) : 0 < #(ratioPair x y i) ∧ #(ratioPair x y i) ≤ 2 :=
    ⟨card_pos.mpr (by simp [ratioPair]),(card_insert_le _ _).trans (by simp)⟩
  exact ⟨InRange.pair _ _ _,InRange.pair _ _ _,bounds a,bounds b⟩

#print axioms InRange.center
#print axioms TwoPackets.swap
#print axioms TwoPackets.outgoing
#print axioms TwoPackets.lone
#print axioms TwoPackets.span
#print axioms ratio_packets

end Kourovka.«20.12»

/-!
## Distance across two translated halves
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

/-- No left output on P lies in the translate of the right output on P. -/
def NoCross (x y u : G) (P : Finset G) : Prop :=
  ∀ p ∈ ({1,x⁻¹} : Finset G)*{1,x,y}*P, u⁻¹*p ∉ ({1,y⁻¹} : Finset G)*{1,x,y}*P

def ColumnBound (x y : G) (r : ℕ) (P : Finset G) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, Reach x y r i j

theorem NoCross.swap (h : NoCross x y u P) : NoCross y x u⁻¹ P := by
  unfold NoCross
  rw [show ({1,y,x} : Finset G) = {1,x,y} by ext z;simp [or_comm],inv_inv]
  intro p hp k
  exact h _ k (by rw [inv_mul_cancel_left];exact hp)

theorem ColumnBound.far (d : ColumnBound x y r P) (out : ¬ Reach x y (1+(r+1)) u 1) :
    NoCross x y u P := by
  intro p hp hq
  obtain ⟨i,hi,c,hc,e⟩ := mem_mul.mp hp
  obtain ⟨j,hj,f,hf,g⟩ := mem_mul.mp hq
  have a : Reach x y 1 i 1 := half_step (by simp) hi
  have b : Reach x y 1 j 1 := half_step (by simp) hj
  have z : Reach x y r (c*f⁻¹) 1 := reach_unit.mpr (d c hc f hf)
  apply out
  have eq : u = i*(c*f⁻¹*j⁻¹) := by
    rw [mul_assoc,← mul_inv_rev,← mul_assoc,e,g]
    group
  rw [eq]
  exact a.put (z.put b.inv)

theorem MixedRows.cross (d : MixedRows x y u C) (one : SingleAt {1,x⁻¹} {1,x,y} C p) :
    u⁻¹*p ∈ ({1,y⁻¹} : Finset G)*{1,x,y}*C := by
  have other := (mem_inter.mp (one.both d.bad (MixedRows.parts x y u))).2
  obtain ⟨a,ha,j,hj,f⟩ := mem_mul.mp other
  have row : u⁻¹*a ∈ ({1,y⁻¹} : Finset G) := by
    rcases mem_insert.mp ha with h|h
    · simp [h]
    rw [mem_singleton.mp h,inv_mul_cancel_left]
    simp
  rw [← f,← mul_assoc,mul_assoc _ ({1,x,y} : Finset G)]
  exact mul_mem_mul row hj

theorem MixedRows.link (d : MixedRows x y u C) : ¬ NoCross x y u C := by
  intro out
  have comm : CommutingSet ({1,x⁻¹} : Finset G) := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with h|h <;> rcases hj with k|k <;> simp [h,k]
  obtain ⟨a,ha,b,hb,c,hc,one⟩ := commutative_left d.up (by simp)
    (by simp : ({1,x,y} : Finset G).Nonempty) d.last comm
  have s : SingleAt {1,x⁻¹} {1,x,y} C (a*b*c) := ⟨a,ha,b,hb,c,hc,rfl,one⟩
  exact out _ s.mem (d.cross s)

theorem MixedRows.radius (d : MixedRows x y u C) (h : ColumnBound x y r C) :
    Reach x y (1+(r+1)) u 1 := by_contra fun k => d.link (h.far k)

#print axioms NoCross.swap
#print axioms ColumnBound.far
#print axioms MixedRows.cross
#print axioms MixedRows.link
#print axioms MixedRows.radius

end Kourovka.«20.12»

/-!
## Column diameter from joined packets
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

theorem ColumnBound.union (l : ColumnBound x y n P) (m : ColumnBound x y n Q)
    (cross : ∀ a ∈ P, ∀ b ∈ Q, Reach x y n a b) : ColumnBound x y n (P ∪ Q) := by
  intro a ha b hb
  rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with k|k
  · exact l _ h _ k
  · exact cross _ h _ k
  · exact (cross _ k _ h).symm
  exact m _ h _ k

theorem InRange.diameter (l : InRange x y r P a) (le : r+r ≤ n) :
    ColumnBound x y n P := by
  intro i hi j hj
  exact ((l _ hi).trans (l _ hj).symm).mono le

theorem TwoPackets.diameter (l : TwoPackets x y P Q a b) (k : Reach x y r a b)
    (le : 1+r+1 ≤ n) : ColumnBound x y n (P ∪ Q) := by
  apply (l.one.diameter (by omega : 1+1 ≤ n)).union (l.two.diameter (by omega))
  intro i hi j hj
  exact (((l.one _ hi).trans k).trans (l.two _ hj).symm).mono le

theorem TwoPackets.all (l : TwoPackets x y P Q a b) (k : Reach x y r a b)
    (le : 1+r+1 ≤ n) (h : Reach x y s a w) (g : Reach x y s b w) (ls : 1+s ≤ n) :
    ColumnBound x y n (P ∪ Q ∪ {w}) := by
  apply (l.diameter k le).union ((InRange.singleton x y w).diameter (by omega))
  intro i hi j hj
  rw [mem_singleton.mp hj]
  rcases mem_union.mp hi with e|e
  · exact ((l.one _ e).trans h).mono ls
  exact ((l.two _ e).trans g).mono ls

theorem MixedRows.sends_small (d : MixedRows x y u C) (eq : C = P ∪ Q)
    (apart : Disjoint (({1,x⁻¹} : Finset G)*{1,x,y}*P) (({1,x⁻¹} : Finset G)*{1,x,y}*Q))
    (far : NoCross x y u P) : ∀ p, SingleAt {1,x⁻¹} {1,x,y} P p →
      u⁻¹*p ∈ ({1,y⁻¹} : Finset G)*{1,x,y}*Q := by
  intro p one
  have full : SingleAt {1,x⁻¹} {1,x,y} C p := by
    rw [eq]
    apply one.extend subset_union_left
    intro a ha t ht k
    exact (mem_union.mp ht).resolve_right fun h =>
      disjoint_left.mp apart one.mem (by rw [←k];exact mul_mem_mul ha h)
  have b := d.cross full
  rw [eq,mul_union] at b
  exact (mem_union.mp b).resolve_left (far _ one.mem)

theorem MixedRows.sends_five (d : MixedRows x y u C) (eq : C = P ∪ {w})
    (apart : Disjoint (({1,x⁻¹} : Finset G)*{1,x,y}*P) (({1,x⁻¹} : Finset G)*{1,x,y}*{w}))
    (far : NoCross x y u P) : #(singles {1,x⁻¹} {1,x,y} P) ≤ 5 := by
  have tr := d.sends_small eq apart far
  have sz : #(singles {1,x⁻¹} {1,x,y} P) ≤ #(({1,y⁻¹} : Finset G)*{1,x,y}*{w}) :=
    card_le_card_of_injOn (fun p => u⁻¹*p)
      (fun _ hp => tr _ (mem_singles.mp hp)) (fun _ _ _ _ => mul_left_cancel)
  have flip : ({1,x,y} : Finset G) = {1,y,x} := by ext z;simp [or_comm]
  have e (V : Finset G) : V*{w} = band V w := by
    ext z
    simp only [mem_mul,mem_band,mem_singleton,exists_eq_left]
  rw [flip,five_grid,e,card_band,d.grid.exchange.five_count] at sz
  rwa [flip]

theorem MixedRows.cross_four (d : MixedRows x y u C) (dir : Directions x y) (size : #C = 5)
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w})
    (apart : HalfApart x y y (ratioPair x y a ∪ ratioPair x y b) {w}) :
    ¬ NoCross x y u (ratioPair x y a ∪ ratioPair x y b) := by
  intro far
  have s := d.sends_five eq apart.1 far
  have sub := apart.2
  have flip : ({1,y,x} : Finset G) = {1,x,y} := by ext z;simp [or_comm]
  rw [←flip] at sub
  have t := d.swap.sends_five eq sub far.swap
  rw [flip] at t
  have le (z : G) : #(ratioPair x y z) ≤ 2 := (card_insert_le _ _).trans (by simp)
  rw [union_comm _ {w},singleton_union] at eq
  have sep := (five_disjoint_pairs size eq (le a) (le b)).2.2.1
  have lower := dir.pair_lower d.up sep
  unfold totalSingles at lower
  omega

#print axioms ColumnBound.union
#print axioms InRange.diameter
#print axioms TwoPackets.diameter
#print axioms TwoPackets.all
#print axioms MixedRows.sends_small
#print axioms MixedRows.sends_five
#print axioms MixedRows.cross_four

end Kourovka.«20.12»

/-!
## A pair always has a near neighbor for a long row ratio
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

theorem Reach.swap (h : Reach x y r a b) : Reach y x r a b := by
  unfold Reach ratioSteps
  rw [show ({1,y,x} : Finset G) = {1,x,y} by ext z;simp [or_comm]]
  exact h

theorem MixedRows.live_far (d : MixedRows x y u C) (out : ¬ Reach x y 2 u 1) :
    ActiveIn (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C {1,u} := by
  have sep : ∀ a ∈ ({1,x⁻¹} : Finset G), ∀ b ∈ ({1,y⁻¹} : Finset G),
      ∀ i ∈ ({1,x,y} : Finset G), ∀ j ∈ ({1,x,y} : Finset G), a*i ≠ u*b*j := by
    intro a ha b hb i hi j hj k
    have left : Reach x y 1 (a*i) 1 := half_step (by simp) (mul_mem_mul ha hi)
    have right : Reach x y 1 (b*j) 1 := half_step (by simp) (mul_mem_mul hb hj)
    apply out
    have h := left.put right.inv
    rwa [k,mul_assoc u,mul_inv_cancel_right] at h
  apply block_active_of_sep d.bad sep _ d.grid.only
  · have flip : ({1,x,y} : Finset G) = {1,y,x} := by ext z;simp [or_comm]
    rw [flip]
    exact d.grid.exchange.only
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with e|e|e|e <;> subst i
  · left;simp
  · left;simp
  · exact .inr ⟨1,by simp,(mul_one _).symm⟩
  exact .inr ⟨y⁻¹,by simp,rfl⟩

theorem MixedRows.near_pair (d : MixedRows x y u C) (dir : Directions x y)
    (ends : PairedEnds x y C) (size : #C = 5) (out : ¬ Reach x y 2 u 1)
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) :
    Reach x y 4 a b ∨ Reach x y 3 a w := by
  by_contra! no
  have k := (InRange.pair x y a).apart (InRange.pair x y b) (by simp : y ∈ _) no.1
  have l := (InRange.pair x y a).apart (InRange.singleton x y w) (by simp : y ∈ _) no.2
  rw [union_assoc] at eq
  have lower := dir.pair_three_total d.up eq (k.join l).total
  have inv : ¬ Reach y x 2 u⁻¹ 1 := fun h => out (by simpa using h.swap.inv)
  have upper := d.sum_from_active ends (d.live_far out) (d.swap.live_far inv)
  obtain ⟨n,k,v⟩ := dir.pair_three_savings d.up size eq
  omega

theorem MixedRows.near_both (d : MixedRows x y u C) (dir : Directions x y)
    (ends : PairedEnds x y C) (size : #C = 5) (out : ¬ Reach x y 2 u 1)
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) :
    Reach x y 4 a b ∨ (Reach x y 3 a w ∧ Reach x y 3 b w) := by
  rcases d.near_pair dir ends size out eq with l|l
  · exact .inl l
  rw [union_comm (ratioPair x y a)] at eq
  rcases d.near_pair dir ends size out eq with r|r
  · exact .inl r.symm
  exact .inr ⟨l,r⟩

#print axioms Reach.swap
#print axioms MixedRows.live_far
#print axioms MixedRows.near_pair
#print axioms MixedRows.near_both

end Kourovka.«20.12»

/-!
## Explicit distances for the internal branch of grid 85
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

/-- Bounds on u, the distance of the pair bases, and the two distances to w. -/
def SpanBox (x y u a b w : G) (r s n : ℕ) : Prop :=
  Reach x y r u 1 ∧ Reach x y s a b ∧ Reach x y n a w ∧ Reach x y n b w

theorem MixedRows.row_grid (d : MixedRows x y u C) : RowGrid x y y u C :=
  ⟨d.up,d.bad,d.size,by simp⟩

theorem MixedRows.span_cases (d : MixedRows x y u C) (dir : Directions x y)
    (ends : PairedEnds x y C) (size : #C = 5)
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) :
    SpanBox x y u a b w 2 10 11 ∨ SpanBox x y u a b w 10 6 7 ∨
      (SpanBox x y u a b w 8 4 15 ∧ (Reach x y 11 a w ∨ Reach x y 11 b w)) := by
  have l := ratio_packets x y a b
  by_cases hu : Reach x y 2 u 1
  · obtain ⟨h,k,f⟩ := l.span d.row_grid hu eq
    exact .inl ⟨hu,h.mono (by decide),k.mono (by decide),f.mono (by decide)⟩
  right
  have small (ab : Reach x y 6 a b) (aw : Reach x y 7 a w) (bw : Reach x y 7 b w) :
      SpanBox x y u a b w 10 6 7 := by
    have bound : ColumnBound x y 8 C := by
      rw [eq]
      exact l.all ab (by decide) aw bw (by decide)
    exact ⟨(d.radius bound).mono (by decide),ab,aw,bw⟩
  rcases d.near_both dir ends size hu eq with ab|⟨aw,bw⟩
  · by_cases aw : Reach x y 3 a w
    · exact .inl (small (ab.mono (by decide)) (aw.mono (by decide)) ((ab.symm.trans aw).mono (by decide)))
    by_cases bw : Reach x y 3 b w
    · exact .inl (small (ab.mono (by decide)) ((ab.trans bw).mono (by decide)) (bw.mono (by decide)))
    right
    have p := l.one.apart (InRange.singleton x y w) (by simp : y ∈ _) aw
    have q := l.two.apart (InRange.singleton x y w) (by simp : y ∈ _) bw
    have cross := d.cross_four dir size eq (p.symm.join q.symm).symm
    have near : Reach x y 8 u 1 := by
      by_contra out
      exact cross ((l.diameter ab (by decide : 1+4+1 ≤ 6)).far (fun h => out (h.mono (by decide))))
    have one : Reach x y 11 a w ∨ Reach x y 11 b w :=
      (l.lone d.row_grid near eq).imp (fun h => h.mono (by decide)) (fun h => h.mono (by decide))
    refine ⟨⟨near,ab,?_⟩,one⟩
    rcases one with e|e
    · exact ⟨e.mono (by decide),(ab.symm.trans e).mono (by decide)⟩
    exact ⟨(ab.trans e).mono (by decide),e.mono (by decide)⟩
  exact .inl (small ((aw.trans bw.symm).mono (by decide)) (aw.mono (by decide)) (bw.mono (by decide)))

theorem span_cases_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    SpanBox x y u 1 v w 2 10 11 ∨ SpanBox x y u 1 v w 10 6 7 ∨
      (SpanBox x y u 1 v w 8 4 15 ∧ (Reach x y 11 1 w ∨ Reach x y 11 v w)) := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  apply d.span_cases (directions_85 h2 g) (paired_85 _ _ _ _) g.cols
  ext t
  simp only [ratioPair,mem_union,mem_insert,mem_singleton,mul_one]
  tauto

theorem word_bound_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    u ∈ ratioSteps x y ^ 10 ∧ v ∈ ratioSteps x y ^ 10 ∧ w ∈ ratioSteps x y ^ 15 := by
  rcases span_cases_85 h2 g with ⟨a,b,c,_⟩|⟨a,b,c,_⟩|⟨⟨a,b,c,_⟩,_⟩ <;>
    exact ⟨reach_unit.mp (a.mono (by decide)),reach_unit.mp (b.symm.mono (by decide)),
      reach_unit.mp (c.symm.mono (by decide))⟩

#print axioms MixedRows.row_grid
#print axioms MixedRows.span_cases
#print axioms span_cases_85
#print axioms word_bound_85

end Kourovka.«20.12»
