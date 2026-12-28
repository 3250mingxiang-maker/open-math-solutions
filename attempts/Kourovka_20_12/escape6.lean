/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests

/-!
An alternating path for two grouped pairs avoiding a given row.
At a step of the path, the same prefix is blocked at both copies.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C Y : Finset G} {z y t : G} {e f r s : G × G}

def TwoOptions (A B C : Finset G) (z : G) (e f : G × G) : Prop :=
  ∀ w ∈ grouped A B C, avoids B z w → w = e ∨ w = f

def Roll (e : G × G) (t : G) : G × G := (e.1, e.2*t)

def OtherPrefix (P C : Finset G) (e : G × G) (t : G) : Prop :=
  ∃ q ∈ P, ∃ c ∈ C, q ≠ e.1 ∧ q*c = e.1*e.2*t

def TwoWays (P C : Finset G) (e : G × G) (t : G) : Prop :=
  OtherPrefix P C e t ∧ OtherPrefix P C e t⁻¹

theorem twoWays_of_pair (bad : ¬ Triple A B C) (he : e ∈ grouped A B C) :
    ∃ t : G, t ≠ 1 ∧ TwoWays (A*B) C e t := by
  rcases e with ⟨p,c⟩
  obtain ⟨hp,hc,hu⟩ := mem_grouped.mp he
  obtain ⟨a,ha,b,hb,i,hi,j,hj,ne,H,K⟩ := multiple_left bad hp hc hu
  have diff : b ≠ j := by
    intro eq
    subst j
    exact ne (mul_right_cancel (H.trans K.symm))
  let t := c⁻¹*b⁻¹*j*c
  have L : a*j*c = p*c*t := by rw [← H]; unfold t; group
  have R : i*b*c = p*c*t⁻¹ := by rw [← K]; unfold t; group
  refine ⟨t,?_,⟨a*j,mul_mem_mul ha hj,c,hc,?_,L⟩,⟨i*b,mul_mem_mul hi hb,c,hc,?_,R⟩⟩
  · intro eq
    rw [eq,mul_one,← H] at L
    exact diff (mul_left_cancel (mul_right_cancel L.symm))
  · exact fun eq => diff (mul_left_cancel (H.trans eq.symm))
  · exact fun eq => diff (mul_left_cancel (eq.trans K.symm))

theorem unroll_pair (hy : y ∈ Y) (h : Roll e y ∈ grouped A B (C*Y))
    (hc : e.2 ∈ C) : e ∈ grouped A B C := by
  rcases e with ⟨p,c⟩
  obtain ⟨hp,_,hu⟩ := mem_grouped.mp h
  refine mem_grouped.mpr ⟨hp,hc,?_⟩
  intro i d hi hd eq
  obtain ⟨a,b⟩ := hu hi (mul_mem_mul hd hy) (by rw [← mul_assoc,eq,mul_assoc])
  exact ⟨a,mul_right_cancel b⟩

theorem block_roll (h : OtherPrefix (A*B) C e t) {v : G} (hv : v ∈ Y) :
    Roll e (t*v) ∉ grouped A B (C*Y) := by
  obtain ⟨q,hq,c,hc,ne,eq⟩ := h
  intro H
  have hu := (mem_grouped.mp H).2.2
  exact ne (hu hq (mul_mem_mul hc hv) (by rw [← mul_assoc,eq,mul_assoc,mul_assoc])).1

theorem both_blocked (h : TwoWays (A*B) C e t) (hy : y ∈ Y) :
    Roll e y ∉ grouped A B (C*(insert (t*y) Y)) ∧
    Roll e (t*y) ∉ grouped A B (C*(insert (t*y) Y)) := by
  constructor
  · simpa only [inv_mul_cancel_left] using
      (block_roll h.2 (mem_insert_self (t*y) Y))
  · exact block_roll h.1 (mem_insert_of_mem hy)

theorem old_pair {Z : Finset G} (sub : Y ⊆ Z)
    (h : e ∈ grouped A B (C*Z)) (hc : e.2 ∈ C*Y) : e ∈ grouped A B (C*Y) := by
  rcases e with ⟨p,c⟩
  obtain ⟨hp,_,hu⟩ := mem_grouped.mp h
  exact mem_grouped.mpr ⟨hp,hc,hu.mono (Subset.refl _) (mul_subset_mul (Subset.refl _) sub)⟩

theorem roll_step (h : TwoOptions A B (C*Y) z e (Roll r y))
    (orig : TwoOptions A B C z r s) (step : TwoWays (A*B) C r t) (hy : y ∈ Y) :
    TwoOptions A B (C*(insert (t*y) Y)) z e (Roll s (t*y)) := by
  obtain ⟨off,on⟩ := both_blocked step hy
  rintro ⟨p,b⟩ H av
  obtain ⟨c,hc,v,hv,rfl⟩ := mem_mul.mp (mem_grouped.mp H).2.1
  rcases mem_insert.mp hv with rfl | old
  · have base : (p,c) ∈ grouped A B C :=
      unroll_pair (e := (p,c)) (mem_insert_self _ Y) H hc
    rcases orig _ base av with eq | eq
    · exact (on ((congrArg (fun u => Roll u (t*y)) eq) ▸ H)).elim
    · exact Or.inr (congrArg (fun u => Roll u (t*y)) eq)
  · have earlier : (p,c*v) ∈ grouped A B (C*Y) :=
      old_pair (subset_insert _ Y) H (mul_mem_mul hc old)
    exact Or.inl ((h _ earlier av).resolve_right (fun eq => off (eq ▸ H)))

/-- With just two available endpoints they must both occur. -/
theorem options_forced (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hz : z ∈ A)
    (o : TwoOptions A B C z e f) : f ∈ grouped A B C ∧ avoids B z f ∧ f ≠ e := by
  obtain ⟨x,hx,w,hw,ne,u,v⟩ := two_avoiding h2 bad hb hc hz
  rcases o x hx u with rfl|rfl <;> rcases o w hw v with eq|eq
  all_goals grind

/-- Retain a fixed left endpoint. Any surviving old output at a later
stage can only be that endpoint. -/
def PathEnds (A B C : Finset G) (z : G) (e r : G × G) (y : G) : Prop :=
  ∃ Y : Finset G, 1 ∈ Y ∧ y ∈ Y ∧ TwoOptions A B (C*Y) z e (Roll r y) ∧
    ∀ w ∈ grouped A B (C*Y), avoids B z w → w.1*w.2 ∈ A*B*C → w = e

theorem first_roll (o : TwoOptions A B C z r e) (step : TwoWays (A*B) C r t) :
    PathEnds A B C z e e t := by
  have start : TwoOptions A B (C*({1} : Finset G)) z e (Roll r 1) := by
    have eq : Roll r 1 = r := by simp [Roll]
    rw [eq,show ({1} : Finset G) = 1 from rfl,mul_one]
    exact fun w hw av => (o w hw av).symm
  have h := roll_step start o step (mem_singleton_self (1 : G))
  have off := (both_blocked step (mem_singleton_self (1 : G))).1
  rw [mul_one] at h off
  have eq : Roll r 1 = r := by simp [Roll]
  rw [eq] at off
  refine ⟨{t,1},mem_insert_of_mem (mem_singleton_self _),mem_insert_self _ _,h,?_⟩
  rintro ⟨p,b⟩ H av inside
  obtain ⟨i,hi,d,hd,hid⟩ := mem_mul.mp inside
  have hd' : d ∈ C*({t,1} : Finset G) := by
    simpa using mul_mem_mul hd (show (1:G) ∈ ({t,1} : Finset G) from by simp)
  obtain ⟨rfl,rfl⟩ := (mem_grouped.mp H).2.2 hi hd' hid
  have base := old_pair (show ({1} : Finset G) ⊆ {t,1} by simp) H
    (show d ∈ C*({1} : Finset G) by exact mem_mul.mpr ⟨d,hd,1,mem_singleton_self _,mul_one _⟩)
  rw [show ({1} : Finset G) = 1 from rfl,mul_one] at base
  exact (o _ base av).resolve_left (fun eq => off (eq ▸ H))

theorem PathEnds.more (path : PathEnds A B C z e r y) (o : TwoOptions A B C z r s)
    (step : TwoWays (A*B) C r t) : PathEnds A B C z e s (t*y) := by
  obtain ⟨Y,id,hy,opts,inside⟩ := path
  refine ⟨insert (t*y) Y,mem_insert_of_mem id,mem_insert_self _ _,roll_step opts o step hy,?_⟩
  rintro ⟨p,b⟩ H av prev
  obtain ⟨i,hi,d,hd,hid⟩ := mem_mul.mp prev
  have old : d ∈ C*Y := by simpa using mul_mem_mul hd id
  obtain ⟨a,k⟩ := (mem_grouped.mp H).2.2 hi (mem_of_subset
    (mul_subset_mul (Subset.refl C) (subset_insert (t*y) Y)) old) hid
  subst i
  subst b
  exact inside _ (old_pair (subset_insert _ Y) H old) av prev

theorem PathEnds.escape (path : PathEnds A B C z e r y) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty) (hz : z ∈ A) :
    r.1*r.2*y ∉ A*B*C := by
  obtain ⟨Y,id,_,opts,inside⟩ := path
  obtain ⟨H,av,ne⟩ := options_forced h2 (bad_right_pad bad Y) hb (hc.mul ⟨1,id⟩) hz opts
  exact fun hit => ne (inside _ H av (by rw [mul_assoc r.1 r.2 y] at hit; exact hit))

variable {L X : Finset G} {x u v : G}

/-- The absorption set only needs to work on L, even when the larger
product has other rows. -/
theorem outside_with_gap (h2 : HasUniqueNProd 2 G) (hl : L ⊆ A)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hx : X.Nonempty)
    (cover : Absorbs X (L*B) (fun p => ¬ Multiple L B p)) (ht : t ≠ 1) :
    ∃ p ∈ A*B, ∃ c ∈ C, UniqueMul (A*B) C p c ∧ ¬ Multiple L B p ∧
      (p*c*t ∉ A*B*C ∨ p*c*t⁻¹ ∉ A*B*C) := by
  obtain ⟨g,hg,c,mc,hu,_,gap⟩ := directional_unique h2 (hx.mul (ha.mul hb)) hc ht ht
  have lift : ∃ w ∈ X, ∃ q ∈ A*B, ¬ Multiple L B q ∧ w*q = g := by
    obtain ⟨w,mw,p,mp,rfl⟩ := mem_mul.mp hg
    by_cases sub : p ∈ L*B
    · obtain ⟨a,ma,q,mq,no,eq⟩ := cover w mw p sub
      exact ⟨a,ma,q,mul_subset_mul hl (Subset.refl _) mq,no,eq⟩
    refine ⟨w,mw,p,mp,?_,rfl⟩
    rintro ⟨a,ma,b,mb,_,_,_,_,_,e,_⟩
    exact sub (mem_mul.mpr ⟨a,ma,b,mb,e⟩)
  obtain ⟨w,mw,q,mq,no,rfl⟩ := lift
  refine ⟨q,mq,c,mc,drop_multiplier mw hu,no,?_⟩
  have push (s : G) (h : q*c*s ∈ A*B*C) : w*q*c*s ∈ X*(A*B)*C := by
    rw [mul_assoc X (A*B) C, mul_assoc w q c, mul_assoc w (q*c) s]
    exact mul_mem_mul mw h
  exact gap.imp (fun h i => h (push _ i)) (fun h i => h (push _ i))

theorem two_beyond (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hl : L ⊆ A) (hb : B.Nonempty) (hc : C.Nonempty)
    (hy : y ∈ L) (test : RowTest L x y (#B-1)) :
    ∃ i ∈ grouped A B C, ∃ j ∈ grouped A B C, i ≠ j ∧
      ¬ Multiple L B i.1 ∧ ¬ Multiple L B j.1 := by
  have ha : A.Nonempty := ⟨y,hl hy⟩
  obtain ⟨X,hx,cov⟩ := bounded_absorption h2 test.abelian hy test.bound
  obtain ⟨a,ma,b,mb,hu⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (ha.mul hb) hc
  obtain ⟨s,ns,_⟩ := active_neighbors (multiple_left bad ma mb hu) mb
  obtain ⟨p,hp,c,mc,up,np,_⟩ := outside_with_gap h2 hl ha hb hc hx cov ns
  obtain ⟨t,nt,l,r⟩ := active_neighbors (multiple_left bad hp mc up) mc
  obtain ⟨q,hq,d,md,uq,nq,gap⟩ := outside_with_gap h2 hl ha hb hc hx cov nt
  refine ⟨(p,c),mem_grouped.mpr ⟨hp,mc,up⟩,(q,d),mem_grouped.mpr ⟨hq,md,uq⟩,?_,np,nq⟩
  intro h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact gap.elim (· l) (· r)

omit [DecidableEq G] in
theorem conj_ratio_sign (h : u*(v*u⁻¹)*u⁻¹ = v*u⁻¹ ∨ u*(v*u⁻¹)*u⁻¹ = (v*u⁻¹)⁻¹)
    (n : ℕ) : u^n*(v*u⁻¹)*(u^n)⁻¹ = v*u⁻¹ ∨ u^n*(v*u⁻¹)*(u^n)⁻¹ = (v*u⁻¹)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_inv_rev, mul_assoc u (u^n) (v*u⁻¹), ← mul_assoc (u*(u^n*(v*u⁻¹))),
      mul_assoc u (u^n*(v*u⁻¹))]
    rcases ih with l|r
    · rw [l]
      exact h
    rw [r,show u*(v*u⁻¹)⁻¹*u⁻¹ = (u*(v*u⁻¹)*u⁻¹)⁻¹ by simp only [mul_inv_rev,inv_inv,mul_assoc]]
    exact h.elim (fun e => .inr (by rw [e])) (fun e => .inl (by rw [e,inv_inv]))

theorem small_triangle_test (h : Commute u v ∨ u*u = v*v) (n : ℕ) :
    RowTest {u,1,v} u (1:G) n := by
  have sign : u*(v*u⁻¹)*u⁻¹ = v*u⁻¹ ∨ u*(v*u⁻¹)*u⁻¹ = (v*u⁻¹)⁻¹ := by
    rcases h with e|e
    · left
      rw [← mul_assoc u v, e.eq]
      group
    right
    calc
      _ = u*v*(u*u)⁻¹ := by group
      _ = _ := by rw [e]; group
  apply row_test_three
  intro i _ _
  simp only [rowConj,inv_one,mul_one]
  rcases conj_ratio_sign sign i with l|r
  · rw [l]
  rw [r]
  exact (Commute.refl _).inv_right

#print axioms twoWays_of_pair
#print axioms unroll_pair
#print axioms block_roll
#print axioms both_blocked
#print axioms old_pair
#print axioms roll_step
#print axioms options_forced
#print axioms first_roll
#print axioms PathEnds.more
#print axioms PathEnds.escape
#print axioms outside_with_gap
#print axioms two_beyond
#print axioms conj_ratio_sign
#print axioms small_triangle_test
end Kourovka.«20.12»
