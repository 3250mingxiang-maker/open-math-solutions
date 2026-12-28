/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import separated_blocks

@[expose] public section

/-!
## Equality in a bound by five exits
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

/-- All vertices have a neighbor, and exactly five lack a successor. -/
structure FiveRuns (u : G) (D : Finset G) : Prop where
  exits : #D - #(returns u D) = 5
  near : ∀ p ∈ D, u*p ∈ D ∨ u⁻¹*p ∈ D

theorem five_runs (sub : P ⊆ D) (step : ∀ p ∈ P, u⁻¹*p ∈ D ∧ u*p ∈ D)
    (total : #D = 29) (big : 19 ≤ #P) (cap : #(returns (u^4) D) ≤ 10) :
    FiveRuns u D := by
  let V := returns u D ∪ returns u⁻¹ D
  have inc : V ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have sub' : P ⊆ V := fun p hp => mem_union_left _ (mem_returns.mpr ⟨sub hp,(step p hp).2⟩)
  have step' (p : G) (hp : p ∈ P) : u⁻¹*p ∈ V ∧ u*p ∈ V := by
    exact ⟨mem_union_left _ (mem_returns.mpr ⟨(step p hp).1,by simpa using sub hp⟩),
      mem_union_right _ (mem_returns.mpr ⟨(step p hp).2,by simpa using sub hp⟩)⟩
  obtain ⟨E,e,h⟩ := returns_interior sub' step'
  have small := e.trans inc
  have high := card_le_card small
  have four := returns_power u E 4
  have last := (card_le_card (returns_mono (u^4) small)).trans cap
  have first := returns_le u E
  have eq := eq_of_subset_of_card_le small (by omega)
  subst E
  refine ⟨by omega,?_⟩
  intro p hp
  exact (mem_union.mp (e hp)).imp (fun k => (mem_returns.mp k).2) (fun k => (mem_returns.mp k).2)

/-- If there are no edges internal to a set, its vertices with two
neighbors consume two distinct edges, the others at least one. -/
theorem edge_demand (near : ∀ p ∈ D, u*p ∈ D ∨ u⁻¹*p ∈ D)
    (sub : P ⊆ D) (ind : ∀ p ∈ P, u*p ∉ P) (inQ : Q ⊆ P)
    (step : ∀ p ∈ Q, u⁻¹*p ∈ D ∧ u*p ∈ D) :
    #P + #Q ≤ #(returns u D) := by
  let X := P ∩ returns u D
  let Y := P ∩ returns u⁻¹ D
  have cov : P ⊆ X ∪ Y := by
    intro p hp
    rcases near _ (sub hp) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_returns.mpr ⟨sub hp,h⟩⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hp,mem_returns.mpr ⟨sub hp,h⟩⟩)
  have both : Q ⊆ X ∩ Y := by
    intro p hp
    have a := inQ hp
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨a,mem_returns.mpr ⟨sub a,(step p hp).2⟩⟩,
      mem_inter.mpr ⟨a,mem_returns.mpr ⟨sub a,(step p hp).1⟩⟩⟩
  have out : X ∪ Y.image (u⁻¹*·) ⊆ returns u D := by
    apply union_subset inter_subset_right
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨m,n⟩ := mem_returns.mp (mem_inter.mp ha).2
    exact mem_returns.mpr ⟨n,by simpa⟩
  have dis : Disjoint X (Y.image (u⁻¹*·)) := by
    apply disjoint_left.mpr
    intro p hp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ind _ (mem_inter.mp hp).1 (by rw [mul_inv_cancel_left];exact (mem_inter.mp ha).1)
  have h := card_le_card out
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ e => mul_left_cancel e)] at h
  rw [← card_union_add_card_inter] at h
  exact (Nat.add_le_add (card_le_card cov) (card_le_card both)).trans h

#print axioms five_runs
#print axioms edge_demand

end Kourovka.«20.12»

/-!
## Charging the last visit to a coset to the next exit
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

/-- The first positive time at which the base coset returns. -/
structure CosetPeriod (J : Subgroup G) (u : G) (n : ℕ) : Prop where
  pos : 0 < n
  last : u^n ∈ J
  no : ∀ k : ℕ, 0 < k → k < n → u^k ∉ J

noncomputable def cycleSites (J : Subgroup G) (u : G) (n : ℕ) (a : G) : Finset (Set G) := by
  classical
  exact (range n).image (fun i => position J (u^i*a))

variable {Z : Set G}

omit [DecidableEq G] in
theorem mem_cycle : Z ∈ cycleSites J u n a ↔ ∃ i < n, position J (u^i*a) = Z := by
  classical
  simp only [cycleSites,mem_image,mem_range]

omit [DecidableEq G] in
theorem CosetPeriod.inject (h : CosetPeriod J u n) {k l : ℕ} (sk : k < n) (sl : l < n)
    (e : position J (u^k) = position J (u^l)) : k = l := by
  have step (i j : ℕ) (hi : i < n) (lt : j < i)
      (eq : position J (u^i) = position J (u^j)) : False := by
    apply h.no (i-j) (by omega) (by omega)
    have a := position_eq.mp eq
    rw [show u^i = u^(i-j)*u^j by rw [← pow_add,Nat.sub_add_cancel lt.le],mul_inv_cancel_right] at a
    exact a
  rcases lt_trichotomy k l with lt|eq|lt
  · exact (step l k sl lt e.symm).elim
  · exact eq
  exact (step k l sk lt e).elim

omit [DecidableEq G] in
theorem CosetPeriod.cycle_size (h : CosetPeriod J u n) (a : G) :
    #(cycleSites J u n a) = n := by
  classical
  unfold cycleSites
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  exact h.inject (mem_range.mp hi) (mem_range.mp hj)
    ((rightPerm a).injective (by simpa only [right_position] using eq))

omit [DecidableEq G] in
theorem CosetPeriod.cycle_zero (h : CosetPeriod J u n) (p : G) :
    position J p ∈ cycleSites J u n p :=
  mem_cycle.mpr ⟨0,h.pos,by simp⟩

omit [DecidableEq G] in
theorem CosetPeriod.next (h : CosetPeriod J u n) (a : G) :
    cycleSites J u n (u*a) ⊆ cycleSites J u n a := by
  intro Z hz
  obtain ⟨i,hi,rfl⟩ := mem_cycle.mp hz
  rw [← mul_assoc,← pow_succ]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with eq|lt
  · rw [show i+1 = n from eq,stable_site h.last]
    exact h.cycle_zero _
  exact mem_cycle.mpr ⟨_,lt,rfl⟩

omit [DecidableEq G] in
theorem CosetPeriod.back (h : CosetPeriod J u n) {k : ℕ} (small : k < n) (a : G) :
    position J a ∈ cycleSites J u n (u^k*a) := by
  by_cases e : k = 0
  · simpa [e] using h.cycle_zero a
  exact mem_cycle.mpr ⟨n-k,by omega,by
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel small.le,stable_site h.last]⟩

omit [DecidableEq G] in
theorem CosetPeriod.recover (h : CosetPeriod J u n) {k l : ℕ} (sk : k < n) (sl : l < n)
    (same : position J a = position J b) (eq : u^k*a = u^l*b) : a = b := by
  have f (i j : ℕ) (hi : i < n) (lt : j < i) (e : u^i*a = u^j*b) : False := by
    rw [show u^i = u^j*u^(i-j) by rw [← pow_add,Nat.add_sub_of_le lt.le],mul_assoc] at e
    have z := mul_left_cancel e
    apply h.no (i-j) (by omega) (by omega)
    simpa only [← z,mul_inv_cancel_right] using position_eq.mp same.symm
  rcases lt_trichotomy k l with lt|e|lt
  · rw [show u^l = u^k*u^(l-k) by rw [← pow_add,Nat.add_sub_of_le lt.le],mul_assoc] at eq
    have z := mul_left_cancel eq.symm
    exact (h.no (l-k) (by omega) (by omega)
      (by simpa only [← z,mul_inv_cancel_right] using position_eq.mp same)).elim
  · subst l
    exact mul_left_cancel eq
  exact (f k l sk lt eq).elim

#print axioms mem_cycle
#print axioms CosetPeriod.inject
#print axioms CosetPeriod.cycle_size
#print axioms CosetPeriod.cycle_zero
#print axioms CosetPeriod.next
#print axioms CosetPeriod.back
#print axioms CosetPeriod.recover

end Kourovka.«20.12»

/-!
## One column must be visited by every run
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

/-- Count exits that have a specified coset on their cyclic list. -/
theorem CosetPeriod.charge (h : CosetPeriod J u n)
    (sub : P ⊆ D) (same : ∀ p ∈ P, position J p = position J c)
    (next : ∀ p ∈ P, u^n*p ∈ D → u^n*p ∈ P) :
    #P - #(returns (u^n) P) ≤
      #((D \ returns u D).filter fun p => position J c ∈ cycleSites J u n p) := by
  let S := P \ returns (u^n) P
  have find (a : G) (ha : a ∈ S) : ∃ i < n, u^i*a ∈ D \ returns u D := by
    obtain ⟨pa,out⟩ := mem_sdiff.mp ha
    exact run_exit_from (fun all => out (mem_returns.mpr ⟨pa,next _ pa (all n le_rfl)⟩)) (sub pa)
  choose! f small exit using find
  have eq : #S = #P - #(returns (u^n) P) := card_sdiff_of_subset (filter_subset _ _)
  rw [← eq]
  apply card_le_card_of_injOn (fun a => u^(f a)*a)
  · intro a ha
    exact mem_filter.mpr ⟨exit _ ha,by
      rw [← same _ (mem_sdiff.mp ha).1]
      exact h.back (small _ ha) a⟩
  intro a ha b hb e
  exact h.recover (small _ ha) (small _ hb)
    ((same _ (mem_sdiff.mp ha).1).trans (same _ (mem_sdiff.mp hb).1).symm) e

omit [DecidableEq G] in
theorem CosetPeriod.from_exit (h : CosetPeriod J u n)
    (exit : ∀ p ∈ D, u*p ∉ D → position J c ∈ cycleSites J u n p)
    (h2 : HasUniqueNProd 2 G) (un : u ≠ 1) :
    ∀ p ∈ D, position J c ∈ cycleSites J u n p := by
  classical
  intro p hp
  by_contra no
  let E := D.filter fun q => position J c ∉ cycleSites J u n q
  have ne : E.Nonempty := ⟨_,mem_filter.mpr ⟨hp,no⟩⟩
  obtain ⟨q,hq,out⟩ := left_exit h2 (inv_ne_one.mpr un) ne
  rw [inv_inv] at out
  obtain ⟨hd,miss⟩ := mem_filter.mp hq
  exact miss (exit _ hd (fun k => out (mem_filter.mpr ⟨k,fun hit => miss (h.next q hit)⟩)))

theorem CosetPeriod.visits (h : CosetPeriod J u n) (d : FiveRuns u D)
    (sub : P ⊆ D) (same : ∀ p ∈ P, position J p = position J c)
    (next : ∀ p ∈ P, u^n*p ∈ D → u^n*p ∈ P) (sz : #P = 8)
    (cap : #(returns (u^n) P) ≤ 3)
    (h2 : HasUniqueNProd 2 G) (un : u ≠ 1) :
    #(returns (u^n) P) = 3 ∧ ∀ p ∈ D, position J c ∈ cycleSites J u n p := by
  classical
  have k := h.charge sub same next
  have count : #(D \ returns u D) = 5 := (card_sdiff_of_subset (filter_subset _ _)).trans d.exits
  have le := card_filter_le (D \ returns u D) (fun p => position J c ∈ cycleSites J u n p)
  refine ⟨by omega,h.from_exit ?_ h2 un⟩
  intro p hp out
  have eq := eq_of_subset_of_card_le (filter_subset (fun p => position J c ∈ cycleSites J u n p)
    (D \ returns u D)) (by omega)
  have v : p ∈ D \ returns u D := mem_sdiff.mpr ⟨hp,fun h => out (mem_returns.mp h).2⟩
  rw [← eq] at v
  exact (mem_filter.mp v).2

#print axioms CosetPeriod.charge
#print axioms CosetPeriod.from_exit
#print axioms CosetPeriod.visits

end Kourovka.«20.12»

/-!
## The four-cycle with cyclic point stabilizer
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {J : Subgroup G}
variable {x y u v w a b p q z g t : G}
variable {i j k l : Fin 4} {f : Fin 4 → Fin 4}

set_option maxHeartbeats 1200000 in
/-- A permutation fixing zero and commuting with all the permutations
obtained by changing the base point preserves parity. -/
theorem four_cycle_parity :
    ∀ f : Fin 4 → Fin 4, f 0 = 0 → Function.Injective f →
      (∀ i j, f (f (i+j) - f j) = f (f i + j) - f j) →
      ∀ i, (f i).val % 2 = i.val % 2 := by
  decide +kernel

/-- The indices of the right action on the successive cosets. -/
def FourAction (J : Subgroup G) (u x : G) (f : Fin 4 → Fin 4) : Prop :=
  ∀ i : Fin 4, position J (u^i.val*x) = position J (u^(f i).val)

theorem pos_shift (e : position J a = position J b) (t : G) :
    position J (a*t) = position J (b*t) := by
  rw [← right_position,e,right_position]

theorem CosetPeriod.four_add (h : CosetPeriod J u 4) (i j : Fin 4) :
    position J (u^i.val*u^j.val) = position J (u^(i+j).val) := by
  rw [← pow_add,Fin.val_add]
  by_cases le : i.val+j.val < 4
  · rw [Nat.mod_eq_of_lt le]
  have eq : i.val+j.val = 4 + (i.val+j.val)%4 := by omega
  conv => lhs; rw [eq,pow_add,stable_site h.last]

theorem CosetPeriod.four_flip (h : CosetPeriod J u 4) (i j : Fin 4) :
    position J (u^i.val*(u^j.val)⁻¹) = position J (u^(i-j).val) := by
  apply (rightPerm (u^j.val)).injective
  rw [right_position,right_position,inv_mul_cancel_right,h.four_add,sub_add_cancel]

theorem CosetPeriod.eq_four (h : CosetPeriod J u 4)
    (e : position J (u^i.val) = position J (u^j.val)) : i = j :=
  Fin.ext (h.inject i.isLt j.isLt e)

theorem FourAction.injective (d : FourAction J u x f) (h : CosetPeriod J u 4) :
    Function.Injective f := by
  intro i j e
  apply h.eq_four
  apply (rightPerm x).injective
  rw [right_position,right_position,d i,d j,e]

theorem FourAction.zero (d : FourAction J u x f) (h : CosetPeriod J u 4) (hx : x ∈ J) :
    f 0 = 0 := by
  apply h.eq_four
  rw [← d 0]
  simpa using stable_site hx 1

theorem FourAction.base (d : FourAction J u x f) (j : Fin 4) :
    u^j.val*x*(u^(f j).val)⁻¹ ∈ J := position_eq.mp (d j)

theorem FourAction.change (d : FourAction J u x f) (h : CosetPeriod J u 4) (i j : Fin 4) :
    position J (u^i.val*(u^j.val*x*(u^(f j).val)⁻¹)) =
      position J (u^(f (i+j) - f j).val) := by
  rw [← mul_assoc,← mul_assoc]
  exact (pos_shift ((pos_shift (h.four_add i j) x).trans (d _)) _).trans (h.four_flip _ _)

#print axioms four_cycle_parity
#print axioms pos_shift
#print axioms CosetPeriod.four_add
#print axioms CosetPeriod.four_flip
#print axioms CosetPeriod.eq_four
#print axioms FourAction.injective
#print axioms FourAction.zero
#print axioms FourAction.base
#print axioms FourAction.change

end Kourovka.«20.12»

/-!
## Parity on a four-point orbit of a coset action
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {J : Subgroup G}
variable {x y u v w a b p q z g t : G}
variable {i j k l : Fin 4} {f : Fin 4 → Fin 4}

theorem CosetPeriod.slide (h : CosetPeriod J u 4) (i : Fin 4) :
    position J (u^i.val*u^4) = position J (u^i.val) := by
  rw [← pow_add,add_comm,pow_add,stable_site h.last]

theorem FourAction.orbit (d : FourAction J u x f) (h : CosetPeriod J u 4)
    (hg : g ∈ middleGroup x (u^4)) (b : Fin 4 → ℕ) (inv : ∀ i, b (f i) = b i)
    (i : Fin 4) :
    ∃ j : Fin 4, b j = b i ∧ position J (u^i.val*g) = position J (u^j.val) ∧
      position J (u^(f i).val*g) = position J (u^(f j).val) := by
  unfold middleGroup at hg
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨i,rfl,by simp,by simp⟩
  | mul_right t _ a ha ih =>
    obtain ⟨j,col,e,v⟩ := ih
    rw [← mul_assoc,← mul_assoc, pos_shift e, pos_shift v]
    rcases (show a = x ∨ a = u^4 by simpa using ha) with ea|ea <;> subst a
    · exact ⟨f j,(inv _).trans col,d _,d _⟩
    exact ⟨j,col,h.slide _,h.slide _⟩
  | mul_inv_cancel t _ a ha ih =>
    obtain ⟨j,col,e,v⟩ := ih
    rw [← mul_assoc,← mul_assoc, pos_shift e, pos_shift v]
    rcases (show a = x ∨ a = u^4 by simpa using ha) with ea|ea <;> subst a
    · obtain ⟨l,rfl⟩ := Finite.surjective_of_injective (d.injective h) j
      have back (k : Fin 4) : position J (u^(f k).val*x⁻¹) = position J (u^k.val) := by
        simpa only [mul_inv_cancel_right] using pos_shift (d k).symm x⁻¹
      exact ⟨l,(inv l).symm.trans col,back _,back _⟩
    have back (k : Fin 4) : position J (u^k.val*(u^4)⁻¹) = position J (u^k.val) := by
      exact (pos_shift (h.slide k).symm ((u^4)⁻¹)).trans
        (congrArg (position J) (mul_inv_cancel_right (u^k.val) (u^4)))
    exact ⟨j,col,back _,back _⟩

theorem FourAction.parity (d : FourAction J u x f) (h : CosetPeriod J u 4)
    (hx : x ∈ J) (gen : J ≤ middleGroup x (u^4)) (i : Fin 4) :
    (f i).val % 2 = i.val % 2 := by
  refine four_cycle_parity f (d.zero h hx) (d.injective h) ?_ i
  intro l j
  obtain ⟨k,_,e,v⟩ := d.orbit h (gen (d.base j)) (fun _ => 0) (fun _ => rfl) l
  have eq := h.eq_four (e.symm.trans (d.change h l j))
  exact (congrArg f eq.symm).trans (h.eq_four (v.symm.trans (d.change h (f l) j)))

theorem FourAction.odd (d : FourAction J u x f) (h : CosetPeriod J u 4)
    (hx : x ∈ J) (gen : J ≤ middleGroup x (u^4)) (hg : g ∈ J) :
    ∃ j : Fin 4, j.val % 2 = 1 ∧ position J (u*g) = position J (u^j.val) := by
  obtain ⟨j,k,e,_⟩ := d.orbit h (gen hg) (fun i => i.val % 2) (d.parity h hx gen) 1
  exact ⟨j,k,by simpa using e⟩

#print axioms CosetPeriod.slide
#print axioms FourAction.orbit
#print axioms FourAction.parity
#print axioms FourAction.odd

end Kourovka.«20.12»

/-!
## A two-colouring forced by the index-four orbit
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {J : Subgroup G}
variable {x y u v w a b p q z g t : G}
variable {i j k l : Fin 4} {f : Fin 4 → Fin 4}

theorem four_action
    (closed : cycleSites J u 4 (x*w) ⊆ cycleSites J u 4 w) :
    ∃ f : Fin 4 → Fin 4, FourAction J u x f := by
  have step (i : Fin 4) : ∃ j : Fin 4, position J (u^i.val*x) = position J (u^j.val) := by
    obtain ⟨j,hj,e⟩ := mem_cycle.mp (closed (mem_cycle.mpr ⟨i.val,i.isLt,rfl⟩))
    refine ⟨⟨j,hj⟩,(rightPerm w).injective ?_⟩
    rw [right_position,right_position,mul_assoc]
    exact e.symm
  choose f hf using step
  exact ⟨f,hf⟩

theorem CosetPeriod.flag (h : CosetPeriod J u 4) (w : G) :
    ∃ b : Set G → Fin 2, ∀ i : Fin 4, (b (position J (u^i.val*w))).val = i.val % 2 := by
  classical
  let a : Fin 4 → Set G := fun i => position J (u^i.val*w)
  have inj : Function.Injective a := by
    intro i j e
    apply h.eq_four
    apply (rightPerm w).injective
    rw [right_position,right_position]
    exact e
  refine ⟨fun z => ⟨(Function.invFun a z).val % 2,by omega⟩,?_⟩
  intro i
  change (Function.invFun a (a i)).val % 2 = _
  rw [Function.leftInverse_invFun inj i]

theorem FourAction.colour (d : FourAction J u x f) (h : CosetPeriod J u 4)
    (hx : x ∈ J) (gen : J ≤ middleGroup x (u^4)) (w : G) :
    ∃ b : Set G → Fin 2, ∀ p, position J p ∈ cycleSites J u 4 w →
      b (position J (u*p)) ≠ b (position J p) := by
  obtain ⟨b,col⟩ := h.flag w
  refine ⟨b,?_⟩
  intro p hp e
  obtain ⟨k,hk,kp⟩ := mem_cycle.mp hp
  let i : Fin 4 := ⟨k,hk⟩
  have hg : p*(u^i.val*w)⁻¹ ∈ J := position_eq.mp kp.symm
  obtain ⟨j,odd,eq⟩ := d.odd h hx gen hg
  have ep : position J (u*p) = position J (u^(j+i).val*w) := by
    calc
      position J (u*p) = position J ((u*(p*(u^i.val*w)⁻¹))*(u^i.val*w)) := by group
      _ = position J (u^j.val*(u^i.val*w)) := pos_shift eq _
      _ = _ := by rw [← mul_assoc];exact pos_shift (h.four_add j i) _
  rw [ep,← kp] at e
  have a := congrArg Fin.val e
  change (b (position J (u^(j+i).val*w))).val = (b (position J (u^i.val*w))).val at a
  rw [col,col,Fin.val_add] at a
  omega

#print axioms four_action

#print axioms CosetPeriod.flag
#print axioms FourAction.colour

end Kourovka.«20.12»
