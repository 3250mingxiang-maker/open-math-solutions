/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import extra_edges

@[expose] public section

/-!
## Filling gaps on right progressions

A grouped prefix set with all active entries interior in direction z
must have a right z-line of diameter at most one. A line with missing
intermediate points can be completed using the two-letter middle set.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {D E P C : Finset G} {a p z : G}

def Interior (P : Finset G) (z p : G) := p*z ∈ P ∧ p*z⁻¹ ∈ P

/-- In D times {1,z} there is a collision in each row, and each
product outside P is repeated. -/
structure Runs (P : Finset G) (z : G) (D : Finset G) : Prop where
  adjacent : ∀ d ∈ D, d*z ∈ D ∨ d*z⁻¹ ∈ D
  left : ∀ d ∈ D, d ∈ P ∨ d*z⁻¹ ∈ D
  right : ∀ d ∈ D, d*z ∈ P ∨ d*z ∈ D

theorem Runs.union (h : Runs P z D) (k : Runs P z E) : Runs P z (D ∪ E) := by
  constructor
  · intro d hd
    rcases mem_union.mp hd with u|u
    · exact (h.adjacent d u).imp (mem_union_left _) (mem_union_left _)
    · exact (k.adjacent d u).imp (mem_union_right _) (mem_union_right _)
  · intro d hd
    rcases mem_union.mp hd with u|u
    · exact (h.left d u).imp_right (mem_union_left _)
    · exact (k.left d u).imp_right (mem_union_right _)
  · intro d hd
    rcases mem_union.mp hd with u|u
    · exact (h.right d u).imp_right (mem_union_left _)
    · exact (k.right d u).imp_right (mem_union_right _)

/-- Interpolate any two members of P at least two steps apart. -/
theorem run_between {n : ℕ} (size : 2 ≤ n) (ha : a ∈ P) (hp : a*z^n ∈ P) :
    ∃ D, Runs P z D ∧ a ∈ D ∧ a*z^n*z⁻¹ ∈ D := by
  let D := (range n).image fun j => a*z^j
  have inD (j : ℕ) (h : j < n) : a*z^j ∈ D := mem_image.mpr ⟨j,mem_range.mpr h,rfl⟩
  have right (j : ℕ) (h : j+1 < n) : a*z^j*z ∈ D := by
    rw [mul_assoc,← pow_succ]
    exact inD _ h
  have left (j : ℕ) (h : j < n) : a*z^(j+1)*z⁻¹ ∈ D := by
    rw [pow_succ,← mul_assoc,mul_inv_cancel_right]
    exact inD _ h
  refine ⟨D,⟨?_,?_,?_⟩,?_,?_⟩
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    have h := mem_range.mp hj
    cases j with
    | zero => exact .inl (right _ (by omega))
    | succ j => exact .inr (left _ (by omega))
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    have h := mem_range.mp hj
    cases j with
    | zero => exact .inl (by simpa using ha)
    | succ j => exact .inr (left _ (by omega))
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    have h := mem_range.mp hj
    by_cases lt : j+1 < n
    · exact .inr (right _ lt)
    · exact .inl (by rw [mul_assoc,← pow_succ,show j+1 = n by omega]; exact hp)
  · simpa using inD 0 (by omega)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact left j (by omega)

def Along (P : Finset G) (z p : G) : Prop :=
  Interior P z p ∨ ∃ n : ℕ, 2 ≤ n ∧ (p*z^n ∈ P ∨ p*(z^n)⁻¹ ∈ P)

def Placed (P : Finset G) (z p : G) (D : Finset G) : Prop :=
  (p ∈ D ∨ p*z⁻¹ ∈ D) ∧ (Interior P z p → p ∈ D ∧ p*z⁻¹ ∈ D)

omit [DecidableEq G] in
theorem Placed.mono (h : Placed P z p D) (sub : D ⊆ E) : Placed P z p E :=
  ⟨h.1.imp (@sub _) (@sub _),fun u => ⟨sub (h.2 u).1,sub (h.2 u).2⟩⟩

theorem Along.place (hp : p ∈ P) (h : Along P z p) : ∃ D, Runs P z D ∧ Placed P z p D := by
  by_cases mid : Interior P z p
  · have eq : p*z⁻¹*z^2 = p*z := by group
    obtain ⟨D,r,l,t⟩ := run_between (z := z) (n := 2) le_rfl mid.2 (by rw [eq]; exact mid.1)
    rw [eq,mul_inv_cancel_right] at t
    exact ⟨D,r,.inl t,fun _ => ⟨t,l⟩⟩
  obtain ⟨n,hn,yes|yes⟩ := h.resolve_left mid
  · obtain ⟨D,r,l,_⟩ := run_between hn hp yes
    exact ⟨D,r,.inl l,fun v => (mid v).elim⟩
  · obtain ⟨D,r,_,u⟩ := run_between (z := z) hn yes (by rw [inv_mul_cancel_right];exact hp)
    rw [inv_mul_cancel_right] at u
    exact ⟨D,r,.inr u,fun v => (mid v).elim⟩

theorem place_all (sub : E ⊆ P) (h : ∀ p ∈ E, Along P z p) :
    ∃ D, Runs P z D ∧ ∀ p ∈ E, Placed P z p D := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅,⟨by simp,by simp,by simp⟩,by simp⟩
  | @insert a E _ ih =>
    obtain ⟨D,r,l⟩ := ih (Subset.trans (subset_insert _ _) sub)
      (fun p hp => h p (mem_insert_of_mem hp))
    obtain ⟨F,s,k⟩ := (h _ (mem_insert_self _ _)).place (sub (mem_insert_self _ _))
    refine ⟨D ∪ F,r.union s,?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|m
    · exact k.mono subset_union_right
    · exact (l _ m).mono subset_union_left

#print axioms Runs.union
#print axioms run_between
#print axioms Placed.mono
#print axioms Along.place
#print axioms place_all

theorem Runs.triple (h : Runs P z D) (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hd : D.Nonempty) (hc : C.Nonempty) : Triple D {1,z} C := by
  have l : (1 : G) ∈ ({1,z} : Finset G) := by simp
  have r : z ∈ ({1,z} : Finset G) := by simp
  have small : #({1,z} : Finset G) ≤ 2 := by simp [hz.symm]
  by_contra bad
  obtain ⟨a,ha,t,ht,u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty hd
    ((show ({1,z} : Finset G).Nonempty from ⟨1,l⟩).mul hc)
  have v : Available D {1,z} C a := ⟨ha,t,ht,u⟩
  rcases h.adjacent _ ha with right|left
  · have ne : a ≠ a*z := fun e => hz (mul_left_cancel (e.symm.trans (mul_one _).symm))
    exact (v.two_letters bad small ht u z r).2
      ⟨a,ha,z,r,_,right,1,l,ne,rfl,mul_one _⟩
  · have ne : a ≠ a*z⁻¹ := by
      intro eq
      have h : a*z = a := by conv_lhs => rw [eq,inv_mul_cancel_right]
      exact hz (mul_left_cancel (h.trans (mul_one _).symm))
    exact (v.two_letters bad small ht u 1 l).2
      ⟨a,ha,1,l,_,left,z,r,ne,rfl,by rw [inv_mul_cancel_right,mul_one]⟩

theorem Runs.boundary {d t : G} (h : Runs P z D) (hz : z ≠ 1)
    (hd : d ∈ D) (ht : t ∈ ({1,z} : Finset G)) (u : UniqueMul D {1,z} d t) :
    d*t ∈ P ∧ ¬ (d*t ∈ D ∧ d*t*z⁻¹ ∈ D) := by
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · have out : d*z⁻¹ ∉ D := fun h' =>
      hz (u h' (show z ∈ ({1,z} : Finset G) by simp) (by rw [inv_mul_cancel_right,mul_one])).2
    rw [mul_one]
    exact ⟨(h.left _ hd).resolve_right out,fun e => out e.2⟩
  · have out : d*t ∉ D := fun h' =>
      hz (u h' (show (1 : G) ∈ ({1,t} : Finset G) by simp) (mul_one _)).2.symm
    exact ⟨(h.right _ hd).resolve_right out,fun e => out e.1⟩

theorem Placed.hit (h : Placed P z p D) :
    ∃ a ∈ D, ∃ b ∈ ({1,z} : Finset G), a*b = p := by
  rcases h.1 with l|r
  · exact ⟨_,l,1,by simp,mul_one _⟩
  · exact ⟨_,r,z,by simp,inv_mul_cancel_right _ _⟩

/-- If there is no line of diameter at most one, a unique grouped
pair is possible with the first entry missing a right neighbor. -/
theorem line_gap (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (h : ∀ p ∈ P, Along P z p) :
    ∃ p ∈ P, ∃ c ∈ C, UniqueMul P C p c ∧ ¬ Interior P z p := by
  obtain ⟨D,cover,place⟩ := place_all (Subset.refl P) h
  obtain ⟨p,hp⟩ := hp
  obtain ⟨x,hx,_⟩ := (place p hp).hit
  obtain ⟨d,hd,b,hb,c,cc,u⟩ := cover.triple h2 hz ⟨x,hx⟩ hc
  have db : UniqueMul D {1,z} d b := by
    intro y t hy ht e
    have v := u _ hy _ ht _ cc (by rw [e])
    exact ⟨v.1,v.2.1⟩
  obtain ⟨good,out⟩ := cover.boundary hz hd hb db
  refine ⟨_,good,c,cc,?_,fun m => out ((place _ good).2 m)⟩
  intro p t h' ht e
  obtain ⟨a,ha,i,hi,rfl⟩ := (place _ h').hit
  obtain ⟨rfl,rfl,rfl⟩ := u _ ha _ hi _ ht e
  exact ⟨rfl,rfl⟩

/-- All active prefixes have both right neighbors, so there is a
point on a short line. Both alternatives allow gaps elsewhere. -/
theorem short_line (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty)
    (inside : ∀ p ∈ P, ∀ c ∈ C, UniqueMul P C p c → Interior P z p) :
    ∃ p ∈ P, ¬ Along P z p := by
  by_contra! h
  obtain ⟨p,m,c,l,u,out⟩ := line_gap h2 hz hp hc h
  exact out (inside _ m _ l u)

#print axioms Runs.triple
#print axioms Runs.boundary
#print axioms Placed.hit
#print axioms line_gap
#print axioms short_line

end Kourovka.«20.12»

/-!
## Two systems of right progressions

If every finite nonempty set has a point isolated on at least one of the
two progressions through it, the two increments freely generate.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [Group D]
variable {s : Bool → G} {t : Bool → D} {f : G → D} {X : Finset G} {x : G}

def Thin (s : Bool → G) : Prop :=
  ∀ X : Finset G, X.Nonempty → ∃ x ∈ X, ∃ i, ∀ n : ℤ, x * s i ^ n ∈ X → n = 0

def LineLabel (s : Bool → G) (t : Bool → D) (X : Finset G) (f : G → D) : Prop :=
  ∀ x ∈ X, ∀ i, ∀ n : ℤ, x * s i ^ n ∈ X → f (x * s i ^ n) = f x * t i ^ n

theorem Thin.infinite (h : Thin s) (i : Bool) (n : ℤ) (e : s i ^ n = 1) : n = 0 := by
  let X : Finset G := {1,s (!i)}
  obtain ⟨a,ha,j,sep⟩ := h X (by simp [X])
  by_cases ji : j = i
  · exact sep n (by rwa [ji,e,mul_one])
  have ji' : j = (!i) := by cases i <;> cases j <;> simp_all
  subst j
  simp only [X,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · have := sep 1 (by simp [X])
    omega
  · have := sep (-1) (by simp [X])
    omega

/-- To extend along one line it suffices to use a single old point
on it, if any. All old points prescribe the same value. -/
theorem LineLabel.value (h : LineLabel s t (X.erase x) f) (i : Bool) :
    ∃ d : D, ∀ n : ℤ, x*s i ^ n ∈ X.erase x → f (x*s i ^ n) = d*t i ^ n := by
  by_cases used : ∃ m : ℤ, x*s i ^ m ∈ X.erase x
  · obtain ⟨m,hm⟩ := used
    refine ⟨f (x*s i ^ m)*(t i ^ m)⁻¹,?_⟩
    intro n hn
    have shift : x*s i ^ m*s i ^ (-m+n) = x*s i ^ n := by
      rw [mul_assoc,← zpow_add,add_neg_cancel_left]
    have v := h _ hm i (-m+n) (by rw [shift];exact hn)
    rwa [shift,zpow_add,zpow_neg,← mul_assoc] at v
  · exact ⟨1,fun n hn => (used ⟨n,hn⟩).elim⟩

theorem LineLabel.extend (h : LineLabel s t (X.erase x) f) (thin : Thin s)
    (i : Bool) (sep : ∀ n : ℤ, x*s i ^ n ∈ X → n = 0) :
    ∃ g, LineLabel s t X g := by
  obtain ⟨d,set⟩ := h.value (!i)
  let g (a : G) := if a = x then d else f a
  have keep {a : G} (ne : a ≠ x) : g a = f a := ite_eq_right ne
  have setAt (j : Bool) (n : ℤ) (hn : x*s j ^ n ∈ X) :
      g (x*s j ^ n) = g x*t j ^ n := by
    by_cases yx : x*s j ^ n = x
    · have eq := thin.infinite j n (mul_left_cancel (yx.trans (mul_one _).symm))
      simp [eq]
    by_cases ji : j = i
    · subst j; exact (yx (by rw [sep n hn,zpow_zero,mul_one])).elim
    have ji' : j = (!i) := by cases i <;> cases j <;> simp_all
    subst j
    rw [keep yx,set n (mem_erase.mpr ⟨yx,hn⟩),show g x = d from ite_eq_left rfl]
  refine ⟨g,?_⟩
  intro a ha j n hn
  by_cases ax : a = x
  · subst a; exact setAt j n hn
  by_cases yx : a*s j ^ n = x
  · have eq : x*s j ^ (-n) = a := by rw [← yx,zpow_neg,mul_inv_cancel_right]
    have v := setAt j (-n) (by rw [eq];exact ha)
    rw [eq,zpow_neg] at v
    rw [yx,v,inv_mul_cancel_right]
  rw [keep yx,keep ax,h _ (mem_erase.mpr ⟨ax,ha⟩) j n (mem_erase.mpr ⟨yx,hn⟩)]

theorem Thin.label (thin : Thin s) (t : Bool → D) (X : Finset G) :
    ∃ f, LineLabel s t X f := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|hx
    · exact ⟨fun _ => 1,by simp [LineLabel]⟩
    obtain ⟨x,hx,i,sep⟩ := thin X hx
    obtain ⟨f,h⟩ := ih _ (erase_ssubset hx)
    exact h.extend thin i sep

theorem Thin.free (thin : Thin s) : Function.Injective (FreeGroup.lift s) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  obtain ⟨X,test⟩ := label_word (fun _ => 1) s w 1
  let Y := X ∪ (X*{s false,s true})
  obtain ⟨f,h⟩ := thin.label FreeGroup.of Y
  have l : Label (fun _ => 1) s FreeGroup.of X f := by
    intro a ha i
    have mem : s i ∈ ({s false,s true} : Finset G) := by cases i <;> simp
    have inY : a*s i ∈ Y := mem_union_right _ (mul_mem_mul ha mem)
    simpa using h _ (mem_union_left _ ha) i 1 (by simpa)
  have v := test _ l
  have eq : ratios (fun _ => 1) s = s := by funext i; simp [ratios]
  rw [eq,hw,mul_one] at v
  exact mul_left_cancel (v.symm.trans (mul_one _).symm)

#print axioms Thin.infinite
#print axioms LineLabel.value
#print axioms LineLabel.extend
#print axioms Thin.label
#print axioms Thin.free

end Kourovka.«20.12»

/-!
## Free increments along right progressions

Each point not already on a long progression can use either system
of left shifts. The corresponding right exponent has absolute value
at least two and can depend on the point.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X P C : Finset G} {s z p x a u : G}

def StepAt (s z p : G) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ (s*p = p*z^m ∨ s*p = p*(z^m)⁻¹)

theorem Interior.left (h : Interior P z p) (hx : x ∈ X) : Interior (X*P) z (x*p) := by
  unfold Interior
  rw [mul_assoc,mul_assoc]
  exact ⟨mul_mem_mul hx h.1,mul_mem_mul hx h.2⟩

theorem Along.left (h : Along P z p) (hx : x ∈ X) : Along (X*P) z (x*p) := by
  rcases h with mid|⟨n,hn,yes⟩
  · exact .inl (mid.left hx)
  · refine .inr ⟨n,hn,?_⟩
    rw [mul_assoc,mul_assoc]
    exact yes.imp (mul_mem_mul hx) (mul_mem_mul hx)

omit [DecidableEq G] in
theorem reverse_increment (h : s*p = p*a) : s⁻¹*p = p*a⁻¹ := by
  rw [show s = p*a*p⁻¹ by rw [← h,mul_inv_cancel_right]]
  group

omit [DecidableEq G] in
theorem power_increment (h : s*p = p*a) (n : ℕ) : s^n*p = p*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,h,← mul_assoc,ih,mul_assoc,pow_succ]

omit [DecidableEq G] in
theorem StepAt.inv (h : StepAt s z p) : StepAt s⁻¹ z p := by
  obtain ⟨m,hm,eq|eq⟩ := h
  · exact ⟨m,hm,.inr (reverse_increment eq)⟩
  · exact ⟨m,hm,.inl (by simpa using reverse_increment eq)⟩

theorem StepAt.forward (h : StepAt s z p) (hp : p ∈ P) {n : ℕ}
    (hn : 1 ≤ n) (hx : x*s^n ∈ X) : Along (X*P) z (x*p) := by
  obtain ⟨m,hm,eq⟩ := h
  refine .inr ⟨m*n,le_trans hm (Nat.le_mul_of_pos_right _ hn),?_⟩
  have hit := mul_mem_mul hx hp
  rcases eq with e|e
  · rw [mul_assoc,power_increment e,← pow_mul,← mul_assoc] at hit
    exact .inl hit
  · rw [mul_assoc,power_increment e,inv_pow,← pow_mul,← mul_assoc] at hit
    exact .inr hit

theorem StepAt.along (h : StepAt s z p) (hp : p ∈ P) {n : ℤ}
    (hn : n ≠ 0) (hx : x*s^n ∈ X) : Along (X*P) z (x*p) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hx
    exact h.forward hp (Nat.one_le_iff_ne_zero.mpr (fun e => hn (by rw [e];rfl))) hx
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow] at hx
    exact h.inv.forward hp (by omega) hx

#print axioms Interior.left
#print axioms Along.left
#print axioms reverse_increment
#print axioms power_increment
#print axioms StepAt.inv
#print axioms StepAt.forward
#print axioms StepAt.along

/-- Left padding retains the interior property of every active prefix. -/
theorem short_translate (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty)
    (inside : ∀ p ∈ P, ∀ c ∈ C, UniqueMul P C p c → Interior P z p)
    (hx : X.Nonempty) :
    ∃ x ∈ X, ∃ p ∈ P, ¬ Along (X*P) z (x*p) := by
  have hit : ∀ g ∈ X*P, ∀ c ∈ C, UniqueMul (X*P) C g c → Interior (X*P) z g := by
    intro a ha c h u
    obtain ⟨x,hx',b,hb,rfl⟩ := mem_mul.mp ha
    exact (inside _ hb _ h (drop_multiplier hx' u)).left hx'
  obtain ⟨g,hg,out⟩ := short_line h2 hz (hx.mul hp) hc hit
  obtain ⟨x,hx',p,hp',rfl⟩ := mem_mul.mp hg
  exact ⟨x,hx',p,hp',out⟩

theorem thin_increments (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty)
    (inside : ∀ p ∈ P, ∀ c ∈ C, UniqueMul P C p c → Interior P z p)
    {f : Bool → G} (cover : ∀ p ∈ P, Along P z p ∨ ∃ i, StepAt (f i) z p) :
    Thin f := by
  intro X hx
  obtain ⟨x,hx',p,hp',out⟩ := short_translate h2 hz hp hc inside hx
  rcases cover _ hp' with h|⟨i,step⟩
  · exact (out (h.left hx')).elim
  · refine ⟨x,hx',i,?_⟩
    intro n hn
    by_contra ne
    exact out (step.along hp' ne hn)

theorem free_increments (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty)
    (inside : ∀ p ∈ P, ∀ c ∈ C, UniqueMul P C p c → Interior P z p)
    {f : Bool → G} (cover : ∀ p ∈ P, Along P z p ∨ ∃ i, StepAt (f i) z p) :
    Function.Injective (FreeGroup.lift f) :=
  (thin_increments h2 hz hp hc inside cover).free

/-- In particular, one system of shifts can never suffice. -/
theorem no_single_increment (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty)
    (inside : ∀ p ∈ P, ∀ c ∈ C, UniqueMul P C p c → Interior P z p)
    (s : G) : ∃ p ∈ P, ¬ Along P z p ∧ ¬ StepAt s z p := by
  by_contra! no
  have cover (p : G) (h : p ∈ P) : Along P z p ∨ ∃ _ : Bool, StepAt s z p := by
    by_cases yes : Along P z p
    · exact .inl yes
    · exact .inr ⟨false,no p h yes⟩
  have inj := free_increments h2 hz hp hc inside (f := fun _ => s) cover
  have e : FreeGroup.of false = FreeGroup.of true := inj (by simp)
  exact Bool.false_ne_true (FreeGroup.of_injective e)

#print axioms short_translate
#print axioms thin_increments
#print axioms free_increments
#print axioms no_single_increment

end Kourovka.«20.12»

/-!
## Two simultaneous output gaps at an endpoint of a long progression
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {c d : G} {T : Finset G}

theorem prefix_of_grouped (h : UniqueMul D (T*C) d (b*c)) (hc : c ∈ C) :
    UniqueMul D T d b := by
  intro a i ha hi e
  obtain ⟨f,g⟩ := h ha (mul_mem_mul hi hc) (by rw [← mul_assoc,e,mul_assoc])
  exact ⟨f,mul_right_cancel g⟩

theorem Runs.letter (run : Runs P z D) (hz : z ≠ 1) (hd : d ∈ D)
    (hb : b ∈ ({1,z} : Finset G)) (hc : c ∈ C)
    (h : UniqueMul D (({1,z} : Finset G)*C) d (b*c)) : UniqueMul {1,z} C b c := by
  intro a i ha hi e
  have other : UniqueMul D {1,z} d a := prefix_of_grouped (by rw [e];exact h) hi
  have base := prefix_of_grouped h hc
  have same : a = b := by
    have one {r : G} (hr : r ∈ ({1,z} : Finset G)) (ok : UniqueMul D {1,z} d r) :
        (d*z ∈ D → r = 1) ∧ (d*z⁻¹ ∈ D → r = z) := by
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with f|f <;> subst r
      · exact ⟨fun _ => rfl,fun k => (hz (ok k (by simp : z ∈ ({1,z} : Finset G))
          (by rw [inv_mul_cancel_right,mul_one])).2).elim⟩
      exact ⟨fun k => (hz (ok k (by simp : (1:G) ∈ ({1,z} : Finset G)) (mul_one _)).2.symm).elim,
        fun _ => rfl⟩
    rcases run.adjacent _ hd with k|k
    · exact ((one ha other).1 k).trans ((one hb base).1 k).symm
    exact ((one ha other).2 k).trans ((one hb base).2 k).symm
  exact ⟨same,mul_left_cancel (by rwa [same] at e)⟩

theorem run_double_gap (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hs : p ≠ 1) (ht : t ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (h : ∀ p ∈ P, Along P z p) :
    ∃ a ∈ P, ∃ c ∈ C, UniqueMul P C a c ∧ ¬ Interior P z a ∧
      Gap (P*C) p (a*c) ∧ ¬ Interior (P*C) t (a*c) := by
  obtain ⟨D,cover,place⟩ := place_all (Subset.refl P) h
  obtain ⟨q,hq⟩ := hp
  obtain ⟨x,hx,_⟩ := (place q hq).hit
  have ne : ({1,z} : Finset G).Nonempty := by simp
  obtain ⟨d,hd,r,hr,u,left,right⟩ := directional_unique h2
    (show D.Nonempty from ⟨x,hx⟩) (ne.mul hc) hs ht
  obtain ⟨b,hb,c,cc,rfl⟩ := mem_mul.mp hr
  have un := cover.letter hz hd hb cc u
  obtain ⟨db,out⟩ := cover.boundary hz hd hb (prefix_of_grouped u cc)
  have sub : P*C ⊆ D*({1,z}*C) := by
    intro g hg
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hg
    obtain ⟨a,ha,i,hi,rfl⟩ := (place _ hv).hit
    rw [mul_assoc]
    exact mul_mem_mul ha (mul_mem_mul hi hw)
  rw [← mul_assoc d b c] at left right
  refine ⟨_,db,c,cc,?_,fun m => out ((place _ db).2 m),
    left.imp (fun k h => k (sub h)) (fun k h => k (sub h)),
    fun m => right.elim (fun no => no (sub m.1)) (fun no => no (sub m.2))⟩
  intro v w hv hw e
  obtain ⟨a,ha,i,hi,rfl⟩ := (place _ hv).hit
  rw [mul_assoc,mul_assoc] at e
  obtain ⟨f,g⟩ := u ha (mul_mem_mul hi hw) e
  obtain ⟨l,r⟩ := un hi hw g
  exact ⟨by rw [f,l],r⟩

theorem run_gaps (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (ht : t ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (h : ∀ p ∈ P, Along P z p) :
    ∃ p ∈ P, ∃ c ∈ C, UniqueMul P C p c ∧ ¬ Interior P z p ∧ Gap P t p := by
  obtain ⟨p,m,c,k,l,r,g,_⟩ := run_double_gap h2 hz ht hz hp hc h
  refine ⟨p,m,c,k,l,r,?_⟩
  exact g.imp (fun f j => f (by rw [← mul_assoc];exact mul_mem_mul j k))
    (fun f j => f (by rw [← mul_assoc];exact mul_mem_mul j k))

theorem step_copies (h : ∀ p ∈ P, StepAt t z p) :
    ∀ a ∈ ({1,t} : Finset G)*P, Along (({1,t} : Finset G)*P) z a := by
  intro a ha
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_mul.mp ha
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|e
  · exact (h p hp).forward (n := 1) hp le_rfl (by simp)
  rw [e]
  exact (h p hp).inv.forward (n := 1) hp le_rfl (by simp)

theorem corner_gaps (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hs : p ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (h : ∀ a ∈ P, StepAt t z a) (comm : Commute p t) :
    ∃ a ∈ P, ∃ c ∈ C, UniqueMul P C a c ∧ ¬ Interior P z a ∧ Gap P p a := by
  obtain ⟨g,hg,c,k,l,r,gap⟩ := run_gaps h2 hz hs
    ((show ({1,t} : Finset G).Nonempty by simp).mul hp) hc (step_copies h)
  obtain ⟨i,hi,a,m,rfl⟩ := mem_mul.mp hg
  have e : Commute p i := by
    rcases mem_insert.mp hi with f|f
    · rw [f];exact Commute.one_right _
    rwa [mem_singleton.mp f]
  refine ⟨a,m,c,k,drop_multiplier hi l,fun v => r (v.left hi),?_⟩
  rcases gap with n|n
  · exact .inl (fun w => n (by rw [← mul_assoc,e.eq,mul_assoc];exact mul_mem_mul hi w))
  exact .inr (fun w => n (by rw [← mul_assoc,e.inv_left.eq,mul_assoc];exact mul_mem_mul hi w))

#print axioms prefix_of_grouped
#print axioms Runs.letter
#print axioms run_double_gap
#print axioms run_gaps
#print axioms step_copies
#print axioms corner_gaps

end Kourovka.«20.12»

/-!
## Preserving a power up to inversion

For row avoidance with a required right gap, replace a forbidden
left direction by its square if that direction reverses the shift.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {S X P C : Finset G} {s t z a b c p x : G}

def Preserves (t a : G) : Prop := t*a = a*t ∨ t*a = a*t⁻¹

omit [DecidableEq G] in
theorem Preserves.mul (ha : Preserves t a) (hb : Preserves t b) : Preserves t (a*b) := by
  unfold Preserves
  rw [← mul_assoc t]
  rcases ha with l|l
  · rw [l,mul_assoc]
    rcases hb with r|r
    · left; rw [r,mul_assoc]
    · right; rw [r,mul_assoc]
  · rw [l,mul_assoc]
    rcases hb with r|r
    · right; rw [reverse_increment r,mul_assoc]
    · left; rw [reverse_increment r,inv_inv,mul_assoc]

omit [DecidableEq G] in
theorem Preserves.inv (ha : Preserves t a) : Preserves t a⁻¹ := by
  rcases ha with e|e
  · left
    apply mul_right_cancel (b := a)
    rw [mul_assoc,mul_assoc,inv_mul_cancel,mul_one,e,inv_mul_cancel_left]
  · right
    apply mul_right_cancel (b := a)
    rw [mul_assoc,mul_assoc,inv_mul_cancel,mul_one,reverse_increment e,inv_inv,inv_mul_cancel_left]

omit [DecidableEq G] in
theorem Preserves.square (ha : Preserves t a) : Commute (a*a) t := by
  show a*a*t = t*(a*a)
  rcases ha with e|e
  · rw [← mul_assoc t,e,mul_assoc a t a,e,mul_assoc]
  · rw [← mul_assoc t,e,mul_assoc a t⁻¹ a,reverse_increment e,inv_inv,mul_assoc]

omit [DecidableEq G] in
theorem Preserves.step (ha : Preserves t a) (h : StepAt t z p) : StepAt t z (a*p) := by
  rcases ha with e|e
  · obtain ⟨m,hm,eq⟩ := h
    refine ⟨m,hm,?_⟩
    rw [← mul_assoc t,e,mul_assoc,mul_assoc a p,mul_assoc a p]
    exact eq.imp (congrArg (a*·)) (congrArg (a*·))
  · obtain ⟨m,hm,eq⟩ := h.inv
    refine ⟨m,hm,?_⟩
    rw [← mul_assoc t,e,mul_assoc,mul_assoc a p,mul_assoc a p]
    exact eq.imp (congrArg (a*·)) (congrArg (a*·))

theorem preserves_pow (h : ∀ a ∈ S, Preserves t a) (k : ℕ) :
    ∀ a ∈ S^k, Preserves t a := by
  induction k with
  | zero =>
    intro a ha
    rw [pow_zero,Finset.mem_one] at ha
    subst a; exact .inl (by simp)
  | succ k ih =>
    intro a ha
    rw [pow_succ'] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp ha
    exact (h _ hb).mul (ih _ hc)

theorem nontrivial_square (h2 : HasUniqueNProd 2 G) (hs : s ≠ 1) : s*s ≠ 1 := by
  intro e
  obtain ⟨x,hx,out⟩ := shift_exit h2 hs (show ({1,s} : Finset G).Nonempty by simp)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> exact out (by simp [e])

#print axioms Preserves.mul
#print axioms Preserves.inv
#print axioms Preserves.square
#print axioms Preserves.step
#print axioms preserves_pow
#print axioms nontrivial_square

def EdgePair (z : G) (P C : Finset G) (p c : G) : Prop :=
  UniqueMul P C p c ∧ ¬ Interior P z p

theorem EdgePair.drop (hx : x ∈ X) (h : EdgePair z (X*P) C (x*p) c) :
    EdgePair z P C p c :=
  ⟨drop_multiplier hx h.1,fun e => h.2 (e.left hx)⟩

omit [DecidableEq G] in
theorem EdgePair.restrict (sub : P ⊆ X) (h : EdgePair z X C p c) :
    EdgePair z P C p c :=
  ⟨h.1.mono sub (Subset.refl _),fun e => h.2 ⟨sub e.1,sub e.2⟩⟩

theorem edge_stays (h1 : (1 : G) ∈ S)
    (stable : ∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c → ∀ x ∈ S, x*p ∈ P)
    (k : ℕ) (hp : p ∈ S^k * P) (hc : c ∈ C) (h : EdgePair z (S^k * P) C p c) :
    p ∈ P ∧ EdgePair z P C p c := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero,one_mul] at hp h
    exact ⟨hp,h⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hp h
    obtain ⟨a,ha,v,hv,rfl⟩ := mem_mul.mp hp
    obtain ⟨hw,g⟩ := ih hv (h.drop ha)
    refine ⟨stable _ hw _ hc g a ha,h.restrict ?_⟩
    intro r hr
    exact mem_mul.mpr ⟨1,h1,r,mem_mul.mpr ⟨1,keep_one h1 k,r,hr,one_mul _⟩,one_mul _⟩

theorem edge_gaps (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (h1 : (1 : G) ∈ S)
    (pr : ∀ a ∈ S, Preserves t a) (step : ∀ p ∈ P, StepAt t z p)
    (k : ℕ) (hs : s ≠ 1) (ps : Preserves t s) :
    ∃ p ∈ S^k * P, ∃ c ∈ C, EdgePair z (S^k * P) C p c ∧ Gap (S^k * P) (s*s) p := by
  have ne := (show (S^k).Nonempty from ⟨1,keep_one h1 k⟩).mul hp
  have st : ∀ p ∈ S^k * P, StepAt t z p := by
    intro y hy
    obtain ⟨a,ha,p,hp,rfl⟩ := mem_mul.mp hy
    exact (preserves_pow pr k a ha).step (step _ hp)
  obtain ⟨p,hp,c,hc,u,v,w⟩ := corner_gaps h2 hz (nontrivial_square h2 hs) ne hc st ps.square
  exact ⟨p,hp,c,hc,⟨u,v⟩,w⟩

#print axioms EdgePair.drop
#print axioms EdgePair.restrict
#print axioms edge_stays
#print axioms edge_gaps

end Kourovka.«20.12»

/-!
## Avoiding a row at a right boundary

Keep the right gap throughout the growth argument for row avoidance.
The gap here is a property of the prefix, independently of C.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {S P A B C : Finset G} {t z a p q i j : G}

/-- A boundary pair at the final depth and an allowed gap power for
each direction suffice for the entire escape argument. -/
theorem escape_with_gaps (h1 : (1 : G) ∈ S)
    (stable : ∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c → ∀ x ∈ S, x*p ∈ P)
    (last : ∃ p ∈ S^(#P)*P, ∃ c ∈ C, EdgePair z (S^(#P)*P) C p c)
    (gaps : ∀ s ∈ S, s ≠ 1 → ∃ m : ℕ, ∀ k : ℕ,
      ∃ p ∈ S^k*P, ∃ c ∈ C, EdgePair z (S^k*P) C p c ∧ Gap (S^k*P) (s^m) p) :
    ∃ p ∈ P, ∃ c ∈ C, EdgePair z P C p c ∧ ∀ x ∈ S, x ≠ 1 → x⁻¹*p ∉ P := by
  have noInv : ∀ x ∈ S, x ≠ 1 → ∀ k : ℕ, x⁻¹ ∉ S^k := by
    intro x hx ne k inv
    obtain ⟨m,atDepth⟩ := gaps x hx ne
    obtain ⟨v,hv,c,hc',u,gap⟩ := atDepth ((k+1)*m)
    have hv' := (edge_stays h1 stable _ hv hc' u).1
    have ff : x ∈ S^(k+1) := by
      rw [pow_succ']
      exact mem_mul.mpr ⟨x,hx,1,keep_one h1 k,mul_one _⟩
    have bb : x⁻¹ ∈ S^(k+1) := by
      rw [pow_succ']
      exact mem_mul.mpr ⟨1,h1,x⁻¹,inv,one_mul _⟩
    rw [pow_mul] at gap
    rcases gap with l|r
    · exact l (mul_mem_mul (pow_mem_pow ff) hv')
    · rw [← inv_pow] at r
      exact r (mul_mem_mul (pow_mem_pow bb) hv')
  by_contra hbad
  have step : ∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c →
      ∃ x ∈ S, x ≠ 1 ∧ x⁻¹*p ∈ P := by
    intro p hpp c hcc hu
    by_contra! hn
    exact hbad ⟨p,hpp,c,hcc,hu,hn⟩
  have grow : ∀ k : ℕ, ∀ p ∈ S^k * P, ∀ c ∈ C, EdgePair z (S^k * P) C p c →
      k < #(reach S P k p) := by
    intro k
    induction k with
    | zero =>
      intro p hpp c hcc hu
      have h := (edge_stays h1 stable _ hpp hcc hu).1
      exact card_pos.mpr ⟨p,mem_reach.mpr ⟨h,1,keep_one h1 _,one_mul _⟩⟩
    | succ k ih =>
      intro p hpp c hcc hu
      obtain ⟨h,he⟩ := edge_stays h1 stable _ hpp hcc hu
      obtain ⟨x,hx,hn,hv⟩ := step _ h _ hcc he
      have hv' : x⁻¹*p ∈ S^k * P := mem_mul.mpr ⟨1,keep_one h1 k,_,hv,one_mul _⟩
      rw [pow_succ',mul_assoc] at hu
      have hvu : EdgePair z (S^k * P) C (x⁻¹*p) c :=
        EdgePair.drop hx (by rwa [mul_inv_cancel_left])
      have hlt : reach S P k (x⁻¹*p) ⊂ reach S P (k+1) p := by
        refine ⟨reach_down hx,?_⟩
        intro sub
        have hm : p ∈ reach S P (k+1) p :=
          mem_reach.mpr ⟨h,1,keep_one h1 _,one_mul _⟩
        obtain ⟨_,y,hy,ey⟩ := mem_reach.mp (sub hm)
        exact noInv x hx hn k ((mul_right_cancel ey : y = x⁻¹) ▸ hy)
      have h0 := ih _ hv' _ hcc hvu
      have h1' := card_lt_card hlt
      omega
  obtain ⟨p,hpp,c,hcc,ep⟩ := last
  exact Nat.not_lt_of_ge (card_le_card (filter_subset _ _)) (grow #P p hpp c hcc ep)

theorem edge_escape (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (h1 : (1 : G) ∈ S)
    (pr : ∀ a ∈ S, Preserves t a) (st : ∀ p ∈ P, StepAt t z p)
    (stable : ∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c → ∀ x ∈ S, x*p ∈ P) :
    ∃ p ∈ P, ∃ c ∈ C, EdgePair z P C p c ∧ ∀ x ∈ S, x ≠ 1 → x⁻¹*p ∉ P := by
  apply escape_with_gaps h1 stable
  case gaps =>
    intro s hs ne
    exact ⟨2,fun k => by simpa only [pow_two] using edge_gaps h2 hz hp hc h1 pr st k ne (pr _ hs)⟩
  have power := (show (S^(#P)).Nonempty from ⟨1,keep_one h1 _⟩).mul hp
  have shifts : ∀ g ∈ S^(#P) * P, StepAt t z g := by
    intro g hg
    obtain ⟨a,ha,p,hp',rfl⟩ := mem_mul.mp hg
    exact (preserves_pow pr #P _ ha).step (st p hp')
  obtain ⟨g,hg,c,hcc,u,out⟩ := line_gap h2 hz
    ((show ({1,t} : Finset G).Nonempty by simp).mul power) hc (step_copies shifts)
  obtain ⟨x,hx,p,hpp,rfl⟩ := mem_mul.mp hg
  have ep : EdgePair z (S^(#P) * P) C p c := EdgePair.drop hx ⟨u,out⟩
  exact ⟨p,hpp,c,hcc,ep⟩

def RightEscape (S P C : Finset G) (z : G) : Prop :=
  (∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c → ∀ x ∈ S, x*p ∈ P) →
  ∃ p ∈ P, ∃ c ∈ C, EdgePair z P C p c ∧ ∀ x ∈ S, x ≠ 1 → x⁻¹*p ∉ P

theorem avoid_from_escape (bad : ¬ Triple A B C) (ha : a ∈ A)
    (esc : RightEscape (A.image fun b => b*a⁻¹) (A*B) C z) :
    ∃ p ∈ A*B, ∃ c ∈ C, EdgePair z (A*B) C p c ∧ a ∉ rowSet A B p := by
  by_contra no
  have center : ∀ p ∈ A*B, ∀ c ∈ C, EdgePair z (A*B) C p c → ∃ b ∈ B, a*b = p := by
    intro p hp c hc' u
    by_contra out
    exact no ⟨p,hp,c,hc',u,fun h => out (mem_rowSet.mp h).2⟩
  let S := A.image (fun b => b*a⁻¹)
  have stable : ∀ p ∈ A*B, ∀ c ∈ C, EdgePair z (A*B) C p c → ∀ x ∈ S, x*p ∈ A*B := by
    intro p hp c h u x hx
    obtain ⟨b,hb',rfl⟩ := center p hp c h u
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    rw [mul_assoc,inv_mul_cancel_left]
    exact mul_mem_mul hr hb'
  obtain ⟨p,hp,c,h,u,miss⟩ := esc stable
  obtain ⟨b,hb',rfl⟩ := center p hp c h u
  obtain ⟨r,hr,v,hv,ar,e⟩ := (multiple_left bad hp h u.1).other
  apply miss _ (mem_image.mpr ⟨r,hr,rfl⟩) (fun f => ar (mul_inv_eq_one.mp f).symm)
  rw [← e,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  exact mul_mem_mul ha hv

/-- The right gap may be imposed at the same time as avoidance of
any one row whose row shifts preserve the indicated power. -/
theorem boundary_avoid (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hz : z ≠ 1)
    (hb : B.Nonempty) (hc : C.Nonempty) (ha : a ∈ A)
    (pr : ∀ b ∈ A, Preserves t (b*a⁻¹)) (st : ∀ p ∈ A*B, StepAt t z p) :
    ∃ p ∈ A*B, ∃ c ∈ C, EdgePair z (A*B) C p c ∧ a ∉ rowSet A B p := by
  let S := A.image (fun b => b*a⁻¹)
  have id : (1 : G) ∈ S := mem_image.mpr ⟨a,ha,mul_inv_cancel _⟩
  have seq : ∀ s ∈ S, Preserves t s := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    exact pr _ hb
  exact avoid_from_escape bad ha (edge_escape h2 hz
    ((show A.Nonempty from ⟨a,ha⟩).mul hb) hc id seq st)

#print axioms escape_with_gaps
#print axioms edge_escape
#print axioms avoid_from_escape
#print axioms boundary_avoid

end Kourovka.«20.12»
