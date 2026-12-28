/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import column_bounds
public import outside72
public import cross_directions
public import marked_grids
public import internal

@[expose] public section

/-!
## Lifting endpoints on an ordered right coset
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

def LeftOrderable (J : Subgroup G) : Prop :=
  ∃ _ : LinearOrder J, ∀ a : J, StrictMono (a * ·)

structure CosetOrder (J : Subgroup G) (v : G) (f : G → D) : Prop where
  inj : ∀ p ∈ position J v, ∀ q ∈ position J v, f p = f q → p = q
  mono : ∀ a ∈ J, ∀ p ∈ position J v, ∀ q ∈ position J v,
    f p < f q → f (a*p) < f (a*q)

omit [DecidableEq G] in
theorem pos_mul (ha : a ∈ J) (hp : p ∈ position J v) : a*p ∈ position J v :=
  show (a*p)*v⁻¹ ∈ J from by rw [mul_assoc];exact J.mul_mem ha hp

noncomputable def cosetValue (J : Subgroup G) (v p : G) : J := by
  classical
  exact if h : p*v⁻¹ ∈ J then ⟨p*v⁻¹,h⟩ else 1

omit [DecidableEq G] in
theorem coset_value (hp : p ∈ position J v) : (cosetValue J v p : G) = p*v⁻¹ := by
  classical
  unfold cosetValue
  rw [dite_eq_left (show p*v⁻¹ ∈ J from hp)]

omit [DecidableEq G] in
theorem LeftOrderable.on_coset (o : LeftOrderable J) (v : G) :
    ∃ _ : LinearOrder J, CosetOrder J v (cosetValue J v) := by
  obtain ⟨ord,h⟩ := o
  refine ⟨ord,?_,?_⟩
  · intro p hp q hq e
    exact mul_right_cancel ((coset_value hp).symm.trans ((congrArg Subtype.val e).trans
      (coset_value hq)))
  intro a ha p hp q hq lt
  have eq (t : G) (ht : t ∈ position J v) :
      cosetValue J v (a*t) = (⟨a,ha⟩ : J) * cosetValue J v t := by
    apply Subtype.ext
    rw [coset_value (pos_mul ha ht),Subgroup.coe_mul,coset_value ht,mul_assoc]
  rw [eq _ hp,eq _ hq]
  exact h _ lt

omit [DecidableEq G] in
theorem CosetOrder.dual (o : CosetOrder J v f) :
    CosetOrder J v (fun t => OrderDual.toDual (f t)) :=
  ⟨o.inj,fun a ha p hp q hq l => o.mono a ha q hq p hp l⟩

omit [DecidableEq G] in
theorem CosetOrder.le (o : CosetOrder J v f) (ha : a ∈ J)
    (hp : p ∈ position J v) (hq : q ∈ position J v) (lt : f (a*p) ≤ f (a*q)) :
    f p ≤ f q :=
  le_of_not_gt (fun h => (o.mono a ha q hq p hp h).not_ge lt)

omit [DecidableEq G] in
theorem CosetOrder.lift_min (o : CosetOrder J v f) (na : A.Nonempty) (sub : ∀ a ∈ A, a ∈ J)
    (ht : t ∈ column J T v) (lo : ∀ z ∈ column J T v, f t ≤ f z) :
    ∃ a ∈ A, UniqueMul A T a t := by
  obtain ⟨a,ha,m⟩ := exists_min_image A (fun z => f (z*t)) na
  have it : t ∈ position J v := (mem_column.mp ht).2
  refine ⟨a,ha,?_⟩
  intro b z hb hz e
  have iz : z ∈ position J v := by
    rw [show z = b⁻¹*(a*t) by rw [← e,inv_mul_cancel_left]]
    exact pos_mul (J.inv_mem (sub _ hb)) (pos_mul (sub _ ha) it)
  have vm : f (b*z) ≤ f (b*t) := by rw [e];exact m b hb
  have g := o.inj z iz t it (le_antisymm (o.le (sub _ hb) iz it vm)
    (lo z (mem_column.mpr ⟨hz,iz⟩)))
  exact ⟨mul_right_cancel (show b*t = a*t by rwa [g] at e),g⟩

#print axioms pos_mul
#print axioms coset_value
#print axioms LeftOrderable.on_coset
#print axioms CosetOrder.dual
#print axioms CosetOrder.le
#print axioms CosetOrder.lift_min

end Kourovka.«20.12»

/-!
## Contacts at the two ends of a slice
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

noncomputable def pairedCrowd (x y : G) (C : Finset G) : Finset G :=
  Crowded {1,x,y} C 1 ∪ Crowded {1,x,y} C x

structure MinPoint (J : Subgroup G) (T : Finset G) (v : G) (f : G → D) (p : G) : Prop where
  mem : p ∈ column J T v
  first : ∀ q ∈ column J T v, f p ≤ f q

omit [DecidableEq G] in
theorem MinPoint.same (s : MinPoint J T v f p) (t : MinPoint J T v f q)
    (o : CosetOrder J v f) : p = q :=
  o.inj p (mem_column.mp s.mem).2 q (mem_column.mp t.mem).2
    (le_antisymm (s.first _ t.mem) (t.first _ s.mem))

theorem MinPoint.factor (h : MinPoint J (B*C) v f t) (o : CosetOrder J v f)
    (hi : i ∈ B) (hJ : i ∈ J) (hc : c ∈ C) (e : i*c = t) : MinPoint J C v f c := by
  have k : c ∈ position J v := by
    rw [show c = i⁻¹*t by rw [← e,inv_mul_cancel_left]]
    exact pos_mul (J.inv_mem hJ) (mem_column.mp h.mem).2
  refine ⟨mem_column.mpr ⟨hc,k⟩,?_⟩
  intro d hd
  have b : d ∈ position J v := (mem_column.mp hd).2
  apply o.le hJ k b
  rw [e]
  exact h.first _ (mem_column.mpr ⟨mul_mem_mul hi (column_subset hd),pos_mul hJ b⟩)

theorem MinPoint.outside (h : MinPoint J (B*C) v f t) (o : CosetOrder J v f)
    (hi : i ∈ B) (hj : j ∈ B) (hJ : i ∈ J) (hc : c ∈ C) (hd : d ∈ C)
    (e : i*c = t) (g : j*d = t) (ne : i ≠ j) : j ∉ J ∧ d ∉ column J C v := by
  have out : j ∉ J := by
    intro k
    have eq := (h.factor o hi hJ hc e).same (h.factor o hj k hd g) o
    rw [eq] at e
    exact ne (mul_right_cancel (e.trans g.symm))
  refine ⟨out,fun m => out ?_⟩
  have kd := (mem_column.mp m).2
  have ht := (mem_column.mp h.mem).2
  rw [← g,mul_assoc] at ht
  simpa only [mul_inv_cancel_right] using J.mul_mem ht (J.inv_mem kd)

theorem MinPoint.contact (h : MinPoint J ({1,x,y}*C) v f t) (o : CosetOrder J v f)
    (hx : x ∈ J) (rep : Multiple {1,x,y} C t) :
    y ∉ J ∧ (∃ c ∈ pairedCrowd x y C, MinPoint J C v f c) ∧
      ∃ d ∈ C \ column J C v, y*d = t := by
  have join {i j c d : G} (hi : i ∈ ({1,x,y} : Finset G)) (hj : j ∈ ({1,x,y} : Finset G))
      (hc : c ∈ C) (hd : d ∈ C) (ne : i ≠ j) (e : i*c = t) (g : j*d = t)
      (one : i = 1 ∨ i = x) :
      y ∉ J ∧ (∃ c ∈ pairedCrowd x y C, MinPoint J C v f c) ∧
        ∃ d ∈ C \ column J C v, y*d = t := by
    have k : i ∈ J := one.elim (fun u => u.symm ▸ J.one_mem) (fun u => u.symm ▸ hx)
    obtain ⟨out,miss⟩ := h.outside o hi hj k hc hd e g ne
    have eq : j = y := by
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with h|h|h
      · exact (out (h.symm ▸ J.one_mem)).elim
      · exact (out (h.symm ▸ hx)).elim
      exact h
    have bad : c ∈ Crowded {1,x,y} C i :=
      mem_crowded.mpr ⟨hc,fun u => ne (u hj hd (g.trans e.symm)).1.symm⟩
    refine ⟨eq ▸ out,⟨c,?_,h.factor o hi k hc e⟩,d,mem_sdiff.mpr ⟨hd,miss⟩,eq ▸ g⟩
    exact one.elim (fun z => mem_union_left _ (z ▸ bad)) (fun z => mem_union_right _ (z ▸ bad))
  obtain ⟨i,hi,c,hc,j,hj,d,hd,ne,e,g⟩ := rep
  by_cases h : i = 1 ∨ i = x
  · exact join hi hj hc hd ne e g h
  apply join hj hi hd hc ne.symm g e
  simp only [mem_insert,mem_singleton] at hi hj
  grind only

theorem CosetOrder.contact (o : CosetOrder J v f) (bad : ¬ Triple A {1,x,y} C)
    (na : A.Nonempty) (sub : ∀ z ∈ A, z ∈ J) (hx : x ∈ J) (hv : v ∈ C) :
    y ∉ J ∧ (∃ c ∈ pairedCrowd x y C, MinPoint J C v f c) ∧
    ∃ d ∈ C \ column J C v, MinPoint J ({1,x,y}*C) v f (y*d) := by
  let T : Finset G := {1,x,y} * C
  have vt : v ∈ T := by
    simpa using mul_mem_mul (by simp : (1 : G) ∈ ({1,x,y} : Finset G)) hv
  obtain ⟨t,ht,m⟩ := exists_min_image (column J T v) f ⟨v,column_center J vt⟩
  have h : MinPoint J T v f t := ⟨ht,m⟩
  obtain ⟨a,ha,u⟩ := o.lift_min na sub ht m
  obtain ⟨i,hi,c,hc,j,hj,d,hd,ne,e,g,_⟩ := two_columns bad ha (column_subset ht) u
  obtain ⟨out,hit,z,hz,eq⟩ := h.contact o hx ⟨i,hi,c,hc,j,hj,d,hd,ne,e,g⟩
  exact ⟨out,hit,z,hz,eq.symm ▸ h⟩

#print axioms MinPoint.same
#print axioms MinPoint.factor
#print axioms MinPoint.outside
#print axioms MinPoint.contact
#print axioms CosetOrder.contact

end Kourovka.«20.12»

/-!
## Two sources outside every ordered slice
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

structure SliceEnds (J : Subgroup G) (C U : Finset G) (v : G) : Prop where
  ends : ∃ a ∈ U ∩ column J C v, ∃ b ∈ U ∩ column J C v,
    a = b → ∀ c ∈ column J C v, c = a
  outside : ∃ a ∈ C \ column J C v, ∃ b ∈ C \ column J C v, a ≠ b

omit [DecidableEq G] in
theorem MinPoint.both (m : MinPoint J T v f p)
    (n : MinPoint J T v (fun t => OrderDual.toDual (f t)) q)
    (o : CosetOrder J v f) (eq : p = q) (z : G) (hz : z ∈ column J T v) : z = p := by
  subst q
  exact o.inj _ (mem_column.mp hz).2 _ (mem_column.mp m.mem).2
    (le_antisymm (n.first z hz) (m.first z hz))

theorem CosetOrder.ends (o : CosetOrder J v f) (bad : ¬ Triple A {1,x,y} C)
    (na : A.Nonempty) (sub : ∀ z ∈ A, z ∈ J) (hx : x ∈ J) (ne : x ≠ 1) (hv : v ∈ C) :
    y ∉ J ∧ SliceEnds J C (pairedCrowd x y C) v := by
  obtain ⟨out,⟨a,ha,e⟩,b,hb,l⟩ := o.contact bad na sub hx hv
  obtain ⟨_,⟨c,hc,g⟩,d,hd,r⟩ := o.dual.contact bad na sub hx hv
  refine ⟨out,⟨a,mem_inter.mpr ⟨ha,e.mem⟩,c,mem_inter.mpr ⟨hc,g.mem⟩,e.both g o⟩,
    b,hb,d,hd,?_⟩
  intro eq
  have fixed := l.both r o (congrArg (y*·) eq)
  have one := fixed (1*v) (mem_column.mpr
    ⟨mul_mem_mul (by simp) hv,by simp⟩)
  have two := fixed (x*v) (mem_column.mpr
    ⟨mul_mem_mul (by simp) hv,by simpa using hx⟩)
  exact ne (mul_right_cancel (two.trans one.symm))

theorem LeftOrderable.ends (o : LeftOrderable J) (bad : ¬ Triple A {1,x,y} C)
    (na : A.Nonempty) (sub : ∀ z ∈ A, z ∈ J) (hx : x ∈ J) (ne : x ≠ 1) (hv : v ∈ C) :
    y ∉ J ∧ SliceEnds J C (pairedCrowd x y C) v := by
  obtain ⟨ord,h⟩ := o.on_coset v
  exact h.ends bad na sub hx ne hv

variable {U : Finset G}

theorem SliceEnds.full (h : SliceEnds J C U v) (hv : v ∈ C) (free : v ∉ U) :
    2 ≤ #(U ∩ column J C v) := by
  obtain ⟨a,ha,b,hb,eq⟩ := h.ends
  have ne : a ≠ b := by
    intro e
    exact free ((eq e v (column_center J hv)).symm ▸ (mem_inter.mp ha).1)
  exact Finset.one_lt_card.mpr ⟨a,ha,b,hb,ne⟩

theorem slice_outside (hd : d ∈ C \ column J C v)
    (hc : c ∈ column J C d) : c ∉ column J C v := by
  intro h
  have g := (mem_column.mp hc).2
  have k : d ∈ column J C c :=
    mem_column.mpr ⟨(mem_sdiff.mp hd).1,by simpa only [mul_inv_rev,inv_inv] using J.inv_mem g⟩
  exact (mem_sdiff.mp hd).2 (column_link h k)

theorem SliceEnds.four (all : ∀ v ∈ C, SliceEnds J C U v)
    (hv : v ∈ C) (free : v ∉ U) : 4 ≤ #U := by
  have h := all v hv
  have two := h.full hv free
  have three : 2 ≤ #(U \ column J C v) := by
    by_contra! le
    have one := card_le_one.mp (show #(U \ column J C v) ≤ 1 by omega)
    have incl {d : G} (hd : d ∈ C \ column J C v) :
        U ∩ column J C d ⊆ U \ column J C v := by
      intro a ha
      obtain ⟨a1,a2⟩ := mem_inter.mp ha
      exact mem_sdiff.mpr ⟨a1,slice_outside hd a2⟩
    have forced {d : G} (hd : d ∈ C \ column J C v) : d ∈ U \ column J C v := by
      have dc := (mem_sdiff.mp hd).1
      obtain ⟨a,ha,b,hb,eq⟩ := (all d dc).ends
      have e := eq (one _ (incl hd ha) _ (incl hd hb)) d (column_center J dc)
      exact e.symm ▸ (incl hd ha)
    obtain ⟨a,ha,b,hb,ne⟩ := h.outside
    exact ne (one a (forced ha) b (forced hb))
  have k := card_sdiff_add_card_inter U (column J C v)
  omega

theorem ordered_four (o : LeftOrderable J) (bad : ¬ Triple A {1,x,y} C)
    (na : A.Nonempty) (sub : ∀ z ∈ A, z ∈ J) (hx : x ∈ J) (ne : x ≠ 1)
    (hv : v ∈ C) (free : v ∉ pairedCrowd x y C) : 4 ≤ #(pairedCrowd x y C) :=
  SliceEnds.four (fun _ h => (o.ends bad na sub hx ne h).2) hv free

#print axioms MinPoint.both
#print axioms CosetOrder.ends
#print axioms LeftOrderable.ends
#print axioms SliceEnds.full
#print axioms slice_outside
#print axioms SliceEnds.four
#print axioms ordered_four

end Kourovka.«20.12»

/-!
## Four other columns for any fixed active prefix
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

variable {S : Finset G}

def OrderedRows (A : Finset G) : Prop :=
  ∃ J : Subgroup G, LeftOrderable J ∧ ∀ a ∈ A, ∀ b ∈ A, a⁻¹*b ∈ J

theorem move_row_free (h : UniqueMul B C k c) (i : G) :
    UniqueMul (move 1 i B) (move i 1 C) (k*i⁻¹) (i*c) := by
  intro z t hz ht e
  obtain ⟨a,ha,rfl⟩ := mem_move.mp hz
  obtain ⟨b,hb,rfl⟩ := mem_move.mp ht
  simp only [one_mul,inv_one,mul_one,mul_assoc,inv_mul_cancel_left] at e
  obtain ⟨rfl,rfl⟩ := h ha hb e
  simp

theorem ordered_normal_bound (o : LeftOrderable J) (bad : ¬ Triple A {1,x,y} C)
    (na : A.Nonempty) (sub : ∀ z ∈ A, z ∈ J) (hx : x ∈ J) (ne : x ≠ 1)
    (ns : S.Nonempty) (ss : S ⊆ C)
    (free : ∀ c ∈ S, UniqueMul {1,x,y} C 1 c ∧ UniqueMul {1,x,y} C x c) :
    4 + #S ≤ #C := by
  have sep : Disjoint (pairedCrowd x y C) S := by
    apply disjoint_left.mpr
    intro c h m
    rcases mem_union.mp h with k|k
    · exact (mem_crowded.mp k).2 (free c m).1
    exact (mem_crowded.mp k).2 (free c m).2
  obtain ⟨c,hc⟩ := ns
  have lower := ordered_four o bad na sub hx ne (ss hc)
    (fun h => disjoint_left.mp sep h hc)
  have incl : pairedCrowd x y C ∪ S ⊆ C := by
    apply union_subset _ ss
    intro c h
    rcases mem_union.mp h with k|k <;> exact (mem_crowded.mp k).1
  have upper := card_le_card incl
  rw [card_union_of_disjoint sep] at upper
  omega

theorem OrderedRows.bound (o : OrderedRows A) (bad : ¬ Triple A B C)
    (cb : #B = 3) (hp : p ∈ A*B) (ns : S.Nonempty) (ss : S ⊆ C)
    (uniq : ∀ c ∈ S, UniqueMul (A*B) C p c) : 4 + #S ≤ #C := by
  obtain ⟨J,ord,sub⟩ := o
  obtain ⟨c,hc⟩ := ns
  obtain ⟨a,ha,i,hi,b,hb,j,hj,ne,e,g⟩ := multiple_left bad hp (ss hc) (uniq c hc)
  have diff : i ≠ j := by
    rintro rfl
    exact ne (mul_right_cancel (e.trans g.symm))
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb hi hj diff
  have letters : move 1 i B = {1,j*i⁻¹,k*i⁻¹} := by
    rw [name_three cb hi hj hk diff ki.symm kj.symm]
    simp [move]
  have left : ∀ z ∈ move a⁻¹ 1 A, z ∈ J := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_move.mp hz
    simpa using sub a ha t ht
  have mem : j*i⁻¹ ∈ J := by
    rw [show j*i⁻¹ = b⁻¹*a by
      calc
        _ = b⁻¹*(b*j)*i⁻¹ := by group
        _ = _ := by rw [g,← e];group]
    exact sub b hb a ha
  have nx : j*i⁻¹ ≠ 1 := fun h => diff (mul_inv_eq_one.mp h).symm
  have moved := move_bad bad a⁻¹ 1 i 1
  rw [letters] at moved
  have one : Uses A B p i := ⟨hi,a,ha,e⟩
  have two : Uses A B p j := ⟨hj,b,hb,g⟩
  rw [← move_card i 1 S,← move_card i 1 C]
  apply ordered_normal_bound ord moved ((show A.Nonempty from ⟨a,ha⟩).image _) left mem nx
    ((show S.Nonempty from ⟨c,hc⟩).image _) (image_subset_image ss)
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_move.mp ht
  have l := move_row_free (one.free_cell (uniq z hz)) i
  have r := move_row_free (two.free_cell (uniq z hz)) i
  rw [letters,mul_inv_cancel] at l
  rw [letters] at r
  simp only [inv_one,mul_one]
  exact ⟨l,r⟩

theorem OrderedRows.five (o : OrderedRows A) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (na : A.Nonempty) (cb : #B = 3) (nc : C.Nonempty) :
    5 ≤ #C := by
  have nb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,hp,c,hc,h⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (na.mul nb) nc
  have bound := o.bound bad cb hp (singleton_nonempty c)
    (singleton_subset_iff.mpr hc) (by simpa using h)
  simpa using bound

theorem OrderedRows.six (o : OrderedRows A) (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (nc : C.Nonempty) : 6 ≤ #C := by
  obtain ⟨p,q,g⟩ := marking_exists h2 bad ca cb nc
  have h := g.survives h2 bad ca cb nc
    (show (1 : Finset G).Nonempty from ⟨1,mem_singleton_self _⟩)
  rw [mul_one] at h
  obtain ⟨i,hi,j,hj,ne,l,r⟩ := h
  have bound := o.bound bad cb g.first.1 (show ({i,j} : Finset G).Nonempty by simp)
    (by simp [insert_subset_iff,singleton_subset_iff,hi,hj]) (by
      intro c hc
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact l
      exact r)
  simpa [ne] using bound

theorem OrderedRows.small (o : OrderedRows A) (h2 : HasUniqueNProd 2 G)
    (na : A.Nonempty) (cb : #B = 3) (nc : C.Nonempty) (cc : #C ≤ 4) :
    Triple A B C := by
  by_contra bad
  have := o.five h2 bad na cb nc
  omega

theorem OrderedRows.four_five (o : OrderedRows A) (h2 : HasUniqueNProd 2 G)
    (ca : #A = 4) (cb : #B = 3) (nc : C.Nonempty) (cc : #C ≤ 5) :
    Triple A B C := by
  by_contra bad
  have := o.six h2 bad ca cb nc
  omega

#print axioms move_row_free
#print axioms ordered_normal_bound
#print axioms OrderedRows.bound
#print axioms OrderedRows.five
#print axioms OrderedRows.six
#print axioms OrderedRows.small
#print axioms OrderedRows.four_five

end Kourovka.«20.12»

/-!
## Choosing the least middle letter in an ordered slice
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

omit [DecidableEq G] in
theorem coset_mul_value (hx : x ∈ J) (ht : t ∈ position J v) :
    cosetValue J v (x*t) = (⟨x,hx⟩ : J)*cosetValue J v t := by
  apply Subtype.ext
  rw [coset_value (pos_mul hx ht),Subgroup.coe_mul,coset_value ht,mul_assoc]

omit [DecidableEq G] in
theorem coset_order_of_mono [LinearOrder J] (m : ∀ a : J, StrictMono (a * ·)) (v : G) :
    CosetOrder J v (cosetValue J v) := by
  constructor
  · intro p hp q hq e
    exact mul_right_cancel ((coset_value hp).symm.trans ((congrArg Subtype.val e).trans
      (coset_value hq)))
  intro a ha p hp q hq lt
  rw [coset_mul_value ha hp,coset_mul_value ha hq]
  exact m _ lt

omit [DecidableEq G] in
theorem rank_one [LinearOrder J] (m : ∀ a : J, StrictMono (a * ·)) (hv : v ∈ C) :
    ∃ c ∈ column J C v, ∀ t ∈ column J C c, (1 : J) ≤ cosetValue J c t := by
  obtain ⟨c,hc,top⟩ := exists_max_image (column J C v) (fun g => (cosetValue J v g)⁻¹)
    ⟨v,column_center J hv⟩
  refine ⟨c,hc,?_⟩
  intro t ht
  have h := column_link hc ht
  have l := (m (cosetValue J v t)).monotone (top t h)
  have eq : cosetValue J v t * (cosetValue J v c)⁻¹ = cosetValue J c t := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_inv,coset_value (mem_column.mp h).2,
      coset_value (mem_column.mp hc).2,coset_value (mem_column.mp ht).2]
    group
  change cosetValue J v t * (cosetValue J v t)⁻¹ ≤ cosetValue J v t * (cosetValue J v c)⁻¹ at l
  rwa [mul_inv_cancel,eq] at l

omit [DecidableEq G] in
theorem coset_self (J : Subgroup G) (c : G) : cosetValue J c c = 1 := by
  apply Subtype.ext
  rw [coset_value (show c ∈ position J c from by simp [position]),mul_inv_cancel]
  rfl

theorem contact_factor (h : MinPoint J ({1,x,y}*C) v f t) (o : CosetOrder J v f)
    (hx : x ∈ J) (rep : Multiple {1,x,y} C t) :
    (∃ a ∈ column J C v, t = a ∨ t = x*a) ∧ ∃ d ∈ C \ column J C v, y*d = t := by
  have g := (h.contact o hx rep).2.2
  refine ⟨?_,g⟩
  obtain ⟨i,hi,a,ha,j,hj,b,hb,ne,e,l⟩ := rep
  have use {z c : G} (hz : z ∈ ({1,x,y} : Finset G)) (hc : c ∈ C) (eq : z*c = t)
      (p : z = 1 ∨ z = x) : ∃ a ∈ column J C v, t = a ∨ t = x*a := by
    have k : z ∈ J := p.elim (fun e => e.symm ▸ J.one_mem) (fun e => e.symm ▸ hx)
    refine ⟨c,(h.factor o hz k hc eq).mem,?_⟩
    rcases p with rfl|rfl
    · exact .inl (by simpa using eq.symm)
    exact .inr eq.symm
  by_cases first : i = 1 ∨ i = x
  · exact use hi ha e first
  apply use hj hb l
  simp only [mem_insert,mem_singleton] at hi hj
  grind only

theorem rank_contact [LinearOrder J] (m : ∀ a : J, StrictMono (a * ·))
    (bad : ¬ Triple A {1,x,y} C) (na : A.Nonempty) (sub : ∀ z ∈ A, z ∈ J)
    (hx : x ∈ J) (hv : v ∈ C) :
    ∃ c ∈ column J C v, ∃ d ∈ C,
      y*d = ((min 1 (⟨x,hx⟩ : J) : J) : G)*c := by
  obtain ⟨c,hc,lo⟩ := rank_one m hv
  have hcc := column_subset hc
  have it : c ∈ position J c := by simp [position]
  let T : Finset G := {1,x,y} * C
  have mem : c ∈ column J T c := column_center J (by
    simpa using mul_mem_mul (by simp : (1 : G) ∈ ({1,x,y} : Finset G)) hcc)
  have mem' : x*c ∈ column J T c :=
    mem_column.mpr ⟨mul_mem_mul (by simp) hcc,pos_mul hx it⟩
  have o := coset_order_of_mono m c
  obtain ⟨t,ht,h⟩ := exists_min_image (column J T c) (cosetValue J c) ⟨c,mem⟩
  have g : MinPoint J T c (cosetValue J c) t := ⟨ht,h⟩
  obtain ⟨a,ha,k⟩ := o.lift_min na sub ht h
  obtain ⟨i,hi,q,hq,j,hj,b,hb,ne,e,r,_⟩ := two_columns bad ha (column_subset ht) k
  obtain ⟨⟨s,hs,p⟩,d,hd,eq⟩ := contact_factor g o hx ⟨i,hi,q,hq,j,hj,b,hb,ne,e,r⟩
  have l := h c mem
  have l' := h (x*c) mem'
  rw [coset_self] at l
  rw [coset_mul_value hx it,coset_self,mul_one] at l'
  have lb := lo s hs
  have z : cosetValue J c t = min 1 (⟨x,hx⟩ : J) := by
    apply le_antisymm (le_min l l')
    rcases p with p|p
    · rw [p]
      exact le_trans (min_le_left _ _) lb
    rw [p,coset_mul_value hx (mem_column.mp hs).2]
    exact le_trans (min_le_right _ _) (by simpa using (m (⟨x,hx⟩ : J)).monotone lb)
  refine ⟨c,hc,d,(mem_sdiff.mp hd).1,?_⟩
  rw [eq,← z,coset_value (mem_column.mp ht).2,inv_mul_cancel_right]

theorem LeftOrderable.both_letters (o : LeftOrderable J)
    (bad : ¬ Triple A {1,x,y} C) (na : A.Nonempty) (sub : ∀ z ∈ A, z ∈ J)
    (hx : x ∈ J) (hv : v ∈ C) :
    (∃ c ∈ column J C v, ∃ d ∈ C, y*d = c) ∧
    (∃ c ∈ column J C v, ∃ d ∈ C, y*d = x*c) := by
  obtain ⟨ord,m⟩ := o
  have l := rank_contact m bad na sub hx hv
  have r : ∃ c ∈ column J C v, ∃ d ∈ C, y*d = ((max 1 (⟨x,hx⟩ : J) : J) : G)*c := by
    let flip : LinearOrder J := inferInstanceAs (LinearOrder (OrderDual J))
    have dual : ∀ a : J, @StrictMono J J flip.toPreorder flip.toPreorder (a * ·) :=
      fun a _ _ h => m a h
    exact @rank_contact G _ _ A C J x y v flip dual bad na sub hx hv
  obtain ⟨a,ha,b,hb,e⟩ := l
  obtain ⟨c,hc,d,hd,g⟩ := r
  have p : y*d = ((max 1 (⟨x,hx⟩ : J) : J) : G)*c := g
  rcases le_total (1 : J) (⟨x,hx⟩ : J) with k|k
  · rw [min_eq_left k,Subgroup.coe_one,one_mul] at e
    rw [max_eq_right k] at p
    exact ⟨⟨a,ha,b,hb,e⟩,c,hc,d,hd,p⟩
  rw [min_eq_right k] at e
  rw [max_eq_left k,Subgroup.coe_one,one_mul] at p
  exact ⟨⟨c,hc,d,hd,p⟩,a,ha,b,hb,e⟩

#print axioms coset_mul_value
#print axioms coset_order_of_mono
#print axioms rank_one
#print axioms coset_self
#print axioms contact_factor
#print axioms rank_contact
#print axioms LeftOrderable.both_letters

end Kourovka.«20.12»

/-!
## A collision between distinct cosets of middle letters
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

theorem MinPoint.apart (h : MinPoint J (B*C) v f t) (o : CosetOrder J v f)
    (hi : i ∈ B) (hj : j ∈ B) (hc : c ∈ C) (hd : d ∈ C) (ne : i ≠ j)
    (e : i*c = t) (g : j*d = t) : j*i⁻¹ ∉ J := by
  intro k
  have ht : t ∈ position J v := (mem_column.mp h.mem).2
  have l : j*c = (j*i⁻¹)*t := by rw [← e];group
  have r : i*d = (j*i⁻¹)⁻¹*t := by rw [← g];group
  have m : j*c ∈ position J v := by rw [l];exact pos_mul k ht
  have n : i*d ∈ position J v := by rw [r];exact pos_mul (J.inv_mem k) ht
  have one := h.first (j*c) (mem_column.mpr ⟨mul_mem_mul hj hc,m⟩)
  have two := h.first (i*d) (mem_column.mpr ⟨mul_mem_mul hi hd,n⟩)
  have back : f (j*c) ≤ f t := by
    apply o.le (J.inv_mem k) m ht
    rw [l,inv_mul_cancel_left,← r]
    exact two
  have eq := o.inj t ht _ m (le_antisymm one back)
  exact ne (mul_right_cancel (e.trans eq))

def RowRatios (J : Subgroup G) (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a⁻¹*b ∈ J

theorem LeftOrderable.apart (o : LeftOrderable J) (bad : ¬ Triple A B C)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty) (sub : RowRatios J A) :
    ∃ i ∈ B, ∃ j ∈ B, ∃ c ∈ C, ∃ d ∈ C, i*c = j*d ∧ j*i⁻¹ ∉ J := by
  obtain ⟨a,ha⟩ := na
  let P := move a⁻¹ 1 A
  have diff : ∀ z ∈ P, z ∈ J := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_move.mp hz
    simpa using sub a ha b hb
  have bad' : ¬ Triple P B C := by
    have g := move_bad bad a⁻¹ 1 1 1
    rw [show move 1 1 B = B by simp [move],show move 1 1 C = C by simp [move]] at g
    exact g
  obtain ⟨v,hv⟩ := nb.mul nc
  obtain ⟨ord,r⟩ := o.on_coset v
  obtain ⟨t,ht,h⟩ := exists_min_image (column J (B*C) v) (cosetValue J v) ⟨v,column_center J hv⟩
  have minPt : MinPoint J (B*C) v (cosetValue J v) t := ⟨ht,h⟩
  obtain ⟨z,hz,u⟩ := r.lift_min (A := P) ((show A.Nonempty from ⟨a,ha⟩).image _) diff ht h
  obtain ⟨i,hi,c,hc,j,hj,d,hd,ne,e,g,_⟩ := two_columns bad' hz (column_subset ht) u
  exact ⟨i,hi,j,hj,c,hc,d,hd,e.trans g.symm,minPt.apart r hi hj hc hd ne e g⟩

theorem LeftOrderable.apart_rev (o : LeftOrderable J) (bad : ¬ Triple A B C)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty) (sub : RowRatios J C⁻¹) :
    ∃ i ∈ B, ∃ j ∈ B, ∃ a ∈ A, ∃ b ∈ A, a*i = b*j ∧ j⁻¹*i ∉ J := by
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun t => bad (reverse_triple t)
  obtain ⟨r,hr,s,hs,p,hp,q,hq,eq,out⟩ := o.apart rev nc.inv nb.inv na.inv sub
  obtain ⟨i,hi,rfl⟩ := mem_inv.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_inv.mp hs
  obtain ⟨a,ha,rfl⟩ := mem_inv.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hq
  rw [inv_inv] at out
  exact ⟨i,hi,j,hj,a,ha,b,hb,by simpa using congrArg Inv.inv eq,out⟩

#print axioms MinPoint.apart
#print axioms LeftOrderable.apart
#print axioms LeftOrderable.apart_rev

end Kourovka.«20.12»

/-!
## Three middle letters and separately orderable outer factors
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

variable {K : Subgroup G}

theorem LeftOrderable.cross_both (o : LeftOrderable J) (bad : ¬ Triple A B C)
    (na : A.Nonempty) (nc : C.Nonempty) (sub : RowRatios J A)
    (hk : j*i⁻¹ ∈ J) (letters : B = {i,j,k}) :
    (∃ c ∈ C, ∃ d ∈ C, k*d = i*c) ∧ (∃ c ∈ C, ∃ d ∈ C, k*d = j*c) := by
  obtain ⟨a,ha⟩ := na
  let P := move a⁻¹ 1 A
  let T := move i 1 C
  have letters' : move 1 i B = {1,j*i⁻¹,k*i⁻¹} := by
    simp [letters,move]
  have diff : ∀ z ∈ P, z ∈ J := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_move.mp hz
    simpa using sub a ha b hb
  have g := move_bad bad a⁻¹ 1 i 1
  rw [letters'] at g
  obtain ⟨v,hv⟩ : T.Nonempty := nc.image _
  obtain ⟨⟨s,hs,b,hb,e⟩,t,ht,q,hq,l⟩ := o.both_letters g
    ((show A.Nonempty from ⟨a,ha⟩).image _) diff hk hv
  obtain ⟨c,hc,rfl⟩ := mem_move.mp (column_subset hs)
  obtain ⟨d,hd,rfl⟩ := mem_move.mp hb
  obtain ⟨r,hr,rfl⟩ := mem_move.mp (column_subset ht)
  obtain ⟨p,hp,rfl⟩ := mem_move.mp hq
  simp only [inv_one,mul_one,mul_assoc,inv_mul_cancel_left] at e l
  exact ⟨⟨c,hc,d,hd,e⟩,r,hr,p,hp,l⟩

theorem LeftOrderable.middle_in_last (o : LeftOrderable J) (bad : ¬ Triple A B C)
    (na : A.Nonempty) (cb : #B = 3) (nc : C.Nonempty)
    (first : RowRatios J A) (last : RowRatios K C⁻¹)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) (h : j*i⁻¹ ∈ J) : RowRatios K B := by
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb hi hj ij
  have letters := name_three cb hi hj hk ij ki.symm kj.symm
  obtain ⟨⟨c,hc,d,hd,e⟩,r,hr,p,hp,g⟩ := o.cross_both bad na nc first h letters
  have mem {t a b : G} (ha : a ∈ C) (hb : b ∈ C) (f : k*b = t*a) : k⁻¹*t ∈ K := by
    have z := last b⁻¹ (inv_mem_inv hb) a⁻¹ (inv_mem_inv ha)
    rw [inv_inv] at z
    rw [show k⁻¹*t = b*a⁻¹ by
      calc
        _ = k⁻¹*(t*a)*a⁻¹ := by group
        _ = _ := by rw [← f]; group]
    exact z
  have cover (t : G) (ht : t ∈ B) : k⁻¹*t ∈ K := by
    simp only [letters,mem_insert,mem_singleton] at ht
    rcases ht with u|u|u <;> subst t
    · exact mem hc hd e
    · exact mem hr hp g
    simp
  intro a ha b hb
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
    K.mul_mem (K.inv_mem (cover a ha)) (cover b hb)

/-- No assumption about unique products in the ambient group. -/
theorem ordered_middle_three (first : OrderedRows A) (last : OrderedRows C⁻¹)
    (na : A.Nonempty) (cb : #B = 3) (nc : C.Nonempty) : Triple A B C := by
  by_contra bad
  obtain ⟨J,o,sa⟩ := first
  obtain ⟨K,r,sc⟩ := last
  obtain ⟨i,hi,j,hj,a,ha,b,hb,e,out⟩ :=
    r.apart_rev bad na (card_pos.mp (by omega)) nc sc
  have ij : i ≠ j := by rintro rfl;exact out (by simp)
  have ratio : j*i⁻¹ ∈ J := by
    rw [show j*i⁻¹ = b⁻¹*a by
      calc
        _ = b⁻¹*(b*j)*i⁻¹ := by group
        _ = _ := by rw [← e];group]
    exact sa _ hb _ ha
  exact out (o.middle_in_last bad na cb nc sa sc hi hj ij ratio j hj i hi)

#print axioms LeftOrderable.cross_both
#print axioms LeftOrderable.middle_in_last
#print axioms ordered_middle_three

end Kourovka.«20.12»

/-!
## Consequences for binary and ternary middle factors
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [LinearOrder D]
variable {A B C T : Finset G} {J : Subgroup G}
variable {x y p q t u v a b c d i j k : G} {f : G → D}

theorem LeftOrderable.letter_closure {K : Subgroup G} (o : LeftOrderable J)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (na : A.Nonempty)
    (cb : #B = 3) (nc : C.Nonempty) (sub : RowRatios J A) (last : RowRatios K C⁻¹) :
    RowRatios K B := by
  obtain ⟨p,hp,c,hc,f⟩ := (two_iff.mp h2).uniqueMul_of_nonempty
    (na.mul (card_pos.mp (by omega : 0 < #B))) nc
  obtain ⟨a,ha,i,hi,b,hb,j,hj,ne,e,g⟩ := multiple_left bad hp hc f
  have ij : i ≠ j := by rintro rfl;exact ne (mul_right_cancel (e.trans g.symm))
  apply o.middle_in_last bad na cb nc sub last hi hj ij
  rw [show j*i⁻¹ = b⁻¹*a by
    calc
      _ = b⁻¹*(b*j)*i⁻¹ := by group
      _ = _ := by rw [g,← e];group]
  exact sub b hb a ha

theorem OrderedRows.binary (o : OrderedRows A) (h2 : HasUniqueNProd 2 G)
    (na : A.Nonempty) (nb : B.Nonempty) (cb : #B ≤ 2) (nc : C.Nonempty) :
    Triple A B C := by
  by_contra bad
  obtain ⟨J,ord,sub⟩ := o
  obtain ⟨p,hp,c,hc,one⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (na.mul nb) nc
  obtain ⟨a,ha,i,hi,b,hb,j,hj,ne,e,g⟩ := multiple_left bad hp hc one
  have ij : i ≠ j := by rintro rfl;exact ne (mul_right_cancel (e.trans g.symm))
  have mem : j*i⁻¹ ∈ J := by
    rw [show j*i⁻¹ = b⁻¹*a by
      calc
        _ = b⁻¹*(b*j)*i⁻¹ := by group
        _ = _ := by rw [g,← e];group]
    exact sub _ hb _ ha
  obtain ⟨r,hr,s,hs,_,_,_,_,_,out⟩ := ord.apart bad na nb nc sub
  apply out
  rcases at_most_pair cb hi hj ij hr with h|h <;>
    rcases at_most_pair cb hi hj ij hs with k|k <;> rw [h,k]
  · simp
  · exact mem
  · simpa using J.inv_mem mem
  simp

theorem OrderedRows.last_small (o : OrderedRows C⁻¹) (h2 : HasUniqueNProd 2 G)
    (na : A.Nonempty) (ca : #A ≤ 4) (cb : #B = 3) (nc : C.Nonempty) :
    Triple A B C :=
  reverse_triple (o.small h2 nc.inv (by rwa [card_inv]) na.inv (by rwa [card_inv]))

theorem unordered_435 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    ¬ OrderedRows A ∧ ¬ OrderedRows C⁻¹ := by
  have nc : C.Nonempty := card_pos.mp (by omega)
  exact ⟨fun o => bad (o.four_five h2 ca cb nc cc.le),
    fun o => bad (o.last_small h2 (card_pos.mp (by omega)) ca.le cb nc)⟩

omit [DecidableEq G] in
theorem OrderedRows.of_subset (o : LeftOrderable J) (sub : ∀ a ∈ A, a ∈ J) :
    OrderedRows A :=
  ⟨J,o,fun _ ha _ hb => J.mul_mem (J.inv_mem (sub _ ha)) (sub _ hb)⟩

theorem MarkedWords.unordered (g : MarkedWords x y k i j u v c)
    (h2 : HasUniqueNProd 2 G) (hk : k ∈ J) (hx : x ∈ J) (hu : u ∈ J) : ¬ LeftOrderable J := by
  intro o
  apply (unordered_435 h2 g.bad g.rows g.middle g.cols).1
  exact OrderedRows.of_subset o (by simp [J.inv_mem hx,hu,J.mul_mem hu (J.inv_mem hk)])

theorem ordered_two_generator_435 (h2 : HasUniqueNProd 2 G)
    (orders : ∀ x y : G, LeftOrderable (middleGroup x y))
    (V : Fin 3 → Finset G) (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g :=
  reduce_internal_435 h2
    (fun x y _ _ _ g m => m.unordered h2 (middle_x x y) (middle_x x y) g.row (orders x y))
    (fun x y _ _ _ g m => m.unordered h2 (middle_x x y) (middle_x x y) g.row (orders x y))
    (fun x y _ _ _ g m => m.unordered h2 (middle_y x y) (middle_x x y) g.row (orders x y))
    V cb ends

#print axioms LeftOrderable.letter_closure
#print axioms OrderedRows.binary
#print axioms OrderedRows.last_small
#print axioms unordered_435
#print axioms OrderedRows.of_subset
#print axioms MarkedWords.unordered
#print axioms ordered_two_generator_435

end Kourovka.«20.12»
