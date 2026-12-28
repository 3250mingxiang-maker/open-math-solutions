/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import quotient_maps

@[expose] public section

/-!
## Columns common to two different prefixes

If every such column supplies a suitable direction in a commuting
family, grouping the first two factors works for every left padding.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X E P T : Finset G} {i j p q g c : G}

def Shared (P C : Finset G) (c : G) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ CommonLast P C p q c

def bearing (i j c : G) := c⁻¹*i⁻¹*j*c

omit [DecidableEq G] in
theorem bearing_ne (c : G) (ij : i ≠ j) : bearing i j c ≠ 1 := by
  intro e
  have h : i*c*bearing i j c = j*c := by unfold bearing; group
  rw [e,mul_one] at h
  exact ij (mul_right_cancel h)

theorem incident_neighbor (hc : c ∈ C)
    (hi : i ∈ incident A B (source X (A*B) g)) (hj : j ∈ B) :
    g*c*bearing i j c ∈ X*(A*B)*C := by
  obtain ⟨_,a,ha,hit⟩ := mem_filter.mp hi
  apply source_pair hit
  rw [show a*i*c*bearing i j c = a*j*c by unfold bearing; group]
  exact mul_mem_mul (mul_mem_mul ha hj) hc

/-- A unique pair with a unique source is a unique triple. -/
theorem triple_at_source (hg : g ∈ X*P) (hc : c ∈ C) (u : UniqueMul (X*P) C g c)
    (ct : #(source X P g) ≤ 1) : Triple X P C := by
  obtain ⟨x,hx,p,hp,rfl⟩ := mem_mul.mp hg
  have h : p ∈ source X P (x*p) := mem_source.mpr ⟨hp,by rwa [mul_inv_cancel_right]⟩
  refine ⟨x,hx,p,hp,c,hc,?_⟩
  intro y hy q hq d hd e
  obtain ⟨eq,rfl⟩ := u (mul_mem_mul hy hq) hd e
  have k : q ∈ source X P (x*p) := mem_source.mpr ⟨hq,by rwa [← eq,mul_inv_cancel_right]⟩
  have qp := card_le_one.mp ct q k p h
  rw [qp] at eq
  exact ⟨mul_right_cancel eq,qp,rfl⟩

/-- The two middle letters may come from different sources. -/
theorem triple_of_bearings (h2 : HasUniqueNProd 2 G) (ha : A.Nonempty)
    (hb : B.Nonempty) (hc : C.Nonempty) (hx : X.Nonempty) (ht : CommutingSet T)
    (meet : ∀ p ∈ A*B, ∀ q ∈ A*B, p ≠ q → ∀ c, CommonLast (A*B) C p q c →
      ∃ i ∈ incident A B {p,q}, ∃ j ∈ incident A B {p,q}, i ≠ j ∧ bearing i j c ∈ T) :
    Triple X (A*B) C := by
  obtain ⟨g,hg,c,hc',u,_,gap⟩ := commuting_gaps h2 (hx.mul (ha.mul hb)) hc
    (show CommutingSet (∅ : Finset G) by simp [CommutingSet]) ht
  apply triple_at_source hg hc' u
  apply card_le_one.mpr
  intro p hp q hq
  by_contra ne
  obtain ⟨i,hi,j,hj,ij,inT⟩ := meet p (mem_source.mp hp).1 q (mem_source.mp hq).1 ne c
    ⟨hc',source_unique u hp,source_unique u hq⟩
  have inc : incident A B {p,q} ⊆ incident A B (source X (A*B) g) := by
    intro z hz
    obtain ⟨hb',a,ha',h⟩ := mem_filter.mp hz
    have sub : ({p,q} : Finset G) ⊆ source X (A*B) g := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hp,hq⟩
    exact mem_filter.mpr ⟨hb',a,ha',sub h⟩
  rcases gap _ inT (bearing_ne c ij) with h|h
  · exact h (incident_neighbor hc' (inc hi) (mem_filter.mp hj).1)
  · rw [show (bearing i j c)⁻¹ = bearing j i c by unfold bearing; group] at h
    exact h (incident_neighbor hc' (inc hj) (mem_filter.mp hi).1)

#print axioms bearing_ne
#print axioms incident_neighbor
#print axioms triple_at_source
#print axioms triple_of_bearings

/-- Any two pairs of repeated prefixes have at least one prefix in common. -/
theorem Marking.no_four (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    {r s u v : G} (hr : Multiple A B r) (hs : Multiple A B s) (rs : r ≠ s)
    (hu : Multiple A B u) (hv : Multiple A B v) (uv : u ≠ v) :
    r = u ∨ r = v ∨ s = u ∨ s = v := by
  have list : ∃ t, ∀ a, Multiple A B a → a = p ∨ a = q ∨ a = t := by
    by_cases extra : ∃ t, Multiple A B t ∧ t ≠ p ∧ t ≠ q
    · obtain ⟨t,ht,tp,tq⟩ := extra
      refine ⟨t,?_⟩
      intro a ha
      by_cases ap : a = p
      · exact .inl ap
      by_cases aq : a = q
      · exact .inr (.inl aq)
      exact .inr (.inr (d.unique_extra h2 bad ca cb hc ha ap aq ht tp tq))
    · refine ⟨p,?_⟩
      intro a ha
      by_contra! no
      exact extra ⟨a,ha,no.1,no.2.1⟩
  obtain ⟨t,all⟩ := list
  have e1 := all _ hr
  have e2 := all _ hs
  have e3 := all _ hu
  have e4 := all _ hv
  clear all
  grind (splits := 30) only

theorem incident_of_omission (op : Omitted A B p i) (hp : p ∈ E) (hj : j ∈ B)
    (ji : j ≠ i) : j ∈ incident A B E := by
  obtain ⟨a,ha,e⟩ := (op.2 _ hj).mpr ji
  exact mem_filter.mpr ⟨hj,a,ha,e.symm ▸ hp⟩

/-- There are two fixed letters present in the union for every pair
of distinct repeated prefixes. -/
theorem Marking.common_letters (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ∀ u v, Multiple A B u → Multiple A B v → u ≠ v →
      i ∈ incident A B {u,v} ∧ j ∈ incident A B {u,v} := by
  by_cases repeatO : ∃ r s k, Multiple A B r ∧ Multiple A B s ∧ r ≠ s ∧
      Omitted A B r k ∧ Omitted A B s k
  · obtain ⟨r,s,k,hr,hs,rs,ro,so⟩ := repeatO
    obtain ⟨i,hi,j,hj,ij,ik,jk,_⟩ := other_two cb ro.1
    refine ⟨i,hi,j,hj,ij,?_⟩
    intro u v hu hv uv
    have hit : r ∈ ({u,v} : Finset G) ∨ s ∈ ({u,v} : Finset G) := by
      simpa only [mem_insert,mem_singleton,or_assoc] using
        d.no_four h2 bad ca cb hc hr hs rs hu hv uv
    rcases hit with h|h
    · exact ⟨incident_of_omission ro h hi ik,incident_of_omission ro h hj jk⟩
    · exact ⟨incident_of_omission so h hi ik,incident_of_omission so h hj jk⟩
  · obtain ⟨k,ok⟩ := omitted_of_double cb d.left
    obtain ⟨i,hi,j,hj,ij,_⟩ := other_two cb ok.1
    refine ⟨i,hi,j,hj,ij,?_⟩
    intro u v hu hv uv
    obtain ⟨a,oa⟩ := omitted_of_double cb (first_doubles h2 bad ca cb hc hu)
    obtain ⟨b,ob⟩ := omitted_of_double cb (first_doubles h2 bad ca cb hc hv)
    have ab : a ≠ b := by rintro rfl; exact repeatO ⟨u,v,a,hu,hv,uv,oa,ob⟩
    rw [incident_both oa ob ab (by simp) (by simp)]
    exact ⟨hi,hj⟩

#print axioms Marking.no_four
#print axioms incident_of_omission
#print axioms Marking.common_letters

/-- In a bad four-by-three grid these are two middle letters whose
directions at the shared columns cannot all commute unless G contains F₂. -/
theorem Marking.forced_pair (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (no : ¬ HasFreePair G) :
    ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ∃ c w, c ≠ w ∧ Shared (A*B) C c ∧ Shared (A*B) C w ∧
      ¬ Commute (bearing i j c) (bearing i j w) := by
  classical
  obtain ⟨i,hi,j,hj,ij,hit⟩ := d.common_letters h2 bad ca cb hc
  refine ⟨i,hi,j,hj,ij,?_⟩
  by_contra! comm
  let S := C.filter (Shared (A*B) C)
  let T := S.image (bearing i j)
  have good : CommutingSet T := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    by_cases cw : c = w
    · rw [cw]
    · exact comm c w cw (mem_filter.mp hc).2 (mem_filter.mp hw).2
  apply no
  apply free_of_left_triples h2 bad ca cb hc
  intro X hx
  apply triple_of_bearings h2 (card_pos.mp (by omega)) ⟨i,hi⟩ hc hx good
  intro r hr s hs rs c ch
  have e := hit r s (multiple_left bad hr ch.1 ch.2.1) (multiple_left bad hs ch.1 ch.2.2) rs
  have sh : Shared (A*B) C c := ⟨r,hr,s,hs,rs,ch⟩
  exact ⟨i,e.1,j,e.2,ij,mem_image_of_mem _ (show c ∈ S from mem_filter.mpr ⟨ch.1,sh⟩)⟩

theorem free_of_one_shared (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (one : ∀ c w, Shared (A*B) C c → Shared (A*B) C w → c = w) : HasFreePair G := by
  by_contra no
  obtain ⟨p,q,d⟩ := marking_exists h2 bad ca cb hc
  obtain ⟨_,_,_,_,_,c,w,cw,l,r,_⟩ := d.forced_pair h2 bad ca cb hc no
  exact cw (one _ _ l r)

#print axioms Marking.forced_pair
#print axioms free_of_one_shared

end Kourovka.«20.12»

/-!
## A two-point obstruction without a grouped product

The path construction only requires that for each finite family of
translates two distinct points avoid the translates of the complement.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B P F X : Finset G} {l r p q u x y i j k g : G}

def TwoUncovered (P F : Finset G) : Prop :=
  ∀ X : Finset G, X.Nonempty → ∃ a ∈ X*P, ∃ b ∈ X*P, a ≠ b ∧
    a ∉ X*(P \ F) ∧ b ∉ X*(P \ F)

theorem TwoUncovered.force (h : TwoUncovered P F) (e : Ends P F X l r) :
    l ≠ r ∧ l ∉ X*(P \ F) := by
  obtain ⟨z,hz,_⟩ := mem_mul.mp e.left
  obtain ⟨a,ha,b,hb,ab,oa,ob⟩ := h X ⟨z,hz⟩
  have x := e.bound a ha oa
  have y := e.bound b hb ob
  rcases x with rfl|rfl <;> rcases y with h|h <;> grind only

theorem TwoUncovered.left_move (h : TwoUncovered P {p,q}) :
    TwoUncovered (move p⁻¹ 1 P) {1,p⁻¹*q} := by
  intro X hx
  let Y := X * ({p⁻¹} : Finset G)
  have eq : X * move p⁻¹ 1 P = Y*P := by
    unfold Y
    rw [mul_assoc]
    congr 1
    ext z
    simp only [mem_move,mem_mul,mem_singleton,exists_eq_left,inv_one,mul_one]
  have inc : X * (move p⁻¹ 1 P \ {1,p⁻¹*q}) ⊆ Y*(P \ {p,q}) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    obtain ⟨hb,ne⟩ := mem_sdiff.mp hb
    obtain ⟨v,hv,rfl⟩ := mem_move.mp hb
    have out : v ∉ ({p,q} : Finset G) := by
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> apply ne <;> simp
    apply mem_mul.mpr
    exact ⟨a*p⁻¹,mul_mem_mul ha (mem_singleton_self _),v,mem_sdiff.mpr ⟨hv,out⟩,by group⟩
  obtain ⟨a,ha,b,hb,ab,oa,ob⟩ := h Y (hx.mul (singleton_nonempty _))
  rw [eq]
  exact ⟨a,ha,b,hb,ab,fun t => oa (inc t),fun t => ob (inc t)⟩

theorem Segment.open_no_loop {a b : Bool × Bool} (s : Segment P u x y X g g a b)
    (d : Neighbors P u x y) (keep : TwoUncovered P {1,u}) : False := by
  by_cases eq : b.1 = a.1
  · obtain ⟨ne,out⟩ := keep.force s.ends
    have diff : a ≠ b := fun e => ne (by rw [e])
    have opp : other b = a := by
      rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp_all [other]
    exact out (opp ▸ s.rport)
  · have e := s.ends.join (d.bridge g eq) (d.at_port g b) s.rbase
    apply (keep.force e).2
    rw [union_mul]
    exact mem_union_right _ (d.at_port g a)

theorem TwoUncovered.generators (h : TwoUncovered P {1,u}) (d : Neighbors P u x y) :
    Function.Injective (FreeGroup.lift (conjugates u x y)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  have red := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w)] at hw ⊢
  cases e : w.toWord with
  | nil => rfl
  | cons i t =>
    rw [e] at hw red
    obtain ⟨X,j,a⟩ := d.word 1 i t red
    rw [hw,mul_one] at a
    exact (a.open_no_loop d h).elim

theorem TwoUncovered.free (h : TwoUncovered (A*B) {p,q})
    (pk : Uses A B p k) (pj : Uses A B p j)
    (qk : Uses A B q k) (qi : Uses A B q i)
    (ki : k ≠ i) (kj : k ≠ j) (ij : i ≠ j)
    (sep : Disjoint (rowSet A B p) (rowSet A B q)) : HasFreePair G := by
  exact ⟨_,h.left_move.generators (two_neighbors pk pj qk qi ki kj ij sep)⟩

#print axioms TwoUncovered.force
#print axioms TwoUncovered.left_move
#print axioms Segment.open_no_loop
#print axioms TwoUncovered.generators
#print axioms TwoUncovered.free

end Kourovka.«20.12»

/-!
## Padded shared columns force three isolated columns

At a common last entry, suppose the two active prefixes between them
use every middle letter. Reverse the problem on those last entries
alone, and use the two-point obstruction a second time.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P X Y : Finset G} {p q c d w i j b y : G}

/-- Each pair of active prefixes unique at a common column uses all letters. -/
def FullShared (A B C : Finset G) : Prop :=
  ∀ p ∈ A*B, ∀ q ∈ A*B, p ≠ q → ∀ t, CommonLast (A*B) C p q t →
    ∀ b ∈ B, Uses A B p b ∨ Uses A B q b

theorem drop_last (hy : y ∈ Y) (u : UniqueMul P (C*Y) p (c*y)) :
    UniqueMul P C p c := by
  intro q d hq hd e
  obtain ⟨l,r⟩ := u hq (mul_mem_mul hd hy) (by rw [← mul_assoc,e,mul_assoc])
  exact ⟨l,mul_right_cancel r⟩

theorem Shared.descend (z : Shared P (C*Y) (c*y)) (hc : c ∈ C) (hy : y ∈ Y) :
    Shared P C c := by
  obtain ⟨p,hp,q,hq,ne,_,l,r⟩ := z
  exact ⟨p,hp,q,hq,ne,hc,drop_last hy l,drop_last hy r⟩

theorem FullShared.pad (h : FullShared A B C) (Y : Finset G) : FullShared A B (C*Y) := by
  intro p hp q hq pq t hit
  obtain ⟨ht,l,r⟩ := hit
  obtain ⟨c,hc,y,hy,rfl⟩ := mem_mul.mp ht
  exact h p hp q hq pq c ⟨hc,drop_last hy l,drop_last hy r⟩

theorem FullShared.cells (h : FullShared A B C) (z : Shared (A*B) C c)
    (hb : b ∈ B) : UniqueMul B C b c := by
  obtain ⟨p,hp,q,hq,pq,hit⟩ := z
  rcases h p hp q hq pq c hit b hb with a|a
  · exact a.free_cell hit.2.1
  · exact a.free_cell hit.2.2

omit [DecidableEq G] in
theorem Shared.mem (z : Shared P C c) : c ∈ C := by
  obtain ⟨_,_,_,_,_,hit⟩ := z
  exact hit.1

theorem FullShared.isolated (h : FullShared A B C) (z : Shared (A*B) C c) :
    FreeLast B C c := by
  refine ⟨z.mem,?_⟩
  intro r mr hr
  obtain ⟨_,b,hb,eq⟩ := mem_rowSet.mp hr
  obtain ⟨i,hi,rfl⟩ := mem_inv.mp hb
  rw [← eq] at mr
  obtain ⟨d,hd,j,hj,ne,e⟩ := mr.other
  obtain ⟨a,ha,rfl⟩ := mem_inv.mp hd
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hj
  have w : b*a = i*c := inv_injective (by rw [mul_inv_rev,mul_inv_rev,e])
  exact ne (congrArg Inv.inv (h.cells z hi hb ha w).2.symm)

#print axioms drop_last
#print axioms Shared.descend
#print axioms FullShared.pad
#print axioms FullShared.cells
#print axioms Shared.mem
#print axioms FullShared.isolated

/-- All letters lift at the inverse of any column. -/
theorem column_uses (hc : c ∈ C) (hb : b ∈ B) : Uses (C⁻¹*B⁻¹) B c⁻¹ b :=
  ⟨hb,c⁻¹*b⁻¹,mul_mem_mul (inv_mem_inv hc) (inv_mem_inv hb),inv_mul_cancel_right _ _⟩

theorem FullShared.column_rows (h : FullShared A B C)
    (z : Shared (A*B) C c) (v : Shared (A*B) C d) (ne : c ≠ d) :
    Disjoint (rowSet (C⁻¹*B⁻¹) B c⁻¹) (rowSet (C⁻¹*B⁻¹) B d⁻¹) := by
  apply disjoint_left.mpr
  intro a ha ka
  obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp ha
  obtain ⟨_,j,hj,f⟩ := mem_rowSet.mp ka
  have eq : j*d = i*c := by
    have s : a = c⁻¹*i⁻¹ := by rw [← e,mul_inv_cancel_right]
    have t : a = d⁻¹*j⁻¹ := by rw [← f,mul_inv_cancel_right]
    exact inv_injective (by rw [mul_inv_rev,mul_inv_rev,← s,← t])
  exact ne (h.cells z hi hj v.mem eq).2.symm

/-- A shared column after padding gives a point outside all translates
of the complement of the old shared columns. -/
theorem FullShared.uncovered (h : FullShared A B C) (hb : B.Nonempty)
    (only : ∀ t, Shared (A*B) C t → t = c ∨ t = d)
    (z : Shared (A*B) (C*X⁻¹) w) :
    w⁻¹ ∈ X*(C⁻¹*B⁻¹*B) ∧ w⁻¹ ∉ X*((C⁻¹*B⁻¹*B) \ {c⁻¹,d⁻¹}) := by
  constructor
  · obtain ⟨a,ha,x,hx,e⟩ := mem_mul.mp z.mem
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hx
    obtain ⟨b,hb⟩ := hb
    obtain ⟨_,g,hg,h⟩ := column_uses ha hb
    exact mem_mul.mpr ⟨y,hy,g*b,mul_mem_mul hg hb,by rw [h,← e,mul_inv_rev,inv_inv]⟩
  · intro hit
    obtain ⟨x,hx,t,ht,e⟩ := mem_mul.mp hit
    obtain ⟨ht,out⟩ := mem_sdiff.mp ht
    obtain ⟨g,hg,b,hb,rfl⟩ := mem_mul.mp ht
    obtain ⟨a,ha,i,hi,rfl⟩ := mem_mul.mp hg
    obtain ⟨v,hv,rfl⟩ := mem_inv.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_inv.mp hi
    have eq : k*(v*x⁻¹) = b*w := by
      rw [show w = (x*(v⁻¹*k⁻¹*b))⁻¹ by rw [e,inv_inv]]
      group
    obtain ⟨rfl,eq'⟩ := (h.pad X⁻¹).cells z hb hk (mul_mem_mul hv (inv_mem_inv hx)) eq
    have old : Shared (A*B) C v := (show Shared (A*B) (C*X⁻¹) (v*x⁻¹) by rwa [eq']).descend
      hv (inv_mem_inv hx)
    apply out
    rw [inv_mul_cancel_right,mem_insert,mem_singleton]
    exact (only _ old).imp (congrArg Inv.inv) (congrArg Inv.inv)

#print axioms column_uses
#print axioms FullShared.column_rows
#print axioms FullShared.uncovered

theorem shared_two (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G) :
    ∃ c d, c ≠ d ∧ Shared (A*B) C c ∧ Shared (A*B) C d := by
  obtain ⟨p,q,m⟩ := marking_exists h2 bad ca cb hc
  obtain ⟨_,_,_,_,_,c,d,cd,l,r,_⟩ := m.forced_pair h2 bad ca cb hc no
  exact ⟨c,d,cd,l,r⟩

theorem FullShared.three (h : FullShared A B C)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G) :
    ∃ c d w, c ≠ d ∧ c ≠ w ∧ d ≠ w ∧
      Shared (A*B) C c ∧ Shared (A*B) C d ∧ Shared (A*B) C w := by
  obtain ⟨c,d,cd,z,v⟩ := shared_two h2 bad ca cb hc no
  by_cases more : ∃ w, Shared (A*B) C w ∧ w ≠ c ∧ w ≠ d
  · obtain ⟨w,s,l,r⟩ := more
    exact ⟨c,d,w,cd,l.symm,r.symm,z,v,s⟩
  have only : ∀ t, Shared (A*B) C t → t = c ∨ t = d := by
    intro t ht
    by_contra! out
    exact more ⟨t,ht,out⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < #B by omega)
  obtain ⟨i,hi,j,hj,ij,ik,jk,_⟩ := other_two cb hk
  have keep : TwoUncovered (C⁻¹*B⁻¹*B) {c⁻¹,d⁻¹} := by
    intro X hx
    obtain ⟨a,b,ab,u,w⟩ := shared_two h2 (bad_right_pad bad X⁻¹) ca cb (hc.mul hx.inv) no
    obtain ⟨l,r⟩ := h.uncovered ⟨k,hk⟩ only u
    obtain ⟨e,f⟩ := h.uncovered ⟨k,hk⟩ only w
    exact ⟨_,l,_,e,fun eq => ab (inv_injective eq),r,f⟩
  exact (no (keep.free (column_uses z.mem hk) (column_uses z.mem hj)
    (column_uses v.mem hk) (column_uses v.mem hi) ik.symm jk.symm ij
    (h.column_rows z v cd))).elim

theorem seven_of_isolated (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (cd : c ≠ d) (cw : c ≠ w) (dw : d ≠ w) (z : FreeLast B C c)
    (v : FreeLast B C d) (r : FreeLast B C w) : 7 ≤ #C := by
  obtain ⟨p,q,hp,hq,sz,tz,sep⟩ := (both_disjoint h2 bad ca cb hc).2
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun ok => bad (reverse_triple ok)
  let T := rowSet C⁻¹ B⁻¹ p ∪ rowSet C⁻¹ B⁻¹ q
  have miss {a : G} (h : FreeLast B C a) : a⁻¹ ∉ T := by
    intro e
    exact (mem_union.mp e).elim (h.2 _ (hp.multiple rev)) (h.2 _ (hq.multiple rev))
  have dis : Disjoint T {c⁻¹,d⁻¹,w⁻¹} := by
    apply disjoint_left.mpr
    intro a ha g
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl
    · exact miss z ha
    · exact miss v ha
    · exact miss r ha
  have inc : T ∪ {c⁻¹,d⁻¹,w⁻¹} ⊆ C⁻¹ := union_subset
    (union_subset rowSet_subset rowSet_subset) (by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨inv_mem_inv z.1,inv_mem_inv v.1,inv_mem_inv r.1⟩)
  have le := card_le_card inc
  rw [card_inv,card_union_of_disjoint dis,show #T = 4 by
    unfold T; rw [card_union_of_disjoint sep,sz,tz],show #({c⁻¹,d⁻¹,w⁻¹} : Finset G) = 3 by
      simp [cd,cw,dw]] at le
  exact le

theorem FullShared.seven (h : FullShared A B C)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G) : 7 ≤ #C := by
  obtain ⟨c,d,w,cd,cw,dw,z,v,r⟩ := h.three h2 bad ca cb hc no
  exact seven_of_isolated h2 bad ca cb hc cd cw dw (h.isolated z) (h.isolated v) (h.isolated r)

#print axioms shared_two
#print axioms FullShared.three
#print axioms seven_of_isolated
#print axioms FullShared.seven

end Kourovka.«20.12»

/-!
## Two consecutive doubles on the same two letters

A three-element left multiplier set eliminates every candidate except
possibly the third double. This is impossible even for unbounded C.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P F : Finset G} {a b e i j k p q r s : G}

/-- A finite covering certificate independent of the product argument. -/
theorem consecutive_ends (ep : p = a*i) (fp : p = b*j)
    (er : r = b*i) (eq : q = e*k)
    (sb : s*b = a) (se : s*e = b) (hq : q ∈ P)
    (aj : a*j ∈ P \ {p,q,r}) (ak : a*k ∈ P \ {p,q,r})
    (bk : b*k ∈ P \ {p,q,r}) (ei : e*i ∈ P \ {p,q,r}) :
    Ends P {p,q,r} {1,s,s*s} q q := by
  let X : Finset G := {1,s,s*s}
  let T := P \ {p,q,r}
  have h1 : (1 : G) ∈ X := by simp [X]
  have h2 : s ∈ X := by simp [X]
  have h3 : s*s ∈ X := by simp [X]
  have stay {z : G} (h : z ∈ T) : z ∈ X*T := by simpa using mul_mem_mul h1 h
  have m : q ∈ X*P := by simpa using mul_mem_mul h1 hq
  have sm : s*p = a*j := by rw [fp,← mul_assoc,sb]
  have first : p ∈ X*T := by
    rw [show p = s*s*(e*i) by rw [ep,← mul_assoc (s*s) e i,mul_assoc s s e,se,sb]]
    exact mul_mem_mul h3 ei
  have third : r ∈ X*T := by
    rw [show r = s*(e*i) by rw [er,← mul_assoc,se]]
    exact mul_mem_mul h2 ei
  refine ⟨m,m,?_⟩
  intro z hz out
  obtain ⟨x,hx,t,ht,rfl⟩ := mem_mul.mp hz
  have hit : t ∈ ({p,q,r} : Finset G) := by
    by_contra no
    exact out (mul_mem_mul hx (mem_sdiff.mpr ⟨ht,no⟩))
  change x*t ∉ X*T at out
  simp only [mem_insert,mem_singleton] at hx hit
  rcases hx with rfl|rfl|rfl
  · rw [one_mul] at out ⊢
    rcases hit with rfl|rfl|rfl
    · exact (out first).elim
    · exact .inl rfl
    · exact (out third).elim
  · exfalso
    apply out
    rcases hit with h|h|h
    · rw [h,sm]; exact stay aj
    · rw [h,eq,← mul_assoc,se]; exact stay bk
    · rw [h,er,← mul_assoc,sb,← ep]; exact first
  · exfalso
    apply out
    rw [mul_assoc]
    rcases hit with h|h|h
    · rw [h,sm]; exact mul_mem_mul h2 aj
    · rw [h,eq,← mul_assoc s e k,se,← mul_assoc,sb]; exact stay ak
    · rw [h,er,← mul_assoc s b i,sb,← ep,sm]; exact stay aj

/-- The pattern a*i = b*j, b*i = e*j, with e*k the other marked
double, cannot occur when i,j,k are all different. -/
theorem Marking.no_consecutive (m : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ha : a ∈ A) (hb : b ∈ A) (he : e ∈ A)
    (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ai : a*i = p) (bj : b*j = p) (bi : b*i = r) (ej : e*j = r) (ek : e*k = q) : False := by
  have ab : a ≠ b := fun h => ij (mul_left_cancel (by rw [← h] at bj;exact ai.trans bj.symm))
  have be : b ≠ e := fun h => ij (mul_left_cancel (by rw [← h] at ej;exact bi.trans ej.symm))
  have ap := mem_rowSet.mpr ⟨ha,i,hi,ai⟩
  have bp := mem_rowSet.mpr ⟨hb,j,hj,bj⟩
  have br := mem_rowSet.mpr ⟨hb,i,hi,bi⟩
  have eq := mem_rowSet.mpr ⟨he,k,hk,ek⟩
  have rp : r ≠ p := fun h => ij (mul_left_cancel (bi.trans (h.trans bj.symm)))
  have rq : r ≠ q := fun h => jk (mul_left_cancel (ej.trans (h.trans ek.symm)))
  have ar : a ∉ rowSet A B r := fun h => rp (one_intersection h2 bad cb hc ab h br ap bp)
  have mr : Multiple A B r := ⟨b,hb,i,hi,e,he,j,hj,be,bi,ej⟩
  have active : ActiveIn (A*B) C {p,q,r} := by
    intro t ht c hc' u
    simp only [mem_insert,mem_singleton]
    by_cases tp : t = p
    · exact .inl tp
    by_cases tq : t = q
    · exact .inr (.inl tq)
    exact .inr (.inr (m.unique_extra h2 bad ca cb hc (multiple_left bad ht hc' u)
      tp tq mr rp rq))
  have off {v : G} (hv : v ∈ B) (ne : i ≠ v) : a*v ∈ (A*B) \ {p,q,r} := by
    refine mem_sdiff.mpr ⟨mul_mem_mul ha hv,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (h|h|h)
    · exact ne (mul_left_cancel (ai.trans h.symm))
    · exact disjoint_left.mp m.disjoint ap (mem_rowSet.mpr ⟨ha,v,hv,h⟩)
    · exact ar (mem_rowSet.mpr ⟨ha,v,hv,h⟩)
  have bk : b*k ∈ (A*B) \ {p,q,r} := by
    refine mem_sdiff.mpr ⟨mul_mem_mul hb hk,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (h|h|h)
    · exact jk (mul_left_cancel (bj.trans h.symm))
    · exact disjoint_left.mp m.disjoint bp (mem_rowSet.mpr ⟨hb,k,hk,h⟩)
    · exact ik (mul_left_cancel (bi.trans h.symm))
  have ei : e*i ∈ (A*B) \ {p,q,r} := by
    refine mem_sdiff.mpr ⟨mul_mem_mul he hi,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (h|h|h)
    · exact disjoint_left.mp m.disjoint (mem_rowSet.mpr ⟨he,i,hi,h⟩) eq
    · exact ik (mul_left_cancel (h.trans ek.symm))
    · exact ij (mul_left_cancel (h.trans ej.symm))
  let s := a*b⁻¹
  have sb : s*b = a := inv_mul_cancel_right _ _
  have se : s*e = b := by
    apply mul_right_cancel (b := j)
    rw [mul_assoc,ej,← bi,← mul_assoc,sb,ai,bj]
  have ends := consecutive_ends ai.symm bj.symm bi.symm ek.symm sb se m.second.1
    (off hj ij) (off hk ik) bk ei
  exact (ends.force active h2 bad ⟨i,hi⟩ hc).1 rfl

#print axioms consecutive_ends
#print axioms Marking.no_consecutive

end Kourovka.«20.12»

/-!
## Mixed markings and arbitrary last factors

In the absence of a nonabelian free subgroup, the third double
must omit a different middle letter from either marked double.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {a b e f p q r s i j k l m t : G}

theorem same_outlet (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G)
    (va : Available A B C a) (vf : Available A B C f) (af : a ≠ f)
    (only : ∀ z, Available A B C z → z = a ∨ z = f)
    (hi : i ∈ B) (hj : j ∈ B) (ra : Multiple A B (a*i)) (rf : Multiple A B (f*j)) :
    i = j := by
  by_contra ij
  obtain ⟨v,hv,w,hw,vw,vi,wi,_⟩ := other_two cb hi
  obtain ⟨x,hx,y,hy,xy,xj,yj,_⟩ := other_two cb hj
  let L : Bool → G := fun z => if z then v else w
  let R : Bool → G := fun z => if z then x else y
  have left : ∀ z, L z ∈ B ∧ L z ≠ i := by
    intro z; cases z <;> simp [L,hv,hw,vi,wi]
  have right : ∀ z, R z ∈ B ∧ R z ≠ j := by
    intro z; cases z <;> simp [R,hx,hy,xj,yj]
  have il : Function.Injective L := by
    intro u v'; cases u <;> cases v' <;> simp [L,vw,vw.symm]
  have ir : Function.Injective R := by
    intro u v'; cases u <;> cases v' <;> simp [R,xy,xy.symm]
  exact no ⟨_,free_outlets h2 bad cb hc va vf af only hi hj ij ra rf left right il ir⟩

/-- The two rows off the third edge are both available. -/
theorem Marking.available_off_extra (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (hr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (ha : a ∈ A) (out : a ∉ rowSet A B r) : Available A B C a := by
  obtain ⟨z,w,zw,vz,vw⟩ := two_available h2 bad ca cb hc
  rw [d.extra_rows bad ca cb hr rp rq vz vw zw] at out
  by_cases az : a = z
  · rwa [az]
  by_cases aw : a = w
  · rwa [aw]
  exact (out (mem_erase.mpr ⟨aw,mem_erase.mpr ⟨az,ha⟩⟩)).elim

/-- Row order a,b,e,f and the five letters on a path whose two
end cells have the same middle letter. -/
structure ThreeDoubles (A B : Finset G) (p q r a b e f i j k l m : G) : Prop where
  ha : a ∈ A
  hb : b ∈ A
  he : e ∈ A
  hf : f ∈ A
  hi : i ∈ B
  hj : j ∈ B
  hk : k ∈ B
  hl : l ∈ B
  hm : m ∈ B
  ij : i ≠ j
  ik : i ≠ k
  lm : l ≠ m
  ai : a*i = p
  bj : b*j = p
  bl : b*l = r
  em : e*m = r
  ek : e*k = q
  fi : f*i = q

theorem Marking.path_labels (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G)
    (hr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q) :
    ∃ a b e f i j k l m, ThreeDoubles A B p q r a b e f i j k l m := by
  obtain ⟨b,bp,br⟩ := d.symm.crosses h2 bad ca cb hc hr rq
  obtain ⟨e,eq,er⟩ := d.crosses h2 bad ca cb hc hr rp
  obtain ⟨a,ba,pa⟩ := pair_from_member d.left bp
  obtain ⟨f,ef,qf⟩ := pair_from_member d.right eq
  have ap : a ∈ rowSet A B p := by simp [pa]
  have fq : f ∈ rowSet A B q := by simp [qf]
  have va := d.available_off_extra h2 bad ca cb hc hr rp rq (rowSet_subset ap)
    (fun ar => rp (one_intersection h2 bad cb hc ba br ar bp ap))
  have vf := d.available_off_extra h2 bad ca cb hc hr rp rq (rowSet_subset fq)
    (fun fr => rq (one_intersection h2 bad cb hc ef er fr eq fq))
  have af : a ≠ f := fun h => disjoint_left.mp d.disjoint ap (h.symm ▸ fq)
  have be : b ≠ e := fun h => disjoint_left.mp d.disjoint bp (h.symm ▸ eq)
  obtain ⟨ha,i,hi,ai⟩ := mem_rowSet.mp ap
  obtain ⟨hb,j,hj,bj⟩ := mem_rowSet.mp bp
  obtain ⟨he,k,hk,ek⟩ := mem_rowSet.mp eq
  obtain ⟨hf,t,ht,ft⟩ := mem_rowSet.mp fq
  obtain ⟨_,l,hl,bl⟩ := mem_rowSet.mp br
  obtain ⟨_,m,hm,em⟩ := mem_rowSet.mp er
  have only := d.extra_available bad ca cb hr rp rq va vf af
  have same := same_outlet h2 bad cb hc no va vf af only hi ht
    (ai.symm ▸ d.first.multiple bad) (ft.symm ▸ d.second.multiple bad)
  subst t
  refine ⟨a,b,e,f,i,j,k,l,m,ha,hb,he,hf,hi,hj,hk,hl,hm,?_,?_,?_,ai,bj,bl,em,ek,ft⟩
  · intro h; subst j; exact ba (mul_right_cancel (bj.trans ai.symm))
  · intro h; subst k; exact ef (mul_right_cancel (ek.trans ft.symm))
  · intro h; subst m; exact be (mul_right_cancel (bl.trans em.symm))

#print axioms same_outlet
#print axioms Marking.available_off_extra
#print axioms Marking.path_labels

/-- If p and r omit the same letter, the two consecutive doubles
use the same two letters in the same order along the path. -/
theorem ThreeDoubles.no_common (z : ThreeDoubles A B p q r a b e f i j k l m)
    (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (rp : r ≠ p) (rq : r ≠ q)
    (op : Omitted A B p t) (orr : Omitted A B r t) : False := by
  have it := (op.2 _ z.hi).mp ⟨a,z.ha,z.ai⟩
  have jt := (op.2 _ z.hj).mp ⟨b,z.hb,z.bj⟩
  have lt := (orr.2 _ z.hl).mp ⟨b,z.hb,z.bl⟩
  have mt := (orr.2 _ z.hm).mp ⟨e,z.he,z.em⟩
  have lj : l ≠ j := fun h => rp (z.bl.symm.trans ((congrArg (b * ·) h).trans z.bj))
  have li := one_remaining cb z.hj op.1 jt z.hl z.hi lj lt z.ij it
  have mi := mt
  have ne : m ≠ i := by rw [← li];exact z.lm.symm
  have mj := one_remaining cb z.hi op.1 it z.hm z.hj ne mi z.ij.symm jt
  have ej : e*j = r := by rw [← mj,z.em]
  have jk : j ≠ k := fun h => rq (ej.symm.trans ((congrArg (e * ·) h).trans z.ek))
  exact d.no_consecutive h2 bad ca cb hc z.ha z.hb z.he z.hi z.hj z.hk z.ij z.ik jk
    z.ai z.bj (by rw [← li,z.bl]) ej z.ek

theorem Marking.extra_omission (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G)
    (hr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (op : Omitted A B p t) : ¬ Omitted A B r t := by
  intro orr
  obtain ⟨_,_,_,_,_,_,_,_,_,z⟩ := d.path_labels h2 bad ca cb hc no hr rp rq
  exact z.no_common d h2 bad ca cb hc rp rq op orr

#print axioms ThreeDoubles.no_common
#print axioms Marking.extra_omission

end Kourovka.«20.12»

/-!
## Seven columns for mixed markings without a free subgroup

The argument includes the possibility of a third double, whether or not
it is active, and uses no search.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {p q r s i j k : G}

theorem Omitted.unique (op : Omitted A B p i) (oq : Omitted A B p j) : i = j := by
  by_contra ij
  exact (op.2 i op.1).mp ((oq.2 i op.1).mpr ij) rfl

/-- A third active prefix is necessary, and its omission is new. -/
theorem Marking.mixed_third (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j) :
    ∃ r k, Active A B C r ∧ r ≠ p ∧ r ≠ q ∧ Omitted A B r k ∧ k ≠ i ∧ k ≠ j := by
  have more : ∃ r, Active A B C r ∧ r ≠ p ∧ r ≠ q := by
    by_contra noMore
    have cover : ActiveIn (A*B) C {p,q} := by
      intro r hr c hc' u
      by_contra out
      simp only [mem_insert,mem_singleton,not_or] at out
      exact noMore ⟨r,⟨hr,c,hc',u⟩,out⟩
    obtain ⟨k,hk,ki,kj⟩ := third_letter cb op.1 oq.1 ij
    exact no ⟨_,mixed_free cover h2 bad hc op oq ij hk ki kj⟩
  obtain ⟨r,ar,rp,rq⟩ := more
  have mr := ar.multiple bad
  obtain ⟨k,ok⟩ := omitted_of_double cb (first_doubles h2 bad ca cb hc mr)
  exact ⟨r,k,ar,rp,rq,ok,
    fun ki => d.extra_omission h2 bad ca cb hc no mr rp rq op (ki ▸ ok),
    fun kj => d.symm.extra_omission h2 bad ca cb hc no mr rq rp oq (kj ▸ ok)⟩

theorem Marking.mixed_full (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (no : ¬ HasFreePair G)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j) : FullShared A B C := by
  obtain ⟨r,k,ar,rp,rq,ok,ki,kj⟩ := d.mixed_third h2 bad ca cb hc no op oq ij
  have which {z t : G} (hz : Multiple A B z) (oz : Omitted A B z t) :
      z = p ∧ t = i ∨ z = q ∧ t = j ∨ z = r ∧ t = k := by
    by_cases zp : z = p
    · subst z; exact .inl ⟨rfl,oz.unique op⟩
    by_cases zq : z = q
    · subst z; exact .inr (.inl ⟨rfl,oz.unique oq⟩)
    have zr := d.unique_extra h2 bad ca cb hc hz zp zq (ar.multiple bad) rp rq
    subst z; exact .inr (.inr ⟨rfl,oz.unique ok⟩)
  intro v hv w hw vw c u b hb
  have mv := multiple_left bad hv u.1 u.2.1
  have mw := multiple_left bad hw u.1 u.2.2
  obtain ⟨a,oa⟩ := omitted_of_double cb (first_doubles h2 bad ca cb hc mv)
  obtain ⟨s,os⟩ := omitted_of_double cb (first_doubles h2 bad ca cb hc mw)
  have ne : a ≠ s := by
    have l := which mv oa
    have r' := which mw os
    grind only
  by_cases ba : b = a
  · exact .inr ⟨hb,(os.2 b hb).mpr (ba ▸ ne)⟩
  · exact .inl ⟨hb,(oa.2 b hb).mpr ba⟩

theorem Marking.mixed_seven (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j) :
    7 ≤ #C ∨ HasFreePair G := by
  by_cases yes : HasFreePair G
  · exact .inr yes
  · exact .inl ((d.mixed_full h2 bad ca cb hc yes op oq ij).seven h2 bad ca cb hc yes)

#print axioms Omitted.unique
#print axioms Marking.mixed_third
#print axioms Marking.mixed_full
#print axioms Marking.mixed_seven

end Kourovka.«20.12»
