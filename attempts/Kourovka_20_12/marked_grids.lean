/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import collision_graph

@[expose] public section

/-!
## Three markings suffice at (4,3,5)

When the two left doubles omit different letters, a right pair sharing
one of those omissions can be exchanged. Both right pairs can then be
chosen to omit the third letter.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X Y : Finset G} {a b i j k p q r s z : G}

def OneExtra (A B : Finset G) (p q : G) : Prop :=
  ∀ r, Multiple A B r → r ≠ p → r ≠ q →
    ∀ s, Multiple A B s → s ≠ p → s ≠ q → r = s

def AllRowsHit (A B : Finset G) : Prop :=
  ∀ z ∈ A, ∃ r, Multiple A B r ∧ z ∈ rowSet A B r

theorem one_extra_of_bound (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (cb : #B = 3) (hc : C.Nonempty)
    (bound : ∀ K : Finset G,
      (∀ z ∈ K, ∃ r, Multiple A B r ∧ r ≠ p ∧ r ≠ q ∧ z ∈ rowSet A B r) → #K ≤ 2) :
    OneExtra A B p q := by
  intro r mr rp rq s ms sp sq
  let K := rowSet A B r ∪ rowSet A B s
  have upper : #K ≤ 2 := by
    apply bound
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact ⟨r,mr,rp,rq,h⟩
    · exact ⟨s,ms,sp,sq,h⟩
  have eq := eq_of_subset_of_card_le (show rowSet A B s ⊆ K from subset_union_right)
    (upper.trans ms.row_card)
  have sub : rowSet A B r ⊆ rowSet A B s := by rw [eq]; exact subset_union_left
  obtain ⟨a,ha,i,hi,b,hb,j,hj,ab,e,f⟩ := mr
  have ar := mem_rowSet.mpr ⟨ha,i,hi,e⟩
  have br := mem_rowSet.mpr ⟨hb,j,hj,f⟩
  exact one_intersection h2 bad cb hc ab ar br (sub ar) (sub br)

theorem Marking.every_row (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 5) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (dis : Disjoint (rowSet A B r) (rowSet A B q)) :
    AllRowsHit A B := by
  intro z hz
  by_contra empty
  have out {t w : G} (mt : Multiple A B t) (ht : w ∈ rowSet A B t) :
      w ∈ A.erase z := mem_erase.mpr ⟨fun e => empty ⟨t,mt,e ▸ ht⟩,rowSet_subset ht⟩
  have mp := d.first.multiple bad
  have mq := d.second.multiple bad
  have eq : rowSet A B p ∪ rowSet A B q = A.erase z := by
    apply eq_of_subset_of_card_le (union_subset (fun _ => out mp) (fun _ => out mq))
    rw [card_union_of_disjoint d.disjoint,d.left,d.right,card_erase_of_mem hz,ca]
  have sub : rowSet A B r ⊆ rowSet A B p := by
    intro w hw
    have h := out mr hw
    rw [← eq] at h
    exact (mem_union.mp h).resolve_right (disjoint_left.mp dis hw)
  obtain ⟨a,ha,i,hi,b,hb,j,hj,ab,e,f⟩ := mr
  have ar := mem_rowSet.mpr ⟨ha,i,hi,e⟩
  have br := mem_rowSet.mpr ⟨hb,j,hj,f⟩
  exact rp (one_intersection h2 bad cb hc ab ar br (sub ar) (sub br))

/-- Replace a label of weight at most one by the same third label
obtained on avoiding either endpoint of the other marked edge. -/
theorem Marking.exchange (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 5) (cb : #B = 3) (hc : C.Nonempty)
    (one : AtMostOne A B C p) (unique : OneExtra A B p q)
    (size : ∀ t, Active A B C t → #(rowSet A B t) = 2) :
    ∃ r, Marking A B C r q ∧ r ≠ p ∧ AllRowsHit A B := by
  have hb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(rowSet A B q) by rw [d.right]; decide)
  obtain ⟨r,hr,rp,rq,_⟩ := d.third_avoiding h2 bad hb hc one hz
  have mr := hr.multiple bad
  have dis : Disjoint (rowSet A B r) (rowSet A B q) := by
    rw [disjoint_left]
    intro w wr wq
    obtain ⟨s,hs,sp,sq,ws⟩ := d.third_avoiding h2 bad hb hc one wq
    have e := unique _ mr rp rq _ (hs.multiple bad) sp sq
    exact ws (e ▸ wr)
  exact ⟨r,⟨hr,d.second,size _ hr,d.right,dis⟩,rp,d.every_row h2 bad ca cb hc mr rp dis⟩

#print axioms one_extra_of_bound
#print axioms Marking.every_row
#print axioms Marking.exchange

/-- Once all five rows have a collision, four of them are restricted
by the two different letters. Only a single label can use the third. -/
theorem AllRowsHit.third_unique (all : AllRowsHit A B) (ca : #A = 5)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (hk : k ∈ B)
    (xs : X ⊆ A) (ys : Y ⊆ A) (cx : #X = 2) (cy : #Y = 2)
    (rx : ∀ z ∈ X, RestrictedRow A B z i) (ry : ∀ z ∈ Y, RestrictedRow A B z j)
    (mp : Multiple A B p) (mq : Multiple A B q)
    (hp : ∃ a ∈ A, a*k = p) (hq : ∃ b ∈ A, b*k = q) : p = q := by
  have dis : Disjoint X Y := by
    rw [disjoint_left]
    intro z zx zy
    obtain ⟨t,mt,zt⟩ := all z (xs zx)
    exact ij (mul_left_cancel ((rx _ zx t mt zt).trans (ry _ zy t mt zt).symm))
  have size : #(A \ (X ∪ Y)) ≤ 1 := by
    rw [card_sdiff_of_subset (union_subset xs ys),card_union_of_disjoint dis,cx,cy,ca]
  have outside {z t : G} (hz : z ∈ A) (mt : Multiple A B t) (e : z*k = t) :
      z ∈ A \ (X ∪ Y) := by
    have zt := mem_rowSet.mpr ⟨hz,k,hk,e⟩
    refine mem_sdiff.mpr ⟨hz,?_⟩
    intro h
    rcases mem_union.mp h with zx|zy
    · exact ki (mul_left_cancel (e.trans (rx _ zx t mt zt).symm))
    · exact kj (mul_left_cancel (e.trans (ry _ zy t mt zt).symm))
  obtain ⟨a,ha,e⟩ := hp
  obtain ⟨b,hb,f⟩ := hq
  have ab := card_le_one.mp size a (outside ha mp e) b (outside hb mq f)
  rw [← e,ab,f]

theorem Marking.ne (d : Marking A B C p q) : p ≠ q := by
  intro e
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(rowSet A B p) by rw [d.left]; decide)
  exact disjoint_left.mp d.disjoint hz (e ▸ hz)

/-- The replacements avoid a specified third letter. -/
theorem Marking.replace_first (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 5) (cb : #B = 3) (hc : C.Nonempty)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (hk : k ∈ B)
    (xs : X ⊆ A) (ys : Y ⊆ A) (cx : #X = 2) (cy : #Y = 2)
    (rx : ∀ z ∈ X, RestrictedRow A B z i) (ry : ∀ z ∈ Y, RestrictedRow A B z j)
    (unique : OneExtra A B p q)
    (size : ∀ t, Active A B C t → #(rowSet A B t) = 2)
    (one : AtMostOne A B C p) (has : ¬ Omitted A B p k) :
    ∃ u v, Marking A B C u v ∧ Omitted A B u k ∧ Omitted A B v k := by
  obtain ⟨r,f,rp,all⟩ := d.exchange h2 bad ca cb hc one unique size
  have letter {t : G} (ht : Active A B C t) (notmiss : ¬ Omitted A B t k) :
      ∃ z ∈ A, z*k = t := by
    obtain ⟨z,om⟩ := omitted_of_double cb (size _ ht)
    exact (om.2 k hk).mpr (fun e => notmiss (e.symm ▸ om))
  have other {t : G} (ht : Active A B C t) (ne : t ≠ p) : Omitted A B t k := by
    by_contra contra
    exact ne (all.third_unique ca ij ki kj hk xs ys cx cy rx ry
      (ht.multiple bad) (d.first.multiple bad) (letter ht contra) (letter d.first has))
  exact ⟨r,q,f,other f.first rp,other d.second d.ne.symm⟩

#print axioms AllRowsHit.third_unique
#print axioms Marking.ne
#print axioms Marking.replace_first

/-- The first two middle letters omitted on the left are different.
A choice of two right doubles exists omitting the third one twice. -/
theorem Marking.mixed_five (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 5)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j)
    (hk : k ∈ B) (ki : k ≠ i) (kj : k ≠ j) :
    ∃ r s, Marking C⁻¹ B⁻¹ A⁻¹ r s ∧ Omitted C⁻¹ B⁻¹ r k⁻¹ ∧ Omitted C⁻¹ B⁻¹ s k⁻¹ := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hc : C.Nonempty := card_pos.mp (by omega)
  have ci : #C⁻¹ = 5 := by rw [card_inv,cc]
  have bi : #B⁻¹ = 3 := by rw [card_inv,cb]
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun h => bad (reverse_triple h)
  obtain ⟨X,xs,cx,rx⟩ := d.restrict_two h2 bad ca cb hc op
  obtain ⟨Y,ys,cy,ry⟩ := d.symm.restrict_two h2 bad ca cb hc oq
  have size (t : G) (ht : Active C⁻¹ B⁻¹ A⁻¹ t) :=
    opposite_doubles h2 bad ca cb hc ht
  have use_first {t u : G} (f : Marking C⁻¹ B⁻¹ A⁻¹ t u) (miss : ¬ Omitted C⁻¹ B⁻¹ t k⁻¹) :
      ∃ r s, Marking C⁻¹ B⁻¹ A⁻¹ r s ∧ Omitted C⁻¹ B⁻¹ r k⁻¹ ∧ Omitted C⁻¹ B⁻¹ s k⁻¹ := by
    apply f.replace_first h2 rev ci bi ha.inv (inv_injective.ne ij) (inv_injective.ne ki)
      (inv_injective.ne kj) (inv_mem_inv hk) xs ys cx cy rx ry _ size _ miss
    · apply one_extra_of_bound h2 rev bi ha.inv
      intro K extra
      have bound := d.opposite_bound h2 bad ca cb hc op oq ij f extra
      omega
    · obtain ⟨m,om⟩ := omitted_of_double bi f.left
      by_cases mi : m = i⁻¹
      · rw [mi] at om
        exact d.shared_omission bad ca op om
      by_cases mj : m = j⁻¹
      · rw [mj] at om
        exact d.symm.shared_omission bad ca oq om
      have mk := one_remaining bi (inv_mem_inv op.1) (inv_mem_inv oq.1)
        (inv_injective.ne ij) om.1 (inv_mem_inv hk) mi mj (inv_injective.ne ki) (inv_injective.ne kj)
      exact (miss (mk ▸ om)).elim
  obtain ⟨r,s,hr,hs,cr,cs,dis⟩ := (both_disjoint h2 bad ca cb hc).2
  have f : Marking C⁻¹ B⁻¹ A⁻¹ r s := ⟨hr,hs,cr,cs,dis⟩
  by_cases rm : Omitted C⁻¹ B⁻¹ r k⁻¹
  · by_cases sm : Omitted C⁻¹ B⁻¹ s k⁻¹
    · exact ⟨r,s,f,rm,sm⟩
    · exact use_first f.symm sm
  · exact use_first f rm

#print axioms Marking.mixed_five

end Kourovka.«20.12»

/-!
## The three choices of labelled matchings

The ordered pairs of middle letters are (o,x), (o,z) on the left
and (h,y), (l,y) on the right. The latter are inverted in the reversed cut.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {o x y z h l i j k p q r s : G}

structure LettersAt (A B : Finset G) (p i j : G) : Prop where
  ne : i ≠ j
  first : i ∈ B
  second : j ∈ B
  left : ∃ a ∈ A, a*i = p
  right : ∃ a ∈ A, a*j = p

omit [DecidableEq G] in
theorem Omitted.names (om : Omitted A B p k) (hi : i ∈ B) (hj : j ∈ B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : LettersAt A B p i j :=
  ⟨ij,hi,hj,(om.2 _ hi).mpr ik,(om.2 _ hj).mpr jk⟩

theorem LettersAt.rows (d : LettersAt A B p i j) (size : #(rowSet A B p) = 2) :
    ∃ a ∈ A, a*i = p ∧ rowSet A B p = {a,a*i*j⁻¹} := by
  obtain ⟨a,ha,e⟩ := d.left
  obtain ⟨b,hb,f⟩ := d.right
  have ab : a ≠ b := fun h => d.ne (mul_left_cancel ((h ▸ e : b*i = p).trans f.symm))
  refine ⟨a,ha,e,?_⟩
  rw [e,← f,mul_inv_cancel_right]
  symm
  apply eq_of_subset_of_card_le
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_rowSet.mpr ⟨ha,i,d.first,e.trans f.symm⟩,mem_rowSet.mpr ⟨hb,j,d.second,rfl⟩⟩
  · have ct : #(rowSet A B (b*j)) = 2 := by rwa [f]
    simp [ct,ab]

def Labelled (A B C : Finset G) (i j k l : G) : Prop :=
  ∃ p q, Marking A B C p q ∧ LettersAt A B p i j ∧ LettersAt A B q k l

structure Arrangement (A B C : Finset G) (o x y z h l : G) : Prop where
  letters : B = {o,x,y}
  left : Labelled A B C o x o z
  right : Labelled C⁻¹ B⁻¹ A⁻¹ h⁻¹ y⁻¹ l⁻¹ y⁻¹

/-- The alternatives correspond to indices 71, 72 and 85, in this order. -/
def ThreeChoices (o x y z h l : G) : Prop :=
  (z = x ∧ h = o ∧ l = o) ∨ (z = x ∧ h = o ∧ l = x) ∨ (z = y ∧ h = x ∧ l = x)

omit [Group G] in
theorem name_three (cb : #B = 3) (ho : o ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (ox : o ≠ x) (oy : o ≠ y) (xy : x ≠ y) : B = {o,x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,singleton_subset_iff,ho,hx,hy]
  · simp [cb,ox,oy,xy]

theorem Marking.repeated_choice (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (op : Omitted A B p y) (oq : Omitted A B q y)
    (f : Marking C⁻¹ B⁻¹ A⁻¹ r s) :
    ∃ o x z h l, ThreeChoices o x y z h l ∧ Arrangement A B C o x y z h l := by
  have bi : #B⁻¹ = 3 := by rw [card_inv,cb]
  obtain ⟨v,ev⟩ := omitted_of_double bi f.left
  obtain ⟨w,ew⟩ := omitted_of_double bi f.right
  obtain ⟨x,hx,rfl⟩ := mem_inv.mp ev.1
  obtain ⟨t,ht,rfl⟩ := mem_inv.mp ew.1
  have xy : x ≠ y := fun e => d.no_shared_omission bad ca op oq f.first (e ▸ ev)
  have ty : t ≠ y := fun e => d.no_shared_omission bad ca op oq f.second (e ▸ ew)
  obtain ⟨o,ho,ox,oy⟩ := third_letter cb hx op.1 xy
  have mid := name_three cb ho hx op.1 ox oy xy
  have left : Labelled A B C o x o x :=
    ⟨p,q,d,op.names ho hx ox oy xy,oq.names ho hx ox oy xy⟩
  have first := ev.names (inv_mem_inv ho) (inv_mem_inv op.1) (inv_injective.ne oy)
    (inv_injective.ne ox) (inv_injective.ne xy.symm)
  by_cases tx : t = x
  · subst t
    refine ⟨o,x,x,o,o,.inl ⟨rfl,rfl,rfl⟩,mid,left,r,s,f,first,?_⟩
    exact ew.names (inv_mem_inv ho) (inv_mem_inv op.1) (inv_injective.ne oy)
      (inv_injective.ne ox) (inv_injective.ne xy.symm)
  · have eq := one_remaining cb hx op.1 xy ht ho tx ty ox oy
    subst t
    refine ⟨o,x,x,o,x,.inr (.inl ⟨rfl,rfl,rfl⟩),mid,left,r,s,f,first,?_⟩
    exact ew.names (inv_mem_inv hx) (inv_mem_inv op.1) (inv_injective.ne xy)
      (inv_injective.ne ox.symm) (inv_injective.ne oy.symm)

theorem Marking.mixed_choice (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (cc : #C = 5)
    (op : Omitted A B p y) (oq : Omitted A B q x) (xy : x ≠ y) :
    ∃ o, Arrangement A B C o x y y x x := by
  obtain ⟨o,ho,ox,oy⟩ := third_letter cb oq.1 op.1 xy
  obtain ⟨r,s,f,er,es⟩ := d.mixed_five h2 bad ca cb cc op oq xy.symm ho oy ox
  refine ⟨o,name_three cb ho oq.1 op.1 ox oy xy,⟨p,q,d,op.names ho oq.1 ox oy xy,
    oq.names ho op.1 oy ox xy.symm⟩,r,s,f,?_,?_⟩
  · exact er.names (inv_mem_inv oq.1) (inv_mem_inv op.1) (inv_injective.ne xy)
      (inv_injective.ne ox.symm) (inv_injective.ne oy.symm)
  · exact es.names (inv_mem_inv oq.1) (inv_mem_inv op.1) (inv_injective.ne xy)
      (inv_injective.ne ox.symm) (inv_injective.ne oy.symm)

/-- Every bad input at (4,3,5) admits one of the three labelled markings. -/
theorem three_markings (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    ∃ o x y z h l, ThreeChoices o x y z h l ∧ Arrangement A B C o x y z h l := by
  have hc : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,q,d⟩ := marking_exists h2 bad ca cb hc
  obtain ⟨y,op⟩ := omitted_of_double cb d.left
  obtain ⟨x,oq⟩ := omitted_of_double cb d.right
  by_cases xy : x = y
  · subst x
    obtain ⟨r,s,hr,hs,cr,cs,dis⟩ := (both_disjoint h2 bad ca cb hc).2
    obtain ⟨o,x,z,h,l,ch,t⟩ := d.repeated_choice bad ca cb op oq ⟨hr,hs,cr,cs,dis⟩
    exact ⟨o,x,y,z,h,l,ch,t⟩
  · obtain ⟨o,ar⟩ := d.mixed_choice h2 bad ca cb cc op oq xy
    exact ⟨o,x,y,y,x,x,.inr (.inr ⟨rfl,rfl,rfl⟩),ar⟩

#print axioms Omitted.names
#print axioms LettersAt.rows
#print axioms name_three
#print axioms Marking.repeated_choice
#print axioms Marking.mixed_choice
#print axioms three_markings

end Kourovka.«20.12»

/-!
## Normalization of the three marked grids

Consecutive factors are translated by compensating multipliers.
The translations preserve both markings, not only the bad product.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {a b c i j k p q r s o x y z h l : G}

def move (a b : G) (A : Finset G) := A.image (fun t => a*t*b⁻¹)

theorem mem_move : i ∈ move a b A ↔ ∃ t ∈ A, a*t*b⁻¹ = i := mem_image

theorem move_card (a b : G) (A : Finset G) : #(move a b A) = #A :=
  card_image_of_injective A (fun _ _ he => mul_left_cancel (mul_right_cancel he))

theorem move_inv (a b : G) (A : Finset G) : (move a b A)⁻¹ = move b a A⁻¹ := by
  ext t
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_inv.mp h
    obtain ⟨u,hu,rfl⟩ := mem_move.mp hv
    exact mem_move.mpr ⟨u⁻¹,inv_mem_inv hu,by group⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_move.mp h
    obtain ⟨u,hu,rfl⟩ := mem_inv.mp hv
    exact mem_inv.mpr ⟨a*u*b⁻¹,mem_move.mpr ⟨u,hu,rfl⟩,by group⟩

theorem move_mul (a b c : G) (A B : Finset G) :
    move a b A * move b c B = move a c (A*B) := by
  ext t
  constructor
  · intro h
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp h
    obtain ⟨i,hi,rfl⟩ := mem_move.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_move.mp hw
    exact mem_move.mpr ⟨i*j,mul_mem_mul hi hj,by group⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_move.mp h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp hv
    exact mem_mul.mpr ⟨_,mem_move.mpr ⟨i,hi,rfl⟩,_,mem_move.mpr ⟨j,hj,rfl⟩,by group⟩

theorem move_rows (a b c p : G) (A B : Finset G) :
    rowSet (move a b A) (move b c B) (a*p*c⁻¹) = move a b (rowSet A B p) := by
  ext t
  constructor
  · intro h
    obtain ⟨ht,v,hv,e⟩ := mem_rowSet.mp h
    obtain ⟨i,hi,rfl⟩ := mem_move.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_move.mp hv
    have eq : a*(i*j)*c⁻¹ = a*p*c⁻¹ := by rw [← e]; group
    exact mem_move.mpr ⟨i,mem_rowSet.mpr ⟨hi,j,hj,mul_left_cancel (mul_right_cancel eq)⟩,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_move.mp h
    obtain ⟨hia,j,hj,rfl⟩ := mem_rowSet.mp hi
    exact mem_rowSet.mpr ⟨mem_move.mpr ⟨i,hia,rfl⟩,_,mem_move.mpr ⟨j,hj,rfl⟩,by group⟩

theorem move_bad (bad : ¬ Triple A B C) (a b c d : G) :
    ¬ Triple (move a b A) (move b c B) (move c d C) := by
  rintro ⟨v,hv,w,hw,t,ht,u⟩
  obtain ⟨i,hi,rfl⟩ := mem_move.mp hv
  obtain ⟨j,hj,rfl⟩ := mem_move.mp hw
  obtain ⟨k,hk,rfl⟩ := mem_move.mp ht
  apply bad
  refine ⟨i,hi,j,hj,k,hk,?_⟩
  intro x hx y hy z hz e
  have eq : a*x*b⁻¹*(b*y*c⁻¹)*(c*z*d⁻¹) = a*i*b⁻¹*(b*j*c⁻¹)*(c*k*d⁻¹) := by
    convert congrArg (fun r => a*r*d⁻¹) e using 1 <;> group
  obtain ⟨ex,ey,ez⟩ := u _ (mem_move.mpr ⟨x,hx,rfl⟩) _ (mem_move.mpr ⟨y,hy,rfl⟩)
    _ (mem_move.mpr ⟨z,hz,rfl⟩) eq
  exact ⟨mul_left_cancel (mul_right_cancel ex),mul_left_cancel (mul_right_cancel ey),
    mul_left_cancel (mul_right_cancel ez)⟩

theorem Active.move_to (m : Active A B C p) (a b c d : G) :
    Active (move a b A) (move b c B) (move c d C) (a*p*c⁻¹) := by
  obtain ⟨hp,z,hz,u⟩ := m
  unfold Active
  rw [move_mul]
  refine ⟨mem_move.mpr ⟨p,hp,rfl⟩,_,mem_move.mpr ⟨z,hz,rfl⟩,?_⟩
  intro x y hx hy e
  obtain ⟨i,hi,rfl⟩ := mem_move.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_move.mp hy
  have eq : a*(i*j)*d⁻¹ = a*(p*z)*d⁻¹ := by convert e using 1 <;> group
  obtain ⟨rfl,rfl⟩ := u hi hj (mul_left_cancel (mul_right_cancel eq))
  exact ⟨rfl,rfl⟩

theorem Marking.move_to (m : Marking A B C p q) (a b c d : G) :
    Marking (move a b A) (move b c B) (move c d C) (a*p*c⁻¹) (a*q*c⁻¹) := by
  refine ⟨m.first.move_to a b c d,m.second.move_to a b c d,?_,?_,?_⟩
  · rw [move_rows,move_card,m.left]
  · rw [move_rows,move_card,m.right]
  · rw [move_rows,move_rows,disjoint_left]
    intro t ht kt
    obtain ⟨i,hi,rfl⟩ := mem_move.mp ht
    obtain ⟨j,hj,e⟩ := mem_move.mp kt
    have eq := mul_left_cancel (mul_right_cancel e)
    exact disjoint_left.mp m.disjoint hi (eq ▸ hj)

#print axioms mem_move
#print axioms move_card
#print axioms move_inv
#print axioms move_mul
#print axioms move_rows
#print axioms move_bad
#print axioms Active.move_to
#print axioms Marking.move_to

/-- Both cuts of a bad grid and the original sizes. -/
structure MarkedGrid (A B C : Finset G) (p q r s : G) : Prop where
  bad : ¬ Triple A B C
  rows : #A = 4
  middle : #B = 3
  cols : #C = 5
  left : Marking A B C p q
  right : Marking C⁻¹ B⁻¹ A⁻¹ r s

theorem MarkedGrid.move_to (g : MarkedGrid A B C p q r s) (a b c d : G) :
    MarkedGrid (move a b A) (move b c B) (move c d C)
      (a*p*c⁻¹) (a*q*c⁻¹) (d*r*b⁻¹) (d*s*b⁻¹) := by
  refine ⟨move_bad g.bad a b c d,by rw [move_card,g.rows],by rw [move_card,g.middle],
    by rw [move_card,g.cols],g.left.move_to a b c d,?_⟩
  rw [move_inv,move_inv,move_inv]
  exact g.right.move_to d c b a

theorem Marking.fifth (d : Marking A B C p q) (ca : #A = 5) :
    ∃ t, A = insert t (rowSet A B p ∪ rowSet A B q) := by
  let V := rowSet A B p ∪ rowSet A B q
  have vs : V ⊆ A := union_subset rowSet_subset rowSet_subset
  have vc : #V = 4 := by
    unfold V
    rw [card_union_of_disjoint d.disjoint,d.left,d.right]
  have size : #(A \ V) = 1 := by rw [card_sdiff_of_subset vs,vc,ca]
  obtain ⟨t,eq⟩ := card_eq_one.mp size
  have u := sdiff_union_of_subset vs
  rw [eq,singleton_union] at u
  exact ⟨t,u.symm⟩

/-- In each shape the first occurrences of the two marked prefixes
are 1 and u. At the reversed cut they are h⁻¹ and (l*v)⁻¹. -/
def MarkedWords (x y z h l u v w : G) : Prop :=
  MarkedGrid {1,x⁻¹,u,u*z⁻¹} {1,x,y} {1,y⁻¹*h,v,y⁻¹*l*v,w} 1 u h⁻¹ (l*v)⁻¹

theorem Arrangement.normalize (desc : Arrangement A B C o x y z h l)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    ∃ u v w, MarkedWords (x*o⁻¹) (y*o⁻¹) (z*o⁻¹) (h*o⁻¹) (l*o⁻¹) u v w := by
  obtain ⟨p,q,d,ep,eq⟩ := desc.left
  obtain ⟨r,s,f,er,es⟩ := desc.right
  have grid : MarkedGrid A B C p q r s := ⟨bad,ca,cb,cc,d,f⟩
  obtain ⟨a,_,ap,rows⟩ := ep.rows d.left
  obtain ⟨b,_,bq,rows'⟩ := eq.rows d.right
  obtain ⟨c,_,cr,cols⟩ := er.rows f.left
  obtain ⟨g,_,gs,cols'⟩ := es.rows f.right
  obtain ⟨t,ci⟩ := f.fifth (by rw [card_inv,cc])
  let u := a⁻¹*b
  let D := o*c⁻¹
  let v := (D*g*o⁻¹)⁻¹
  let w := (D*t*o⁻¹)⁻¹
  have left : move a⁻¹ 1 A = {1,(x*o⁻¹)⁻¹,u,u*(z*o⁻¹)⁻¹} := by
    have ae : A = {a,a*o*x⁻¹,b,b*o*z⁻¹} := by
      rw [← d.partition ca,rows,rows']
      ext i
      simp only [mem_insert,mem_union,mem_singleton]
      tauto
    simp only [move,ae,image_insert,image_singleton,inv_one,mul_one]
    have ax : a⁻¹*(a*o*x⁻¹) = (x*o⁻¹)⁻¹ := by group
    have bz : a⁻¹*(b*o*z⁻¹) = u*(z*o⁻¹)⁻¹ := by unfold u; group
    rw [ax,bz,inv_mul_cancel]
  have mid : move 1 o B = {1,x*o⁻¹,y*o⁻¹} := by simp [move,desc.letters]
  have right : move o D C = {1,(y*o⁻¹)⁻¹*(h*o⁻¹),v,(y*o⁻¹)⁻¹*(l*o⁻¹)*v,w} := by
    have ce : C⁻¹ = {c,c*h⁻¹*y,g,g*l⁻¹*y,t} := by
      rw [ci,cols,cols',inv_inv]
      ext i
      simp only [mem_insert,mem_singleton,mem_union]
      tauto
    apply inv_injective
    rw [move_inv,ce]
    simp only [move,image_insert,image_singleton,inv_insert,inv_singleton,inv_one]
    have dc : D*c*o⁻¹ = 1 := by unfold D; group
    have dh : D*(c*h⁻¹*y)*o⁻¹ = ((y*o⁻¹)⁻¹*(h*o⁻¹))⁻¹ := by unfold D; group
    have dl : D*(g*l⁻¹*y)*o⁻¹ = ((y*o⁻¹)⁻¹*(l*o⁻¹)*v)⁻¹ := by unfold v D; group
    simp only [dc,dh,dl,v,w,inv_inv]
  have hp : a⁻¹*p*o⁻¹ = 1 := by rw [← ap]; group
  have hq : a⁻¹*q*o⁻¹ = u := by rw [← bq]; unfold u; group
  have hr : D*r*(1 : G)⁻¹ = (h*o⁻¹)⁻¹ := by rw [← cr]; unfold D; group
  have hs : D*s*(1 : G)⁻¹ = (l*o⁻¹*v)⁻¹ := by rw [← gs]; unfold v D; group
  have result := grid.move_to a⁻¹ 1 o D
  rw [left,mid,right,hp,hq,hr,hs] at result
  exact ⟨u,v,w,result⟩

#print axioms MarkedGrid.move_to
#print axioms Marking.fifth
#print axioms Arrangement.normalize

/-- An explicit, kernel-checked reduction of (4,3,5) to the three
normalized grids indexed by 71, 72, 85 in the SAT search. -/
theorem normal_forms_435 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    ∃ x y u v w : G, MarkedWords x y x 1 1 u v w ∨
      MarkedWords x y x 1 x u v w ∨ MarkedWords x y y x x u v w := by
  obtain ⟨o,x,y,z,h,l,ch,desc⟩ := three_markings h2 bad ca cb cc
  obtain ⟨u,v,w,g⟩ := desc.normalize bad ca cb cc
  refine ⟨x*o⁻¹,y*o⁻¹,u,v,w,?_⟩
  rcases ch with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · left; simpa using g
  · right; left; simpa using g
  · exact .inr (.inr g)

#print axioms normal_forms_435

end Kourovka.«20.12»

/-!
## A reduction in the source problem's ordered coordinates

The three exclusions are explicit hypotheses. Their separate SAT
verification is not part of the Lean theorem.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

omit [DecidableEq G] in
theorem Triple.ordered {V : Fin 3 → Finset G} (t : Triple (V 0) (V 1) (V 2)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g := by
  obtain ⟨x,hx,y,hy,z,hz,u⟩ := t
  let a : Fin 3 → G := ![x,y,z]
  refine ⟨x*y*z,a,⟨?_,by simp [a,List.ofFn_succ,mul_assoc]⟩,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · rintro w ⟨hw,e⟩
    obtain ⟨h,k,l⟩ := u _ (hw 0) _ (hw 1) _ (hw 2)
      (by simpa [List.ofFn_succ,mul_assoc] using e)
    funext i
    fin_cases i
    · exact h
    · exact k
    · exact l

/-- Conditional on precisely the three normalized grid refutations,
the source conclusion follows for both orientations. -/
theorem reduce_435 (h2 : HasUniqueNProd 2 G)
    (case71 : ∀ x y u v w : G, ¬ MarkedWords x y x 1 1 u v w)
    (case72 : ∀ x y u v w : G, ¬ MarkedWords x y x 1 x u v w)
    (case85 : ∀ x y u v w : G, ¬ MarkedWords x y y x x u v w)
    (V : Fin 3 → Finset G) (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g := by
  have forward {A B C : Finset G} (ha : #A = 4) (hb : #B = 3) (hc : #C = 5) :
      Triple A B C := by
    by_contra bad
    obtain ⟨x,y,u,v,w,h|h|h⟩ := normal_forms_435 h2 bad ha hb hc
    · exact case71 _ _ _ _ _ h
    · exact case72 _ _ _ _ _ h
    · exact case85 _ _ _ _ _ h
  apply Triple.ordered
  rcases ends with ⟨ha,hc⟩|⟨ha,hc⟩
  · exact forward ha cb hc
  · exact reverse_triple (forward (by rw [card_inv,hc]) (by rw [card_inv,cb]) (by rw [card_inv,ha]))

#print axioms Triple.ordered
#print axioms reduce_435

end Kourovka.«20.12»
