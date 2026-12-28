/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import contact_budget
public import pair_costs
public import short435

@[expose] public section

/-!
## The only possible extra edge of a mixed marking on at most five last entries
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {c f k l m : G}

theorem MixedRows.collides (d : MixedRows x y u C) (ha : a ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G)) :
    ∃ i ∈ ({1,x,y} : Finset G), Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} (a*i) ∧
      (i = 1 ∨ a = x⁻¹ ∧ i = x ∨ a = u*y⁻¹ ∧ i = y) ∧ (i = 1 → a = 1 ∨ a = u) := by
  have nx := d.grid.xne
  have ny := d.grid.yne
  have p : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 :=
    ⟨1,by simp,1,by simp,x⁻¹,by simp,x,by simp,(inv_ne_one.mpr nx).symm,by simp,by simp⟩
  have diff : u ≠ u*y⁻¹ := fun e => inv_ne_one.mpr ny
    (mul_left_cancel (e.symm.trans (mul_one _).symm))
  have q : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} u :=
    ⟨u,by simp,1,by simp,u*y⁻¹,by simp,y,by simp,diff,by simp,by simp⟩
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with e|e|e|e
  · exact ⟨1,by simp,by simpa [e] using p,.inl rfl,fun _ => .inl e⟩
  · exact ⟨x,by simp,by simpa [e] using p,.inr (.inl ⟨e,rfl⟩),fun h => (nx h).elim⟩
  · exact ⟨1,by simp,by simpa [e] using q,.inl rfl,fun _ => .inr e⟩
  exact ⟨y,by simp,by simpa [e] using q,.inr (.inr ⟨e,rfl⟩),fun h => (ny h).elim⟩

theorem MixedRows.leaf_rows (d : MixedRows x y u C)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u) (size : #C ≤ 5)
    (mr : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} t) (p : t ≠ 1) (q : t ≠ u) :
    Available {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 ∧ Available {1,x⁻¹,u,u*y⁻¹} {1,x,y} C u := by
  obtain ⟨a,b,ab,ha,hb⟩ := two_available d.up d.bad d.full d.size d.last
  have only := mark.extra_available d.bad d.full d.size mr p q ha hb ab
  obtain ⟨i,hi,ri,ai,av⟩ := d.collides ha.1
  obtain ⟨j,hj,rj,bj,bv⟩ := d.collides hb.1
  have same : i = j := by
    by_contra ij
    obtain ⟨k,hk,ki,kj⟩ := third_letter d.size hi hj ij
    have use : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 k ∨ Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} u k := by
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with h|h|h
      · exact .inl ⟨by simp [h],1,by simp,by simp [h]⟩
      · exact .inl ⟨by simp [h],x⁻¹,by simp,by simp [h]⟩
      exact .inr ⟨by simp [h],u*y⁻¹,by simp,by simp [h]⟩
    have n := mark.six_if_split d.up d.bad d.full d.size d.last ha hb only hi hj ij ri rj hk ki kj use
    omega
  have xy := (three_distinct d.size rfl).2.2
  have ii : i = 1 := by grind only
  have aa := av ii
  have bb := bv (same.symm.trans ii)
  rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
  · contradiction
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩
  contradiction

theorem MixedRows.third (d : MixedRows x y u C)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u) (size : #C ≤ 5)
    (mr : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} t) (p : t ≠ 1) (q : t ≠ u) :
    t = x⁻¹*y ∧ t = u*y⁻¹*x ∧ u = (x⁻¹*y)^2 := by
  obtain ⟨l,r⟩ := d.leaf_rows mark size mr p q
  have leaf {a : G} (h : a ∈ rowSet {1,x⁻¹,u,u*y⁻¹} {1,x,y} t) : a = x⁻¹ ∨ a = u*y⁻¹ := by
    have ne : a ≠ 1 := fun e => mark.extra_outside d.bad d.full d.size mr p q l (e ▸ h)
    have nu : a ≠ u := fun e => mark.extra_outside d.bad d.full d.size mr p q r (e ▸ h)
    have ha := rowSet_subset h
    simp only [mem_insert,mem_singleton] at ha
    tauto
  have both : ({x⁻¹,u*y⁻¹} : Finset G) = rowSet {1,x⁻¹,u,u*y⁻¹} {1,x,y} t := by
    symm
    apply eq_of_subset_of_card_le _ ((card_insert_le _ _).trans (by
      rw [card_singleton];exact mr.row_card))
    exact fun _ h => by simpa only [mem_insert,mem_singleton] using leaf h
  obtain ⟨hx,i,hi,ei⟩ := mem_rowSet.mp (show x⁻¹ ∈ rowSet {1,x⁻¹,u,u*y⁻¹} {1,x,y} t by rw [← both];simp)
  obtain ⟨hy,j,hj,ej⟩ := mem_rowSet.mp (show u*y⁻¹ ∈ rowSet {1,x⁻¹,u,u*y⁻¹} {1,x,y} t by rw [← both];simp)
  obtain ⟨nx,ny,xy⟩ := three_distinct d.size rfl
  have ni : i ≠ 1 := by
    intro e
    have nj : j ≠ y := fun k => q (by rw [← ej,k];simp)
    have nz : j ≠ 1 := by
      intro k
      have eq : x⁻¹ = u*y⁻¹ := by simpa [e,k] using ei.trans ej.symm
      exact disjoint_left.mp d.disjoint (by simp : x⁻¹ ∈ _) (by simp [eq])
    have jx : j = x := by simp only [mem_insert,mem_singleton] at hj;tauto
    exact mark.no_consecutive d.up d.bad d.full d.size d.last (by simp) hx hy
      (by simp) (by simp) (by simp) nx ny xy (one_mul _) (inv_mul_cancel _)
      (e ▸ ei) (jx ▸ ej) (by simp)
  have nj : j ≠ 1 := by
    intro e
    have iy : i = y := by
      have ne : i ≠ x := fun k => p (by rw [← ei,k];simp)
      simp only [mem_insert,mem_singleton] at hi
      tauto
    exact mark.symm.no_consecutive d.up d.bad d.full d.size d.last (by simp) hy hx
      (by simp) (by simp) (by simp) ny nx xy.symm (mul_one u) (by simp)
      (e ▸ ej) (iy ▸ ei) (inv_mul_cancel _)
  have ix : i ≠ x := fun k => p (by rw [← ei,k];simp)
  have jy : j ≠ y := fun k => q (by rw [← ej,k];simp)
  simp only [mem_insert,mem_singleton] at hi hj
  rw [show i = y by tauto] at ei
  rw [show j = x by tauto] at ej
  refine ⟨ei.symm,ej.symm,?_⟩
  calc
    u = u*y⁻¹*x*(x⁻¹*y) := by group
    _ = _ := by rw [ej,← ei,pow_two]

#print axioms MixedRows.collides
#print axioms MixedRows.leaf_rows
#print axioms MixedRows.third

end Kourovka.«20.12»

/-!
## Removing the exceptional active prefix by padding the last factor
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {c f k l m : G}

def CompletelyPaired (x y : G) (C : Finset G) : Prop :=
  ∀ c ∈ C, ∃ a ∈ C, ∃ b ∈ C, x*a = y*b ∧ (c = a ∨ c = b)

omit [DecidableEq G] in
theorem CompletelyPaired.ends (h : CompletelyPaired x y C) : PairedEnds x y C :=
  ⟨1,fun _ hc => .inr (h _ hc)⟩

theorem PairedEnds.fill (h : PairedEnds x y C) :
    ∃ D : Finset G, D.Nonempty ∧ #D ≤ 2 ∧ CompletelyPaired x y (C*D) := by
  obtain ⟨w,k⟩ := h
  let z := w⁻¹*y⁻¹*x*w
  let D : Finset G := {1,z}
  refine ⟨D,by simp [D],(card_insert_le _ _).trans (by simp),?_⟩
  intro c hc
  obtain ⟨a,ha,i,hi,rfl⟩ := mem_mul.mp hc
  rcases k a ha with e|⟨p,hp,q,hq,f,m⟩
  · subst a
    refine ⟨w*1,mul_mem_mul ha (by simp [D]),w*z,mul_mem_mul ha (by simp [D]),?_,?_⟩
    · unfold z
      group
    rcases mem_insert.mp hi with s|s
    · exact .inl (by rw [s])
    exact .inr (by rw [mem_singleton.mp s])
  exact ⟨p*i,mul_mem_mul hp hi,q*i,mul_mem_mul hq hi,by rw [← mul_assoc,f,mul_assoc],
    m.imp (congrArg (·*i)) (congrArg (·*i))⟩

theorem CompletelyPaired.not_both (h : CompletelyPaired x y C) (ne : x ≠ y)
    (l : Uses A B p x) (r : Uses A B q y)
    (hc : c ∈ C) (hp : UniqueMul (A*B) C p c) (hq : UniqueMul (A*B) C q c) : False := by
  obtain ⟨a,ha,b,hb,e,m⟩ := h c hc
  rcases m with g|g
  · subst c
    exact ne (l.free_cell hp r.1 hb e.symm).1.symm
  subst c
  exact ne (r.free_cell hq l.1 ha e).1

theorem MixedRows.padded_active (d : MixedRows x y u C)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u) (size : #C ≤ 5)
    (h : CompletelyPaired x y (C*D)) :
    ActiveIn (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) (C*D) {1,u} := by
  intro t ht c hc k
  by_contra miss
  simp only [mem_insert,mem_singleton,not_or] at miss
  have m := multiple_left (bad_right_pad d.bad D) ht hc k
  obtain ⟨i,j,_⟩ := d.third mark size m miss.1 miss.2
  exact h.not_both (three_distinct d.size rfl).2.2
    (p := t) (q := t) ⟨by simp,u*y⁻¹,by simp,j.symm⟩ ⟨by simp,x⁻¹,by simp,i.symm⟩ hc k k

theorem MixedRows.five_private (d : MixedRows x y u C)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u) (size : #C ≤ 5)
    (h : PairedEnds x y C) :
    PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹} := by
  obtain ⟨D,hd,_,cover⟩ := h.fill
  have k : MixedRows x y u (C*D) := ⟨d.up,bad_right_pad d.bad D,d.size,d.last.mul hd⟩
  exact k.private_block cover.ends (d.padded_active mark size cover)

theorem MixedRows.five_free (d : MixedRows x y u C)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u) (size : #C ≤ 5)
    (h : PairedEnds x y C) : Function.Injective (FreeGroup.lift (conjugates u x y)) := by
  obtain ⟨D,hd,_,cover⟩ := h.fill
  obtain ⟨nx,ny,xy⟩ := three_distinct d.size rfl
  have v := (d.padded_active mark size cover).free d.up (bad_right_pad d.bad D)
    (d.last.mul hd) ⟨by simp,1,by simp,by simp⟩
    ⟨by simp,x⁻¹,by simp,by simp⟩ ⟨by simp,u,by simp,by simp⟩
    ⟨by simp,u*y⁻¹,by simp,by simp⟩ ny nx xy.symm
  simpa using v

#print axioms CompletelyPaired.ends
#print axioms PairedEnds.fill
#print axioms CompletelyPaired.not_both
#print axioms MixedRows.padded_active
#print axioms MixedRows.five_private
#print axioms MixedRows.five_free

end Kourovka.«20.12»

/-!
## A center among the five last entries even with an extra repeated prefix
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem ColumnBound.center_pair (p : ColumnBound x y 1 P) (q : ColumnBound x y 1 Q)
    (near : ¬ HalfApart x y y P Q) (lone : ¬ HalfApart x y y P {w}) :
    ∃ e ∈ P, InRange x y 3 (P ∪ Q ∪ {w}) e := by
  have h : ¬ WideGap x y 2 P Q := fun k => near k.halves
  unfold WideGap at h
  push Not at h
  obtain ⟨i,hi,j,hj,k⟩ := h
  have r := p.by_lone (n := 2) (w := w) (fun t => lone t.halves)
  have a : InRange x y 1 P i := fun _ hp => p _ hp i hi
  have b : InRange x y 1 Q j := fun _ hq => q _ hq j hj
  refine ⟨i,hi,((a.widen (by decide : 1 ≤ 3)).join (b.recenter k.symm)).join ?_⟩
  exact fun _ ht => (mem_singleton.mp ht).symm ▸ (r _ hi).symm

theorem MixedRows.tree_center (d : MixedRows x y u C)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u) (size : #C = 5)
    (ends : PairedEnds x y C) (dir : Directions x y)
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) :
    ∃ e ∈ C, InRange x y 3 C e := by
  have p : Paired x y a (ratioPair x y a) := .inr rfl
  have q : Paired x y b (ratioPair x y b) := .inr rfl
  have tree := d.tree dir size (d.five_private mark size.le ends) eq
  rw [eq]
  rcases tree with ⟨lr,l|r⟩|⟨l,r⟩
  · obtain ⟨i,hi,h⟩ := p.diameter.center_pair q.diameter lr l
    exact ⟨i,mem_union_left _ (mem_union_left _ hi),h⟩
  · obtain ⟨i,hi,h⟩ := q.diameter.center_pair p.diameter (fun k => lr k.symm) r
    rw [union_comm (ratioPair x y a)]
    exact ⟨i,mem_union_left _ (mem_union_left _ hi),h⟩
  have left := p.diameter.by_lone (w := w) (n := 2) (fun k => l k.halves)
  have right := q.diameter.by_lone (w := w) (n := 2) (fun k => r k.halves)
  exact ⟨w,by simp,(left.join right).join ((InRange.singleton _ _ _).widen (by decide))⟩

theorem ratio_union (x y v w : G) :
    ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G) = ratioPair x y 1 ∪ ratioPair x y v ∪ {w} := by
  ext i
  simp only [ratioPair,mem_union,mem_insert,mem_singleton,mul_one]
  tauto

theorem center_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    let C : Finset G := {1,y⁻¹*x,v,y⁻¹*x*v,w}
    ∃ e ∈ C, InRange x y 3 C e := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  exact d.tree_center g.left g.cols (paired_85 _ _ _ _) (directions_85 h2 g) (ratio_union _ _ _ _)

theorem tree_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    let P := ratioPair x y 1
    let Q := ratioPair x y v
    (¬ HalfApart x y y P Q ∧ (¬ HalfApart x y y P {w} ∨ ¬ HalfApart x y y Q {w})) ∨
      (¬ HalfApart x y y P {w} ∧ ¬ HalfApart x y y Q {w}) := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  exact d.tree (directions_85 h2 g) g.cols (d.five_private g.left g.cols.le (paired_85 _ _ _ _))
    (ratio_union _ _ _ _)

#print axioms ColumnBound.center_pair
#print axioms MixedRows.tree_center
#print axioms ratio_union
#print axioms center_85
#print axioms tree_85

end Kourovka.«20.12»

/-!
## The cost at one last entry of a second last entry
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {h a b x y : G} {s t v : Alphabet} {M : Multiset Alphabet}

def pointWords :=
  crossWords (halfGrid wx) (loneOnes wx) + crossWords (halfGrid wy) (loneOnes wy)

noncomputable def erasedAt (L B : Finset G) (a b : G) : ℕ :=
  #((L*B*{b}) ∩ singles L B {a})

noncomputable def pointCost (x y a b : G) :=
  erasedAt {1,x⁻¹} {1,x,y} a b + erasedAt {1,y⁻¹} {1,x,y} a b

theorem point_table :
    ∀ t ∈ pointWords.toFinset, t ∈ stencil ∧ (t ≠ 1 →
      pointWords.count t ≤ 3 ∧ (2 ≤ pointWords.count t → t ∈ alphabetB⁻¹ * alphabetB)) := by
  decide +kernel

theorem point_bound (faith : FaithfulOn f stencil) (a b : G) :
    pointCost (f wx) (f wy) a b ≤ hits f (b*a⁻¹) pointWords := by
  have half (z : Alphabet) (hz : z = wx ∨ z = wy) :
      erasedAt {1,(f z)⁻¹} {1,f wx,f wy} a b ≤
        hits f (b*a⁻¹) (crossWords (halfGrid z) (loneOnes z)) := by
    unfold erasedAt
    rw [(lone_chart faith hz a).ones,(lone_chart faith hz b).products]
    exact cross_bound _ _ _ _ _
  rw [pointCost,pointWords,hits_add]
  exact Nat.add_le_add (half _ (.inl rfl)) (half _ (.inr rfl))

theorem Directions.point_cost (dir : Directions x y) (h2 : HasUniqueNProd 2 G) (ne : b ≠ a) :
    pointCost x y a b ≤ 3 ∧ (2 ≤ pointCost x y a b → Reach x y 1 b a) := by
  obtain ⟨f,rfl,rfl,faith⟩ := word_model h2 dir
  have h := point_bound faith a b
  by_cases k : hits f (b*a⁻¹) pointWords = 0
  · exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨t,ht,e⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero k)
  have nt : t ≠ 1 := fun j => ne (mul_inv_eq_one.mp (by rw [← e,j,map_one]))
  obtain ⟨s,v⟩ := point_table _ (Multiset.mem_toFinset.mpr ht)
  rw [← e,hits_at (fun _ p => faith (point_table _ (Multiset.mem_toFinset.mpr p)).1 s)] at h
  refine ⟨h.trans (v nt).1,fun big => ?_⟩
  obtain ⟨k,hk,l,hl,rfl⟩ := mem_mul.mp ((v nt).2 (big.trans h))
  obtain ⟨i,hi,rfl⟩ := mem_inv.mp hk
  have send (z : Alphabet) (m : z ∈ alphabetB) : f z ∈ ({1,f wx,f wy} : Finset G) := by
    simpa only [alphabetB,image_insert,image_singleton,map_one] using mem_image_of_mem f m
  rw [Reach,pow_one,← e,map_mul,map_inv]
  exact ratio_step (send _ hi) (send _ hl)

theorem point_zero (far : ¬ Reach x y 2 b a) : pointCost x y a b = 0 := by
  have gap : WideGap x y 2 {b} {a} := by
    intro i hi j hj
    rwa [mem_singleton.mp hi,mem_singleton.mp hj]
  have zero {L B : Finset G} (h : Disjoint (L*B*{b}) (L*B*{a})) : erasedAt L B a b = 0 := by
    rw [erasedAt,disjoint_iff_inter_eq_empty.mp (Disjoint.mono_right singles_sub h)]
    rfl
  rw [pointCost,zero gap.halves.1,zero gap.halves.2]

#print axioms point_table
#print axioms point_bound
#print axioms Directions.point_cost
#print axioms point_zero

end Kourovka.«20.12»

/-!
## At most two columns can have two immediate neighbors
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {E : Finset G}

noncomputable def neighborsAt (x y : G) (C : Finset G) (n : ℕ) (a : G) : Finset G := by
  classical
  exact (C.erase a).filter (fun b => Reach x y n b a)

theorem mem_neighborsAt : b ∈ neighborsAt x y C n a ↔ b ≠ a ∧ b ∈ C ∧ Reach x y n b a := by
  classical
  simp [neighborsAt,and_assoc]

theorem neighbors_le (a : G) (C : Finset G) :
    neighborsAt x y C n a ⊆ C.erase a := by
  intro b hb
  have ⟨e,k,_⟩ := mem_neighborsAt.mp hb
  exact mem_erase.mpr ⟨e,k⟩

theorem immediate_repeat (ha : a ∈ C) (h : b ∈ neighborsAt x y C 1 a) :
    let D := ({1,x,y} : Finset G)⁻¹
    ∃ t, Multiple C⁻¹ D t ∧ a⁻¹ ∈ rowSet C⁻¹ D t ∧ b⁻¹ ∈ rowSet C⁻¹ D t := by
  obtain ⟨ne,hb,k⟩ := mem_neighborsAt.mp h
  rw [Reach,pow_one] at k
  obtain ⟨i,hi,j,hj,e⟩ := mem_mul.mp k
  obtain ⟨l,hl,rfl⟩ := mem_inv.mp hi
  have eq : b⁻¹*l⁻¹ = a⁻¹*j⁻¹ := by
    rw [show l⁻¹ = b*a⁻¹*j⁻¹ by rw [← e,mul_inv_cancel_right]]
    group
  exact ⟨_,⟨a⁻¹,inv_mem_inv ha,j⁻¹,inv_mem_inv hj,b⁻¹,inv_mem_inv hb,l⁻¹,inv_mem_inv hl,
    inv_injective.ne ne.symm,rfl,eq⟩,
    mem_rowSet.mpr ⟨inv_mem_inv ha,_,inv_mem_inv hj,rfl⟩,
    mem_rowSet.mpr ⟨inv_mem_inv hb,_,inv_mem_inv hl,eq⟩⟩

theorem Marking.pick_pair (m : Marking A B C p q) (a : G) :
    ∃ P : Finset G, a ∈ P ∧ #P ≤ 2 ∧
      (a ∈ rowSet A B p → rowSet A B p ⊆ P) ∧ (a ∈ rowSet A B q → rowSet A B q ⊆ P) := by
  by_cases h : a ∈ rowSet A B p
  · exact ⟨_,h,m.left.le,fun _ => Subset.refl _,fun k =>
      (disjoint_left.mp m.disjoint h k).elim⟩
  by_cases k : a ∈ rowSet A B q
  · exact ⟨_,k,m.right.le,fun j => (h j).elim,fun _ => Subset.refl _⟩
  exact ⟨{a},by simp,by simp,fun j => (h j).elim,fun j => (k j).elim⟩

theorem degree_from_exception (mark : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ A p q)
    (h : #E ≤ 2)
    (extra : ∀ t, Multiple C⁻¹ ({1,x,y} : Finset G)⁻¹ t → t ≠ p → t ≠ q →
      rowSet C⁻¹ ({1,x,y} : Finset G)⁻¹ t ⊆ E) (ha : a ∈ C) :
    #(neighborsAt x y C 1 a) ≤ 2 ∧ (2 ≤ #(neighborsAt x y C 1 a) → a⁻¹ ∈ E) := by
  obtain ⟨P,haP,s,l,r⟩ := mark.pick_pair a⁻¹
  let F := (neighborsAt x y C 1 a)⁻¹
  have count : #F = #(neighborsAt x y C 1 a) := card_inv _
  have sub : ∀ b ∈ F, b ∈ P.erase a⁻¹ ∨ a⁻¹ ∈ E ∧ b ∈ E.erase a⁻¹ := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_inv.mp hb
    have ne := inv_injective.ne (mem_neighborsAt.mp hc).1
    obtain ⟨t,m,i,j⟩ := immediate_repeat ha hc
    by_cases tp : t = p
    · subst t;exact .inl (mem_erase.mpr ⟨ne,l i j⟩)
    by_cases tq : t = q
    · subst t;exact .inl (mem_erase.mpr ⟨ne,r i j⟩)
    exact .inr ⟨extra t m tp tq i,mem_erase.mpr ⟨ne,extra t m tp tq j⟩⟩
  have n := card_erase_of_mem haP
  by_cases k : a⁻¹ ∈ E
  · have e := card_erase_of_mem k
    have u : F ⊆ P.erase a⁻¹ ∪ E.erase a⁻¹ :=
      fun b hb => mem_union.mpr ((sub b hb).imp_right And.right)
    have v := (card_le_card u).trans (card_union_le _ _)
    exact ⟨by omega,fun _ => k⟩
  have v : #F ≤ #(P.erase a⁻¹) :=
    card_le_card (fun b hb => (sub b hb).resolve_right (fun e => k e.1))
  exact ⟨by omega,fun _ => by omega⟩

#print axioms mem_neighborsAt
#print axioms neighbors_le
#print axioms immediate_repeat
#print axioms Marking.pick_pair
#print axioms degree_from_exception

end Kourovka.«20.12»

/-!
## A central column of degree at most one, or a missing distance-two contact
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem MixedRows.letter_holes (d : MixedRows x y u C)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u) :
    Omitted {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 y ∧ Omitted {1,x⁻¹,u,u*y⁻¹} {1,x,y} u x := by
  obtain ⟨i,hi⟩ := omitted_of_double d.size mark.left
  obtain ⟨j,hj⟩ := omitted_of_double d.size mark.right
  have nz : 1 ≠ i := (hi.2 1 (by simp)).mp ⟨1,by simp,one_mul _⟩
  have nx : x ≠ i := (hi.2 x (by simp)).mp ⟨x⁻¹,by simp,inv_mul_cancel _⟩
  have nk : 1 ≠ j := (hj.2 1 (by simp)).mp ⟨u,by simp,mul_one _⟩
  have ny : y ≠ j := (hj.2 y (by simp)).mp ⟨u*y⁻¹,by simp,by simp⟩
  have t := hi.1
  have s := hj.1
  simp only [mem_insert,mem_singleton] at t s
  have r : i = y := by grind only
  have q : j = x := by grind only
  exact ⟨r ▸ hi,q ▸ hj⟩

theorem MixedRows.degree_cover (d : MixedRows x y u C) (size : #C = 5)
    (mark : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u)
    (other : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ p q) :
    ∃ E : Finset G, #E ≤ 2 ∧ ∀ a ∈ C, #(neighborsAt x y C 1 a) ≤ 2 ∧
      (2 ≤ #(neighborsAt x y C 1 a) → a ∈ E) := by
  classical
  let B := ({1,x,y} : Finset G)⁻¹
  let E := (C⁻¹).filter fun z => ∃ t, Multiple C⁻¹ B t ∧ t ≠ p ∧ t ≠ q ∧ z ∈ rowSet C⁻¹ B t
  obtain ⟨l,r⟩ := d.letter_holes mark
  have bound := mark.opposite_bound d.up d.bad d.full d.size d.last l r
    (three_distinct d.size rfl).2.2.symm other (K := E) (fun _ h => (mem_filter.mp h).2)
  have n : #E ≤ 2 := by omega
  refine ⟨E⁻¹,by rw [card_inv];exact n,?_⟩
  intro a ha
  obtain ⟨k,t⟩ := degree_from_exception other n (by
    intro t m tp tq b hb
    exact mem_filter.mpr ⟨rowSet_subset hb,_,m,tp,tq,hb⟩) ha
  exact ⟨k,fun h => by rw [mem_inv'];exact t h⟩

theorem sparse_center (size : #C = 5) (center : ∃ a ∈ C, InRange x y 3 C a)
    (sparse : ∃ E : Finset G, #E ≤ 2 ∧ ∀ a ∈ C, #(neighborsAt x y C 1 a) ≤ 2 ∧
      (2 ≤ #(neighborsAt x y C 1 a) → a ∈ E)) :
    ∃ a ∈ C, InRange x y 3 C a ∧
      #(neighborsAt x y C 2 a) + 2 * #(neighborsAt x y C 1 a) < 8 := by
  obtain ⟨a,ha,ra⟩ := center
  obtain ⟨E,n,s⟩ := sparse
  by_contra! high
  have thick (b : G) (hb : b ∈ C) (rb : InRange x y 3 C b) :
      b ∈ E ∧ #(neighborsAt x y C 1 b) = 2 ∧ InRange x y 2 C b := by
    have v := high b hb rb
    have le := card_le_card (neighbors_le (x := x) (y := y) (n := 2) b C)
    have e := card_erase_of_mem hb
    obtain ⟨h,k⟩ := s b hb
    refine ⟨k (by omega),by omega,?_⟩
    have eq : neighborsAt x y C 2 b = C.erase b :=
      eq_of_subset_of_card_le (neighbors_le _ _) (by omega)
    intro t ht
    by_cases tb : t = b
    · rw [tb];exact Reach.refl _
    exact (mem_neighborsAt.mp (eq.symm ▸ mem_erase.mpr ⟨tb,ht⟩)).2.2
  obtain ⟨m,k,v⟩ := thick a ha ra
  have sub : neighborsAt x y C 1 a ⊆ E.erase a := by
    intro b hb
    obtain ⟨ne,hc,p⟩ := mem_neighborsAt.mp hb
    exact mem_erase.mpr ⟨ne,(thick b hc (v.recenter p.symm)).1⟩
  have le := card_le_card sub
  rw [card_erase_of_mem m] at le
  omega

#print axioms MixedRows.letter_holes
#print axioms MixedRows.degree_cover
#print axioms sparse_center

end Kourovka.«20.12»

/-!
## A sparse center forces a short row translation
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem erased_sum (sub : singles L B {a} ⊆ L*B*(C.erase a)) :
    #(singles L B {a}) ≤ ∑ b ∈ C.erase a, erasedAt L B a b := by
  let F := fun b => L*B*({b} : Finset G) ∩ singles L B {a}
  have inc : singles L B {a} ⊆ (C.erase a).biUnion F := by
    intro p hp
    obtain ⟨i,hi,b,hb,k⟩ := mem_mul.mp (sub hp)
    exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨mem_mul.mpr ⟨i,hi,b,by simp,k⟩,hp⟩⟩
  exact (card_le_card inc).trans card_biUnion_le

theorem MixedRows.erased_center (d : MixedRows x y u C) (ha : a ∈ C) (h : InRange x y n C a)
    (far : ¬ Reach x y (1+(n+1)) u 1) :
    singles {1,x⁻¹} {1,x,y} {a} ⊆ ({1,x⁻¹} : Finset G)*{1,x,y}*(C.erase a) := by
  intro p hp
  by_contra out
  have k := mem_singles.mp hp
  have all : SingleAt {1,x⁻¹} {1,x,y} C p := by
    apply k.extend (singleton_subset_iff.mpr ha)
    intro i hi c hc e
    by_contra m
    exact out (mem_mul.mpr ⟨i,hi,c,mem_erase.mpr ⟨fun f => m (mem_singleton.mpr f),hc⟩,e⟩)
  obtain ⟨i,hi,c,hc,e⟩ := mem_mul.mp k.mem
  rw [mem_singleton.mp hc] at e
  obtain ⟨j,hj,b,hb,f⟩ := mem_mul.mp (d.cross all)
  have left : Reach x y 1 i 1 := half_step (by simp) hi
  have right : Reach x y 1 j 1 := half_step (by simp) hj
  have mid : Reach x y n (a*b⁻¹) 1 := reach_unit.mpr (by have v := (h _ hb).symm; rwa [Reach] at v)
  have eq : u = i*(a*b⁻¹*j⁻¹) := by
    rw [mul_assoc,← mul_inv_rev,← mul_assoc,e,f]
    group
  exact far (eq.symm ▸ left.put (mid.put right.inv))

theorem MixedRows.erased_all (d : MixedRows x y u C) (dir : Directions x y)
    (ha : a ∈ C) (h : InRange x y n C a) (far : ¬ Reach x y (1+(n+1)) u 1) :
    8 ≤ ∑ b ∈ C.erase a, pointCost x y a b := by
  have l := erased_sum (d.erased_center ha h far)
  have r := erased_sum (d.swap.erased_center ha
    (show InRange y x n C a from fun b hb => (h b hb).swap)
    (fun k => far (by simpa using k.swap.inv)))
  rw [show ({1,y,x} : Finset G) = {1,x,y} by ext t;simp [or_comm]] at r
  obtain ⟨_,i,_,j⟩ := dir.counts d.up a
  rw [i] at l
  rw [j] at r
  unfold pointCost
  rw [sum_add_distrib]
  exact Nat.add_le_add l r

theorem Directions.point_sum (d : Directions x y) (h2 : HasUniqueNProd 2 G) (C : Finset G) (a : G) :
    ∑ b ∈ C.erase a, pointCost x y a b ≤
      #(neighborsAt x y C 2 a) + 2 * #(neighborsAt x y C 1 a) := by
  classical
  have s (i : ℕ) : #(neighborsAt x y C i a) =
      ∑ b ∈ C.erase a, if Reach x y i b a then 1 else 0 := by
    rw [neighborsAt,sum_boole,Nat.cast_id]
  rw [s,s,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  obtain ⟨k,f⟩ := d.point_cost h2 (mem_erase.mp hb).1
  by_cases t : Reach x y 2 b a
  · by_cases e : Reach x y 1 b a
    · simp [t,e];omega
    have le : ¬ 2 ≤ pointCost x y a b := fun w => e (f w)
    simp [t,e];omega
  rw [point_zero t]
  omega

theorem five_steps_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Reach x y 5 u 1 := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  obtain ⟨a,ha,c,lt⟩ := sparse_center g.cols (center_85 h2 g) (d.degree_cover g.cols g.left g.right)
  have k := directions_85 h2 g
  by_contra far
  exact lt.not_ge ((d.erased_all k ha c far).trans (k.point_sum h2 _ _))

#print axioms erased_sum
#print axioms MixedRows.erased_center
#print axioms MixedRows.erased_all
#print axioms Directions.point_sum
#print axioms five_steps_85

end Kourovka.«20.12»

/-!
## Short words, relations and a free pair in the internal mixed grid
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem five_word_bound_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    u ∈ ratioSteps x y ^ 5 ∧ v ∈ ratioSteps x y ^ 6 ∧ w ∈ ratioSteps x y ^ 6 ∧
    Function.Injective (FreeGroup.lift (conjugates u x y)) := by
  obtain ⟨_,_,center⟩ := center_85 h2 g
  have h := center.diameter (by decide : 3+3 ≤ 6)
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  exact ⟨reach_unit.mp (five_steps_85 h2 g),reach_unit.mp (h v (by simp) 1 (by simp)),
    reach_unit.mp (h w (by simp) 1 (by simp)),d.five_free g.left g.cols.le (paired_85 _ _ _ _)⟩

theorem seven_ball_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Fitted x y 7 := by
  obtain ⟨e,_,c⟩ := center_85 h2 g
  have near := (five_steps_85 h2 g).mono (by decide : 5 ≤ 3+3)
  obtain ⟨t,k⟩ := fit_rows (r := 3) (z := y) near (by simp) c (by decide : 3+1+3 ≤ 7) (by decide)
  have bad := move_bad g.bad t 1 1 e
  rw [show move 1 1 ({1,x,y} : Finset G) = {1,x,y} by simp [move]] at bad
  exact ⟨h2,g.middle,_,_,bad,(move_card _ _ _).trans g.rows,
    card_pos.mp (by rw [move_card,g.cols];decide),k⟩

theorem five_table_85 {H : Type*} [Group H] [DecidableEq H] {f : G → H}
    (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (h3 : HasUniqueNProd 3 H) (l : TableMap (ratioSteps x y ^ 5) f) : f x = 1 ∧ f y = 1 :=
  (seven_ball_85 h2 g).table (by decide : 7+7 ≤ 5+5+5) h3 l

theorem determinant_85_tight (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    ∃ a b c d : ℤ, ExpWord x y 14 a b ∧ ExpWord x y 14 c d ∧
      1 ≤ a*d-b*c ∧ a*d-b*c ≤ 196 := (seven_ball_85 h2 g).determinant

theorem abelianization_85_tight (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Finite (Group.Abelianization (middleGroup x y)) ∧
      Nat.card (Group.Abelianization (middleGroup x y)) ≤ 196 :=
  (seven_ball_85 h2 g).abelian_quotient Group.Abelianization.of (Group.Abelianization.surjective_of _)

#print axioms five_word_bound_85
#print axioms seven_ball_85
#print axioms five_table_85
#print axioms determinant_85_tight
#print axioms abelianization_85_tight

end Kourovka.«20.12»
