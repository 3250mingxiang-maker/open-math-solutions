/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import single_tables

@[expose] public section

/-!
## Counting the two kinds of suffix collisions
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u a t p q : G} {C B A W Z : Finset G}

def doubleEnds (x y : G) (C : Finset G) : Finset G :=
  C.image (x*·) ∩ C.image (y*·)

def otherEnds (x y : G) (C : Finset G) : Finset G :=
  C ∩ (C.image (x*·) ∪ C.image (y*·))

theorem double_hit (ha : a ∈ C) (hb : y⁻¹*x*a ∈ C) :
    x*a ∈ doubleEnds x y C :=
  mem_inter.mpr ⟨mem_image_of_mem _ ha,mem_image.mpr ⟨_,hb,by group⟩⟩

theorem double_sub : doubleEnds x y C ⊆ ({1,x,y} : Finset G)*C := by
  intro t ht
  obtain ⟨z,hz,e⟩ := mem_image.mp (mem_inter.mp ht).1
  exact mem_mul.mpr ⟨x,by simp,z,hz,e⟩

theorem suffix_account (x y : G) (C : Finset G) :
    #(({1,x,y} : Finset G)*C) + #(doubleEnds x y C) + #(otherEnds x y C) = 3*#C := by
  have eq : ({1,x,y} : Finset G)*C = C ∪ (C.image (x*·) ∪ C.image (y*·)) := by
    ext t
    simp only [mem_mul,mem_insert,mem_singleton,mem_union,mem_image]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      rcases ha with rfl|rfl|rfl
      · exact .inl (by simpa)
      · exact .inr (.inl ⟨_,hb,rfl⟩)
      exact .inr (.inr ⟨_,hb,rfl⟩)
    rintro (h|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
    · exact ⟨1,.inl rfl,_,h,one_mul _⟩
    · exact ⟨x,.inr (.inl rfl),_,ha,rfl⟩
    exact ⟨y,.inr (.inr rfl),_,ha,rfl⟩
  have n (z : G) : #(C.image (z*·)) = #C :=
    card_image_of_injective _ (fun _ _ => mul_left_cancel)
  have first := card_union_add_card_inter C (C.image (x*·) ∪ C.image (y*·))
  have second := card_union_add_card_inter (C.image (x*·)) (C.image (y*·))
  rw [n,n] at second
  rw [eq,doubleEnds,otherEnds]
  omega

theorem no_other_rep (none : otherEnds x y C = ∅) (h : Multiple {1,x,y} C t) :
    t ∈ doubleEnds x y C := by
  obtain ⟨i,hi,a,ha,j,hj,b,hb,ne,e,f⟩ := h
  have neq {l k a b : G} (ha : a ∈ C) (hb : b ∈ C) (hk : k ∈ ({1,x,y} : Finset G)) (lk : l ≠ k)
      (hl : l*a = t) (hm : k*b = t) : l ≠ 1 := by
    rintro rfl
    rw [one_mul] at hl
    have hit : t ∈ otherEnds x y C := by
      refine mem_inter.mpr ⟨hl ▸ ha,mem_union.mpr ?_⟩
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · contradiction
      · exact .inl (mem_image.mpr ⟨b,hb,hm⟩)
      exact .inr (mem_image.mpr ⟨b,hb,hm⟩)
    rw [none] at hit
    exact notMem_empty _ hit
  have ni := neq ha hb hj ne e f
  have nj := neq hb ha hi ne.symm f e
  simp only [mem_insert,mem_singleton] at hi hj
  have or : (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by grind only
  rcases or with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact mem_inter.mpr ⟨mem_image.mpr ⟨_,ha,e⟩,mem_image.mpr ⟨_,hb,f⟩⟩
  exact mem_inter.mpr ⟨mem_image.mpr ⟨_,hb,f⟩,mem_image.mpr ⟨_,ha,e⟩⟩

theorem MixedRows.only_ends (d : MixedRows x y u C)
    (none : otherEnds x y C = ∅) (ha : a ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G))
    (ht : t ∈ ({1,x,y} : Finset G)*C) (hit : UniqueMul {1,x⁻¹,u,u*y⁻¹} (({1,x,y} : Finset G)*C) a t) :
    t ∈ doubleEnds x y C ∧ (a = 1 ∨ a = u) := by
  obtain ⟨i,hi,p,hp,j,hj,q,hq,ne,e,f,_⟩ := two_columns d.bad ha ht hit
  have r := no_other_rep none ⟨i,hi,p,hp,j,hj,q,hq,ne,e,f⟩
  refine ⟨r,?_⟩
  obtain ⟨v,hv,k⟩ := mem_image.mp (mem_inter.mp r).1
  obtain ⟨w,hw,l⟩ := mem_image.mp (mem_inter.mp r).2
  have rb (c : G) (hc : c ∈ C) : c ∈ ({1,x,y} : Finset G)*C :=
    mem_mul.mpr ⟨1,by simp,c,hc,one_mul _⟩
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with h|h|h|h
  · exact .inl h
  · exact .inl (hit (show (1:G) ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) by simp)
      (rb v hv) (by rw [h,← k];group)).1.symm
  · exact .inr h
  exact .inr (hit (show u ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) by simp)
    (rb w hw) (by rw [h,← l];group)).1.symm

#print axioms double_hit
#print axioms double_sub
#print axioms suffix_account
#print axioms no_other_rep
#print axioms MixedRows.only_ends

end Kourovka.«20.12»

/-!
## Protected suffixes in the mixed rows with no collisions at the unit letter
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u a b t : G} {C W Z A B : Finset G}

def Guarded (A T W : Finset G) (a : G) : Prop := ∀ t ∈ W, UniqueMul A T a t

theorem MixedRows.both_ends (d : MixedRows x y u C) (none : otherEnds x y C = ∅) :
    ∃ W ⊆ doubleEnds x y C, 4 ≤ #W + #(doubleEnds x y C) ∧
      Guarded {1,x⁻¹,u,u*y⁻¹} ({1,x,y}*C) W 1 ∧ Guarded {1,x⁻¹,u,u*y⁻¹} ({1,x,y}*C) W u := by
  let A : Finset G := {1,x⁻¹,u,u*y⁻¹}
  let B : Finset G := {1,x,y}
  have only : ∀ z, Available A B C z → z = 1 ∨ z = u := by
    rintro z ⟨hz,s,hs,k⟩
    exact (d.only_ends none hz hs k).2
  obtain ⟨a,b,ab,ha,hb⟩ := two_available d.up d.bad d.full d.size d.last
  have va := only a ha
  have vb := only b hb
  have both : Available A B C 1 ∧ Available A B C u := by
    change Available A B C a at ha
    change Available A B C b at hb
    grind only
  have mp : Multiple A B (1*1) :=
    ⟨1,by simp [A],1,by simp [B],x⁻¹,by simp [A],x,by simp [B],
      (inv_ne_one.mpr d.grid.xne).symm,rfl,by simp⟩
  have mq : Multiple A B (u*1) := by
    have diff : u ≠ u*y⁻¹ := fun e => inv_ne_one.mpr d.grid.yne
      (mul_left_cancel (e.symm.trans (mul_one _).symm))
    exact ⟨u,by simp [A],1,by simp [B],u*y⁻¹,by simp [A],y,by simp [B],diff,rfl,by simp⟩
  have supply {i j : G} (v : Available A B C i) (hj : j ∈ A)
      (two : ∀ z, Available A B C z → z = i ∨ z = j) (r : Multiple A B (j*1)) :
      ∃ U ⊆ doubleEnds x y C, #U = 2 ∧ Guarded A (B*C) U i := by
    obtain ⟨s,hs,t,ht,ne,k,l⟩ :=
      two_suffixes d.up d.bad d.size v hj two (by simp) r
    refine ⟨{s,t},?_,by simp [ne],?_⟩
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨(d.only_ends none v.1 hs k).1,(d.only_ends none v.1 ht l).1⟩
    intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact k
    exact l
  obtain ⟨U,su,cu,lu⟩ := supply both.1 both.2.1 only mq
  obtain ⟨V,sv,cv,lv⟩ := supply both.2 both.1.1 (fun z hz => (only z hz).symm) mp
  refine ⟨U ∩ V,Subset.trans inter_subset_left su,?_,
    fun _ h => lu _ (mem_inter.mp h).1,fun _ h => lv _ (mem_inter.mp h).2⟩
  have e := card_union_add_card_inter U V
  have k := card_le_card (union_subset su sv)
  omega

theorem Guarded.miss (g : Guarded A B W a) (sub : Z ⊆ A) (ne : a ∉ Z)
    (ht : t ∈ W) : a*t ∉ Z*B := by
  intro h
  obtain ⟨b,hb,s,hs,e⟩ := mem_mul.mp h
  exact ne ((g t ht (sub hb) hs e).1 ▸ hb)

variable {L R T D : Finset G}

theorem Guarded.shrink (g : Guarded A T W a) (ha : a ∈ L) (sep : Disjoint L R)
    (eq : A = L ∪ R) (sub : W ⊆ T)
    (move : ∀ t ∈ W, ∀ b ∈ L, b ≠ a → ∃ z ∈ T, b*t = a*z) :
    L*T ∩ (R*T) ⊆ L*(T \ W) := by
  intro p hp
  obtain ⟨b,hb,t,ht,rfl⟩ := mem_mul.mp (mem_inter.mp hp).1
  by_cases h : t ∈ W
  · have ne : b ≠ a := by
      rintro rfl
      exact g.miss (by rw [eq];exact subset_union_right) (disjoint_left.mp sep ha)
        h (mem_inter.mp hp).2
    obtain ⟨z,hz,e⟩ := move _ h _ hb ne
    have out : z ∉ W := fun w => ne (g z w (by rw [eq]; exact mem_union_left _ hb) (sub h) e).1
    exact mem_mul.mpr ⟨a,ha,z,mem_sdiff.mpr ⟨hz,out⟩,e.symm⟩
  exact mem_mul.mpr ⟨b,hb,t,mem_sdiff.mpr ⟨ht,h⟩,rfl⟩

theorem PrivateBlock.remove (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (sub : W ⊆ T) (hit : D ⊆ L*T ∩ (R*T)) (ha : a ∈ L) (hb : b ∈ R)
    (ga : Guarded A T W a) (gb : Guarded A T W b)
    (l : ∀ t ∈ W, ∀ i ∈ L, i ≠ a → ∃ z ∈ T, i*t = a*z)
    (r : ∀ t ∈ W, ∀ i ∈ R, i ≠ b → ∃ z ∈ T, i*t = b*z)
    (nt : #W < #T) : #D + #W < #T := by
  have size := card_sdiff_of_subset sub
  have n : (T \ W).Nonempty := card_pos.mp (by omega)
  have left := Subset.trans hit (ga.shrink ha sep eq sub l)
  have right := gb.shrink hb sep.symm (eq.trans (union_comm _ _)) sub r
  rw [inter_comm] at right
  have le := pr.bound (by rw [eq];exact subset_union_left) (by rw [eq];exact subset_union_right)
    sep n left (Subset.trans hit right)
  omega

theorem MixedRows.five_saved (d : MixedRows x y u C) (none : otherEnds x y C = ∅)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    #(singles {1,x⁻¹} {1,x,y} C) + 5 ≤ 3 * #C := by
  obtain ⟨W,inc,gu,ga,gb⟩ := d.both_ends none
  let T := ({1,x,y} : Finset G)*C
  have sub : W ⊆ T := Subset.trans inc double_sub
  have lt : #W < #T := by
    obtain ⟨c,hc⟩ := d.last
    apply card_lt_card
    refine ⟨sub,fun r => ?_⟩
    have k : c ∈ T := mem_mul.mpr ⟨1,by simp,c,hc,one_mul _⟩
    have v : c ∈ otherEnds x y C := mem_inter.mpr ⟨hc,mem_union_left _ (mem_inter.mp (inc (r k))).1⟩
    rw [none] at v
    exact notMem_empty _ v
  have h : #(singles {1,x⁻¹} {1,x,y} C) + #W < #T := by
    apply pr.remove (MixedRows.parts x y u) d.disjoint sub
      (fun _ k => (mem_singles.mp k).both d.bad (MixedRows.parts x y u))
      (by simp) (by simp) ga gb _ _ lt
    · intro t ht i hi ne
      obtain ⟨a,ha,f⟩ := mem_image.mp (mem_inter.mp (inc ht)).1
      have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ne)
      exact ⟨a,mem_mul.mpr ⟨1,by simp,a,ha,one_mul _⟩,by rw [e,← f]; group⟩
    intro t ht i hi ne
    obtain ⟨a,ha,f⟩ := mem_image.mp (mem_inter.mp (inc ht)).2
    have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ne)
    exact ⟨a,mem_mul.mpr ⟨1,by simp,a,ha,one_mul _⟩,by rw [e,← f]; group⟩
  have count := suffix_account x y C
  unfold T at h
  omega

#print axioms MixedRows.both_ends
#print axioms Guarded.miss
#print axioms Guarded.shrink
#print axioms PrivateBlock.remove
#print axioms MixedRows.five_saved

end Kourovka.«20.12»

/-!
## A strengthened contact bound for mixed rows and a separated pair
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {x y u a b t : G} {C P Q L B : Finset G}

theorem MixedRows.singles_saved (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    #(singles {1,x⁻¹} {1,x,y} C) + min 5 (#(doubleEnds x y C)+2) ≤ 3*#C := by
  rcases (otherEnds x y C).eq_empty_or_nonempty with none|e
  · have le := d.five_saved none pr
    omega
  have count := suffix_account x y C
  have pos := card_pos.mpr e
  have le := pr.singles d.bad (MixedRows.parts x y u) d.disjoint (by simp) d.last
    (S := singles {1,x⁻¹} {1,x,y} C) (fun _ h => mem_singles.mp h)
  omega

theorem MixedRows.sum_from_active (d : MixedRows x y u C) (ends : PairedEnds x y C)
    (left : ActiveIn (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C {1,u})
    (right : ActiveIn (({1,y⁻¹,u⁻¹,u⁻¹*x⁻¹} : Finset G)*{1,y,x}) C {1,u⁻¹}) :
    totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C + 2*min 5 (#(doubleEnds x y C)+2) ≤ 6*#C := by
  have l := d.singles_saved (d.private_block ends left)
  have r := d.swap.singles_saved (d.swap.private_block ends.swap right)
  have flip : ({1,y,x} : Finset G) = {1,x,y} := by ext t;simp [or_comm]
  have eq : doubleEnds y x C = doubleEnds x y C := inter_comm _ _
  rw [flip,eq] at r
  unfold totalSingles
  omega

theorem MixedRows.sum_saved (d : MixedRows x y u C) (ends : PairedEnds x y C)
    (hx : x ∈ J) (hy : y ∈ J) (out : u ∉ J) :
    totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C + 2*min 5 (#(doubleEnds x y C)+2) ≤ 6*#C := by
  have k : u⁻¹ ∉ J := fun v => out (by simpa using J.inv_mem v)
  exact d.sum_from_active ends (d.live hx hy out) (d.swap.live hy hx k)

theorem singles_separate (h : Disjoint (L*B*P) (L*B*Q)) :
    #(singles L B P) + #(singles L B Q) ≤ #(singles L B (P ∪ Q)) := by
  have l : Disjoint (singles L B P) (L*B*Q) := Disjoint.mono_left singles_sub h
  have r : Disjoint (L*B*P) (singles L B Q) := Disjoint.mono_right singles_sub h
  have k := loss_union L B P Q
  rwa [penalty,disjoint_iff_inter_eq_empty.mp l,disjoint_iff_inter_eq_empty.mp r,
    card_empty,add_zero,add_zero] at k

theorem total_separate (h : ApartColumns J P Q) (hx : x ∈ J) (hy : y ∈ J) :
    totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} P + totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} Q ≤
      totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (P ∪ Q) := by
  have l := singles_separate (h.products (five_grid_mem hx hy))
  have r := singles_separate (h.products (five_grid_mem hy hx))
  rw [show ({1,y,x} : Finset G) = {1,x,y} by ext z;simp [or_comm]] at r
  unfold totalSingles
  omega

theorem Directions.pair_three_total (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (eq : C = ratioPair x y a ∪ (ratioPair x y b ∪ {t}))
    (l : totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y a) +
      totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y b ∪ {t}) ≤
      totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y a ∪ (ratioPair x y b ∪ {t}))) :
    28 ≤ totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C + columnCost x y b t := by
  have count (v : G) : totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y v) = 10 := by
    obtain ⟨p,_,q,_⟩ := d.counts h2 v
    rw [totalSingles,ratioPair,p,q]
  have sole : totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} {t} = 8 := by
    obtain ⟨_,p,_,q⟩ := d.counts h2 t
    rw [totalSingles,p,q]
  have r := total_loss_union ({1,x⁻¹} : Finset G) {1,y⁻¹} {1,x,y} (ratioPair x y b) {t}
  rw [count a,← eq] at l
  rw [count b,sole] at r
  change 28 ≤ _ + totalLoss _ _ _ (ratioPair x y b) {t}
  omega

theorem Directions.pair_three_lower (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (hx : x ∈ J) (hy : y ∈ J) (h : TwoCosets J C (ratioPair x y a) (ratioPair x y b ∪ {t})) :
    28 ≤ totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C + columnCost x y b t := by
  exact d.pair_three_total h2 h.eq (total_separate h.apart hx hy)

#print axioms MixedRows.singles_saved
#print axioms MixedRows.sum_from_active
#print axioms MixedRows.sum_saved
#print axioms singles_separate
#print axioms total_separate
#print axioms Directions.pair_three_total
#print axioms Directions.pair_three_lower

end Kourovka.«20.12»

/-!
## Eliminating every outside-subgroup case of grid 85

The upper bound on singles forces a loss of six at the three-column block.
A loss that large lengthens the ratio chain and forces two further savings.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {x y u a b t v w : G} {C : Finset G}

theorem Directions.cost_six (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (tb : t ≠ b) (td : t ≠ y⁻¹*x*b) :
    columnCost x y b t ≤ 6 ∧ (6 ≤ columnCost x y b t →
      y⁻¹*x*t = b ∨ y⁻¹*x*(y⁻¹*x*b) = t) := by
  obtain ⟨f,rfl,rfl,h⟩ := word_model h2 d
  have m := paired_budget h tb td
  refine ⟨m.bound,fun k => ?_⟩
  rcases m.full k with e|e
  · left
    rw [map_inv,wd,map_mul,map_inv] at e
    rw [show t = ((f wy)⁻¹*f wx)⁻¹*b by rw [← e,inv_mul_cancel_right]]
    group
  right
  rw [map_pow,wd,map_mul,map_inv] at e
  rw [← mul_assoc,← pow_two,← e,inv_mul_cancel_right]

theorem Directions.pair_three_savings (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (size : #C = 5) (eq : C = ratioPair x y a ∪ (ratioPair x y b ∪ {t})) :
    2 ≤ #(doubleEnds x y C) ∧ columnCost x y b t ≤ 6 ∧
      (6 ≤ columnCost x y b t → 3 ≤ #(doubleEnds x y C)) := by
  have le (z : G) : #(ratioPair x y z) ≤ 2 := (card_insert_le _ _).trans (by simp)
  have e := eq
  rw [← union_assoc,union_comm _ {t},singleton_union] at e
  obtain ⟨_,_,sep,out⟩ := five_disjoint_pairs size e (le a) (le b)
  have ba : b ≠ a := fun f => disjoint_left.mp sep (mem_insert_self _ _) (by rw [← f];simp [ratioPair])
  have ta : t ≠ a := fun f => out (by rw [f];simp [ratioPair])
  have tb : t ≠ b := fun f => out (by rw [f];simp [ratioPair])
  have td : t ≠ y⁻¹*x*b := fun f => out (by rw [f];simp [ratioPair])
  have ah : x*a ∈ doubleEnds x y C := double_hit (by rw [eq];simp [ratioPair])
    (by rw [eq];simp [ratioPair])
  have bh : x*b ∈ doubleEnds x y C := double_hit (by rw [eq];simp [ratioPair])
    (by rw [eq];simp [ratioPair])
  have sub : ({x*a,x*b} : Finset G) ⊆ doubleEnds x y C := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨ah,bh⟩
  have pair : #({x*a,x*b} : Finset G) = 2 := by simp [ba.symm]
  have third {z : G} (za : z ≠ a) (zb : z ≠ b) (z0 : z ∈ C) (z1 : y⁻¹*x*z ∈ C) :
      3 ≤ #(doubleEnds x y C) := by
    have o : x*z ∉ ({x*a,x*b} : Finset G) := by simp [za,zb]
    have n := card_le_card (insert_subset (double_hit z0 z1) sub)
    rw [card_insert_of_notMem o,pair] at n
    exact n
  obtain ⟨upper,chain⟩ := d.cost_six h2 tb td
  refine ⟨pair ▸ card_le_card sub,upper,fun hi => ?_⟩
  rcases chain hi with r|r
  · exact third ta tb (by rw [eq];simp) (by rw [r,eq];simp [ratioPair])
  have na : y⁻¹*x*b ≠ a := fun f =>
    disjoint_left.mp sep (mem_insert_self _ _) (by rw [← f];simp [ratioPair])
  have nb : y⁻¹*x*b ≠ b := by
    intro f
    rw [f] at r
    exact td r.symm
  exact third na nb (by rw [eq];simp [ratioPair]) (by rw [r,eq];simp)

theorem MixedRows.no_pair_three (d : MixedRows x y u C) (dir : Directions x y)
    (size : #C = 5) (ends : PairedEnds x y C) (hx : x ∈ J) (hy : y ∈ J) (out : u ∉ J)
    (h : TwoCosets J C (ratioPair x y a) (ratioPair x y b ∪ {t})) : False := by
  have lower := dir.pair_three_lower d.up hx hy h
  have upper := d.sum_saved ends hx hy out
  obtain ⟨n,k,v⟩ := dir.pair_three_savings d.up size h.eq
  omega

theorem MixedRows.inside85 (d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w})
    (dir : Directions x y) (size : #({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G) = 5) :
    u ∈ middleGroup x y := by
  by_contra out
  obtain ⟨p,q,c,h⟩ := d.pair_three dir size out
  exact d.no_pair_three dir size (paired_85 _ _ _ _) (middle_x x y) (middle_y x y) out h

theorem inside_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    u ∈ middleGroup x y :=
  (show MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} from ⟨h2,g.bad,g.middle,by simp⟩).inside85
    (directions_85 h2 g) g.cols

theorem no_outside_85 (h2 : HasUniqueNProd 2 G) (out : u ∉ middleGroup x y) :
    ¬ MarkedWords x y y x x u v w := fun g => out (inside_85 h2 g)

#print axioms Directions.cost_six
#print axioms Directions.pair_three_savings
#print axioms MixedRows.no_pair_three
#print axioms MixedRows.inside85
#print axioms inside_85
#print axioms no_outside_85

end Kourovka.«20.12»
