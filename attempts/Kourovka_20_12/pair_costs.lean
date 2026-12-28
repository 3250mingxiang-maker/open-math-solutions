/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import single_tables
public import contact_budget
public import short435

@[expose] public section

/-!
## A packing of all losses between paired columns into four translated lists
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {h a b x y : G} {s t v : Alphabet} {M : Multiset Alphabet}

def pairCross (z : Alphabet) : Multiset Alphabet :=
  crossWords (pairedGrid z) (pairedOnes z) + crossWords (pairedOnes z) (pairedGrid z)

def allCross : Multiset Alphabet := pairCross wx + pairCross wy

theorem cross_loss (faith : FaithfulOn f stencil) (a b : G) :
    betweenPairs (f wx) (f wy) a b ≤ hits f (b*a⁻¹) allCross := by
  unfold betweenPairs totalLoss allCross
  rw [hits_add]
  exact Nat.add_le_add
    ((paired_chart faith (.inl rfl) a).penalty_le (paired_chart faith (.inl rfl) b))
    ((paired_chart faith (.inr rfl) a).penalty_le (paired_chart faith (.inr rfl) b))

def cornerShift (i : Bool × Bool) (t : Alphabet) : Alphabet :=
  (if i.1 then wd else 1)*t*(if i.2 then wd⁻¹ else 1)

def spaces (t : Alphabet) : Finset (Bool × Bool) :=
  univ.filter (fun i => cornerShift i t ∈ stencil)

def firstCorner : List Alphabet :=
  [wy⁻¹*wx⁻¹,wy⁻¹*wx⁻¹*wy,wy⁻¹*wy⁻¹,wy⁻¹*wx*wy,wx*wy,wy*wy]

def secondCorner : List Alphabet :=
  [wy⁻¹*wx⁻¹*wd,wy⁻¹*wy⁻¹*wd,wy⁻¹*wd*wd,wy⁻¹*wx*wx*wd,wx*wx*wd,wy*wx*wd]

def overlapWords : Finset Alphabet := {1,wd,wd⁻¹}

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 20000000 in
theorem cross_table :
    ∀ t ∈ allCross.toFinset, t ∉ overlapWords →
      allCross.count t ≤ 2 * #(spaces t) ∧
      (allCross.count t = 2 * #(spaces t) →
        ((false,false) ∈ spaces t → t ∈ firstCorner) ∧
        ((false,true) ∈ spaces t → t ∈ secondCorner) ∧
        ((true,false) ∈ spaces t → t⁻¹ ∈ secondCorner)) := by
  decide +kernel

omit [DecidableEq G] in
theorem spaces_disjoint (faith : FaithfulOn f stencil) (hit : f s = f t) (ne : s ≠ t) :
    Disjoint (spaces s) (spaces t) := by
  refine disjoint_left.mpr fun i p q => ?_
  have e := faith (mem_filter.mp p).2 (mem_filter.mp q).2
    (by simp only [cornerShift,map_mul,hit])
  exact ne (mul_left_cancel (mul_right_cancel e))

#print axioms cross_loss
#print axioms cross_table
#print axioms spaces_disjoint

end Kourovka.«20.12»

/-!
## Equality in the four-list bound would fill three specified positions
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {h a b x y : G} {s t v : Alphabet} {M : Multiset Alphabet}

theorem cross_nontrivial (sep : Disjoint (ratioPair (f wx) (f wy) a)
    (ratioPair (f wx) (f wy) b)) (hit : f t = b*a⁻¹) : t ∉ overlapWords := by
  have ba : b = f t*a := by rw [hit,inv_mul_cancel_right]
  intro h
  simp only [overlapWords,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rw [map_one,one_mul] at ba
    exact disjoint_left.mp sep (by simp [ratioPair] : a ∈ _) (by simp [ratioPair,ba])
  · rw [wd,map_mul,map_inv] at ba
    exact disjoint_left.mp sep.symm (by simp [ratioPair] : b ∈ _) (by simp [ratioPair,ba])
  have e : (f wy)⁻¹*f wx*b = a := by
    rw [ba,map_inv,wd,map_mul,map_inv,mul_inv_cancel_left]
  exact disjoint_left.mp sep (by simp [ratioPair] : a ∈ _) (by simp [ratioPair,e])

theorem corner_pack (table : ∀ t ∈ M.toFinset, t ∉ overlapWords →
      M.count t ≤ 2 * #(spaces t) ∧
      (M.count t = 2 * #(spaces t) →
        ((false,false) ∈ spaces t → t ∈ firstCorner) ∧
        ((false,true) ∈ spaces t → t ∈ secondCorner) ∧
        ((true,false) ∈ spaces t → t⁻¹ ∈ secondCorner))) (faith : FaithfulOn f stencil) (h0 : ∀ t, f t = h → t ∉ overlapWords)
    (hi : 8 ≤ hits f h M) :
    ∃ s ∈ firstCorner, ∃ t ∈ secondCorner, ∃ v ∈ secondCorner,
      f s = h ∧ f t = h ∧ f v = h⁻¹ := by
  let N := M.filter (fun t => f t = h)
  let I := N.toFinset
  have good (t : Alphabet) (ht : t ∈ I) :
      t ∈ M.toFinset ∧ f t = h ∧ N.count t = M.count t := by
    obtain ⟨m,e⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ht)
    exact ⟨Multiset.mem_toFinset.mpr m,e,Multiset.count_filter_of_pos e⟩
  have sep : (I : Set Alphabet).PairwiseDisjoint spaces := by
    intro i hi j hj ne
    exact spaces_disjoint faith ((good _ hi).2.1.trans (good _ hj).2.1.symm) ne
  have sz := card_biUnion sep
  have le (t : Alphabet) (ht : t ∈ I) : N.count t ≤ 2 * #(spaces t) := by
    obtain ⟨mem,e,c⟩ := good _ ht
    rw [c]
    exact (table t mem (h0 _ e)).1
  have count : (∑ t ∈ I, N.count t) = hits f h M :=
    N.toFinset_sum_count_eq.trans (Multiset.countP_eq_card_filter _ _).symm
  have four : #(@univ (Bool × Bool) _) = 4 := by decide
  have b := card_le_card (subset_univ (I.biUnion spaces))
  have e : (∑ t ∈ I,2 * #(spaces t)) = 2 * #(I.biUnion spaces) := by
    rw [sz,mul_sum]
  have k := sum_le_sum le
  have fill : I.biUnion spaces = univ := eq_of_subset_of_card_le (subset_univ _) (by omega)
  have full := (sum_eq_sum_iff_of_le le).mp (by omega)
  have find (i : Bool × Bool) :
      ∃ t, f t = h ∧ (i = (false,false) → t ∈ firstCorner) ∧
        (i = (false,true) → t ∈ secondCorner) ∧ (i = (true,false) → t⁻¹ ∈ secondCorner) := by
    obtain ⟨t,ht,j⟩ := mem_biUnion.mp (show i ∈ I.biUnion spaces by rw [fill];simp)
    obtain ⟨mem,v,c⟩ := good _ ht
    obtain ⟨l,r,s⟩ := (table t mem (h0 _ v)).2 (c.symm.trans (full _ ht))
    exact ⟨t,v,fun e => l (e ▸ j),fun e => r (e ▸ j),fun e => s (e ▸ j)⟩
  obtain ⟨s,k,l,_⟩ := find (false,false)
  obtain ⟨t,g,_,r,_⟩ := find (false,true)
  obtain ⟨v,w,_,_,m⟩ := find (true,false)
  exact ⟨s,l rfl,t,r rfl,v⁻¹,m rfl,k,g,by rw [map_inv,w]⟩

#print axioms cross_nontrivial
#print axioms corner_pack

end Kourovka.«20.12»

/-!
## Eliminating three simultaneous coincidences by short relators
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {h a b x y : G} {s t v : Alphabet} {M : Multiset Alphabet}

def cornerRel : List Alphabet :=
  [wx^4 * (wy⁻¹)^1,
   wx^(2+1) * (wy)⁻¹ * wx^1 * (wy)⁻¹,
   wx^2 * wy * wx^2 * (wy)⁻¹,
   wx^1 * wy * wx^2 * (wy)⁻¹,
   wx^2 * wy * (wx^1)⁻¹ * wy,
   wx^2 * (wy⁻¹)^1,
   wx^(1+1) * (wy)⁻¹ * wx^1 * (wy)⁻¹,
   wx^2 * (wy⁻¹)^2,
   (wx⁻¹*wy)^1 * wy * (wx⁻¹*wy)^2 * (wy)⁻¹,
   wy^3 * wx * (wy^1)⁻¹ * wx,
   wy^3 * wx * wy^1 * (wx)⁻¹,
   wy^2 * wx * wy^1 * (wx)⁻¹,
   wy^1 * wx * wy^3 * (wx)⁻¹,
   (wx⁻¹*wy)^2 * wy * ((wx⁻¹*wy)^1)⁻¹ * wy,
   wx^1 * wy * (wx^1)⁻¹ * (wy)⁻¹,
   (wx⁻¹*wy)^1 * wy * ((wx⁻¹*wy)^2)⁻¹ * (wy)⁻¹,
   wx^1 * (wy⁻¹)^1,
   (wx⁻¹*wy)^2 * wy^0,
   (wx⁻¹*wy)^3 * wy^0,
   wy^(1+1) * (wx)⁻¹ * wy^1 * (wx)⁻¹,
   wy^(3+1) * (wx)⁻¹ * wy^1 * (wx)⁻¹,
   wx^1 * (wy⁻¹)^2,
   wx^1 * (wy⁻¹)^5,
   wx^2 * wy^0,
   wx^3 * wy^1,
   wx^2 * wy * (wx^1)⁻¹ * (wy)⁻¹,
   wy^(3+1) * wx * wy^1 * wx,
   wy^1 * wx * (wy^4)⁻¹ * wx,
   (wx⁻¹*wy)^3 * (wy⁻¹)^3,
   wy^5 * wx^0]

omit [DecidableEq G] in
theorem corner_avoid (d : Directions (f wx) (f wy)) : Avoids f cornerRel := by
  have one := d.one
  have two := d.two
  have diag := d.three
  simp only [Avoids,cornerRel,List.forall_mem_cons,map_mul,map_inv,map_pow]
  exact ⟨one.flip.plus (by decide) 1,
    one.flip.different (by decide) 1,
    one.reverse (by decide) (by decide),
    one.reverse (by decide) (by decide),
    one.twice (by decide) 1,
    one.flip.plus (by decide) 1,
    one.flip.different (by decide) 1,
    one.flip.plus (by decide) 2,
    diag.reverse (by decide) (by decide),
    two.twice (by decide) 1,
    two.reverse (by decide) (by decide),
    two.reverse (by decide) (by decide),
    two.reverse (by decide) (by decide),
    diag.twice (by decide) 1,
    one.straight (by decide) (by decide),
    diag.straight (by decide) (by decide),
    one.flip.plus (by decide) 1,
    diag.plus (by decide) 0,
    diag.plus (by decide) 0,
    two.flip.different (by decide) 1,
    two.flip.different (by decide) 1,
    one.flip.plus (by decide) 2,
    one.flip.plus (by decide) 5,
    one.plus (by decide) 0,
    one.plus (by decide) 1,
    one.straight (by decide) (by decide),
    two.different (by decide) 1,
    two.twice (by decide) 4,
    diag.flip.plus (by decide) 3,
    two.plus (by decide) 0,by simp⟩

def cornerHalf := firstCorner.take 3

/-- Each word in this list is a product of two conjugates of relations
forced by f(s) = f(t) = f(v)⁻¹. -/
def cornerChecks (s t v : Alphabet) : List Alphabet :=
  let a := s*t⁻¹
  let b := s*v
  let c := t*v
  [b*(testShift c 4)⁻¹, testShift a 2*b, testShift a 1*testShift c 7,
    a*testShift b 3, a*testShift c 5, b*c⁻¹]

theorem corner_half : ∀ s ∈ firstCorner, s ∈ cornerHalf ∨ s⁻¹ ∈ cornerHalf := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 12000000 in
theorem corner_test :
    ∀ s ∈ cornerHalf, ∀ t ∈ secondCorner, HitsList (s*t⁻¹) cornerRel ∨
      ∀ v ∈ secondCorner, HitsList (s*v) cornerRel ∨
        ∃ w ∈ cornerChecks s t v, HitsList w cornerRel := by
  decide +kernel

omit [DecidableEq G] in
theorem corner_checks (r : f s = f t) (q : f s = (f v)⁻¹) :
    ∀ w ∈ cornerChecks s t v, f w = 1 := by
  have a : f (s*t⁻¹) = 1 := by rw [map_mul,map_inv,r,mul_inv_cancel]
  have b : f (s*v) = 1 := by rw [map_mul,q,inv_mul_cancel]
  have c : f (t*v) = 1 := by rw [map_mul,← r,q,inv_mul_cancel]
  have shift (w : Alphabet) (e : f w = 1) (n : ℕ) : f (testShift w n) = 1 := by
    rw [testShift,map_mul,map_mul,e,map_inv,mul_one,inv_mul_cancel]
  simp only [cornerChecks,List.forall_mem_cons,map_mul,map_inv,shift _ a,shift _ b,shift _ c,
    inv_one,one_mul,mul_one]
  simp only [← r,q,inv_inv,inv_mul_cancel,inv_one,mul_one]
  simp

omit [DecidableEq G] in
theorem no_corner_half (d : Directions (f wx) (f wy)) (hs : s ∈ cornerHalf)
    (ht : t ∈ secondCorner) (hv : v ∈ secondCorner) (r : f s = f t) (q : f s = (f v)⁻¹) :
    False := by
  have avoid := corner_avoid d
  rcases corner_test _ hs _ ht with a|m
  · exact a.forbids avoid (by rw [map_mul,map_inv,r,mul_inv_cancel])
  rcases m _ hv with b|⟨w,hw,n⟩
  · exact b.forbids avoid (by rw [map_mul,q,inv_mul_cancel])
  exact n.forbids avoid (corner_checks r q w hw)

#print axioms corner_avoid
#print axioms corner_half
#print axioms corner_test
#print axioms corner_checks
#print axioms no_corner_half

end Kourovka.«20.12»

/-!
## Two paired columns lose at most seven singles in the two halves combined
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {h a b x y : G} {s t v : Alphabet} {M : Multiset Alphabet}

theorem Directions.seven_loss (d : Directions (f wx) (f wy)) (faith : FaithfulOn f stencil)
    (sep : Disjoint (ratioPair (f wx) (f wy) a) (ratioPair (f wx) (f wy) b)) :
    betweenPairs (f wx) (f wy) a b ≤ 7 := by
  by_contra! hi
  have k : 8 ≤ hits f (b*a⁻¹) allCross := (Nat.succ_le_of_lt hi).trans (cross_loss faith a b)
  obtain ⟨s,hs,t,ht,v,hv,e,g,l⟩ :=
    corner_pack cross_table faith (fun _ z => cross_nontrivial sep z) k
  rcases corner_half s hs with r|r
  · exact no_corner_half d r ht hv (e.trans g.symm) (by rw [e,l,inv_inv])
  exact no_corner_half d r hv ht (by rw [map_inv,e,l]) (by rw [map_inv,e,g])

theorem Directions.seven_pairs (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (sep : Disjoint (ratioPair x y a) (ratioPair x y b)) : betweenPairs x y a b ≤ 7 := by
  obtain ⟨f,rfl,rfl,faith⟩ := word_model h2 d
  exact d.seven_loss faith sep

theorem Directions.thirteen (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (sep : Disjoint (ratioPair x y a) (ratioPair x y b)) :
    13 ≤ totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y a ∪ ratioPair x y b) := by
  have count (v : G) : totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y v) = 10 := by
    obtain ⟨p,_,q,_⟩ := d.counts h2 v
    rw [totalSingles,ratioPair,p,q]
  have h := d.seven_pairs h2 sep
  have m := total_loss_union ({1,x⁻¹} : Finset G) {1,y⁻¹} {1,x,y} (ratioPair x y a) (ratioPair x y b)
  unfold betweenPairs at h
  rw [count,count] at m
  omega

#print axioms Directions.seven_loss
#print axioms Directions.seven_pairs
#print axioms Directions.thirteen

end Kourovka.«20.12»

/-!
## A weighted lower bound for the three edges of the last-factor graph
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem penalty_zero (h : Disjoint (L*B*P) (L*B*Q)) : penalty L B P Q = 0 := by
  have l : Disjoint (singles L B P) (L*B*Q) := Disjoint.mono_left singles_sub h
  have r : Disjoint (L*B*P) (singles L B Q) := Disjoint.mono_right singles_sub h
  rw [penalty,disjoint_iff_inter_eq_empty.mp l,disjoint_iff_inter_eq_empty.mp r]
  rfl

theorem HalfApart.zero (h : HalfApart x y y P Q) :
    totalLoss {1,x⁻¹} {1,y⁻¹} {1,x,y} P Q = 0 := by
  rw [totalLoss,penalty_zero h.1,penalty_zero h.2]

theorem total_three (L D B P Q C : Finset G) :
    totalSingles L D B P + totalSingles L D B Q + totalSingles L D B C ≤
      totalSingles L D B (P ∪ Q ∪ C) + totalLoss L D B P Q +
      totalLoss L D B P C + totalLoss L D B Q C := by
  have a := total_loss_union L D B P (Q ∪ C)
  have b := total_loss_union L D B Q C
  have c := totalLoss_add L D B P Q C
  rw [union_assoc]
  omega

theorem MixedRows.edge_cost (d : MixedRows x y u C) (dir : Directions x y) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) :
    8 + 4 * #(doubleEnds x y C ∩ otherEnds x y C) ≤
      betweenPairs x y a b + columnCost x y a w + columnCost x y b w ∧
    betweenPairs x y a b ≤ 7 ∧ columnCost x y a w ≤ 6 ∧ columnCost x y b w ≤ 6 := by
  have le (z : G) : #(ratioPair x y z) ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨_,_,sep,out⟩ := five_disjoint_pairs size
    (by rw [eq,union_comm _ {w},singleton_union] : C = insert w (ratioPair x y a ∪ ratioPair x y b))
    (le a) (le b)
  refine ⟨?_,dir.seven_pairs d.up sep,
    (dir.cost_six d.up (fun e => out (by rw [e];simp [ratioPair]))
      (fun e => out (by rw [e];simp [ratioPair]))).1,
    (dir.cost_six d.up (fun e => out (by rw [e];simp [ratioPair]))
      (fun e => out (by rw [e];simp [ratioPair]))).1⟩
  have count (v : G) : totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y v) = 10 := by
    obtain ⟨p,_,q,_⟩ := dir.counts d.up v
    rw [totalSingles,ratioPair,p,q]
  have lone : totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} {w} = 8 := by
    obtain ⟨_,p,_,q⟩ := dir.counts d.up w
    rw [totalSingles,p,q]
  have h := total_three ({1,x⁻¹} : Finset G) {1,y⁻¹} {1,x,y} (ratioPair x y a) (ratioPair x y b) {w}
  rw [count,count,lone,← eq] at h
  have k := d.twenty size pr
  unfold betweenPairs columnCost ratioPair at *
  omega

theorem MixedRows.tree (d : MixedRows x y u C) (dir : Directions x y) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (eq : C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) :
    let P := ratioPair x y a
    let Q := ratioPair x y b
    (¬ HalfApart x y y P Q ∧ (¬ HalfApart x y y P {w} ∨ ¬ HalfApart x y y Q {w})) ∨
      (¬ HalfApart x y y P {w} ∧ ¬ HalfApart x y y Q {w}) := by
  obtain ⟨cost,l,r,s⟩ := d.edge_cost dir size pr eq
  have h : betweenPairs x y a b = 0 ∨
      ¬ HalfApart x y y (ratioPair x y a) (ratioPair x y b) :=
    or_iff_not_imp_left.mpr fun k gap => k gap.zero
  have g (i : G) : columnCost x y i w = 0 ∨ ¬ HalfApart x y y (ratioPair x y i) {w} :=
    or_iff_not_imp_left.mpr fun k gap => k gap.zero
  rcases h with e|e
  · exact .inr ⟨(g a).resolve_left (by omega),(g b).resolve_left (by omega)⟩
  left
  refine ⟨e,?_⟩
  rcases g a with j|j
  · exact .inr ((g b).resolve_left (by omega))
  exact .inl j

#print axioms penalty_zero
#print axioms HalfApart.zero
#print axioms total_three
#print axioms MixedRows.edge_cost
#print axioms MixedRows.tree

end Kourovka.«20.12»
