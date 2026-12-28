/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import ray_columns
public import extra_edges
public import outside85
public import translated_paths
public import middle_distances

@[expose] public section

/-!
## Two noncommuting directions from isolated entries at the ends of orbits
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {Y : Finset G}

def EventualFreeEnds (u x : G) : Prop :=
  ∃ m : ℕ, ∀ n ≥ m, FreeEnds (u^n) x

omit [DecidableEq G] in
theorem EventualFreeEnds.free (h : EventualFreeEnds u x) : HasFreePair G := by
  obtain ⟨m,all⟩ := h
  exact ⟨_,all m le_rfl⟩

theorem TwoLayers.clear_conflict (d : TwoLayers x y u C)
    (no : ¬ EventualFreeEnds u x)
    (f : G → G) (axes : ∀ c, f c = x ∨ f c = u) :
    ColumnConflict (ClearColumn x y u C) f := by
  obtain ⟨r,hr,pos,neg⟩ := both_ends u (fiveGrid x y*C) C
  unfold EventualFreeEnds at no
  push Not at no
  obtain ⟨n,hn,nf⟩ := no (2*r)
  have size : 2 ≤ n := by omega
  obtain ⟨X,hx,k⟩ := d.force_flanked size nf
  apply column_conflict d.up (long_product u x y n hx) d.last
  intro g hg c hc un
  have fl := k g hg c hc un
  have ray := (d.active_ray size hn pos neg hg hc un).2
  exact ⟨d.clear ray fl un,fl.right d (axes c)⟩

theorem TwoLayers.two_clear (d : TwoLayers x y u C)
    (no : ¬ HasFreePair G) (ne : Y.Nonempty) :
    ∃ a b, a ≠ b ∧ ClearColumn x y u (C*Y) a ∧ ClearColumn x y u (C*Y) b ∧
      ¬ Commute (a⁻¹*u*a) (b⁻¹*u*b) :=
  (d.pad_right ne).clear_conflict (fun h => no h.free) (fun _ => u) (fun _ => .inr rfl)

theorem TwoLayers.two_cleared (d : TwoLayers x y u C)
    (no : ¬ EventualFreeEnds u x) :
    ∃ a b, a ≠ b ∧ ClearColumn x y u C a ∧ ClearColumn x y u C b ∧
      ¬ Commute (a⁻¹*x*a) (b⁻¹*x*b) :=
  d.clear_conflict no (fun _ => x) (fun _ => .inl rfl)

theorem TwoLayers.two_common (d : TwoLayers x y u C)
    (no : ¬ HasFreePair G) :
    ∃ a b, a ≠ b ∧ CommonLast ({1,x⁻¹,u,u*x⁻¹}*({1,x,y} : Finset G)) C 1 u a ∧
      CommonLast ({1,x⁻¹,u,u*x⁻¹}*({1,x,y} : Finset G)) C 1 u b ∧
      ¬ Commute (a⁻¹*x*a) (b⁻¹*x*b) := by
  obtain ⟨a,b,ne,l,r,h⟩ := d.two_cleared (fun k => no k.free)
  rw [← four_ordered,mul_assoc,five_grid]
  exact ⟨a,b,ne,l.common,r.common,h⟩

#print axioms EventualFreeEnds.free
#print axioms TwoLayers.clear_conflict
#print axioms TwoLayers.two_clear
#print axioms TwoLayers.two_cleared
#print axioms TwoLayers.two_common

end Kourovka.«20.12»

/-!
## Opposite three-point steps at two uncovered points force free generators
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {X : Finset G}

/-- At least two distinct translates avoid the whole specified set of forbidden points. -/
def TwoOutside (p q : G) (D : Finset G) : Prop :=
  ∀ X : Finset G, X.Nonempty →
    ∃ a ∈ X*{p,q}, ∃ b ∈ X*{p,q}, a ≠ b ∧ a ∉ X*D ∧ b ∉ X*D

theorem TwoOutside.separate (h : TwoOutside p q D) :
    p ≠ q ∧ Disjoint ({p,q} : Finset G) D := by
  obtain ⟨a,ha,b,hb,ne,l,r⟩ := h 1 (by simp)
  rw [one_mul] at ha hb l r
  refine ⟨?_,disjoint_left.mpr ?_⟩
  · intro e
    simp [e] at ha hb
    exact ne (ha.trans hb.symm)
  intro w hw hd
  simp only [mem_insert,mem_singleton] at ha hb hw
  grind only

theorem TwoOutside.uncovered (h : TwoOutside p q D) :
    TwoUncovered ({p,q} ∪ D) {p,q} := by
  intro X hx
  obtain ⟨a,ha,b,hb,ne,l,r⟩ := h X hx
  have sub : X*({p,q} : Finset G) ⊆ X*({p,q} ∪ D) := mul_subset_mul_left subset_union_left
  have sub' : X*(({p,q} ∪ D) \ {p,q}) ⊆ X*D := by
    apply mul_subset_mul_left
    intro z hz
    obtain ⟨k,m⟩ := mem_sdiff.mp hz
    exact (mem_union.mp k).resolve_left m
  exact ⟨_,sub ha,_,sub hb,ne,fun e => l (sub' e),fun e => r (sub' e)⟩

theorem TwoOutside.moved (h : TwoOutside p q D) (hv : v ∈ D) :
    p⁻¹*v ∈ move p⁻¹ 1 ({p,q} ∪ D) \ {1,p⁻¹*q} := by
  refine mem_sdiff.mpr ⟨mem_move.mpr ⟨v,mem_union_right _ hv,by simp⟩,?_⟩
  intro hit
  apply disjoint_left.mp h.separate.2 _ hv
  rcases mem_insert.mp hit with e|e
  · simp [inv_mul_eq_one.mp e]
  simp [mul_left_cancel (mem_singleton.mp e)]

def threeSteps (p u : G) : Finset G := {p*u⁻¹,p*u,p*(u*u)}

theorem TwoOutside.opposite_steps (h : TwoOutside p q (threeSteps p u ∪ threeSteps q u⁻¹)) :
    Function.Injective (FreeGroup.lift (conjugates (p⁻¹*q) u⁻¹ u)) := by
  let D := threeSteps p u ∪ threeSteps q u⁻¹
  have l (v : G) (hv : p*v ∈ threeSteps p u) :
      v ∈ move p⁻¹ 1 ({p,q} ∪ D) \ {1,p⁻¹*q} := by
    simpa only [inv_mul_cancel_left] using h.moved (mem_union_left _ hv)
  have r (v : G) (hv : q*v ∈ threeSteps q u⁻¹) :
      p⁻¹*q*v ∈ move p⁻¹ 1 ({p,q} ∪ D) \ {1,p⁻¹*q} := by
    rw [mul_assoc]
    exact h.moved (mem_union_right _ hv)
  apply h.uncovered.left_move.generators
  refine ⟨mem_move.mpr ⟨p,mem_union_left _ (by simp),by simp⟩,
    mem_move.mpr ⟨q,mem_union_left _ (by simp),by simp⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact l _ (by simp [threeSteps])
  · exact l _ (by simp [threeSteps])
  · exact l _ (by simp [threeSteps])
  · exact l _ (by simp [threeSteps])
  · exact r _ (by simp [threeSteps])
  · exact r _ (by simp [threeSteps])
  · exact r _ (by simp [threeSteps])
  rw [mul_assoc (p⁻¹*q)]
  exact r _ (by simp [threeSteps])

#print axioms TwoOutside.separate
#print axioms TwoOutside.uncovered
#print axioms TwoOutside.moved
#print axioms TwoOutside.opposite_steps

end Kourovka.«20.12»

/-!
## Moving the two ends by three steps preserves the two witnesses
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {X : Finset G} {c d : G}

theorem EmptyRay.down (h : EmptyRay u (fiveGrid x y*(C*X)) (c*z)) (hz : z ∈ X) :
    EmptyRay u (fiveGrid x y*C) c := by
  intro m hm k
  apply h _ hm
  rw [← mul_assoc,← mul_assoc]
  exact mul_mem_mul k hz

theorem ClearColumn.down (h : ClearColumn x y u (C*X) (c*z)) (hc : c ∈ C) (hz : z ∈ X) :
    ClearColumn x y u C c := by
  have ray := h.ray.imp (fun a => a.down hz) (fun a => a.down hz)
  refine ⟨⟨hc,drop_last hz h.only,ray⟩,fun hit => h.plus ?_,fun hit => h.minus ?_⟩
  · rw [← mul_assoc,← mul_assoc]
    exact mul_mem_mul hit hz
  rw [← mul_assoc,← mul_assoc]
  exact mul_mem_mul hit hz

def OnRay (u : G) (D : Finset G) (c v : G) : Prop :=
  (EmptyRay u D c ∧ v = c⁻¹) ∨ (EmptyRay u⁻¹ D c ∧ v = c⁻¹*u^3)

theorem ClearColumn.shift (h : ClearColumn x y u C c) : ∃ v, OnRay u (fiveGrid x y*C) c v :=
  h.ray.elim (fun l => ⟨_,.inl ⟨l,rfl⟩⟩) (fun r => ⟨_,.inr ⟨r,rfl⟩⟩)

omit [DecidableEq G] in
theorem on_ray_miss (h : OnRay u D c v) (k : OnRay u D d v) (hc : c ∈ D) (hd : d ∈ D) :
    c = d := by
  have cross (a b : G) (e : a⁻¹ = b⁻¹*u^3) : u^3*a = b := by
    rw [show u^3 = b*a⁻¹ by rw [e];group]
    group
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases k with ⟨r,e⟩|⟨r,e⟩
  · exact inv_injective e
  · exact (l 3 (by decide) (by rwa [cross c d e])).elim
  · exact (r 3 (by decide) (by rwa [cross d c e.symm])).elim
  exact inv_injective (mul_right_cancel e)

theorem center_mem (x y : G) (hc : c ∈ C) : c ∈ fiveGrid x y*C := by
  simpa only [one_mul] using mul_mem_mul (show (1:G) ∈ fiveGrid x y by simp [fiveGrid]) hc

def sideSteps (u : G) : Finset G := {u⁻¹,u,u^2,u^4}

theorem ClearColumn.protected (h : ClearColumn x y u C c)
    (k : OnRay u (fiveGrid x y*C) c v) (ha : a ∈ C) (ht : t ∈ sideSteps u) :
    a⁻¹*t ≠ v := by
  intro e
  have hit := center_mem x y ha
  simp only [sideSteps,mem_insert,mem_singleton] at ht
  rcases k with ⟨l,rfl⟩|⟨r,rfl⟩
  · have eq : t*c = a := by
      rw [show t = a*c⁻¹ by rw [← e];group]
      group
    rw [← eq] at hit
    rcases ht with ht|ht|ht|ht <;> rw [ht] at hit
    · exact h.minus hit
    · exact h.plus hit
    · exact l 2 (by decide) hit
    exact l 4 (by decide) hit
  have eq : t*(u⁻¹)^3*c = a := by
    rw [show t = a*(c⁻¹*u^3) by rw [← e];group]
    group
  rw [← eq] at hit
  rcases ht with ht|ht|ht|ht <;> rw [ht] at hit
  · apply r 4 (by decide)
    rwa [pow_succ']
  · apply r 2 (by decide)
    rwa [show u*(u⁻¹)^3 = (u⁻¹)^2 by group] at hit
  · apply h.minus
    rwa [show u^2*(u⁻¹)^3 = u⁻¹ by group] at hit
  apply h.plus
  rwa [show u^4*(u⁻¹)^3 = u by group] at hit

#print axioms EmptyRay.down
#print axioms ClearColumn.down
#print axioms ClearColumn.shift
#print axioms on_ray_miss
#print axioms center_mem
#print axioms ClearColumn.protected

end Kourovka.«20.12»

/-!
## Two different last entries must leave the same ray empty
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {X : Finset G} {c : G}

def RayChoice (x y u : G) (C : Finset G) (t a : G) : Prop :=
  a ∈ C ∧ ∀ c, ClearColumn x y u C c → EmptyRay t (fiveGrid x y*C) c → c = a

theorem OnRay.location (h : OnRay u (fiveGrid x y*(C*X⁻¹)) c v)
    (hc : ClearColumn x y u (C*X⁻¹) c)
    (pos : RayChoice x y u C u a) (neg : RayChoice x y u C u⁻¹ b) :
    v ∈ X*{a⁻¹,b⁻¹*u^3} := by
  obtain ⟨t,ht,r,hr,rfl⟩ := mem_mul.mp hc.last
  obtain ⟨s,hs,rfl⟩ := mem_inv.mp hr
  have dr := hc.down ht (inv_mem_inv hs)
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [pos.2 _ dr (l.down (inv_mem_inv hs)),mul_inv_rev,inv_inv]
    exact mul_mem_mul hs (by simp)
  rw [neg.2 _ dr (l.down (inv_mem_inv hs)),mul_inv_rev,inv_inv,mul_assoc]
  exact mul_mem_mul hs (by simp)

theorem three_shifted (u : G) (a : G) :
    ∀ p ∈ threeSteps (a⁻¹*u^3) u⁻¹, ∃ t ∈ sideSteps u, a⁻¹*t = p := by
  intro p hp
  simp only [threeSteps,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨u^4,by simp [sideSteps],by group⟩
  · exact ⟨u^2,by simp [sideSteps],by group⟩
  exact ⟨u,by simp [sideSteps],by group⟩

theorem OnRay.uncovered (h : OnRay u (fiveGrid x y*(C*X⁻¹)) c v)
    (hc : ClearColumn x y u (C*X⁻¹) c) (ha : a ∈ C) (hb : b ∈ C) :
    v ∉ X*(threeSteps a⁻¹ u ∪ threeSteps (b⁻¹*u^3) u⁻¹) := by
  have miss (z : G) (hz : z ∈ X) (d : G) (hd : d ∈ C) (t : G) (ht : t ∈ sideSteps u) :
      z*(d⁻¹*t) ≠ v := by
    have k := hc.protected h (mul_mem_mul hd (inv_mem_inv hz)) ht
    rwa [mul_inv_rev,inv_inv,mul_assoc] at k
  intro bad
  obtain ⟨z,hz,p,hp,e⟩ := mem_mul.mp bad
  rcases mem_union.mp hp with hp|hp
  · simp only [threeSteps,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> apply miss z hz a ha _ _ e <;> simp [sideSteps,pow_two]
  obtain ⟨t,ht,rfl⟩ := three_shifted u b p hp
  exact miss z hz b hb t ht e

theorem TwoLayers.ray_pair (d : TwoLayers x y u C)
    (nf : ¬ EventualFreeEnds u x)
    (pos : RayChoice x y u C u a) (neg : RayChoice x y u C u⁻¹ b) :
    TwoOutside a⁻¹ (b⁻¹*u^3) (threeSteps a⁻¹ u ∪ threeSteps (b⁻¹*u^3) u⁻¹) := by
  intro X hx
  obtain ⟨c,w,cw,h,k,_⟩ := (d.pad_right (X := X⁻¹) (by simpa using hx)).two_cleared nf
  obtain ⟨i,si⟩ := h.shift
  obtain ⟨j,sj⟩ := k.shift
  refine ⟨i,si.location h pos neg,j,sj.location k pos neg,?_,
    si.uncovered h pos.1 neg.1,sj.uncovered k pos.1 neg.1⟩
  rintro rfl
  exact cw (on_ray_miss si sj (center_mem _ _ h.last) (center_mem _ _ k.last))

theorem TwoLayers.same_ray (d : TwoLayers x y u C) (no : ¬ HasFreePair G) :
    ∃ t, (t = u ∨ t = u⁻¹) ∧ ∃ a b, a ≠ b ∧ ClearColumn x y u C a ∧ ClearColumn x y u C b ∧
      EmptyRay t (fiveGrid x y*C) a ∧ EmptyRay t (fiveGrid x y*C) b := by
  by_contra! fail
  have choose (t : G) (h : t = u ∨ t = u⁻¹) : ∃ a, RayChoice x y u C t a := by
    by_cases hit : ∃ c, ClearColumn x y u C c ∧ EmptyRay t (fiveGrid x y*C) c
    · obtain ⟨a,ha,e⟩ := hit
      exact ⟨a,ha.last,fun b hb f => by
        by_contra ne
        exact fail t h b a ne hb ha f e⟩
    obtain ⟨a,ha⟩ := d.last
    exact ⟨a,ha,fun c hc k => (hit ⟨c,hc,k⟩).elim⟩
  obtain ⟨_,pa⟩ := choose u (.inl rfl)
  obtain ⟨_,pb⟩ := choose u⁻¹ (.inr rfl)
  exact no ⟨_,(d.ray_pair (fun f => no f.free) pa pb).opposite_steps⟩

#print axioms OnRay.location
#print axioms three_shifted
#print axioms OnRay.uncovered
#print axioms TwoLayers.ray_pair
#print axioms TwoLayers.same_ray

end Kourovka.«20.12»

/-!
## Which rows can witness a unique suffix product?
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

def RowSuffix (A B C : Finset G) (a t : G) : Prop :=
  a ∈ A ∧ t ∈ B*C ∧ UniqueMul A (B*C) a t

theorem from_grouped (h : (t,a) ∈ grouped C⁻¹ B⁻¹ A⁻¹) :
    RowSuffix A B C a⁻¹ t⁻¹ := by
  obtain ⟨ht,ha,k⟩ := mem_grouped.mp h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨b,hb,rfl⟩ := mem_inv.mp ha
    simpa
  · obtain ⟨c,hc,i,hi,rfl⟩ := mem_mul.mp ht
    obtain ⟨s,hs,rfl⟩ := mem_inv.mp hc
    obtain ⟨r,hr,rfl⟩ := mem_inv.mp hi
    simpa using mul_mem_mul hr hs
  intro b r hb hr e
  obtain ⟨i,hi,c,hc,rfl⟩ := mem_mul.mp hr
  have f : (c⁻¹*i⁻¹)*b⁻¹ = t*a := by simpa using congrArg Inv.inv e
  obtain ⟨l,m⟩ := k (mul_mem_mul (inv_mem_inv hc) (inv_mem_inv hi)) (inv_mem_inv hb) f
  exact ⟨by rw [← m,inv_inv],by rw [← l];simp⟩

theorem repeated_suffix (h : Multiple {1,x,y} C t) :
    t ∈ doubleEnds x y C ∨ t ∈ otherEnds x y C := by
  obtain ⟨i,hi,a,ha,j,hj,b,hb,ne,e,f⟩ := h
  simp only [mem_insert,mem_singleton] at hi hj
  have ix : i ≠ 1 → t ∈ C.image (x*·) ∪ C.image (y*·) := by
    intro h
    rcases hi.resolve_left h with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨_,ha,e⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,ha,e⟩)
  have jy : j ≠ 1 → t ∈ C.image (x*·) ∪ C.image (y*·) := by
    intro h
    rcases hj.resolve_left h with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨_,hb,f⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,hb,f⟩)
  by_cases h : i = 1
  · rw [h,one_mul] at e
    exact .inr (mem_inter.mpr ⟨e ▸ ha,jy (h ▸ ne.symm)⟩)
  by_cases g : j = 1
  · rw [g,one_mul] at f
    exact .inr (mem_inter.mpr ⟨f ▸ hb,ix h⟩)
  left
  rcases hi.resolve_left h with rfl|rfl <;> rcases hj.resolve_left g with rfl|rfl
  · contradiction
  · exact mem_inter.mpr ⟨mem_image.mpr ⟨_,ha,e⟩,mem_image.mpr ⟨_,hb,f⟩⟩
  · exact mem_inter.mpr ⟨mem_image.mpr ⟨_,hb,f⟩,mem_image.mpr ⟨_,ha,e⟩⟩
  contradiction

theorem MixedRows.suffix_row (d : MixedRows x y u C)
    (h : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C a t) :
    (a = 1 ∨ a = x⁻¹ ∨ a = u ∨ a = u*y⁻¹) ∧
    (t ∈ doubleEnds x y C ∨ t ∈ otherEnds x y C) ∧
    (t ∈ C → a ≠ 1 ∧ a ≠ u) ∧ (t ∈ C.image (x*·) → a ≠ x⁻¹) ∧
    (t ∈ C.image (y*·) → a ≠ u*y⁻¹) := by
  obtain ⟨ha,ht,k⟩ := h
  obtain ⟨i,hi,p,hp,j,hj,q,hq,ne,e,f,_⟩ := two_columns d.bad ha ht k
  have nx : x⁻¹ ≠ 1 := inv_ne_one.mpr d.grid.xne
  have ny : u*y⁻¹ ≠ u := fun h => inv_ne_one.mpr d.grid.yne
    (mul_left_cancel (h.trans (mul_one _).symm))
  refine ⟨by simpa only [mem_insert,mem_singleton] using ha,
    repeated_suffix ⟨i,hi,p,hp,j,hj,q,hq,ne,e,f⟩,?_,?_,?_⟩
  · intro h
    constructor
    · intro r
      have eq := k (show x⁻¹ ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) by simp)
        (mul_mem_mul (by simp : x ∈ ({1,x,y} : Finset G)) h) (by rw [r];group)
      exact nx (eq.1.trans r)
    intro r
    have eq := k (show u*y⁻¹ ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) by simp)
      (mul_mem_mul (by simp : y ∈ ({1,x,y} : Finset G)) h) (by rw [r];group)
    exact ny (eq.1.trans r)
  · intro h r
    obtain ⟨c,hc,l⟩ := mem_image.mp h
    have eq := k (show (1:G) ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) by simp)
      (mul_mem_mul (by simp : (1:G) ∈ ({1,x,y} : Finset G)) hc) (by rw [r,← l];group)
    exact nx (eq.1.trans r).symm
  intro h r
  obtain ⟨c,hc,l⟩ := mem_image.mp h
  have eq := k (show u ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) by simp)
    (mul_mem_mul (by simp : (1:G) ∈ ({1,x,y} : Finset G)) hc) (by rw [r,← l];group)
  exact ny (eq.1.trans r).symm

theorem MixedRows.suffix_tie (d : MixedRows x y u C)
    (h : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C a t)
    (k : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C b t) (ne : a ≠ b) :
    t ∈ doubleEnds x y C ∧ (a = 1 ∧ b = u ∨ a = u ∧ b = 1) := by
  obtain ⟨ha,ht,ca,xa,ya⟩ := d.suffix_row h
  obtain ⟨hb,_,cb,xb,yb⟩ := d.suffix_row k
  rcases ht with e|f
  · have ⟨i,j⟩ := mem_inter.mp e
    exact ⟨e,by grind only⟩
  obtain ⟨c,r⟩ := mem_inter.mp f
  rcases mem_union.mp r with i|j <;> grind only

#print axioms from_grouped
#print axioms repeated_suffix
#print axioms MixedRows.suffix_row
#print axioms MixedRows.suffix_tie

end Kourovka.«20.12»

/-!
## All grouped suffix products count against the contact bound
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

noncomputable def tiedEnds (x y u : G) (C : Finset G) : Finset G := by
  classical
  exact (doubleEnds x y C).filter fun t =>
    UniqueMul {1,x⁻¹,u,u*y⁻¹} (({1,x,y} : Finset G)*C) 1 t ∧
    UniqueMul {1,x⁻¹,u,u*y⁻¹} (({1,x,y} : Finset G)*C) u t

theorem mem_tied : t ∈ tiedEnds x y u C ↔ t ∈ doubleEnds x y C ∧
    UniqueMul {1,x⁻¹,u,u*y⁻¹} (({1,x,y} : Finset G)*C) 1 t ∧
    UniqueMul {1,x⁻¹,u,u*y⁻¹} (({1,x,y} : Finset G)*C) u t := by
  classical
  simp [tiedEnds]

theorem MixedRows.tied_pair (d : MixedRows x y u C)
    (h : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C a t)
    (k : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C b t) (ne : a ≠ b) :
    t ∈ tiedEnds x y u C ∧ (a = 1 ∧ b = u ∨ a = u ∧ b = 1) := by
  obtain ⟨e,g⟩ := d.suffix_tie h k ne
  refine ⟨mem_tied.mpr ⟨e,?_⟩,g⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h.2.2,k.2.2⟩
  exact ⟨k.2.2,h.2.2⟩

theorem MixedRows.suffix_once (d : MixedRows x y u C)
    (h : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C a t) :
    t ∈ doubleEnds x y C ∪ otherEnds x y C ∧ t ∉ doubleEnds x y C ∩ otherEnds x y C := by
  obtain ⟨ha,ht,ca,xa,ya⟩ := d.suffix_row h
  refine ⟨mem_union.mpr ht,fun m => ?_⟩
  obtain ⟨j,k⟩ := mem_inter.mp m
  obtain ⟨l,r⟩ := mem_inter.mp j
  have z : t ∈ C := (mem_inter.mp k).1
  grind only

theorem MixedRows.tied_count (d : MixedRows x y u C) :
    #(grouped C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹) +
      2 * #(doubleEnds x y C ∩ otherEnds x y C) ≤
      #(doubleEnds x y C) + #(otherEnds x y C) + #(tiedEnds x y u C) := by
  let E := doubleEnds x y C
  let F := otherEnds x y C
  let K := tiedEnds x y u C
  let I := (E ∪ F) \ (E ∩ F)
  let P := grouped C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹
  let code : G × G → G × Bool :=
    fun p => (p.1⁻¹,decide (p.2⁻¹ = u ∧ p.1⁻¹ ∈ K))
  have bound : #P ≤ #((I ×ˢ {false}) ∪ (K ×ˢ {true})) := by
    apply card_le_card_of_injOn code
    · rintro ⟨s,a⟩ hs
      have inI : s⁻¹ ∈ I := mem_sdiff.mpr (d.suffix_once (from_grouped hs))
      by_cases h : a⁻¹ = u ∧ s⁻¹ ∈ K
      · exact mem_union_right _ (mem_product.mpr ⟨h.2,by simp [code,h.1,h.2]⟩)
      exact mem_union_left _ (mem_product.mpr ⟨inI,by simp only [code,mem_singleton];simp [h]⟩)
    rintro ⟨s,a⟩ hs ⟨r,b⟩ hr e
    have sr : s = r := inv_injective (congrArg Prod.fst e)
    subst r
    have h : a⁻¹ = u ∧ s⁻¹ ∈ K ↔ b⁻¹ = u ∧ s⁻¹ ∈ K := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd e
    by_cases eq : a⁻¹ = b⁻¹
    · rw [inv_injective eq]
    obtain ⟨j,l⟩ := d.tied_pair (from_grouped hs) (from_grouped hr) eq
    change s⁻¹ ∈ K at j
    grind only
  have le := bound.trans (card_union_le _ _)
  rw [card_product,card_product,card_singleton,card_singleton,mul_one,mul_one] at le
  have a := card_union_add_card_inter E F
  have c : #I = #(E ∪ F) - #(E ∩ F) := card_sdiff_of_subset
    (Subset.trans inter_subset_left subset_union_left)
  have i : #(E ∩ F) ≤ #(E ∪ F) := card_le_card (Subset.trans inter_subset_left subset_union_left)
  change #P + 2 * #(E ∩ F) ≤ #E + #F + #K
  omega

#print axioms mem_tied
#print axioms MixedRows.tied_pair
#print axioms MixedRows.suffix_once
#print axioms MixedRows.tied_count

end Kourovka.«20.12»

/-!
## A contact inequality with all suffixes and a penalty for triple coincidences
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

def mixedContacts (x y u : G) (C : Finset G) : Finset G :=
  let T := ({1,x,y} : Finset G)*C
  {1,x⁻¹}*T ∩ ({u,u*y⁻¹}*T)

noncomputable def suffixProducts (x y u : G) (C : Finset G) :=
  grouped C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹

theorem MixedRows.contact_total (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    #(mixedContacts x y u C) + #(suffixProducts x y u C) +
      2 * #(doubleEnds x y C ∩ otherEnds x y C) < 3*#C := by
  let T := ({1,x,y} : Finset G)*C
  let W := tiedEnds x y u C
  have inc : W ⊆ doubleEnds x y C := fun _ k => (mem_tied.mp k).1
  have sub : W ⊆ T := Subset.trans inc double_sub
  have lt : #W < #T := by
    obtain ⟨c,hc⟩ := d.last
    apply card_lt_card
    refine ⟨sub,fun h => ?_⟩
    have k : c ∈ T := mem_mul.mpr ⟨1,by simp,c,hc,one_mul _⟩
    have c1 : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 c :=
      ⟨by simp,k,(mem_tied.mp (h k)).2.1⟩
    exact (d.suffix_row c1).2.2.1 hc |>.1 rfl
  have h : #(mixedContacts x y u C) + #W < #T := by
    apply pr.remove (MixedRows.parts x y u) d.disjoint sub (Subset.refl _)
      (by simp) (by simp) (fun _ k => (mem_tied.mp k).2.1)
      (fun _ k => (mem_tied.mp k).2.2) _ _ lt
    · intro t ht i hi ne
      obtain ⟨a,ha,f⟩ := mem_image.mp (mem_inter.mp (inc ht)).1
      have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ne)
      exact ⟨a,mem_mul.mpr ⟨1,by simp,a,ha,one_mul _⟩,by rw [e,← f];group⟩
    intro t ht i hi ne
    obtain ⟨a,ha,f⟩ := mem_image.mp (mem_inter.mp (inc ht)).2
    have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ne)
    exact ⟨a,mem_mul.mpr ⟨1,by simp,a,ha,one_mul _⟩,by rw [e,← f];group⟩
  have count := suffix_account x y C
  have sum := d.tied_count
  unfold suffixProducts
  unfold T W at h
  omega

theorem MixedRows.cover_contacts (d : MixedRows x y u C) :
    totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C ≤ 2 * #(mixedContacts x y u C) := by
  have l : singles {1,x⁻¹} {1,x,y} C ⊆ mixedContacts x y u C :=
    fun _ k => (mem_singles.mp k).both d.bad (MixedRows.parts x y u)
  have r : #(singles {1,y⁻¹} {1,x,y} C) ≤ #(mixedContacts x y u C) := by
    apply card_le_card_of_injOn (u*·) _ (fun _ _ _ _ => mul_left_cancel)
    intro p hp
    have h := mem_singles.mp hp
    have eq : ({1,y,x} : Finset G) = {1,x,y} := by ext t;simp [or_comm]
    have k := d.swap.cross (p := p) (by rwa [eq])
    rw [eq,inv_inv,mul_assoc] at k
    refine mem_inter.mpr ⟨k,?_⟩
    have hmem := h.mem
    rw [mul_assoc] at hmem
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_mul.mp hmem
    change u*(i*t) ∈ ({u,u*y⁻¹} : Finset G)*(({1,x,y} : Finset G)*C)
    rw [← mul_assoc u i t]
    have row : u*i ∈ ({u,u*y⁻¹} : Finset G) := by
      rcases mem_insert.mp hi with e|e
      · simp [e]
      simp [mem_singleton.mp e]
    exact mul_mem_mul row ht
  have h := card_le_card l
  unfold totalSingles
  omega

theorem MixedRows.suffix_lower (d : MixedRows x y u C) :
    #C * 2 ≤ #(suffixProducts x y u C) * (#C - 2) := by
  have h := grouped_bound d.up
    (A := C⁻¹) (B := ({1,x,y} : Finset G)⁻¹) (C := ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹)
    (fun t => d.bad (reverse_triple t)) (by simp) (by simp)
  rwa [card_inv] at h

theorem MixedRows.twenty (d : MixedRows x y u C) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C +
      4 * #(doubleEnds x y C ∩ otherEnds x y C) ≤ 20 := by
  have h := d.suffix_lower
  rw [size] at h
  have k := d.contact_total pr
  have l := d.cover_contacts
  omega

#print axioms MixedRows.contact_total
#print axioms MixedRows.cover_contacts
#print axioms MixedRows.suffix_lower
#print axioms MixedRows.twenty

end Kourovka.«20.12»
