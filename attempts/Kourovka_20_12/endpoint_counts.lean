/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import two_step_returns

@[expose] public section

/-!
## The two occupied destinations in the exceptional square case
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {F : Finset (Set G)} {c : G}

omit [DecidableEq G] in
theorem moving_square (sq : y^2 = x^2)
    (no : ∀ n : ℕ, 0 < n → t*x^n*t⁻¹ ∉ J) (le : #F ≤ 2)
    (a : position J (t*x) ∈ F) (b : position J (t*y) ∈ F)
    (g : position J (t*(x⁻¹*y⁻¹)) ∈ F) : position J (t*(x⁻¹)^2) ∈ F := by
  have e : position J (t*x) ≠ position J (t*(x⁻¹*y⁻¹)) := by
    intro h
    apply no 6 (by decide)
    have r := J.pow_mem (position_eq.mp h) 2
    have k : (x*(x⁻¹*y⁻¹)⁻¹)^2 = x^6 := by
      calc
        _ = x*y*x^2*y*x := by rw [pow_two,pow_two];group
        _ = x*y^4*x := by rw [← sq];group
        _ = x^6 := by rw [show y^4 = (y^2)^2 by rw [← pow_mul],sq];group
    rw [show t*x*(t*(x⁻¹*y⁻¹))⁻¹ = t*(x*(x⁻¹*y⁻¹)⁻¹)*t⁻¹ by group,conj_pow,k] at r
    exact r
  have f : position J (t*y) ≠ position J (t*(x⁻¹*y⁻¹)) := by
    intro h
    apply no 3 (by decide)
    rw [show t*x^3*t⁻¹ = t*y*(t*(x⁻¹*y⁻¹))⁻¹ by
      rw [pow_succ,← sq,pow_two];group]
    exact position_eq.mp h
  have k := (at_most_pair le a g e b).resolve_right f
  have l : position J (t*y⁻¹) = position J (t*x⁻¹) := by
    calc
      _ = position J (t*y*(y^2)⁻¹) := by rw [pow_two];group
      _ = position J (t*x*(x^2)⁻¹) := by rw [sq,pos_shift k]
      _ = _ := by rw [pow_two];group
  rw [← mul_assoc,pos_shift l.symm,mul_assoc,← pow_two] at g
  rwa [inv_pow,sq,← inv_pow] at g

theorem TwoLayers.pair_four (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (per : u^2 ∉ middleGroup x y) (hc : c ∈ C)
    (eq : column (middleGroup x y) C c = {c,y⁻¹*c}) :
    4 ≤ #(sites (middleGroup x y) C) := by
  by_contra! lt
  have small : #(sites (middleGroup x y) C) ≤ 3 := by omega
  have mx : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers _
  by_cases sq : y^2 = x^2
  · have ne : x ≠ (x⁻¹)^2 := by
      intro e
      apply positive_power_ne d.up d.xne (show 0 < 3 by decide)
      calc
        x^3 = x^2*x := pow_succ _ _
        _ = x^2*(x⁻¹)^2 := congrArg (x^2*·) e
        _ = 1 := by rw [inv_pow,mul_inv_cancel]
    have sub : ∀ a ∈ ({x,(x⁻¹)^2} : Finset G), a ∈ Subgroup.zpowers x := by
      simp [mx]
    have bad := d.axis_size hy per hc (show ({x,(x⁻¹)^2} : Finset G).Nonempty by simp) sub (by
      intro t ht p hp
      obtain ⟨F,inc,le,hit⟩ := d.small_pair_sites hy eq hc small ht
      apply inc
      rcases mem_insert.mp hp with e|e
      · rw [e];exact hit _ (d.core (by simp [pairSingles]))
      rw [mem_singleton.mp e]
      exact moving_square sq (d.skew_both hy ht) le
        (hit _ (d.core (by simp [pairSingles]))) (hit _ (d.core (by simp [pairSingles])))
        (hit _ (d.core (by simp [pairSingles]))))
    rw [card_pair ne] at bad
    omega
  have sub : ∀ a ∈ ({x,1} : Finset G), a ∈ Subgroup.zpowers x := by simp [mx]
  have bad := d.axis_size hy per hc (show ({x,1} : Finset G).Nonempty by simp) sub (by
    intro t ht p hp
    obtain ⟨F,inc,le,hit⟩ := d.small_pair_sites hy eq hc small ht
    apply inc
    rcases mem_insert.mp hp with e|e
    · rw [e];exact hit _ (d.core (by simp [pairSingles]))
    rw [mem_singleton.mp e,mul_one]
    exact moving_centre (y := y) (d.skew_both hy ht) le
      (hit _ (d.core (by simp [pairSingles]))) (hit _ (d.core (by simp [pairSingles])))
      (hit _ (d.rest sq).1) (hit _ (d.rest sq).2) (hit _ (d.core (by simp [pairSingles]))))
  rw [card_pair d.xne] at bad
  omega

#print axioms moving_square
#print axioms TwoLayers.pair_four

end Kourovka.«20.12»

/-!
## Two distinct occupied cosets containing a pair each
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

theorem other_collision (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : c ∈ C) (sub : ∀ i ∈ B, i ∈ J) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ c ∧ b ≠ c ∧ a ≠ b ∧ b*a⁻¹ ∈ J := by
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun h => bad (reverse_triple h)
  obtain ⟨t,act,off⟩ := active_avoiding h2 rev hb.inv ha.inv (inv_mem_inv hc)
  obtain ⟨i,hi,a,h,j,hj,b,k,ne,e,f⟩ := (act.multiple rev).reversed
  refine ⟨a,h,b,k,?_,?_,?_,?_⟩
  · rintro rfl
    exact off (Uses.reversed ⟨h,_,hi,e⟩)
  · rintro rfl
    exact off (Uses.reversed ⟨k,_,hj,f⟩)
  · rintro rfl
    exact ne (mul_right_cancel (e.trans f.symm))
  rw [show b*a⁻¹ = j⁻¹*i by rw [show b = j⁻¹*(i*a) by
    rw [e,← f,inv_mul_cancel_left]];group]
  exact J.mul_mem (J.inv_mem (sub _ hj)) (sub _ hi)

theorem avoid_column_pair (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : c ∈ C) (sub : ∀ i ∈ B, i ∈ J)
    (light : ∀ v ∈ C, #(column J C v) ≤ 2) :
    ∃ a ∈ C, position J a ≠ position J c ∧ #(column J C a) = 2 := by
  obtain ⟨a,h,b,k,ac,bc,ab,eq⟩ := other_collision h2 bad ha hb hc sub
  have i := column_center J h
  have j : b ∈ column J C a := mem_column.mpr ⟨k,eq⟩
  refine ⟨a,h,?_,(light _ h).antisymm ?_⟩
  · intro same
    have r : c ∈ column J C a := mem_column.mpr ⟨hc,position_eq.mp same.symm⟩
    exact (two_after_erase (light _ h) i j r ab).elim ac bc
  by_contra! low
  exact ab (card_le_one.mp (by omega : #(column J C a) ≤ 1) _ i _ j)

theorem find_two_pairs (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (sub : ∀ i ∈ B, i ∈ J)
    (light : ∀ v ∈ C, #(column J C v) ≤ 2) :
    ∃ a ∈ C, ∃ b ∈ C, position J a ≠ position J b ∧
      #(column J C a) = 2 ∧ #(column J C b) = 2 := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨a,h,_,i⟩ := avoid_column_pair h2 bad ha hb hv sub light
  obtain ⟨b,k,ne,j⟩ := avoid_column_pair h2 bad ha hb h sub light
  exact ⟨a,h,b,k,ne.symm,i,j⟩

omit [DecidableEq G] in
theorem apart_column_pair (e : position J a ≠ position J b) (C : Finset G) :
    ApartColumns J (column J C a) (column J C b) := by
  intro i hi j hj k
  exact e (((position_eq.mpr (mem_column.mp hi).2).symm.trans (position_eq.mpr k).symm).trans
    (position_eq.mpr (mem_column.mp hj).2))

omit [DecidableEq G] in
theorem column_base (ha : a ∈ column J C c) :
    a ∈ C ∧ column J C a = column J C c :=
  ⟨(mem_column.mp ha).1,linked_columns (mem_column.mp ha).2 C⟩

#print axioms other_collision
#print axioms avoid_column_pair
#print axioms find_two_pairs
#print axioms apart_column_pair
#print axioms column_base

end Kourovka.«20.12»

/-!
## The cost of two paired columns and a bound for the whole last factor
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {c : G} {k : ℕ}

omit [DecidableEq G] in
theorem two_pairs_count (hc : a ∈ C) (hd : b ∈ C) (eq : position J a ≠ position J b)
    (l : #(column J C a) = 2) (k : #(column J C b) = 2) :
    #(sites J C) + 2 ≤ #C := by
  classical
  let P := column J C a
  let Q := column J C b
  have sub : P ∪ Q ⊆ C := union_subset column_subset column_subset
  have sep : ApartColumns J P Q := apart_column_pair eq C
  have diff : Disjoint P Q := disjoint_left.mpr fun i hi h => sep i hi i h (by simp)
  have sites' : #(sites J (P ∪ Q)) = 2 := by
    rw [sep.site_count,(SameColumn.column _ _ _).site_count ⟨_,column_center _ hc⟩,
      (SameColumn.column _ _ _).site_count ⟨_,column_center _ hd⟩]
  have small := sites_charge J C (P ∪ Q)
  rw [sites',card_sdiff_of_subset sub,card_union_of_disjoint diff,l,k] at small
  have le := card_le_card sub
  rw [card_union_of_disjoint diff,l,k] at le
  omega

theorem column_account (sub : ∀ a ∈ L*B, a ∈ J)
    (cost : ∀ c ∈ C, shortfall L B (column J C c) ≤ 1 + (#(column J C c)-1)*r) :
    shortfall L B C ≤ #(sites J C) + (#C-#(sites J C))*r := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with h|⟨c,hc⟩
    · simp [h,shortfall]
    let P := column J C c
    let R := C \ P
    have eq : P ∪ R = C := union_sdiff_of_subset column_subset
    have lt : R ⊂ C :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hc)).2 (column_center J hc)⟩
    have rem := ih R lt (fun v hv => by
      rw [column_disjoint hv]
      exact cost v (mem_sdiff.mp hv).1)
    have sep : ApartColumns J P R := fun _ ha _ hv k =>
      (mem_sdiff.mp hv).2 (column_link ha (mem_column.mpr ⟨(mem_sdiff.mp hv).1,k⟩))
    have diff : Disjoint P R := disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 hi
    have pos : 0 < #P := card_pos.mpr ⟨_,column_center _ hc⟩
    have sz : #(sites J P) = 1 := (SameColumn.column _ _ _).site_count ⟨_,column_center _ hc⟩
    have le := sites_le J R
    have plus : #P + #R - (1+#(sites J R)) = #P-1 + (#R-#(sites J R)) := by omega
    have part : shortfall L B P ≤ 1 + (#P-1)*r := cost c hc
    rw [← eq,sep.site_count,sz,card_union_of_disjoint diff,plus,add_mul]
    have h := shortfall_union (sep.products sub)
    omega

theorem TwoLayers.two_costs (d : TwoLayers x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (all : ∀ c ∈ C, AnchorColumn x y (column J C c)) :
    #(sites J C) + 2 ≤ #C ∧
    2*(#(sites (Subgroup.zpowers u) (fiveGrid x y))+1) ≤ shortfall {1,x⁻¹} {1,x,y} C := by
  obtain ⟨a,ha,b,hb,eq,l,k⟩ := find_two_pairs d.up d.bad (by simp) (by simp) d.last
    (J := J) (by simp [hx,hy]) (fun _ h => (all _ h).small)
  obtain ⟨v,p⟩ := (all _ ha).pair_of_two l
  obtain ⟨w,q⟩ := (all _ hb).pair_of_two k
  refine ⟨two_pairs_count ha hb eq l k,?_⟩
  have cost := two_site_singles d.up d.une (Subgroup.mem_zpowers u) d.split
    (mul_subset_mul_left column_subset) (mul_subset_mul_left column_subset)
    ((apart_column_pair eq C).products (five_grid_mem hx hy))
  have s := d.paired_gain p
  have t := d.paired_gain q
  unfold shortfall
  rw [five_grid] at cost ⊢
  omega

#print axioms two_pairs_count
#print axioms column_account
#print axioms TwoLayers.two_costs

end Kourovka.«20.12»

/-!
## Counting small windows in two injective orbits
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {Ω : Type*} {f g : ℕ → Ω} {F : Finset Ω}
variable {a b : Equiv.Perm Ω}

/-- The two orbit lists are indexed so the current points have index one. -/
structure PairedOrbit (a : Equiv.Perm Ω) (f g : ℕ → Ω) : Prop where
  left : Function.Injective f
  right : Function.Injective g
  next : ∀ i, a (f i) = f (i+1)
  step : ∀ i, a (g i) = g (i+1)
  apart : f 1 ≠ g 1

theorem PairedOrbit.reverse (h : PairedOrbit a f g) : PairedOrbit a g f :=
  ⟨h.right,h.left,h.step,h.next,h.apart.symm⟩

theorem PairedOrbit.link (h : PairedOrbit a f g) (i j : ℕ) :
    f i = g j ↔ f (i+1) = g (j+1) := by
  rw [← h.next,← h.step,a.injective.eq_iff]

theorem orbit_four (inj : Function.Injective f)
    (p : f 0 ∈ F) (q : f 1 ∈ F) (r : f 2 ∈ F) (s : f 3 ∈ F) : 4 ≤ #F := by
  classical
  have sub : (range 4).image f ⊆ F := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have lt := mem_range.mp hi
    interval_cases i <;> assumption
  simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

theorem four_through {p q r s : Ω} (u : p ∈ F) (v : q ∈ F) (w : r ∈ F) (z : s ∈ F)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    4 ≤ #F := by
  classical
  have sub : ({p,q,r,s} : Finset Ω) ⊆ F := by simp [insert_subset_iff,singleton_subset_iff,u,v,w,z]
  simpa only [card_insert_of_notMem (show p ∉ ({q,r,s} : Finset Ω) by simp [pq,pr,ps]),
    card_insert_of_notMem (show q ∉ ({r,s} : Finset Ω) by simp [qr,qs]),
    card_pair rs] using card_le_card sub

theorem PairedOrbit.singleton (h : PairedOrbit a f g) (b : Equiv.Perm Ω)
    (u : f 0 ∈ F) (v : f 2 ∈ F) (w : g 0 ∈ F) (z : g 2 ∈ F)
    (l₀ : b (f 0) ∈ F) (l₁ : b (f 1) ∈ F) (r₀ : b (g 0) ∈ F) (r₁ : b (g 1) ∈ F) :
    4 ≤ #F := by
  by_cases p : f 1 = g 0
  · exact orbit_four h.left u (p.symm ▸ w) v
      (((h.link 2 1).mp ((h.link 1 0).mp p)).symm ▸ z)
  by_cases q : g 1 = f 0
  · exact orbit_four h.right w (q.symm ▸ u) z
      (((h.reverse.link 2 1).mp ((h.reverse.link 1 0).mp q)).symm ▸ v)
  have ne : f 0 ≠ g 0 := fun e => h.apart ((h.link 0 0).mp e)
  exact four_through l₀ l₁ r₀ r₁ (b.injective.ne (h.left.ne (by decide)))
    (b.injective.ne ne) (b.injective.ne (Ne.symm q)) (b.injective.ne p)
    (b.injective.ne h.apart) (b.injective.ne (h.right.ne (by decide)))

#print axioms PairedOrbit.reverse
#print axioms PairedOrbit.link
#print axioms orbit_four
#print axioms four_through
#print axioms PairedOrbit.singleton

end Kourovka.«20.12»

/-!
## When two three-point windows must cover at least five points
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {Ω : Type*} {f g : ℕ → Ω} {F : Finset Ω}
variable {a b : Equiv.Perm Ω}

theorem PairedOrbit.not_next (h : PairedOrbit a f g) (b : Equiv.Perm Ω)
    {i j : ℕ} (neq : i ≠ j+1)
    (l : b (f 1) = f i) (r : b (g 0) = g j) : f 1 ≠ g 0 := by
  intro eq
  have all (n : ℕ) : f (n+1) = g n := by
    induction n with
    | zero => exact eq
    | succ n ih => exact (h.link _ _).mp ih
  exact neq (h.left (l.symm.trans ((congrArg b eq).trans (r.trans (all j).symm))))

theorem PairedOrbit.five (h : PairedOrbit a f g) (b : Equiv.Perm Ω)
    {i j : ℕ} (neq : i ≠ j+1)
    (l₀ : b (f 0) = f j) (l₁ : b (f 1) = f i)
    (r₀ : b (g 0) = g j) (r₁ : b (g 1) = g i)
    (l : ∀ n ≤ 2, f n ∈ F) (r : ∀ n ≤ 2, g n ∈ F) : 5 ≤ #F := by
  classical
  have p := h.not_next b neq l₁ r₀
  have q := h.reverse.not_next b neq r₁ l₀
  let D := (F.erase (f 1)).erase (g 1)
  by_contra! small
  have le : #D ≤ 2 := by
    have a : g 1 ∈ F.erase (f 1) := mem_erase.mpr ⟨h.apart.symm,r 1 (by decide)⟩
    unfold D
    rw [card_erase_of_mem a,card_erase_of_mem (l 1 (by decide))]
    omega
  have l0 : f 0 ∈ D := mem_erase.mpr ⟨q.symm,mem_erase.mpr
    ⟨h.left.ne (by decide),l 0 (by decide)⟩⟩
  have l2 : f 2 ∈ D := mem_erase.mpr ⟨fun e => p ((h.link 1 0).mpr e),
    mem_erase.mpr ⟨h.left.ne (by decide),l 2 le_rfl⟩⟩
  have r0 : g 0 ∈ D := mem_erase.mpr ⟨h.right.ne (by decide),
    mem_erase.mpr ⟨p.symm,r 0 (by decide)⟩⟩
  have r2 : g 2 ∈ D := mem_erase.mpr ⟨h.right.ne (by decide),mem_erase.mpr
    ⟨fun e => q ((h.reverse.link 1 0).mpr e),r 2 le_rfl⟩⟩
  have s := (at_most_pair le l0 l2 (h.left.ne (by decide)) r0).resolve_left (fun e => h.apart ((h.link 0 0).mp e.symm))
  have t := (at_most_pair le l0 l2 (h.left.ne (by decide)) r2).resolve_right (fun e => h.apart ((h.link 1 1).mpr e.symm))
  exact (by decide : (0 : ℕ) ≠ 4) (h.left (t.symm.trans
    ((h.reverse.link 1 3).mp ((h.reverse.link 0 2).mp s))))

#print axioms PairedOrbit.not_next
#print axioms PairedOrbit.five

end Kourovka.«20.12»
