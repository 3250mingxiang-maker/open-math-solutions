/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relative_axis
public import column_bounds
public import return_counts
public import outside72
public import square_pads
public import quotient_maps
public import extra_edges

@[expose] public section

/-!
## One possible overlap of consecutive copies
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {c : G}

theorem TwoLayers.step_off (d : TwoLayers x y u C) : u ∉ fiveGrid x y := by
  intro h
  rw [← five_grid] at h
  obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp h
  have left : a ∈ rowSet ({1,x⁻¹,u,u*x⁻¹} : Finset G) {1,x,y} 1 := by
    rcases mem_insert.mp ha with f|f
    · rw [f]
      exact mem_rowSet.mpr ⟨by simp,1,by simp,one_mul _⟩
    rw [mem_singleton.mp f]
    exact mem_rowSet.mpr ⟨by simp,x,by simp,inv_mul_cancel _⟩
  apply disjoint_left.mp d.marked.disjoint left
  exact mem_rowSet.mpr ⟨by simp only [mem_insert,mem_singleton] at ha ⊢;tauto,_,hb,e⟩

theorem TwoLayers.one_return (d : TwoLayers x y u C) :
    #(returns u (fiveGrid x y)) ≤ 1 := by
  by_cases h : y ∈ powerGroup x
  · have all : ∀ g ∈ fiveGrid x y, g ∈ powerGroup x := by
      rw [← five_grid]
      exact five_grid_mem (powerGroup_self x) h
    apply card_le_one.mpr
    intro a ha
    obtain ⟨k,m⟩ := mem_returns.mp ha
    have inK := (powerGroup x).mul_mem (all _ m) ((powerGroup x).inv_mem (all _ k))
    exact (d.power_out h (by simpa using inK)).elim
  exact five_returns d.up h (by simpa only [pow_one] using d.avoid (show 0 < 1 by decide))

theorem TwoLayers.no_three (d : TwoLayers x y u C) (ha : a ∈ fiveGrid x y)
    (b : u*a ∈ fiveGrid x y) (e : u*(u*a) ∈ fiveGrid x y) : False := by
  have h := card_le_one.mp d.one_return a (mem_returns.mpr ⟨ha,b⟩) (u*a)
    (mem_returns.mpr ⟨b,e⟩)
  exact d.une (mul_right_cancel (h.symm.trans (one_mul a).symm))

theorem TwoLayers.unique_neighbor (d : TwoLayers x y u C)
    (hv : v ∈ fiveGrid x y) (ne : v ≠ 1) (hc : c ∈ C)
    (only : UniqueMul (fiveGrid x y) C v c) :
    u⁻¹*(v*c) ∈ fiveGrid x y*C ∧ u*(v*c) ∈ fiveGrid x y*C := by
  have one := (d.single_cell c hv ne).extend (singleton_subset_iff.mpr hc) (by
    intro p hp w hw e
    rw [five_grid] at hp
    exact mem_singleton.mpr (only hp hw e).2)
  rw [← five_grid]
  exact one.neighbors d.split

#print axioms TwoLayers.step_off
#print axioms TwoLayers.one_return
#print axioms TwoLayers.no_three
#print axioms TwoLayers.unique_neighbor

end Kourovka.«20.12»

/-!
## Which positions can be active on a long interval of rows?
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {g c : G}

theorem mem_initial : v ∈ initialPowers u n ↔ ∃ k ≤ n, u^k = v := by
  simp only [initialPowers,mem_image,mem_range,Nat.lt_succ_iff]

theorem at_initial (u : G) (h : m ≤ n) : u^m ∈ initialPowers u n :=
  mem_initial.mpr ⟨_,h,rfl⟩

theorem initial_one (u : G) (n : ℕ) : (1:G) ∈ initialPowers u n := by
  simpa only [pow_zero] using at_initial u (Nat.zero_le n)

structure InWindow (u : G) (P C : Finset G) (n : ℕ) (g c : G) : Prop where
  last : c ∈ C
  only : UniqueMul (initialPowers u n * P) C g c

theorem InWindow.hit (h : InWindow u P C n g c) (k : m ≤ n)
    (hv : v*c ∈ P*C) (e : u^m*v = g) : v ∈ P := by
  obtain ⟨a,ha,b,hb,r⟩ := mem_mul.mp hv
  have eq := h.only (mul_mem_mul (at_initial u k) ha) hb (by
    rw [mul_assoc,r,← mul_assoc,e])
  exact mul_left_cancel (eq.1.trans e.symm) ▸ ha

theorem InWindow.entry (h : InWindow u P C n g c) (k : m ≤ n)
    (e : u^m*v = g) : UniqueMul P C v c :=
  drop_multiplier (at_initial u k) (by rw [e];exact h.only)

theorem InWindow.next (h : InWindow u (fiveGrid x y) C n g c)
    (d : TwoLayers x y u C) (k : m < n) (hv : v ∈ fiveGrid x y)
    (ne : v ≠ 1) (e : u^m*v = g) :
    u⁻¹*v ∈ fiveGrid x y ∧ u^(m+1)*(u⁻¹*v) = g := by
  have eq : u^(m+1)*(u⁻¹*v) = g := by rw [pow_succ,mul_assoc (u^m),mul_inv_cancel_left,e]
  have mem := (d.unique_neighbor hv ne h.last (h.entry k.le e)).1
  rw [← mul_assoc] at mem
  exact ⟨h.hit k mem eq,eq⟩

theorem InWindow.prev (h : InWindow u (fiveGrid x y) C n g c)
    (d : TwoLayers x y u C) (k : m+1 ≤ n) (hv : v ∈ fiveGrid x y)
    (ne : v ≠ 1) (e : u^(m+1)*v = g) :
    u*v ∈ fiveGrid x y ∧ u^m*(u*v) = g := by
  have eq : u^m*(u*v) = g := by rw [← mul_assoc,← pow_succ,e]
  have mem := (d.unique_neighbor hv ne h.last (h.entry k e)).2
  rw [← mul_assoc] at mem
  exact ⟨h.hit (by omega) mem eq,eq⟩

theorem InWindow.center (h : InWindow u (fiveGrid x y) C n g c)
    (d : TwoLayers x y u C) (size : 2 ≤ n) (k : m ≤ n)
    (hv : v ∈ fiveGrid x y) (e : u^m*v = g) : v = 1 := by
  by_contra nv
  cases m with
  | zero =>
    obtain ⟨b,f⟩ := h.next d (by omega : 0 < n) hv nv e
    have nb : u⁻¹*v ≠ 1 := fun r => d.step_off (by rwa [inv_mul_eq_one.mp r])
    have a := (h.next d (by omega : 0+1 < n) b nb f).1
    exact d.reverse.no_three hv b a
  | succ m =>
    obtain ⟨b,f⟩ := h.prev d k hv nv e
    cases m with
    | zero =>
      have a := (h.next d (by omega : 0+1 < n) hv nv e).1
      exact d.no_three a (by rwa [mul_inv_cancel_left]) (by rwa [mul_inv_cancel_left])
    | succ m =>
      have nb : u*v ≠ 1 := fun r => d.reverse.step_off (by rwa [← eq_inv_of_mul_eq_one_right r])
      have a := (h.prev d (by omega : m+1 ≤ n) b nb f).1
      exact d.no_three hv b a

#print axioms mem_initial
#print axioms at_initial
#print axioms initial_one
#print axioms InWindow.hit
#print axioms InWindow.entry
#print axioms InWindow.next
#print axioms InWindow.prev
#print axioms InWindow.center

end Kourovka.«20.12»

/-!
## An unoccupied ray through any surviving last coordinate
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {c g : G}

def EmptyRay (u : G) (D : Finset G) (c : G) : Prop :=
  ∀ k : ℕ, 0 < k → u^k*c ∉ D

def EndsBy (u : G) (D C : Finset G) (n : ℕ) : Prop :=
  ∀ c ∈ C, (∀ k : ℕ, 0 < k → k ≤ n → u^k*c ∉ D) → EmptyRay u D c

omit [DecidableEq G] in
theorem EndsBy.mono (h : EndsBy u D C n) (le : n ≤ m) : EndsBy u D C m :=
  fun c hc a => h c hc (fun k hk b => a k hk (b.trans le))

omit [DecidableEq G] in
theorem some_end (u : G) (D C : Finset G) : ∃ n, EndsBy u D C n := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨0,by simp [EndsBy]⟩
  | @insert c C _ ih =>
    obtain ⟨n,h⟩ := ih
    by_cases ray : EmptyRay u D c
    · exact ⟨n,fun t ht a => (mem_insert.mp ht).elim (fun e => e.symm ▸ ray)
        (fun k => h _ k a)⟩
    unfold EmptyRay at ray
    push Not at ray
    obtain ⟨k,hk,hit⟩ := ray
    refine ⟨n+k,?_⟩
    intro t ht a
    rcases mem_insert.mp ht with rfl|ht
    · exact (a k hk (by omega) hit).elim
    exact h.mono (Nat.le_add_right n k) t ht a

omit [DecidableEq G] in
theorem both_ends (u : G) (D C : Finset G) :
    ∃ n, 1 ≤ n ∧ EndsBy u D C n ∧ EndsBy u⁻¹ D C n := by
  obtain ⟨n,a⟩ := some_end u D C
  obtain ⟨m,b⟩ := some_end u⁻¹ D C
  exact ⟨n+m+1,by omega,a.mono (by omega),b.mono (by omega)⟩

theorem InWindow.power (h : InWindow u (fiveGrid x y) C n g c)
    (d : TwoLayers x y u C) (size : 2 ≤ n)
    (hg : g ∈ initialPowers u n * fiveGrid x y) : ∃ j ≤ n, u^j = g := by
  obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp hg
  obtain ⟨j,jk,rfl⟩ := mem_initial.mp ha
  rw [h.center d size jk hb e,mul_one] at e
  exact ⟨j,jk,e⟩

theorem InWindow.blank (h : InWindow u (fiveGrid x y) C n g c)
    (d : TwoLayers x y u C) (size : 2 ≤ n) (k : m ≤ n)
    (ne : v ≠ 1) (e : u^m*v = g) : v*c ∉ fiveGrid x y*C :=
  fun hit => ne (h.center d size k (h.hit k hit e) e)

theorem InWindow.avoid_pos (h : InWindow u (fiveGrid x y) C n (u^m) c)
    (d : TwoLayers x y u C) (size : 2 ≤ n) (k : m ≤ n)
    (lo : 0 < r) (hi : r ≤ m) : u^r*c ∉ fiveGrid x y*C := by
  apply h.blank d size (show m-r ≤ n by omega) (positive_power_ne d.up d.une lo)
  rw [← pow_add,Nat.sub_add_cancel hi]

theorem InWindow.avoid_neg (h : InWindow u (fiveGrid x y) C n (u^m) c)
    (d : TwoLayers x y u C) (size : 2 ≤ n)
    (lo : 0 < r) (hi : m+r ≤ n) : (u⁻¹)^r*c ∉ fiveGrid x y*C := by
  apply h.blank d size hi (positive_power_ne d.up d.reverse.une lo)
  rw [pow_add,inv_pow,mul_inv_cancel_right]

theorem InWindow.ray (h : InWindow u (fiveGrid x y) C n (u^m) c)
    (d : TwoLayers x y u C) (size : 2 ≤ n) (k : m ≤ n) (long : 2*r ≤ n)
    (pos : EndsBy u (fiveGrid x y*C) C r) (neg : EndsBy u⁻¹ (fiveGrid x y*C) C r) :
    EmptyRay u (fiveGrid x y*C) c ∨ EmptyRay u⁻¹ (fiveGrid x y*C) c := by
  by_cases s : r ≤ m
  · exact .inl (pos _ h.last (fun _ lo hi => h.avoid_pos d size k lo (hi.trans s)))
  exact .inr (neg _ h.last (fun _ lo hi => h.avoid_neg d size lo (by omega)))

#print axioms EndsBy.mono
#print axioms some_end
#print axioms both_ends
#print axioms InWindow.power
#print axioms InWindow.blank
#print axioms InWindow.avoid_pos
#print axioms InWindow.avoid_neg
#print axioms InWindow.ray

end Kourovka.«20.12»

/-!
## Private rows at either extreme or two adjacent translations
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {X : Finset G} {g c : G}

def FlankedSource (u : G) (X : Finset G) (n : ℕ) (g : G) : Prop :=
  g ∈ X*initialPowers u n ∧ g*u ∈ X*initialPowers u n ∧ g*u⁻¹ ∈ X*initialPowers u n

theorem forward_stage (ha : a ∈ X) (k : m < n) (e : a*u^m = g) :
    g*u ∈ X*initialPowers u n := by
  rw [← e,mul_assoc,← pow_succ]
  exact mul_mem_mul ha (at_initial u k)

theorem backward_stage (ha : a ∈ X) (k : m ≤ n) (h : 0 < m) (e : a*u^m = g) :
    g*u⁻¹ ∈ X*initialPowers u n := by
  cases m with
  | zero => omega
  | succ m =>
    rw [← e,mul_assoc,pow_succ,mul_inv_cancel_right]
    exact mul_mem_mul ha (at_initial u (by omega))

theorem initial_row (ha : a ∈ X) (k : m ≤ n) (e : a*u^m = g) : g ∈ X*initialPowers u n := by
  rw [← e]
  exact mul_mem_mul ha (at_initial u k)

theorem TwoLayers.from_source (d : TwoLayers x y u C) (hn : 2 ≤ n)
    (hc : c ∈ C) (one : UniqueMul (X*(initialPowers u n*fiveGrid x y)) C g c)
    (hp : p ∈ source X (initialPowers u n*fiveGrid x y) g) :
    ∃ i ≤ n, p = u^i ∧ ∃ a ∈ X, a*u^i = g := by
  have h : InWindow u (fiveGrid x y) C n p c := ⟨hc,source_unique one hp⟩
  obtain ⟨hp,hx⟩ := mem_source.mp hp
  obtain ⟨i,k,e⟩ := h.power d hn hp
  exact ⟨_,k,e.symm,g*p⁻¹,hx,by rw [e,inv_mul_cancel_right]⟩

theorem TwoLayers.edge_source (d : TwoLayers x y u C) (hn : 2 ≤ n)
    (hc : c ∈ C) (one : UniqueMul (X*(initialPowers u n*fiveGrid x y)) C g c)
    (off : ¬ FlankedSource u X n g)
    (hp : p ∈ source X (initialPowers u n*fiveGrid x y) g) :
    p = 1 ∨ p = u^n := by
  obtain ⟨i,k,rfl,a,ha,e⟩ := d.from_source hn hc one hp
  by_cases lo : i = 0
  · exact .inl (by rw [lo,pow_zero])
  by_cases hi : i = n
  · exact .inr (by rw [hi])
  exact (off ⟨initial_row ha k e,forward_stage ha (by omega) e,backward_stage ha k (by omega) e⟩).elim

theorem TwoLayers.edge_count (d : TwoLayers x y u C) (hn : 2 ≤ n)
    (hg : g ∈ X*(initialPowers u n*fiveGrid x y)) (hc : c ∈ C)
    (one : UniqueMul (X*(initialPowers u n*fiveGrid x y)) C g c)
    (off : ¬ FlankedSource u X n g) :
    #(source X (initialPowers u n*fiveGrid x y) g) = 1 := by
  let R := source X (initialPowers u n*fiveGrid x y) g
  have incl : R ⊆ {1,u^n} := by
    intro a ha
    simpa only [mem_insert,mem_singleton] using d.edge_source hn hc one off ha
  rcases binary_subset incl with le|⟨_,eq⟩
  · have k : 0 < #R := card_pos.mpr (source_nonempty hg)
    change #R = 1
    omega
  have l := (mem_source.mp (show (1:G) ∈ R by simp [eq])).2
  have r := (mem_source.mp (show u^n ∈ R by simp [eq])).2
  rw [inv_one,mul_one] at l
  have e : g*u^0 = g := by simp
  exact (off ⟨initial_row l (Nat.zero_le _) e,forward_stage l (by omega) e,
    backward_stage r le_rfl (by omega) (inv_mul_cancel_right _ _)⟩).elim

#print axioms forward_stage
#print axioms backward_stage
#print axioms initial_row
#print axioms TwoLayers.from_source
#print axioms TwoLayers.edge_source
#print axioms TwoLayers.edge_count

end Kourovka.«20.12»

/-!
## Forcing interior positions by pairing the two extreme rows
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {X : Finset G} {g c : G}

/-- The two rows at a specified translate. -/
def endRows (p x : G) (i : Bool) := if i then p*x⁻¹ else p

theorem endRows_lift (hp : p ∈ initialPowers u n) (x y : G) (i : Bool) :
    endRows p x i ∈ rowSet (initialPowers u n * {1,x⁻¹}) {1,x,y} p := by
  apply mem_rowSet.mpr
  cases i
  · exact ⟨by simpa [endRows] using mul_mem_mul hp (show (1:G) ∈ ({1,x⁻¹} : Finset G) by simp),
      1,by simp,mul_one p⟩
  exact ⟨mul_mem_mul hp (show x⁻¹ ∈ ({1,x⁻¹} : Finset G) by simp),x,by simp,
    inv_mul_cancel_right p x⟩

omit [DecidableEq G] in
theorem endRows_inj (hx : x ≠ 1) (p : G) : Function.Injective (endRows p x) := by
  intro i j e
  cases i <;> cases j <;> first | rfl | simp [endRows,hx] at e

theorem TwoLayers.end_pair (d : TwoLayers x y u C) (hn : 0 < n) :
    RowPairing (initialPowers u n * {1,x⁻¹}) (endRows 1 x) (endRows (u^n) x) := by
  refine ⟨endRows_inj d.xne _,endRows_inj d.xne _,fun i =>
    rowSet_subset (endRows_lift (initial_one _ _) _ y i),fun i =>
      rowSet_subset (endRows_lift (at_initial u le_rfl) _ y i),?_⟩
  have k := d.avoid hn
  intro i j h
  cases i <;> cases j <;> simp only [endRows,Bool.false_eq_true,↓reduceIte,one_mul] at h
  · exact k.ne h.symm
  · exact k.fwd (by rw [← inv_mul_cancel_right (u^n) x,← h,one_mul])
  · exact k.back h.symm
  exact k.ne (mul_right_cancel (h.symm.trans (one_mul _).symm))

theorem TwoLayers.end_private (d : TwoLayers x y u C) (hn : 2 ≤ n)
    (hg : g ∈ X*(initialPowers u n*fiveGrid x y)) (hc : c ∈ C)
    (one : UniqueMul (X*(initialPowers u n*fiveGrid x y)) C g c)
    (off : ¬ FlankedSource u X n g) :
    PrivateSide (initialPowers u n * {1,x⁻¹}) X (endRows 1 x) (endRows (u^n) x) := by
  have count := d.edge_count hn hg hc one off
  obtain ⟨a,ha,p,hp,e⟩ := mem_mul.mp hg
  have endp := d.edge_source hn hc one off (p := p)
    (mem_source.mpr ⟨hp,by rw [← e,mul_inv_cancel_right];exact ha⟩)
  rw [← five_grid,← mul_assoc] at count hp
  refine ⟨a,ha,?_⟩
  rcases endp with rfl|rfl
  · exact .inl fun i => private_row ha hp e count (endRows_lift (initial_one _ _) _ _ i)
  exact .inr fun i => private_row ha hp e count (endRows_lift (at_initial u le_rfl) _ _ i)

def FreeEnds (u x : G) : Prop :=
  Function.Injective (FreeGroup.lift (ratios (endRows 1 x) (endRows u x)))

theorem TwoLayers.force_flanked (d : TwoLayers x y u C) (hn : 2 ≤ n)
    (no : ¬ FreeEnds (u^n) x) :
    ∃ X : Finset G, X.Nonempty ∧ ∀ g ∈ X*(initialPowers u n*fiveGrid x y),
      ∀ c ∈ C, UniqueMul (X*(initialPowers u n*fiveGrid x y)) C g c →
        FlankedSource u X n g := by
  by_contra! neg
  apply no
  apply (d.end_pair (by omega : 0 < n)).free
  intro X hx
  obtain ⟨g,hg,c,hc,one,off⟩ := neg X hx
  exact d.end_private hn hg hc one off

#print axioms endRows_lift
#print axioms endRows_inj
#print axioms TwoLayers.end_pair
#print axioms TwoLayers.end_private
#print axioms TwoLayers.force_flanked

end Kourovka.«20.12»

/-!
## A last entry alone in its output and at one end of a whole orbit
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {X R : Finset G} {g c : G}

structure RayColumn (x y u : G) (C : Finset G) (c : G) : Prop where
  last : c ∈ C
  only : UniqueMul (fiveGrid x y) C 1 c
  ray : EmptyRay u (fiveGrid x y*C) c ∨ EmptyRay u⁻¹ (fiveGrid x y*C) c

structure ClearColumn (x y u : G) (C : Finset G) (c : G) : Prop extends RayColumn x y u C c where
  plus : u*c ∉ fiveGrid x y*C
  minus : u⁻¹*c ∉ fiveGrid x y*C

theorem TwoLayers.active_ray (d : TwoLayers x y u C) (size : 2 ≤ n)
    (long : 2*r ≤ n) (pos : EndsBy u (fiveGrid x y*C) C r)
    (neg : EndsBy u⁻¹ (fiveGrid x y*C) C r)
    (hg : g ∈ X*(initialPowers u n*fiveGrid x y)) (hc : c ∈ C)
    (un : UniqueMul (X*(initialPowers u n*fiveGrid x y)) C g c) :
    g ∈ X*initialPowers u n ∧ RayColumn x y u C c := by
  obtain ⟨p,hp⟩ := source_nonempty hg
  obtain ⟨i,k,rfl,a,ha,e⟩ := d.from_source size hc un hp
  have h : InWindow u (fiveGrid x y) C n (u^i) c := ⟨hc,source_unique un hp⟩
  exact ⟨initial_row ha k e,hc,h.entry k (mul_one _),h.ray d size k long pos neg⟩

theorem neighbor_forbidden (out : t ∉ P) (move : g*t⁻¹ ∈ R)
    (one : UniqueMul (R*P) C g c) : t*c ∉ P*C := by
  intro hit
  obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp hit
  have eq := (one (mul_mem_mul move ha) hb (by
    rw [mul_assoc,e,← mul_assoc,inv_mul_cancel_right])).1
  have r := mul_left_cancel (eq.trans (inv_mul_cancel_right g t).symm)
  exact out (r ▸ ha)

theorem TwoLayers.clear (d : TwoLayers x y u C) (h : RayColumn x y u C c)
    (f : FlankedSource u X n g) (un : UniqueMul (X*(initialPowers u n*fiveGrid x y)) C g c) :
    ClearColumn x y u C c := by
  rw [← mul_assoc] at un
  exact ⟨h,neighbor_forbidden d.step_off f.2.2 un,
    neighbor_forbidden d.reverse.step_off (by rw [inv_inv];exact f.2.1) un⟩

theorem ClearColumn.common (h : ClearColumn x y u C c) :
    CommonLast (({1,u} : Finset G)*fiveGrid x y) C 1 u c := by
  refine ⟨h.last,?_,?_⟩
  · intro p b hp hb e
    obtain ⟨a,ha,t,ht,rfl⟩ := mem_mul.mp hp
    rcases mem_insert.mp ha with rfl|ha
    · rw [one_mul] at e ⊢
      exact h.only ht hb e
    rw [mem_singleton.mp ha,mul_assoc,one_mul] at e
    exact (h.minus (by rw [← e,inv_mul_cancel_left];exact mul_mem_mul ht hb)).elim
  intro p b hp hb e
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_mul.mp hp
  rcases mem_insert.mp ha with rfl|ha
  · rw [one_mul] at e
    exact (h.plus (by rw [← e];exact mul_mem_mul ht hb)).elim
  rw [mem_singleton.mp ha,mul_assoc] at e
  obtain ⟨rfl,rfl⟩ := h.only ht hb ((mul_left_cancel e).trans (one_mul c).symm)
  simp [mem_singleton.mp ha]

theorem TwoLayers.pad_right (d : TwoLayers x y u C) (ne : X.Nonempty) :
    TwoLayers x y u (C*X) := ⟨d.up,bad_right_pad d.bad X,d.size,d.last.mul ne⟩

#print axioms TwoLayers.active_ray
#print axioms neighbor_forbidden
#print axioms TwoLayers.clear
#print axioms ClearColumn.common
#print axioms TwoLayers.pad_right

end Kourovka.«20.12»

/-!
## Choosing a direction separately at each surviving column
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {X R : Finset G} {g c : G}

def ColumnConflict (S : G → Prop) (f : G → G) : Prop :=
  ∃ a b, a ≠ b ∧ S a ∧ S b ∧
    ¬ Commute (a⁻¹*f a*a) (b⁻¹*f b*b)

theorem column_conflict (h2 : HasUniqueNProd 2 G) (hp : P.Nonempty)
    (hc : C.Nonempty) (S : G → Prop) (f : G → G)
    (all : ∀ g ∈ P, ∀ c ∈ C, UniqueMul P C g c →
      S c ∧ f c ≠ 1 ∧ g*f c ∈ P ∧ g*(f c)⁻¹ ∈ P) :
    ColumnConflict S f := by
  classical
  unfold ColumnConflict
  by_contra! commute
  let T := (C.filter S).image (fun c => c⁻¹*f c*c)
  have com : CommutingSet T := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    by_cases eq : c = d
    · rw [eq]
    exact commute _ _ eq (mem_filter.mp hc).2 (mem_filter.mp hd).2
  obtain ⟨g,hg,c,hc,un,_,gap⟩ := commuting_gaps h2 hp hc
    (show CommutingSet (∅ : Finset G) by simp [CommutingSet]) com
  obtain ⟨ok,ne,l,r⟩ := all _ hg _ hc un
  have ht : c⁻¹*f c*c ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨hc,ok⟩)
  have nt : c⁻¹*f c*c ≠ 1 := by
    intro e
    apply ne
    rw [show f c = c*(c⁻¹*f c*c)*c⁻¹ by group,e]
    group
  rcases gap _ ht nt with a|b
  · apply a
    rw [show g*c*(c⁻¹*f c*c) = g*f c*c by group]
    exact mul_mem_mul l hc
  apply b
  rw [show g*c*(c⁻¹*f c*c)⁻¹ = g*(f c)⁻¹*c by group]
  exact mul_mem_mul r hc

theorem five_right (h : g ∈ X*initialPowers u n) (a : p ∈ fiveGrid x y) :
    g*p ∈ X*(initialPowers u n*fiveGrid x y) := by
  rw [← mul_assoc]
  exact mul_mem_mul h a

theorem FlankedSource.right (h : FlankedSource u X n g)
    (d : TwoLayers x y u C) (a : p = x ∨ p = u) :
    p ≠ 1 ∧ g*p ∈ X*(initialPowers u n*fiveGrid x y) ∧
      g*p⁻¹ ∈ X*(initialPowers u n*fiveGrid x y) := by
  rcases a with k|k <;> subst p
  · exact ⟨d.xne,five_right h.1 (by simp [fiveGrid]),five_right h.1 (by simp [fiveGrid])⟩
  have lift (v : G) (k : v ∈ X*initialPowers u n) :
      v ∈ X*(initialPowers u n*fiveGrid x y) := by
    simpa using five_right k (show (1:G) ∈ fiveGrid x y by simp [fiveGrid])
  exact ⟨d.une,lift _ h.2.1,lift _ h.2.2⟩

theorem long_product (u x y : G) (n : ℕ) (h : X.Nonempty) :
    (X*(initialPowers u n*fiveGrid x y)).Nonempty :=
  h.mul (Nonempty.mul ⟨1,initial_one u n⟩ ⟨1,by simp [fiveGrid]⟩)

theorem TwoLayers.ray_conflict (d : TwoLayers x y u C) :
    ColumnConflict (RayColumn x y u C) (fun _ => x) := by
  obtain ⟨r,hr,pos,neg⟩ := both_ends u (fiveGrid x y*C) C
  apply column_conflict d.up (long_product u x y (2*r) (singleton_nonempty 1)) d.last
  intro g hg c hc un
  obtain ⟨mem,k⟩ := d.active_ray (by omega) le_rfl pos neg hg hc un
  exact ⟨k,d.xne,five_right mem (by simp [fiveGrid]),five_right mem (by simp [fiveGrid])⟩

#print axioms column_conflict
#print axioms five_right
#print axioms FlankedSource.right
#print axioms long_product
#print axioms TwoLayers.ray_conflict

end Kourovka.«20.12»
