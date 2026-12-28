/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fitted_grids

@[expose] public section

/-!
## Substitution into short relators in the two middle letters
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {x y u v w a b c i j k : G} {p q : D} {r s n : ℕ}
variable {A B C S : Finset G} {T : Finset (G × D)} {f : G → D}

theorem middle_step_mem (h : a ∈ ({1,x,y} : Finset G)) : a ∈ ratioSteps x y := by
  simpa only [inv_one,one_mul] using ratio_step (by simp : (1 : G) ∈ _) h

theorem pair_labels (x y : G) (p q : D) :
    LabelSet (ratioSteps x y) (ratioSteps (x,p) (y,q)) := by
  have lift (a : G) (ha : a ∈ ({1,x,y} : Finset G)) :
      ∃ t, (a,t) ∈ ({1,(x,p),(y,q)} : Finset (G × D)) := by
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with h|h|h <;> rw [h]
    · exact ⟨1,mem_insert_self _ _⟩
    · exact ⟨p,by simp⟩
    exact ⟨q,by simp⟩
  refine ⟨step_unit _ _,?_⟩
  intro a ha
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp ha
  obtain ⟨k,hk,rfl⟩ := mem_inv.mp hi
  obtain ⟨s,hs⟩ := lift _ hk
  obtain ⟨t,ht⟩ := lift _ hj
  exact ⟨s⁻¹*t,ratio_step hs ht⟩

theorem step_image (f : G →* D) (x y : G) :
    (ratioSteps x y).image f = ratioSteps (f x) (f y) := by
  unfold ratioSteps
  rw [image_mul f,image_inv f,image_insert,image_insert,image_singleton,map_one]

/-- A loop in the original generators, with its value under substitution. -/
def RelWord (x y : G) (p q : D) (n : ℕ) (z : D) : Prop :=
  ((1 : G),z) ∈ ratioSteps (x,p) (y,q) ^ n

theorem Fitted.relator (g : Fitted x y n)
    (h3 : HasUniqueNProd 3 D) (ne : p ≠ 1 ∨ q ≠ 1) :
    ∃ z : D, RelWord x y p q (n+n) z ∧ z ≠ 1 := by
  by_contra! no
  have l := pair_labels x y p q
  have read : ReadsLoops (ratioSteps (x,p) (y,q)) (n+n) := no
  rcases ne with h|h
  · exact h (g.read l read h3 (by simp : x ∈ _) (middle_step_mem (by simp)))
  exact h (g.read l read h3 (by simp : y ∈ _) (middle_step_mem (by simp)))

theorem relator_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (h3 : HasUniqueNProd 3 D) (ne : p ≠ 1 ∨ q ≠ 1) :
    ∃ z : D, RelWord x y p q 26 z ∧ z ≠ 1 :=
  (fitted_85 h2 g).relator h3 ne

variable {E : Type*} [Group E] [DecidableEq E]

theorem pull_relator (f : D →* E) {t : E}
    (ht : RelWord x y (f p) (f q) n t) (nt : t ≠ 1) :
    ∃ z : D, RelWord x y p q n z ∧ f z ≠ 1 := by
  let F : G × D →* G × E := (MonoidHom.id G).prodMap f
  have eq : (ratioSteps (x,p) (y,q) ^ n).image F =
      ratioSteps (x,f p) (y,f q) ^ n := by
    rw [image_pow F,step_image]
    rfl
  unfold RelWord at ht
  rw [← eq] at ht
  obtain ⟨⟨a,b⟩,k,e⟩ := mem_image.mp ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,f b) = (1,t) from e)
  exact ⟨b,k,nt⟩

attribute [local irreducible] RelWord

theorem Fitted.detect_relator (g : Fitted x y n)
    (h3 : HasUniqueNProd 3 E) (f : D →* E) (ne : f p ≠ 1 ∨ f q ≠ 1) :
    ∃ z : D, RelWord x y p q (n+n) z ∧ f z ≠ 1 := by
  obtain ⟨t,ht,nt⟩ := g.relator h3 ne
  exact pull_relator (n := (n+n)) (x := x) (y := y) (p := p) (q := q) (t := t) f ht nt

theorem detect_relator_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (h3 : HasUniqueNProd 3 E) (f : D →* E) (ne : f p ≠ 1 ∨ f q ≠ 1) :
    ∃ z : D, RelWord x y p q 26 z ∧ f z ≠ 1 :=
  (fitted_85 h2 g).detect_relator h3 f ne

omit [DecidableEq D] in
theorem ordered_diffuse [LinearOrder D] [MulRightMono D] : WeakDiffuse D := by
  intro X h
  let a := X.min' h
  refine ⟨a,min'_mem _ _,?_⟩
  intro x hx hi
  have k (g : D) (hg : g*a ∈ X) : 1 ≤ g := by
    rw [← mul_le_mul_iff_right a,one_mul]
    exact min'_le X _ hg
  have m := (mul_le_mul_iff_right x).mpr (k _ hi)
  rw [one_mul,inv_mul_cancel] at m
  exact le_antisymm m (k _ hx)

#print axioms middle_step_mem
#print axioms pair_labels
#print axioms step_image
#print axioms Fitted.relator
#print axioms relator_85
#print axioms pull_relator
#print axioms Fitted.detect_relator
#print axioms detect_relator_85
#print axioms ordered_diffuse

end Kourovka.«20.12»

/-!
## Two independent short exponent sums
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

abbrev WeightPair := Multiplicative ℤ × Multiplicative ℤ

def coeffX : WeightPair := (Multiplicative.ofAdd 1,1)
def coeffY : WeightPair := (1,Multiplicative.ofAdd 1)

def dotWeight (s t : ℤ) : WeightPair →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (s*a.1.toAdd+t*a.2.toAdd)
  map_one' := by
    change Multiplicative.ofAdd (s*0+t*0) = (1 : Multiplicative ℤ)
    simp
  map_mul' a b := by
    change Multiplicative.ofAdd (s*(a.1.toAdd+b.1.toAdd)+t*(a.2.toAdd+b.2.toAdd)) =
      Multiplicative.ofAdd ((s*a.1.toAdd+t*a.2.toAdd)+(s*b.1.toAdd+t*b.2.toAdd))
    congr 1
    ring

def ExpWord (x y : G) (n : ℕ) (i j : ℤ) : Prop :=
  RelWord x y coeffX coeffY n (Multiplicative.ofAdd i,Multiplicative.ofAdd j)

theorem dot_x (s t : ℤ) : (dotWeight s t) coeffX = Multiplicative.ofAdd s := by
  change Multiplicative.ofAdd (s*1+t*0) = _
  simp

theorem dot_y (s t : ℤ) : (dotWeight s t) coeffY = Multiplicative.ofAdd t := by
  change Multiplicative.ofAdd (s*0+t*1) = _
  simp

attribute [local irreducible] RelWord

variable {n : ℕ}

theorem Fitted.weight (g : Fitted x y n)
    {s t : ℤ} (ne : s ≠ 0 ∨ t ≠ 0) :
    ∃ i j : ℤ, ExpWord x y (n+n) i j ∧ s*i+t*j ≠ 0 := by
  have test : dotWeight s t coeffX ≠ 1 ∨ dotWeight s t coeffY ≠ 1 := by
    rw [dot_x,dot_y]
    exact ne
  have h3 : HasUniqueNProd 3 (Multiplicative ℤ) := diffuse_all ordered_diffuse 3
  obtain ⟨⟨a,b⟩,ha,e⟩ := g.detect_relator h3 (dotWeight s t) test
  exact ⟨a.toAdd,b.toAdd,ha,e⟩

theorem weight_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    {s t : ℤ} (ne : s ≠ 0 ∨ t ≠ 0) :
    ∃ i j : ℤ, ExpWord x y 26 i j ∧ s*i+t*j ≠ 0 :=
  (fitted_85 h2 g).weight ne

attribute [local irreducible] ExpWord

theorem Fitted.rank (g : Fitted x y n) :
    ∃ i j k l : ℤ, ExpWord x y (n+n) i j ∧ ExpWord x y (n+n) k l ∧ i*l-j*k ≠ 0 := by
  obtain ⟨i,j,f,n⟩ := g.weight (by decide : (1 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0)
  obtain ⟨k,l,q,e⟩ := g.weight (by omega : -j ≠ 0 ∨ i ≠ 0)
  exact ⟨i,j,k,l,f,q,by rw [show i*l-j*k = -j*k+i*l by ring]; exact e⟩

theorem rank_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    ∃ i j k l : ℤ, ExpWord x y 26 i j ∧ ExpWord x y 26 k l ∧ i*l-j*k ≠ 0 :=
  (fitted_85 h2 g).rank

#print axioms dot_x
#print axioms dot_y
#print axioms Fitted.weight
#print axioms weight_85
#print axioms Fitted.rank
#print axioms rank_85

end Kourovka.«20.12»

/-!
## A determinant bound in the middle-ratio metric
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w z : G} {S : Finset G} {n : ℕ} {i j k l a b L : ℤ}

theorem cost_steps (f : G →* Multiplicative ℤ)
    (step : ∀ t ∈ S, -L ≤ (f t).toAdd ∧ (f t).toAdd ≤ L) (h : z ∈ S^n) :
    -(n:ℤ)*L ≤ (f z).toAdd ∧ (f z).toAdd ≤ (n:ℤ)*L := by
  induction n generalizing z with
  | zero =>
    simp at h
    simp [h]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp h
    obtain ⟨m,r⟩ := ih hp
    obtain ⟨s,t⟩ := step _ hq
    rw [map_mul,toAdd_mul,Nat.cast_succ]
    constructor <;> linarith

theorem cost_ratios (f : G →* Multiplicative ℤ) (ha : (f x).toAdd = a)
    (hb : (f y).toAdd = b) (la : -L ≤ a ∧ a ≤ L)
    (lb : -L ≤ b ∧ b ≤ L) (lc : -L ≤ a-b ∧ a-b ≤ L)
    (t : G) (ht : t ∈ ratioSteps x y) :
    -L ≤ (f t).toAdd ∧ (f t).toAdd ≤ L := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp ht
  obtain ⟨r,hr,rfl⟩ := mem_inv.mp hp
  rw [map_mul,map_inv,toAdd_mul,toAdd_inv]
  simp only [mem_insert,mem_singleton] at hr hq
  rcases hr with e|e|e <;> rcases hq with d|d|d <;>
    simp only [e,d,ha,hb,map_one,toAdd_one] <;> omega

theorem ExpWord.bound (h : ExpWord x y n i j)
    (la : -L ≤ a ∧ a ≤ L) (lb : -L ≤ b ∧ b ≤ L) (lc : -L ≤ a-b ∧ a-b ≤ L) :
    -(n:ℤ)*L ≤ a*i+b*j ∧ a*i+b*j ≤ (n:ℤ)*L := by
  let f : G × WeightPair →* Multiplicative ℤ :=
    (dotWeight a b).comp (MonoidHom.snd G WeightPair)
  have ex : (f (x,coeffX)).toAdd = a := by
    change (dotWeight a b coeffX).toAdd = a
    rw [dot_x]
    rfl
  have ey : (f (y,coeffY)).toAdd = b := by
    change (dotWeight a b coeffY).toAdd = b
    rw [dot_y]
    rfl
  unfold ExpWord RelWord at h
  exact cost_steps f (cost_ratios f ex ey la lb lc) h

attribute [local irreducible] ExpWord

theorem ExpWord.hexagon (h : ExpWord x y n i j) :
    (-(n:ℤ) ≤ i ∧ i ≤ n) ∧ (-(n:ℤ) ≤ j ∧ j ≤ n) ∧ (-(n:ℤ) ≤ i+j ∧ i+j ≤ n) := by
  have p := h.bound (a := 1) (b := 0) (L := 1) (by decide) (by decide) (by decide)
  have q := h.bound (a := 0) (b := 1) (L := 1) (by decide) (by decide) (by decide)
  have r := h.bound (a := 1) (b := 1) (L := 1) (by decide) (by decide) (by decide)
  simpa using And.intro p (And.intro q r)

theorem ExpWord.det (h : ExpWord x y n i j) (e : ExpWord x y n k l) :
    -(n:ℤ)*n ≤ i*l-j*k ∧ i*l-j*k ≤ (n:ℤ)*n := by
  obtain ⟨p,q,r⟩ := h.hexagon
  have d := e.bound (a := -j) (b := i) (L := n) (by omega) p (by omega)
  rwa [show i*l-j*k = -j*k+i*l by ring]

theorem Fitted.determinant (g : Fitted x y n) :
    ∃ i j k l : ℤ, ExpWord x y (n+n) i j ∧ ExpWord x y (n+n) k l ∧ 1 ≤ i*l-j*k ∧ i*l-j*k ≤ ((n+n)*(n+n) : ℕ) := by
  obtain ⟨a,b,c,d,h,e,ne⟩ := g.rank
  have bnd := h.det e
  rw [neg_mul] at bnd
  have eqn : (↑((n+n)*(n+n) : ℕ) : ℤ) = (↑(n+n : ℕ) : ℤ)*↑(n+n : ℕ) := by rw [Nat.cast_mul]
  rw [eqn]
  by_cases pos : 0 < a*d-b*c
  · exact ⟨a,b,c,d,h,e,by omega⟩
  have eq : c*b-d*a = -(a*d-b*c) := by ring
  exact ⟨c,d,a,b,e,h,by omega⟩

theorem determinant_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    ∃ i j k l : ℤ, ExpWord x y 26 i j ∧ ExpWord x y 26 k l ∧ 1 ≤ i*l-j*k ∧ i*l-j*k ≤ 676 :=
  (fitted_85 h2 g).determinant

#print axioms cost_steps
#print axioms cost_ratios
#print axioms ExpWord.bound
#print axioms ExpWord.hexagon
#print axioms ExpWord.det
#print axioms Fitted.determinant
#print axioms determinant_85

end Kourovka.«20.12»

/-!
## Reading paired words in a quotient of a subgroup
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {x y u v w a b c i j k : G} {p q : D} {r s n : ℕ}
variable {A B C S : Finset G} {T : Finset (G × D)} {f : G → D}

theorem steps_closed {J : Subgroup G} (hx : x ∈ J) (hy : y ∈ J)
    (h : a ∈ ratioSteps x y ^ n) : a ∈ J := by
  induction n generalizing a with
  | zero =>
    simp at h
    rw [h]
    exact J.one_mem
  | succ n ih =>
    have b : ∀ t ∈ ({1,x,y} : Finset G), t ∈ J := by simp [hx,hy]
    rw [pow_succ] at h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp h
    obtain ⟨k,hk,l,hl,rfl⟩ := mem_mul.mp hj
    obtain ⟨v,hv,rfl⟩ := mem_inv.mp hk
    exact J.mul_mem (ih hi) (J.mul_mem (J.inv_mem (b _ hv)) (b _ hl))

variable {E : Type*} [Group E] {H : Subgroup G}

def matchedSubgroup (π : H →* E) (σ : D →* E) : Subgroup (G × D) where
  carrier := {z | ∃ h : z.1 ∈ H, π ⟨z.1,h⟩ = σ z.2}
  one_mem' := by
    refine ⟨H.one_mem,?_⟩
    change π 1 = σ 1
    simp
  mul_mem' := by
    rintro z t ⟨h,e⟩ ⟨k,d⟩
    refine ⟨H.mul_mem h k,?_⟩
    change π (⟨z.1,h⟩ * ⟨t.1,k⟩) = σ (z.2*t.2)
    rw [map_mul,map_mul,e,d]
  inv_mem' := by
    rintro z ⟨h,e⟩
    refine ⟨H.inv_mem h,?_⟩
    change π (⟨z.1,h⟩⁻¹) = σ (z.2⁻¹)
    rw [map_inv,map_inv,e]

theorem RelWord.transfer {t : D} (h : RelWord x y p q n t)
    (π : H →* E) (σ : D →* E) (hx : x ∈ H) (hy : y ∈ H)
    (ex : π ⟨x,hx⟩ = σ p) (ey : π ⟨y,hy⟩ = σ q) : σ t = 1 := by
  unfold RelWord at h
  have z : (x,p) ∈ matchedSubgroup π σ := ⟨hx,ex⟩
  have v : (y,q) ∈ matchedSubgroup π σ := ⟨hy,ey⟩
  obtain ⟨_,e⟩ := steps_closed z v h
  change π 1 = σ t at e
  exact e.symm.trans (map_one π)

variable {R : Type*} [CommGroup R]

def planeEval (c d : R) : WeightPair →* R where
  toFun z := c ^ z.1.toAdd * d ^ z.2.toAdd
  map_one' := by change c^(0:ℤ)*d^(0:ℤ) = 1; simp
  map_mul' a b := by
    change c^(a.1.toAdd+b.1.toAdd) * d^(a.2.toAdd+b.2.toAdd) =
      c^a.1.toAdd*d^a.2.toAdd * (c^b.1.toAdd*d^b.2.toAdd)
    rw [zpow_add,zpow_add]
    ac_rfl

theorem ExpWord.relation {s t : ℤ} (h : ExpWord x y n s t)
    (π : H →* R) (hx : x ∈ H) (hy : y ∈ H) :
    π ⟨x,hx⟩ ^ s * π ⟨y,hy⟩ ^ t = 1 := by
  unfold ExpWord at h
  apply h.transfer π (planeEval (π ⟨x,hx⟩) (π ⟨y,hy⟩)) hx hy
  · change _ = (π ⟨x,hx⟩)^(1:ℤ) * (π ⟨y,hy⟩)^(0:ℤ)
    simp
  change _ = (π ⟨x,hx⟩)^(0:ℤ) * (π ⟨y,hy⟩)^(1:ℤ)
  simp

#print axioms steps_closed
#print axioms RelWord.transfer
#print axioms ExpWord.relation

end Kourovka.«20.12»

/-!
## A determinant divisible by the order of an abelian image
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {R : Type*} [CommGroup R]
variable {x y u v w : G} {a b : R} {i j k l : ℤ}

theorem generated_image (π : middleGroup x y →* R) (surj : Function.Surjective π)
    (z : R) : ∃ i j : ℤ, π ⟨x,middle_x x y⟩^i * π ⟨y,middle_y x y⟩^j = z := by
  obtain ⟨⟨g,h⟩,rfl⟩ := surj z
  let a := π ⟨x,middle_x x y⟩
  let b := π ⟨y,middle_y x y⟩
  let p (g : G) (h : g ∈ middleGroup x y) := ∃ i j : ℤ, a^i*b^j = π ⟨g,h⟩
  change p g h
  unfold middleGroup at h
  induction h using Subgroup.closure_induction with
  | mem t ht =>
    rcases Set.mem_insert_iff.mp ht with e|e
    · subst t
      exact ⟨1,0,by simp [a]⟩
    rw [Set.mem_singleton_iff] at e
    subst t
    exact ⟨0,1,by simp [b]⟩
  | one =>
    refine ⟨0,0,?_⟩
    change _ = π 1
    simp
  | mul t z ht hz l r =>
    obtain ⟨i,j,e⟩ := l
    obtain ⟨k,m,f⟩ := r
    refine ⟨i+k,j+m,?_⟩
    change _ = π (⟨t,ht⟩ * ⟨z,hz⟩)
    rw [map_mul,← e,← f,zpow_add,zpow_add]
    ac_rfl
  | inv t ht l =>
    obtain ⟨i,j,e⟩ := l
    refine ⟨-i,-j,?_⟩
    change _ = π (⟨t,ht⟩⁻¹)
    rw [map_inv,← e,zpow_neg,zpow_neg,mul_inv_rev,mul_comm]

theorem eliminate_first {m s t : ℤ}
    (p : a^(m*s)*b^j = 1) (q : a^(m*t)*b^l = 1) :
    b^(s*l-j*t) = 1 := by
  have eq := congrArg (fun c : R => c^s) q
  have eh := congrArg (fun c : R => c^t) p
  simp only [mul_zpow,← zpow_mul,one_zpow] at eq eh
  rw [show m*t*s = m*s*t by ring] at eq
  have e := mul_left_cancel (eq.trans eh.symm)
  rw [mul_comm s l,zpow_sub,e,mul_inv_cancel]

theorem order_dvd_det (gen : ∀ z : R, ∃ i j : ℤ, a^i*b^j = z)
    (e : a^i*b^j = 1) (f : a^k*b^l = 1) : (Nat.card R : ℤ) ∣ i*l-j*k := by
  let H := Subgroup.zpowers b
  let π : R →* R ⧸ H := QuotientGroup.mk' H
  have kill : π b = 1 := (QuotientGroup.eq_one_iff b).mpr (Subgroup.mem_zpowers b)
  have cyc : orderOf (π a) = Nat.card (R ⧸ H) := by
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro c
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective H c
    obtain ⟨s,t,rfl⟩ := gen t
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨s,?_⟩
    change _ = π _
    rw [map_mul,map_zpow,map_zpow,kill,one_zpow,mul_one]
  let m : ℤ := orderOf (π a)
  have div {d p : ℤ} (h : a^d*b^p = 1) : m ∣ d := by
    have w := congrArg π h
    rw [map_mul,map_zpow,map_zpow,kill,one_zpow,mul_one,map_one] at w
    exact orderOf_dvd_iff_zpow_eq_one.mpr w
  obtain ⟨s,es⟩ := div e
  obtain ⟨t,et⟩ := div f
  rw [es] at e
  rw [et] at f
  have d := orderOf_dvd_iff_zpow_eq_one.mpr (eliminate_first e f)
  have card : (Nat.card R : ℤ) = m * (orderOf b : ℤ) := by
    rw [H.card_eq_card_quotient_mul_card_subgroup,Nat.cast_mul,← cyc]
    exact congrArg (fun q : ℕ => m * (q : ℤ)) (Nat.card_zpowers b)
  rw [card,es,et,show m*s*l-j*(m*t) = m*(s*l-j*t) by ring]
  exact mul_dvd_mul_left _ d

#print axioms generated_image
#print axioms eliminate_first
#print axioms order_dvd_det

end Kourovka.«20.12»

/-!
## A bound on the whole abelianization of the middle subgroup
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {R : Type*} [CommGroup R]
variable {x y u v w : G} {a b : R} {i j k l : ℤ}

variable {n : ℕ}

theorem ExpWord.divisor [DecidableEq G] (h : ExpWord x y n i j)
    (e : ExpWord x y n k l) (π : middleGroup x y →* R) (surj : Function.Surjective π) :
    (Nat.card R : ℤ) ∣ i*l-j*k :=
  order_dvd_det (generated_image π surj) (h.relation π (middle_x _ _) (middle_y _ _))
    (e.relation π (middle_x _ _) (middle_y _ _))

attribute [local irreducible] ExpWord

theorem Fitted.abelian_quotient [DecidableEq G] (g : Fitted x y n)
    (π : middleGroup x y →* R) (surj : Function.Surjective π) :
    Finite R ∧ Nat.card R ≤ ((n+n)*(n+n) : ℕ) := by
  obtain ⟨i,j,k,l,h,e,lo,hi⟩ := g.determinant
  have d := h.divisor e π surj
  have bound := Int.le_of_dvd (by omega) d
  have ne : Nat.card R ≠ 0 := by
    intro z
    rw [z,Nat.cast_zero,zero_dvd_iff] at d
    omega
  exact ⟨(Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ne)).2,by omega⟩

theorem abelian_quotient_85 [DecidableEq G] (h2 : HasUniqueNProd 2 G)
    (g : MarkedWords x y y x x u v w)
    (π : middleGroup x y →* R) (surj : Function.Surjective π) :
    Finite R ∧ Nat.card R ≤ 676 :=
  (fitted_85 h2 g).abelian_quotient π surj

theorem abelianization_85 [DecidableEq G] (h2 : HasUniqueNProd 2 G)
    (g : MarkedWords x y y x x u v w) :
    Finite (Group.Abelianization (middleGroup x y)) ∧
      Nat.card (Group.Abelianization (middleGroup x y)) ≤ 676 :=
  abelian_quotient_85 h2 g Group.Abelianization.of (Group.Abelianization.surjective_of _)

#print axioms ExpWord.divisor
#print axioms Fitted.abelian_quotient
#print axioms abelian_quotient_85
#print axioms abelianization_85

end Kourovka.«20.12»
