/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import packet_bounds
public import short_relations

@[expose] public section

/-!
## Exponent sums in the two middle letters and the row ratio
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {R : Type*} [CommGroup R]
variable {x y u i v w : G} {A B C W : Finset G} {s t z a b c : ℤ} {n : ℕ}

abbrev WeightTriple := WeightPair × Multiplicative ℤ

def tripleX : WeightTriple := (coeffX,1)
def tripleY : WeightTriple := (coeffY,1)
def tripleU : WeightTriple := (1,Multiplicative.ofAdd 1)

def weight3 (a b c : ℤ) : WeightTriple →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (a*w.1.1.toAdd + b*w.1.2.toAdd + c*w.2.toAdd)
  map_one' := by
    change Multiplicative.ofAdd (a*0+b*0+c*0) = (1 : Multiplicative ℤ)
    simp
  map_mul' p q := by
    simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,← ofAdd_add]
    congr 1
    ring

def xyzWord (x y u i : G) (d : WeightTriple) (n : ℕ) (s t z : ℤ) : Prop :=
  PacketRel x y u i tripleX tripleY tripleU d n
    ((Multiplicative.ofAdd s,Multiplicative.ofAdd t),Multiplicative.ofAdd z)

variable {d : WeightTriple}

theorem weight3_x (a b c : ℤ) : weight3 a b c tripleX = Multiplicative.ofAdd a := by
  change Multiplicative.ofAdd (a*1+b*0+c*0) = _
  simp

theorem weight3_y (a b c : ℤ) : weight3 a b c tripleY = Multiplicative.ofAdd b := by
  change Multiplicative.ofAdd (a*0+b*1+c*0) = _
  simp

theorem weight3_u (a b c : ℤ) : weight3 a b c tripleU = Multiplicative.ofAdd c := by
  change Multiplicative.ofAdd (a*0+b*0+c*1) = _
  simp

def Tracks (x y i : G) (d : WeightTriple) : Prop :=
  (i,d) ∈ ({1,(x,tripleX),(y,tripleY)} : Finset (G × WeightTriple))

/-- Full rational span, tested against integer linear functionals. -/
def SpansThree (P : ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 → ∃ i j k, P i j k ∧ a*i+b*j+c*k ≠ 0

theorem Normal43.spans (l : Normal43 A x y u C)
    (col : C ⊆ ({i⁻¹} : Finset G)*{1,x,y}*W) (hi : Tracks x y i d) :
    SpansThree (xyzWord x y u i d #W) := by
  intro a b c h
  have e : weight3 a b c tripleX ≠ 1 ∨ weight3 a b c tripleY ≠ 1 ∨
      weight3 a b c tripleU ≠ 1 := by
    rw [weight3_x,weight3_y,weight3_u]
    exact h
  have h3 : HasUniqueNProd 3 (Multiplicative ℤ) := diffuse_all ordered_diffuse 3
  obtain ⟨⟨⟨s,t⟩,w⟩,k,m⟩ := l.detect col hi h3 (weight3 a b c) e
  exact ⟨s.toAdd,t.toAdd,w.toAdd,k,m⟩

theorem Normal43.rank (l : Normal43 A x y u C) :
    ∃ i d, Tracks x y i d ∧ SpansThree (xyzWord x y u i d (#C-2)) := by
  obtain ⟨i,hi,W,k,col⟩ := l.packets
  obtain ⟨d,hd⟩ := (three_labels x y tripleX tripleY).cover i hi
  exact ⟨i,d,hd,by rw [← k]; exact l.spans col hd⟩

def xyzEval (p q t : R) : WeightTriple →* R where
  toFun z := p^z.1.1.toAdd * q^z.1.2.toAdd * t^z.2.toAdd
  map_one' := by change p^(0:ℤ)*q^(0:ℤ)*t^(0:ℤ) = 1; simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,zpow_add]
    ac_rfl

theorem xyzWord.relation (h : xyzWord x y u i d n s t z) (hi : Tracks x y i d)
    {H : Subgroup G} (π : H →* R) (hx : x ∈ H) (hy : y ∈ H) (hu : u ∈ H) :
    π ⟨x,hx⟩ ^ s * π ⟨y,hy⟩ ^ t * π ⟨u,hu⟩ ^ z = 1 := by
  unfold xyzWord at h
  apply h.transfer π (xyzEval (π ⟨x,hx⟩) (π ⟨y,hy⟩) (π ⟨u,hu⟩)) hx hy hu _ _ _ hi
  · change _ = (π ⟨x,hx⟩)^(1:ℤ) * (π ⟨y,hy⟩)^(0:ℤ) * (π ⟨u,hu⟩)^(0:ℤ)
    simp
  · change _ = (π ⟨x,hx⟩)^(0:ℤ) * (π ⟨y,hy⟩)^(1:ℤ) * (π ⟨u,hu⟩)^(0:ℤ)
    simp
  change _ = (π ⟨x,hx⟩)^(0:ℤ) * (π ⟨y,hy⟩)^(0:ℤ) * (π ⟨u,hu⟩)^(1:ℤ)
  simp

#print axioms weight3_x
#print axioms weight3_y
#print axioms weight3_u
#print axioms Normal43.spans
#print axioms Normal43.rank
#print axioms xyzWord.relation

end Kourovka.«20.12»

/-!
## Controlling linear functionals on each packet step
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {R : Type*} [CommGroup R]
variable {x y u i v w : G} {A B C W : Finset G} {s t z a b c : ℤ} {n : ℕ}

variable {f : G →* Multiplicative ℤ} {H K : ℤ} {L M : Finset G}

def Spread (f : G →* Multiplicative ℤ) (L : Finset G) (H : ℤ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, -H ≤ (f y).toAdd-(f x).toAdd ∧ (f y).toAdd-(f x).toAdd ≤ H

theorem Spread.mul (l : Spread f L H) (m : Spread f M K) : Spread f (L*M) (H+K) := by
  intro x hx y hy
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hx
  obtain ⟨r,hr,s,hs,rfl⟩ := mem_mul.mp hy
  have u := l _ hp _ hr
  have v := m _ hq _ hs
  simp only [map_mul f,toAdd_mul]
  omega

theorem Spread.inverse (l : Spread f L H) : Spread f (L⁻¹) H := by
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩ := mem_inv.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_inv.mp hy
  have v := l _ hp _ hq
  simp only [map_inv f,toAdd_inv]
  omega

omit [DecidableEq G] in
theorem Spread.single (f : G →* Multiplicative ℤ) (a : G) : Spread f {a} 0 := by
  intro x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  simp

theorem Spread.pair (h : -K ≤ (f u).toAdd ∧ (f u).toAdd ≤ K) :
    Spread f {1,u} K := by
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with k|k <;> rcases hy with l|l <;> simp only [k,l,map_one,toAdd_one] <;> omega

theorem Spread.three (ex : (f x).toAdd = a) (ey : (f y).toAdd = b)
    (l : -H ≤ a ∧ a ≤ H) (r : -H ≤ b ∧ b ≤ H) (m : -H ≤ a-b ∧ a-b ≤ H) :
    Spread f {1,x,y} H := by
  intro i hi j hj
  have g := cost_ratios f ex ey l r m _ (ratio_step hi hj)
  rw [map_mul,map_inv,toAdd_mul,toAdd_inv] at g
  omega

theorem Spread.diff (l : Spread f L H) (x : G) (hx : x ∈ L⁻¹*L) :
    -H ≤ (f x).toAdd ∧ (f x).toAdd ≤ H := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_inv.mp ha
  have k := l _ hp _ hb
  rw [map_mul,map_inv,toAdd_mul,toAdd_inv]
  omega

theorem cost_packets (h : Spread f {1,x,y} H) (k : Spread f {1,u} K)
    (e : w ∈ packetRatios x y u i ^ n) :
    -(n:ℤ)*(3*H+K) ≤ (f w).toAdd ∧ (f w).toAdd ≤ (n:ℤ)*(3*H+K) := by
  have l : Spread f (packetWords x y u i) (3*H+K) := by
    rw [show 3*H+K = K+H+H+(0+H) by ring]
    exact ((k.mul h.inverse).mul h).mul ((Spread.single _ _).mul h)
  exact cost_steps f l.diff e

theorem xyzWord.bound {d : WeightTriple} (e : xyzWord x y u i d n s t z)
    (l : -H ≤ a ∧ a ≤ H) (r : -H ≤ b ∧ b ≤ H) (m : -H ≤ a-b ∧ a-b ≤ H)
    (k : -K ≤ c ∧ c ≤ K) :
    -(n:ℤ)*(3*H+K) ≤ a*s+b*t+c*z ∧ a*s+b*t+c*z ≤ (n:ℤ)*(3*H+K) := by
  let f : G × WeightTriple →* Multiplicative ℤ :=
    (weight3 a b c).comp (MonoidHom.snd G WeightTriple)
  have ex : (f (x,tripleX)).toAdd = a := by
    change (weight3 a b c tripleX).toAdd = a
    rw [weight3_x]
    rfl
  have ey : (f (y,tripleY)).toAdd = b := by
    change (weight3 a b c tripleY).toAdd = b
    rw [weight3_y]
    rfl
  have eu : (f (u,tripleU)).toAdd = c := by
    change (weight3 a b c tripleU).toAdd = c
    rw [weight3_u]
    rfl
  have ku : Spread f {1,(u,tripleU)} K := Spread.pair (by rwa [eu])
  unfold xyzWord PacketRel at e
  exact cost_packets (Spread.three ex ey l r m) ku e

#print axioms Spread.mul
#print axioms Spread.inverse
#print axioms Spread.single
#print axioms Spread.pair
#print axioms Spread.three
#print axioms Spread.diff
#print axioms cost_packets
#print axioms xyzWord.bound

end Kourovka.«20.12»

/-!
## Three independent short relations and a cubic determinant bound
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w : G} {z : WeightTriple} {n : ℕ}
variable {a b c d e f g h i : ℤ}

def detThree (a b c d e f g h i : ℤ) : ℤ :=
  c*(d*h-e*g) + f*(g*b-h*a) + i*(a*e-b*d)

theorem SpansThree.independent {P : ℤ → ℤ → ℤ → Prop} (s : SpansThree P) :
    ∃ a b c d e f g h i, P a b c ∧ P d e f ∧ P g h i ∧ detThree a b c d e f g h i ≠ 0 := by
  obtain ⟨a,b,c,x,m⟩ := s 1 0 0 (by decide)
  have na : a ≠ 0 := by omega
  obtain ⟨d,e,f,y,k⟩ := s (-b) a 0 (Or.inr (Or.inl na))
  have minor : a*e-b*d ≠ 0 := by
    rw [show a*e-b*d = -b*d+a*e+0*f by ring]
    exact k
  obtain ⟨g,h,i,z,q⟩ := s (b*f-c*e) (c*d-a*f) (a*e-b*d) (Or.inr (Or.inr minor))
  refine ⟨a,b,c,d,e,f,g,h,i,x,y,z,?_⟩
  rwa [detThree,show c*(d*h-e*g)+f*(g*b-h*a)+i*(a*e-b*d) =
    (b*f-c*e)*g+(c*d-a*f)*h+(a*e-b*d)*i by ring]

theorem xyzWord.hex (l : xyzWord x y u v z n a b c) :
    (-(3*(n:ℤ)) ≤ a ∧ a ≤ 3*n) ∧ (-(3*(n:ℤ)) ≤ b ∧ b ≤ 3*n) ∧
    (-(3*(n:ℤ)) ≤ a+b ∧ a+b ≤ 3*n) ∧ |c| ≤ (n:ℤ) := by
  have p := l.bound (a := 1) (b := 0) (c := 0) (H := 1) (K := 0)
    (by decide) (by decide) (by decide) (by decide)
  have q := l.bound (a := 0) (b := 1) (c := 0) (H := 1) (K := 0)
    (by decide) (by decide) (by decide) (by decide)
  have r := l.bound (a := 1) (b := 1) (c := 0) (H := 1) (K := 0)
    (by decide) (by decide) (by decide) (by decide)
  have t := l.bound (a := 0) (b := 0) (c := 1) (H := 0) (K := 1)
    (by decide) (by decide) (by decide) (by decide)
  rw [abs_le]
  omega

theorem xyzWord.minor (l : xyzWord x y u v z n a b c) (m : xyzWord x y u v z n d e f) :
    |a*e-b*d| ≤ 9*(n:ℤ)^2 := by
  obtain ⟨p,q,r,_⟩ := l.hex
  have k := m.bound (a := -b) (b := a) (c := 0) (H := 3*(n:ℤ)) (K := 0)
    (by omega) p (by omega) (by decide)
  rw [abs_le]
  constructor <;> linarith

theorem xyzWord.volume (l : xyzWord x y u v z n a b c) (m : xyzWord x y u v z n d e f)
    (r : xyzWord x y u v z n g h i) :
    |detThree a b c d e f g h i| ≤ 27*(n:ℤ)^3 := by
  have bound {a b : ℤ} (p : |a| ≤ (n:ℤ)) (q : |b| ≤ 9*(n:ℤ)^2) :
      |a*b| ≤ 9*(n:ℤ)^3 := by
    rw [abs_mul]
    convert mul_le_mul p q (abs_nonneg _) (by positivity) using 1
    ring
  have x1 := bound l.hex.2.2.2 (m.minor r)
  have x2 := bound m.hex.2.2.2 (r.minor l)
  have x3 := bound r.hex.2.2.2 (l.minor m)
  unfold detThree
  calc
    _ ≤ |c*(d*h-e*g)+f*(g*b-h*a)|+|i*(a*e-b*d)| := abs_add_le _ _
    _ ≤ |c*(d*h-e*g)|+|f*(g*b-h*a)|+|i*(a*e-b*d)| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith

#print axioms SpansThree.independent
#print axioms xyzWord.hex
#print axioms xyzWord.minor
#print axioms xyzWord.volume

end Kourovka.«20.12»

/-!
## The subgroup generated by the three normalized letters
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {R : Type*} [CommGroup R]
variable {x y u : G} {X Y U : R}
variable {a b c d e f g h i m p q : ℤ}

def trio (x y u : G) := Subgroup.closure ({x,y,u} : Set G)

theorem trioX (x y u : G) : x ∈ trio x y u := Subgroup.subset_closure (by simp)
theorem trioY (x y u : G) : y ∈ trio x y u := Subgroup.subset_closure (by simp)
theorem trioU (x y u : G) : u ∈ trio x y u := Subgroup.subset_closure (by simp)

theorem trio_cyclic (π : trio x y u →* R) (surj : Function.Surjective π)
    (hx : π ⟨x,trioX x y u⟩ = 1) (hy : π ⟨y,trioY x y u⟩ = 1) :
    orderOf (π ⟨u,trioU x y u⟩) = Nat.card R := by
  apply orderOf_eq_card_of_forall_mem_zpowers
  intro z
  obtain ⟨⟨t,ht⟩,rfl⟩ := surj z
  let K := Subgroup.zpowers (π ⟨u,trioU x y u⟩)
  let P (a : G) (ha : a ∈ trio x y u) := π ⟨a,ha⟩ ∈ K
  change P t ht
  unfold trio at ht
  induction ht using Subgroup.closure_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with h|h|h <;> subst a
    · unfold P
      rw [hx]
      exact K.one_mem
    · unfold P
      rw [hy]
      exact K.one_mem
    exact Subgroup.mem_zpowers _
  | one =>
    change π 1 ∈ K
    rw [map_one]
    exact K.one_mem
  | mul a b ha hb l r =>
    change π (⟨a,ha⟩ * ⟨b,hb⟩) ∈ K
    rw [map_mul]
    exact K.mul_mem l r
  | inv a ha l =>
    change π (⟨a,ha⟩⁻¹) ∈ K
    rw [map_inv]
    exact K.inv_mem l

theorem trio_quotient (π : trio x y u →* R) (surj : Function.Surjective π)
    (hx : π ⟨x,trioX x y u⟩ = X) (hy : π ⟨y,trioY x y u⟩ = Y)
    (hu : π ⟨u,trioU x y u⟩ = U) :
    orderOf (QuotientGroup.mk' (middleGroup X Y) U) = Nat.card (R ⧸ middleGroup X Y) := by
  let K := middleGroup X Y
  let σ := QuotientGroup.mk' K
  rw [← hu]
  apply trio_cyclic (σ.comp π) ((QuotientGroup.mk'_surjective K).comp surj)
  · rw [MonoidHom.comp_apply,hx]
    exact (QuotientGroup.eq_one_iff _).mpr (middle_x X Y)
  rw [MonoidHom.comp_apply,hy]
  exact (QuotientGroup.eq_one_iff _).mpr (middle_y X Y)

theorem generated_pair (X Y : R) (a : R) (ha : a ∈ middleGroup X Y) :
    ∃ s t : ℤ, X^s*Y^t = a := by
  obtain ⟨s,t,e⟩ := generated_image (MonoidHom.id (middleGroup X Y))
    (fun z => ⟨z,rfl⟩) ⟨a,ha⟩
  exact ⟨s,t,congrArg Subtype.val e⟩

theorem pair_index (X Y U : R) :
    ∃ p q : ℤ, X^p*Y^q = U ^ (orderOf (QuotientGroup.mk' (middleGroup X Y) U) : ℤ) := by
  apply generated_pair
  rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply, map_zpow]
  exact orderOf_dvd_iff_zpow_eq_one.mp dvd_rfl

theorem index_divides (e : X^a*Y^b*U^c = 1) :
    (orderOf (QuotientGroup.mk' (middleGroup X Y) U) : ℤ) ∣ c := by
  let π := QuotientGroup.mk' (middleGroup X Y)
  have kx : π X = 1 := (QuotientGroup.eq_one_iff X).mpr (middle_x X Y)
  have ky : π Y = 1 := (QuotientGroup.eq_one_iff Y).mpr (middle_y X Y)
  have h := congrArg π e
  rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow,kx,ky,one_zpow,one_zpow,
    one_mul,one_mul,map_one] at h
  exact orderOf_dvd_iff_zpow_eq_one.mpr h

#print axioms trioX
#print axioms trioY
#print axioms trioU
#print axioms trio_cyclic
#print axioms trio_quotient
#print axioms generated_pair
#print axioms pair_index
#print axioms index_divides

end Kourovka.«20.12»

/-!
## The order of an abelian image divides each three-row determinant
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {R : Type*} [CommGroup R]
variable {x y u : G} {X Y U : R}
variable {a b c d e f g h i m p q : ℤ}

theorem pair_dvd (r : X^a*Y^b = 1) (s : X^d*Y^e = 1) :
    (Nat.card (middleGroup X Y) : ℤ) ∣ a*e-b*d := by
  let K := middleGroup X Y
  let x : K := ⟨X,middle_x X Y⟩
  let y : K := ⟨Y,middle_y X Y⟩
  have gen : ∀ z : K, ∃ i j : ℤ, x^i*y^j = z :=
    generated_image (MonoidHom.id K) (fun z => ⟨z,rfl⟩)
  have r' : x^a*y^b = 1 := Subtype.ext r
  have s' : x^d*y^e = 1 := Subtype.ext s
  exact order_dvd_det gen r' s'

theorem shift_relation (eq : X^p*Y^q = U^m) (r : X^a*Y^b*U^(m*c) = 1) :
    X^(a+p*c)*Y^(b+q*c) = 1 := by
  rw [zpow_mul,← eq,mul_zpow] at r
  rw [zpow_add,zpow_add,zpow_mul,zpow_mul]
  exact (show X^a*(X^p)^c*(Y^b*(Y^q)^c) = X^a*Y^b*((X^p)^c*(Y^q)^c) by ac_rfl).trans r

theorem shifted_dvd (eq : X^p*Y^q = U^m)
    (r : X^a*Y^b*U^(m*c) = 1) (s : X^d*Y^e*U^(m*f) = 1) (t : X^g*Y^h*U^(m*i) = 1) :
    m * (Nat.card (middleGroup X Y) : ℤ) ∣ detThree a b (m*c) d e (m*f) g h (m*i) := by
  have r' := shift_relation eq r
  have s' := shift_relation eq s
  have t' := shift_relation eq t
  have div := dvd_add (dvd_add (dvd_mul_of_dvd_right (pair_dvd s' t') c)
    (dvd_mul_of_dvd_right (pair_dvd t' r') f)) (dvd_mul_of_dvd_right (pair_dvd r' s') i)
  convert mul_dvd_mul_left m div using 1
  unfold detThree
  ring

theorem order_dvd_three (π : trio x y u →* R) (surj : Function.Surjective π)
    (hx : π ⟨x,trioX x y u⟩ = X) (hy : π ⟨y,trioY x y u⟩ = Y)
    (hu : π ⟨u,trioU x y u⟩ = U)
    (r : X^a*Y^b*U^c = 1) (s : X^d*Y^e*U^f = 1) (t : X^g*Y^h*U^i = 1) :
    (Nat.card R : ℤ) ∣ detThree a b c d e f g h i := by
  have card := trio_quotient π surj hx hy hu
  rw [(middleGroup X Y).card_eq_card_quotient_mul_card_subgroup,Nat.cast_mul,← card]
  obtain ⟨p,q,eq⟩ := pair_index X Y U
  obtain ⟨c',rfl⟩ := index_divides r
  obtain ⟨f',rfl⟩ := index_divides s
  obtain ⟨i',rfl⟩ := index_divides t
  exact shifted_dvd eq r s t

theorem xyzWord.divisor [DecidableEq G] {v : G} {z : WeightTriple} {n : ℕ}
    (track : Tracks x y v z) (r : xyzWord x y u v z n a b c)
    (s : xyzWord x y u v z n d e f) (t : xyzWord x y u v z n g h i)
    (π : trio x y u →* R) (surj : Function.Surjective π) :
    (Nat.card R : ℤ) ∣ detThree a b c d e f g h i := by
  have l := trioX x y u
  have m := trioY x y u
  have k := trioU x y u
  exact order_dvd_three π surj rfl rfl rfl (r.relation track π l m k)
    (s.relation track π l m k) (t.relation track π l m k)

#print axioms pair_dvd
#print axioms shift_relation
#print axioms shifted_dvd
#print axioms order_dvd_three
#print axioms xyzWord.divisor

end Kourovka.«20.12»

/-!
## A cubic abelianization bound for every bad four-by-three grid
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {R : Type*} [CommGroup R]
variable {x y u i v w : G} {A B C W : Finset G} {s t z a b c : ℤ} {n : ℕ}

theorem Normal43.image_bound (l : Normal43 A x y u C)
    (π : trio x y u →* R) (surj : Function.Surjective π) :
    Finite R ∧ Nat.card R ≤ 27*(#C-2)^3 := by
  obtain ⟨v,z,track,span⟩ := l.rank
  obtain ⟨a,b,c,d,e,f,g,h,i,p,q,r,ne⟩ := span.independent
  have div := p.divisor track q r π surj
  have pos := abs_pos.mpr ne
  have ab {x y : ℤ} (h : x ∣ y) : x ∣ |y| := by
    rcases le_total 0 y with k|k
    · rwa [abs_of_nonneg k]
    rw [abs_of_nonpos k]
    exact dvd_neg.mpr h
  have bound := Int.le_of_dvd pos (ab div)
  have le := bound.trans (p.volume q r)
  have nz : Nat.card R ≠ 0 := by
    intro eq
    rw [eq,Nat.cast_zero,zero_dvd_iff] at div
    exact ne div
  exact ⟨(Nat.card_pos_iff.mp (Nat.pos_of_ne_zero nz)).2,by exact_mod_cast le⟩

theorem Normal43.ab_bound (l : Normal43 A x y u C) :
    Finite (Group.Abelianization (trio x y u)) ∧
    Nat.card (Group.Abelianization (trio x y u)) ≤ 27*(#C-2)^3 :=
  l.image_bound Group.Abelianization.of (Group.Abelianization.surjective_of _)

theorem trio_middle (x y u : G) : ∀ t ∈ ({1,x,y} : Finset G),
    t ∈ trio x y u := by
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with h|h|h <;> rw [h]
  · exact (trio x y u).one_mem
  · exact trioX x y u
  exact trioY x y u

theorem Normal43.row_mem (l : Normal43 A x y u C) : ∀ t ∈ A, t ∈ trio x y u := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp (l.sub ht)
  obtain ⟨z,hz,rfl⟩ := mem_inv.mp hb
  have left : a ∈ trio x y u := by
    rcases mem_insert.mp ha with e|e
    · rw [e];exact (trio x y u).one_mem
    rw [mem_singleton.mp e]
    exact trioU x y u
  exact (trio x y u).mul_mem left ((trio x y u).inv_mem (trio_middle x y u _ hz))

theorem Normal43.not_foelner (l : Normal43 A x y u C) :
    ¬ LeftFoelner (trio x y u) := by
  obtain ⟨p,q,m⟩ := marking_exists l.up l.bad l.rows l.mid l.last
  obtain ⟨a,b,_,_,_,h,_,_⟩ := m.frame l.mid
  apply m.power_nonamenable l.up l.bad l.rows l.mid l.last (i := a) (j := b)
    ⟨h.first,h.left⟩ ⟨h.second,h.right⟩ h.ne (by decide : 0 < 1) l.row_mem (trio_middle x y u)
  intro t ht
  let H := trio x y u
  exact H.mul_mem (H.mul_mem ht (H.pow_mem
    (H.mul_mem (H.inv_mem (trio_middle x y u _ h.first)) (trio_middle x y u _ h.second)) _)) (H.inv_mem ht)

theorem abelianization_43 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ x y u : G, ¬ LeftFoelner (trio x y u) ∧
      Finite (Group.Abelianization (trio x y u)) ∧
      Nat.card (Group.Abelianization (trio x y u)) ≤ 27*(#C-2)^3 := by
  obtain ⟨P,x,y,u,l⟩ := normal_43 h2 bad ca cb hc
  exact ⟨x,y,u,l.not_foelner,l.ab_bound⟩

#print axioms Normal43.image_bound
#print axioms Normal43.ab_bound
#print axioms trio_middle
#print axioms Normal43.row_mem
#print axioms Normal43.not_foelner
#print axioms abelianization_43

end Kourovka.«20.12»
