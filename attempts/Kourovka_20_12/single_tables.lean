/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import cross_directions
public import private_contacts

@[expose] public section

/-!
## A separated set of thirty-one words for column comparisons

The words include both difference sets of the five labels. Prove
separation once, and evaluate all small comparisons in the free group.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w : G}

structure Directions (x y : G) : Prop where
  one : Beyond x y
  two : Beyond y x
  three : Beyond (x⁻¹*y) y

omit [DecidableEq G] in
theorem Directions.swap (h : Directions x y) : Directions y x := by
  have t := h.three.off_inv.flip.shear.flip
  refine ⟨h.two,h.one,?_⟩
  convert t using 1 <;> group

theorem directions_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Directions x y := by
  obtain ⟨a,b,c⟩ := all_beyond_85 h2 g
  exact ⟨a,b,c⟩

def furtherList : List Alphabet :=
  [wx^1*(wy^4)⁻¹,
   wy^4,
   wy^1*wx*(wy^2)⁻¹*wx,
   wy^1*wx*wy^2*wx⁻¹,
   wy^1*wx*(wy^2)⁻¹*wx⁻¹,
   (wx⁻¹*wy)^1*wy*(wx⁻¹*wy)^2*wy⁻¹,
   (wx⁻¹*wy)^3*(wy^2)⁻¹,
   (wx⁻¹*wy)^1*wy*((wx⁻¹*wy)^2)⁻¹*wy⁻¹,
   (wx⁻¹*wy)^3,
   (wx⁻¹*wy)^2*wy^2,
   (wx⁻¹*wy)^3*wy^1,
   (wx⁻¹*wy)^4*(wy^2)⁻¹,
   (wx⁻¹*wy)^4,
   (wx⁻¹*wy)^3*wy^2,
   (wx⁻¹*wy)^4*wy^1,
   (wx⁻¹*wy)^5,
   (wx⁻¹*wy)^6,
   (wy⁻¹*wx)^2*wx^2,
   (wy⁻¹*wx)^3*(wx^2)⁻¹,
   (wy⁻¹*wx)^3*wx^1,
   (wy⁻¹*wx)^3*wx^2,
   (wy⁻¹*wx)^4*(wx^2)⁻¹,
   (wy⁻¹*wx)^4*wx^1,
   (wx^2*wy⁻¹)^2, (wx*wy)^2, (wx*(wy^2)⁻¹)^2]

def stencil : List Alphabet :=
  [1, wx, wy, wx⁻¹, wx⁻¹*wy, wx⁻¹*wx⁻¹, wx⁻¹*wx⁻¹*wy,
   wy⁻¹, wy⁻¹*wx, wy⁻¹*wx⁻¹, wy⁻¹*wx⁻¹*wy, wx*wx, wx*wy,
   wy⁻¹*wx*wx, wy⁻¹*wx*wy, wx⁻¹*wy⁻¹, wx⁻¹*wy⁻¹*wx, wy⁻¹*wy⁻¹, wy⁻¹*wy⁻¹*wx,
   wy*wx, wy*wy, wx⁻¹*wy*wx, wx⁻¹*wy*wy, wx*wy⁻¹*wx, wy*wx⁻¹*wy,
   (wx⁻¹*wy)^2, (wy⁻¹*wx)^2, (wx⁻¹*wy)^3, (wy⁻¹*wx)^3, wx⁻¹*wy*wx⁻¹, wy⁻¹*wx*wy⁻¹]

theorem further_ok (h2 : HasUniqueNProd 2 G) (f : Alphabet →* G)
    (d : Directions (f wx) (f wy)) : Avoids f furtherList := by
  have one := d.one
  have two := d.two
  have diag := d.three
  have back := d.swap.three
  have a : f wx ^ 2 * (f wy)⁻¹ ≠ 1 := by simpa using one.minus (show 0 < 2 by decide) 1
  have b : f wx * f wy ≠ 1 := by simpa using one.plus (show 0 < 1 by decide) 1
  have c : f wx * (f wy ^ 2)⁻¹ ≠ 1 := by simpa using one.minus (show 0 < 1 by decide) 2
  simp only [Avoids,furtherList,List.forall_mem_cons,map_mul,map_inv,map_pow]
  exact ⟨one.minus (by decide) 4,
    two.infinite (by decide),
    two.twice (by decide) 2,
    two.reverse (by decide) (by decide),
    two.straight (by decide) (by decide),
    diag.reverse (by decide) (by decide),
    diag.minus (by decide) 2,
    diag.straight (by decide) (by decide),
    diag.infinite (by decide),
    diag.plus (by decide) 2,
    diag.plus (by decide) 1,
    diag.minus (by decide) 2,
    diag.infinite (by decide),
    diag.plus (by decide) 2,
    diag.plus (by decide) 1,
    diag.infinite (by decide),
    diag.infinite (by decide),
    back.plus (by decide) 2,
    back.minus (by decide) 2,
    back.plus (by decide) 1,
    back.plus (by decide) 2,
    back.minus (by decide) 2,
    back.plus (by decide) 1,
    positive_power_ne h2 a (by decide),positive_power_ne h2 b (by decide),
    positive_power_ne h2 c (by decide),by simp⟩

set_option maxHeartbeats 40000000 in
theorem stencil_test :
    stencil.Pairwise (fun a b => HitsList (a⁻¹*b) (shortList wx ++ furtherList)) := by
  decide +kernel

def FaithfulOn (f : Alphabet →* G) (L : List Alphabet) : Prop :=
  ∀ ⦃a b : Alphabet⦄, a ∈ L → b ∈ L → f a = f b → a = b

theorem Directions.faithful (h2 : HasUniqueNProd 2 G) (f : Alphabet →* G)
    (d : Directions (f wx) (f wy)) : FaithfulOn f stencil := by
  have avoid := avoid_short (u := wx) f d.one d.two d.three (d.one.infinite (by decide))
  exact fun _ _ ha hb => separates_list (avoid.join (further_ok h2 f d)) stencil_test ha hb

#print axioms Directions.swap
#print axioms directions_85
#print axioms further_ok
#print axioms stencil_test
#print axioms Directions.faithful

end Kourovka.«20.12»

/-!
## Loss of unique products when columns are joined
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {L M B C U V T D S : Finset G} {x y u a b p : G}

noncomputable def singles (L B C : Finset G) : Finset G := by
  classical
  exact (L*B*C).filter (SingleAt L B C)

theorem mem_singles : p ∈ singles L B C ↔ SingleAt L B C p := by
  classical
  exact mem_filter.trans ⟨And.right,fun h => ⟨h.mem,h⟩⟩

theorem singles_sub : singles L B C ⊆ L*B*C :=
  fun _ h => (mem_singles.mp h).mem

theorem singles_band (L B C : Finset G) (a : G) :
    singles L B (band C a) = band (singles L B C) a := by
  ext p
  constructor
  · intro h
    have t := (mem_singles.mp h).band a⁻¹
    have same : band (band C a) a⁻¹ = C := by
      ext z
      simp only [mem_band]
      constructor
      · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
        simpa using hw
      intro hz
      exact ⟨_,⟨_,hz,rfl⟩,mul_inv_cancel_right _ _⟩
    rw [same] at t
    exact mem_band.mpr ⟨_,mem_singles.mpr t,inv_mul_cancel_right _ _⟩
  intro h
  obtain ⟨q,hq,rfl⟩ := mem_band.mp h
  exact mem_singles.mpr ((mem_singles.mp hq).band _)

theorem singles_union (L B U V : Finset G) :
    singles L B (U ∪ V) ⊆ singles L B U ∪ singles L B V := by
  intro p h
  obtain ⟨a,ha,b,hb,c,hc,e,un⟩ := mem_singles.mp h
  rcases mem_union.mp hc with h|h
  · exact mem_union_left _ (mem_singles.mpr ⟨a,ha,b,hb,c,h,e,
      fun i hi j hj k hk => un i hi j hj k (mem_union_left _ hk)⟩)
  exact mem_union_right _ (mem_singles.mpr ⟨a,ha,b,hb,c,h,e,
    fun i hi j hj k hk => un i hi j hj k (mem_union_right _ hk)⟩)

theorem keep_singles (L B U V : Finset G) :
    singles L B U \ (L*B*V) ⊆ singles L B (U ∪ V) := by
  intro p hp
  obtain ⟨h,out⟩ := mem_sdiff.mp hp
  refine mem_singles.mpr ((mem_singles.mp h).extend subset_union_left ?_)
  exact fun q hq c hc e => (mem_union.mp hc).resolve_right
    (fun k => out (mem_mul.mpr ⟨q,hq,c,k,e⟩))

noncomputable def penalty (L B U V : Finset G) : ℕ :=
  #(singles L B U ∩ (L*B*V)) + #(L*B*U ∩ singles L B V)

theorem penalty_symm (L B U V : Finset G) : penalty L B U V = penalty L B V U := by
  unfold penalty
  rw [inter_comm,inter_comm (L*B*U),Nat.add_comm]

theorem loss_union (L B U V : Finset G) :
    #(singles L B U) + #(singles L B V) ≤ #(singles L B (U ∪ V)) + penalty L B U V := by
  have a := keep_singles L B U V
  have b := keep_singles L B V U
  rw [union_comm V U] at b
  have sep : Disjoint (singles L B U \ (L*B*V)) (singles L B V \ (L*B*U)) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (singles_sub (mem_sdiff.mp k).1)
  have le := card_le_card (union_subset a b)
  rw [card_union_of_disjoint sep] at le
  have h := card_sdiff_add_card_inter (singles L B U) (L*B*V)
  have k := card_sdiff_add_card_inter (singles L B V) (L*B*U)
  unfold penalty
  rw [inter_comm (L*B*U)]
  omega

theorem penalty_add (L B U V T : Finset G) :
    penalty L B U (V ∪ T) ≤ penalty L B U V + penalty L B U T := by
  have left := card_union_le (singles L B U ∩ (L*B*V)) (singles L B U ∩ (L*B*T))
  have right := card_union_le (L*B*U ∩ singles L B V) (L*B*U ∩ singles L B T)
  have sub := card_le_card (inter_subset_inter (Subset.refl (L*B*U)) (singles_union L B V T))
  rw [inter_union_distrib_left] at sub
  unfold penalty
  rw [mul_union,inter_union_distrib_left]
  omega

noncomputable def totalLoss (L M B U V : Finset G) : ℕ := penalty L B U V + penalty M B U V

noncomputable def totalSingles (L M B C : Finset G) : ℕ := #(singles L B C) + #(singles M B C)

theorem totalLoss_symm (L M B U V : Finset G) : totalLoss L M B U V = totalLoss L M B V U := by
  unfold totalLoss
  rw [penalty_symm L,penalty_symm M]

theorem totalLoss_add (L M B U V T : Finset G) :
    totalLoss L M B U (V ∪ T) ≤ totalLoss L M B U V + totalLoss L M B U T := by
  unfold totalLoss
  have l := penalty_add L B U V T
  have r := penalty_add M B U V T
  omega

theorem total_loss_union (L M B U V : Finset G) :
    totalSingles L M B U + totalSingles L M B V ≤
      totalSingles L M B (U ∪ V) + totalLoss L M B U V := by
  unfold totalSingles totalLoss
  have l := loss_union L B U V
  have r := loss_union M B U V
  omega

#print axioms mem_singles
#print axioms singles_sub
#print axioms singles_band
#print axioms singles_union
#print axioms keep_singles
#print axioms penalty_symm
#print axioms loss_union
#print axioms penalty_add
#print axioms totalLoss_symm
#print axioms totalLoss_add
#print axioms total_loss_union

end Kourovka.«20.12»

/-!
## A transfer lemma for local products and their multiplicities
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {l b v W S R T : Finset Alphabet} {E : List Alphabet}
variable {L B V : Finset G} {a t : G} {z : Alphabet} {f : Alphabet →* G}

def ExactChart (E : List Alphabet) (l b v W S : Finset Alphabet) : Prop :=
  (∀ a ∈ l, a ∈ E) ∧ (∀ a ∈ b, a ∈ E) ∧ (∀ a ∈ v, a ∈ E) ∧
  (∀ a ∈ W, a ∈ E) ∧ W = l*b*v ∧ S ⊆ W ∧ ∀ p ∈ W, p ∈ S ↔ SingleAt l b v p

instance (E : List Alphabet) (l b v W S : Finset Alphabet) :
    Decidable (ExactChart E l b v W S) := by
  unfold ExactChart SingleAt
  infer_instance

theorem ExactChart.reflect (ok : ExactChart E l b v W S) (faith : FaithfulOn f E)
    (hz : z ∈ W) : SingleAt (l.image f) (b.image f) (v.image f) (f z) ↔ z ∈ S := by
  obtain ⟨cl,cb,cv,cw,eq,_,spec⟩ := ok
  rw [spec _ hz]
  constructor
  · rintro ⟨x,hx',y,hy',u,hu',e,un⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hu'
    refine ⟨x,hx,y,hy,u,hu,faith (cw _ (by rw [eq]; exact mul_mem_mul (mul_mem_mul hx hy) hu))
      (cw _ hz) (by rwa [map_mul,map_mul]),?_⟩
    intro i hi j hj k hk h
    obtain ⟨a,b,c⟩ := un _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) _
      (mem_image_of_mem _ hk) (by rw [← map_mul,← map_mul,h])
    exact ⟨faith (cl _ hi) (cl _ hx) a,faith (cb _ hj) (cb _ hy) b,faith (cv _ hk) (cv _ hu) c⟩
  rintro ⟨x,hx,y,hy,u,hu,e,un⟩
  refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,_,mem_image_of_mem _ hu,
    by rw [← map_mul,← map_mul,e],?_⟩
  intro i hi' j hj' k hk' h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hj'
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hk'
  have g : i*j*k ∈ W := by rw [eq]; exact mul_mem_mul (mul_mem_mul hi hj) hk
  obtain ⟨rfl,rfl,rfl⟩ := un _ hi _ hj _ hk (faith (cw _ g) (cw _ hz) (by rwa [map_mul,map_mul]))
  exact ⟨rfl,rfl,rfl⟩

theorem ExactChart.count (ok : ExactChart E l b v W S) (faith : FaithfulOn f E) :
    singles (l.image f) (b.image f) (v.image f) = S.image f := by
  ext p
  rw [mem_singles]
  constructor
  · intro h
    have m := h.mem
    rw [← image_mul,← image_mul,← ok.2.2.2.2.1] at m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ ((ok.reflect faith hz).mp h)
  intro h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact (ok.reflect faith (ok.2.2.2.2.2.1 hz)).mpr hz

structure LocalChart (f : Alphabet →* G) (L B V : Finset G) (a : G) (W S : Finset Alphabet) :
    Prop where
  products : L*B*V = band (W.image f) a
  ones : singles L B V = band (S.image f) a
  all_size : #(L*B*V) = #W
  one_size : #(singles L B V) = #S

theorem ExactChart.chart (ok : ExactChart E l b v W S) (faith : FaithfulOn f E) (a : G) :
    LocalChart f (l.image f) (b.image f) (band (v.image f) a) a W S := by
  have p : l.image f*b.image f*band (v.image f) a = band (W.image f) a := by
    rw [mul_band,ok.2.2.2.2.1,image_mul,image_mul]
  have s := singles_band (l.image f) (b.image f) (v.image f) a
  rw [ok.count faith] at s
  have inc := ok.2.2.2.1
  have sub := ok.2.2.2.2.2.1
  refine ⟨p,s,?_,?_⟩
  · rw [p,card_band]
    exact card_image_of_injOn (fun _ hi _ hj e => faith (inc _ hi) (inc _ hj) e)
  rw [s,card_band]
  exact card_image_of_injOn (fun _ hi _ hj e => faith (inc _ (sub hi)) (inc _ (sub hj)) e)

def crossWords (R T : Finset Alphabet) : Multiset Alphabet :=
  (R ×ˢ T).val.map (fun v => v.1⁻¹*v.2)

def hits (f : Alphabet →* G) (h : G) (s : Multiset Alphabet) : ℕ :=
  s.countP (fun z => f z = h)

theorem hits_add (f : Alphabet →* G) (h : G) (s t : Multiset Alphabet) :
    hits f h (s+t) = hits f h s + hits f h t := Multiset.countP_add _ _ _

theorem cross_bound (f : Alphabet →* G) (R T : Finset Alphabet) (a t : G) :
    #(band (R.image f) t ∩ band (T.image f) a) ≤ hits f (t*a⁻¹) (crossWords R T) := by
  let X := (R ×ˢ T).filter fun b => f (b.1⁻¹*b.2) = t*a⁻¹
  have sub : band (R.image f) t ∩ band (T.image f) a ⊆ X.image (fun b => f b.1*t) := by
    intro p hp
    obtain ⟨s,u⟩ := mem_inter.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_band.mp s
    obtain ⟨w,hw,e⟩ := mem_band.mp u
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,?_⟩,rfl⟩
    change f (r⁻¹*q) = _
    rw [map_mul,map_inv,show f q = f r*t*a⁻¹ from by rw [← e,mul_inv_cancel_right]]
    group
  have size : hits f (t*a⁻¹) (crossWords R T) = #X := by
    unfold hits crossWords
    rw [Multiset.countP_map]
    rfl
  rw [size]
  exact (card_le_card sub).trans card_image_le

theorem LocalChart.penalty_le (u : LocalChart f L B V a W S) {P : Finset G}
    (v : LocalChart f L B P t R T) :
    penalty L B V P ≤ hits f (t*a⁻¹) (crossWords R S + crossWords T W) := by
  unfold penalty
  rw [u.ones,u.products,v.ones,v.products,inter_comm,inter_comm (band (W.image f) a),hits_add]
  exact Nat.add_le_add (cross_bound _ _ _ _ _) (cross_bound _ _ _ _ _)

#print axioms ExactChart.reflect
#print axioms ExactChart.count
#print axioms ExactChart.chart
#print axioms hits_add
#print axioms cross_bound
#print axioms LocalChart.penalty_le

end Kourovka.«20.12»

/-!
## Exact local products for a singleton and a paired column
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {z : Alphabet} {f : Alphabet →* G}
variable {x y a b : G}

def wd := wy⁻¹*wx
def loneOnes (z : Alphabet) : Finset Alphabet := (halfGrid z).erase 1
def pairedGrid (z : Alphabet) : Finset Alphabet := halfGrid z * {1,wd}
def pairedOnes (z : Alphabet) : Finset Alphabet := pairedGrid z \ {1,wx,wd}

def pairTest (z : Alphabet) : Prop :=
  ExactChart stencil {1,z⁻¹} alphabetB {1,wd} (pairedGrid z) (pairedOnes z) ∧
  ExactChart stencil {1,z⁻¹} alphabetB {1} (halfGrid z) (loneOnes z) ∧
  #(pairedGrid z) = 8 ∧ #(pairedOnes z) = 5 ∧ #(halfGrid z) = 5 ∧ #(loneOnes z) = 4

instance (z : Alphabet) : Decidable (pairTest z) := by unfold pairTest;infer_instance

set_option maxHeartbeats 4000000 in
theorem pair_test (hz : z = wx ∨ z = wy) : pairTest z := by
  rcases hz with rfl|rfl <;> decide +kernel

theorem paired_chart (h : FaithfulOn f stencil) (hz : z = wx ∨ z = wy) (a : G) :
    LocalChart f {1,(f z)⁻¹} {1,f wx,f wy} {a,(f wy)⁻¹*f wx*a} a (pairedGrid z) (pairedOnes z) := by
  have e := (pair_test hz).1.chart h a
  simpa only [band,wd,alphabetB,image_insert,image_singleton,map_mul,map_one,map_inv,one_mul] using e

theorem lone_chart (h : FaithfulOn f stencil) (hz : z = wx ∨ z = wy) (a : G) :
    LocalChart f {1,(f z)⁻¹} {1,f wx,f wy} {a} a (halfGrid z) (loneOnes z) := by
  have e := (pair_test hz).2.1.chart h a
  simpa only [band,alphabetB,image_insert,image_singleton,map_one,map_inv,one_mul] using e

def pairLossWords (z : Alphabet) : Multiset Alphabet :=
  crossWords (halfGrid z) (pairedOnes z) + crossWords (loneOnes z) (pairedGrid z)

def lossWords := pairLossWords wx + pairLossWords wy

noncomputable def columnCost (x y a t : G) :=
  totalLoss {1,x⁻¹} {1,y⁻¹} {1,x,y} {a,y⁻¹*x*a} {t}

theorem paired_cost (h : FaithfulOn f stencil) (a t : G) :
    columnCost (f wx) (f wy) a t ≤ hits f (t*a⁻¹) lossWords := by
  unfold columnCost totalLoss lossWords
  rw [hits_add]
  exact Nat.add_le_add
    ((paired_chart h (.inl rfl) a).penalty_le (lone_chart h (.inl rfl) t))
    ((paired_chart h (.inr rfl) a).penalty_le (lone_chart h (.inr rfl) t))

theorem paired_counts (h : FaithfulOn f stencil) (hz : z = wx ∨ z = wy) (a : G) :
    #(singles {1,(f z)⁻¹} {1,f wx,f wy} {a,(f wy)⁻¹*f wx*a}) = 5 ∧
    #(singles {1,(f z)⁻¹} {1,f wx,f wy} {a}) = 4 := by
  have t := (pair_test hz).2.2
  exact ⟨(paired_chart h hz a).one_size.trans t.2.1,(lone_chart h hz a).one_size.trans t.2.2.2⟩

theorem word_model (h2 : HasUniqueNProd 2 G) (d : Directions x y) :
    ∃ f : Alphabet →* G, f wx = x ∧ f wy = y ∧ FaithfulOn f stencil := by
  obtain ⟨f,fx,fy,_⟩ := alphabet_lift (Subgroup.mem_top x) (Subgroup.mem_top y)
    (Subgroup.mem_top (1 : G))
  exact ⟨f,fx,fy,Directions.faithful h2 f (by rwa [fx,fy])⟩

theorem Directions.counts (d : Directions x y) (h2 : HasUniqueNProd 2 G) (a : G) :
    #(singles {1,x⁻¹} {1,x,y} {a,y⁻¹*x*a}) = 5 ∧ #(singles {1,x⁻¹} {1,x,y} {a}) = 4 ∧
    #(singles {1,y⁻¹} {1,x,y} {a,y⁻¹*x*a}) = 5 ∧ #(singles {1,y⁻¹} {1,x,y} {a}) = 4 := by
  obtain ⟨f,rfl,rfl,h⟩ := word_model h2 d
  have ax := paired_counts h (.inl rfl) a
  exact ⟨ax.1,ax.2,paired_counts h (.inr rfl) a⟩

#print axioms pair_test
#print axioms paired_chart
#print axioms lone_chart
#print axioms paired_cost
#print axioms paired_counts
#print axioms word_model
#print axioms Directions.counts

end Kourovka.«20.12»

/-!
## A two-part bound on the number of lost singles

Each of the two parts evaluates injectively on its support. The exceptional
words can be tested against both parts, giving exact frequencies there.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {E : List Alphabet} {M : Multiset Alphabet} {h : G} {w s : Alphabet}

theorem hits_at (r : ∀ a ∈ M, f a = f w → a = w) : hits f (f w) M = M.count w := by
  refine Multiset.countP_congr rfl ?_
  intro a ha
  exact propext ⟨fun e => (r _ ha e).symm,fun e => congrArg f e.symm⟩

theorem hits_limit (faith : FaithfulOn f E) (sub : ∀ a ∈ M, a*s ∈ E)
    (size : ∀ a ∈ M, f a = h → M.count a ≤ 2) : hits f h M ≤ 2 := by
  by_cases h0 : hits f h M = 0
  · omega
  obtain ⟨a,ha,e⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero h0)
  have eq : hits f (f a) M = M.count a := by
    apply hits_at
    exact fun w hw h => mul_right_cancel
      (faith (sub _ hw) (sub _ ha) (by rw [map_mul,map_mul,h]))
  rw [e] at eq
  exact eq.le.trans (size a ha e)

def heavyWords : Finset Alphabet :=
  {wx*wd,wy,wx⁻¹,wx⁻¹*wd,wy⁻¹,wy⁻¹*wd,wd⁻¹,wd^2}

def checkWords : Finset Alphabet :=
  heavyWords ∪ {1,wd,wd^3,(wd^2)⁻¹}

def basePart := lossWords.filter (fun a => a ∈ stencil)
def nextPart := lossWords.filter (fun a => a ∉ stencil)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 8000000 in
theorem frequency_table :
    (∀ a ∈ nextPart.toFinset, a*wd⁻¹ ∈ stencil) ∧
    (∀ a ∈ basePart.toFinset, a ∉ checkWords → basePart.count a ≤ 2) ∧
    (∀ a ∈ nextPart.toFinset, a ∉ checkWords → nextPart.count a ≤ 2) ∧
    (∀ a ∈ checkWords, a ∈ stencil ∧ a*wd⁻¹ ∈ stencil ∧
      (a ≠ 1 → a ≠ wd → lossWords.count a ≤ 6) ∧
      (a ≠ 1 → a ≠ wd → 5 ≤ lossWords.count a → a ∈ heavyWords) ∧
      (a ≠ 1 → a ≠ wd → 6 ≤ lossWords.count a → a = wd⁻¹ ∨ a = wd^2)) ∧
    lossWords.count (wd^3) = 0 ∧ lossWords.count ((wd^2)⁻¹) = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem hits_exact (faith : FaithfulOn f stencil) (hw : w ∈ checkWords) :
    hits f (f w) lossWords = lossWords.count w := by
  obtain ⟨a,b,_⟩ := frequency_table.2.2.2.1 _ hw
  apply hits_at
  intro t ht e
  by_cases v : t ∈ stencil
  · exact faith v a e
  have h' : t ∈ nextPart.toFinset := Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ht,v⟩)
  exact mul_right_cancel (faith (frequency_table.1 _ h') b (by rw [map_mul,map_mul,e]))

theorem hits_small (faith : FaithfulOn f stencil) (out : h ∉ checkWords.image f) :
    hits f h lossWords ≤ 4 := by
  have no : ∀ a, f a = h → a ∉ checkWords :=
    fun a ha k => out (mem_image.mpr ⟨a,k,ha⟩)
  have b : hits f h basePart ≤ 2 :=
    hits_limit (s := 1) faith (fun _ ha => by rw [mul_one];exact (Multiset.mem_filter.mp ha).2)
      (fun a ha e => frequency_table.2.1 a (Multiset.mem_toFinset.mpr ha) (no _ e))
  have c : hits f h nextPart ≤ 2 :=
    hits_limit (s := wd⁻¹) faith
      (fun _ ha => frequency_table.1 _ (Multiset.mem_toFinset.mpr ha))
      (fun a ha e => frequency_table.2.2.1 a (Multiset.mem_toFinset.mpr ha) (no _ e))
  have eq : basePart + nextPart = lossWords := Multiset.filter_add_not _ _
  rw [← eq,hits_add]
  omega

structure CostBound (f : Alphabet →* G) (h : G) (n : ℕ) : Prop where
  bound : n ≤ 6
  large : 5 ≤ n → h ∈ heavyWords.image f
  full : 6 ≤ n → h = f wd⁻¹ ∨ h = f (wd^2)
  far : h = f (wd^3) ∨ h = f ((wd^2)⁻¹) → n = 0

theorem costs_of_hits {n : ℕ} (faith : FaithfulOn f stencil) (l : n ≤ hits f h lossWords)
    (non : h ≠ 1) (diff : h ≠ f wd) : CostBound f h n := by
  have far : h = f (wd^3) ∨ h = f ((wd^2)⁻¹) → n = 0 := by
    have v := frequency_table.2.2.2.2
    rintro (e|e)
    · rw [e,hits_exact faith (by simp [checkWords]),v.1] at l
      omega
    rw [e,hits_exact faith (by simp [checkWords]),v.2] at l
    omega
  by_cases hh : h ∈ checkWords.image f
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    have a1 : a ≠ 1 := fun e => non (by rw [e,map_one])
    have ad : a ≠ wd := fun e => diff (by rw [e])
    obtain ⟨_,_,s,p,q⟩ := frequency_table.2.2.2.1 _ ha
    rw [hits_exact faith ha] at l
    refine ⟨l.trans (s a1 ad),fun m => mem_image_of_mem _ (p a1 ad (m.trans l)),?_,far⟩
    intro m
    exact (q a1 ad (m.trans l)).imp (congrArg f) (congrArg f)
  have b := l.trans (hits_small faith hh)
  exact ⟨by omega,fun _ => by omega,fun _ => by omega,far⟩

theorem paired_budget (faith : FaithfulOn f stencil) {a t : G}
    (at' : t ≠ a) (dt : t ≠ (f wy)⁻¹*f wx*a) :
    CostBound f (t*a⁻¹) (columnCost (f wx) (f wy) a t) := by
  apply costs_of_hits faith (paired_cost faith a t) (fun e => at' (mul_inv_eq_one.mp e))
  intro h
  apply dt
  simpa only [wd,map_mul,map_inv,inv_mul_cancel_right] using congrArg (·*a) h

#print axioms hits_at
#print axioms hits_limit
#print axioms frequency_table
#print axioms hits_exact
#print axioms hits_small
#print axioms costs_of_hits
#print axioms paired_budget

end Kourovka.«20.12»

/-!
## Two disjoint paired blocks lose fewer than ten singles between them
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {x y a b h : G} {m n : ℕ}

theorem heavy_test :
    ∀ t ∈ heavyWords, t ∈ stencil ∧ t⁻¹ ∈ stencil ∧
      (t⁻¹ ∈ heavyWords → (wd*t ∈ stencil ∧ wd*t ∉ heavyWords) ∨
        (wd*t⁻¹ ∈ stencil ∧ wd*t⁻¹ ∉ heavyWords)) := by
  decide +kernel

theorem heavy_reflect (faith : FaithfulOn f stencil) {t : Alphabet} (ht : t ∈ stencil)
    (e : f t ∈ heavyWords.image f) : t ∈ heavyWords := by
  obtain ⟨s,hs,g⟩ := mem_image.mp e
  exact (faith (heavy_test _ hs).1 ht g) ▸ hs

theorem heavy_four (faith : FaithfulOn f stencil)
    (p : h ∈ heavyWords.image f) (q : f wd*h ∈ heavyWords.image f)
    (r : h⁻¹ ∈ heavyWords.image f) (s : f wd*h⁻¹ ∈ heavyWords.image f) : False := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp p
  obtain ⟨_,inv,step⟩ := heavy_test _ ht
  rw [← map_inv] at r s
  rcases step (heavy_reflect faith inv r) with v|v
  · exact v.2 (heavy_reflect faith v.1 (by rwa [map_mul]))
  exact v.2 (heavy_reflect faith v.1 (by rwa [map_mul]))

theorem CostBound.double (k : CostBound f h m) (l : CostBound f (f wd*h) n)
    (nd : h ≠ f wd) (ne : f wd*h ≠ 1) (size : 10 ≤ m+n) :
    h ∈ heavyWords.image f ∧ f wd*h ∈ heavyWords.image f := by
  have a := k.bound
  have b := l.bound
  have lm : m < 6 := by
    by_contra! high
    rcases k.full high with e|e
    · exact ne (by rw [e,map_inv,mul_inv_cancel])
    have z := l.far (.inl (by rw [e,← map_mul,← pow_succ']))
    omega
  have ln : n < 6 := by
    by_contra! high
    rcases l.full high with e|e
    · have eq : h = f ((wd^2)⁻¹) := by
        apply mul_left_cancel (a := f wd)
        rw [e,map_inv,map_inv,map_pow];group
      have z := k.far (.inr eq)
      omega
    apply nd
    exact mul_left_cancel (a := f wd) (by rw [e,map_pow,pow_two])
  exact ⟨k.large (by omega),l.large (by omega)⟩

def ratioPair (x y a : G) : Finset G := {a,y⁻¹*x*a}

noncomputable def betweenPairs (x y a b : G) :=
  totalLoss {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y a) (ratioPair x y b)

theorem two_heavy (faith : FaithfulOn f stencil)
    (sep : Disjoint (ratioPair (f wx) (f wy) a) (ratioPair (f wx) (f wy) b))
    (size : 10 ≤ betweenPairs (f wx) (f wy) a b) :
    b*a⁻¹ ∈ heavyWords.image f ∧ f wd*(b*a⁻¹) ∈ heavyWords.image f := by
  let x := f wx
  let y := f wy
  let c := y⁻¹*x*b
  have off : ∀ t ∈ ratioPair x y b, t ≠ a ∧ t ≠ y⁻¹*x*a := by
    intro t ht
    have no := disjoint_left.mp sep.symm ht
    exact ⟨fun e => no (by rw [e];simp [ratioPair]),fun e => no (by rw [e];simp [ratioPair,x,y])⟩
  have l := off b (by simp [ratioPair])
  have r := off c (by simp [ratioPair,c])
  have eq : c*a⁻¹ = f wd*(b*a⁻¹) := by simp only [wd,map_mul,map_inv,c,x,y,mul_assoc]
  have bound := paired_budget faith r.1 r.2
  rw [eq] at bound
  apply (paired_budget faith l.1 l.2).double bound
  · intro e
    exact l.2 (by simpa only [wd,map_mul,map_inv,inv_mul_cancel_right] using congrArg (·*a) e)
  · rw [← eq]
    exact fun e => r.1 (mul_inv_eq_one.mp e)
  apply size.trans
  have v := totalLoss_add ({1,x⁻¹} : Finset G) {1,y⁻¹} {1,x,y} (ratioPair x y a) {b} {c}
  rw [singleton_union] at v
  exact v

theorem Directions.two_pairs (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (sep : Disjoint (ratioPair x y a) (ratioPair x y b)) :
    betweenPairs x y a b ≤ 9 := by
  obtain ⟨f,rfl,rfl,h⟩ := word_model h2 d
  by_contra! high
  have e : betweenPairs (f wx) (f wy) a b = betweenPairs (f wx) (f wy) b a :=
    totalLoss_symm _ _ _ _ _
  obtain ⟨p,q⟩ := two_heavy h sep high
  obtain ⟨r,s⟩ := two_heavy h sep.symm (by rwa [← e])
  exact heavy_four h p q (by rwa [mul_inv_rev,inv_inv]) (by rwa [mul_inv_rev,inv_inv])

theorem Directions.pair_lower (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (sep : Disjoint (ratioPair x y a) (ratioPair x y b)) :
    11 ≤ totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y a ∪ ratioPair x y b) := by
  have count (v : G) : totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} (ratioPair x y v) = 10 := by
    obtain ⟨p,_,q,_⟩ := d.counts h2 v
    rw [totalSingles,ratioPair,p,q]
  have e := total_loss_union ({1,x⁻¹} : Finset G) {1,y⁻¹} {1,x,y} (ratioPair x y a) (ratioPair x y b)
  rw [count a,count b] at e
  have bnd := d.two_pairs h2 sep
  unfold betweenPairs at bnd
  omega

#print axioms heavy_test
#print axioms heavy_reflect
#print axioms heavy_four
#print axioms CostBound.double
#print axioms two_heavy
#print axioms Directions.two_pairs
#print axioms Directions.pair_lower

end Kourovka.«20.12»

/-!
## A singleton opposite two pairs in the mixed grid
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {J : Subgroup G}
variable {x y u a b w : G} {C P Q : Finset G}

theorem MixedRows.opposite_bound (d : MixedRows x y u C)
    (hx : x ∈ J) (hy : y ∈ J) (out : u ∉ J) (h : TwoCosets J C P Q) :
    #(singles {1,x⁻¹} {1,x,y} P) ≤ #(({1,y⁻¹} : Finset G)*{1,x,y}*Q) := by
  have tr := d.sends_exact hx hy out h.eq h.left h.apart
  exact card_le_card_of_injOn (fun p => u⁻¹*p)
    (fun _ hp => tr _ (mem_singles.mp hp)) (fun _ _ _ _ => mul_left_cancel)

theorem MixedRows.five_opposite (d : MixedRows x y u C)
    (hx : x ∈ J) (hy : y ∈ J) (out : u ∉ J) (h : TwoCosets J C P {w}) :
    #(singles {1,x⁻¹} {1,x,y} P) ≤ 5 := by
  have le := d.opposite_bound hx hy out h
  have flip : ({1,x,y} : Finset G) = {1,y,x} := by ext z;simp [or_comm]
  have eq (V : Finset G) : V*{w} = band V w := by
    ext z
    simp only [mem_mul,mem_band,mem_singleton,exists_eq_left]
  rw [flip,five_grid,eq,card_band,d.grid.exchange.five_count] at le
  rwa [flip]

theorem MixedRows.no_one_four (d : MixedRows x y u C) (dir : Directions x y)
    (size : #C = 5) (hx : x ∈ J) (hy : y ∈ J) (out : u ∉ J)
    (h : TwoCosets J C {w} (ratioPair x y a ∪ ratioPair x y b)) : False := by
  have s := d.five_opposite hx hy out h.symm
  have t := d.swap.five_opposite hy hx (fun v => out (by simpa using J.inv_mem v)) h.symm
  rw [show ({1,y,x} : Finset G) = {1,x,y} by ext z;simp [or_comm]] at t
  have le (z : G) : #(ratioPair x y z) ≤ 2 := (card_insert_le _ _).trans (by simp)
  have eq := h.eq
  rw [singleton_union] at eq
  have sep := (five_disjoint_pairs size eq (le a) (le b)).2.2.1
  have lower := dir.pair_lower d.up sep
  unfold totalSingles at lower
  omega

theorem MixedRows.pair_three (d : MixedRows x y u {1,y⁻¹*x,b,y⁻¹*x*b,w})
    (dir : Directions x y) (size : #({1,y⁻¹*x,b,y⁻¹*x*b,w} : Finset G) = 5)
    (out : u ∉ middleGroup x y) :
    ∃ p q c, TwoCosets (middleGroup x y) {1,y⁻¹*x,b,y⁻¹*x*b,w}
      (ratioPair x y p) (ratioPair x y q ∪ {c}) := by
  obtain ⟨P,Q,h,p,q,c,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := d.two85 out
  · exact (d.no_one_four (a := p) (b := q) dir size (middle_x x y) (middle_y x y) out h).elim
  exact ⟨p,q,c,h⟩

#print axioms MixedRows.opposite_bound
#print axioms MixedRows.five_opposite
#print axioms MixedRows.no_one_four
#print axioms MixedRows.pair_three

end Kourovka.«20.12»
