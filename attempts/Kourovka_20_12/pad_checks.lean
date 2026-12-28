/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import coset_growth

@[expose] public section

/-!
## The size of the product of the first two factors

An active marking has two doubles and there is at most one more.
A formal grid of the same size maps injectively onto the actual grid.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C F : Finset G} {p q r : G}

theorem cell_count (A B : Finset G) : #A * #B = ∑ v ∈ A*B, #(rowSet A B v) := by
  have mp : (↑(A ×ˢ B) : Set (G × G)).MapsTo (fun h => h.1*h.2) (↑(A*B) : Set G) :=
    fun _ h => mul_mem_mul (mem_product.mp h).1 (mem_product.mp h).2
  rw [← card_product,card_eq_sum_card_fiberwise mp]
  apply sum_congr rfl
  intro v _
  apply card_bij (fun t _ => t.1)
  · intro t ht
    obtain ⟨h,e⟩ := mem_filter.mp ht
    exact mem_rowSet.mpr ⟨(mem_product.mp h).1,t.2,(mem_product.mp h).2,e⟩
  · intro l hl r hr eq
    have e : l.1*l.2 = r.1*r.2 := (mem_filter.mp hl).2.trans (mem_filter.mp hr).2.symm
    rw [eq] at e
    exact Prod.ext eq (mul_left_cancel e)
  · intro a ha
    obtain ⟨ha,b,hb,e⟩ := mem_rowSet.mp ha
    exact ⟨(a,b),mem_filter.mpr ⟨mk_mem_product ha hb,e⟩,rfl⟩

theorem cell_count_bound (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (marked : ∀ v, Multiple A B v → v ∈ F) : 12 ≤ #(A*B) + #F := by
  classical
  have h (v : G) : #(rowSet A B v) ≤ 1 + (if v ∈ F then 1 else 0) := by
    by_cases rep : Multiple A B v
    · rw [first_doubles h2 bad ca cb hc rep,ite_eq_left (marked v rep)]
    · apply le_trans (b := 1) _ (by omega)
      exact card_le_one.mpr fun a ha b hb => by
        by_contra ne
        exact rep (multiple_of_rows ha hb (rowSet_subset ha) (rowSet_subset hb) ne)
  have count := cell_count A B
  rw [ca,cb] at count
  calc
    12 = ∑ v ∈ A*B, #(rowSet A B v) := count
    _ ≤ ∑ v ∈ A*B, (1 + if v ∈ F then 1 else 0) := sum_le_sum (fun v _ => h v)
    _ = #(A*B) + #((A*B).filter (· ∈ F)) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one, ← sum_filter, sum_const,
        smul_eq_mul,Nat.mul_one]
    _ ≤ #(A*B) + #F := Nat.add_le_add_left (card_le_card (fun _ h => (mem_filter.mp h).2)) _

theorem Marking.cell_count (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q) :
    9 ≤ #(A*B) ∧ ActiveIn (A*B) C {p,q,r} := by
  have all : ∀ v, Multiple A B v → v ∈ ({p,q,r} : Finset G) := by
    intro v h
    by_cases vp : v = p
    · simp [vp]
    by_cases vq : v = q
    · simp [vq]
    simp [d.unique_extra h2 bad ca cb hc h vp vq mr rp rq]
  have count := cell_count_bound h2 bad ca cb hc all
  rw [show #({p,q,r} : Finset G) = 3 by simp [d.ne,rp.symm,rq.symm]] at count
  exact ⟨by omega,fun v hv _ hh u => all v (multiple_left bad hv hh u)⟩

#print axioms cell_count
#print axioms cell_count_bound
#print axioms Marking.cell_count

end Kourovka.«20.12»

/-!
## Verifying small left paddings in the free group

Only the original prefix set needs to map injectively. The padded
set, shifts and line representatives are allowed to coalesce in G.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G W : Type*} [Group G] [DecidableEq G] [Group W] [DecidableEq W]
variable {P E X L : Finset W} {z : W} {C : Finset G} {m k n : ℕ} {H : Subgroup G}

/-- The explicit test. An active label is interior or also has an
expression using an inactive label. A short line meets the list L
up to one shift. -/
def PadOK (P E X L : Finset W) (z : W) (n k : ℕ) : Prop :=
  #P ≤ n ∧ (1 : W) ∈ X ∧ #L ≤ k ∧ E ⊆ P ∧
  (∀ g ∈ X*P, (g*z ∈ X*P ∧ g*z⁻¹ ∈ X*P) ∨ g ∈ X*(P \ E)) ∧
  ∀ g ∈ X*P, (g*z ∈ X*P ∧ g*z⁻¹ ∈ X*P) ∨ g*z^2 ∈ X*P ∨
    g*(z^2)⁻¹ ∈ X*P ∨ ∃ v ∈ L, g = v ∨ g = v*z ∨ g = v*z⁻¹

instance (P E X L : Finset W) (z : W) (n k : ℕ) : Decidable (PadOK P E X L z n k) := by
  unfold PadOK
  infer_instance

/-- One fixed list of origins for all exponents. -/
def TurnList (L : Finset G) (x : G) : Prop :=
  ∀ m : ℕ, 2 ≤ m → Isolates (L.image (fun v => v*x^m*v⁻¹))

def SmallTurns (H : Subgroup G) (x : G) (k : ℕ) : Prop :=
  ∃ L : Finset G, #L ≤ k ∧ (∀ v ∈ L, v ∈ H) ∧ TurnList L x

theorem PadOK.inside (test : PadOK P E X L z n k) (f : W →* G)
    (size : n ≤ #(P.image f)) (live : ActiveIn (P.image f) C (E.image f)) :
    Inside ((X*P).image f) C (f z) := by
  obtain ⟨cnt,_,_,sub,all,_⟩ := test
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := P)) (le_trans cnt size))
  intro v hv c hc u
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
  rcases all g hg with yes|alt
  · exact ⟨by simpa only [map_mul] using mem_image_of_mem f yes.1,
      by simpa only [map_mul,map_inv] using mem_image_of_mem f yes.2⟩
  obtain ⟨x,hx,t,ht,rfl⟩ := mem_mul.mp alt
  rw [image_mul,map_mul] at u
  obtain ⟨hp,off⟩ := mem_sdiff.mp ht
  obtain ⟨e,he,eq⟩ := mem_image.mp
    (live _ (mem_image_of_mem f hp) _ hc (drop_multiplier (mem_image_of_mem f hx) u))
  exact (off ((inj (sub he) hp eq) ▸ he)).elim

theorem PadOK.cover (test : PadOK P E X L z n k) (f : W →* G)
    (hm : 2 ≤ m) (p : G) (hp : p ∈ (X*P).image f)
    (short : ¬ Along ((X*P).image f) (f z) p) :
    ∃ v ∈ L, StepAt (f v*(f z)^m*(f v)⁻¹) (f z) p := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
  rcases test.2.2.2.2.2 g hg with h|h|h|⟨v,hv,e⟩
  · exact (short (.inl ⟨by simpa only [map_mul] using mem_image_of_mem f h.1,
      by simpa only [map_mul,map_inv] using mem_image_of_mem f h.2⟩)).elim
  · exact (short (.inr ⟨2,le_rfl,.inl
      (by simpa only [map_mul,map_pow] using mem_image_of_mem f h)⟩)).elim
  · exact (short (.inr ⟨2,le_rfl,.inr
      (by simpa only [map_mul,map_pow,map_inv] using mem_image_of_mem f h)⟩)).elim
  refine ⟨v,hv,m,hm,.inl ?_⟩
  rcases e with e|e|e <;> rw [e] <;> simp only [map_mul,map_inv,mul_assoc,inv_mul_cancel_left] <;> group

theorem PadOK.list (test : PadOK P E X L z n k) (f : W →* G)
    (h2 : HasUniqueNProd 2 G) (hz : f z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (size : n ≤ #(P.image f))
    (live : ActiveIn (P.image f) C (E.image f)) : TurnList (L.image f) (f z) := by
  have hx : X.Nonempty := ⟨1,test.2.1⟩
  intro m hm Y hy
  have inside := test.inside f size live
  obtain ⟨y,hy',p,hp',out⟩ := short_translate h2 hz ((hx.mul hp).image f) hc inside hy
  obtain ⟨v,hv,step⟩ := test.cover f hm _ hp' (fun yes => out (yes.left hy'))
  refine ⟨y,hy',_,mem_image_of_mem _ (mem_image_of_mem f hv),?_⟩
  intro i hi
  by_contra ne
  exact out (step.along hp' ne hi)

theorem PadOK.small (test : PadOK P E X L z n k) (f : W →* G)
    (h2 : HasUniqueNProd 2 G) (hz : f z ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (size : n ≤ #(P.image f))
    (live : ActiveIn (P.image f) C (E.image f)) (sub : ∀ w, f w ∈ H) :
    SmallTurns H (f z) k := by
  refine ⟨L.image f,le_trans card_image_le test.2.2.1,?_,test.list f h2 hz hp hc size live⟩
  intro t ht
  obtain ⟨v,_,rfl⟩ := mem_image.mp ht
  exact sub v

#print axioms PadOK.list
#print axioms PadOK.inside
#print axioms PadOK.cover
#print axioms PadOK.small

abbrev Alphabet := FreeGroup ℕ
def wx : Alphabet := FreeGroup.of 0
def wy : Alphabet := FreeGroup.of 1
def wu : Alphabet := FreeGroup.of 2
def alphabetB : Finset Alphabet := {1,wx,wy}
def alphabetA (z u : Alphabet) : Finset Alphabet := {1,wx⁻¹,u,u*z⁻¹}
def sheet (z u : Alphabet) : Finset Alphabet := alphabetA z u * alphabetB
def halfGrid (z : Alphabet) : Finset Alphabet := ({1,z⁻¹} : Finset Alphabet) * alphabetB

/-- Cases with fewer than four formal rows cannot yield four actual
rows. Otherwise an explicit witness suffices in the free group. -/
def CheckedPad (z u : Alphabet) (E : Finset Alphabet) (n k : ℕ) : Prop :=
  #(alphabetA z u) < 4 ∨ ∃ X L, PadOK (sheet z u) E X L wx n k

end Kourovka.«20.12»

/-!
## Finite certificates for two marked pairs

The first pair uses 1 and x. The second uses 1 and z, where z is x or y.
When a further collision s = u t occurs, the four nonidentity choices
in each half determine u = s t⁻¹. In each branch we exhibit the
padding and the covering list, or the four formal rows coincide in part.
All finite-set tests use kernel reduction.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

theorem half_x : halfGrid wx = {1,wx,wy,wx⁻¹,wx⁻¹*wy} := by decide +kernel

theorem half_y : halfGrid wy = {1,wx,wy,wy⁻¹,wy⁻¹*wx} := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem base_x : CheckedPad wx wu {1,wu} 10 4 :=
  .inr ⟨{1},{wy,wu*wx⁻¹*wy,wu*wy,wx⁻¹*wy},by decide +kernel⟩

set_option maxHeartbeats 4000000 in
theorem base_y : CheckedPad wy wu {1,wu} 10 8 :=
  .inr ⟨{1,wu*wy⁻¹*wu⁻¹},
      {wy,wu*wy⁻¹,wu,wu*wy⁻¹*wu⁻¹*wy,wu*wy⁻¹*wy⁻¹,wu*wy⁻¹*wu⁻¹*wx⁻¹*wy,wu*wy,wx⁻¹*wy},
      by decide +kernel⟩

set_option maxHeartbeats 50000000 in
theorem cross_x (s t : Alphabet) (hs : s ∈ halfGrid wx) (ht : t ∈ halfGrid wx)
    (sn : s ≠ 1) (tn : t ≠ 1) :
    CheckedPad wx (s*t⁻¹) {1,s*t⁻¹,s} 9 4 := by
  rw [half_x] at hs
  rw [half_x] at ht
  simp only [mem_insert, mem_singleton, sn, tn, false_or] at hs ht
  rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx*wy⁻¹},
      {wx*wy⁻¹*wx*wy⁻¹*wx⁻¹*wy,wy,wx*wy⁻¹*wx⁻¹*wy,wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1},{wx*wy,wy,wx*wx*wy,wx⁻¹*wy},by decide +kernel⟩
  · exact .inr ⟨{1,wx⁻¹*wy*wx⁻¹},
      {wx⁻¹*wy*wx⁻¹*wx⁻¹*wy,wy,wx⁻¹*wy*wx⁻¹*wy,wx*wy⁻¹*wx*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wx*wy⁻¹},
      {wy*wx⁻¹*wx⁻¹*wy,wy*wx⁻¹*wy,wx*wy⁻¹*wx⁻¹*wy,wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx⁻¹*wy⁻¹},{wx⁻¹*wy⁻¹*wx⁻¹*wy,wy*wx*wy,wy*wy,wx⁻¹*wy},by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1},{wx⁻¹*wx⁻¹*wx⁻¹*wy,wy,wx⁻¹*wx⁻¹*wy,wx⁻¹*wy},by decide +kernel⟩
  · exact .inr ⟨{1,wx⁻¹*wy⁻¹},
      {wx⁻¹*wy⁻¹*wx⁻¹*wy,wy,wx⁻¹*wy⁻¹*wx⁻¹*wy⁻¹*wx⁻¹*wy,wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx⁻¹*wy⁻¹*wx},
      {wx⁻¹*wy⁻¹*wy⁻¹*wx*wy,wy,wx⁻¹*wy⁻¹*wx*wy,wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wx⁻¹*wy*wx⁻¹},
      {wy,wx⁻¹*wy*wx⁻¹*wx⁻¹*wy*wx⁻¹*wy,wx⁻¹*wy*wx⁻¹*wy,wx⁻¹*wy*wx⁻¹*wx⁻¹*wy*wx⁻¹*wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx⁻¹*wy⁻¹*wx},
      {wx⁻¹*wy*wy,wy,wx⁻¹*wy⁻¹*wx*wy,wx⁻¹*wy*wx*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)

set_option maxHeartbeats 50000000 in
theorem cross_y (s t : Alphabet) (hs : s ∈ halfGrid wx) (ht : t ∈ halfGrid wy)
    (sn : s ≠ 1) (tn : t ≠ 1) :
    CheckedPad wy (s*t⁻¹) {1,s*t⁻¹,s} 9 8 := by
  rw [half_x] at hs
  rw [half_y] at ht
  simp only [mem_insert, mem_singleton, sn, tn, false_or] at hs ht
  rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx*wy⁻¹*wx⁻¹,wy*wx⁻¹},
      {wx*wy⁻¹*wy⁻¹*wy⁻¹,wx*wy⁻¹*wy⁻¹,wy⁻¹,wy*wx⁻¹*wx⁻¹*wy,wx*wy⁻¹*wx⁻¹*wy,wx*wy⁻¹*wx⁻¹*wx⁻¹*wy,wx⁻¹*wy,wy*wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wx*wy⁻¹*wx⁻¹},
      {wx*wy,wx*wy⁻¹*wx⁻¹*wx⁻¹*wy,wy,wx*wy*wy,wx*wy⁻¹*wx⁻¹*wy,wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx*wy⁻¹,wy*wx⁻¹*wy⁻¹*wx*wy⁻¹},
      {wy,wy*wx⁻¹*wy⁻¹,wy⁻¹,wy*wx⁻¹*wy⁻¹*wy⁻¹,wx*wy⁻¹*wx⁻¹*wy,wx⁻¹*wy,wy*wx⁻¹*wy⁻¹*wx*wy⁻¹*wx⁻¹*wy,wy*wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wy⁻¹,wy},
      {wy*wy*wy,wy⁻¹*wx⁻¹*wy,wy*wx⁻¹*wy,wy*wy*wy*wy,wy*wy,wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wx*wy⁻¹,wy*wx⁻¹*wy*wx*wy⁻¹},
      {wy*wx⁻¹*wy*wx*wy⁻¹*wx⁻¹*wy,wy*wx⁻¹*wy*wy*wy,wy*wx⁻¹*wy,wy*wy,wy*wx⁻¹*wy*wy,wx*wy⁻¹*wx⁻¹*wy,wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wx⁻¹*wx⁻¹*wy⁻¹*wx*wx},
      {wx⁻¹*wx⁻¹*wy⁻¹*wx*wy,wy,wx⁻¹*wx⁻¹*wy,wx⁻¹*wx⁻¹*wy⁻¹*wy⁻¹,wx⁻¹*wy,wx⁻¹*wx⁻¹*wy⁻¹*wx*wx*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wx⁻¹*wy⁻¹*wx,wx⁻¹*wy*wx},
      {wx⁻¹*wy*wy,wy,wx⁻¹*wy⁻¹*wy⁻¹,wx⁻¹*wy⁻¹*wx*wy,wx⁻¹*wy⁻¹*wy⁻¹*wy⁻¹,wx⁻¹*wy*wx*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx⁻¹*wx⁻¹*wy⁻¹*wx*wx},
      {wx⁻¹*wx⁻¹*wy⁻¹*wx*wy,wy,wx⁻¹*wx⁻¹*wy,wx⁻¹*wx⁻¹*wy*wy,wx⁻¹*wy,wx⁻¹*wx⁻¹*wy⁻¹*wx*wx*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wy⁻¹*wx,wx⁻¹*wy*wx⁻¹*wy⁻¹*wx*wy⁻¹*wx},
      {wy,wx⁻¹*wy*wx⁻¹*wy⁻¹,wx⁻¹*wy⁻¹,wx⁻¹*wy*wx⁻¹*wy⁻¹*wy⁻¹,wx⁻¹*wy*wx⁻¹*wy⁻¹*wx*wy⁻¹*wx*wy,wx⁻¹*wy,wy⁻¹*wx*wy,wx⁻¹*wy*wx⁻¹*wy},
      by decide +kernel⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨{1,wx⁻¹*wy⁻¹*wx,wx⁻¹*wy*wx},
      {wx⁻¹*wy*wy,wy,wx⁻¹*wy⁻¹*wx*wy,wx⁻¹*wy*wy*wy*wy,wx⁻¹*wy*wx*wy,wx⁻¹*wy*wy*wy},
      by decide +kernel⟩
  · exact .inr ⟨{1,wy⁻¹*wx,wx⁻¹*wy*wx⁻¹*wy*wx*wy⁻¹*wx},
      {wy,wx⁻¹*wy*wx⁻¹*wy*wx*wy⁻¹*wx*wy,wx⁻¹*wy*wy,wx⁻¹*wy*wx⁻¹*wy*wy,wx⁻¹*wy*wx⁻¹*wy*wy*wy,wx⁻¹*wy*wx⁻¹*wy,wy⁻¹*wx*wy},
      by decide +kernel⟩

#print axioms half_x
#print axioms half_y
#print axioms base_x
#print axioms base_y
#print axioms cross_x
#print axioms cross_y

end Kourovka.«20.12»

/-!
## Transferring the padding certificates

In a four-by-three grid the two marked pairs leave at most one
further double. If this double exists, all its lifts are accounted for
by a common point of two half-grids. That point determines the relative
translation of the half-grids even when the ambient group has relations.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {E : Finset Alphabet} {p r : G}
variable {z u : Alphabet} {n k : ℕ} {H : Subgroup G}

theorem CheckedPad.apply (test : CheckedPad z u E n k) (f : Alphabet →* G)
    (h2 : HasUniqueNProd 2 G) (hz : f wx ≠ 1)
    (ca : #A = 4) (hc : C.Nonempty)
    (ea : (alphabetA z u).image f = A) (eb : alphabetB.image f = B)
    (size : n ≤ #(A*B)) (live : ActiveIn (A*B) C (E.image f)) (sub : ∀ w, f w ∈ H) :
    SmallTurns H (f wx) k := by
  rcases test with lt|⟨X,L,test⟩
  · have h := card_image_le (s := alphabetA z u) (f := f)
    rw [ea,ca] at h
    exact (lt.not_ge h).elim
  have hp : (sheet z u).Nonempty :=
    (show (alphabetA z u).Nonempty from ⟨1,mem_insert_self _ _⟩).mul ⟨1,mem_insert_self _ _⟩
  have eq : (sheet z u).image f = A*B := by rw [sheet,image_mul,ea,eb]
  exact test.small f h2 hz hp hc (eq.symm ▸ size) (by rw [eq]; exact live) sub

theorem half_intersection (f : Alphabet →* G) (eb : alphabetB.image f = B)
    (rows : rowSet A B p = {p,p*(f z)⁻¹})
    (cross : ∃ a ∈ rowSet A B p, a ∈ rowSet A B r) (ne : r ≠ p) :
    ∃ s ∈ halfGrid z, s ≠ 1 ∧ p*f s = r := by
  obtain ⟨a,ha,hr⟩ := cross
  obtain ⟨_,b,hb,e⟩ := mem_rowSet.mp hr
  rw [← eb] at hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  obtain ⟨v,hv,rfl⟩ : ∃ v ∈ ({1,z⁻¹} : Finset Alphabet), p*f v = a := by
    rw [rows,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨1,by simp,by simp⟩
    · exact ⟨z⁻¹,by simp,by simp⟩
  have h : p*f (v*w) = r := by rw [map_mul,← mul_assoc,e]
  refine ⟨v*w,mul_mem_mul hv hw,?_,h⟩
  intro g
  rw [g,map_one,mul_one] at h
  exact ne h.symm

theorem marked_rows (d : Marking A B C 1 p)
    (f : Alphabet →* G) (hx : f wx ≠ 1) (hz : f z ≠ 1)
    (ea : (alphabetA z wu).image f = A) (eb : alphabetB.image f = B)
    (eu : f wu = p) (ez : z ∈ alphabetB) :
    rowSet A B 1 = {1,(1 : G)*(f wx)⁻¹} ∧ rowSet A B p = {p,p*(f z)⁻¹} := by
  have e : A = {1,(f wx)⁻¹,p,p*(f z)⁻¹} := by
    rw [← ea]; simp [alphabetA,eu]
  have h : (1 : G) ∈ B := by rw [← eb]; simp [alphabetB]
  have w : f wx ∈ B := by rw [← eb]; exact mem_image_of_mem f (by simp [alphabetB])
  have v : f z ∈ B := by rw [← eb]; exact mem_image_of_mem f ez
  constructor
  · symm
    apply eq_of_subset_of_card_le
    · rw [one_mul]
      apply insert_subset
      · exact mem_rowSet.mpr ⟨by simp [e],1,h,by simp⟩
      · exact singleton_subset_iff.mpr (mem_rowSet.mpr ⟨by simp [e],_,w,inv_mul_cancel _⟩)
    · rw [d.left,one_mul]
      have ne : 1 ≠ (f wx)⁻¹ := fun e => hx (inv_eq_one.mp e.symm)
      simp [ne]
  · symm
    apply eq_of_subset_of_card_le
    · apply insert_subset
      · exact mem_rowSet.mpr ⟨by simp [e],1,h,by simp⟩
      · exact singleton_subset_iff.mpr
          (mem_rowSet.mpr ⟨by simp [e],_,v,inv_mul_cancel_right _ _⟩)
    · have ne : p ≠ p*(f z)⁻¹ := by
        intro eq
        exact hz (inv_eq_one.mp (mul_left_cancel (eq.symm.trans (mul_one p).symm)))
      simp [d.right,ne]

theorem pad_grid (d : Marking A B C 1 p)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (f : Alphabet →* G) (hx : f wx ≠ 1) (hz : f z ≠ 1)
    (ea : (alphabetA z wu).image f = A) (eb : alphabetB.image f = B)
    (eu : f wu = p) (ez : z ∈ alphabetB) (sub : ∀ w, f w ∈ H)
    (base : CheckedPad z wu {1,wu} 10 k)
    (table : ∀ s t, s ∈ halfGrid wx → t ∈ halfGrid z → s ≠ 1 → t ≠ 1 →
      CheckedPad z (s*t⁻¹) {1,s*t⁻¹,s} 9 k) :
    SmallTurns H (f wx) k := by
  by_cases extra : ∃ r, Multiple A B r ∧ r ≠ 1 ∧ r ≠ p
  · obtain ⟨r,mr,r1,rp⟩ := extra
    obtain ⟨size,live⟩ := d.cell_count h2 bad ca cb hc mr r1 rp
    obtain ⟨h,g⟩ := marked_rows d f hx hz ea eb eu ez
    obtain ⟨s,hs,sn,e⟩ := half_intersection f eb h (d.symm.crosses h2 bad ca cb hc mr rp) r1
    obtain ⟨t,ht,tn,a⟩ := half_intersection f eb g (d.crosses h2 bad ca cb hc mr r1) rp
    rw [one_mul] at e
    have hu : f (s*t⁻¹) = p := by rw [map_mul,map_inv,e,← a,mul_inv_cancel_right]
    apply (table _ _ hs ht sn tn).apply f h2 hx ca hc _ eb size _ sub
    · rw [← ea]
      simp [alphabetA,hu,eu]
    · simpa only [image_insert,image_singleton,map_one,hu,e] using live
  · have all : ∀ r, Multiple A B r → r ∈ ({1,p} : Finset G) := by
      intro r hr
      by_contra out
      simp only [mem_insert,mem_singleton,not_or] at out
      exact extra ⟨_,hr,out⟩
    have count := cell_count_bound h2 bad ca cb hc all
    rw [show #({1,p} : Finset G) = 2 by simp [d.ne]] at count
    apply base.apply f h2 hx ca hc ea eb (by omega) _ sub
    rw [image_insert,image_singleton,map_one,eu]
    exact fun v hv _ h u => all _ (multiple_left bad hv h u)

#print axioms CheckedPad.apply
#print axioms half_intersection
#print axioms marked_rows
#print axioms pad_grid

end Kourovka.«20.12»

/-!
## Four or eight conjugates suffice

We work inside any subgroup containing the middle ratios and the
relative translation p⁻¹q of the marked products. The normalization
does not require this subgroup to contain A or B.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {i j k p q t x y u : G}
variable {z : Alphabet} {n l : ℕ} {H : Subgroup G}

omit [DecidableEq G] in
theorem alphabet_lift (hx : x ∈ H) (hy : y ∈ H) (hu : u ∈ H) :
    ∃ f : Alphabet →* G, f wx = x ∧ f wy = y ∧ f wu = u ∧ ∀ w, f w ∈ H := by
  let gen : ℕ → H := fun r => if r = 0 then ⟨x,hx⟩ else if r = 1 then ⟨y,hy⟩ else ⟨u,hu⟩
  let f := H.subtype.comp (FreeGroup.lift gen)
  refine ⟨f,?_,?_,?_,fun w => (FreeGroup.lift gen w).property⟩ <;> simp [f,wx,wy,wu,gen]

theorem SmallTurns.le (h : SmallTurns H x n) (bound : n ≤ l) :
    SmallTurns H x l := by
  obtain ⟨L,c,sub,l⟩ := h
  exact ⟨L,le_trans c bound,sub,l⟩

theorem SmallTurns.inv (h : SmallTurns H x n) : SmallTurns H x⁻¹ n := by
  obtain ⟨L,c,sub,l⟩ := h
  refine ⟨L,c,sub,?_⟩
  intro m hm Y hy
  obtain ⟨a,ha,s,hs,turn⟩ := l m hm Y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  refine ⟨a,ha,_,mem_image_of_mem _ hv,?_⟩
  intro j hj
  have rev : v*x⁻¹^m*v⁻¹ = (v*x^m*v⁻¹)⁻¹ := by simp only [inv_pow,mul_inv_rev,inv_inv,mul_assoc]
  rw [rev] at hj
  have e : -j = 0 := turn (-j) (by simpa only [inv_zpow,zpow_neg] using hj)
  exact neg_eq_zero.mp e

theorem Marking.relative_rows (d : Marking A B C p q) (ca : #A = 4)
    (ep : LettersAt A B p i j) (eq : LettersAt A B q i t) :
    move p⁻¹ i⁻¹ A = {1,(i⁻¹*j)⁻¹,p⁻¹*q,p⁻¹*q*(i⁻¹*t)⁻¹} := by
  obtain ⟨a,_,ap,rows⟩ := ep.rows d.left
  obtain ⟨b,_,bq,rows'⟩ := eq.rows d.right
  have ae : A = {a,a*i*j⁻¹,b,b*i*t⁻¹} := by
    rw [← d.partition ca,rows,rows']
    ext s
    simp only [mem_insert,mem_union,mem_singleton]
    tauto
  simp only [move,ae,image_insert,image_singleton,inv_inv,← ap,← bq]
  congr 1
  · group
  congr 1
  · group
  congr 1
  · group
  congr 1
  group

theorem Marking.apply_table (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ep : LettersAt A B p i j) (eq : LettersAt A B q i t)
    (letters : B = {i,j,k}) (choice : z = wx ∧ t = j ∨ z = wy ∧ t = k)
    (ratios : ∀ s ∈ B, i⁻¹*s ∈ H) (shift : p⁻¹*q ∈ H)
    (base : CheckedPad z wu {1,wu} 10 n)
    (table : ∀ s t, s ∈ halfGrid wx → t ∈ halfGrid z → s ≠ 1 → t ≠ 1 →
      CheckedPad z (s*t⁻¹) {1,s*t⁻¹,s} 9 n) :
    SmallTurns H (i⁻¹*j) n := by
  obtain ⟨f,fx,fy,fu,sub⟩ := alphabet_lift (ratios j ep.second) (ratios k (by simp [letters])) shift
  have fz : f z = i⁻¹*t := by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have ez : z ∈ alphabetB := by
    rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [alphabetB]
  have hx : f wx ≠ 1 := by rw [fx]; exact fun e => ep.ne (inv_mul_eq_one.mp e)
  have hz : f z ≠ 1 := by rw [fz]; exact fun e => eq.ne (inv_mul_eq_one.mp e)
  have ea : (alphabetA z wu).image f = move p⁻¹ i⁻¹ A := by
    rw [d.relative_rows ca ep eq]
    simp only [alphabetA,image_insert,image_singleton,map_one,map_inv,map_mul,fx,fz,fu]
  have eb : alphabetB.image f = move i⁻¹ 1 B := by simp [alphabetB,move,letters,fx,fy]
  have D := d.move_to p⁻¹ i⁻¹ 1 1
  simp only [inv_one,mul_one,inv_mul_cancel] at D
  rw [← fx]
  exact pad_grid D h2 (move_bad bad _ _ _ _) (by rw [move_card,ca]) (by rw [move_card,cb])
    (hc.image _) f hx hz ea eb fu ez sub base table

theorem Marking.four_turns (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j)
    (qi : Uses A B q i) (qj : Uses A B q j)
    (ratios : ∀ s ∈ B, i⁻¹*s ∈ H) (shift : p⁻¹*q ∈ H) :
    SmallTurns H (i⁻¹*j) 4 := by
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb pi.1 pj.1 ij
  exact d.apply_table h2 bad ca cb hc ⟨ij,pi.1,pj.1,pi.2,pj.2⟩ ⟨ij,qi.1,qj.1,qi.2,qj.2⟩
    (name_three cb pi.1 pj.1 hk ij ki.symm kj.symm) (.inl ⟨rfl,rfl⟩) ratios shift base_x cross_x

theorem Marking.eight_turns (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j)
    (ratios : ∀ s ∈ B, i⁻¹*s ∈ H) (shift : p⁻¹*q ∈ H) :
    SmallTurns H (i⁻¹*j) 8 := by
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb pi.1 pj.1 ij
  obtain ⟨t,om⟩ := omitted_of_double cb d.right
  have letters := name_three cb pi.1 pj.1 hk ij ki.symm kj.symm
  have ht := om.1
  rw [letters,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · have ratios' : ∀ s ∈ B, j⁻¹*s ∈ H := by
      intro s hs
      simpa [mul_assoc] using H.mul_mem (H.inv_mem (ratios _ pj.1)) (ratios _ hs)
    have g := d.apply_table h2 bad ca cb hc ⟨ij.symm,pj.1,pi.1,pj.2,pi.2⟩
      (om.names pj.1 hk kj.symm ij.symm ki) (name_three cb pj.1 pi.1 hk ij.symm kj.symm ki.symm)
      (.inr ⟨rfl,rfl⟩) ratios' shift base_y cross_y
    simpa only [mul_inv_rev,inv_inv] using g.inv
  · exact d.apply_table h2 bad ca cb hc ⟨ij,pi.1,pj.1,pi.2,pj.2⟩
      (om.names pi.1 hk ki.symm ij kj) letters (.inr ⟨rfl,rfl⟩) ratios shift base_y cross_y
  · have e := om.names pi.1 pj.1 ij ki.symm kj.symm
    exact (d.four_turns h2 bad ca cb hc pi pj ij ⟨e.first,e.left⟩ ⟨e.second,e.right⟩
      ratios shift).le (by decide)

#print axioms alphabet_lift
#print axioms SmallTurns.le
#print axioms SmallTurns.inv
#print axioms Marking.relative_rows
#print axioms Marking.apply_table
#print axioms Marking.four_turns
#print axioms Marking.eight_turns

end Kourovka.«20.12»

/-!
## Any number of boundary labels

Under forward stability and the predecessor condition, either the
backward fibers grow strictly or some shift has a short inverse.
In the second case all surviving points have a long forward orbit.
The bound uses the number of possible boundary labels alone.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {S P C F A B : Finset G} {a x z p c : G} {k d n : ℕ}

def StableBoundary (S P C : Finset G) (z : G) : Prop :=
  ∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c → ∀ x ∈ S, x*p ∈ P

def HasPredecessors (S P C : Finset G) (z : G) : Prop :=
  ∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c → ∃ x ∈ S, x ≠ 1 ∧ x⁻¹*p ∈ P

def EdgeSupport (F P C : Finset G) (z : G) : Prop :=
  ∀ p ∈ P, ∀ c ∈ C, EdgePair z P C p c → p ∈ F

theorem pad_subset (h1 : (1 : G) ∈ S) (P : Finset G) (le : n ≤ k) :
    S^n * P ⊆ S^k * P := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,pow_add,mul_assoc]
  exact fun g hg => mem_mul.mpr ⟨1,keep_one h1 j,g,hg,one_mul _⟩

theorem edge_inverse (h1 : (1 : G) ∈ S) (stable : StableBoundary S P C z)
    (back : HasPredecessors S P C z) (supp : EdgeSupport F P C z)
    (hk : #F ≤ k) (hp : p ∈ S^k * P) (hc : c ∈ C) (u : EdgePair z (S^k*P) C p c) :
    ∃ x ∈ S, x ≠ 1 ∧ ∃ d : ℕ, d < #F ∧ x⁻¹ ∈ S^d := by
  by_contra! none
  have grow : ∀ j : ℕ, j ≤ #F → ∀ v ∈ S^j * P, EdgePair z (S^j * P) C v c →
      j < #(reach S P j v) := by
    intro j
    induction j with
    | zero =>
      intro _ v hv e
      have h := (edge_stays h1 stable _ hv hc e).1
      exact card_pos.mpr ⟨v,mem_reach.mpr ⟨h,1,keep_one h1 _,one_mul _⟩⟩
    | succ j ih =>
      intro le v hv e
      obtain ⟨vp,ev⟩ := edge_stays h1 stable _ hv hc e
      obtain ⟨s,hs,ne,w⟩ := back v vp _ hc ev
      have hw : s⁻¹*v ∈ S^j * P := mem_mul.mpr ⟨1,keep_one h1 j,_,w,one_mul _⟩
      rw [pow_succ',mul_assoc] at e
      have ew : EdgePair z (S^j * P) C (s⁻¹*v) c :=
        EdgePair.drop hs (by rwa [mul_inv_cancel_left])
      have sub : reach S P j (s⁻¹*v) ⊂ reach S P (j+1) v := by
        refine ⟨reach_down hs,?_⟩
        intro rev
        have hm : v ∈ reach S P (j+1) v := mem_reach.mpr ⟨vp,1,keep_one h1 _,one_mul _⟩
        obtain ⟨_,y,hy,eq⟩ := mem_reach.mp (rev hm)
        exact none s hs ne j le ((mul_right_cancel eq : y = s⁻¹) ▸ hy)
      have h := ih (by omega) _ hw ew
      have lt := card_lt_card sub
      omega
  have vp := (edge_stays h1 stable k hp hc u).1
  have v : p ∈ S^(#F)*P := mem_mul.mpr ⟨1,keep_one h1 _,_,vp,one_mul _⟩
  have e := u.restrict (pad_subset h1 P hk)
  have sub : reach S P (#F) p ⊆ F := by
    intro w hw
    obtain ⟨wp,t,ht,eq⟩ := mem_reach.mp hw
    exact supp w wp c hc (EdgePair.drop ht (by rw [eq]; exact e))
  exact (grow _ le_rfl p v e).not_ge (card_le_card sub)

theorem edge_orbit (h1 : (1 : G) ∈ S) (stable : StableBoundary S P C z)
    (supp : EdgeSupport F P C z) (hx : x ∈ S) (inv : x⁻¹ ∈ S^d)
    (hk : n*d ≤ k) (hp : p ∈ S^k*P) (hc : c ∈ C) (u : EdgePair z (S^k*P) C p c) :
    x^n*p ∈ F := by
  induction n generalizing k p with
  | zero =>
    obtain ⟨vp,ev⟩ := edge_stays h1 stable k hp hc u
    rw [pow_zero,one_mul]
    exact supp _ vp _ hc ev
  | succ n ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ k by omega)
    obtain ⟨vp,ev⟩ := edge_stays h1 stable _ hp hc u
    have t := stable _ vp _ hc ev x hx
    have out : x*p ∈ S^j * P := mem_mul.mpr ⟨1,keep_one h1 j,_,t,one_mul _⟩
    rw [pow_add,mul_assoc] at u
    have e : EdgePair z (S^j * P) C (x*p) c :=
      EdgePair.drop inv (by rw [inv_mul_cancel_left];exact u)
    rw [pow_succ,mul_assoc]
    exact ih (by omega) out e

theorem inside_after_pads (h2 : HasUniqueNProd 2 G) (h1 : (1 : G) ∈ S)
    (stable : StableBoundary S P C z) (back : HasPredecessors S P C z)
    (supp : EdgeSupport F P C z) (bound : max (#F) (#F*(#F-1)) ≤ k) :
    Inside (S^k * P) C z := by
  intro p hp c hc u
  by_contra e
  have ep : EdgePair z (S^k*P) C p c := ⟨u,e⟩
  obtain ⟨x,hx,ne,d,hd,inv⟩ := edge_inverse h1 stable back supp (le_trans (le_max_left _ _) bound)
    hp hc ep
  have ht : #(range (#F + 1)) ≤ #F := by
    apply card_le_card_of_injOn (fun i => x^i*p)
    · intro i hi
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      have size := Nat.mul_le_mul le (show d ≤ #F - 1 by omega)
      exact edge_orbit h1 stable supp hx inv (le_trans size (le_trans (le_max_right _ _) bound))
        hp hc ep
    · intro i _ j _ h
      exact powers_equal h2 ne (mul_right_cancel h)
  rw [card_range] at ht
  omega

#print axioms pad_subset
#print axioms edge_inverse
#print axioms edge_orbit
#print axioms inside_after_pads

theorem row_pads (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ha : a ∈ A)
    (via : ∀ v ∈ A*B, ∀ c ∈ C, EdgePair z (A*B) C v c → a ∈ rowSet A B v)
    (supp : EdgeSupport F (A*B) C z) (bound : max (#F) (#F*(#F-1)) ≤ k) :
    Inside ((rowShifts A a)^k*(A*B)) C z := by
  refine inside_after_pads h2 (id_shift ha) ?_ ?_ supp bound
  · intro v hv c hc u t ht
    obtain ⟨_,b,hb,rfl⟩ := mem_rowSet.mp (via _ hv _ hc u)
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    rw [mul_assoc,inv_mul_cancel_left]
    exact mul_mem_mul hw hb
  · intro v hv c hc u
    obtain ⟨_,b,hb,rfl⟩ := mem_rowSet.mp (via _ hv _ hc u)
    obtain ⟨w,hw,j,hj,aw,e⟩ := (multiple_left bad hv hc u.1).other
    refine ⟨w*a⁻¹,mem_image.mpr ⟨w,hw,rfl⟩,fun eq => aw (mul_inv_eq_one.mp eq).symm,?_⟩
    rw [← e,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
    exact mul_mem_mul ha hj

theorem row_pads_letters (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : a ∈ A) {i j : G}
    (all : ∀ p, Active A B C p → a ∉ rowSet A B p → Uses A B p i ∧ Uses A B p j) :
    Inside ((rowShifts A a)^(#B * #B)*(A*B)) C (i⁻¹*j) := by
  have via : ∀ p ∈ A*B, ∀ c ∈ C, EdgePair (i⁻¹*j) (A*B) C p c → a ∈ rowSet A B p := by
    intro p hp c hc u
    by_contra no
    obtain ⟨l,r⟩ := all _ ⟨hp,_,hc,u.1⟩ no
    exact u.2 (l.interior r)
  let F := B.image (a*·)
  have supp : EdgeSupport F (A*B) C (i⁻¹*j) := by
    intro p hp c hc u
    obtain ⟨_,b,hb,e⟩ := mem_rowSet.mp (via _ hp _ hc u)
    exact mem_image.mpr ⟨b,hb,e⟩
  have le : #F ≤ #B := card_image_le
  exact row_pads h2 bad ha via supp (max_le (by nlinarith) (Nat.mul_le_mul le (by omega)))

#print axioms row_pads
#print axioms row_pads_letters

end Kourovka.«20.12»

/-!
## One short list for all amenable point stabilizers

The powers in the various conjugates can be chosen independently.
This yields an explicit infinite orbit in every coset action with
amenable stabilizer. The subgroup need not be normal.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {L X P C : Finset G} {z : G} {N H : Subgroup G} {k m : ℕ}

omit [DecidableEq G] in
theorem common_period (h : ∀ w ∈ L, ∃ d : ℕ, 0 < d ∧ w*z^d*w⁻¹ ∈ N) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ w ∈ L, w*z^m*w⁻¹ ∈ N := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨2,le_rfl,by simp⟩
  | @insert w L _ ih =>
    obtain ⟨m,hm,e⟩ := ih (fun u hu => h _ (mem_insert_of_mem hu))
    obtain ⟨n,hn,f⟩ := h w (mem_insert_self _ _)
    refine ⟨m*n,le_trans hm (Nat.le_mul_of_pos_right _ hn),?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | left
    · rw [Nat.mul_comm]
      simpa only [conj_pow,pow_mul] using N.pow_mem f m
    · simpa only [conj_pow,pow_mul] using N.pow_mem (e _ left) n

theorem conjugates_out (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hm : 0 < m) :
    (1 : G) ∉ L.image (fun v => v*z^m*v⁻¹) := by
  intro h
  obtain ⟨v,_,eq⟩ := mem_image.mp h
  exact positive_power_ne h2 hz hm (mul_left_cancel ((mul_inv_eq_one.mp eq).trans (mul_one _).symm))

theorem TurnList.no_periods (l : TurnList L z) (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (h : ∀ w ∈ L, ∃ d : ℕ, 0 < d ∧ w*z^d*w⁻¹ ∈ N) : ¬ LeftFoelner N := by
  obtain ⟨m,hm,all⟩ := common_period h
  apply (l m hm).nonamenable h2 (conjugates_out h2 hz (by omega))
  intro t ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  exact all _ hv

theorem TurnList.ray (l : TurnList L z) (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (amen : LeftFoelner N) :
    ∃ w ∈ L, (∀ d : ℕ, 0 < d → w*z^d*w⁻¹ ∉ N) ∧
      ∀ V : Finset G, ∃ k : ℕ, k ≤ #V ∧ ¬ covered N V (w*z^k) := by
  have h : ¬ ∀ w ∈ L, ∃ d : ℕ, 0 < d ∧ w*z^d*w⁻¹ ∈ N :=
    fun all => l.no_periods h2 hz all amen
  push Not at h
  obtain ⟨w,hw,esc⟩ := h
  exact ⟨w,hw,esc,ray_escapes esc⟩

theorem SmallTurns.rays (h : SmallTurns H z k)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) :
    ∃ L : Finset G, #L ≤ k ∧ (∀ w ∈ L, w ∈ H) ∧
      ∀ N : Subgroup G, LeftFoelner N → ∃ w ∈ L,
        ∀ V : Finset G, ∃ j : ℕ, j ≤ #V ∧ ¬ covered N V (w*z^j) := by
  obtain ⟨L,size,sub,t⟩ := h
  refine ⟨L,size,sub,?_⟩
  intro M hm
  obtain ⟨w,hw,_,ray⟩ := t.ray h2 hz hm
  exact ⟨w,hw,ray⟩

theorem SmallTurns.expands (h : SmallTurns H z k)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hm : 2 ≤ m) :
    ∃ S : Finset G, #S ≤ k ∧ (∀ s ∈ S, ∃ w ∈ H, w*z^m*w⁻¹ = s) ∧
      ∀ Y : Finset G, Y.Nonempty → (k+1)*#Y ≤ k * #(Y*insert 1 S) := by
  obtain ⟨L,size,sub,t⟩ := h
  let S := L.image (fun v => v*z^m*v⁻¹)
  have le : #S ≤ k := le_trans card_image_le size
  refine ⟨S,le,?_,?_⟩
  · intro s hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨v,sub v hv,rfl⟩
  · intro Y hy
    have iso : Isolates S := t _ hm
    have lo := iso.strong h2 (conjugates_out h2 hz (by omega)) hy
    have inc : #Y ≤ #(Y*insert 1 S) := card_le_card (fun y hh => mem_mul.mpr
      ⟨y,hh,1,mem_insert_self _ _,mul_one _⟩)
    have a := Nat.mul_le_mul_left (k-#S) inc
    rw [Nat.sub_mul,Nat.sub_mul] at a
    rw [Nat.add_mul,Nat.one_mul] at lo ⊢
    have b := Nat.mul_le_mul_right #Y le
    have c := Nat.mul_le_mul_right #(Y*insert 1 S) le
    omega

theorem Inside.short_list (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty) (hc : C.Nonempty) :
    ∃ L ⊆ P, TurnList L z := by
  classical
  refine ⟨P.filter fun p => ¬ Along P z p,filter_subset _ _,?_⟩
  intro m hm
  exact hit.isolates h2 hz hp hc hm

#print axioms common_period
#print axioms conjugates_out
#print axioms TurnList.no_periods
#print axioms TurnList.ray
#print axioms SmallTurns.rays
#print axioms SmallTurns.expands
#print axioms Inside.short_list

end Kourovka.«20.12»
