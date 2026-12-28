/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_stops
public import horn_partners

/-!
# Kourovka 20.12. The sixty products in the two parallel cases
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {a b c h p x y u v w : G} {Z : WordBook} {M V : ℕ → ℕ}
variable {i j k l n m r s t : ℕ} {z : Bool}

def colV : Alphabet := FreeGroup.of 3
def colW : Alphabet := FreeGroup.of 4
def choiceWord (z : Bool) : Alphabet := bif z then wx else 1
def levelWord (i : ℕ) : Alphabet := if i=0 then 1 else wu
def offsetWord (i : ℕ) : Alphabet := if i=0 then 1 else wx⁻¹
def rowLetter (i : ℕ) : Alphabet := levelWord (i/2) * offsetWord (i%2)
def middleLetter (i : ℕ) : Alphabet := if i=0 then 1 else if i=1 then wx else wy
def lastLetter (z : Bool) (i : ℕ) : Alphabet :=
  if i=0 then 1 else if i=1 then wy⁻¹*1 else if i=2 then colV else
  if i=3 then wy⁻¹*choiceWord z*colV else colW

def slotWord (z : Bool) (i : ℕ) : Alphabet :=
  rowLetter (i/15) * middleLetter (i/5%3) * lastLetter z (i%5)

def rowLabels (f : Alphabet →* G) : Finset G := {1,(f wx)⁻¹,f wu,f wu*(f wx)⁻¹}
def midLabels (f : Alphabet →* G) : Finset G := {1,f wx,f wy}
def lastLabels (f : Alphabet →* G) (z : Bool) : Finset G :=
  {1,(f wy)⁻¹*1,f colV,(f wy)⁻¹*f (choiceWord z)*f colV,f colW}

structure ParallelGrid (f : Alphabet →* G) (z : Bool) : Prop where
  up : HasUniqueNProd 2 G
  grid : MarkedWords (f wx) (f wy) (f wx) 1 (f (choiceWord z)) (f wu) (f colV) (f colW)
  beyond : Beyond (f wx) (f wy)

theorem ParallelGrid.data (d : ParallelGrid f z) : ParallelData f (lastLabels f z) :=
  ⟨⟨d.up,d.grid.bad,d.grid.middle,by simp [lastLabels]⟩,d.grid.cols.le,d.beyond⟩

theorem levelWord_mem (f : Alphabet →* G) (i : ℕ) : f (levelWord i) ∈ ({1,f wu} : Finset G) := by
  unfold levelWord
  split <;> simp

theorem offsetWord_mem (f : Alphabet →* G) (i : ℕ) : f (offsetWord i) ∈ ({1,(f wx)⁻¹} : Finset G) := by
  unfold offsetWord
  split <;> simp

theorem rowLetter_mem (f : Alphabet →* G) (i : ℕ) : f (rowLetter i) ∈ rowLabels f := by
  rw [rowLetter,map_mul]
  exact full_row (levelWord_mem f _) (offsetWord_mem f _)

theorem middleLetter_mem (f : Alphabet →* G) (i : ℕ) : f (middleLetter i) ∈ midLabels f := by
  unfold middleLetter
  split_ifs <;> simp [midLabels]

theorem lastLetter_mem (f : Alphabet →* G) (z : Bool) (i : ℕ) :
    f (lastLetter z i) ∈ lastLabels f z := by
  unfold lastLetter
  split_ifs <;> simp [lastLabels]

theorem rowLetter_surj (h : a ∈ rowLabels f) : ∃ i : ℕ, i < 4 ∧ f (rowLetter i) = a := by
  simp only [rowLabels,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,by simp [rowLetter,levelWord,offsetWord]⟩
  · exact ⟨1,by decide,by simp [rowLetter,levelWord,offsetWord]⟩
  · exact ⟨2,by decide,by simp [rowLetter,levelWord,offsetWord]⟩
  exact ⟨3,by decide,by simp [rowLetter,levelWord,offsetWord]⟩

theorem middleLetter_surj (h : b ∈ midLabels f) : ∃ i : ℕ, i < 3 ∧ f (middleLetter i) = b := by
  simp only [midLabels,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by decide,by simp [middleLetter]⟩
  · exact ⟨1,by decide,rfl⟩
  exact ⟨2,by decide,rfl⟩

theorem lastLetter_surj (h : c ∈ lastLabels f z) : ∃ i : ℕ, i < 5 ∧ f (lastLetter z i) = c := by
  simp only [lastLabels,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,by simp [lastLetter]⟩
  · exact ⟨1,by decide,by simp [lastLetter]⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,by simp [lastLetter]⟩
  exact ⟨4,by decide,rfl⟩

theorem ParallelGrid.col_inj (d : ParallelGrid f z) (hi : i < 5) (hj : j < 5)
    (e : f (lastLetter z i) = f (lastLetter z j)) : i = j := by
  have img : (range 5).image (fun n => f (lastLetter z n)) = lastLabels f z := by
    ext v
    rw [mem_image]
    constructor
    · rintro ⟨n,_,rfl⟩
      exact lastLetter_mem _ _ _
    intro h
    obtain ⟨n,hn,rfl⟩ := lastLetter_surj h
    exact ⟨n,mem_range.mpr hn,rfl⟩
  have card : #((range 5).image (fun n => f (lastLetter z n))) = #(range 5) := by
    rw [img,card_range]
    exact d.grid.cols
  exact card_image_iff.mp card (mem_range.mpr hi) (mem_range.mpr hj) e

theorem slot_surj (ha : a ∈ rowLabels f) (hb : b ∈ midLabels f) (hc : c ∈ lastLabels f z) :
    ∃ i : ℕ, i < 60 ∧ f (rowLetter (i/15)) = a ∧
      f (middleLetter (i/5%3)) = b ∧ f (lastLetter z (i%5)) = c := by
  obtain ⟨r,hr,rfl⟩ := rowLetter_surj ha
  obtain ⟨s,hs,rfl⟩ := middleLetter_surj hb
  obtain ⟨t,ht,rfl⟩ := lastLetter_surj hc
  let n := 15*r+5*s+t
  refine ⟨n,by omega,?_⟩
  rw [show n/15 = r by omega,show n/5%3 = s by omega,show n%5 = t by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem ParallelGrid.mate (d : ParallelGrid f z) (i : ℕ) :
    ∃ j : ℕ, j < 60 ∧ j ≠ i ∧ f (slotWord z j) = f (slotWord z i) := by
  by_contra! one
  apply d.grid.bad
  refine ⟨_,rowLetter_mem f (i/15),_,middleLetter_mem f (i/5%3),_,
    lastLetter_mem f z (i%5),?_⟩
  intro a ha b hb c hc e
  obtain ⟨j,hj,rfl,rfl,rfl⟩ := slot_surj (z := z) (f := f) ha hb hc
  have eq : j = i := by
    by_contra n
    apply one j hj n
    rw [slotWord,slotWord,map_mul,map_mul,map_mul,map_mul]
    exact e
  subst j
  exact ⟨rfl,rfl,rfl⟩

#print axioms ParallelGrid.data
#print axioms levelWord_mem
#print axioms offsetWord_mem
#print axioms rowLetter_mem
#print axioms middleLetter_mem
#print axioms lastLetter_mem
#print axioms rowLetter_surj
#print axioms middleLetter_surj
#print axioms lastLetter_surj
#print axioms ParallelGrid.col_inj
#print axioms slot_surj
#print axioms ParallelGrid.mate

end Kourovka.«20.12»
