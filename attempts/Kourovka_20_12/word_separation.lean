/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import action_cycles

@[expose] public section

/-!
## Short relations excluded by a commensurator
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D : Type*} [Group D] {a b : D} {m n : ℕ}

/-- No nonzero powers of a are transported one to the other by b. -/
def Beyond (a b : D) : Prop := b ∉ powerGroup a

theorem Beyond.flip (h : Beyond a b) : Beyond a b⁻¹ := by
  intro k
  apply h
  simpa using (powerGroup a).inv_mem k

theorem Beyond.shear (h : Beyond a b) : Beyond a (a⁻¹*b) := by
  intro k
  apply h
  simpa using (powerGroup a).mul_mem (powerGroup_self a) k

theorem Beyond.ne_one (h : Beyond a b) : b ≠ 1 := by
  intro e
  apply h
  rw [e]
  exact (powerGroup a).one_mem

theorem Beyond.comm (h : Beyond a b) (hm : 0 < m) :
    ¬ Commute (a^m) b :=
  fun e => h (PowerRatio.mem (.inl e) hm hm)

theorem Beyond.infinite (h : Beyond a b) (hm : 0 < m) : a^m ≠ 1 :=
  fun e => h.comm hm (by rw [e]; exact Commute.one_left _)

theorem Beyond.plus (h : Beyond a b) (hm : 0 < m) (n : ℕ) :
    a^m * b^n ≠ 1 := by
  intro e
  apply h.comm hm
  rw [eq_inv_of_mul_eq_one_left e]
  exact ((Commute.refl b).pow_left n).inv_left

theorem Beyond.minus (h : Beyond a b) (hm : 0 < m) (n : ℕ) :
    a^m * (b^n)⁻¹ ≠ 1 := by
  intro e
  apply h.comm hm
  rw [mul_inv_eq_one.mp e]
  exact (Commute.refl b).pow_left n

theorem Beyond.straight (h : Beyond a b) (hm : 0 < m) (hn : 0 < n) :
    a^m*b*(a^n)⁻¹*b⁻¹ ≠ 1 := by
  intro e
  apply h
  exact PowerRatio.mem (.inl (by
    have g := mul_inv_eq_one.mp e
    calc
      a^m*b = a^m*b*(a^n)⁻¹*a^n := by simp
      _ = _ := by rw [g])) hm hn

theorem Beyond.reverse (h : Beyond a b) (hm : 0 < m) (hn : 0 < n) :
    a^m*b*a^n*b⁻¹ ≠ 1 := by
  intro e
  apply h
  exact PowerRatio.mem (.inr (by
    have g := mul_inv_eq_one.mp e
    calc
      a^m*b = a^m*b*a^n*(a^n)⁻¹ := by simp
      _ = _ := by rw [g])) hm hn

theorem Beyond.square (h : Beyond a b) (hm : 0 < m) (e : b^2 = a^m) : False := by
  apply h.comm hm
  rw [← e]
  exact (Commute.refl _).pow_left _

theorem Beyond.pre (h : Beyond a b) (n : ℕ) : Beyond a (a^n*b) := by
  intro k
  apply h
  have mem : a^n ∈ powerGroup a := (powerGroup a).pow_mem (powerGroup_self a) _
  simpa using (powerGroup a).mul_mem ((powerGroup a).inv_mem mem) k

theorem Beyond.twice (h : Beyond a b) (hm : 0 < m) (n : ℕ) :
    a^m*b*(a^n)⁻¹*b ≠ 1 := by
  intro e
  have g : (b⁻¹*a^n)^2 = a^(m+n) := by
    have f : b⁻¹*a^n*b⁻¹ = a^m := by
      have s := eq_inv_of_mul_eq_one_right (show a^m*(b*(a^n)⁻¹*b) = 1 by
        simpa only [mul_assoc] using e)
      simpa [mul_assoc] using congrArg Inv.inv s
    rw [pow_two,← mul_assoc,f,pow_add]
  have k : Beyond a (b⁻¹*a^n) := by
    intro k
    apply h.flip
    simpa only [mul_inv_cancel_right] using (powerGroup a).mul_mem k
      ((powerGroup a).inv_mem ((powerGroup a).pow_mem (powerGroup_self a) n))
  exact k.square (by omega) g

theorem Beyond.different (h : Beyond a b) (hm : 0 < m) (n : ℕ) :
    a^(m+n)*b*a^n*b ≠ 1 := by
  intro e
  apply (h.pre n).flip.square hm
  rw [pow_add] at e
  have s : a^m*(a^n*b)^2 = 1 := by simpa only [pow_two,mul_assoc] using e
  rw [inv_pow,← eq_inv_of_mul_eq_one_left s]

#print axioms Beyond.flip
#print axioms Beyond.shear
#print axioms Beyond.ne_one
#print axioms Beyond.comm
#print axioms Beyond.infinite
#print axioms Beyond.plus
#print axioms Beyond.minus
#print axioms Beyond.straight
#print axioms Beyond.reverse
#print axioms Beyond.square
#print axioms Beyond.pre
#print axioms Beyond.twice
#print axioms Beyond.different

end Kourovka.«20.12»

/-!
## A list of forbidden short relators

The three lists use the same elementary relations in three bases.
Their members need only avoid the identity under the chosen map.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D : Type*} [Group D]

def Avoids (f : Alphabet →* D) (l : List Alphabet) : Prop :=
  ∀ w ∈ l, f w ≠ 1

theorem Avoids.join {f : Alphabet →* D} {l r : List Alphabet}
    (h : Avoids f l) (k : Avoids f r) : Avoids f (l ++ r) := by
  intro w hw
  rcases List.mem_append.mp hw with t|t
  · exact h _ t
  · exact k _ t

def firstList : List Alphabet :=
  [wx^1,
   wx^2,
   wx^3,
   wx^4,
   wy,
   wx^1 * wy^1,
   wx^2 * wy^1,
   wx^3 * wy^1,
   wx^1 * wy^2,
   wx^2 * wy^2,
   wx^1 * wy^3,
   wx^1 * (wy^1)⁻¹,
   wx^2 * (wy^1)⁻¹,
   wx^3 * (wy^1)⁻¹,
   wx^4 * (wy^1)⁻¹,
   wx^1 * (wy^2)⁻¹,
   wx^2 * (wy^2)⁻¹,
   wx^3 * (wy^2)⁻¹,
   wx^1 * (wy^3)⁻¹,
   wx^2 * (wy^3)⁻¹,
   wx^1 * (wx⁻¹*wy)^3,
   wx^2 * wy * (wx^1)⁻¹ * wy⁻¹,
   wx^2 * wy * wx^1 * wy⁻¹,
   wx^2 * wy * (wx^1)⁻¹ * wy,
   wx^2 * wy⁻¹ * (wx^1)⁻¹ * (wy⁻¹)⁻¹,
   wx^2 * wy⁻¹ * wx^1 * (wy⁻¹)⁻¹,
   wx^2 * wy⁻¹ * (wx^1)⁻¹ * wy⁻¹,
   wx^(1+1) * wy⁻¹ * wx^1 * wy⁻¹,
   wx^1 * wy * (wx^1)⁻¹ * wy⁻¹,
   wx^1 * wy * wx^1 * wy⁻¹,
   wx^1 * wy * (wx^1)⁻¹ * wy]

theorem firstList_ok (f : Alphabet →* D) (h : Beyond (f wx) (f wy)) :
    Avoids f firstList := by
  simp only [Avoids,firstList,List.forall_mem_cons,
    map_mul,map_inv,map_pow]
  exact ⟨h.infinite (by decide),
    h.infinite (by decide),
    h.infinite (by decide),
    h.infinite (by decide),
    h.ne_one,
    h.plus (by decide) 1,
    h.plus (by decide) 1,
    h.plus (by decide) 1,
    h.plus (by decide) 2,
    h.plus (by decide) 2,
    h.plus (by decide) 3,
    h.minus (by decide) 1,
    h.minus (by decide) 1,
    h.minus (by decide) 1,
    h.minus (by decide) 1,
    h.minus (by decide) 2,
    h.minus (by decide) 2,
    h.minus (by decide) 2,
    h.minus (by decide) 3,
    h.minus (by decide) 3,
    h.shear.plus (by decide) 3,
    h.straight (by decide) (by decide),
    h.reverse (by decide) (by decide),
    h.twice (by decide) 1,
    h.flip.straight (by decide) (by decide),
    h.flip.reverse (by decide) (by decide),
    h.flip.twice (by decide) 1,
    h.flip.different (by decide) 1,
    h.straight (by decide) (by decide),
    h.reverse (by decide) (by decide),
    h.twice (by decide) 1,by simp⟩

def secondList : List Alphabet :=
  [wy^2,
   wy^3,
   wy^2 * wx * (wy^1)⁻¹ * wx⁻¹,
   wy^2 * wx * wy^1 * wx⁻¹,
   wy^2 * wx * (wy^1)⁻¹ * wx]

theorem secondList_ok (f : Alphabet →* D) (h : Beyond (f wy) (f wx)) :
    Avoids f secondList := by
  simp only [Avoids,secondList,List.forall_mem_cons,
    map_mul,map_inv,map_pow]
  exact ⟨h.infinite (by decide),
    h.infinite (by decide),
    h.straight (by decide) (by decide),
    h.reverse (by decide) (by decide),
    h.twice (by decide) 1,by simp⟩

def diagonalList : List Alphabet :=
  [(wx⁻¹*wy)^2 * wy * ((wx⁻¹*wy)^1)⁻¹ * wy⁻¹,
   (wx⁻¹*wy)^2 * wy * (wx⁻¹*wy)^1 * wy⁻¹]

theorem diagonalList_ok (f : Alphabet →* D) (h : Beyond (f (wx⁻¹*wy)) (f wy)) :
    Avoids f diagonalList := by
  simp only [Avoids,diagonalList,List.forall_mem_cons,
    map_mul,map_inv,map_pow] at *
  exact ⟨h.straight (by decide) (by decide),
    h.reverse (by decide) (by decide),by simp⟩

#print axioms Avoids.join
#print axioms firstList_ok
#print axioms secondList_ok
#print axioms diagonalList_ok

end Kourovka.«20.12»

/-!
## Checking all pairs of prefix labels

The test rotates a reduced word by a prefix and compares the result
or its inverse to a list. Only positive matches are used.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D : Type*} [Group D] [DecidableEq D] {f : Alphabet →* D}
variable {z u w a b : Alphabet} {l : List Alphabet}

def shortList (u : Alphabet) : List Alphabet :=
  [u^2,(wx⁻¹*wy)^2,(wx⁻¹*wy)^2*wy⁻¹*((wx⁻¹*wy)^1)⁻¹*wy⁻¹] ++
    firstList ++ secondList ++ diagonalList

def testShift (w : Alphabet) (i : ℕ) : Alphabet :=
  let t := FreeGroup.mk (w.toWord.take i)
  t⁻¹*w*t

def HitsList (w : Alphabet) (l : List Alphabet) : Prop :=
  ∃ i ∈ List.range (w.toWord.length + 1), testShift w i ∈ l ∨ (testShift w i)⁻¹ ∈ l

instance (w : Alphabet) (l : List Alphabet) : Decidable (HitsList w l) := by
  unfold HitsList
  infer_instance

omit [DecidableEq D] in
theorem HitsList.forbids (h : HitsList w l) (ok : Avoids f l) : f w ≠ 1 := by
  intro e
  obtain ⟨i,_,g⟩ := h
  rcases g with g|g <;> apply ok _ g <;> simp only [testShift,map_mul,map_inv,e,mul_one,inv_mul_cancel,inv_one]

def enumeration (z u : Alphabet) : List Alphabet :=
  [1,wx,wy,wx⁻¹,wx⁻¹*wy,u,u*wx,u*wy,u*z⁻¹,u*z⁻¹*(if z = wx then wy else wx)].dedup

def Protected (z u : Alphabet) : Prop :=
  #(alphabetA z u) < 4 ∨
  ((enumeration z u).toFinset = sheet z u ∧ #(sheet z u) = 9 ∧
    (enumeration z u).Pairwise (fun a b => HitsList (a⁻¹*b) (shortList u)))

instance (z u : Alphabet) : Decidable (Protected z u) := by
  unfold Protected
  infer_instance

omit [DecidableEq D] in
theorem separates_list {R : List Alphabet} (ok : Avoids f R)
    (h : l.Pairwise fun s t => HitsList (s⁻¹*t) R)
    (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons v l ih =>
    obtain ⟨all,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with ea|ta
    · subst v
      rcases List.mem_cons.mp hb with eb|tb
      · exact eb.symm
      exact False.elim ((all b tb).forbids ok (by rw [map_mul,map_inv,e,inv_mul_cancel]))
    rcases List.mem_cons.mp hb with eb|tb
    · subst v
      exact False.elim ((all a ta).forbids ok (by rw [map_mul,map_inv,e,inv_mul_cancel]))
    exact ih rest ta tb

theorem Protected.count (h : Protected z u) (size : 4 ≤ #(alphabetA z u))
    (ok : Avoids f (shortList u)) : #((sheet z u).image f) = 9 := by
  obtain ⟨eq,n,pair⟩ := h.resolve_left (not_lt.mpr size)
  refine (card_image_iff.mpr ?_).trans n
  intro a ha b hb e
  apply separates_list ok pair _ _ e
  · exact List.mem_toFinset.mp (by rw [eq];exact ha)
  · exact List.mem_toFinset.mp (by rw [eq];exact hb)

#print axioms HitsList.forbids
#print axioms separates_list
#print axioms Protected.count

end Kourovka.«20.12»

/-!
## The two tables of pairs of formal labels
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

set_option maxHeartbeats 40000000 in
theorem protected_x (s t : Alphabet) (hs : s ∈ halfGrid wx) (ht : t ∈ halfGrid wx)
    (sn : s ≠ 1) (tn : t ≠ 1) : Protected wx (s*t⁻¹) := by
  rw [half_x] at hs
  rw [half_x] at ht
  simp only [mem_insert,mem_singleton,sn,tn,false_or] at hs ht
  rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 40000000 in
theorem protected_y (s t : Alphabet) (hs : s ∈ halfGrid wx) (ht : t ∈ halfGrid wy)
    (sn : s ≠ 1) (tn : t ≠ 1) : Protected wy (s*t⁻¹) := by
  rw [half_x] at hs
  rw [half_y] at ht
  simp only [mem_insert,mem_singleton,sn,tn,false_or] at hs ht
  rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms protected_x
#print axioms protected_y

end Kourovka.«20.12»
