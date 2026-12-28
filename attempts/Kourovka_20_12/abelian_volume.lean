/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import tuple_labels
public import integer_volume
public import short_relations
public import support_quotient

@[expose] public section

/-!
## Integer rows remembering the nonidentity letters in every factor
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
variable {A : Fin n → Finset G} {a b : Fin n → G} {i : Fin n} {g : G}

/-- The disjoint union of all positions after removing one letter per set. -/
abbrev Slots (A : Fin n → Finset G) := Σ i, ↥((A i).erase 1)

def recordTuple (A : Fin n → Finset G) (a : Fin n → G) (j : Slots A) : ℤ :=
  if a j.1 = j.2.val then 1 else 0

def changeRow (A : Fin n → Finset G) (a b : Fin n → G) : Slots A → ℤ :=
  recordTuple A a - recordTuple A b

def positionRow (A : Fin n → Finset G) (i : Fin n) (g : G) (j : Slots A) : ℤ :=
  if j.1 = i ∧ g = j.2.val then 1 else 0

def indicators (A : Fin n → Finset G) : Matrix (Fin n) (Slots A) ℤ :=
  Matrix.of fun i j => if j.1 = i then 1 else 0

theorem slots_count (one : ∀ i, 1 ∈ A i) :
    Fintype.card (Slots A) = ∑ i, (#(A i)-1) := by
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun i _ => by rw [Fintype.card_coe,card_erase_of_mem (one i)]

theorem slot_ne (j : Slots A) : j.2.val ≠ 1 :=
  (mem_erase.mp j.2.property).1

theorem position_zero (A : Fin n → Finset G) (i) : positionRow A i 1 = 0 := by
  funext j
  simp [positionRow,(slot_ne j).symm]

theorem position_letter (j : Slots A) : positionRow A j.1 j.2.val = Pi.single j 1 := by
  funext k
  rw [Pi.single_apply]
  have eq : k.1 = j.1 ∧ j.2.val = k.2.val ↔ k = j := by
    constructor
    · obtain ⟨i,x⟩ := k
      obtain ⟨l,y⟩ := j
      rintro ⟨e,h⟩
      change i = l at e
      subst l
      exact congrArg (Sigma.mk i) (Subtype.ext h.symm)
    rintro rfl
    exact ⟨rfl,rfl⟩
  simp [positionRow,eq]

theorem record_sum (A : Fin n → Finset G) (a : Fin n → G) :
    recordTuple A a = ∑ i, positionRow A i (a i) := by
  funext j
  rw [Finset.sum_apply,sum_eq_single j.1]
  · simp [recordTuple,positionRow]
  · intro i _ ne
    simp [positionRow,Ne.symm ne]
  simp

theorem block_sum (u : Slots A → ℤ) (i : Fin n) :
    (∑ j, u j * indicators A i j) =
      ∑ a : ↥((A i).erase 1), u ⟨i,a⟩ := by
  rw [Fintype.sum_sigma,sum_eq_single i]
  · simp [indicators]
  · intro j _ ne
    simp [indicators,ne]
  simp

theorem indicators_eq (one : ∀ i, 1 ∈ A i) :
    1 + indicators A * (indicators A)ᵀ = diagonal (fun i => (#(A i) : ℤ)) := by
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply]
  simp only [transpose_apply,block_sum]
  by_cases e : i=j
  · subst j
    have p := card_pos.mpr (show (A i).Nonempty from ⟨1,one i⟩)
    simp [indicators,card_erase_of_mem (one i),Nat.cast_sub p]
  simp [indicators,e,Ne.symm e]

#print axioms slots_count
#print axioms slot_ne
#print axioms position_zero
#print axioms position_letter
#print axioms record_sum
#print axioms block_sum
#print axioms indicators_eq

end Kourovka.«20.12»

/-!
## At most two squared units per changed coordinate
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
variable {A : Fin n → Finset G} {a b : Fin n → G} {i : Fin n} {g : G}

theorem record_mass (A : Fin n → Finset G) (a : Fin n → G) (i : Fin n) :
    let t := ∑ x : ↥((A i).erase 1), recordTuple A a ⟨i,x⟩
    t=0 ∨ t=1 := by
  dsimp only
  by_cases h : a i ∈ (A i).erase 1
  · right
    rw [sum_eq_single (⟨a i,h⟩ : ↥((A i).erase 1))]
    · simp [recordTuple]
    · intro j _ ne
      have z : a i ≠ j.val := fun e => ne (Subtype.ext e.symm)
      simp [recordTuple,z]
    simp
  left
  apply sum_eq_zero
  intro j _
  have z : a i ≠ j.val := fun e => h (e.symm ▸ j.property)
  simp [recordTuple,z]

theorem change_entry (A : Fin n → Finset G) (a b : Fin n → G) (j : Slots A) :
    changeRow A a b j ^ 2 ≤ recordTuple A a j + recordTuple A b j := by
  simp only [changeRow,Pi.sub_apply,recordTuple]
  split_ifs <;> norm_num

theorem coordinate_cost (A : Fin n → Finset G) (a b : Fin n → G) (i : Fin n) :
    (∑ x : ↥((A i).erase 1), changeRow A a b ⟨i,x⟩)^2 +
      (∑ x : ↥((A i).erase 1), changeRow A a b ⟨i,x⟩^2) ≤ (if a i = b i then 0 else 2) := by
  split
  · rename_i eq
    simp [changeRow,recordTuple,eq]
  have le := sum_le_sum (s := univ) (fun x : ↥((A i).erase 1) => fun _ =>
    change_entry A a b ⟨i,x⟩)
  rw [sum_add_distrib] at le
  apply (add_le_add (le_refl _) le).trans
  simp only [changeRow,Pi.sub_apply,sum_sub_distrib]
  rcases record_mass A a i with h|h <;> rcases record_mass A b i with k|k <;>
    rw [h,k] <;> norm_num

theorem change_cost (u : Slots A → ℤ) (e : u = changeRow A a b) :
    (∑ i, (∑ j, u j * indicators A i j)^2) + (∑ j, u j ^ 2) ≤
      2 * (#(univ.filter fun i => a i ≠ b i) : ℤ) := by
  subst u
  simp_rw [block_sum]
  rw [Fintype.sum_sigma,← sum_add_distrib]
  apply (sum_le_sum (fun i _ => coordinate_cost A a b i)).trans_eq
  have h : ∀ i, (if a i = b i then 0 else (2:ℤ)) = (if a i ≠ b i then 2 else 0) :=
    fun i => by split <;> simp [*]
  simp_rw [h]
  rw [← sum_filter]
  simp [mul_comm]

theorem max_change_cost (u : Slots A → ℤ) (e : u = changeRow A a b) :
    (∑ i, (∑ j, u j * indicators A i j)^2) + (∑ j, u j ^ 2) ≤ 2 * n := by
  apply (change_cost u e).trans
  gcongr
  exact (card_filter_le _ _).trans (by simp)

#print axioms record_mass
#print axioms change_entry
#print axioms coordinate_cost
#print axioms change_cost
#print axioms max_change_cost

end Kourovka.«20.12»

/-!
## Full rational rank after keeping one collision per tuple
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
variable {A : Fin n → Finset G} {a b : Fin n → G} {i : Fin n} {g : G}

/-- Every position has a partner whose difference lies in the chosen set. -/
def CoversPositions (A : Fin n → Finset G) (S : Set (Slots A → ℤ)) :=
  ∀ a, (∀ i, a i ∈ A i) → ∃ b, (∀ i, b i ∈ A i) ∧ TupleMate a b ∧ changeRow A a b ∈ S

def collisionRows (A : Fin n → Finset G) : Set (Slots A → ℤ) :=
  {r | ∃ a b, (∀ i, a i ∈ A i) ∧ (∀ i, b i ∈ A i) ∧ TupleMate a b ∧ r = changeRow A a b}

variable {S : Set (Slots A → ℤ)}

theorem BadTuple.covers (h : BadTuple A) : CoversPositions A (collisionRows A) := by
  intro a ha
  obtain ⟨b,hb,m⟩ := h.partner ha
  exact ⟨b,hb,m,a,b,ha,hb,m,rfl⟩

theorem CoversPositions.trim (c : CoversPositions A S) :
    CoversPositions A (S ∩ collisionRows A) := by
  intro a ha
  obtain ⟨b,hb,m,r⟩ := c a ha
  exact ⟨b,hb,m,r,a,b,ha,hb,m,rfl⟩

variable {T : Type*} [AddCommGroup T]

def letterTally (A : Fin n → Finset G) (f : (Slots A → ℤ) →+ T) (i : Fin n) (x : G) :=
  Multiplicative.ofAdd (f (positionRow A i x))

theorem letterTally_prod (A : Fin n → Finset G) (f : (Slots A → ℤ) →+ T) (a : Fin n → G) :
    (List.ofFn (readAt (letterTally A f) a)).prod = Multiplicative.ofAdd (f (recordTuple A a)) := by
  rw [List.prod_ofFn,record_sum,map_sum,ofAdd_sum]
  rfl

theorem CoversPositions.zero (c : CoversPositions A S)
    (f : (Slots A → ℤ) →+ T) (e : ∀ r ∈ S, f r = 0) : KeepsMate A (letterTally A f) := by
  intro a ha
  obtain ⟨b,hb,m,v⟩ := c a ha
  have r := e _ v
  rw [changeRow,map_sub,sub_eq_zero] at r
  exact ⟨b,hb,m,by rw [letterTally_prod,letterTally_prod,r]⟩

def onIntegers (f : (Slots A → ℚ) →ₗ[ℚ] ℚ) : (Slots A → ℤ) →+ ℚ where
  toFun u := f (rationalRow u)
  map_zero' := by
    have h : rationalRow (0 : Slots A → ℤ) = 0 := by ext j; simp [rationalRow]
    rw [h,map_zero]
  map_add' u v := by
    have h : rationalRow (u+v) = rationalRow u + rationalRow v := by ext j; simp [rationalRow]
    rw [h,map_add]

theorem MinimalTuple.rank (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (c : CoversPositions A S) (f : (Slots A → ℚ) →ₗ[ℚ] ℚ)
    (z : ∀ r ∈ S, f (rationalRow r) = 0) : f = 0 := by
  have m := c.zero (onIntegers f) z
  have u := h.flat m (diffuse_all ordered_diffuse n)
  apply (Pi.basisFun ℚ (Slots A)).ext
  intro j
  have r := u j.1 j.2.val (mem_erase.mp j.2.property).2 1 (one j.1)
  unfold letterTally at r
  rw [position_letter,position_zero,map_zero] at r
  have e : f (rationalRow (Pi.single j 1)) = 0 := congrArg Multiplicative.toAdd r
  have t : rationalRow (Pi.single j 1) = (Pi.single j (1:ℚ)) := by
    ext k
    simp [rationalRow,Pi.single_apply]
  rw [t] at e
  rw [Pi.basisFun_apply]
  exact e

theorem MinimalTuple.square_rows (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (c : CoversPositions A S) :
    ∃ M : Matrix (Slots A) (Slots A) ℤ, (∀ i, M i ∈ S ∩ collisionRows A) ∧ M.det ≠ 0 :=
  choose_square_rows _ (h.rank one c.trim)

#print axioms BadTuple.covers
#print axioms CoversPositions.trim
#print axioms letterTally_prod
#print axioms CoversPositions.zero
#print axioms MinimalTuple.rank
#print axioms MinimalTuple.square_rows

end Kourovka.«20.12»

/-!
## A determinant obstruction for minimal inputs of every arity
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
variable {A : Fin n → Finset G} {a b : Fin n → G} {i : Fin n} {g : G}

variable {S : Set (Slots A → ℤ)}

/-- The number of changed coordinates in a row of the certificate. -/
def rowDistance (a b : Fin n → G) : ℕ := #(univ.filter fun i => a i ≠ b i)

theorem certificate_volume (one : ∀ i, 1 ∈ A i) (M : Matrix (Slots A) (Slots A) ℤ)
    {u v : Slots A → Fin n → G} (e : ∀ i, M i = changeRow A (u i) (v i)) :
    M.det ^ 2 * ∏ i, (#(A i) : ℤ) ≤ ∏ i, (2 * (rowDistance (u i) (v i) : ℤ)) := by
  apply volume_blocks (indicators A) M _ _ (indicators_eq one)
  · intro i
    simp only [Matrix.mul_apply,transpose_apply]
    exact change_cost _ (e i)
  intro i
  exact_mod_cast card_pos.mpr (show (A i).Nonempty from ⟨1,one i⟩)

def excess (A : Fin n → Finset G) : ℕ := ∑ i, (#(A i) - 1)

theorem grid_volume (one : ∀ i, 1 ∈ A i) (M : Matrix (Slots A) (Slots A) ℤ)
    (inRows : ∀ i, M i ∈ collisionRows A) :
    M.det.natAbs ^ 2 * ∏ i, #(A i) ≤ (2*n)^excess A := by
  have bound (i : Slots A) :
      (∑ j, (M * (indicators A)ᵀ) i j ^ 2) + (∑ j, M i j ^ 2) ≤ 2 * (n:ℤ) := by
    obtain ⟨a,b,_,_,_,e⟩ := inRows i
    simp only [Matrix.mul_apply,transpose_apply]
    exact max_change_cost _ e
  have pos (i : Fin n) : (0:ℤ) < #(A i) := by
    exact_mod_cast card_pos.mpr (show (A i).Nonempty from ⟨1,one i⟩)
  have v := volume_blocks (indicators A) M _ pos (indicators_eq one) (fun _ => 2*n) bound
  rw [prod_const,card_univ,slots_count one,← sq_abs] at v
  have z : (M.det.natAbs : ℤ) = |M.det| := by
    rcases le_total 0 M.det with e|e
    · rw [Int.ofNat_natAbs_of_nonneg e,abs_of_nonneg e]
    rw [Int.ofNat_natAbs_of_nonpos e,abs_of_nonpos e]
  rw [← z] at v
  unfold excess
  exact_mod_cast v

theorem MinimalTuple.volume (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (c : CoversPositions A S) :
    ∃ M : Matrix (Slots A) (Slots A) ℤ, (∀ i, M i ∈ S ∩ collisionRows A) ∧
      M.det ≠ 0 ∧ M.det.natAbs ^ 2 * ∏ i, #(A i) ≤ (2*n)^excess A := by
  obtain ⟨M,v,nz⟩ := h.square_rows one c
  exact ⟨M,v,nz,grid_volume one M (fun i => (v i).2)⟩

#print axioms certificate_volume
#print axioms grid_volume
#print axioms MinimalTuple.volume

end Kourovka.«20.12»

/-!
## From the coordinate lattice to any abelian image
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
variable {A : Fin n → Finset G} {a b : Fin n → G} {i : Fin n} {g : G}

variable {D : Type*} [CommGroup D]

def letterWeight (f : tupleGroup A →* D) (j : Slots A) :=
  Additive.ofMul (f ⟨j.2.val,in_tupleGroup (mem_erase.mp j.2.property).2⟩)

def weightSum (f : tupleGroup A →* D) : (Slots A → ℤ) →+ Additive D where
  toFun r := ∑ j, r j • letterWeight f j
  map_zero' := by simp
  map_add' r s := by simp [add_smul,sum_add_distrib]

theorem single_weight (f : tupleGroup A →* D) (j : Slots A) :
    weightSum f (Pi.single j 1) = letterWeight f j := by
  change ∑ k, ((Pi.single j 1 : Slots A → ℤ) k) • letterWeight f k = _
  rw [sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Pi.single_eq_of_ne ne]
  simp

theorem position_weight (f : tupleGroup A →* D) (h : g ∈ A i) :
    weightSum f (positionRow A i g) = Additive.ofMul (f ⟨g,in_tupleGroup h⟩) := by
  by_cases e : g=1
  · subst g
    rw [position_zero,map_zero]
    change 0 = Additive.ofMul (f 1)
    rw [map_one]
    rfl
  let j : Slots A := ⟨i,⟨g,mem_erase.mpr ⟨e,h⟩⟩⟩
  exact (congrArg (weightSum f) (position_letter j)).trans (single_weight f j)

theorem weight_surj (f : tupleGroup A →* D) (surj : Function.Surjective f) :
    Function.Surjective (weightSum f) := by
  let E : Subgroup D := (weightSum f).range.toSubgroup
  let q := (QuotientGroup.mk' E).comp f
  have kills (i) (x) (h : x ∈ A i) : q ⟨x,in_tupleGroup h⟩ = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨positionRow A i x,position_weight f h⟩
  intro y
  obtain ⟨x,hx⟩ := surj y.toMul
  have e : y.toMul ∈ E := by
    rw [← hx]
    exact (QuotientGroup.eq_one_iff _).mp (support_generates q kills x)
  exact e

theorem weight_prod (f : tupleGroup A →* D) (ha : ∀ i, a i ∈ A i) :
    weightSum f (recordTuple A a) = Additive.ofMul (f (List.ofFn (asSupport ha)).prod) := by
  rw [record_sum,map_sum,hom_tuple_prod,List.prod_ofFn,ofMul_prod]
  exact sum_congr rfl fun i _ => position_weight f (ha i)

theorem weight_rel (f : tupleGroup A →* D) (r : Slots A → ℤ)
    (hr : r ∈ collisionRows A) : weightSum f r = 0 := by
  obtain ⟨a,b,ha,hb,⟨_,e⟩,rfl⟩ := hr
  have eq : (List.ofFn (asSupport ha)).prod = (List.ofFn (asSupport hb)).prod := by
    apply (tupleGroup A).subtype_injective
    rw [hom_tuple_prod,hom_tuple_prod]
    exact e
  rw [changeRow,map_sub,weight_prod f ha,weight_prod f hb,eq,sub_self]

#print axioms single_weight
#print axioms position_weight
#print axioms weight_surj
#print axioms weight_prod
#print axioms weight_rel

end Kourovka.«20.12»

/-!
## A quantitative obstruction at every arity
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

open Matrix Module
variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
variable {A : Fin n → Finset G} {a b : Fin n → G} {i : Fin n} {g : G}

variable {D : Type*} [CommGroup D] {S : Set (Slots A → ℤ)}

theorem image_divides_rows (f : tupleGroup A →* D) (surj : Function.Surjective f)
    (M : Matrix (Slots A) (Slots A) ℤ) (nz : M.det ≠ 0)
    (r : ∀ i, M i ∈ collisionRows A) : Nat.card D ∣ M.det.natAbs :=
  row_index (T := Additive D) M nz (weightSum f) (weight_surj f surj) (fun i => weight_rel f _ (r i))

/-- One square system bounds every abelian image of the normalized subgroup. -/
theorem MinimalTuple.determinant (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (c : CoversPositions A S) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 * ∏ i, #(A i) ≤ (2*n)^excess A ∧
      ∀ (f : tupleGroup A →* D), Function.Surjective f → Nat.card D ∣ m := by
  obtain ⟨M,r,nz,v⟩ := h.volume one c
  exact ⟨M.det.natAbs,Int.natAbs_pos.mpr nz,v,
    fun f surj => image_divides_rows f surj M nz (fun i => (r i).2)⟩

theorem MinimalTuple.abelian_image (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i)
    (f : tupleGroup A →* D) (surj : Function.Surjective f) :
    Finite D ∧ Nat.card D ^ 2 * ∏ i, #(A i) ≤ (2*n)^excess A := by
  obtain ⟨M,r,nz,v⟩ := h.volume one h.bad.covers
  obtain ⟨fin,le⟩ := rows_finite M nz (weightSum f) (weight_surj f surj)
    (fun i => weight_rel f _ (r i).2)
  have lt : Nat.card D ≤ M.det.natAbs := le
  exact ⟨fin,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lt 2)).trans v⟩

theorem MinimalTuple.abelianization (h : MinimalTuple A) (one : ∀ i, 1 ∈ A i) :
    Finite (Group.Abelianization (tupleGroup A)) ∧
    Nat.card (Group.Abelianization (tupleGroup A)) ^ 2 * ∏ i, #(A i) ≤ (2*n)^excess A :=
  h.abelian_image one Group.Abelianization.of (Group.Abelianization.surjective_of _)

#print axioms image_divides_rows
#print axioms MinimalTuple.determinant
#print axioms MinimalTuple.abelian_image
#print axioms MinimalTuple.abelianization

end Kourovka.«20.12»
