/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import theta_edges

/-!
# Kourovka 20.12. Following an active product between two adjacent multipliers
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

abbrev MarkTable := Fin 3 → Fin 3 → Fin 4
abbrev MarkRank := Fin 4 → Fin 3 → ℕ

/-- Row q is missing from p q. The table records the middle letter used
at each of the other two rows. The diagonal entries are ignored. -/
structure ThreeMarks (A B C : Finset G) (a : Fin 3 → G) (b : Fin 4 → G)
    (p : Fin 3 → G) (d : MarkTable) : Prop where
  row : ∀ i, a i ∈ A
  mid : ∀ j, b j ∈ B
  mark : ∀ q i, i ≠ q → a i * b (d q i) = p q
  only : ∀ i j, Active A B C (a i * b j) → ∃ q, i ≠ q ∧ d q i = j
  covers : ∀ w, Active A B C w → ∃ q, p q = w

/-- Path i starts with row i. Either it ends there, or it uses two
further rows, the middle one with inverse orientation. -/
structure ThetaPlan where
  long : Fin 3 → Bool
  mid : Fin 3 → Fin 3
  last : Fin 3 → Fin 3

variable {d : MarkTable} {T : ThetaPlan} {R : MarkRank} {n : Fin 4}

def ThetaPlan.tip (T : ThetaPlan) (i : Fin 3) : Fin 4 :=
  if T.long i then i.castSucc else 3

def ThetaPlan.row (T : ThetaPlan) (i : Fin 3) : Fin 3 :=
  if T.long i then T.last i else i

def ThetaPlan.move (T : ThetaPlan) (a : Fin 3 → G) (i : Fin 3) : G :=
  if T.long i then a i * (a (T.mid i))⁻¹ else 1

def ThetaPlan.value (T : ThetaPlan) (a : Fin 3 → G) (i : Fin 3) : G :=
  T.move a i * a (T.row i)

def ThetaPlan.place (T : ThetaPlan) (a : Fin 3 → G) (e : G × Fin 3) : G :=
  e.1 * T.move a e.2

def ThetaPlan.spots (T : ThetaPlan) (a : Fin 3 → G) (E : Finset (G × Fin 3)) : Finset G :=
  E.image Prod.fst ∪ E.image (T.place a)

def ThetaPlan.site (T : ThetaPlan) (a : Fin 3 → G) (E : Finset (G × Fin 3))
    (x : G) (n : Fin 4) : Prop :=
  ∃ e ∈ E, (x = e.1 ∧ n = 3) ∨ (x = T.place a e ∧ n = T.tip e.2)

theorem ThetaPlan.mem_spots : x ∈ T.spots a E ↔ ∃ n, T.site a E x n := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact ⟨3,e,he,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact ⟨_,e,he,.inr ⟨rfl,rfl⟩⟩
  rintro ⟨n,e,he,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact mem_union_left _ (mem_image_of_mem _ he)
  · exact mem_union_right _ (mem_image_of_mem _ he)

omit [DecidableEq G] in
theorem ThetaPlan.at_source (T : ThetaPlan) (a : Fin 3 → G) {e : G × Fin 3} (he : e ∈ E) :
    T.site a E e.1 3 := ⟨_,he,.inl ⟨rfl,rfl⟩⟩

omit [DecidableEq G] in
theorem ThetaPlan.at_end (T : ThetaPlan) (a : Fin 3 → G) {e : G × Fin 3} (he : e ∈ E) :
    T.site a E (T.place a e) (T.tip e.2) := ⟨_,he,.inr ⟨rfl,rfl⟩⟩

omit [DecidableEq G] in
theorem ThetaPlan.join (T : ThetaPlan) (a : Fin 3 → G) (e : G × Fin 3) (l : T.long e.2 = true) :
    e.1 * a e.2 = T.place a e * a (T.mid e.2) := by
  simp [place,move,l,mul_assoc]

omit [DecidableEq G] in
theorem ThetaPlan.terminal (T : ThetaPlan) (a : Fin 3 → G) (e : G × Fin 3) :
    T.place a e * a (T.row e.2) = e.1 * T.value a e.2 := by
  rw [place,value,mul_assoc]

abbrev CanPass (d : MarkTable) (R : MarkRank) (k : ℕ) (q i j : Fin 3) (n : Fin 4) : Prop :=
  i ≠ q → ∃ r, j ≠ r ∧ d r j = d q i ∧ k ≤ R n r

abbrev FromEnd (T : ThetaPlan) (d : MarkTable) (R : MarkRank) (k : ℕ) (q i : Fin 3) : Prop :=
  ∃ j ≠ i, CanPass d R k q (T.row i) (T.row j) (T.tip j)

abbrev FromStart (T : ThetaPlan) (d : MarkTable) (R : MarkRank) (k : ℕ) (q i : Fin 3) : Prop :=
  if T.long i then CanPass d R k q i (T.mid i) i.castSucc else FromEnd T d R k q i

/-- A least rank occupied by an active label can occur neither at a
source with two incident paths nor at the intermediate point of a long path. -/
abbrev Prunes (T : ThetaPlan) (d : MarkTable) (R : MarkRank) : Prop :=
  (∀ q i j, i ≠ j → FromStart T d R (R 3 q) q i → ¬ FromStart T d R (R 3 q) q j) ∧
  (∀ q i, T.long i = true → CanPass d R (R i.castSucc q) q (T.mid i) i 3 →
    ¬ FromEnd T d R (R i.castSucc q) q i)

def FloorRank (T : ThetaPlan) (a p : Fin 3 → G) (E : Finset (G × Fin 3)) (R : MarkRank)
    (g : G) (k : ℕ) : Prop :=
  ∀ y n j, T.site a E y n → y * p j = g → k ≤ R n j

theorem ThreeMarks.pass {q : Fin 3} {m : ℕ} (H : ThreeMarks A B C a b p d)
    (u : UniqueMul (T.spots a E * (A * B)) C g c) (hc : c ∈ C)
    (low : FloorRank T a p E R g m)
    (eq : x * p q = g) (hy : T.site a E y n) (link : x * a i = y * a j) :
    CanPass d R m q i j n := by
  intro ne
  have e : y * (a j * b (d q i)) = g := by
    rw [← mul_assoc,← link,mul_assoc,H.mark q i ne,eq]
  have active : Active A B C (a j * b (d q i)) :=
    ⟨mul_mem_mul (H.row _) (H.mid _), c,hc,
      drop_multiplier (ThetaPlan.mem_spots.mpr ⟨n,hy⟩) (by rw [e];exact u)⟩
  obtain ⟨r,hr,er⟩ := H.only _ _ active
  have hit : y * p r = g := by rw [← H.mark r j hr,er,e]
  exact ⟨r,hr,er,low _ _ _ hy hit⟩

#print axioms ThetaPlan.mem_spots
#print axioms ThetaPlan.at_source
#print axioms ThetaPlan.at_end
#print axioms ThetaPlan.join
#print axioms ThetaPlan.terminal
#print axioms ThreeMarks.pass

end Kourovka.«20.12»
