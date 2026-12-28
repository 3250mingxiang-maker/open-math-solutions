/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import squareescape

/-!
# Kourovka 20.12. Checking the possible competitors of one free singleton
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {A B C E : Finset Alphabet} {p q w : Alphabet} {a : G}
variable {T : List (Alphabet × ℕ)}

/-- A proposed extra equation q = 1 and a collision between p and w
force equality of all three entries in this small list. -/
def testEntry (p q w : Alphabet) (i : ℕ) : Alphabet :=
  if i = 0 then 1 else if i = 1 then p*w⁻¹ else q

def SingleTest (A B C : Finset Alphabet) (p q : Alphabet) (E : Finset Alphabet)
    (T : List (Alphabet × ℕ)) : Prop :=
  SingleAt A B C p ∧
  (A*B*C).erase p ⊆ E ∪ (T.map Prod.fst).toFinset ∧
  ∀ t ∈ T, certHit (testEntry p q t.1) [0,1,2] t.2 = true

instance (A B C : Finset Alphabet) (p q : Alphabet) (E : Finset Alphabet)
    (T : List (Alphabet × ℕ)) : Decidable (SingleTest A B C p q E T) := by
  unfold SingleTest SingleAt
  infer_instance

omit [DecidableEq G] in
theorem SingleTest.limit (h : SingleTest A B C p q E T) (h2 : HasUniqueNProd 2 G)
    (d : Directions (f wx) (f wy)) (hq : f q = 1) (hw : w ∈ A*B*C) (e : f w = f p) :
    w = p ∨ w ∈ E := by
  by_cases k : w = p
  · exact .inl k
  right
  rcases mem_union.mp (h.2.1 (mem_erase.mpr ⟨k,hw⟩)) with l|r
  · exact l
  obtain ⟨⟨v,i⟩,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp r)
  apply False.elim
  apply certHit_sound (g := 1) h2 d (h.2.2 _ hi)
  simp [Together,testEntry,map_mul,map_inv,e,hq]

theorem SingleTest.forces (h : SingleTest A B C p q E T) (h2 : HasUniqueNProd 2 G)
    (d : Directions (f wx) (f wy)) (hq : f q = 1)
    (bad : ¬ Triple (A.image f) (B.image f) (band (C.image f) a)) :
    ∃ w ∈ E, f w = f p := by
  by_contra none
  obtain ⟨x,hx,y,hy,c,hc,rfl,one⟩ := h.1
  apply bad
  refine ⟨_,mem_image_of_mem f hx,_,mem_image_of_mem f hy,_,mem_band.mpr
    ⟨_,mem_image_of_mem f hc,rfl⟩,?_⟩
  intro i hi' j hj' k hk' e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hj'
  obtain ⟨z,hz,rfl⟩ := mem_band.mp hk'
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  rw [← mul_assoc (f i*f j),← mul_assoc (f x*f y)] at e
  have eq : f (i*j*k) = f (x*y*c) := by simpa only [map_mul] using mul_right_cancel e
  have r := h.limit h2 d hq (mul_mem_mul (mul_mem_mul hi hj) hk) eq
  obtain ⟨rfl,rfl,rfl⟩ := one _ hi _ hj _ hk (r.resolve_right (fun ht => none ⟨_,ht,eq⟩))
  exact ⟨rfl,rfl,rfl⟩

#print axioms SingleTest.limit
#print axioms SingleTest.forces

end Kourovka.«20.12»
