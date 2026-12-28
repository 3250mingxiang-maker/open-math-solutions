/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import scaled_grid
public import shift_layers

/-!
# Kourovka 20.12. Realizing signed moves in a subgroup
-/
@[expose] public section
namespace Kourovka.«20.12».Scaled
open Finset

variable {G : Type*} [Group G] [DecidableEq G] {H : Subgroup G}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ → ℤ}

omit [Fintype ι] in
theorem move_back (x : ι → ℤ) (i : ι) (a b : ℤ) :
    move (move x i (a-b)) i (b-a) = x := by
  funext j
  simp only [move]
  split_ifs <;> ring

theorem signed_image (d : ι → G) (hs : Monotone s) (h0 : s 0 = 0)
    (f : ℕ → (ι → ℤ) → G)
    (sub : ∀ n ≤ Fintype.card ι, ∀ x, f n x ∈ H)
    (step : ∀ n < Fintype.card ι, ∀ x i,
      f (n+1) (move x i (s (n+1)-s n)) = f n x * d i) :
    ∃ Z : Finset G, Z.Nonempty ∧ (∀ z ∈ Z, z ∈ H) ∧
      SignedShifts Z (univ.image d) := by
  obtain ⟨W,ne,law⟩ := grid_exists ι hs h0
  let g : ℕ × (ι → ℤ) → G := fun t => f t.1 t.2
  refine ⟨W.image g, ne.image _,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact sub _ (law p hp).1 _
  intro z hz a ha
  obtain ⟨⟨n,x⟩,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  have hn : n ≤ Fintype.card ι := (law _ hp).1
  rcases (law _ hp).2 i with up|⟨pos,dn⟩
  · left
    have lt : n+1 ≤ Fintype.card ι := (law _ up).1
    exact mem_image.mpr ⟨_, up, step n lt x i⟩
  right
  change 0 < n at pos
  refine mem_image.mpr ⟨_,dn,?_⟩
  change f (n-1) (move x i (s (n-1)-s n)) = f n x * (d i)⁻¹
  have e := step (n-1) (by omega) (move x i (s (n-1)-s n)) i
  rw [Nat.sub_add_cancel pos,move_back] at e
  rw [e,mul_inv_cancel_right]

/-- It suffices to realize a finite list of conjugates with the same
nonnegative integer step sizes, which may vary with the height. -/
theorem supports_of_scaled
    (realize : ∀ d ∈ H, ∀ W : Finset G, (∀ w ∈ W, w ∈ H) →
      ∃ (s : ℕ → ℤ) (f : ℕ → (↥(conjList W {d}) → ℤ) → G),
      Monotone s ∧ s 0 = 0 ∧
      (∀ n ≤ #(conjList W {d}), ∀ x, f n x ∈ H) ∧
      (∀ n < #(conjList W {d}), ∀ x i,
        f (n+1) (move x i (s (n+1)-s n)) = f n x * i.val)) :
    SupportsShifts H := by
  apply shifts_of_orbits
  intro d hd W hw
  obtain ⟨s,f,hs,h0,sub,step⟩ := realize d hd W hw
  have e := signed_image (H := H) (fun i : ↥(conjList W {d}) => (i : G)) hs h0 f
    (by simpa using sub) (by simpa using step)
  obtain ⟨Z,nz,zsub,moveZ⟩ := e
  refine ⟨Z,nz,zsub,?_⟩
  intro z hz a ha
  exact moveZ z hz a (mem_image.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩)

#print axioms move_back
#print axioms signed_image
#print axioms supports_of_scaled
end Kourovka.«20.12».Scaled
