/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import joint_peaks

/-!
# Kourovka 20.12. Moving between two parts of a first set along a finite sequence of shifts
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}


def GuardedRows (H : Subgroup G) (Z E : Finset G) : Prop :=
  ∀ z ∈ Z, ∀ a ∈ E, ∀ b ∈ E, z*(b*a⁻¹)*z⁻¹ ∈ H

def stages (T : ℕ → Finset G) (n : ℕ) : Finset G :=
  (range (n+1)).biUnion T

variable {D₀ : ℕ → Finset G}

/-- Two kinds of rows meet at successive stages. -/
structure AlignedRows (H : Subgroup G) (E F : Finset G) (T : ℕ → Finset G) (n : ℕ) : Prop where
  start : (T 0).Nonempty
  align : ∀ i < n, T i * F = T (i+1) * E
  first : ∀ i ≤ n, GuardedRows H (T i) E
  second : ∀ i ≤ n, GuardedRows H (T i) F

omit [Group G] in
theorem mem_stages : z ∈ stages D₀ n ↔ ∃ i ≤ n, z ∈ D₀ i := by
  simp [stages]

theorem GuardedRows.equal (guard : GuardedRows H Z E)
    (peak : LocalPeak H (X*(A*B)) (z*p)) (hz : z ∈ Z) (mx : z ∈ X)
    (sub : E ⊆ A) (ha : a ∈ E) (hb : b ∈ B) (hc : c ∈ E) (hd : d ∈ B)
    (e : a*b = p) (f : c*d = p) : c = a := by
  by_contra ne
  have m := guard z hz a ha c hc
  have diff : z*(c*a⁻¹)*z⁻¹ ≠ 1 := by
    intro h
    apply ne
    have h' : z*(c*a⁻¹) = z := mul_inv_eq_one.mp h
    exact mul_inv_eq_one.mp (mul_left_cancel (h'.trans (mul_one _).symm))
  rcases peak _ m diff with up|dn
  · apply up
    refine mem_mul.mpr ⟨z,mx,c*b,mul_mem_mul (sub hc) hb,?_⟩
    rw [← e]
    group
  apply dn
  refine mem_mul.mpr ⟨z,mx,a*d,mul_mem_mul (sub ha) hd,?_⟩
  rw [← f]
  group

theorem GuardedRows.force (guard : GuardedRows H Z E)
    (peak : LocalPeak H (X*(A*B)) (z*p)) (hz : z ∈ Z) (mx : z ∈ X)
    (sub : E ⊆ A) (cover : A ⊆ E ∪ F) (m : Multiple A B p) :
    p ∈ F*B := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ne,e,f⟩ := m
  rcases mem_union.mp (cover ha) with ma|ma
  · rcases mem_union.mp (cover hc) with mc|mc
    · exact (ne (guard.equal peak hz mx sub ma hb mc hd e f).symm).elim
    exact mem_mul.mpr ⟨c,mc,d,hd,f⟩
  exact mem_mul.mpr ⟨a,ma,b,hb,e⟩

/-- Record every entry in the input cell that gives a fixed local peak. -/
def NoSingle (H : Subgroup G) (X A B : Finset G) (g : G) : Prop :=
  LocalPeak H (X*(A*B)) g ∧ ¬ SingleSource X A B g

theorem NoSingle.multi (no : NoSingle H X A B g) (hz : z ∈ X)
    (hp : p ∈ A*B) (e : z*p = g) : Multiple A B p :=
  Classical.byContradiction fun absent => no.2 ⟨z,hz,p,hp,absent,e⟩

#print axioms mem_stages
#print axioms GuardedRows.equal
#print axioms GuardedRows.force
#print axioms NoSingle.multi

end Kourovka.«20.12»
