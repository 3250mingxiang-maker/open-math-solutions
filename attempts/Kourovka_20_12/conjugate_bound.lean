/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import peak_absorption

/-!
# Kourovka 20.12. A finite commutation test involving one fixed row ratio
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

/-- Shift the ratio a/x along positive powers of x/y. -/
def rowConj (x y a : G) (i : ℕ) : G :=
  (x*y⁻¹)^i * (a*x⁻¹) * ((x*y⁻¹)^i)⁻¹

def RowTest (A : Finset G) (x y : G) (n : ℕ) : Prop :=
  ∀ a ∈ A, a ≠ y → ∀ b ∈ A, b ≠ y → ∀ i ≤ n,
    Commute (a*x⁻¹) (rowConj x y b i)

def rowOrbit (A : Finset G) (x y : G) (n : ℕ) : Set G :=
  {z | ∃ a ∈ A, a ≠ y ∧ ∃ i ≤ n, z = rowConj x y a i}

omit [DecidableEq G] in
theorem rowConj_step (x y a : G) (i : ℕ) :
    x*y⁻¹*rowConj x y a i*(x*y⁻¹)⁻¹ = rowConj x y a (i+1) := by
  unfold rowConj
  rw [pow_succ', mul_inv_rev (x*y⁻¹) ((x*y⁻¹)^i)]
  simp only [mul_assoc]

omit [DecidableEq G] in
theorem RowTest.ordered (h : RowTest A x y n)
    (ha : a ∈ A) (ay : a ≠ y) (hb : b ∈ A) (by' : b ≠ y)
    {i j : ℕ} (le : i ≤ j) (hj : j ≤ n) :
    Commute (rowConj x y a i) (rowConj x y b j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have c := h a ha ay b hb by' k (by omega)
  have z := c.map (MulAut.conj ((x*y⁻¹)^i)).toMonoidHom
  have shift : MulAut.conj ((x*y⁻¹)^i) (rowConj x y b k) = rowConj x y b (i+k) := by
    rw [MulAut.conj_apply]
    unfold rowConj
    rw [pow_add]
    group
  change Commute (rowConj x y a i) (MulAut.conj ((x*y⁻¹)^i) (rowConj x y b k)) at z
  rwa [shift] at z

omit [DecidableEq G] in
theorem RowTest.abelian (h : RowTest A x y n) :
    AbelianInside (Subgroup.closure (rowOrbit A x y n)) := by
  let R := rowOrbit A x y n
  have pair : R.Pairwise Commute := by
    rintro _ ⟨a,ha,ay,i,hi,rfl⟩ _ ⟨b,hb,by',j,hj,rfl⟩ _
    rcases le_total i j with l|l
    · exact h.ordered ha ay hb by' l hj
    exact (h.ordered hb by' ha ay l hi).symm
  let _ : IsMulCommutative (Subgroup.closure R) := Subgroup.isMulCommutative_closure pair
  intro a ha b hb
  exact setLike_mul_comm (s := Subgroup.closure R) ha hb

theorem RowTest.reduce (h : RowTest A x y n)
    (ha : a ∈ A) (ay : a ≠ y)
    (le : m ≤ n) (ht : t ∈ rowSteps A y ^ m) :
    ∃ i ≤ m, t*(a*x⁻¹)*t⁻¹ = rowConj x y a i := by
  induction m generalizing t with
  | zero =>
    rw [pow_zero,Finset.mem_one] at ht
    exact ⟨0,le_rfl,by simp [ht,rowConj]⟩
  | succ m ih =>
    rw [pow_succ'] at ht
    obtain ⟨s,hs,u,hu,rfl⟩ := mem_mul.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨i,hi,e⟩ := ih (by omega) hu
    by_cases by' : b = y
    · exact ⟨i,by omega,by simpa [by'] using e⟩
    have co := h b hb by' a ha ay (i+1) (by omega)
    refine ⟨i+1,by omega,?_⟩
    calc
      _ = (b*x⁻¹)*(x*y⁻¹*(u*(a*x⁻¹)*u⁻¹)*(x*y⁻¹)⁻¹)*(b*x⁻¹)⁻¹ := by group
      _ = _ := by rw [e,rowConj_step,co.eq,mul_inv_cancel_right]

theorem RowTest.bound (h : RowTest A x y n) :
    RatioBound A y n (Subgroup.closure (rowOrbit A x y n)) := by
  intro t ht a ha ay b hb by'
  have sub (u : G) (hu : u ∈ A) (uy : u ≠ y) :
      t*(u*x⁻¹)*t⁻¹ ∈ Subgroup.closure (rowOrbit A x y n) := by
    obtain ⟨i,hi,e⟩ := h.reduce hu uy le_rfl ht
    exact Subgroup.subset_closure ⟨u,hu,uy,i,hi,e⟩
  rw [show t*(a*b⁻¹)*t⁻¹ = (t*(a*x⁻¹)*t⁻¹)*(t*(b*x⁻¹)*t⁻¹)⁻¹ by group]
  exact Subgroup.mul_mem _ (sub a ha ay) (Subgroup.inv_mem _ (sub b hb by'))

/-- The number of tests only depends on the first two sizes. -/
theorem conjugate_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (hy : y ∈ P 0) (test : RowTest (P 0) x y (#(P (Fin.succ 0))-1)) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g :=
  bounded_front h2 h P ne test.abelian hy test.bound

#print axioms rowConj_step
#print axioms RowTest.ordered
#print axioms RowTest.abelian
#print axioms RowTest.reduce
#print axioms RowTest.bound
#print axioms conjugate_front

end Kourovka.«20.12»
