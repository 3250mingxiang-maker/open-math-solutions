/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import layer_corridor

/-!
# Kourovka 20.12. Conjugating a finite strip of elements in a common subgroup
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


/-- Conjugates of the first part and of the normalized second part.
Only a finite number of iterates is required. -/
structure CosetBand (H : Subgroup G) (E F : Finset G) (y : G) (n : ℕ) : Prop where
  first : ∀ i ≤ n, ∀ a ∈ E, y^i*a*(y^i)⁻¹ ∈ H
  second : ∀ i ≤ n, ∀ b ∈ F, y^i*(b*y⁻¹)*(y^i)⁻¹ ∈ H

def InBand (H : Subgroup G) (y : G) (m : ℕ) (X : Finset G) : Prop :=
  ∀ x ∈ X, x*(y^m)⁻¹ ∈ H

def bandImage (E : Finset G) (y : G) (m : ℕ) : Finset G :=
  E.image (fun a => y^m*a*(y^m)⁻¹)

omit [DecidableEq G] in
theorem CosetBand.shorter (s : CosetBand H E F y n) (le : m ≤ n) :
    CosetBand H E F y m :=
  ⟨fun _ e => s.first _ (e.trans le), fun _ e => s.second _ (e.trans le)⟩

theorem CosetBand.powers (s : CosetBand H E F y n) : InBand H y n (F^n) := by
  induction n with
  | zero =>
    intro u hu
    rw [pow_zero,Finset.mem_one] at hu
    simp [hu]
  | succ n ih =>
    intro u hu
    rw [pow_succ] at hu
    obtain ⟨t,mt,b,mb,rfl⟩ := mem_mul.mp hu
    have r := ih (s.shorter (Nat.le_succ _)) t mt
    have eq : t*b*(y^(n+1))⁻¹ = t*(y^n)⁻¹*(y^n*(b*y⁻¹)*(y^n)⁻¹) := by
      rw [pow_succ,mul_inv_rev (y^n) y]
      simp only [mul_assoc,inv_mul_cancel_left]
    rw [eq]
    exact H.mul_mem r (s.second n (by omega) b mb)

omit [DecidableEq G] in
theorem InBand.conj (s : InBand H y m X) (comm : AbelianInside H)
    (hx : x ∈ X) (inH : y^m*a*(y^m)⁻¹ ∈ H) :
    x*a*x⁻¹ = y^m*a*(y^m)⁻¹ := by
  let u := x*(y^m)⁻¹
  have cu : u*(y^m*a*(y^m)⁻¹) = (y^m*a*(y^m)⁻¹)*u := comm _ (s _ hx) _ inH
  calc
    _ = u*(y^m*a*(y^m)⁻¹)*u⁻¹ := by unfold u; group
    _ = _ := by rw [cu,mul_inv_cancel_right]

omit [DecidableEq G] in
theorem InBand.guards (s : InBand H y m X)
    (inside : ∀ a ∈ E, y^m*(a*t⁻¹)*(y^m)⁻¹ ∈ H) :
    GuardedRows H X E := by
  intro z hz a ha b hb
  have z1 := s _ hz
  have small : y^m*(b*a⁻¹)*(y^m)⁻¹ ∈ H := by
    rw [show y^m*(b*a⁻¹)*(y^m)⁻¹ =
      (y^m*(b*t⁻¹)*(y^m)⁻¹)*(y^m*(a*t⁻¹)*(y^m)⁻¹)⁻¹ by group]
    exact H.mul_mem (inside _ hb) (H.inv_mem (inside _ ha))
  rw [show z*(b*a⁻¹)*z⁻¹ =
    (z*(y^m)⁻¹)*(y^m*(b*a⁻¹)*(y^m)⁻¹)*(z*(y^m)⁻¹)⁻¹ by group]
  exact H.mul_mem (H.mul_mem z1 small) (H.inv_mem z1)

theorem CosetBand.exchange (s : CosetBand H E F y n) (comm : AbelianInside H) :
    bandImage E y n * F^n = F^n * E := by
  have e {x a : G} (hx : x ∈ F^n) (ha : a ∈ E) :
      y^n*a*(y^n)⁻¹*x = x*a := by
    rw [← s.powers.conj comm hx (s.first n le_rfl _ ha),inv_mul_cancel_right]
  ext z
  constructor
  · intro m
    obtain ⟨u,hu,x,hx,rfl⟩ := mem_mul.mp m
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_mul.mpr ⟨x,hx,a,ha,(e hx ha).symm⟩
  intro m
  obtain ⟨x,hx,a,ha,rfl⟩ := mem_mul.mp m
  exact mem_mul.mpr ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,x,hx,e hx ha⟩

#print axioms CosetBand.shorter
#print axioms CosetBand.powers
#print axioms InBand.conj
#print axioms InBand.guards
#print axioms CosetBand.exchange

end Kourovka.«20.12»
