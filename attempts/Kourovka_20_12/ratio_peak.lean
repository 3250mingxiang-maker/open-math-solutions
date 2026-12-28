/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import return_letter

/-!
# Kourovka 20.12. Forcing a single product by ruling out peaks along conjugated row ratios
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

/-- The power set of allowed left multipliers uses the chosen row
as the reference, including the identity. -/
def rowSteps (A : Finset G) (y : G) := A.image (· * y⁻¹)

def RatioBound (A : Finset G) (y : G) (n : ℕ) (H : Subgroup G) : Prop :=
  ∀ t ∈ rowSteps A y ^ n, ∀ a ∈ A, a ≠ y → ∀ b ∈ A, b ≠ y →
    t*(a*b⁻¹)*t⁻¹ ∈ H

def LocalPeak (H : Subgroup G) (P : Finset G) (p : G) : Prop :=
  ∀ d ∈ H, d ≠ 1 → Gap P d p

def SingleSource (X A B : Finset G) (p : G) : Prop :=
  ∃ x ∈ X, ∃ q ∈ A*B, ¬ Multiple A B q ∧ x*q = p

theorem row_step (ha : a ∈ A) : a*y⁻¹ ∈ rowSteps A y :=
  mem_image.mpr ⟨a,ha,rfl⟩

theorem row_step_one (hy : y ∈ A) : (1 : G) ∈ rowSteps A y :=
  mem_image.mpr ⟨y,hy,mul_inv_cancel _⟩

theorem peak_in_row (h : RatioBound A y n H)
    (peak : LocalPeak H ((rowSteps A y)^n*(A*B)) g)
    (bad : ¬ SingleSource ((rowSteps A y)^n) A B g)
    (ht : t ∈ rowSteps A y ^ n) (hp : p ∈ A*B) (eq : t*p = g) :
    ∃ b ∈ B, y*b = p := by
  have multi : Multiple A B p := by
    by_contra hn
    exact bad ⟨t,ht,p,hp,hn,eq⟩
  obtain ⟨a,ha,c,hc,b,hb,d,hd,ne,l,r⟩ := multi
  by_cases ay : a = y
  · exact ⟨c,hc,ay ▸ l⟩
  by_cases by' : b = y
  · exact ⟨d,hd,by' ▸ r⟩
  let z := t*(a*b⁻¹)*t⁻¹
  have e₁ : z*g = t*(a*d) := by unfold z; rw [← eq,← r]; group
  have e₂ : z⁻¹*g = t*(b*c) := by unfold z; rw [← eq,← l]; group
  have nz : z ≠ 1 := by
    intro hz
    rw [hz,one_mul,← eq,← r] at e₁
    exact ne (mul_right_cancel (mul_left_cancel e₁.symm))
  rcases peak z (h t ht a ha ay b hb by') nz with miss|miss
  · exact (miss (e₁.symm ▸ mul_mem_mul ht (mul_mem_mul ha hd))).elim
  exact (miss (e₂.symm ▸ mul_mem_mul ht (mul_mem_mul hb hc))).elim

theorem peak_descends (h : RatioBound A y n H) (hy : y ∈ A)
    (peak : LocalPeak H ((rowSteps A y)^n*(A*B)) g)
    (bad : ¬ SingleSource ((rowSteps A y)^n) A B g)
    (m : ℕ) (le : m ≤ n) (hg : g ∈ rowSteps A y ^ m * (A*B)) : g ∈ A*B := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    obtain ⟨t,ht,p,hp,rfl⟩ := mem_mul.mp hg
    obtain ⟨b,hb,rfl⟩ := peak_in_row h peak bad
      (prolong_power (row_step_one hy) le ht) hp rfl
    rw [pow_succ] at ht
    obtain ⟨x,hx,u,hu,rfl⟩ := mem_mul.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact ih (by omega) (mem_mul.mpr
      ⟨x,hx,a*b,mul_mem_mul ha hb,by simp only [mul_assoc,inv_mul_cancel_left]⟩)

theorem peak_forces_return (hy : y ∈ A) (hg : g ∈ {y}*B)
    (bad : ¬ SingleSource ((rowSteps A y)^(#B-1)) A B g) :
    ∃ x ∈ rowSteps A y, x ≠ 1 ∧ x⁻¹ ∈ rowSteps A y ^ (#B-1) := by
  rw [← card_singleton_mul y B]
  apply forced_return (row_step_one hy) hg
  rw [card_singleton_mul]
  intro p hp
  obtain ⟨mp,x,mx,eq⟩ := mem_reach.mp hp
  have multi : Multiple A B p := by
    by_contra hn
    have sub : ({y} : Finset G) ⊆ A := singleton_subset_iff.mpr hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp mp
    exact bad ⟨x,mx,a*b,mul_mem_mul (sub ha) hb,hn,eq⟩
  obtain ⟨a,ha,c,hc,b,hb,d,hd,ne,l,r⟩ := multi
  have step (z w : G) (mz : z ∈ A) (mw : w ∈ B) (zy : z ≠ y) (e : z*w = p) :
      ∃ t ∈ rowSteps A y, t ≠ 1 ∧ t⁻¹*p ∈ {y}*B := by
    refine ⟨z*y⁻¹,row_step mz,fun h => zy (mul_inv_eq_one.mp h),?_⟩
    rw [← e,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
    exact mul_mem_mul (mem_singleton_self _) mw
  by_cases same : a = y
  · exact step b d hb hd (same ▸ ne.symm) r
  exact step a c ha hc same l

theorem peak_single (h2 : HasUniqueNProd 2 G) (hy : y ∈ A)
    (h : RatioBound A y (#B-1) H)
    (hg : g ∈ (rowSteps A y)^(#B-1)*(A*B))
    (peak : LocalPeak H ((rowSteps A y)^(#B-1)*(A*B)) g) :
    SingleSource ((rowSteps A y)^(#B-1)) A B g := by
  classical
  by_contra bad
  have mg := peak_descends h hy peak bad _ le_rfl hg
  have one := row_step_one hy
  obtain ⟨b,hb,eq⟩ := peak_in_row h peak bad (keep_one one _) mg (one_mul _)
  have my : g ∈ {y}*B := mem_mul.mpr ⟨y,mem_singleton_self _,b,hb,eq⟩
  obtain ⟨x,hx,nx,bx⟩ := peak_forces_return hy my bad
  obtain ⟨z,hz,nz,ne,bz⟩ := other_return h2 one hx nx bx
  have inside : x*z⁻¹ ∈ H := by
    have h1 := keep_one one (#B-1)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have sub := h 1 h1 a ha (fun e => nx (by rw [e,mul_inv_cancel]))
      b hb (fun e => nz (by rw [e,mul_inv_cancel]))
    simpa only [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right,
      one_mul,inv_one,mul_one] using sub
  have help {x t : G} (mx : x ∈ rowSteps A y)
      (mt : t ∈ rowSteps A y ^ (#B-1)) :
      x*t*g ∈ rowSteps A y ^ (#B-1)*(A*B) := by
    have m : x*t ∈ rowSteps A y ^ (#B-1) * rowSteps A y := by
      rw [← pow_succ,pow_succ']
      exact mul_mem_mul mx mt
    obtain ⟨w,hw,u,hu,ew⟩ := mem_mul.mp m
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_mul.mpr ⟨w,hw,a*b,mul_mem_mul ha hb,by
      rw [← ew,← eq]; group⟩
  rcases peak _ inside (fun e => ne (mul_inv_eq_one.mp e)) with miss|miss
  · exact miss (help hx bz)
  rw [mul_inv_rev,inv_inv] at miss
  exact miss (help hz bx)

#print axioms row_step
#print axioms row_step_one
#print axioms peak_in_row
#print axioms peak_descends
#print axioms peak_forces_return
#print axioms peak_single

end Kourovka.«20.12»
