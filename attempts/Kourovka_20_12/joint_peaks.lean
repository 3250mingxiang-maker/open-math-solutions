/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import shift_absorption

/-!
# Kourovka 20.12. Simultaneous local extreme points in nested directions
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


variable {J : Subgroup G}

def ActsInside (J H : Subgroup G) : Prop :=
  ∀ z ∈ J, ∀ d ∈ H, z*d*z⁻¹ ∈ H

theorem LocalPeak.at_source (peak : LocalPeak H (Z*P) (z*p)) (hz : z ∈ Z)
    (norm : ∀ d ∈ H, z*d*z⁻¹ ∈ H) : LocalPeak H P p := by
  intro d hd ne
  have hn : z*d*z⁻¹ ≠ 1 := by
    intro eq
    apply ne
    calc
      d = z⁻¹ * (z*d*z⁻¹) * z := by group
      _ = 1 := by rw [eq]; simp
  rcases peak _ (norm _ hd) hn with up|dn
  · left
    exact fun m => up (mem_mul.mpr ⟨z,hz,d*p,m,by group⟩)
  right
  exact fun m => dn (mem_mul.mpr ⟨z,hz,d⁻¹*p,m,by group⟩)

/-- The first padding removes the nonpeaks along J. The second removes
nonpeaks along H even if some of the directions do not commute. -/
theorem joint_peaks (h2 : HasUniqueNProd 2 G) (h : SupportsShifts H)
    (j : SupportsShifts J) (norm : ActsInside J H) (P : Finset G) :
    ∃ X : Finset G, X.Nonempty ∧
      Absorbs X P (fun p => LocalPeak J P p ∧ LocalPeak H P p) := by
  obtain ⟨Z,hz,sz,first⟩ := j.absorption h2 P
  obtain ⟨W,hw,_,second⟩ := h.absorption h2 (Z*P)
  refine ⟨W*Z,hw.mul hz,?_⟩
  intro x hx p hp
  obtain ⟨w,mw,z,mz,rfl⟩ := mem_mul.mp hx
  obtain ⟨v,mv,q,mq,peak,eq⟩ := second w mw _ (mul_mem_mul mz hp)
  obtain ⟨t,mt,a,ma,rfl⟩ := mem_mul.mp mq
  obtain ⟨s,ms,b,mb,top,e⟩ := first t mt a ma
  rw [← e] at peak eq
  exact ⟨v*s,mul_mem_mul mv ms,b,mb,⟨top,peak.at_source ms (norm _ (sz _ ms))⟩,
    by rw [mul_assoc,eq,mul_assoc]⟩

theorem LocalPeak.same (peak : LocalPeak H (A*B) p)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B)
    (eq : a*b = p) (eq' : c*d = p) (sub : c*a⁻¹ ∈ H) : c = a := by
  by_contra ne
  rcases peak (c*a⁻¹) sub (fun e => ne (mul_inv_eq_one.mp e)) with up|dn
  · apply up
    rw [← eq,mul_assoc,inv_mul_cancel_left]
    exact mul_mem_mul hc hb
  apply dn
  rw [← eq',mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  exact mul_mem_mul ha hd

theorem joint_product (norm : ActsInside J H) (left : ∀ t ∈ T, t ∈ J)
    (right : ∀ a ∈ A, ∀ b ∈ A, a*b⁻¹ ∈ H)
    (first : LocalPeak J (T*A*B) p) (second : LocalPeak H (T*A*B) p) :
    ¬ Multiple (T*A) B p := by
  rintro ⟨u,hu,b,hb,v,hv,d,hd,ne,e,f⟩
  obtain ⟨s,hs,a,ha,rfl⟩ := mem_mul.mp hu
  obtain ⟨t,ht,c,hc,rfl⟩ := mem_mul.mp hv
  have hst := J.mul_mem (left _ ht) (J.inv_mem (left _ hs))
  rw [mul_assoc s] at e
  rw [mul_assoc t] at f
  rw [mul_assoc T] at first
  have same := first.same hs (mul_mem_mul ha hb) ht (mul_mem_mul hc hd) e f hst
  subst t
  apply ne
  rw [← mul_assoc] at e f
  exact (second.same (mul_mem_mul hs ha) hb (mul_mem_mul hs hc) hd e f
    (by rw [show s*c*(s*a)⁻¹ = s*(c*a⁻¹)*s⁻¹ by group]; exact norm s (left s hs) _ (right c hc a ha))).symm

#print axioms LocalPeak.at_source
#print axioms joint_peaks
#print axioms LocalPeak.same
#print axioms joint_product

end Kourovka.«20.12»
