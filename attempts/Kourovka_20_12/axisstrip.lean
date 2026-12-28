/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fivebound
public import relative_axis

/-!
# Kourovka 20.12. The four types of noncentral labels in the square case
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

omit [DecidableEq G] in
/-- Powers may flank either sign of x. Each of the resulting labels
determines its two exponents and the sign. -/
theorem Beyond.flank (h : Beyond g x) (ha : a ∈ Subgroup.zpowers g)
    (hb : b ∈ Subgroup.zpowers g) (hc : c ∈ Subgroup.zpowers g) (hd : d ∈ Subgroup.zpowers g)
    (e : a*x*c = b*x*d) : a = b ∧ c = d := by
  let M := Subgroup.zpowers g
  have v : x*c = a⁻¹*b*(x*d) := by
    calc
      x*c = a⁻¹*(a*x*c) := by group
      _ = _ := by rw [e];group
  have cd := h.parallel hc (M.mul_mem (M.inv_mem ha) hb) hd M.one_mem v (one_mul _).symm
  rw [cd] at e
  exact ⟨mul_right_cancel (mul_right_cancel e),cd⟩

theorem Beyond.sign (h : Beyond g x) (h2 : HasUniqueNProd 2 G)
    (ha : a ∈ Subgroup.zpowers g) (hb : b ∈ Subgroup.zpowers g)
    (hc : c ∈ Subgroup.zpowers g) (hd : d ∈ Subgroup.zpowers g) :
    a*x*c ≠ b*x⁻¹*d := by
  intro e
  let M := Subgroup.zpowers g
  have v : x*c = a⁻¹*b*(x⁻¹*d) := by
    calc
      x*c = a⁻¹*(a*x*c) := by group
      _ = _ := by rw [e];group
  exact h.opposite h2 hc (M.mul_mem (M.inv_mem ha) hb) M.one_mem hd v (by group)

omit [DecidableEq G] in
theorem Beyond.exterior (h : Beyond g x) (ha : a ∈ Subgroup.zpowers g)
    (hc : c ∈ Subgroup.zpowers g) : a*x*c ∉ Subgroup.zpowers g := by
  intro e
  let M := Subgroup.zpowers g
  have k := M.mul_mem (M.inv_mem ha) (M.mul_mem e (M.inv_mem hc))
  rw [mul_inv_cancel_right,inv_mul_cancel_left] at k
  exact h.off k

/-- This predicate deliberately keeps all cyclic translates on the
right, so the comparison lemma applies to every finite subset. -/
def Strip (g x p : G) : Prop :=
  (∃ i : ℕ, i ≤ 1 ∧ ∃ c ∈ Subgroup.zpowers g, p = g^i*x⁻¹*c) ∨
  (∃ i : ℕ, (i = 0 ∨ i = 2) ∧ ∃ c ∈ Subgroup.zpowers g, p = g^i*x*c)

omit [DecidableEq G] in
theorem Strip.off (hs : Strip g x p) (h : Beyond g x) : p ∉ Subgroup.zpowers g := by
  rcases hs with ⟨i,_,c,hc,rfl⟩|⟨i,_,c,hc,rfl⟩
  · exact h.flip.exterior ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers _) _) hc
  exact h.exterior ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers _) _) hc

/-- A displacement of one or two prescribes the initial point. -/
theorem Strip.double (h₁ : Strip g x p) (h₂ : Strip g x (g^m*p)) (hm : 0 < m)
    (h2 : HasUniqueNProd 2 G) (h : Beyond g x) :
    (m = 1 ∧ x*p ∈ Subgroup.zpowers g) ∨ (m = 2 ∧ x⁻¹*p ∈ Subgroup.zpowers g) := by
  have ng : g ≠ 1 := by
    intro e
    apply h
    exact PowerRatio.mem (m := 2) (n := 2) (.inl (by simp [e])) (by decide) (by decide)
  have pw (i : ℕ) : g^i ∈ Subgroup.zpowers g :=
    (Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers _) _
  rcases h₁ with ⟨i,hi,c,hc,rfl⟩|⟨i,hi,c,hc,rfl⟩ <;>
    rcases h₂ with ⟨j,hj,d,hd,e⟩|⟨j,hj,d,hd,e⟩ <;>
      rw [← mul_assoc,← mul_assoc,← pow_add] at e
  · have u := powers_equal h2 ng (h.flip.flank (pw _) (pw _) hc hd e).1
    have z : i = 0 := by omega
    exact .inl ⟨by omega,by simpa [z] using hc⟩
  · exact (h.sign h2 (pw _) (pw _) hd hc e.symm).elim
  · exact (h.sign h2 (pw _) (pw _) hc hd e).elim
  have u := powers_equal h2 ng (h.flank (pw _) (pw _) hc hd e).1
  have z : i = 0 := by omega
  exact .inr ⟨by omega,by simpa [z] using hc⟩

theorem Strip.step (h₁ : Strip g x p) (h₂ : Strip g x (g*p))
    (h2 : HasUniqueNProd 2 G) (h : Beyond g x) : x*p ∈ Subgroup.zpowers g := by
  rcases h₁.double (m := 1) (by simpa using h₂) (by decide) h2 h with l|r
  · exact l.2
  exact (by omega : False).elim

theorem Strip.jump (h₁ : Strip g x p) (h₂ : Strip g x (g^2*p))
    (h2 : HasUniqueNProd 2 G) (h : Beyond g x) : x⁻¹*p ∈ Subgroup.zpowers g := by
  rcases h₁.double h₂ (by decide) h2 h with l|r
  · exact (by omega : False).elim
  exact r.2

#print axioms Beyond.flank
#print axioms Beyond.sign
#print axioms Beyond.exterior
#print axioms Strip.off
#print axioms Strip.double
#print axioms Strip.step
#print axioms Strip.jump

end Kourovka.«20.12»
