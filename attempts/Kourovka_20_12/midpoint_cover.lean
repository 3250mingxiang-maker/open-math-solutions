/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relative_powers

/-!
# Kourovka 20.12. Absorbing all nonextreme labels simultaneously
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

/-- Only the commutations inside the specified subgroup are used. -/
def AbelianInside (H : Subgroup G) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x*y = y*x

/-- Multiplying by Z on the left allows every label in R to be replaced
by a good one, without changing the product. -/
def Absorbs (Z R : Finset G) (good : G → Prop) : Prop :=
  ∀ z ∈ Z, ∀ p ∈ R, ∃ w ∈ Z, ∃ q ∈ R, good q ∧ w*q = z*p

theorem midpoint_absorbs (h2 : HasUniqueNProd 2 G) {good : G → Prop}
    (comm : ∀ a ∈ R, ∀ b ∈ R, a*b = b*a)
    (mid : ∀ p ∈ R, ¬ good p → ∃ q ∈ R, ∃ r ∈ R, q ≠ p ∧ q*r = p*p) :
    Absorbs (R^(#R)) R good := by
  intro z hz p hp
  have un : ∀ a ∈ R, ∀ r ∈ R, ¬ good r → ¬ UniqueMul R R a r := by
    intro a ha r hr bad uniq
    have eq := (uniq hr ha (comm r hr a ha)).1
    subst a
    obtain ⟨q,hq,t,ht,ne,e⟩ := mid r hr bad
    exact ne (uniq hq ht e).1
  have hn : (reach R R #R (z*p)).Nonempty :=
    ⟨p,mem_reach.mpr ⟨hp,z,hz,rfl⟩⟩
  by_contra missing
  have all : ∀ r ∈ reach R R #R (z*p), ¬ good r := by
    intro r hr h
    obtain ⟨m,w,mw,e⟩ := mem_reach.mp hr
    exact missing ⟨w,mw,r,m,h,e⟩
  exact (Nat.not_lt_of_ge (card_le_card (filter_subset _ _))) (reach_growth h2 comm un hn all)

theorem Absorbs.left {good : G → Prop} (h : Absorbs Z R good) (W : Finset G) :
    Absorbs (W*Z) R good := by
  intro z hz p hp
  obtain ⟨w,hw,t,ht,rfl⟩ := mem_mul.mp hz
  obtain ⟨u,hu,q,hq,g,e⟩ := h t ht p hp
  exact ⟨w*u,mul_mem_mul hw hu,q,hq,g,by rw [mul_assoc,e,mul_assoc]⟩

theorem Absorbs.right {good : G → Prop} (h : Absorbs Z R good)
    (comm : ∀ a ∈ Z, ∀ b ∈ W, a*b = b*a) :
    Absorbs (Z*W) R good := by
  intro z hz p hp
  obtain ⟨w,hw,t,ht,rfl⟩ := mem_mul.mp hz
  obtain ⟨u,hu,q,hq,g,e⟩ := h w hw p hp
  exact ⟨u*t,mul_mem_mul hu ht,q,hq,g,by rw [comm u hu t ht,mul_assoc,e,comm w hw t ht,mul_assoc]⟩

theorem inside_power (sub : ∀ x ∈ R, x ∈ H) (n : ℕ) :
    ∀ x ∈ R^n, x ∈ H := by
  induction n with
  | zero =>
    intro x h
    rw [pow_zero,Finset.mem_one] at h
    exact h ▸ H.one_mem
  | succ n ih =>
    intro x h
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
    exact H.mul_mem (ih a ha) (sub b hb)

/-- One common padding can be used for arbitrarily many finite sets
in the same abelian subgroup, with independent good-label tests. -/
theorem simultaneous_absorption (h2 : HasUniqueNProd 2 G) (comm : AbelianInside H)
    (labels : G → Finset G) (good : G → G → Prop) (Y : Finset G)
    (sub : ∀ y, ∀ x ∈ labels y, x ∈ H)
    (mid : ∀ y, ∀ p ∈ labels y, ¬ good y p →
      ∃ q ∈ labels y, ∃ r ∈ labels y, q ≠ p ∧ q*r = p*p) :
    ∃ Z : Finset G, Z.Nonempty ∧ (∀ z ∈ Z, z ∈ H) ∧
      ∀ y ∈ Y, Absorbs Z (labels y) (good y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨{1},by simp,by simp,by simp⟩
  | @insert i Y _ ih =>
    obtain ⟨Z,hz,sz,az⟩ := ih
    let W := (labels i)^(#(labels i))
    have hw : W.Nonempty := by
      by_cases hn : (labels i).Nonempty
      · exact hn.pow
      rw [not_nonempty_iff_eq_empty] at hn
      simp [W,hn]
    have sw : ∀ w ∈ W, w ∈ H := inside_power (sub i) _
    have aw : Absorbs W (labels i) (good i) :=
      midpoint_absorbs h2 (fun a ha b hb => comm a (sub i a ha) b (sub i b hb)) (mid i)
    refine ⟨Z*W,hz.mul hw,?_,?_⟩
    · intro g hg
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
      exact H.mul_mem (sz a ha) (sw b hb)
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact aw.left Z
    exact (az j h).right (fun a ha b hb => comm a (sz a ha) b (sw b hb))

#print axioms midpoint_absorbs
#print axioms Absorbs.left
#print axioms Absorbs.right
#print axioms inside_power
#print axioms simultaneous_absorption

end Kourovka.«20.12»
