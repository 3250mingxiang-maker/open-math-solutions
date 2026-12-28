/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import stripcost

/-!
# Kourovka 20.12. Reading the triples over a single cyclic coset
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

def InAxis (g : G) (D : Finset G) := ∀ d ∈ D, d ∈ Subgroup.zpowers g

omit [DecidableEq G] in
theorem Beyond.axis_ne (h : Beyond g x) : g ≠ 1 := by
  intro e
  apply h
  exact PowerRatio.mem (m := 2) (n := 2) (.inl (by simp [e])) (by decide) (by decide)

theorem axis_pair (h : a ∈ ({1,g^n} : Finset G)) : a ∈ Subgroup.zpowers g := by
  rcases mem_insert.mp h with rfl|m
  · exact (Subgroup.zpowers g).one_mem
  rw [mem_singleton.mp m]
  exact (Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers _) _

theorem strip_class (hi : i ∈ stripA g x) (hj : j ∈ stripB g x) :
    i*j ∈ Subgroup.zpowers g ∨
    (∃ r ∈ ({1,g} : Finset G), i = r*x⁻¹ ∧ j = 1) ∨
    (i ∈ ({1,g^2} : Finset G) ∧ ∃ s ∈ ({1,g} : Finset G), j = x*s) := by
  let M := Subgroup.zpowers g
  have p : g ∈ M := Subgroup.mem_zpowers _
  simp only [stripA,stripB,mem_insert,mem_singleton] at hi hj
  by_cases k : i = 1 ∨ i = g^2
  · rcases hj with e|e|e
    · left;rw [e,mul_one];exact axis_pair (by simpa using k : i ∈ ({1,g^2} : Finset G))
    · exact .inr (.inr ⟨by simpa using k,1,by simp,by simp [e]⟩)
    exact .inr (.inr ⟨by simpa using k,g,by simp,e⟩)
  obtain ⟨r,hr,e⟩ : ∃ r ∈ ({1,g} : Finset G), i = r*x⁻¹ := by
    rcases hi with e|e|e|e
    · exact (k (.inl e)).elim
    · exact ⟨1,by simp,by simp [e]⟩
    · exact (k (.inr e)).elim
    exact ⟨g,by simp,e⟩
  have f : r ∈ M := axis_pair (n := 1) (by simpa using hr)
  rcases hj with l|l|l
  · exact .inr (.inl ⟨_,hr,e,l⟩)
  · left;rw [e,l,inv_mul_cancel_right];exact f
  left;rw [e,l,← mul_assoc,inv_mul_cancel_right]
  exact M.mul_mem f p

theorem axis_step (h : a ∈ ({1,g} : Finset G)) : a ∈ Subgroup.zpowers g :=
  axis_pair (n := 1) (by simpa using h)

theorem Beyond.strip_negative (h : Beyond g x) (h2 : HasUniqueNProd 2 G)
    (sub : InAxis g D) (ha : a ∈ ({1,g} : Finset G)) (hc : c ∈ D) :
    SingleAt (stripA g x) (stripB g x) D (a*x⁻¹*c) := by
  have ia := axis_step ha
  have ic := sub _ hc
  have ax : a*x⁻¹ ∈ stripA g x := by
    rcases mem_insert.mp ha with e|e
    · simp [e,stripA]
    simp [mem_singleton.mp e,stripA]
  refine ⟨_,ax,1,by simp [stripB],c,hc,by rw [mul_one],?_⟩
  intro i hi j hj d hd eq
  have id := sub _ hd
  rcases strip_class hi hj with r|⟨b,hb,u,v⟩|⟨ib,k,hk,u⟩
  · exact (h.flip.exterior ia ic (eq ▸ (Subgroup.zpowers g).mul_mem r id)).elim
  · rw [u,v,mul_one] at eq
    obtain ⟨s,t⟩ := h.flip.flank (axis_step hb) ia id ic eq
    exact ⟨by rw [u,s],v,t⟩
  rw [u,← mul_assoc,mul_assoc (i*x)] at eq
  exact (h.sign h2 (axis_pair ib) ia ((Subgroup.zpowers g).mul_mem (axis_step hk) id) ic eq).elim

theorem Beyond.strip_positive (h : Beyond g x) (h2 : HasUniqueNProd 2 G) (sub : InAxis g D)
    (ha : a ∈ ({1,g^2} : Finset G)) (hb : b ∈ ({1,g} : Finset G)) (hc : c ∈ D)
    (one : UniqueMul {1,g} D b c) : SingleAt (stripA g x) (stripB g x) D (a*x*(b*c)) := by
  have ia := axis_pair ha
  have ic := (Subgroup.zpowers g).mul_mem (axis_step hb) (sub _ hc)
  have ax : a ∈ stripA g x := by
    rcases mem_insert.mp ha with e|e
    · simp [e,stripA]
    simp [mem_singleton.mp e,stripA]
  have bx : x*b ∈ stripB g x := by
    rcases mem_insert.mp hb with e|e
    · simp [e,stripB]
    simp [mem_singleton.mp e,stripB]
  refine ⟨_,ax,_,bx,c,hc,by simp only [mul_assoc],?_⟩
  intro i hi j hj d hd eq
  have id := sub _ hd
  rcases strip_class hi hj with r|⟨t,ht,u,v⟩|⟨ib,k,hk,u⟩
  · exact (h.exterior ia ic (eq ▸ (Subgroup.zpowers g).mul_mem r id)).elim
  · rw [u,v,mul_one] at eq
    exact (h.sign h2 ia (axis_step ht) ic id eq.symm).elim
  rw [u,← mul_assoc,mul_assoc (i*x)] at eq
  obtain ⟨e,f⟩ := h.flank (axis_pair ib) ia ((Subgroup.zpowers g).mul_mem (axis_step hk) id) ic eq
  obtain ⟨k',d'⟩ := one hk hd f
  exact ⟨e,by rw [u,k'],d'⟩

#print axioms Beyond.axis_ne
#print axioms axis_pair
#print axioms strip_class
#print axioms axis_step
#print axioms Beyond.strip_negative
#print axioms Beyond.strip_positive

end Kourovka.«20.12»
