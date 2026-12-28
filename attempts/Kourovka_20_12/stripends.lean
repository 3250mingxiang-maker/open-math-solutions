/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import stripunique

/-!
# Kourovka 20.12. Two contributions from each change of membership along the axis
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

/-- The symmetric difference of D and gD. -/
def rim (g : G) (D : Finset G) := (D \ ({g}*D)) ∪ (({g}*D) \ D)

theorem mem_rim (h : p ∈ rim g D) :
    ∃ s ∈ ({1,g} : Finset G), ∃ c ∈ D, s*c = p ∧ UniqueMul {1,g} D s c := by
  rcases mem_union.mp h with m|m
  · obtain ⟨inD,out⟩ := mem_sdiff.mp m
    refine ⟨1,by simp,p,inD,by simp,?_⟩
    intro a b ha hb e
    rw [one_mul] at e
    rcases mem_insert.mp ha with h|h
    · subst a;exact ⟨rfl,by simpa using e⟩
    exact (out (mem_mul.mpr ⟨a,h,b,hb,e⟩)).elim
  obtain ⟨inD,out⟩ := mem_sdiff.mp m
  obtain ⟨s,hs,c,hc,rfl⟩ := mem_mul.mp inD
  rw [mem_singleton.mp hs] at out ⊢
  refine ⟨g,by simp,c,hc,rfl,?_⟩
  intro a b ha hb e
  rcases mem_insert.mp ha with h|h
  · subst a;rw [one_mul] at e
    exact (out (e ▸ hb)).elim
  rw [mem_singleton.mp h] at e ⊢
  exact ⟨rfl,mul_left_cancel e⟩

theorem rim_large (h2 : HasUniqueNProd 2 G) (ng : g ≠ 1) (ne : D.Nonempty) :
    2 ≤ #(rim g D) := by
  obtain ⟨a,ha,left⟩ := left_exit h2 ng ne
  obtain ⟨b,hb,right⟩ := left_exit h2 (inv_ne_one.mpr ng) ne
  rw [inv_inv] at right
  refine one_lt_card.mpr ⟨a,mem_union_left _ (mem_sdiff.mpr ⟨ha,?_⟩),g*b,
    mem_union_right _ (mem_sdiff.mpr ⟨mul_mem_mul (mem_singleton_self _) hb,right⟩),
    fun e => right (e ▸ ha)⟩
  intro h
  obtain ⟨s,hs,c,hc,rfl⟩ := mem_mul.mp h
  rw [mem_singleton.mp hs,inv_mul_cancel_left] at left
  exact left hc

omit [DecidableEq G] in
theorem InAxis.step (h : InAxis g D) (ha : a ∈ Subgroup.zpowers g) (hc : c ∈ D) :
    a*c ∈ Subgroup.zpowers g := (Subgroup.zpowers g).mul_mem ha (h _ hc)

theorem InAxis.rim (h : InAxis g D) : InAxis g (Kourovka.«20.12».rim g D) := by
  intro p hp
  obtain ⟨a,ha,c,hc,rfl,_⟩ := mem_rim hp
  exact h.step (axis_step ha) hc

/-- A band with an arbitrary finite set of left and right powers. -/
def stripBand (P : Finset G) (x : G) (D : Finset G) :=
  (P ×ˢ D).image (fun z => z.1*x*z.2)

theorem mem_stripBand : t ∈ stripBand P x D ↔ ∃ a ∈ P, ∃ c ∈ D, a*x*c = t := by
  simp [stripBand]
  exact ⟨fun ⟨a,b,⟨ha,hb⟩,e⟩ => ⟨a,ha,b,hb,e⟩,fun ⟨a,ha,b,hb,e⟩ => ⟨a,b,⟨ha,hb⟩,e⟩⟩

theorem Beyond.band_size (h : Beyond g x) (p : InAxis g P) (d : InAxis g D) :
    #(stripBand P x D) = #P * #D := by
  unfold stripBand
  rw [card_image_of_injOn,card_product]
  intro a ha b hb e
  obtain ⟨l,r⟩ := mem_product.mp ha
  obtain ⟨l',r'⟩ := mem_product.mp hb
  have k := h.flank (p _ l) (p _ l') (d _ r) (d _ r') e
  exact Prod.ext k.1 k.2

def stripFree (g x : G) (D : Finset G) :=
  stripBand {1,g} x⁻¹ D ∪ stripBand {1,g^2} x (rim g D)

theorem Beyond.strip_size (h : Beyond g x) (h2 : HasUniqueNProd 2 G) (d : InAxis g D) :
    #(stripFree g x D) = 2 * #D + 2 * #(rim g D) := by
  have p : InAxis g {1,g} := fun _ => axis_step
  have q : InAxis g {1,g^2} := fun _ => axis_pair
  unfold stripFree
  rw [card_union_of_disjoint,h.flip.band_size p d,h.band_size q d.rim,
    card_pair h.axis_ne.symm,card_pair (positive_power_ne h2 h.axis_ne (by decide : 0 < 2)).symm]
  apply disjoint_left.mpr
  intro t h₁ h₂
  obtain ⟨a,ha,r,hr,rfl⟩ := mem_stripBand.mp h₁
  obtain ⟨b,hb,s,hs,e⟩ := mem_stripBand.mp h₂
  exact h.sign h2 (q _ hb) (p _ ha) (d.rim _ hs) (d _ hr) e

theorem InAxis.located (d : InAxis g D) (m : t ∈ stripFree g x D) : Strip g x t := by
  rcases mem_union.mp m with m|m <;> obtain ⟨a,ha,c,hc,rfl⟩ := mem_stripBand.mp m
  · rcases mem_insert.mp ha with e|e
    · exact .inl ⟨0,by decide,c,d _ hc,by rw [e,pow_zero]⟩
    exact .inl ⟨1,by decide,c,d _ hc,by rw [mem_singleton.mp e,pow_one]⟩
  rcases mem_insert.mp ha with e|e
  · exact .inr ⟨0,.inl rfl,c,d.rim _ hc,by rw [e,pow_zero]⟩
  exact .inr ⟨2,.inr rfl,c,d.rim _ hc,by rw [mem_singleton.mp e]⟩

theorem Beyond.strip_single (h : Beyond g x) (h2 : HasUniqueNProd 2 G)
    (d : InAxis g D) (m : t ∈ stripFree g x D) :
    SingleAt (stripA g x) (stripB g x) D t := by
  rcases mem_union.mp m with m|m <;> obtain ⟨a,ha,c,hc,rfl⟩ := mem_stripBand.mp m
  · exact h.strip_negative h2 d ha hc
  obtain ⟨b,hb,z,hz,rfl,one⟩ := mem_rim hc
  exact h.strip_positive h2 d ha hb hz one

#print axioms mem_rim
#print axioms rim_large
#print axioms InAxis.step
#print axioms InAxis.rim
#print axioms mem_stripBand
#print axioms Beyond.band_size
#print axioms Beyond.strip_size
#print axioms InAxis.located
#print axioms Beyond.strip_single

end Kourovka.«20.12»
