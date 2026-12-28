/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import signed_shifts

/-!
# Kourovka 20.12. A stable fiber contains both of the specified neighbors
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


def sources (W P : Finset G) (g : G) : Finset G :=
  P.filter (fun p => g*p⁻¹ ∈ W)

theorem mem_sources : p ∈ sources W P g ↔ p ∈ P ∧ ∃ w ∈ W, w*p = g := by
  rw [sources,mem_filter]
  constructor
  · exact fun h => ⟨h.1,_,h.2,inv_mul_cancel_right _ _⟩
  rintro ⟨hp,w,hw,rfl⟩
  exact ⟨hp,by simpa using hw⟩

theorem sources_child (hz : z ∈ Z) :
    sources W P (z⁻¹*g) ⊆ sources (Z*W) P g := by
  intro p h
  obtain ⟨hp,w,hw,e⟩ := mem_sources.mp h
  exact mem_sources.mpr ⟨hp,_,mul_mem_mul hz hw,by rw [mul_assoc,e,mul_inv_cancel_left]⟩

def StableFiber (Z W P : Finset G) (g : G) : Prop :=
  ∀ z ∈ Z, (sources W P (z⁻¹*g)).Nonempty →
    sources W P (z⁻¹*g) = sources (Z*W) P g

/-- A step in the outer set gives the opposite step in the inner set. -/
theorem StableFiber.both (st : StableFiber Z W P g)
    (hz : z ∈ Z) (hw : w ∈ W) (hp : p ∈ P) (e : z*w*p = g)
    (up : d*p ∈ P) (dn : d⁻¹*p ∈ P) (move : z*(w*d*w⁻¹) ∈ Z) :
    d*p ∈ sources (Z*W) P g ∧ d⁻¹*p ∈ sources (Z*W) P g := by
  subst g
  have low : d⁻¹*p ∈ sources W P ((z*(w*d*w⁻¹))⁻¹*(z*w*p)) :=
    mem_sources.mpr ⟨dn,w,hw,by group⟩
  have old : p ∈ sources (Z*W) P (z*w*p) :=
    mem_sources.mpr ⟨hp,_,mul_mem_mul hz hw,rfl⟩
  have recover := st _ move ⟨_,low⟩
  rw [← recover] at old
  obtain ⟨_,t,ht,eq⟩ := mem_sources.mp old
  have same : t = w*d⁻¹ := mul_right_cancel (eq.trans (show _ = w*d⁻¹*p by group))
  exact ⟨mem_sources.mpr ⟨up,_,mul_mem_mul hz ht,by rw [same]; group⟩,
    sources_child move low⟩

/-- Each peak in the stable fiber is also a peak in the original set. -/
theorem StableFiber.lift (st : StableFiber Z W P g)
    (move : SignedShifts Z (conjList W (peakDirections P H)))
    (m : p ∈ sources (Z*W) P g) (peak : LocalPeak H (sources (Z*W) P g) p) :
    LocalPeak H P p := by
  obtain ⟨hp,x,hx,e⟩ := mem_sources.mp m
  obtain ⟨z,hz,w,hw,rfl⟩ := mem_mul.mp hx
  intro d hd ne
  by_contra miss
  unfold Gap at miss
  push Not at miss
  have both : d*p ∈ sources (Z*W) P g ∧ d⁻¹*p ∈ sources (Z*W) P g := by
    rcases move z hz _ (mem_conjList hw (peakDirections_mem hd hp miss.1)) with a|b
    · exact st.both hz hw hp e miss.1 miss.2 a
    rw [show (w*d*w⁻¹)⁻¹ = w*d⁻¹*w⁻¹ by group] at b
    have h := st.both hz hw hp e miss.2 (by simpa using miss.1) b
    simpa using h.symm
  exact (peak d hd ne).elim (fun f => f both.1) (fun f => f both.2)

#print axioms mem_sources
#print axioms sources_child
#print axioms StableFiber.both
#print axioms StableFiber.lift

end Kourovka.«20.12»
