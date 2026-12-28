/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import contact_projection

/-!
# Kourovka 20.12. Intervals for the stabilizers of cyclic coset actions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem foelner_from_powers (g : G) (power : ∀ a : G, ∃ i : ℤ, g^i = a)
    (inj : Function.Injective (fun i : ℕ => g^i)) : LeftFoelner G := by
  choose e he using power
  intro K r
  let m := K.sup (fun a => (e a).natAbs)
  let n := r*(2*m)
  let f := fun i : ℕ => g^i
  let T := (range (n+1)).image f
  have cnt : #T = n+1 := by unfold T;rw [card_image_of_injective _ inj,card_range]
  refine ⟨T,card_pos.mp (by omega),?_⟩
  let U := Icc (-(m:ℤ)) ((m:ℤ)+n)
  have sub : K*T ⊆ U.image (fun i : ℤ => g^i) := by
    intro t ht
    obtain ⟨k,hk,w,hw,rfl⟩ := mem_mul.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have a : (e k).natAbs ≤ m := le_sup (f := fun a => (e a).natAbs) hk
    have b : j < n+1 := mem_range.mp hj
    exact mem_image.mpr ⟨e k+j,mem_Icc.mpr (by omega),by rw [zpow_add,he,zpow_natCast]⟩
  have sz : #U = 2*m + n + 1 := by unfold U; rw [Int.card_Icc];omega
  rw [cnt]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left r ((card_le_card sub).trans card_image_le))
  rw [sz]
  nlinarith [show n = r*(2*m) from rfl]

theorem cyclic_foelner (h2 : HasUniqueNProd 2 G) (g : G) :
    LeftFoelner (Subgroup.zpowers g) := by
  let J := Subgroup.zpowers g
  let z : J := ⟨g,Subgroup.mem_zpowers g⟩
  have all : ∀ a : J, ∃ n : ℤ, z^n = a := by
    intro a
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    exact ⟨n,Subtype.ext (by rw [Subgroup.coe_zpow];exact hn)⟩
  by_cases h : g = 1
  · have e : z = 1 := Subtype.ext h
    intro K r
    refine ⟨1,⟨1,mem_singleton_self _⟩,?_⟩
    have s : K ⊆ (1 : Finset J) := by
      intro a _
      obtain ⟨n,rfl⟩ := all a
      simp [e]
    rw [mul_one]
    have h := card_le_card s
    have k : #(1 : Finset J) = 1 := card_singleton _
    rw [k] at h ⊢
    nlinarith
  apply foelner_from_powers z all
  intro i j hij
  apply powers_equal h2 h
  simpa only [Subgroup.coe_pow] using congrArg (fun t : J => (t:G)) hij

theorem CommonOutputs.cycles (d : CommonOutputs L R T D) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) (h2 : HasUniqueNProd 2 G) (g : G) :
    #(sites (Subgroup.zpowers g) D⁻¹) ≤ #(sites (Subgroup.zpowers g) T⁻¹) :=
  d.sites_le pr eq sep (cyclic_foelner h2 g)

#print axioms foelner_from_powers
#print axioms cyclic_foelner
#print axioms CommonOutputs.cycles

end Kourovka.«20.12»
