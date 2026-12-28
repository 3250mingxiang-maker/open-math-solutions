/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fork_tones

/-!
# Kourovka 20.12. Disjoint contributions of the two colors on each side
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

def tint (z : G) (P Q : Finset G) := P ∪ ({z⁻¹} : Finset G)*Q

theorem mem_tint : t ∈ tint z P Q ↔ t ∈ P ∨ z*t ∈ Q := by
  rw [tint,mem_union]
  apply or_congr_right
  constructor
  · intro k
    obtain ⟨i,hi,j,hj,e⟩ := mem_mul.mp k
    rw [mem_singleton.mp hi] at e
    rwa [← e,mul_inv_cancel_left]
  exact fun h => mem_mul.mpr ⟨_,mem_singleton_self _,_,h,inv_mul_cancel_left _ _⟩

theorem tint_split (P Q S U : Finset G) (z v : G) :
    tint z (P ∪ band S v) (Q ∪ band U v) = tint z P Q ∪ band (tint z S U) v := by
  have e : band (S ∪ ({z⁻¹} : Finset G)*U) v = band S v ∪ band (({z⁻¹} : Finset G)*U) v :=
    image_union _ _
  rw [tint,tint,tint,mul_union,mul_band,e]
  ext t
  simp only [mem_union]
  tauto

theorem tint_balance {f : G → ℕ} (h : Toggles x y (P ∪ Q) f)
    (p : ∀ a ∈ P, f a = f 1) (q : ∀ a ∈ Q, f a + f 1 = 1) (hz : z ∈ ({x,y} : Finset G)) :
    #(tint z P Q) + #(tint z Q P) ≤ #(({1,z⁻¹} : Finset G)*(P ∪ Q)) := by
  have d : Disjoint (tint z P Q) (tint z Q P) := by
    apply disjoint_left.mpr
    intro t ht kt
    rcases mem_tint.mp ht with a|a <;> rcases mem_tint.mp kt with b|b
    · have l := p t a
      have r := q t b
      omega
    · have e := h _ (mem_union_left _ a) _ hz (mem_union_left _ b)
      rw [p _ a,p _ b] at e
      omega
    · have e := h _ (mem_union_right _ b) _ hz (mem_union_right _ a)
      have k := q _ a
      have j := q _ b
      omega
    have l := q _ a
    have r := p _ b
    omega
  rw [← card_union_of_disjoint d]
  apply card_le_card
  intro t ht
  rcases mem_union.mp ht with k|k <;> rcases mem_tint.mp k with l|l
  · exact mem_mul.mpr ⟨1,by simp,_,mem_union_left _ l,one_mul _⟩
  · exact mem_mul.mpr ⟨z⁻¹,by simp,_,mem_union_right _ l,inv_mul_cancel_left _ _⟩
  · exact mem_mul.mpr ⟨1,by simp,_,mem_union_right _ l,one_mul _⟩
  exact mem_mul.mpr ⟨z⁻¹,by simp,_,mem_union_left _ l,inv_mul_cancel_left _ _⟩

theorem Fork.keep_gap (h : Fork x y u v C) (hz : z ∈ ({x,y} : Finset G)) :
    #(({1,z⁻¹} : Finset G)*mixedInputs x y u C) + 1 ≤
      #(({1,z⁻¹} : Finset G)*(({1,x,y} : Finset G)*C)) := by
  let T := mixedInputs x y u C
  let U := ({1,x,y} : Finset G)*C
  have k := mem_tied.mp h.tie
  have sub : T ⊆ U := sdiff_subset
  have lost : x*v ∉ ({1,z⁻¹} : Finset G)*T := by
    intro r
    obtain ⟨i,hi,j,hj,l⟩ := mem_mul.mp r
    have out : j ≠ x*v := fun e => (mem_sdiff.mp hj).2 (e ▸ h.tie)
    rcases mem_insert.mp hz with e|e
    · rw [e] at hi
      exact out (k.2.1 (show i ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) by
        simp only [mem_insert,mem_singleton] at hi ⊢;tauto)
        (sub hj) (l.trans (one_mul _).symm)).2
    rw [mem_singleton.mp e] at hi
    have r : u*i ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G) := by
      rcases mem_insert.mp hi with b|b
      · rw [b,mul_one];simp
      rw [mem_singleton.mp b];simp
    exact out (k.2.2 r (sub hj) (by rw [mul_assoc,l])).2
  have incl : insert (x*v) (({1,z⁻¹} : Finset G)*T) ⊆ ({1,z⁻¹} : Finset G)*U :=
    insert_subset_iff.mpr ⟨mem_mul.mpr ⟨1,by simp,_,double_sub k.1,one_mul _⟩,
      mul_subset_mul_left sub⟩
  have n := card_le_card incl
  rw [card_insert_of_notMem lost] at n
  exact n

def tones (z x y v : G) :=
  #(tint z (paleInputs x y v) (darkInputs x y v)) +
    #(tint z (darkInputs x y v) (paleInputs x y v))

theorem Fork.low_tones (h : Fork x y u v (forkThree x y v))
    (big : 35 ≤ #(fiveGrid x y * forkThree x y v) + #(fiveGrid y x * forkThree x y v)) :
    tones x x y v ≤ 16 ∧ tones y x y v ≤ 17 := by
  obtain ⟨wide,high⟩ := h.large big
  obtain ⟨f,k,p,q⟩ := h.painting wide high.ge
  rw [fork_inputs_split] at k
  have cost (z : G) (hz : z ∈ ({x,y} : Finset G)) :
      tones z x y v + 1 ≤ #(({1,z⁻¹} : Finset G)*(({1,x,y} : Finset G)*forkThree x y v)) := by
    have n := h.keep_gap hz
    rw [h.inputList high.ge,fork_inputs_split] at n
    exact (Nat.add_le_add_right (tint_balance k p q hz) 1).trans n
  have a := cost x (by simp)
  have b := cost y (by simp)
  have e : ({1,x,y} : Finset G) = {1,y,x} := by ext;simp [or_comm]
  rw [left_grid_eq,wide] at a
  rw [e,left_grid_eq,high] at b
  omega

#print axioms mem_tint
#print axioms tint_split
#print axioms tint_balance
#print axioms Fork.keep_gap
#print axioms Fork.low_tones

end Kourovka.«20.12»
