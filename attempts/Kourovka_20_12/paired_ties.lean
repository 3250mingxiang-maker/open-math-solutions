/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import parallel_inputs

/-!
# Kourovka 20.12. Two different missing directions require three ties
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem reverse_index (h : a ∈ C) (hb : b ∈ B) (e : b*a = t) :
    a⁻¹ ∈ rowSet C⁻¹ B⁻¹ t⁻¹ :=
  mem_rowSet.mpr ⟨inv_mem_inv h,b⁻¹,inv_mem_inv hb,by rw [← e,mul_inv_rev]⟩

theorem Aligned.order (d : Aligned x y u v C)
    (ha : a ∈ ({1,v} : Finset G)) (hb : b ∈ ({1,v} : Finset G)) (ab : a ≠ b) :
    Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹
      (x*a)⁻¹ (x*b)⁻¹ ∧
    ThinTable C⁻¹ ({1,x,y} : Finset G)⁻¹ (x*a)⁻¹ (x*b)⁻¹ := by
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · contradiction
  · rw [mul_one];exact ⟨d.rev,d.thin⟩
  · rw [mul_one];exact ⟨d.rev.symm,d.thin.swap⟩
  contradiction

theorem Aligned.third_tie (d : Aligned x y u v C) (ha : a ∈ ({1,v} : Finset G))
    (hb : b ∈ ({1,v} : Finset G)) (ht : t ∈ tiedEnds x y u C)
    (ea : y*a = t) (eb : x*(y⁻¹*x*b) = t) : 3 ≤ #(tiedEnds x y u C) := by
  have ab : a ≠ b := by
    rintro rfl
    have eq : y = x*y⁻¹*x := mul_right_cancel (show y*a = x*y⁻¹*x*a by rw [mul_assoc x y⁻¹ x,
      mul_assoc x (y⁻¹*x) a,ea,eb])
    have n := d.dir.four_inputs d.mixed.up
    rw [fourInputs,← eq] at n
    have k : #({1,y⁻¹*x,y,y} : Finset G) ≤ 3 := by
      rw [show ({1,y⁻¹*x,y,y} : Finset G) = {1,y⁻¹*x,y} by simp]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
    omega
  obtain ⟨m,f⟩ := d.order ha hb ab
  have ta : t ≠ x*a := fun e => (three_distinct d.mixed.size rfl).2.2
    (mul_right_cancel (e.symm.trans ea.symm))
  have tb : t ≠ x*b := fun e => d.apart _ hb _ hb (mul_left_cancel (e.symm.trans eb.symm))
  have i := d.mixed.tie_again m f ht ta tb
    (reverse_index (d.ends b hb) (by simp) eb)
    (reverse_index (d.ends b hb) (show y ∈ ({1,x,y} : Finset G) by simp) (by group))
  have j := d.mixed.tie_again m.symm f.swap ht tb ta
    (reverse_index (d.starts a ha) (by simp) ea)
    (reverse_index (d.starts a ha) (show x ∈ ({1,x,y} : Finset G) by simp) rfl)
  have k : ({t,x*a,x*b} : Finset G) ⊆ tiedEnds x y u C := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ht,i,j⟩
  have m := card_le_card k
  simpa [ta,tb,ab] using m

theorem Aligned.third_input (d : Aligned x y u v C) (large : 10 ≤ #(mixedInputs x y u C)) :
    (∀ a ∈ ({1,v} : Finset G), y*a ∈ mixedInputs x y u C) ∨
    (∀ b ∈ ({1,v} : Finset G), x*(y⁻¹*x*b) ∈ mixedInputs x y u C) := by
  by_contra! no
  obtain ⟨⟨a,ha,h⟩,b,hb,k⟩ := no
  have i := d.y_input ha h
  have j := d.x_input hb k
  obtain ⟨p,q⟩ := d.y_extra ha
  obtain ⟨r,s⟩ := d.x_extra hb
  have e := d.thin.only _ (d.mixed.tied_multiple i) (inv_injective.ne p) (inv_injective.ne q)
    _ (d.mixed.tied_multiple j) (inv_injective.ne r) (inv_injective.ne s)
  have n := d.third_tie ha hb i rfl (inv_injective e.symm)
  have m := d.mixed.few_ties d.size large
  omega

#print axioms reverse_index
#print axioms Aligned.order
#print axioms Aligned.third_tie
#print axioms Aligned.third_input

end Kourovka.«20.12»
