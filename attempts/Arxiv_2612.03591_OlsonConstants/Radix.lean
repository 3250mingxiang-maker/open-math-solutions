/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Mask

/-!
# Labelling arbitrary finite abelian groups

Use elementary divisors in nondescending order, omitting trivial factors.
The least significant digit comes first.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Finset

theorem digit_sub {m : ℕ} [NeZero m] (x y : ZMod m) :
    (x-y).val = (x.val+m-y.val)%m := by
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub (by have := y.val_lt; omega),Nat.cast_add,ZMod.natCast_zmod_val,
    ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]

theorem digits {ι : Type} (d : ι → ℕ) [∀ i, NeZero (d i)]
    (s : Finset ι) :
    ∃ f : List ℕ, ∃ code : ((i : ι) → ZMod (d i)) → ℕ,
      f.prod = ∏ i ∈ s, d i ∧ f.Pairwise (· ≤ ·) ∧
      (∀ a ∈ f, ∃ i ∈ s, d i = a) ∧
      (∀ x, code x < f.prod) ∧
      (∀ x y, code x = code y → ∀ i ∈ s, x i = y i) ∧
      code 0 = 0 ∧
      (∀ x y, code (x-y) = subIndex f (code x) (code y)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[],fun _ => 0,by simp [subIndex]⟩
    obtain ⟨i,hi,lo⟩ := exists_min_image s d hs
    obtain ⟨f,c,prod,ord,mem,bd,inj,hz,sub⟩ := ih _ (erase_ssubset hi)
    let code (x : (i : ι) → ZMod (d i)) := (x i).val + d i * c x
    have left (x : (i : ι) → ZMod (d i)) : code x % d i = (x i).val := by
      unfold code
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (x i).val_lt]
    have right (x : (i : ι) → ZMod (d i)) : code x / d i = c x := by
      unfold code
      rw [Nat.add_mul_div_left _ _ (NeZero.pos (d i)),Nat.div_eq_of_lt (x i).val_lt,zero_add]
    refine ⟨d i::f,code,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [List.prod_cons,prod,mul_prod_erase s d hi]
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ord⟩
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem a ha
      exact lo j (mem_of_mem_erase hj)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨i,hi,rfl⟩
      obtain ⟨j,hj,rfl⟩ := mem a ha
      exact ⟨j,mem_of_mem_erase hj,rfl⟩
    · intro x
      unfold code
      rw [List.prod_cons]
      have ht := Nat.mul_le_mul_left (d i) (show c x+1 ≤ f.prod from bd x)
      rw [mul_add,mul_one] at ht
      have := (x i).val_lt
      omega
    · intro x y he j hj
      by_cases h : j = i
      · subst j
        apply ZMod.val_injective
        rw [← left,← left,he]
      exact inj x y (by rw [← right,← right,he]) j (mem_erase.mpr ⟨h,hj⟩)
    · simp [code,hz]
    · intro x y
      rw [subIndex,left,left,right,right]
      unfold code
      rw [Pi.sub_apply,digit_sub,sub]

theorem label_group (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ f : List ℕ, f.prod = Fintype.card G ∧ f.Pairwise (· ≤ ·) ∧
      (∀ a ∈ f, IsPrimePow a) ∧ Nonempty (Labels f G) := by
  classical
  obtain ⟨ι,hι,p,hp,e,⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let d := fun i => p i ^ e i
  let : ∀ i, NeZero (d i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let aux : G ≃+ ((i : ι) → ZMod (d i)) := iso.trans (DirectSum.addEquivProd _)
  let s := univ.filter (fun i => e i ≠ 0)
  obtain ⟨f,c,prod,ord,mem,bd,inj,hz,sub⟩ := digits d s
  refine ⟨f,?_,ord,?_,⟨⟨c ∘ aux,fun x => bd _,?_,by simp [hz],?_⟩⟩⟩
  · rw [prod,Fintype.card_congr aux.toEquiv,Fintype.card_pi]
    simp only [ZMod.card]
    refine prod_subset (filter_subset _ _) ?_
    intro i _ he
    simp [s] at he
    simp [d,he]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem a ha
    exact (isPrimePow_nat_iff _).mpr ⟨p i,e i,hp i,Nat.pos_of_ne_zero (mem_filter.mp hi).2,rfl⟩
  · intro x y he
    apply aux.injective
    funext i
    by_cases h : e i = 0
    · have ss : Subsingleton (ZMod (d i)) := ZMod.subsingleton_iff.mpr (by simp [d,h])
      exact ss.elim _ _
    exact inj _ _ he i (mem_filter.mpr ⟨mem_univ _,h⟩)
  · intro x y
    simp only [Function.comp_apply,map_sub,sub]

#print axioms digit_sub
#print axioms digits
#print axioms label_group

end Arxiv.«2612.03591».Exhaust
