/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Radix

/-!
# Transport between groups with the same elementary divisor labels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {f : List ℕ}

theorem same_labels [Fintype G] [Fintype H] (g : Labels f G) (h : Labels f H)
    (sg : Fintype.card G = f.prod) (sh : Fintype.card H = f.prod) :
    Nonempty (G ≃+ H) := by
  let first (x : G) : Fin f.prod := ⟨g.code x,g.finite x⟩
  let second (x : H) : Fin f.prod := ⟨h.code x,h.finite x⟩
  have bg := (Fintype.bijective_iff_injective_and_card first).mpr
    ⟨fun _ _ e => g.injective (congrArg Fin.val e),sg.trans (Fintype.card_fin _).symm⟩
  have bh := (Fintype.bijective_iff_injective_and_card second).mpr
    ⟨fun _ _ e => h.injective (congrArg Fin.val e),sh.trans (Fintype.card_fin _).symm⟩
  let e := (Equiv.ofBijective first bg).trans (Equiv.ofBijective second bh).symm
  have he (x : G) : h.code (e x) = g.code x :=
    congrArg Fin.val ((Equiv.ofBijective second bh).apply_symm_apply (first x))
  have eq {U : Type} [AddCommGroup U] (c : Labels f U) (x y : U) :
      c.code (x+y) = subIndex f (c.code x) (subIndex f 0 (c.code y)) := by
    rw [← c.zero,← c.sub,← c.sub,zero_sub,sub_neg_eq_add]
  refine ⟨⟨e,?_⟩⟩
  intro x y
  change e (x+y) = e x+e y
  exact h.injective (by rw [he,eq,eq,he,he])

theorem add_digit {d : ℕ} [NeZero d] (g : G →+ ZMod d) (tail : G →+ H)
    (h : Labels f H) (inj : ∀ x y, g x = g y → tail x = tail y → x = y) :
    Nonempty (Labels (d::f) G) := by
  let c (x : G) := (g x).val+d*h.code (tail x)
  have left (x : G) : c x % d = (g x).val := by
    unfold c
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (g x).val_lt]
  have right (x : G) : c x / d = h.code (tail x) := by
    unfold c
    rw [Nat.add_mul_div_left _ _ (NeZero.pos d),Nat.div_eq_of_lt (g x).val_lt,zero_add]
  refine ⟨⟨c,?_,?_,by simp [c,h.zero],?_⟩⟩
  · intro x
    unfold c
    rw [List.prod_cons]
    have ht := Nat.mul_le_mul_left d (show h.code (tail x)+1 ≤ f.prod from h.finite _)
    rw [mul_add,mul_one] at ht
    have := (g x).val_lt
    omega
  · intro x y e
    apply inj
    · apply ZMod.val_injective
      rw [← left,e,left]
    exact h.injective (by rw [← right,e,right])
  · intro x y
    rw [subIndex,left,left,right,right]
    unfold c
    rw [map_sub,map_sub,digit_sub,h.sub]

theorem binary_labels (r p : ℕ) [NeZero p] :
    Nonempty (Labels (List.replicate r 2 ++ [p]) ((Fin r → ZMod 2) × ZMod p)) := by
  induction r with
  | zero =>
    refine ⟨⟨fun x => x.2.val,fun x => by simpa using x.2.val_lt,?_,by simp,?_⟩⟩
    · intro x y e
      exact Prod.ext (Subsingleton.elim _ _) (ZMod.val_injective p e)
    intro x y
    simp [subIndex,digit_sub,Nat.mod_eq_of_lt x.2.val_lt,Nat.mod_eq_of_lt y.2.val_lt]
  | succ r ih =>
    obtain ⟨h⟩ := ih
    let head : ((Fin (r+1) → ZMod 2) × ZMod p) →+ ZMod 2 :=
      ⟨⟨fun x => x.1 0,rfl⟩,fun _ _ => rfl⟩
    let tail : ((Fin (r+1) → ZMod 2) × ZMod p) →+ ((Fin r → ZMod 2) × ZMod p) :=
      ⟨⟨fun x => (fun i => x.1 i.succ,x.2),rfl⟩,fun _ _ => rfl⟩
    rw [List.replicate_succ,List.cons_append]
    refine add_digit head tail h ?_
    intro x y hz ht
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hz
      exact congrFun (congrArg Prod.fst ht) j
    · have h₂ := congrArg Prod.snd ht
      exact h₂

#print axioms same_labels
#print axioms add_digit
#print axioms binary_labels

end Arxiv.«2612.03591».Exhaust.Orbit
