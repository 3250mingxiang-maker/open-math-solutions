/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import OffDiagonal

/-!
# Double coverage from one block with enough occupied positions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {f : G → G × ℤ} {D : Finset G} {a b : ℤ} {w : ℕ}

theorem reflected_capacity (onto : Function.Surjective p) (hp : Compatible p D f)
    (bounds : ∀ i ∈ D, a ≤ (f i).2 ∧ (f i).2 ≤ b)
    (z : G × ℤ) (comp : p z.1 = (z.2 : ZMod q))
    (wide : b-a+1+|z.2-(a+b)| ≤ w) :
    (D.image f ∪ D.image (fun i => z-f i)).card ≤ w*Nat.card p.ker := by
  have low := neg_le_abs (z.2-(a+b))
  have high := le_abs_self (z.2-(a+b))
  apply slot_count (r := min a (z.2-b)-1) onto
  intro y hy
  rcases mem_union.mp hy with left|right
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp left
    obtain ⟨l,u⟩ := bounds i hi
    exact ⟨by omega,by omega,hp i hi⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp right
    obtain ⟨l,u⟩ := bounds i hi
    change _ < z.2-(f i).2 ∧ z.2-(f i).2 ≤ _ ∧ p (z.1-(f i).1) = ((z.2-(f i).2 : ℤ) : ZMod q)
    exact ⟨by omega,by omega,by rw [map_sub,comp,hp i hi,Int.cast_sub]⟩

theorem diagonal_capacity (onto : Function.Surjective p) (hp : Compatible p D f) (z : G × ℤ) :
    (diagonal D f z).card ≤ Nat.card p.ker := by
  rw [← one_mul (Nat.card p.ker)]
  apply slot_count (r := z.2/2-1) onto
  intro y hy
  obtain ⟨member,twice⟩ := mem_filter.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp member
  have he : (f i).2+(f i).2 = z.2 := congrArg Prod.snd twice
  exact ⟨by omega,by omega,hp i hi⟩

theorem block_cover (onto : Function.Surjective p) (hp : Compatible p D f)
    (inj : Set.InjOn f D) (bounds : ∀ i ∈ D, a ≤ (f i).2 ∧ (f i).2 ≤ b)
    (d : ℕ) (enough : ((b-a+1).toNat+d+1)*Nat.card p.ker+4 ≤ 2*D.card) :
    Covers p D f (a+b-d) (a+b+d) := by
  intro j lo hi x hx
  have inside : |j-(a+b)| ≤ d := abs_le.mpr ⟨by omega,by omega⟩
  have main := reflected_capacity (w := (b-a+1).toNat+d) onto hp bounds (x,j) hx
    (by change b-a+1+|j-(a+b)| ≤ _; omega)
  have diag := diagonal_capacity onto hp (x,j)
  apply pair_lemma inj
  rw [add_mul,one_mul] at enough
  omega

#print axioms reflected_capacity
#print axioms diagonal_capacity
#print axioms block_cover

end Arxiv.«2612.03591».Threshold
