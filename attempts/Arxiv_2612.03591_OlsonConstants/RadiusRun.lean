/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SparsePair

/-!
# Accumulating radii with a single final correction in the group
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

def radiusSum (h L : ℕ) : ℕ → ℕ → ℕ
  | n,0 => (2*n-((L+1)*h+4))/h
  | n,k+1 => (2*n-(L*h+2))/h + radiusSum h L (n-2) k

theorem radius_count {c : ℕ} (ok : L*h+c ≤ 2*n) :
    (L+(2*n-(L*h+c))/h)*h+c ≤ 2*n := by
  rw [add_mul]
  have := Nat.div_mul_le_self (2*n-(L*h+c)) h
  omega

theorem radial_cover (box : Strip p A E f h L) (sub : D ⊆ E) (size : n ≤ D.card)
    (room : (L+1)*h+4+4*k ≤ 2*n) :
    Covers p D f (((k : ℤ)+1)*(L+1)-radiusSum h L n k)
      (((k : ℤ)+1)*(L+1)+radiusSum h L n k) := by
  have hp : Compatible p D f := fun i hi => box.diagram i (box.part (sub hi))
  induction k generalizing n D with
  | zero =>
    have cap := radius_count (L := L+1) (n := n) (c := 4) (by omega)
    simp only [Nat.cast_zero,zero_add,one_mul,radiusSum,add_comm (L : ℤ) 1]
    apply block_cover box.onto hp (rect_inj box (sub.trans box.part))
      (fun i hi => ⟨box.tall _ (sub hi),box.hi _ (box.part (sub hi))⟩)
    rw [show ((L : ℤ)-1+1).toNat = L by omega,← box.size,
      show L+(2*n-((L+1)*h+4))/h+1 = L+1+(2*n-((L+1)*h+4))/h by omega]
    omega
  | succ k ih =>
    let d := (2*n-(L*h+2))/h
    let M := ((k : ℤ)+1)*(L+1)
    let J := radiusSum h L (n-2) k
    have enough : (L+d)*h+2 ≤ 2*D.card :=
      (radius_count (n := n) (c := 2) (L := L) (by rw [add_mul] at room; omega)).trans
        (by omega)
    intro y lo hi
    rw [Nat.cast_succ,add_mul,one_mul,radiusSum,Nat.cast_add] at lo hi
    let t := max ((L : ℤ)+1-d) (y-(M+J))
    have close : |t-((L : ℤ)+1)| ≤ d := by
      apply abs_le.mpr
      have nn := Int.natCast_nonneg d
      unfold d at nn
      unfold t M J d
      omega
    obtain ⟨i,hi',j,hj,ne,sum⟩ := loose_pair box sub enough close
    have sz := card_erase_add_one hi'
    have sz' := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ D.erase i)
    have left := (erase_subset j (D.erase i)).trans (erase_subset _ _)
    have seed := ih (n := n-2) (left.trans sub) (by omega) (by omega)
      (fun a ha => hp a (left ha))
    have back := return_pair hi' hj ne hp seed
    rw [sum] at back
    exact back y (by unfold t M J d; omega) (by unfold t M J d; omega)

#print axioms radius_count
#print axioms radial_cover

end Arxiv.«2612.03591».Threshold
