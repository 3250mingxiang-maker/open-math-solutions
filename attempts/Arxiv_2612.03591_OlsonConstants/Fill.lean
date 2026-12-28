/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Restore

/-!
# Full fibres at the endpoints

Single coverage at two heights reducing to the same residue gives
double coverage after forgetting the height. The endpoints of the
integer interval need not be covered twice before reduction.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset ι} {f : ι → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {x : G} {a b j k W : ℤ}

def Fills (p : G →+ ZMod q) (A : Finset ι) (f : ι → G × ℤ) (a b : ℤ) : Prop :=
  ∀ j : ℤ, a ≤ j → j ≤ b → ∀ x : G, p x = (j : ZMod q) →
    1 ≤ (reps A f (x,j)).card

theorem Covers.fills (h : Covers p A f a b) : Fills p A f a b :=
  fun j hj hj' x hx => (by decide : 1 ≤ 2).trans (h j hj hj' x hx)

theorem Fills.restrict (h : Fills p A f a b) {l u : ℤ} (hl : a ≤ l) (hu : u ≤ b) :
    Fills p A f l u :=
  fun j low high => h j (hl.trans low) (high.trans hu)

theorem Fills.extend [DecidableEq ι] (h : Fills p A f a b) {i : ι} (hi : i ∉ A)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) (hw : (f i).2 ≤ b-a+1) :
    Fills p (insert i A) f a (b+(f i).2) := by
  intro j hl hu x hx
  rw [reps_insert hi,Prod.mk_sub_mk]
  by_cases e : j ≤ b
  · exact (h j hl e x hx).trans (Nat.le_add_right _ _)
  · have he : p (x-(f i).1) = ((j-(f i).2 : ℤ) : ZMod q) := by
      rw [map_sub,hx,hp,Int.cast_sub]
    exact (h (j-(f i).2) (by omega) (by omega) _ he).trans (Nat.le_add_left _ _)

theorem ordinary_rep {S : Finset ι} (h : S ∈ reps A f (x,j)) :
    S ∈ reps A (fun i => (f i).1) x := by
  obtain ⟨hs,he⟩ := mem_reps.mp h
  refine mem_reps.mpr ⟨hs,?_⟩
  change ∑ i ∈ S, AddMonoidHom.fst G ℤ (f i) = x
  rw [← map_sum,he]
  rfl

theorem unique_height (unique : (reps A (fun i => (f i).1) x).card = 1)
    (hj : 1 ≤ (reps A f (x,j)).card) (hk : 1 ≤ (reps A f (x,k)).card) : j = k := by
  obtain ⟨S,hs⟩ := card_pos.mp hj
  obtain ⟨T,ht⟩ := card_pos.mp hk
  obtain ⟨U,hu⟩ := card_eq_one.mp unique
  have hsu := ordinary_rep hs
  have htu := ordinary_rep ht
  rw [hu,mem_singleton] at hsu htu
  subst S T
  exact congrArg Prod.snd ((mem_reps.mp hs).2.symm.trans (mem_reps.mp ht).2)

theorem Fills.mem (h : Fills p A f a b) (hj : a ≤ j) (hj' : j ≤ b)
    (hx : p x = (j : ZMod q)) : x ∈ sums A (fun i => (f i).1) :=
  (sums_iff_card_pos _ _ _).mpr ((h _ hj hj' _ hx).trans (ordinary_count A f))

variable [Finite G]

theorem Fills.cost (h : Fills p A f a b) (onto : Function.Surjective p)
    (size : b-a+1 ≤ q) :
    (b+1-a).toNat * Nat.card p.ker ≤ (sums A (fun i => (f i).1)).card := by
  rw [← Int.card_Icc]
  apply count_heights onto (height_injective (a := a) ?_)
  · intro v hv y e
    exact h.mem (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 e
  · intro v hv
    have := mem_Icc.mp hv
    omega

theorem interior_cost (h : Fills p A f 1 (W-1)) (onto : Function.Surjective p)
    (size : W ≤ q) :
    (W-1).toNat * Nat.card p.ker + 1 ≤ (sums A (fun i => (f i).1)).card := by
  let X := sums A (fun i => (f i).1)
  have d : Set.InjOn (fun j : ℤ => (j : ZMod q)) (Icc 0 (W-1)) := by
    apply height_injective (a := 0)
    intro v hv
    have := mem_Icc.mp hv
    omega
  have le : (Icc 1 (W-1)).card * Nat.card p.ker ≤ (X.erase 0).card := by
    apply count_heights onto (height_injective (a := 0) ?_)
    · intro v hv y e
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hv
      refine mem_erase.mpr ⟨?_,h.mem h₁ h₂ e⟩
      intro hy
      have ev : ((0:ℤ) : ZMod q) = (v : ZMod q) := by simpa [hy] using e
      have he : (0 : ℤ) = v := d (mem_Icc.mpr ⟨le_rfl,by omega⟩)
        (mem_Icc.mpr ⟨by omega,h₂⟩) ev
      omega
    · intro v hv
      have := mem_Icc.mp hv
      omega
  rw [Int.card_Icc,show W-1+1-1 = W-1 by omega] at le
  exact (Nat.add_le_add_right le 1).trans_eq (card_erase_add_one (zero_mem_sums _ _))

#print axioms Covers.fills
#print axioms Fills.restrict
#print axioms Fills.extend
#print axioms ordinary_rep
#print axioms unique_height
#print axioms Fills.mem
#print axioms Fills.cost
#print axioms interior_cost

end Arxiv.«2612.03591».Coverage
