/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BackCost
public import Terminal

/-!
# The data common to the geometric constructions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] {q : ℕ} {p : G →+ ZMod q}
  {A E : Finset G} {f : G → G × ℤ} {h L c a n : ℕ}

structure Strip (p : G →+ ZMod q) (A E : Finset G) (f : G → G × ℤ) (h L : ℕ) : Prop where
  base : 26 ≤ A.card
  pos : 0 < h
  levels : 1 ≤ L
  space : L*h < 2*A.card
  part : E ⊆ A
  tall : ∀ i ∈ E, 1 ≤ (f i).2
  nn : ∀ i ∈ A, 0 ≤ (f i).2
  hi : ∀ i ∈ A, (f i).2 ≤ (L : ℤ)
  onto : Function.Surjective p
  size : h = Nat.card p.ker
  diagram : Compatible p A f
  inj : Set.InjOn (fun i => (f i).1) A
  count : E.card ≤ L*h
  missing : (A.card-E.card)*(A.card-E.card) ≤ 5*h
  small : h ≤ 47 → (A.card-E.card)*(A.card-E.card) ≤ 2*h
  half : A.card ≤ 2*E.card
  exterior_eq : E = exterior A f
  kernel_id : ∀ i ∈ A, (f i).2 = 0 → (f i).1 = i
  free : IsZeroSumFree A
  kernel : KernelBounds h (A.card-E.card)
  packed : (E.card : ℤ)*E.card+(h : ℤ)*E.card ≤ 2*(h : ℤ)*weight A f

theorem make_envelope [Fintype G] [DecidableEq G]
    (large : 26 ≤ A.card) (ha : IsZeroSumFree A) (onto : Function.Surjective p)
    (align : Oriented A p f) (levels : 1 ≤ L)
    (space : L*Nat.card p.ker < 2*A.card) (room : 20*Nat.card p.ker < A.card*A.card)
    (hi : ∀ i ∈ A, (f i).2 ≤ (L : ℤ))
    (cap : KernelBounds (Nat.card p.ker) (zeros A f)) :
    Strip p A (exterior A f) f (Nat.card p.ker) L := by
  obtain ⟨hp,hs,keep,R,_,eq⟩ := align
  have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (hs i hi).1
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  have top := exterior_count nn
  have count : (exterior A f).card ≤ L*Nat.card p.ker := by
    let E := exterior A f
    have he : (E.image f).card = E.card :=
      card_image_of_injOn (fun _ hx _ hy e => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1
        (congrArg Prod.fst e))
    change E.card ≤ _
    rw [← he]
    apply slot_count (r := 0) onto
    intro y hy
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    obtain ⟨mem,h⟩ := mem_filter.mp hi'
    exact ⟨h,by simpa using hi _ mem,hp i mem⟩
  refine ⟨large,Nat.card_pos,levels,space,filter_subset _ _,fun _ h => (mem_filter.mp h).2,
    nn,hi,onto,rfl,hp,inj,count,
    by rw [show A.card-(exterior A f).card=zeros A f by omega]; exact cap.2.1,
    by
      rw [show A.card-(exterior A f).card=zeros A f by omega]
      exact small_square cap,
    ?_,rfl,keep,ha,by rw [show A.card-(exterior A f).card=zeros A f by omega]; exact cap,?_⟩
  · by_contra! bad
    have lhs : A.card ≤ 2*zeros A f := by omega
    nlinarith [cap.2.1,Nat.mul_le_mul lhs lhs]
  have low := quadratic hp nn inj rfl rfl rfl
  rw [← top] at low
  push_cast at low
  linarith

theorem make_strip [Fintype G] [DecidableEq G]
    (large : 26 ≤ A.card) (ha : IsZeroSumFree A) (onto : Function.Surjective p)
    (align : Oriented A p f) (levels : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*A.card)
    (hi : ∀ i ∈ A, (f i).2 ≤ (L : ℤ))
    (cap : KernelBounds (Nat.card p.ker) (zeros A f)) :
    Strip p A (exterior A f) f (Nat.card p.ker) L := by
  have bound := Nat.mul_le_mul_right (Nat.card p.ker) levels
  apply make_envelope large ha onto align levels _ _ hi cap
  · nlinarith
  · nlinarith [Nat.mul_le_mul_right A.card large]

theorem rect_inj (box : Strip p A E f h L) {D : Finset G} (sub : D ⊆ A) :
    Set.InjOn f D := fun _ hu _ hv e => box.inj (sub hu) (sub hv) (congrArg Prod.fst e)

theorem strip_count (box : Strip p A E f h L) (base : 119 ≤ A.card)
    (short : 10*L*h < 13*A.card) :
    bottom h L-headCap h ≤ E.card := by
  have low := capped box.kernel
  have hi := bottom_le base short
  omega

#print axioms make_envelope
#print axioms make_strip
#print axioms rect_inj
#print axioms strip_count

end Arxiv.«2612.03591».Threshold
