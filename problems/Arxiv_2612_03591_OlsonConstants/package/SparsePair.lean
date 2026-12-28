/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BlockCover
public import Several
public import Strip

/-!
# Two overlaps suffice for a prescribed height with no group constraint
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem loose_pair (box : Strip p A E f h L) (sub : D ⊆ E)
    (enough : (L+d)*h+2 ≤ 2*D.card)
    (near : |t-((L : ℤ)+1)| ≤ d) :
    ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ (f i).2+(f j).2 = t := by
  obtain ⟨x,hx⟩ := box.onto (t : ZMod q)
  let z : G × ℤ := (x,t)
  have hp : Compatible p D f := fun i hi => box.diagram i (box.part (sub hi))
  have size := reflected_capacity (a := 1) (b := L) (w := L+d) box.onto hp
    (fun i hi => ⟨box.tall _ (sub hi),box.hi _ (box.part (sub hi))⟩) z hx
    (by rw [add_comm (1 : ℤ)]; change (L : ℤ)-1+1+|t-(L+1 : ℤ)| ≤ _; omega)
  have inj := rect_inj box (sub.trans box.part)
  have inj' : Set.InjOn (fun i => z - f i) D :=
    fun _ hi _ hj e => inj hi hj (sub_right_injective e)
  have count := card_union_add_card_inter (D.image f) (D.image fun i => z-f i)
  rw [card_image_of_injOn inj,card_image_of_injOn inj'] at count
  rw [box.size] at enough
  obtain ⟨y,hy,w,hw,ne⟩ := one_lt_card.mp
    (show 1 < (D.image f ∩ D.image (fun i => z-f i)).card by omega)
  obtain ⟨si,sj⟩ := mem_inter.mp hy
  obtain ⟨su,sv⟩ := mem_inter.mp hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp si
  obtain ⟨j,hj,eq⟩ := mem_image.mp sj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp su
  obtain ⟨v,hv,eq'⟩ := mem_image.mp sv
  have left : t-(f j).2 = (f i).2 := congrArg Prod.snd eq
  have right : t-(f v).2 = (f u).2 := congrArg Prod.snd eq'
  by_cases ij : i = j
  · by_cases uv : u = v
    · subst j v
      exact ⟨i,hi,u,hu,fun e => ne (congrArg f e),by omega⟩
    exact ⟨u,hu,v,hv,uv,by omega⟩
  exact ⟨i,hi,j,hj,ij,by omega⟩

#print axioms loose_pair

end Arxiv.«2612.03591».Threshold
