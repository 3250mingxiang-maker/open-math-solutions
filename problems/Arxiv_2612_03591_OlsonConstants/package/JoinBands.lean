/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MarkedBand

/-!
# Combining the costs across disjoint rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

theorem band_union (hj : Function.Injective j)
    (hd : Disjoint A B) (sole : Sole (A ∪ B) R)
    (a : Band j A R x d α) (b : Band j B R y e β) :
    Nonempty (Band j (A ∪ B) R (x+y) (d+e) (α ∧ β)) := by
  have decomp : (∑ z ∈ (A ∪ B) ∩ R, z) =
      (∑ z ∈ A ∩ R, z) + ∑ z ∈ B ∩ R, z := by
    rw [union_inter_distrib_right,sum_union (hd.mono inter_subset_left inter_subset_left)]
  have combine {u v : ZMod p} (h : x + j u = ∑ z ∈ A ∩ R, z)
      (k : y + j v = ∑ z ∈ B ∩ R, z) :
      (x+y) + j (u+v) = ∑ z ∈ (A ∪ B) ∩ R, z := by
    rw [decomp,← h,← k,map_add]
    abel
  refine ⟨⟨a.values + b.values,?_,?_,?_,?_⟩⟩
  · have hm := ZMod.cauchy_davenport (Fact.out : p.Prime) a.nonempty b.nonempty
    have la := a.count
    have lb := b.count
    have l₁ := card_pos.mpr a.nonempty
    have l₂ := card_pos.mpr b.nonempty
    omega
  · rintro ⟨p₁,p₂⟩
    obtain ⟨u,hu,ea⟩ := a.chosen p₁
    obtain ⟨v,hv,eb⟩ := b.chosen p₂
    have huniq : ∀ s ∈ a.values, ∀ t ∈ b.values, s+t = u+v → t = v := by
      intro s hs t ht eq
      obtain ⟨X,hx,ex,_⟩ := a.hit s hs
      obtain ⟨Y,hy,ey,_⟩ := b.hit t ht
      have sum : (∑ z ∈ X, z) + ∑ z ∈ Y, z = ∑ z ∈ (A ∪ B) ∩ R, z := by
        rw [ex,ey,← combine ea eb,← eq,map_add]
        abel
      rw [(parts hd sole hx hy sum).2,← eb] at ey
      exact hj (add_left_cancel ey.symm)
    have le := one_sum_card _ _ hu hv huniq
    have ca := a.full p₁
    have cb := b.full p₂
    omega
  · rintro ⟨p₁,p₂⟩
    obtain ⟨u,hu,ea⟩ := a.chosen p₁
    obtain ⟨v,hv,eb⟩ := b.chosen p₂
    exact ⟨_,mem_add.mpr ⟨_,hu,_,hv,rfl⟩,combine ea eb⟩
  · intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    obtain ⟨X,hx,ex,ax⟩ := a.hit u hu
    obtain ⟨Y,hy,ey,ay⟩ := b.hit v hv
    refine ⟨X ∪ Y,union_subset_union hx hy,?_,?_⟩
    · rw [sum_union (hd.mono hx hy),ex,ey,map_add]
      abel
    · intro eq
      rw [union_inter_distrib_right] at eq
      obtain ⟨sa,sb⟩ := separate hd hx hy inter_subset_left inter_subset_left eq
      exact ⟨ax sa,ay sb⟩

#print axioms band_union

end Arxiv.«2612.03591».Fibres
