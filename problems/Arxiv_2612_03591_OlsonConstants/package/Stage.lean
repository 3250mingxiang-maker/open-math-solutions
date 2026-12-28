/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Restore
public import Height
public import Capacity

/-!
# Size and width during restoration

Use the order of the kernel as a capacity on each positive height.
The term in the restoration budget due to height zero can be
bounded once for the entire chain.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support Bounds

variable {G ι : Type*} [AddCommGroup G] [Finite G]
  {A : Finset ι} {f : ι → G × ℤ} {q : ℕ} {p : G →+ ZMod q}

def weight (A : Finset ι) (f : ι → G × ℤ) : ℤ := (∑ i ∈ A, f i).2

def zeros (A : Finset ι) (f : ι → G × ℤ) : ℕ := (A.filter fun i => (f i).2 = 0).card

theorem level_capacity (hp : Compatible p A f)
    (inj : Set.InjOn (fun i => (f i).1) A) (j : ℤ) :
    (A.filter fun i => (f i).2 = j).card ≤ Nat.card p.ker := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  apply le_trans _ (fibre_le_kernel p univ (j : ZMod q))
  apply card_le_card_of_injOn (fun i => (f i).1)
  · intro i hi
    obtain ⟨ha,hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [hp i ha,hj]⟩
  · exact inj.mono (by exact_mod_cast filter_subset _ _)

omit [Finite G] in
theorem weight_sum (nn : ∀ i ∈ A, 0 ≤ (f i).2) :
    weight A f = ((∑ i ∈ A, (f i).2.toNat : ℕ) : ℤ) := by
  change AddMonoidHom.snd G ℤ (∑ i ∈ A, f i) = _
  rw [map_sum,Nat.cast_sum]
  exact sum_congr rfl (fun i hi => (Int.toNat_of_nonneg (nn i hi)).symm)

theorem packed (hp : Compatible p A f) (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (inj : Set.InjOn (fun i => (f i).1) A) {s r h : ℕ}
    (size : A.card = zeros A f + h*s+r) (hk : h = Nat.card p.ker) :
    h*s*(s+1) + 2*(s+1)*r ≤ 2*∑ i ∈ A, (f i).2.toNat := by
  let W := A.filter (fun i => (f i).2 ≠ 0)
  have hc : zeros A f + W.card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun i => (f i).2 = 0)
  refine le_trans (cheapest_positions W (fun i => (f i).2.toNat) h s r ?_ ?_ (by omega))
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  · intro i hi
    obtain ⟨ha,hz⟩ := mem_filter.mp hi
    have := nn i ha
    omega
  · intro i
    rw [hk]
    apply le_trans (card_le_card ?_) (level_capacity hp inj (i : ℤ))
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hm := (mem_filter.mp hx).1
    have := nn x hm
    exact mem_filter.mpr ⟨hm,by omega⟩

theorem quadratic (hp : Compatible p A f) (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (inj : Set.InjOn (fun i => (f i).1) A)
    {h a k : ℕ} (hk : h = Nat.card p.ker) (ha : a = zeros A f) (hs : k = A.card) :
    (k : ℤ)^2 + (h-2*(a : ℤ))*k - a*(h-(a : ℤ)) ≤ 2*h*weight A f := by
  let r := k-a
  have hle : a ≤ k := by rw [ha,hs]; exact card_filter_le _ _
  have size : A.card = a + h*(r/h)+(r%h) := by
    rw [← hs,add_assoc,Nat.div_add_mod]
    unfold r
    omega
  have hr : r%h < h := Nat.mod_lt r (hk.symm ▸ Nat.card_pos)
  have hlow := packed hp nn inj (ha ▸ size) hk
  have he := height_capacity (show k = a + h*(r/h)+(r%h) by rw [hs]; exact size) hlow
  have hj := Nat.mul_le_mul_right (r%h) hr.le
  have hc : k*k+h*k+a*a ≤ 2*h*∑ i ∈ A, (f i).2.toNat + a*h+2*a*k := by omega
  rw [weight_sum nn]
  have ht : (k : ℤ)*k+h*k+(a : ℤ)*a ≤
      2*(h : ℤ)*↑(∑ i ∈ A, (f i).2.toNat) + (a : ℤ)*h+2*a*k := by exact_mod_cast hc
  linarith

theorem width_algebra {a k h c W B L Ω : ℤ} (nn : 0 ≤ c) (hc : c ≤ k)
    (ha : a ≤ L) (hl : 2*L ≤ h)
    (cost : k^2 + (h-2*a)*k - a*(h-a) ≤ 2*h*W)
    (allowance : (4*B-2)*h-(h-2*L)*c+L*(h-L) ≤ Ω) :
    k^2 - Ω ≤ 2*h*(W-2*B+1) := by
  have t := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ h-L-a by omega)
  have t' := mul_nonneg (show 0 ≤ h-2*L by omega) (sub_nonneg.mpr hc)
  have t'' := mul_nonneg (sub_nonneg.mpr ha) (nn.trans hc)
  linarith

theorem width (hp : Compatible p A f) (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (inj : Set.InjOn (fun i => (f i).1) A)
    {c L h : ℕ} {B Ω : ℤ} (hk : h = Nat.card p.ker)
    (hc : c ≤ A.card) (ha : zeros A f ≤ L) (hl : 2*L ≤ h)
    (allowance : (4*B-2)*h-((h : ℤ)-2*L)*c+L*((h : ℤ)-L) ≤ Ω) :
    (A.card : ℤ)^2-Ω ≤ 2*h*(weight A f-2*B+1) :=
  width_algebra (Int.natCast_nonneg _) (by exact_mod_cast hc) (by exact_mod_cast ha)
    (by exact_mod_cast hl) (quadratic hp nn inj hk rfl rfl) allowance

#print axioms level_capacity
#print axioms weight_sum
#print axioms packed
#print axioms quadratic
#print axioms width_algebra
#print axioms width

end Arxiv.«2612.03591».Coverage
