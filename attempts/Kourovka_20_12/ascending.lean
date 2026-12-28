/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import transfer_bound
public import outside_actions

/-!
# Kourovka 20.12. No ascending relation in a pair of generators
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- Every element of the normalized subgroup preserves one
common power, up to sign, if it commensurates the given axis. -/
theorem Normal43.sign (d : Normal43 A x y u C)
    (hz : z ≠ 1) (sub : trio x y u ≤ powerGroup z) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ t ∈ trio x y u, Preserves (z^k) t := by
  obtain ⟨k,hk,h⟩ := common_sign d.up hz d.bad d.rows d.mid d.last d.unit (by simp)
    (fun _ ha => sub (d.row_mem _ ha)) (fun _ hb => sub (trio_middle _ _ _ _ hb))
  refine ⟨k,hk,?_⟩
  intro t ht
  unfold trio at ht
  induction ht using Subgroup.closure_induction with
  | mem g hg =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with e|e|e <;> rw [e] <;> exact h _ (by simp [d.next])
  | one => exact .inl (by simp)
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv

theorem Normal43.equal_ratio (d : Normal43 A x y u C)
    (hz : z ≠ 1) (sub : trio x y u ≤ powerGroup z) (ha : a ∈ trio x y u)
    (r : PowerRatio z a m n) : m = n := by
  obtain ⟨l,hl,f⟩ := d.sign hz sub
  have p : PowerRatio z a l l := f a ha
  have q := p.scale m
  rw [Nat.mul_comm l m] at q
  exact Nat.eq_of_mul_eq_mul_right (show 0 < l by omega) (q.unique (r.scale l) d.up hz)

omit [DecidableEq G] in
theorem preserved_normal (a : G) (pr : ∀ t : G, Preserves a t) :
    (Subgroup.zpowers a).Normal := by
  constructor
  intro n hn g
  have m : MulAut.conj g a ∈ Subgroup.zpowers a := by
    rcases pr g⁻¹ with h|h
    · rw [MulAut.conj_apply,mul_assoc,h,mul_inv_cancel_left]
      exact Subgroup.mem_zpowers a
    rw [MulAut.conj_apply,mul_assoc,h,mul_inv_cancel_left]
    exact (Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers a)
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  change MulAut.conj g (a^k) ∈ Subgroup.zpowers a
  rw [map_zpow]
  exact (Subgroup.zpowers a).zpow_mem m _

omit [DecidableEq G] in
theorem pair_cyclic_image {H : Subgroup G} (e : middleGroup a b = H)
    {R : Type*} [Group R] (π : H →* R) (i j : H)
    (hi : (i : G) = a) (hj : (j : G) = b) (kill : π i = 1) (h : H) :
    π h ∈ Subgroup.zpowers (π j) := by
  let N := (Subgroup.zpowers (π j)).comap π
  have sub : H ≤ N.map H.subtype := by
    apply e.symm.le.trans
    apply middle_le
    · refine ⟨i,?_,hi⟩
      exact Subgroup.mem_comap.mpr (kill.symm ▸ (Subgroup.zpowers (π j)).one_mem)
    · exact ⟨j,Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _),hj⟩
  obtain ⟨v,hv,r⟩ := sub h.property
  have f : v = h := Subtype.ext r
  exact f ▸ Subgroup.mem_comap.mp hv

theorem Normal43.no_preserved_pair (d : Normal43 A x y u C)
    (e : middleGroup a b = trio x y u) (p : Preserves a b) : False := by
  let H := trio x y u
  let i : H := ⟨a,e.le (middle_x a b)⟩
  let j : H := ⟨b,e.le (middle_y a b)⟩
  have pre : ∀ t ∈ H, Preserves a t := by
    change ∀ t ∈ trio x y u, _
    rw [← e]
    simpa only [pow_one] using preserves_middle (x := a) (m := 1) (y := b) (by rwa [pow_one])
  let N := Subgroup.zpowers i
  have nor : N.Normal := by
    apply preserved_normal
    intro t
    rcases pre t t.property with q|q
    · exact .inl (Subtype.ext q)
    exact .inr (Subtype.ext q)
  apply d.no_abelian_cyclic N j
  apply pair_cyclic_image e (QuotientGroup.mk' N) i j rfl rfl
  exact (QuotientGroup.eq_one_iff i).mpr (Subgroup.mem_zpowers _)

theorem Normal43.no_ascending (d : Normal43 A x y u C)
    (e : middleGroup a b = trio x y u) (pn : 0 < n) (r : PowerRatio a b 1 n) : False := by
  have ne : a ≠ 1 := by
    intro h
    exact d.no_preserved_pair e (.inl (by rw [h,one_mul,mul_one]))
  have same := d.equal_ratio ne
    (show trio x y u ≤ powerGroup a by
      rw [← e];exact middle_le (powerGroup_self a) (r.mem (by decide) pn))
    (show b ∈ trio x y u from e ▸ middle_y a b) r
  subst n
  rw [PowerRatio,pow_one] at r
  exact d.no_preserved_pair e r

#print axioms Normal43.sign
#print axioms Normal43.equal_ratio
#print axioms preserved_normal
#print axioms pair_cyclic_image
#print axioms Normal43.no_preserved_pair
#print axioms Normal43.no_ascending

end Kourovka.«20.12»
