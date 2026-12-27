import FormalConjecturesUtil

/-!
A classification-free obstruction used for the defining prime of PSL₂(q).
The input is isolation of p and a bound on the mass of p-singular elements.
No assertions about matrix groups or the classification are imported as axioms.
-/

namespace Kourovka.SecondAudit

open Subgroup

variable {G S Q : Type} [Group G] [Group S] [Group Q]

/-- No element order is divisible by p and another prime. -/
def Isolated (S : Type) [Group S] (p : ℕ) : Prop :=
  ∀ y : S, ∀ r : ℕ, r.Prime → r ∣ orderOf y → p ∣ orderOf y → r = p

private theorem class_bound [Finite G] {p M u : ℕ} (hp : p.Prime)
    (iso : Isolated G p) (x : G) (hx : orderOf x = p)
    (part : ∀ i : ℕ, p ^ i ∣ Nat.card G → u * p ^ i ≤ M) :
    u * Nat.card G ≤ M * (conjugatesOf x).ncard := by
  let C := centralizer ({x} : Set G)
  have hC : ∀ {r : ℕ}, r.Prime → r ∣ Nat.card C → r = p := by
    intro r hr hd
    by_contra hne
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' r hd
    have hw : orderOf z.val = r := (orderOf_injective C.subtype Subtype.val_injective z).trans hz
    have hc : Commute z.val x := mem_centralizer_singleton_iff.mp z.property
    have ho : orderOf (z.val * x) = r * p := by
      rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime, hw, hx]
      rwa [hw, hx, Nat.coprime_primes hr hp]
    apply hne
    exact iso _ r hr (ho.symm ▸ dvd_mul_right r p) (ho.symm ▸ dvd_mul_left p r)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α := C)).ne' hC
  have hle : u * Nat.card C ≤ M := by
    have hd := C.card_subgroup_dvd_card
    rw [hpow] at hd ⊢
    exact part _ hd
  rw [← Subgroup.index_centralizer_eq_ncard, ← C.card_mul_index, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hle

private theorem conj_order {x y : G} (h : y ∈ conjugatesOf x) :
    orderOf y = orderOf x := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have ha : SemiconjBy g x y := eq_mul_inv_iff_mul_eq.mp hg.symm |>.symm
  exact (ha.orderOf_eq g).symm

/-- If p is isolated and its singular elements have proportion at most
two divided by the p-part, p cannot divide both a kernel and its quotient. -/
theorem no_split_of_isolated_prime [Finite G] [Finite Q] [Finite S]
    (f : G ≃ S) (dom : ∀ x : G, orderOf x ∣ orderOf (f x))
    (π : G →* Q) (surj : Function.Surjective π) {p : ℕ} (hp : p.Prime)
    (iso : Isolated S p)
    (bound : p ^ (Nat.card S).factorization p * Nat.card {y : S // p ∣ orderOf y}
      ≤ 2 * Nat.card S)
    (hk : p ∣ Nat.card π.ker) (hq : p ∣ Nat.card Q) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have gi : Isolated G p :=
    fun x r hr h1 h2 => iso (f x) r hr (h1.trans (dom x)) (h2.trans (dom x))
  have qi : Isolated Q p := by
    intro y r hr h1 h2
    obtain ⟨x,rfl⟩ := surj y
    exact gi x r hr (h1.trans (orderOf_map_dvd π x)) (h2.trans (orderOf_map_dvd π x))
  let M := p ^ (Nat.card S).factorization p
  have ord := Nat.card_congr f
  have part (i : ℕ) (hi : p ^ i ∣ Nat.card G) : p ^ i ≤ M := by
    rw [ord] at hi
    exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization
      (Nat.card_pos (α := S)).ne').mp hi)
  have eq := Subgroup.card_ker_mul_card_of_surjective surj
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hk
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p hq
  have hx' : orderOf x.val = p := (orderOf_injective π.ker.subtype Subtype.val_injective x).trans hx
  have A := class_bound (M := M) (u := 1) hp gi x.val hx'
    (fun i hi => by simpa only [one_mul] using part i hi)
  have B := class_bound (M := M) (u := p) hp qi y hy (by
    intro i hi
    rw [mul_comm, ← pow_succ]
    apply part
    rw [pow_succ', ← eq]
    exact Nat.mul_dvd_mul hk hi)
  let V := {g : G | π g ∈ conjugatesOf y}
  have hV : Nat.card π.ker * (conjugatesOf y).ncard ≤ V.ncard := by
    choose t ht using surj
    let a : π.ker × ↥(conjugatesOf y) → G := fun z => z.1.val * t z.2.val
    have ha (z : π.ker × ↥(conjugatesOf y)) : π (a z) = z.2.val := by
      simp only [a,map_mul,MonoidHom.mem_ker.mp z.1.property,one_mul,ht]
    have inj : Function.Injective a := by
      rintro ⟨k,b⟩ ⟨j,c⟩ he
      have hb : b = c := Subtype.ext ((ha (k,b)).symm.trans ((congrArg π he).trans (ha (j,c))))
      subst c
      have hj : k = j := Subtype.ext (mul_right_cancel
        (show k.val * t b.val = j.val * t b.val from he))
      rw [hj]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
    have mem (z : π.ker × ↥(conjugatesOf y)) : a z ∈ V := by
      change π (a z) ∈ conjugatesOf y
      rw [ha]
      exact z.2.property
    exact Nat.card_le_card_of_injective
      (fun z => (⟨a z, mem z⟩ : V))
      (fun _ _ he => inj (congrArg Subtype.val he))
  have dis : Disjoint (conjugatesOf x.val) V := by
    apply Set.disjoint_left.mpr
    intro g hg hv
    have ho := (conj_order (show π g ∈ conjugatesOf y from hv)).trans hy
    obtain ⟨b,hb⟩ := isConj_iff.mp hg
    have hmem : g ∈ π.ker := hb ▸ Subgroup.Normal.conj_mem x.val x.property b
    rw [MonoidHom.mem_ker.mp hmem, orderOf_one] at ho
    exact hp.ne_one ho.symm
  have up : (conjugatesOf x.val ∪ V).ncard ≤ Nat.card {s : S // p ∣ orderOf s} := by
    rw [← Nat.card_coe_set_eq]
    have sing (g : ↥(conjugatesOf x.val ∪ V)) : p ∣ orderOf g.val := by
      rcases g.property with h | h
      · exact ((conj_order h).trans hx').symm.dvd
      · exact ((conj_order (show π g.val ∈ conjugatesOf y from h)).trans hy).symm.dvd.trans
          (orderOf_map_dvd π g.val)
    exact Nat.card_le_card_of_injective
      (fun g => (⟨f g.val,(sing g).trans (dom g.val)⟩ : {s : S // p ∣ orderOf s}))
      (fun _ _ he => Subtype.ext (f.injective (congrArg Subtype.val he)))
  rw [Set.ncard_union_eq dis] at up
  have high := (Nat.mul_le_mul_left M up).trans bound
  rw [Nat.mul_add, ← ord] at high
  have low : 2 * Nat.card G ≤ M * V.ncard := calc
    _ ≤ p * Nat.card G := Nat.mul_le_mul_right _ hp.two_le
    _ = Nat.card π.ker * (p * Nat.card Q) := by rw [← eq]; ring
    _ ≤ Nat.card π.ker * (M * (conjugatesOf y).ncard) := Nat.mul_le_mul_left _ B
    _ = M * (Nat.card π.ker * (conjugatesOf y).ncard) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hV
  rw [one_mul] at A
  have hpos := Nat.card_pos (α := G)
  omega

#print axioms no_split_of_isolated_prime
end Kourovka.SecondAudit
