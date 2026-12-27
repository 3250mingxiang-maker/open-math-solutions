import FormalConjecturesUtil

/-!
# Partial results for Kourovka 21.2

The Hall criterion is an equivalence for the exact bijection in the question.
We also prove two bounds on quotients, transfer of Sylow normality, and the
implication for every simple target of prime order or order 60.
-/

namespace Kourovka.«21.2».Partial

variable {G S Q : Type} [Group G] [Group S] [Group Q]

def Upward (P : ℕ → Prop) : Prop := ∀ ⦃d e⦄, d ∣ e → P d → P e

noncomputable def count (G : Type) [Group G] (P : ℕ → Prop) : ℕ :=
  Nat.card {x : G // P (orderOf x)}

theorem spectrum [Finite S] (f : G ≃ S) (h : ∀ x, orderOf x ∣ orderOf (f x)) (x : G) :
    ∃ y : S, orderOf y = orderOf x :=
  ⟨f x ^ (orderOf (f x) / orderOf x), orderOf_pow_orderOf_div (orderOf_pos _).ne' (h x)⟩

theorem upper_count [Finite S] (f : G ≃ S) (h : ∀ x, orderOf x ∣ orderOf (f x))
    (P : ℕ → Prop) (hp : Upward P) : count G P ≤ count S P := by
  apply Nat.card_le_card_of_injective
    (fun x : {x : G // P (orderOf x)} =>
      (⟨f x, hp (h x) x.property⟩ : {x : S // P (orderOf x)}))
  exact fun _ _ he => Subtype.ext (f.injective (congrArg Subtype.val he))

theorem hall_criterion [Finite G] [Finite S] :
    (∃ f : G ≃ S, ∀ x : G, orderOf x ∣ orderOf (f x)) ↔
    Nat.card G = Nat.card S ∧ ∀ P : ℕ → Prop, Upward P → count G P ≤ count S P := by
  classical
  constructor
  · rintro ⟨f,h⟩
    exact ⟨Nat.card_congr f, upper_count f h⟩
  rintro ⟨heq,hub⟩
  let := Fintype.ofFinite S
  let t := fun x : G => Finset.univ.filter (fun y : S => orderOf x ∣ orderOf y)
  have hHall : ∀ u : Finset G, u.card ≤ (u.biUnion t).card := by
    intro u
    let P : ℕ → Prop := fun d => ∃ x ∈ u, orderOf x ∣ d
    have hP : Upward P := by
      rintro d e hde ⟨x,hx,hxd⟩
      exact ⟨x,hx,hxd.trans hde⟩
    have hleft : (u : Set G) ⊆ {x : G | P (orderOf x)} :=
      fun x hx => ⟨x,hx,dvd_rfl⟩
    have hright : {y : S | P (orderOf y)} ⊆ (↑(u.biUnion t) : Set S) := by
      rintro y ⟨x,hx,hxy⟩
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩⟩
    have hu := hub P hP
    unfold count at hu
    change Nat.card (↑{x : G | P (orderOf x)}) ≤ Nat.card (↑{y : S | P (orderOf y)}) at hu
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hu
    simpa only [Set.ncard_coe_finset] using
      (Set.ncard_le_ncard hleft).trans (hu.trans (Set.ncard_le_ncard hright))
  obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,heq⟩),
    fun x => (Finset.mem_filter.mp (hf x)).2⟩

theorem quotient_count [Finite S] (f : G ≃ S) (h : ∀ x, orderOf x ∣ orderOf (f x))
    (π : G →* Q) (surj : Function.Surjective π) (P : ℕ → Prop) (hp : Upward P) :
    Nat.card π.ker * count Q P ≤ count S P := by
  choose s hs using surj
  let D := π.ker × {y : Q // P (orderOf y)}
  let lift : D → G := fun z => z.1.val * s z.2.val
  have proj (z : D) : π (lift z) = z.2.val := by
    simp only [lift, map_mul, MonoidHom.mem_ker.mp z.1.property, one_mul, hs]
  have hl : Function.Injective lift := by
    rintro ⟨k,y⟩ ⟨l,z⟩ he
    have hy : y = z := Subtype.ext ((proj (k,y)).symm.trans
      ((congrArg π he).trans (proj (l,z))))
    subst z
    have hk : k = l := Subtype.ext (mul_right_cancel (show k.val * s y.val = l.val * s y.val from he))
    rw [hk]
  have hP (z : D) : P (orderOf (f (lift z))) := by
    apply hp ((orderOf_map_dvd π (lift z)).trans (h (lift z)))
    rw [proj]
    exact z.2.property
  unfold count
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective
    (fun z : D => (⟨f (lift z),hP z⟩ : {x : S // P (orderOf x)}))
    (fun _ _ he => hl (f.injective (congrArg Subtype.val he)))

/-- The inverse image of every p-element is in the kernel of any map
    to a finite group of order coprime to p. -/
theorem prime_power_kernel [Finite G] [Finite Q] (f : G ≃ S)
    (h : ∀ x, orderOf x ∣ orderOf (f x)) (π : G →* Q) (p : ℕ)
    (hc : p.Coprime (Nat.card Q)) :
    count S (fun d => ∃ k : ℕ, d ∣ p ^ k) ≤ Nat.card π.ker := by
  let A := {y : S // ∃ k : ℕ, orderOf y ∣ p ^ k}
  have into (y : A) : f.symm y.val ∈ π.ker := by
    obtain ⟨k,hk⟩ := y.property
    have hd := (orderOf_map_dvd π (f.symm y.val)).trans (h (f.symm y.val))
    rw [f.apply_symm_apply] at hd
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hc.pow_left k) (hd.trans hk) (orderOf_dvd_natCard _)))
  exact Nat.card_le_card_of_injective
    (fun y : A => (⟨f.symm y.val, into y⟩ : π.ker))
    (fun _ _ he => Subtype.ext (f.symm.injective (congrArg Subtype.val he)))

/-- A normal Sylow subgroup in the source forces normality in the target. -/
theorem sylow_normal_transfer [Finite G] [Finite S] (f : G ≃ S)
    (h : ∀ x, orderOf x ∣ orderOf (f x)) {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) [P.Normal] (R : Sylow p S) : R.Normal := by
  let A := {y : S // ∃ k : ℕ, orderOf y ∣ p ^ k}
  have cop : p.Coprime (Nat.card (G ⧸ (P : Subgroup G))) := by
    rw [← Subgroup.index_eq_card]
    exact hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index
  have le := prime_power_kernel f h (QuotientGroup.mk' (P : Subgroup G)) p cop
  rw [QuotientGroup.ker_mk'] at le
  have eq : Nat.card P = Nat.card R := by
    rw [P.card_eq_multiplicity, R.card_eq_multiplicity, Nat.card_congr f]
  have mem (x : R) : ∃ k : ℕ, orderOf x.val ∣ p ^ k := by
    obtain ⟨k,hk⟩ := (isPGroup_iff_orderOf_dvd_pow.mp R.isPGroup) x
    exact ⟨k,(orderOf_map_dvd (R : Subgroup S).subtype x).trans hk⟩
  let i : R → A := fun x => ⟨x.val, mem x⟩
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (congrArg (fun v : A => v.val) he)
  have ha : Nat.card R = Nat.card A :=
    le_antisymm (Nat.card_le_card_of_injective i hi) (le.trans eq.le)
  have surj := ((Nat.bijective_iff_injective_and_card i).mpr ⟨hi, ha⟩).2
  constructor
  intro x hx g
  have ord : orderOf (g * x * g⁻¹) = orderOf x := by
    have hs : SemiconjBy g x (g * x * g⁻¹) := by
      show g * x = g * x * g⁻¹ * g
      group
    exact (hs.orderOf_eq g).symm
  obtain ⟨z,hz⟩ := surj ⟨g * x * g⁻¹, by rw [ord]; exact mem ⟨x,hx⟩⟩
  have hz' : z.val = g * x * g⁻¹ := congrArg (fun v : A => v.val) hz
  exact hz' ▸ z.property

omit [Group S] in
theorem prime_case (hS : (Nat.card S).Prime) (f : G ≃ S) : IsSimpleGroup G := by
  have : Fact (Nat.card S).Prime := ⟨hS⟩
  exact isSimpleGroup_of_prime_card (Nat.card_congr f)

private def weight (p : ℕ) : ℕ := if p = 2 then 15 else if p = 3 then 20 else 12

private theorem weight_bound (p c : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5) (hc : c ∣ 60)
    (h₂ : 2 ∣ c → 2 = p) (h₃ : 3 ∣ c → 3 = p) (h₅ : 5 ∣ c → 5 = p) :
    weight p * c ≤ 60 := by
  have hm : c ∈ Nat.divisors 60 := Nat.mem_divisors.mpr ⟨hc,by decide⟩
  rcases hp with rfl | rfl | rfl
  · exact (show ∀ b ∈ Nat.divisors 60, (3 ∣ b → 3 = 2) → (5 ∣ b → 5 = 2) →
        weight 2 * b ≤ 60 by decide) c hm h₃ h₅
  · exact (show ∀ b ∈ Nat.divisors 60, (2 ∣ b → 2 = 3) → (5 ∣ b → 5 = 3) →
        weight 3 * b ≤ 60 by decide) c hm h₂ h₅
  · exact (show ∀ b ∈ Nat.divisors 60, (2 ∣ b → 2 = 5) → (3 ∣ b → 3 = 5) →
        weight 5 * b ≤ 60 by decide) c hm h₂ h₃

private def part (N : Subgroup G) (p : ℕ) := {x : G | x ∈ N ∧ orderOf x = p}

private theorem part_bound [Finite G] (hG : Nat.card G = 60)
    (sep : ∀ (x : G) (p q : ℕ), (p = 2 ∨ p = 3 ∨ p = 5) →
      (q = 2 ∨ q = 3 ∨ q = 5) → orderOf x = q*p → q = p)
    (N : Subgroup G) [N.Normal] (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    (if p ∣ Nat.card N then weight p else 0) ≤ (part N p).ncard := by
  split
  · rename_i hd
    have pp : p.Prime := by rcases hp with rfl | rfl | rfl <;> decide
    have : Fact p.Prime := ⟨pp⟩
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
    let x : G := z.val
    have hx : orderOf x = p := (orderOf_injective N.subtype Subtype.val_injective z).trans hz
    let C := Subgroup.centralizer ({x} : Set G)
    have excl (q : ℕ) (hq : q = 2 ∨ q = 3 ∨ q = 5) (hdq : q ∣ Nat.card C) : q = p := by
      by_contra hne
      have pq : q.Prime := by rcases hq with rfl | rfl | rfl <;> decide
      have : Fact q.Prime := ⟨pq⟩
      obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' q hdq
      have hw' : orderOf w.val = q := (orderOf_injective C.subtype Subtype.val_injective w).trans hw
      have comm : Commute w.val x := Subgroup.mem_centralizer_singleton_iff.mp w.property
      apply hne
      apply sep (w.val * x) p q hp hq
      rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime, hw', hx]
      rwa [hw', hx, Nat.coprime_primes pq pp]
    have hc := C.card_subgroup_dvd_card
    rw [hG] at hc
    have hb := weight_bound p (Nat.card C) hp hc (excl 2 (by decide))
      (excl 3 (by decide)) (excl 5 (by decide))
    have hi : weight p ≤ C.index := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := C))
      rw [C.index_mul_card,hG]
      exact hb
    have sub : conjugatesOf x ⊆ part N p := by
      intro y hy
      obtain ⟨g,hg⟩ := isConj_iff.mp hy
      have hg' : SemiconjBy g x y := eq_mul_inv_iff_mul_eq.mp hg.symm |>.symm
      exact ⟨hg ▸ Subgroup.Normal.conj_mem x z.property g, (hg'.orderOf_eq g).symm.trans hx⟩
    exact hi.trans ((Subgroup.index_centralizer_eq_ncard x).le.trans (Set.ncard_le_ncard sub))
  · exact Nat.zero_le _

theorem order_sixty [Finite S] [Finite G] (hS : Nat.card S = 60)
    (hsep : ∀ y : S, orderOf y ≠ 6 ∧ orderOf y ≠ 10 ∧ orderOf y ≠ 15)
    (f : G ≃ S) (h : ∀ x, orderOf x ∣ orderOf (f x)) : IsSimpleGroup G := by
  have hG := (Nat.card_congr f).trans hS
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have sep : ∀ (x : G) (p q : ℕ), (p = 2 ∨ p = 3 ∨ p = 5) →
      (q = 2 ∨ q = 3 ∨ q = 5) → orderOf x = q*p → q = p := by
    intro x p q hp hq hx
    obtain ⟨y,hy⟩ := spectrum f h x
    have hs := hsep y
    rw [hy,hx] at hs
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> omega
  refine ⟨fun N hN => ?_⟩
  have hd := N.card_subgroup_dvd_card
  rw [hG] at hd
  have disj (p q : ℕ) (hne : p ≠ q) : Disjoint (part N p) (part N q) :=
    Set.disjoint_left.mpr fun _ ha hb => hne (ha.2.symm.trans hb.2)
  have sub : (part N 2 ∪ part N 3) ∪ part N 5 ⊆ (N : Set G) :=
    Set.union_subset (Set.union_subset (fun _ hmem => hmem.1) (fun _ hmem => hmem.1))
      (fun _ hmem => hmem.1)
  have hu := Set.ncard_le_ncard sub
  rw [Set.ncard_union_eq (Disjoint.union_left (disj 2 5 (by decide)) (disj 3 5 (by decide))),
    Set.ncard_union_eq (disj 2 3 (by decide)), ← Nat.card_coe_set_eq] at hu
  have hl := (Nat.add_le_add (Nat.add_le_add (part_bound hG sep N 2 (by decide))
    (part_bound hG sep N 3 (by decide))) (part_bound hG sep N 5 (by decide))).trans hu
  have arith : ∀ b ∈ Nat.divisors 60, (if 2 ∣ b then weight 2 else 0) +
      (if 3 ∣ b then weight 3 else 0) + (if 5 ∣ b then weight 5 else 0) ≤ b →
      b = 1 ∨ b = 60 := by decide
  exact (arith _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hl).imp
    Subgroup.card_eq_one.mp (fun he => N.eq_top_of_card_eq (he.trans hG.symm))

open Subgroup

private theorem no_large_order [Finite S] [IsSimpleGroup S] (hS : Nat.card S = 60)
    (x : S) (p : ℕ) (hp : p = 3 ∨ p = 5) (hd : p ∣ orderOf x) (hx : 6 ≤ orderOf x) :
    False := by
  have pp : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  let H := zpowers (x ^ (orderOf x / p))
  have hc : Nat.card H = p := (Nat.card_zpowers _).trans
    (orderOf_pow_orderOf_div (orderOf_pos x).ne' hd)
  have hI := H.card_mul_index
  rw [hc,hS] at hI
  have hn : ¬ p ∣ H.index := by rcases hp with rfl | rfl <;> omega
  let P : Sylow p S := (IsPGroup.of_card (hc.trans (pow_one p).symm)).toSylow hn
  let M := normalizer (H : Set S)
  have hm : M ≠ ⊤ := by
    intro he
    have : H.Normal := normalizer_eq_top_iff.mp he
    rcases Subgroup.Normal.eq_bot_or_eq_top H with hb | ht
    · rw [hb,card_bot] at hc
      omega
    · rw [ht,card_top,hS] at hc
      omega
  have hind : 5 ≤ M.index := by
    have core : M.normalCore = ⊥ :=
      (Subgroup.Normal.eq_bot_or_eq_top M.normalCore).resolve_right fun he =>
        hm (top_le_iff.mp (he ▸ M.normalCore_le))
    have hi := M.index_normalCore_le_factorial_index
    rw [core,index_bot,hS] at hi
    by_contra! he
    exact (show ¬ 60 ≤ Nat.factorial 4 by decide)
      (hi.trans (Nat.factorial_le (by omega)))
  have hmod : M.index ≡ 1 [MOD p] := by
    change (normalizer (P : Set S)).index ≡ 1 [MOD p]
    rw [← P.card_eq_index_normalizer]
    exact card_sylow_modEq_one p S
  have hin : 6 ≤ M.index := by
    have hne : M.index ≠ 5 := by
      intro he
      rw [he] at hmod
      rcases hp with rfl | rfl <;> revert hmod <;> decide
    omega
  have hnc : ¬ M ≤ centralizer (H : Set S) := by
    intro hle
    let φ := MonoidHom.transferSylow P hle
    rcases Subgroup.Normal.eq_bot_or_eq_top φ.ker with hb | ht
    · have hi := Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp hb)
      change Nat.card S ≤ Nat.card H at hi
      rw [hS,hc] at hi
      omega
    · have hnd : ¬ p ∣ Nat.card φ.ker := MonoidHom.not_dvd_card_ker_transferSylow P hle
      rw [ht,card_top,hS] at hnd
      rcases hp with rfl | rfl <;> omega
  have hs : H ≤ zpowers x := zpowers_le.mpr (pow_mem (mem_zpowers x) _)
  have hz : zpowers x ≤ centralizer (H : Set S) :=
    (zpowers x).le_centralizer.trans (centralizer_le hs)
  have hlt : zpowers x < M := lt_of_le_of_ne (hz.trans (centralizer_le_normalizer _))
    (fun he => hnc (he ▸ hz))
  have hdiv := card_dvd_of_le hlt.le
  have hgt := card_lt_of_lt hlt
  rw [Nat.card_zpowers] at hdiv hgt
  obtain ⟨b,hb⟩ := hdiv
  have h2 : 2 ≤ b := by
    by_contra! hsmall
    interval_cases b <;> simp_all only [mul_zero, mul_one] <;> omega
  have hi := M.card_mul_index
  rw [hb,hS] at hi
  have hl := Nat.mul_le_mul (Nat.mul_le_mul hx h2) hin
  omega

/-- The full implication for an arbitrary simple target of cardinality 60. -/
theorem simple_target_sixty [Finite S] [IsSimpleGroup S] [Finite G] (hS : Nat.card S = 60)
    (hf : ∃ f : G ≃ S, ∀ x : G, orderOf x ∣ orderOf (f x)) : IsSimpleGroup G := by
  obtain ⟨f,h⟩ := hf
  apply order_sixty hS _ f h
  intro x
  exact ⟨fun he => no_large_order hS x 3 (by decide) (by rw [he]; decide) (by omega),
    fun he => no_large_order hS x 5 (by decide) (by rw [he]; decide) (by omega),
    fun he => no_large_order hS x 5 (by decide) (by rw [he]; decide) (by omega)⟩

#print axioms spectrum
#print axioms hall_criterion
#print axioms quotient_count
#print axioms prime_power_kernel
#print axioms sylow_normal_transfer
#print axioms prime_case
#print axioms order_sixty
#print axioms simple_target_sixty

end Kourovka.«21.2».Partial
