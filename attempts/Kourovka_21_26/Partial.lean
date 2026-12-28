import FormalConjecturesUtil

/-! Sufficient conditions for Kourovka 21.26. No use of the conjecture. -/

namespace Synchronization

open MulAction

variable {G : Type} [Group G] [Finite G]

/-- A diagonal action is transitive if all factors are transitive and the
cardinalities of distinct factors are relatively prime. -/
theorem diagonal_transitive {ι : Type} [Fintype ι] (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, MulAction G (X i)] [∀ i, IsPretransitive G (X i)]
    (hc : Pairwise fun i j => Nat.Coprime (Nat.card (X i)) (Nat.card (X j)))
    (a b : ∀ i, X i) : ∃ x : G, x • a = b := by
  have hd (i : ι) : Nat.card (X i) ∣ (stabilizer G a).index := by
    rw [← index_stabilizer_of_transitive G (a i)]
    apply Subgroup.index_dvd_of_le
    intro g hg
    exact mem_stabilizer_iff.mpr (congrFun (mem_stabilizer_iff.mp hg) i)
  have hd' : Nat.card (∀ i, X i) ∣ (stabilizer G a).index := by
    rw [Nat.card_pi]
    exact Fintype.prod_dvd_of_isRelPrime
      (fun _ _ hij => Nat.coprime_iff_isRelPrime.mp (hc hij)) hd
  have le := Nat.le_of_dvd Subgroup.index_pos hd'
  rw [index_stabilizer] at le
  have full : orbit G a = Set.univ := by
    by_contra h
    exact (Set.ncard_lt_card h).not_ge le
  exact mem_orbit_iff.mp (show b ∈ orbit G a by rw [full]; exact Set.mem_univ _)

abbrev Idx (G : Type) := ↥(Nat.card G).primeFactors

abbrev meet (P : Subgroup G) (g : G) : Subgroup G :=
  P ⊓ P.map (MulAut.conj g).toMonoidHom

theorem exists_minimal_choice (P : Subgroup G) :
    ∃ x : G, Minimal (· ∈ Set.range (meet P)) (meet P x) := by
  have h := exists_minimal_of_wellFoundedLT (· ∈ Set.range (meet P))
    ⟨meet P 1, 1, rfl⟩
  obtain ⟨M,hM⟩ := h
  obtain ⟨g,rfl⟩ := hM.1
  exact ⟨g,hM⟩

/-- In this case every list of individually attainable intersections is attainable. -/
theorem prescribe_of_coprime
    (hc : Pairwise fun i j : Idx G =>
      Nat.Coprime (Nat.card (Sylow (i : ℕ) G)) (Nat.card (Sylow (j : ℕ) G)))
    (H : (p : Idx G) → Sylow (p : ℕ) G) (t : Idx G → G) :
    ∃ x : G, ∀ p, meet (H p) x = meet (H p) (t p) := by
  let hp : ∀ p : Idx G, Fact (p : ℕ).Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let act : ∀ p : Idx G, IsPretransitive G (Sylow (p : ℕ) G) :=
    fun p => by let _ := hp p; infer_instance
  obtain ⟨x,hx⟩ := diagonal_transitive (G := G) (fun p : Idx G => Sylow (p : ℕ) G)
    hc H (fun p => t p • H p)
  refine ⟨x, fun p => ?_⟩
  exact congrArg (fun Q : Sylow (p : ℕ) G => (H p : Subgroup G) ⊓ Q.toSubgroup)
    (congrFun hx p)

theorem sync_of_coprime
    (hc : Pairwise fun i j : Idx G =>
      Nat.Coprime (Nat.card (Sylow (i : ℕ) G)) (Nat.card (Sylow (j : ℕ) G)))
    (H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    ∃ x : G, ∀ p : (Nat.card G).primeFactors,
      Minimal
        (· ∈ Set.range fun g : G ↦
          (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
        ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  choose t ht using fun p => exists_minimal_choice (H p : Subgroup G)
  obtain ⟨x,hx⟩ := prescribe_of_coprime hc H t
  refine ⟨x, fun p => ?_⟩
  change Minimal (· ∈ Set.range (meet (H p : Subgroup G))) (meet (H p) x)
  rw [hx p]
  exact ht p

theorem sync_of_two_primes (h : (Nat.card G).primeFactors.card ≤ 2)
    (H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    ∃ x : G, ∀ p : (Nat.card G).primeFactors,
      Minimal
        (· ∈ Set.range fun g : G ↦
          (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
        ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  refine sync_of_coprime ?_ H
  intro i j hij
  have hp : Fact (i : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have hq : Fact (j : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors j.property⟩
  by_contra hn
  obtain ⟨r,hr,hri,hrj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hrG := hri.trans ((H i).card_dvd_index.trans (H i).toSubgroup.index_dvd_card)
  have hrmem := hr.mem_primeFactors hrG (Nat.card_pos (α := G)).ne'
  have hir : (i : ℕ) ≠ r := fun e => not_dvd_card_sylow (i : ℕ) G (e.symm ▸ hri)
  have hjr : (j : ℕ) ≠ r := fun e => not_dvd_card_sylow (j : ℕ) G (e.symm ▸ hrj)
  have hij' : (i : ℕ) ≠ (j : ℕ) := fun e => hij (Subtype.ext e)
  have sub : ({(i : ℕ), (j : ℕ), r} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨i.property, j.property, hrmem⟩
  have bad := (Finset.card_le_card sub).trans h
  simp [hij',hir,hjr] at bad

omit [Finite G] in
/-- A coprime element centralizing the kernel commutes with any element
with which it commutes modulo that kernel. -/
theorem commute_lift (N : Subgroup G) (x y : G)
    (hcop : Nat.Coprime (orderOf x) (Nat.card N))
    (hc : ∀ z ∈ N, Commute x z) (h : x⁻¹ * (y * x * y⁻¹) ∈ N) :
    Commute x y := by
  let z := x⁻¹ * (y * x * y⁻¹)
  have e : x * z = MulAut.conj y x := mul_inv_cancel_left x _
  have dz : orderOf z ∣ orderOf x := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    calc
      z ^ orderOf x = (x * z) ^ orderOf x := by
        rw [(hc z h).mul_pow, pow_orderOf_eq_one, one_mul]
      _ = 1 := by rw [e, ← map_pow, pow_orderOf_eq_one, map_one]
  have ez : z = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hcop dz (N.orderOf_dvd_natCard h))
  rw [ez, mul_one, MulAut.conj_apply] at e
  exact (eq_mul_inv_iff_mul_eq.mp e : x * y = y * x)

open scoped Pointwise

theorem restriction (N : Subgroup G) [N.Normal] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : ∃ R : Sylow p N, R.toSubgroup = P.comap N.subtype := by
  let R : Sylow p N := Sylow.nonempty.some
  obtain ⟨Q,hQ⟩ := R.exists_comap_subtype_eq
  obtain ⟨g,rfl⟩ := exists_smul_eq G Q P
  refine ⟨(MulAut.conjNormal g : MulAut N) • R, ?_⟩
  rw [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def, ← hQ]
  ext z
  change z ∈ (Q.comap N.subtype).map (MulAut.conjNormal g : MulAut N).toMonoidHom ↔
    (z : G) ∈ Q.toSubgroup.map (MulAut.conj g).toMonoidHom
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_comap,
    Subgroup.coe_subtype, MulAut.conjNormal_symm_apply, MulAut.conj_symm_apply]

variable {ι : Type} {p : ι → ℕ}

def translated (K : Type) [Group K] (p : ι → ℕ) : Prop :=
  ∀ L R : (i : ι) → Sylow (p i) K, ∃ a : K, ∀ i,
    Minimal (· ∈ Set.range fun g : K => (L i).toSubgroup ⊓ (g • R i).toSubgroup)
      ((L i).toSubgroup ⊓ (a • R i).toSubgroup)

/-- A quotient where every required intersection can simultaneously be trivial
can be put on top of any normal subgroup satisfying the translated version. -/
theorem glue_zero_quotient [∀ i, Fact (p i).Prime]
    {Q : Type} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (hbase : translated f.ker p)
    (htop : ∀ L R : (i : ι) → Sylow (p i) Q, ∃ b : Q, ∀ i,
      (L i).toSubgroup ⊓ (b • R i).toSubgroup = ⊥) :
    translated G p := by
  intro L R
  obtain ⟨b,hb⟩ := htop (fun i => (L i).mapSurjective hf) (fun i => (R i).mapSurjective hf)
  obtain ⟨x,rfl⟩ := hf b
  choose P hP using fun i => restriction f.ker (L i)
  choose U hU using fun i => restriction f.ker (x • R i)
  obtain ⟨a,ha⟩ := hbase P U
  let z := (a : G) * x
  have upper (i : ι) : (L i).toSubgroup ⊓ (z • R i).toSubgroup ≤ f.ker := by
    intro y hy
    change f y = 1
    rw [← Subgroup.mem_bot (G := Q), ← hb i]
    refine ⟨⟨y,hy.1,rfl⟩,?_⟩
    obtain ⟨v,hv,he⟩ : ∃ v ∈ (R i).toSubgroup, z * v * z⁻¹ = y := hy.2
    refine ⟨f v,⟨v,hv,rfl⟩,?_⟩
    have fa : f (a : G) = 1 := a.property
    change f x * f v * (f x)⁻¹ = f y
    rw [← he]
    simp only [z,map_mul,map_inv,fa,one_mul]
  have rel (i : ι) :
      (P i).toSubgroup ⊓ (a • U i).toSubgroup =
      ((L i).toSubgroup ⊓ (z • R i).toSubgroup).comap f.ker.subtype := by
    dsimp only [z]
    rw [mul_smul, hP i, Sylow.smul_def (g := a), Sylow.pointwise_smul_def,
        Subgroup.pointwise_smul_def, hU i]
    ext y
    change (y.val ∈ (L i).toSubgroup ∧
      y ∈ ((x • R i).comap f.ker.subtype).map (MulAut.conj a).toMonoidHom) ↔
      (y.val ∈ (L i).toSubgroup ∧
      y.val ∈ (x • R i).toSubgroup.map (MulAut.conj (a : G)).toMonoidHom)
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
    rfl
  refine ⟨z, fun i => ⟨⟨z,rfl⟩, ?_⟩⟩
  rintro _ ⟨y,rfl⟩ hy
  obtain ⟨V,hV⟩ := restriction f.ker (y • R i)
  obtain ⟨d,hd⟩ := exists_smul_eq f.ker (U i) V
  have hm := ha i
  rw [rel i] at hm
  have hin : (P i).toSubgroup ⊓ (d • U i).toSubgroup =
      ((L i).toSubgroup ⊓ (y • R i).toSubgroup).comap f.ker.subtype := by
    rw [hd,hP i,hV]
    rfl
  have hle := hm.2 ⟨d,hin⟩ (Subgroup.comap_mono hy)
  intro w hw
  exact hle (show (⟨w,upper i hw⟩ : f.ker) ∈
    ((L i).toSubgroup ⊓ (z • R i).toSubgroup).comap f.ker.subtype from hw)

omit [Finite G] in
theorem diagonal_of_translated (ht : translated G (fun i : Idx G => (i : ℕ)))
    (H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    ∃ x : G, ∀ p : (Nat.card G).primeFactors,
      Minimal
        (· ∈ Set.range fun g : G ↦
          (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
        ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) :=
  ht H H

end Synchronization

#print axioms Synchronization.diagonal_transitive
#print axioms Synchronization.exists_minimal_choice
#print axioms Synchronization.prescribe_of_coprime
#print axioms Synchronization.sync_of_coprime
#print axioms Synchronization.sync_of_two_primes
#print axioms Synchronization.commute_lift
#print axioms Synchronization.restriction
#print axioms Synchronization.glue_zero_quotient
#print axioms Synchronization.diagonal_of_translated
