import FormalConjecturesUtil

/-!
# Transport across commuting orbits and prescribed parity

For commuting actions of coprime order, transport between two orbits of the
second action is unique. The second part records the parity equations on a
translated subset and their specialization when the sign changes are pure.
-/

namespace SylowTransport

open MulAction

section Orbits

variable {G H I : Type} [Group G] [Group H] [MulAction G I] [MulAction H I]

theorem common_move (cop : Nat.Coprime (Nat.card G) (Nat.card H))
    (comm : ∀ (g : G) (h : H) (i : I), g • h • i = h • g • i)
    (g : G) (h : H) (i : I) (eq : g • i = h • i) : g • i = i := by
  have same (n : ℕ) : g ^ n • i = h ^ n • i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, comm, eq, ← mul_smul, pow_succ]
  have a : period g i ∣ Nat.card G := by
    refine dvd_trans (pow_smul_eq_iff_period_dvd.mp ?_) (orderOf_dvd_natCard g)
    rw [pow_orderOf_eq_one, one_smul]
  have b : period g i ∣ Nat.card H := by
    refine dvd_trans (pow_smul_eq_iff_period_dvd.mp ?_) (orderOf_dvd_natCard h)
    rw [same, pow_orderOf_eq_one, one_smul]
  have p := (cop.coprime_dvd_left a).eq_one_of_dvd b
  simpa only [p,pow_one] using pow_period_smul g i

theorem unique_transport (cop : Nat.Coprime (Nat.card G) (Nat.card H))
    (comm : ∀ (g : G) (h : H) (i : I), g • h • i = h • g • i)
    (g k : G) (i : I) (he : g • i ∈ orbit H (k • i)) :
    ∀ j ∈ orbit H i, g • j = k • j := by
  obtain ⟨h,hh⟩ := mem_orbit_iff.mp he
  have fix : (k⁻¹ * g) • i = i := by
    apply common_move cop comm _ h
    rw [mul_smul, ← hh, comm, inv_smul_smul]
  have basic : g • i = k • i := by
    simpa only [mul_smul,smul_inv_smul] using congrArg (k • ·) fix
  intro j hj
  obtain ⟨t,rfl⟩ := mem_orbit_iff.mp hj
  rw [comm, basic, comm k]

theorem orbit_faithful (cop : Nat.Coprime (Nat.card G) (Nat.card H))
    (comm : ∀ (g : G) (h : H) (i : I), g • h • i = h • g • i)
    (g : G) (he : ∀ i : I, g • i ∈ orbit H i) : ∀ i : I, g • i = i := by
  intro i
  obtain ⟨h,hh⟩ := mem_orbit_iff.mp (he i)
  exact common_move cop comm g h i hh.symm

end Orbits

section Signs

variable {I G : Type} [Group G] [MulAction G I]

/-- Negative signs are encoded by one. The offset is indexed at the source. -/
def Signed (offset : G → I → ZMod 2) : Prop :=
  ∀ g h i, offset (g*h) i = offset g (h • i) + offset h i

theorem parity (offset : G → I → ZMod 2) (hs : Signed offset)
    (C Z : Set I) (K : Set G)
    (trans : ∀ v w : I → ZMod 2, ∃ h ∈ K, ∀ j ∈ C, v (h • j) + offset h j = w j)
    (y : G) (carry : ∀ i ∈ Z, y • i ∈ C) (v r : I → ZMod 2) :
    ∃ h ∈ K, ∀ i ∈ Z, v ((h*y) • i) + offset (h*y) i = r i := by
  obtain ⟨h,hk,hh⟩ := trans v (fun j => r (y⁻¹ • j) - offset y (y⁻¹ • j))
  refine ⟨h,hk,?_⟩
  intro i hi
  rw [mul_smul, hs, ← add_assoc, hh _ (carry i hi), inv_smul_smul, sub_add_cancel]

/-- In a split signed action it is enough to vary the pure signs. -/
theorem pure_parity (offset : G → I → ZMod 2) (C Z : Set I)
    (trans : ∀ v w : I → ZMod 2, ∃ h : G, ∀ j ∈ C, v (h • j) + offset h j = w j)
    (y : G) (carry : ∀ i ∈ Z, y • i ∈ C)
    (E : Set (I → ZMod 2)) (split : ∀ g, offset g ∈ E)
    (normal : ∀ b ∈ E, (fun i => b (y • i)) ∈ E) (r : I → ZMod 2) :
    ∃ b ∈ E, ∀ i ∈ Z, b i = r i := by
  obtain ⟨h,hh⟩ := trans (fun _ => 0) (fun j => r (y⁻¹ • j))
  refine ⟨_,normal _ (split h),?_⟩
  intro i hi
  simpa only [zero_add,inv_smul_smul] using hh _ (carry i hi)

end Signs

end SylowTransport

#print axioms SylowTransport.common_move
#print axioms SylowTransport.unique_transport
#print axioms SylowTransport.orbit_faithful
#print axioms SylowTransport.parity
#print axioms SylowTransport.pure_parity
