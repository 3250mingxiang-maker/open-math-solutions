import ArithmeticDegree

/-!
# Normal subgroups at the first possible noncore dimension

This records the restriction and centrality steps. No assertion about
the full mixed test in other fields is used or claimed here.
-/

namespace SylowWeights

open MulAction Subgroup SylowTransfer SylowAssembly SylowPower SylowOdd SylowFailure

/- ## The number of weights and the scalar field degree -/

section WeightDegree

attribute [local instance] SylowOdd.finiteEnd SylowOdd.finiteTransform

variable {r : ℕ} [Fact r.Prime] {G V : Type} [Group G] [AddCommGroup V]
    [Module (ZMod r) V] {χ : Linear (ZMod r) G V} {T : Subgroup G} [T.Normal]
open SylowAbelian
variable [Finite V]

theorem weight_rank (hi : irreducibleOn χ) (ha : commInside T) (D : Weight χ T) :
    Module.finrank (ZMod r) V = Nat.card (Weight χ T) * Module.finrank (ZMod r) (room D) := by
  classical
  let := Fintype.ofFinite (Weight χ T)
  let F := fun x : (∀ B : Weight χ T, room B) => ∑ B, (x B).val
  have hb : Function.Bijective F := by
    constructor
    · intro x y he
      funext B
      exact Subtype.ext (components_equal ha (fun B => (x B).val) (fun B => (y B).val)
        (fun D => (x D).property) (fun D => (y D).property) he B)
    intro y
    obtain ⟨v,hv,he⟩ := decompose (T:=T) hi y
    exact ⟨fun B => ⟨v B,hv B⟩,he⟩
  have h := (Nat.card_congr (Equiv.ofBijective F hb)).symm
  rw [Nat.card_pi] at h
  have h' : Nat.card V = Nat.card (room D) ^ Nat.card (Weight χ T) := by
    rw [h,Nat.card_eq_fintype_card (α:=Weight χ T),← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_congr rfl fun B _ => (same_sizes hi ha B D).1
  rw [Module.natCard_eq_pow_finrank (K:=ZMod r) (V:=V),
    Module.natCard_eq_pow_finrank (K:=ZMod r) (V:=room D),
    Nat.card_eq_fintype_card,ZMod.card,← pow_mul,mul_comm] at h'
  exact Nat.pow_right_injective (Fact.out : r.Prime).one_lt h'

omit [T.Normal] in
theorem algebra_divisor {ρ : Linear (ZMod r) G V} (hF : IsField (operators ρ)) :
    Module.finrank (ZMod r) (operators ρ) ∣ Module.finrank (ZMod r) V := by
  let L := operators ρ
  let := hF.toField
  rw [← Module.finrank_mul_finrank (ZMod r) L V]
  exact dvd_mul_right _ _

theorem weight_divides (hi : irreducibleOn χ) (ha : commInside T) (D : Weight χ T) :
    Module.finrank (ZMod r) (fieldAt ha D) ∣ Module.finrank (ZMod r) V := by
  rw [weight_rank hi ha D]
  exact (algebra_divisor (ρ:=onWeight ha D) (field_at ha D)).trans (dvd_mul_left _ _)

variable {p e : ℕ} [Fact p.Prime] [Finite G]

theorem field_central (hp : active p G = ⊤) (hi : irreducibleOn χ)
    (hd : ¬p ∣ Module.finrank (ZMod r) V)
    (ha : commInside T) (D : Weight χ T) (hh : hereGroup ⊤ D = ⊤) :
    centralizes (onWeight ha D).range (here ⊤ D).range := by
  have h := here_normal ha ⊤ D
  have hv : ¬p ∣ Nat.card (conjugation h).range :=
    fun hd' => hd ((hd'.trans (field_divides (field_at ha D) h)).trans (weight_divides hi ha D))
  have htop : active p (hereGroup ⊤ D) = ⊤ := by
    rw [hh]
    let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
    exact active_onto (q:=e.toMonoidHom) e.surjective hp
  have hact := active_onto (conjugation h).rangeRestrict_surjective
    (active_onto (here ⊤ D).rangeRestrict_surjective htop)
  have : Finite (conjugation h).range := Finite.of_surjective _ (conjugation h).rangeRestrict_surjective
  have he := hact.symm.trans (absent_active hv)
  intro a m
  have hx : conjugation h m = 1 :=
    congrArg Subtype.val (mem_bot.mp (he.le (mem_top ((conjugation h).rangeRestrict m))))
  exact (mul_inv_eq_iff_eq_mul.mp (show m.val*a.val*m.val⁻¹ = a.val from
    congrArg Subtype.val (DFunLike.congr_fun hx a))).symm

theorem normal_central [Group.IsSolvable G] (hp : active p G = ⊤) (ho : Odd p)
    (he : isPeriod p 2 e) (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : ¬p ∣ Module.finrank (ZMod r) V) (hd' : ¬2^(e*p) ∣ Module.finrank (ZMod r) V)
    (ha : commInside T) : T ≤ center G := by
  classical
  let := Fintype.ofFinite (Weight χ T)
  have ht (D : Weight χ T) : hereGroup ⊤ D = ⊤ := by
    have h : (stabilizer G D).index ∣ Module.finrank (ZMod r) V := by
      have h1 : orbit G D = Set.univ := Set.eq_univ_of_forall fun B => reach_weight hi ha D B
      rw [index_stabilizer,h1,Set.ncard_univ]
      exact ⟨_,weight_rank hi ha D⟩
    rw [hereGroup,top_inf_eq]
    exact active_index G hp ho he _ (fun h' => hd (h'.trans h)) (fun h' => hd' (h'.trans h))
  intro a ha'
  apply mem_center_iff.mpr
  intro g
  apply hf
  apply LinearEquiv.ext
  intro v
  obtain ⟨u,hu,rfl⟩ := decompose (T:=T) hi v
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro D _
  have h := field_central hp hi hd ha D (ht D)
  let t : (onWeight ha D).range := ⟨_,⟨a,ha'⟩,rfl⟩
  let b := atHere ⊤ D (mem_top g) ((ht D).ge (mem_top g)).2
  rw [map_mul,map_mul]
  exact congrArg Subtype.val (commute_apply h t b (⟨u D, hu D⟩ : room D)).symm

theorem full_restriction [Group.IsSolvable (active p G)] (hp : Odd p)
    (he : isPeriod p 2 e) (hr : r ≠ 2) (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : ¬p ∣ Module.finrank (ZMod r) V) (h2 : Module.finrank (ZMod r) V ^ 2 ≤ 2^(e*p))
    (hn : ¬IsPGroup p (active p G)) : irreducibleOn (χ.comp (active p G).subtype) := by
  let D := active p G
  obtain ⟨U,hu⟩ := choose_part hi D
  have hall : U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    by_contra hne
    have hlt := lt_of_le_of_ne (Submodule.finrank_le U) hne
    let π := onPart hu
    have : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
    have : Group.IsSolvable π.range := Group.isSolvable_of_surjective π.rangeRestrict_surjective
    have hir : irreducibleOn π.range.subtype := by
      obtain ⟨h0,hU⟩ := simple_part hu
      exact ⟨h0,fun A hA => hU A fun x => hA (π.rangeRestrict x)⟩
    have : Nontrivial U := hir.1
    have hbound : smallDegree p e (Module.finrank (ZMod r) U) := by
      refine ⟨fun h => hd (h.trans (part_divides hi hu)),fun h => ?_⟩
      exact (lt_of_lt_of_le (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)) h2).not_ge
        (Nat.le_of_dvd (pow_pos (Module.finrank_pos (R:=ZMod r) (M:=U)) _) h)
    exact hn (abelian_active (commutative_part hf hi hu
      (small_irreducible (active_onto π.rangeRestrict_surjective (active_self p)) hp he hr
        π.range.subtype_injective hir hbound)))
  refine ⟨hi.1,fun W hW => ?_⟩
  by_cases hw : W = ⊥
  · exact Or.inl hw
  let B := AddSubgroup.toZModSubmodule r W
  have hb : B ≠ ⊥ := fun e => hw (by change B.toAddSubgroup = ⊥; rw [e]; rfl)
  have ht : U ≤ B := hu.2 ⟨hW,hb⟩ (by rw [hall]; exact le_top)
  refine Or.inr (top_unique fun x _ => ?_)
  exact ht (hall.ge Submodule.mem_top)

theorem central_in_active [Group.IsSolvable (active p G)] (hp : Odd p)
    (he : isPeriod p 2 e) (hr : r ≠ 2) (hf : Function.Injective χ) (hi : irreducibleOn χ)
    (hd : ¬p ∣ Module.finrank (ZMod r) V) (h2 : Module.finrank (ZMod r) V ^ 2 ≤ 2^(e*p))
    (hn : ¬IsPGroup p (active p G)) (ht : T ≤ active p G) (ha : commInside T) :
    T ≤ insideCenter (active p G) := by
  have hir := full_restriction hp he hr hf hi hd h2 hn
  have hlt : ¬ 2^(e*p) ∣ Module.finrank (ZMod r) V := by
    intro h
    have ht' := Nat.le_of_dvd (by
      have : Nontrivial V := hi.1
      exact Module.finrank_pos (R:=ZMod r) (M:=V)) h
    have hpos : 1 < 2^(e*p) := Nat.one_lt_pow (Nat.mul_pos he.1 (Fact.out : p.Prime).pos).ne'
      (by decide)
    nlinarith
  have hs : commInside (T.subgroupOf (active p G)) :=
    fun _ h _ h' => Subtype.ext (ha _ h _ h').eq
  have hcen := normal_central (active_self p) hp he
    (hf.comp (active p G).subtype_injective) hir hd hlt hs
  intro a hx
  refine ⟨ht hx,mem_centralizer_iff.mpr fun g hg => ?_⟩
  exact congrArg Subtype.val (mem_center_iff.mp (hcen (show
    (⟨a,ht hx⟩ : active p G) ∈ T.subgroupOf (active p G) from hx)) ⟨g,hg⟩)

omit [Finite V] [Finite G] [T.Normal] in
theorem central_moves (hf : Function.Injective χ) (hi : irreducibleOn (χ.comp T.subtype))
    {g : G} (hc : g ∈ centralizer (T : Set G)) (hne : g ≠ 1)
    {v : V} (he : χ g v = v) : v = 0 := by
  let b := (χ g).toLinearMap - 1
  have hb : respects (χ.comp T.subtype) b := by
    intro x u
    change χ g (χ x.val u) - χ x.val u = χ x.val (χ g u - u)
    rw [map_sub,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
      mem_centralizer_iff.mp hc _ x.property]
  have ht : b ≠ 0 := fun e => hne (hf (by
    rw [map_one]
    exact LinearEquiv.ext fun x => sub_eq_zero.mp (LinearMap.congr_fun e x)))
  exact simple_scalar hi _ hb ht (show b v = b 0 by rw [map_zero]; exact sub_eq_zero.mpr he)

omit [Finite V] [Finite G] [T.Normal] in
theorem central_negative (hf : Function.Injective χ) (hi : irreducibleOn (χ.comp T.subtype))
    {g : G} (hc : g ∈ centralizer (T : Set G)) (h : g^2 = 1) (hne : g ≠ 1)
    (v : V) : χ g v = -v := by
  apply eq_neg_of_add_eq_zero_left
  apply central_moves hf hi hc hne
  rw [map_add,← mul_apply_eq_comp,← map_mul,← pow_two,h,map_one,add_comm]
  rfl

end WeightDegree

end SylowWeights

#print axioms SylowWeights.weight_rank
#print axioms SylowWeights.algebra_divisor
#print axioms SylowWeights.weight_divides
#print axioms SylowWeights.field_central
#print axioms SylowWeights.normal_central
#print axioms SylowWeights.full_restriction
#print axioms SylowWeights.central_in_active
#print axioms SylowWeights.central_moves
#print axioms SylowWeights.central_negative
