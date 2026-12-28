import FormalConjecturesUtil

/-!
# A normal layer of a Sylow coset action

A normal subgroup of order prime to p contributes its conjugation action
as an independent factor of the coset action restricted to a p-subgroup.
The choice of a section here is for one prime at a time.
-/

namespace SylowLayer

open MulAction Subgroup

variable {p : ℕ} {L X Y : Type} [Group L] [MulAction L X] [MulAction L Y]

@[instance_reducible] def fiberAction (q : X → Y)
    (hq : ∀ (g : L) x, q (g • x) = g • q x) (y : Y) :
    MulAction (stabilizer L y) {x // q x = y} where
  smul g x := ⟨g.val • x.val, by rw [hq, x.property]; exact g.property⟩
  one_smul x := Subtype.ext (one_smul L x.val)
  mul_smul g h x := Subtype.ext (mul_smul g.val h.val x.val)

/-- Fixed lifts of orbit representatives define a section on all orbits. -/
theorem equivariant_section (q : X → Y) (hq : ∀ (g : L) x, q (g • x) = g • q x)
    (hlift : ∀ y, ∃ x, q x = y ∧ ∀ g : L, g • y = y → g • x = x) :
    ∃ s : Y → X, Function.RightInverse s q ∧ ∀ (g : L) y, s (g • y) = g • s y := by
  classical
  choose z hz hfix using hlift
  let orb := Quotient.mk (orbitRel L Y)
  have hr (y : Y) : ∃ g : L, g • (orb y).out = y :=
    orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (orb y)).symm)
  choose a ha using hr
  refine ⟨fun y => a y • z (orb y).out, ?_, ?_⟩
  · intro y
    exact (hq _ _).trans (by rw [hz, ha])
  intro g y
  have he : orb (g • y) = orb y := Quotient.sound (orbitRel_apply.mpr ⟨g,rfl⟩)
  have h := ha (g • y)
  rw [he] at h
  have h' := hfix (orb y).out ((a (g • y))⁻¹ * (g * a y)) (by
    rw [mul_smul, mul_smul, ha, inv_smul_eq_iff]
    exact h.symm)
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h'
  change a (g • y) • z (orb (g • y)).out = g • a y • z (orb y).out
  rw [he]
  exact h'.symm

theorem coprime_section [Fact p.Prime] (hL : IsPGroup p L) (q : X → Y)
    (hq : ∀ (g : L) x, q (g • x) = g • q x)
    (hc : ∀ y, ¬p ∣ Nat.card {x // q x = y}) :
    ∃ s : Y → X, Function.RightInverse s q ∧ ∀ (g : L) y, s (g • y) = g • s y := by
  apply equivariant_section q hq
  intro y
  let := fiberAction q hq y
  obtain ⟨x, hx⟩ := (hL.to_subgroup (stabilizer L y)).nonempty_fixed_point_of_prime_not_dvd_card
    {t // q t = y} (hc y)
  exact ⟨x.val, x.property, fun g hg =>
    congrArg Subtype.val (mem_fixedPoints.mp hx (⟨g,hg⟩ : stabilizer L y))⟩

variable {G : Type} [Group G] {A P : Subgroup G}

def lower (A P : Subgroup G) : G ⧸ P → G ⧸ (A ⊔ P) :=
  quotientMapOfLE le_sup_right

theorem lower_smul (g : P) (x : G ⧸ P) :
    lower A P (g • x) = g • lower A P x :=
  QuotientGroup.induction_on x fun _ => rfl

variable [A.Normal]

theorem lower_invariant (a : A) (x : G ⧸ P) : lower A P (a • x) = lower A P x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change ((a.val * g : G) : G ⧸ (A ⊔ P)) = (g : G ⧸ (A ⊔ P))
    apply Eq.symm
    rw [QuotientGroup.eq, ← mul_assoc]
    have h := Normal.conj_mem a.val a.property g⁻¹
    rw [inv_inv] at h
    exact (le_sup_left : A ≤ A ⊔ P) h

theorem lower_transitive {x y : G ⧸ P} (he : lower A P x = lower A P y) :
    ∃ a : A, a • x = y := by
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective y
  change (s : G ⧸ (A ⊔ P)) = (t : G ⧸ (A ⊔ P)) at he
  obtain ⟨a,ha,b,hb,hab⟩ := mem_sup_of_normal_left.mp (QuotientGroup.eq.mp he)
  refine ⟨⟨s * a * s⁻¹, Normal.conj_mem a ha s⟩, ?_⟩
  change ((s * a * s⁻¹ * s : G) : G ⧸ P) = (t : G ⧸ P)
  rw [mul_assoc, inv_mul_cancel, mul_one, ← QuotientGroup.mk_mul_of_mem (s*a) hb,
    mul_assoc, hab, mul_inv_cancel_left]

theorem lower_free (hd : Disjoint A P) (x : G ⧸ P) : Function.Injective (fun a : A => a • x) := by
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective x
  intro a b he
  change ((a.val * s : G) : G ⧸ P) = ((b.val * s : G) : G ⧸ P) at he
  have hP := QuotientGroup.eq.mp he
  have hA : (a.val * s)⁻¹ * (b.val * s) ∈ A := by
    have h := Normal.conj_mem _ (A.mul_mem (A.inv_mem a.property) b.property) s⁻¹
    convert h using 1
    group
  have ht := Subgroup.disjoint_def.mp hd hA hP
  exact Subtype.ext (mul_right_cancel (inv_mul_eq_one.mp ht))

theorem lower_card (hd : Disjoint A P) (y : G ⧸ (A ⊔ P)) :
    Nat.card {x // lower A P x = y} = Nat.card A := by
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective y
  let x := (s : G ⧸ P)
  let F (a : A) : {z // lower A P z = (s : G ⧸ (A ⊔ P))} := ⟨a • x, lower_invariant a x⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)).symm
  · exact fun _ _ h => lower_free hd x (congrArg Subtype.val h)
  intro z
  obtain ⟨a,ha⟩ := lower_transitive (x := x) z.property.symm
  exact ⟨a, Subtype.ext ha⟩

/-- The product model at a normal subgroup of order prime to p. -/
theorem coset_product [Finite G] [Fact p.Prime] (hP : IsPGroup p P) (hc : ¬p ∣ Nat.card A) :
    ∃ e : (A × (G ⧸ (A ⊔ P))) ≃ (G ⧸ P),
      (∀ a y, lower A P (e (a,y)) = y) ∧
      ∀ (g : P) (a : A) y,
        e (⟨g.val * a.val * g.val⁻¹,Normal.conj_mem a.val a.property g.val⟩,g • y) =
          g • e (a,y) := by
  have hd : Disjoint A P := by
    apply Subgroup.disjoint_of_coprime_natCard
    obtain ⟨k,hk⟩ := hP.exists_card_eq
    rw [hk]
    exact (Fact.out : p.Prime).coprime_pow_of_not_dvd hc
  obtain ⟨s,hs,hg⟩ := coprime_section hP (lower A P) lower_smul
    (fun y => by rw [lower_card hd y]; exact hc)
  let F (z : A × (G ⧸ (A ⊔ P))) := z.1 • s z.2
  have hf (a : A) (y) : lower A P (F (a,y)) = y :=
    (lower_invariant a (s y)).trans (hs y)
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ he
      have h : x = y := (hf a x).symm.trans ((congrArg (lower A P) he).trans (hf b y))
      subst y
      exact Prod.ext (lower_free hd (s x) he) rfl
    intro x
    obtain ⟨a,ha⟩ := lower_transitive (hs (lower A P x))
    exact ⟨(a,lower A P x),ha⟩
  refine ⟨Equiv.ofBijective F bij,hf,?_⟩
  intro g a y
  change (g.val * a.val * g.val⁻¹) • s (g • y) = g.val • (a.val • s y)
  rw [hg, Subgroup.smul_def, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- The subgroup in the question at a fixed conjugator. -/
def meetAt (P : Subgroup G) (x : G) : Subgroup G :=
  P ⊓ P.map (MulAut.conj x).toMonoidHom

theorem meetAt_iff (g : P) (x : G) :
    g.val ∈ meetAt P x ↔ g • (x : G ⧸ P) = (x : G ⧸ P) := by
  change g.val ∈ meetAt P x ↔ ((g.val * x : G) : G ⧸ P) = (x : G ⧸ P)
  rw [eq_comm (a := ((g.val * x : G) : G ⧸ P)), QuotientGroup.eq]
  constructor
  · rintro ⟨_,u,hu,he⟩
    change x * u * x⁻¹ = g.val at he
    have e : x⁻¹ * (g.val * x) = u := by rw [← he]; group
    rwa [e]
  intro h
  exact ⟨g.property,_,h,show x * (x⁻¹ * (g.val * x)) * x⁻¹ = g.val by group⟩

/-- The coset model can replace the first component of any witness. -/
theorem refine_regular [Finite G] [Fact p.Prime] (hP : IsPGroup p P)
    (hc : ¬p ∣ Nat.card A) (x : G)
    (hr : ∃ a : A, ∀ g : P, g.val * a.val * g.val⁻¹ = a.val →
      ∀ b : A, g.val * b.val * g.val⁻¹ = b.val) :
    ∃ y : G, meetAt P y ≤ meetAt P x ∧ meetAt P y ≤ centralizer (A : Set G) := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨e,_,he⟩ := coset_product hP hc
  obtain ⟨⟨b,z⟩,hx⟩ := e.surjective (x : G ⧸ P)
  obtain ⟨y,hy⟩ := QuotientGroup.mk_surjective (e (a,z))
  have h (g : P) (hg : g.val ∈ meetAt P y) :
      g • z = z ∧ ∀ c : A, g.val * c.val * g.val⁻¹ = c.val := by
    have f := (meetAt_iff g y).mp hg
    rw [hy, ← he] at f
    have hf := e.injective f
    exact ⟨congrArg Prod.snd hf, ha g (congrArg (fun t => t.1.val) hf)⟩
  refine ⟨y,?_,?_⟩
  · intro t ht
    let g : P := ⟨t,ht.1⟩
    obtain ⟨hz,hb⟩ := h g ht
    apply (meetAt_iff g x).mpr
    rw [← hx, ← he, hz]
    exact congrArg (fun u : A => e (u,z)) (Subtype.ext (hb b))
  intro t ht u hu
  have ht' := (h ⟨t,ht.1⟩ ht).2 ⟨u,hu⟩
  change t * u * t⁻¹ = u at ht'
  exact (mul_inv_eq_iff_eq_mul.mp ht').symm

/-- All inclusion-minimal intersections centralize a normal layer on
which the conjugation image of the Sylow subgroup has a regular orbit. -/
theorem minimum_centralizes [Finite G] [Fact p.Prime] (S : Sylow p G)
    (hc : ¬p ∣ Nat.card A) (x : G)
    (hm : Minimal (· ∈ Set.range (meetAt S.toSubgroup)) (meetAt S.toSubgroup x))
    (hr : ∃ a : A, ∀ g : S.toSubgroup, g.val * a.val * g.val⁻¹ = a.val →
      ∀ b : A, g.val * b.val * g.val⁻¹ = b.val) :
    meetAt S.toSubgroup x ≤ centralizer (A : Set G) := by
  obtain ⟨y,h,k⟩ := refine_regular S.isPGroup hc x hr
  exact le_trans (hm.2 ⟨y,rfl⟩ h) k


section TwoLayers

/-- Two independent layers of the coset action. If the first stabilizer
is abelian modulo the kernel of the second action, choose the second
coordinate to kill that image. This selects a minimum below the chosen
stabilizer. It need not refine an arbitrary prior witness. -/
theorem chosen_meet [Finite G] (e : (X × Y) ≃ (G ⧸ P))
    [MulAction P X] [MulAction P Y]
    (he : ∀ (g : P) (x : X) y, e (g • x, g • y) = g • e (x,y))
    (x : X) (K : Subgroup P)
    (hk : ∀ g ∈ K, ∀ y : Y, g • y = y)
    (hc : ∀ g ∈ stabilizer P x, ∀ h ∈ stabilizer P x, g*h*(h*g)⁻¹ ∈ K)
    (hp : ∀ g ∈ stabilizer P x, g^p ∈ K)
    (hr : ∀ T : Subgroup P, (∀ g ∈ T, ∀ h ∈ T, ∀ z : Y, (g*h*(h*g)⁻¹) • z = z) →
      ∃ y : Y, ∀ g ∈ T, g • y = y → ∀ z : Y, g • z = z) :
    ∃ a : G, Minimal (· ∈ Set.range (meetAt P)) (meetAt P a) ∧
      ∀ g : P, g.val ∈ meetAt P a →
        g • x = x ∧ (∀ y : Y, g • y = y) ∧ g^p ∈ K ∧
        ∀ h : P, h.val ∈ meetAt P a → g*h*(h*g)⁻¹ ∈ K := by
  obtain ⟨y,hy⟩ := hr (stabilizer P x) (fun g hg h hh => hk _ (hc g hg h hh))
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (e (x,y))
  obtain ⟨B,hB,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (meetAt P)) (meetAt P a) ⟨a,rfl⟩
  obtain ⟨b,rfl⟩ := hm.1
  have h (g : P) (hg : g.val ∈ meetAt P b) : g ∈ stabilizer P x ∧ g • y = y := by
    have ht := (meetAt_iff g a).mp (hB hg)
    rw [ha, ← he] at ht
    exact Prod.mk.inj (e.injective ht)
  refine ⟨b,hm,?_⟩
  intro g hg
  obtain ⟨hx, hz⟩ := h g hg
  exact ⟨hx, hy g hx hz, hp g hx, fun t ht => hc g hx t (h t ht).1⟩

omit [MulAction L Y]

variable {K : Type} [Group K] [MulAction K Y]

def towerHit (f : L →* K) (z : X × Y) : Subgroup L :=
  stabilizer L z.1 ⊓ (stabilizer K z.2).comap f

/-- If the kernel acting on the first layer has a free orbit and every
such point stabilizer maps onto the top, then all top minima lift.
A witness disjoint from the kernel cannot be shrunk using a point with
a nontrivial kernel stabilizer. -/
theorem tower_minimum (f : L →* K) (x : X)
    (hx : ∀ g : L, g • x = x → f g = 1 → g = 1)
    (hcover : ∀ w : X, (∀ g : L, g • w = w → f g = 1 → g = 1) →
      ∀ k : K, ∃ g : L, g • w = w ∧ f g = k)
    (y : Y) (hy : Minimal (· ∈ Set.range (stabilizer K : Y → Subgroup K))
                          (stabilizer K y)) :
    Minimal (· ∈ Set.range (towerHit (X := X) (Y := Y) f)) (towerHit f (x,y)) ∧
      (towerHit f (x,y)).map f = stabilizer K y := by
  constructor
  · refine ⟨⟨(x,y),rfl⟩,?_⟩
    rintro _ ⟨⟨w,z⟩,rfl⟩ hsub
    have hw (g : L) (hg : g • w = w) (hf : f g = 1) : g = 1 := by
      have ht : g ∈ towerHit f (w,z) :=
        ⟨hg,show f g ∈ stabilizer K z from hf.symm ▸ one_mem _⟩
      exact hx g (hsub ht).1 hf
    have hl : stabilizer K z ≤ stabilizer K y := by
      intro k hk
      obtain ⟨g,hg,rfl⟩ := hcover w hw k
      have ht : g ∈ towerHit f (w,z) := ⟨hg,hk⟩
      exact (hsub ht).2
    have hz := hy.2 ⟨z,rfl⟩ hl
    intro a ha
    obtain ⟨g,hg,he⟩ := hcover w hw (f a)
    have hf : f g ∈ stabilizer K z := he.symm ▸ hz ha.2
    have ht : g ∈ towerHit f (w,z) := ⟨hg,hf⟩
    have heq : g = a := mul_inv_eq_one.mp (hx _ ((stabilizer L x).mul_mem (hsub ht).1
      ((stabilizer L x).inv_mem ha.1))
      (by rw [map_mul,map_inv,he,mul_inv_cancel]))
    exact heq ▸ ht
  · apply le_antisymm
    · rintro _ ⟨g,hg,rfl⟩
      exact hg.2
    intro k hk
    obtain ⟨g,hg,rfl⟩ := hcover x hx k
    exact ⟨g,⟨hg,hk⟩,rfl⟩

end TwoLayers

end SylowLayer

#print axioms SylowLayer.equivariant_section
#print axioms SylowLayer.coprime_section
#print axioms SylowLayer.lower_smul
#print axioms SylowLayer.lower_invariant
#print axioms SylowLayer.lower_transitive
#print axioms SylowLayer.lower_free
#print axioms SylowLayer.lower_card
#print axioms SylowLayer.coset_product
#print axioms SylowLayer.meetAt_iff
#print axioms SylowLayer.refine_regular
#print axioms SylowLayer.minimum_centralizes
#print axioms SylowLayer.chosen_meet
#print axioms SylowLayer.tower_minimum
