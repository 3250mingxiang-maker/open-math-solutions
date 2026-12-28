import Reduction
import Power

/-!
# Completing the regular-cell choice at the odd primes

The free-list argument and the local test in A5 are independent of the
number of factors. Section Fill combines them with the fiber identity.
The last sections verify the local witnesses by kernel reduction.
-/

namespace SylowPower

open MulAction Subgroup

/- ## Free list colorings for odd prime-power permutation groups -/

section Lists

variable {p : ℕ} {V : Type} [AddCommGroup V]

theorem nonzero_triangle {S : Set V} {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (S \ {0}).Nontrivial := by
  by_cases h : a = 0
  · subst a
    exact ⟨_,⟨hb,Ne.symm hab⟩,_,⟨hc,Ne.symm hac⟩,hbc⟩
  by_cases h' : b = 0
  · subst b
    exact ⟨_,⟨ha,h⟩,_,⟨hc,Ne.symm hbc⟩,hac⟩
  exact ⟨_,⟨ha,h⟩,_,⟨hb,h'⟩,hab⟩

theorem four_sums [Fact p.Prime] [Module (ZMod p) V] (hp : ¬2 ∣ p)
    {x y a b : V} (hx : x ≠ y) (ha : a ≠ b) (S : Set V)
    (h₀ : x + a ∈ S) (h₁ : x + b ∈ S) (h₂ : y + a ∈ S) (h₃ : y + b ∈ S) :
    (S \ {0}).Nontrivial := by
  have h₄ : x + a ≠ x + b := fun h => ha (add_left_cancel h)
  by_cases h : x + b = y + a
  · refine nonzero_triangle h₀ h₁ h₃ h₄ ?_ (fun h => hx (add_right_cancel h))
    intro he
    have ht : (2 : ZMod p) • (x-y) = 0 := by
      rw [two_smul]
      calc
        _ = ((x+a) - (y+b)) + ((x+b) - (y+a)) := by abel
        _ = 0 := by rw [he,h]; simp
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hn : ¬p ∣ 2 := fun h => hp (by
        have e := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h
        rw [e])
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
    exact hx (sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left h2))
  exact nonzero_triangle h₀ h₁ h₂ h₄ (fun h => hx (add_right_cancel h)) h

variable {I C : Type}

open scoped Classical in
noncomputable def unitColor (p : ℕ) (c d : C) : ZMod p := if c = d then 1 else 0

theorem unitColor_inj [Fact p.Prime] : Function.Injective (unitColor (C:=C) p) := by
  intro c d h
  by_contra h'
  have he := congrFun h d
  simp [unitColor,h'] at he

theorem unitColor_ne [Fact p.Prime] (c : C) : unitColor p c ≠ 0 := by
  intro he
  have h := congrFun he c
  simp [unitColor] at h

noncomputable def histogram (p : ℕ) (s : Finset I) (f : I → C) : C → ZMod p :=
  ∑ i ∈ s, unitColor p (f i)

theorem histogram_apply (s : Finset I) (f : I → C) (c : C) :
    histogram p s f c = (Nat.card ↥{i | i ∈ s ∧ f i = c} : ZMod p) := by
  classical
  rw [histogram,Finset.sum_apply]
  have he : {i | i ∈ s ∧ f i = c} = ↑(s.filter fun i => f i = c) :=
    Set.ext fun _ => by simp
  simp only [unitColor,Finset.sum_boole]
  rw [Nat.card_coe_set_eq,he,Set.ncard_coe_finset]

def choices (p : ℕ) (s : Finset I) (A : I → Set C) : Set (C → ZMod p) :=
  {v | ∃ f : I → C, (∀ i ∈ s, f i ∈ A i) ∧ histogram p s f = v} \ {0}

theorem histogram_pair [Fact p.Prime] (hp : ¬2 ∣ p) (s : Finset I) (A : I → Set C)
    (h : ∀ i, (A i).Nonempty) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (h₁ : (A i).Nontrivial) (h₂ : (A j).Nontrivial) : (choices p s A).Nontrivial := by
  classical
  choose f hf using h
  let t := (s.erase i).erase j
  let z := histogram p t f
  let S := {v | ∃ u : I → C, (∀ k ∈ s, u k ∈ A k) ∧ histogram p s u = v}
  have hm (a : C) (ha : a ∈ A i) (b : C) (hb : b ∈ A j) :
      unitColor p a + (unitColor p b + z) ∈ S := by
    let u (k : I) := if k = i then a else if k = j then b else f k
    refine ⟨u,fun k _ => ?_,?_⟩
    · by_cases hk : k = i
      · simp [u,hk,ha]
      by_cases h' : k = j
      · simp [u,h',Ne.symm hne,hb]
      simp [u,hk,h',hf]
    rw [histogram,← Finset.add_sum_erase _ _ hi,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩)]
    rw [show u i = a by simp [u],show u j = b by simp [u,Ne.symm hne]]
    apply congrArg (_ + ·)
    apply congrArg (_ + ·)
    exact Finset.sum_congr rfl fun k hk => by
      rw [show u k = f k by simp [u,(Finset.mem_erase.mp hk).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]]
  obtain ⟨a,ha,d,hd,h₀⟩ := h₁
  obtain ⟨b,hb,c,hc,h'⟩ := h₂
  exact four_sums hp (unitColor_inj.ne h₀) (fun e => unitColor_inj.ne h' (add_right_cancel e))
    S (hm a ha b hb) (hm a ha c hc) (hm d hd b hb) (hm d hd c hc)

theorem histogram_one [Fact p.Prime] {i : I} (A : I → Set C)
    (c : C) (hc : c ∈ A i) : unitColor p c ∈ choices p {i} A :=
  ⟨⟨fun _ => c,by simpa using hc,by simp [histogram]⟩,unitColor_ne c⟩

def OneFixed (A : I → Set C) : Prop :=
  (∀ i, (A i).Nonempty) ∧ ∀ i j, i ≠ j → (A i).Nontrivial ∨ (A j).Nontrivial

theorem histogram_three [Fact p.Prime] (hp : ¬2 ∣ p) (s : Finset I) (A : I → Set C)
    (h : OneFixed A) {i j k : I} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : (choices p s A).Nontrivial := by
  by_cases ha : (A i).Nontrivial
  · rcases h.2 j k hjk with hb|hb
    · exact histogram_pair hp s A h.1 hi hj hij ha hb
    exact histogram_pair hp s A h.1 hi hk hik ha hb
  exact histogram_pair hp s A h.1 hj hk hjk ((h.2 i j hij).resolve_left ha)
    ((h.2 i k hik).resolve_left ha)

variable {G : Type} [Group G] [MulAction G I]

abbrev CentralOrbits (G I : Type) [Group G] [MulAction G I] := Quotient (orbitRel (center G) I)
abbrev centerClass (G : Type) [Group G] [MulAction G I] (i : I) : CentralOrbits G I :=
  Quotient.mk _ i

open scoped Classical in
noncomputable def centerBlock [Finite I] (b : CentralOrbits G I) : Finset I :=
  (Set.toFinite {i | centerClass G i = b}).toFinset

theorem mem_centerBlock [Finite I] {b : CentralOrbits G I} {i : I} :
    i ∈ centerBlock b ↔ centerClass G i = b := by
  simp [centerBlock]

theorem block_choices [Fact p.Prime] [Finite I] (hG : IsPGroup p G) (hp : Odd p)
    (A : I → Set C) (ha : OneFixed A) (b : CentralOrbits G I) :
    centerBlock b = {b.out} ∨ (choices p (centerBlock b) A).Nontrivial := by
  have hi : b.out ∈ centerBlock b := mem_centerBlock.mpr (Quotient.out_eq b)
  by_cases h : ∀ j ∈ centerBlock b, j = b.out
  · exact Or.inl (Finset.ext fun i => ⟨fun hc => Finset.mem_singleton.mpr (h i hc),
      fun hc => (Finset.mem_singleton.mp hc).symm ▸ hi⟩)
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  obtain ⟨z,rfl⟩ : ∃ z : center G, z • b.out = j :=
    Quotient.exact ((mem_centerBlock.mp hj).trans (Quotient.out_eq b).symm)
  have hk : z • z • b.out ∈ centerBlock b := mem_centerBlock.mpr
    ((show centerClass G (z • z • b.out) = centerClass G (z • b.out)
        from Quotient.sound ⟨z,rfl⟩).trans (mem_centerBlock.mp hj))
  have he : ¬2 ∣ p := by obtain ⟨k,hk⟩ := hp; omega
  exact Or.inr (histogram_three he _ A ha hk hj hi ((MulAction.injective z).ne hne)
    (fun h => hne (no_swap hG hp b.out z.val h)) hne)

theorem quotient_lists [Fact p.Prime] [Finite I] (hG : IsPGroup p G) (hp : Odd p)
    (A : I → Set C) (ha : OneFixed A) :
    OneFixed (fun b : CentralOrbits G I => choices p (centerBlock b) A) := by
  have hz (i : I) (h : (A i).Nontrivial) : (choices p {i} A).Nontrivial := by
    obtain ⟨x,hx,y,hy,hne⟩ := h
    exact ⟨_,histogram_one A _ hx,_,histogram_one A _ hy,unitColor_inj.ne hne⟩
  constructor
  · intro b
    rcases block_choices hG hp A ha b with h|h
    · obtain ⟨x,hx⟩ := ha.1 b.out
      dsimp only
      rw [h]
      exact ⟨_,histogram_one A _ hx⟩
    exact h.nonempty
  intro b d hne
  rcases block_choices hG hp A ha b with h|h
  · rcases block_choices hG hp A ha d with h'|h'
    · have hn : b.out ≠ d.out := fun e => hne ((Quotient.out_eq b).symm.trans
        ((congrArg (centerClass G) e).trans (Quotient.out_eq d)))
      dsimp only
      rw [h,h']
      exact (ha.2 _ _ hn).imp (hz _) (hz _)
    exact Or.inr h'
  exact Or.inl h

def preserves (s : Finset I) (f : I → C) : Subgroup G where
  carrier := {g | ∀ i, (g • i ∈ s ↔ i ∈ s) ∧ f (g • i) = f i}
  one_mem' := fun i => by simp
  mul_mem' := by
    intro g t hg ht i
    rw [mul_smul]
    exact ⟨(hg _).1.trans (ht _).1,(hg _).2.trans (ht _).2⟩
  inv_mem' := by
    intro g hg i
    have h := hg (g⁻¹ • i)
    rw [smul_inv_smul] at h
    exact ⟨h.1.symm,h.2.symm⟩

theorem nonzero_fixes [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (s : Finset I) (f : I → C) (he : histogram p s f ≠ 0)
    {g : G} (hg : ∀ i, (g • i ∈ s ↔ i ∈ s) ∧ f (g • i) = f i) :
    ∃ j ∈ s, g • j = j := by
  obtain ⟨c,hc⟩ := Function.ne_iff.mp he
  let H : Subgroup G := preserves s f
  let Y := {i // i ∈ s ∧ f i = c}
  have hm (t : H) (i : Y) : t.val • i.val ∈ s ∧ f (t.val • i.val) = c :=
    ⟨(t.property _).1.mpr i.property.1,(t.property _).2.trans i.property.2⟩
  let : MulAction H Y := {
    smul := fun t i => ⟨_,hm t i⟩
    one_smul := fun i => Subtype.ext (one_smul G i.val)
    mul_smul := fun t u i => Subtype.ext (mul_smul t.val u.val i.val) }
  have hd : ¬p ∣ Nat.card Y := by
    rw [histogram_apply] at hc
    exact fun h => hc ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  obtain ⟨j,hj⟩ := (hG.to_subgroup H).nonempty_fixed_point_of_prime_not_dvd_card Y hd
  exact ⟨j.val,j.property.1,congrArg Subtype.val (hj ⟨g,hg⟩)⟩

theorem histogram_equiv (s t : Finset I) (g : G) (f : I → C)
    (h : ∀ i : I, i ∈ s ↔ g • i ∈ t) (hc : ∀ i, f (g • i) = f i) :
    histogram p t f = histogram p s f := by
  symm
  exact Finset.sum_equiv (MulAction.toPerm g) h (fun i _ => congrArg _ (hc i).symm)

theorem histogram_lift [Fact p.Prime] [Finite G] [Finite I] (hG : IsPGroup p G)
    (A : I → Set C)
    (h : letI := centralAction G I
         ∃ t : CentralOrbits G I → C → ZMod p,
           (∀ b, t b ∈ choices p (centerBlock b) A) ∧
           ∀ g : G ⧸ center G, (∀ b, t (g • b) = t b) → ∀ b : CentralOrbits G I, g • b = b) :
    ∃ f : I → C, (∀ i, f i ∈ A i) ∧ ∀ g : G, (∀ i, f (g • i) = f i) → ∀ i : I, g • i = i := by
  classical
  let := centralAction G I
  obtain ⟨t,ht,hfree⟩ := h
  choose v hv hev using fun b => (ht b).1
  let f (i : I) := v (centerClass G i) i
  have hs (b : CentralOrbits G I) : histogram p (centerBlock b) f = t b := by
    rw [← hev]
    exact Finset.sum_congr rfl fun i hi => by rw [show f i = v b i from
      congrArg (fun a => v a i) (mem_centerBlock.mp hi)]
  refine ⟨f,fun i => hv _ i (mem_centerBlock.mpr rfl),fun g hg i => ?_⟩
  let u : G ⧸ center G := QuotientGroup.mk g
  have he (b : CentralOrbits G I) (k : I) : k ∈ centerBlock b ↔ g • k ∈ centerBlock (u • b) := by
    rw [mem_centerBlock,mem_centerBlock]
    exact ((MulAction.injective u).eq_iff).symm
  have hq : ∀ b : CentralOrbits G I, u • b = b := by
    apply hfree
    intro b
    rw [← hs,← hs]
    exact histogram_equiv _ _ g f (he b) hg
  let b := centerClass G i
  have hz : histogram p (centerBlock b) f ≠ 0 := by rw [hs]; exact (ht _).2
  obtain ⟨j,hj,hgj⟩ := nonzero_fixes hG _ f hz (g:=g) (fun k => ⟨by
    simpa only [hq] using (he b k).symm,hg k⟩)
  obtain ⟨z,hz⟩ : ∃ z : center G, z • i = j := Quotient.exact (mem_centerBlock.mp hj)
  rw [← hz] at hgj
  apply MulAction.injective z
  change z.val • (g • i) = z.val • i
  rw [← mul_smul,← mem_center_iff.mp z.property g,mul_smul]
  exact hgj

/-- Arbitrary lists with at least two choices per position suffice for an
odd prime-power permutation group. One position may have a prescribed color. -/
theorem odd_lists [Fact p.Prime] [Finite G] [Finite I] (hG : IsPGroup p G) (hp : Odd p)
    (A : I → Set C) (ha : OneFixed A) :
    ∃ f : I → C, (∀ i, f i ∈ A i) ∧ ∀ g : G, (∀ i, f (g • i) = f i) → ∀ i : I, g • i = i := by
  classical
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G I C with
  | ind n ih =>
    rcases subsingleton_or_nontrivial G with h0|h0
    · choose f hf using ha.1
      exact ⟨f,hf,fun g _ i => by rw [Subsingleton.elim g 1,one_smul]⟩
    have := hG.center_nontrivial
    have lt : Nat.card (G ⧸ center G) < n := by
      rw [← hn,← index_eq_card]
      calc
        _ < (center G).index * Nat.card (center G) := by
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
            (Finite.one_lt_card (α:=center G)) (center G).index_pos
        _ = _ := (center G).index_mul_card
    let := centralAction G I
    exact histogram_lift hG A
      (ih _ lt (hG.to_quotient (center G)) _ (quotient_lists hG hp A ha) rfl)

end Lists

/- ## Simultaneous choices on commuting odd permutation actions -/

section Axes

variable {G I V C ι : Type} [Group G] [MulAction G I]

theorem coprime_meeting {a b : G} (h : Commute a b) {m n : ℕ}
    (ha : a^m = 1) (hb : b^n = 1) (hc : Nat.Coprime m n)
    {x : I} (hx : a • x = b • x) : a • x = x := by
  have he : a ^ n • x = b ^ n • x := by
    clear hb hc
    induction n with
    | zero => rw [pow_zero,pow_zero]
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_smul,ih,← mul_smul,(h.pow_right n).eq,mul_smul,hx,
        ← mul_smul,(Commute.self_pow b n).eq]
  rw [hb,one_smul] at he
  have key := congrArg (a ^ ·) (m.gcd_eq_gcd_ab n)
  rw [zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast,hc.gcd_eq_one,
      pow_one,ha,one_zpow,one_mul] at key
  exact (key.symm ▸ (stabilizer G x).zpow_mem (show a^n ∈ stabilizer G x from he) (m.gcdB n) :
    a ∈ stabilizer G x)

def commutingActions (H : ι → Subgroup G) :=
  ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ t ∈ H j, Commute g t

theorem separate_axes {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (H : ι → Subgroup G) (hH : ∀ i, IsPGroup (p i) (H i)) (hc : commutingActions H)
    (x : I) {i j : ι} (hij : i ≠ j) {y : I} (hy : y ∈ orbit (H i) x)
    (hz : y ∈ orbit (H j) x) : y = x := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨b,hb⟩ := hz
  obtain ⟨r,hr⟩ := hH i a
  obtain ⟨s,hs⟩ := hH j b
  have he : Nat.Coprime (p i) (p j) := (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)
  refine coprime_meeting (hc _ _ hij a.val a.property b.val b.property) ?_ ?_ (he.pow r s)
    (show a.val • x = b.val • x from hb.symm)
  · exact congrArg Subtype.val hr
  exact congrArg Subtype.val hs

theorem extend_fixed (H : ι → Subgroup G) (hc : commutingActions H) {i : ι}
    (x : I) {g : G} (hg : g ∈ H i) (hx : ∀ y ∈ orbit (H i) x, g • y = y)
    {y : I} (hy : y ∈ orbit (⨆ j, H j : Subgroup G) x) : g • y = y := by
  let S (w : I) := ∀ a ∈ H i, g • (a • w) = a • w
  have hh (a : G) (ha : a ∈ ⨆ j, H j) : ∀ w, S w → S (a • w) := by
    refine Subgroup.iSup_induction H (C:=fun a => ∀ w, S w → S (a • w)) ha ?_ ?_ ?_
    · intro j t ht w hw b hb
      by_cases he : i = j
      · subst j
        rw [← mul_smul b t]
        exact hw _ ((H i).mul_mem hb ht)
      rw [← mul_smul b t,(hc _ _ he _ hb _ ht).eq,mul_smul,← mul_smul g t,
        (hc _ _ he _ hg _ ht).eq,mul_smul,hw _ hb]
    · intro w hw; rwa [one_smul]
    intro b c hb hc w hw
    rw [mul_smul]
    exact hb _ (hc _ hw)
  obtain ⟨t,rfl⟩ := hy
  change g • (t.val • x) = t.val • x
  simpa using hh _ t.property x (fun a ha => hx _ ⟨⟨a,ha⟩,rfl⟩) 1 (H i).one_mem

variable [Finite G] [Finite I]

theorem choose_axis (p : ℕ) [Fact p.Prime] (hp : Odd p) (H : Subgroup G)
    (hH : IsPGroup p H) (A : I → Set V) (c : I → V → C)
    (ht : ∀ y, (c y '' A y).Nontrivial) (x : I) (z : V) (hz : z ∈ A x) :
    ∃ f : orbit H x → V, (∀ y, f y ∈ A y.val) ∧
      (∀ y, y.val = x → f y = z) ∧
      ∀ g : H, (∀ y : orbit H x, c (g • y).val (f (g • y)) = c y.val (f y)) →
        ∀ y : orbit H x, g • y = y := by
  classical
  let Y := orbit H x
  let L (y : Y) := if y.val = x then {c x z} else c y.val '' A y.val
  have hs (y : Y) (hy : y.val ≠ x) : (L y).Nontrivial := by
    unfold L; rw [ite_eq_right hy]; exact ht _
  have hl : OneFixed L := by
    constructor
    · intro y
      by_cases he : y.val = x
      · unfold L; rw [ite_eq_left he]; exact ⟨_,rfl⟩
      exact (hs y he).nonempty
    intro y u hne
    by_cases he : y.val = x
    · exact Or.inr (hs u (fun h => hne (Subtype.ext (he.trans h.symm))))
    exact Or.inl (hs y he)
  obtain ⟨w,hw,hfree⟩ := odd_lists hH hp L hl
  have hex (y : Y) : ∃ v ∈ A y.val, (y.val = x → v = z) ∧ c y.val v = w y := by
    have h := hw y
    by_cases he : y.val = x
    · unfold L at h; rw [ite_eq_left he] at h
      exact ⟨z,he.symm ▸ hz,fun _ => rfl,by rw [he]; exact Eq.symm h⟩
    unfold L at h; rw [ite_eq_right he] at h
    obtain ⟨v,hv,h'⟩ := h
    exact ⟨v,hv,fun h => (he h).elim,h'⟩
  choose f hf hv hc using hex
  exact ⟨f,hf,hv,fun g hg => hfree g (fun y => by rw [← hc,← hc]; exact hg y)⟩

omit [Finite G] [Finite I] in
theorem axis_value {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (H : ι → Subgroup G) (hH : ∀ i, IsPGroup (p i) (H i)) (hc : commutingActions H)
    (A : I → Set V) (d : I → V) (hd : ∀ y, d y ∈ A y) (x : I)
    (f : ∀ i, orbit (H i) x → V) (hf : ∀ i y, f i y ∈ A y.val)
    (hx : ∀ i y, y.val = x → f i y = d x) (y : I) :
    ∃ v ∈ A y, ∀ i, ∀ hy : y ∈ orbit (H i) x, v = f i ⟨y,hy⟩ := by
  by_cases he : y = x
  · subst y
    exact ⟨d x,hd x,fun i hy => (hx i _ rfl).symm⟩
  by_cases ha : ∃ i, y ∈ orbit (H i) x
  · obtain ⟨i,hi⟩ := ha
    refine ⟨_,hf i ⟨y,hi⟩,fun j hj => ?_⟩
    have h : i = j := by
      by_contra hn
      exact he (separate_axes hp hinj H hH hc x hn hi hj)
    subst j
    rfl
  exact ⟨d y,hd y,fun i hy => (ha ⟨i,hy⟩).elim⟩

theorem joint_lists {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (ho : ∀ i, Odd (p i))
    (hinj : Function.Injective p) (H : ι → Subgroup G)
    (hH : ∀ i, IsPGroup (p i) (H i)) (hc : commutingActions H)
    (A : I → Set V) (ha : ∀ y, (A y).Nonempty)
    (c : ι → I → V → C) (ht : ∀ i y, (c i y '' A y).Nontrivial) :
    ∃ u : I → V, (∀ y, u y ∈ A y) ∧
      ∀ i, ∀ g ∈ H i, (∀ y, c i (g • y) (u (g • y)) = c i y (u y)) → ∀ y : I, g • y = y := by
  classical
  have : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  choose d hd using ha
  choose f hf hx hf' using fun (x : I) i =>
    choose_axis _ (ho i) (H i) (hH i) A (c i) (ht i) x (d x) (hd x)
  choose a ha' he using fun (x y : I) =>
    axis_value hp hinj H hH hc A d hd x (f x) (hf x) (hx x) y
  let D := (⨆ i, H i : Subgroup G)
  let q := Quotient.mk (orbitRel D I)
  let r (y : I) := (q y).out
  let u (y : I) := a (r y) y
  have hr (y : I) : q (r y) = q y := Quotient.out_eq (q y)
  have hy (y : I) : y ∈ orbit D (r y) := Quotient.exact (hr y).symm
  have local_eq (x : I) (i : ι) (v : orbit (H i) (r x)) : u v.val = f (r x) i v := by
    have hm : v.val ∈ orbit D (r x) := by
      obtain ⟨t,ht⟩ := v.property
      exact ⟨⟨t.val,Subgroup.mem_iSup_of_mem i t.property⟩,ht⟩
    have hv : r v.val = r x :=
      congrArg Quotient.out ((show q v.val = q (r x) from Quotient.sound hm).trans (hr x))
    unfold u
    rw [hv]
    exact he _ _ _ _
  refine ⟨u,fun y => ha' _ _,fun i g hg h y => extend_fixed H hc (r y) hg ?_ (hy y)⟩
  let t : H i := ⟨g,hg⟩
  have ht (v : orbit (H i) (r y)) :
      c i (t • v).val (f (r y) i (t • v)) = c i v.val (f (r y) i v) := by
    rw [← local_eq,← local_eq]
    exact h v.val
  exact fun z hz => congrArg Subtype.val (hf' (r y) i t ht ⟨z,hz⟩)

end Axes

open SylowTransfer

/- ## Comparison of fibers by frame coordinates -/

section Match

variable {G Q I : Type} [Group G] [Group Q] {p : ℕ} {f : G →* Q}

/-- Transport the variable kernel offset into product coordinates. -/
theorem aligned_word [Finite G] [Fact p.Prime] (f : G →* Q)
    (P R : Sylow p G) (x : G) (e : (I → AltFive) ≃* f.ker) :
    ∃ k : I → AltFive, ∀ t : I → AltFive,
      hit P R (productMap e t * x) =
        hit P P (productMap e (t * k)) ⊓ (shadow f P R x).comap f := by
  obtain ⟨y,hy,he⟩ := fiber_identity f P R x
  have hc : x * y⁻¹ ∈ f.ker := by
    change f (x * y⁻¹) = 1
    rw [map_mul,map_inv,hy,mul_inv_cancel]
  rw [← productMap_range e] at hc
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,fun t => ?_⟩
  have ha := he (productMap e (t*k)) (e _).property
  rw [map_mul,hk, mul_assoc, inv_mul_cancel_right] at ha
  rwa [map_mul,hk]

/-- An inner automorphism fixes the set of factors pointwise. -/
theorem frame_inside [DecidableEq I] [MulAction G I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w) (u : I → AltFive) (i : I) :
    productMap e u • i = i ∧ w (productMap e u) i = (u i).val := by
  have he (s : AltFive) :
      putFive i (u i * s * (u i)⁻¹) =
      putFive (productMap e u • i) (MulAut.conjNormal (w (productMap e u) i) s) := by
    have h' := carries_factor h (productMap e u) i s
    rw [MonoidHom.id_apply, ← map_mul,single_conjugate,map_mul] at h'
    exact productMap_inj e (mul_right_cancel h')
  have hi : productMap e u • i = i := by
    have q := he ((u i)⁻¹ * insertFour (axis 0) * u i)
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at q
    exact (put_at (fun h => (by decide : axis 0 ≠ 1)
      (insertFour_inj (h.trans (map_one _).symm))) q).symm
  refine ⟨hi,coefficient_unique _ _ fun s => ?_⟩
  have q := he s
  rw [hi] at q
  exact congrArg Subtype.val (put_inj i q).symm

theorem frame_centralizes [DecidableEq I] [Finite I] [MulAction G I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w) {g : G} (hg : ∀ i : I, g • i = i)
    (hw : ∀ i, w g i = 1) (t : I → AltFive) : Commute g (productMap e t) := by
  suffices h' : t ∈ (centralizer ({g} : Set G)).comap (productMap e) from
    (mem_centralizer_singleton_iff.mp (show productMap e t ∈ centralizer ({g} : Set G) from h')).symm
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  apply mem_centralizer_singleton_iff.mpr
  have ht := carries_factor h g i (t i)
  rw [MonoidHom.id_apply,hg,hw,map_one] at ht
  exact (show Commute g (productMap e (putFive i (t i))) from ht).symm

/-- Regularity at two is forced in every coordinate. -/
theorem kernel_regular (e : (I → AltFive) ≃* f.ker)
    [DecidableEq I] (P : Sylow 2 G) (hh : (productFour e).range ≤ P.toSubgroup)
    (b : I → AltFive) (J : Subgroup Q)
    (h : (hit P P (productMap e b) ⊓ J.comap f) ⊓ f.ker = ⊥) (i : I) :
    freeCell baseSylow (b i) := by
  apply (eq_bot_iff_forall _).mpr
  rintro x ⟨hx,hy⟩
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ baseSylow.toSubgroup, b i * y * (b i)⁻¹ = x := hy
  have mem (z : AltFive) (hz : z ∈ baseSylow.toSubgroup) :
      productMap e (putFive i z) ∈ P.toSubgroup := by
    obtain ⟨t,rfl⟩ : z ∈ insertFour.range := hz
    exact hh ⟨_,productFour_single e i t⟩
  have ha : f (productMap e (putFive i x)) = 1 := (e _).property
  have hm : productMap e (putFive i x) ∈ hit P P (productMap e b) := by
    refine ⟨mem x hx,productMap e (putFive i y),mem y hy,?_⟩
    change productMap e b * productMap e (putFive i y) * (productMap e b)⁻¹ = _
    rw [← map_mul,single_conjugate,hxy,map_mul,mul_inv_cancel_right]
  have he := (eq_bot_iff_forall _).mp h (productMap e (putFive i x))
    ⟨⟨hm,show f (productMap e _) ∈ J from ha.symm ▸ J.one_mem⟩,ha⟩
  exact put_inj i (productMap_inj e (he.trans (by rw [map_one,map_one])))

theorem product_cell (e : (I → AltFive) ≃* f.ker)
    (P : Sylow 2 G) (hh : (productFour e).range ≤ P.toSubgroup)
    {a b : I → AltFive} (hs : ∀ i, sameCell baseSylow (a i) (b i)) :
    ∃ k ∈ P.toSubgroup, k ∈ f.ker ∧
      hit P P (productMap e b) = hit P P (k * productMap e a) := by
  have he (i : I) : ∃ u v : Klein, insertFour u * a i * insertFour v = b i := by
    obtain ⟨x,hx,y,hy,ht⟩ := hs i
    obtain ⟨u,rfl⟩ : x ∈ insertFour.range := hx
    obtain ⟨v,rfl⟩ : y ∈ insertFour.range := hy
    exact ⟨u,v,ht⟩
  choose u v huv using he
  refine ⟨productFour e u,hh ⟨_,rfl⟩,(e _).property,?_⟩
  have hab : b = (fun i => insertFour (u i)) * a * fun i => insertFour (v i) :=
    (funext huv).symm
  have hv : productFour e v • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer (hh ⟨_,rfl⟩))
  rw [hab,map_mul,map_mul,hit,mul_smul]
  change P.toSubgroup ⊓ (_ • (productFour e v • P)).toSubgroup = _
  rw [hv]
  rfl

theorem keep_cell (e : (I → AltFive) ≃* f.ker)
    (P R : Sylow 2 G) (hh : (productFour e).range ≤ P.toSubgroup) (x : G)
    (k : I → AltFive)
    (hk : ∀ t, hit P R (productMap e t * x) =
      hit P P (productMap e (t*k)) ⊓ (shadow f P R x).comap f)
    {a b : I → AltFive} (hs : ∀ i, sameCell baseSylow ((a*k) i) ((b*k) i)) :
    ∃ u ∈ P.toSubgroup,
      hit P R (productMap e b * x) = hit P R (u * (productMap e a * x)) := by
  obtain ⟨u,hu,huk,he⟩ := product_cell e P hh hs
  refine ⟨u,hu,?_⟩
  rw [← productMap_range e] at huk
  obtain ⟨s,rfl⟩ := huk
  rw [← mul_assoc,← map_mul,hk,hk,he,mul_assoc,← map_mul]

def paint (P : Sylow p G) (x : G) : Set G := {y | sameCell P x y}

theorem paint_eq (P : Sylow p G) {x y : G} : paint P x = paint P y ↔ sameCell P x y := by
  constructor
  · intro h
    change y ∈ paint P x
    rw [h]
    exact ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,by rw [one_mul,mul_one]⟩
  have sub {a b : G} (hab : sameCell P a b) : paint P b ⊆ paint P a := by
    obtain ⟨s,hs,t,ht,rfl⟩ := hab
    rintro z ⟨u,hu,v,hv,rfl⟩
    exact ⟨u*s,mul_mem hu hs,t*v,mul_mem ht hv,by simp only [mul_assoc]⟩
  exact fun h => Set.Subset.antisymm (sub (sameCell_swap P h)) (sub h)

def gauge (v : SymFive) (a : AltFive) : SymFive := v⁻¹ * a.val * v

theorem common_equation [DecidableEq I] [MulAction G I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w) (P : Sylow p G) (V : Sylow p SymFive)
    (v : I → SymFive)
    (hv : ∀ g ∈ P.toSubgroup, ∀ i : I, (v (g • i))⁻¹ * w g i * v i ∈ V.toSubgroup)
    {g : G} {t : I → AltFive} (hg : g ∈ hit P P (productMap e t)) (i : I) :
    ∃ b ∈ V.toSubgroup, ((v (g • i))⁻¹ * w g i * v i) * gauge (v i) (t i)
      = gauge (v (g • i)) (t (g • i)) * b := by
  obtain ⟨s,hs,he⟩ : ∃ s ∈ P.toSubgroup, productMap e t * s * (productMap e t)⁻¹ = g := hg.2
  have eq := (mul_inv_eq_iff_eq_mul.mp he).symm
  have hi := congrArg (· • i) eq
  rw [mul_smul,mul_smul,(frame_inside h t _).1,(frame_inside h t _).1] at hi
  have ht := congrArg (fun z => w z i) eq
  rw [frame_mul h,frame_mul h,(frame_inside h t i).1,(frame_inside h t i).2,
    (frame_inside h t _).2,← hi] at ht
  refine ⟨_,hv s hs i,?_⟩
  unfold gauge
  rw [← hi]
  calc
    _ = (v (g • i))⁻¹ * (w g i * (t i).val) * v i := by group
    _ = _ := by rw [ht]; group

theorem fixed_coeff [DecidableEq I] [MulAction G I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w) (P : Sylow p G) (V : Sylow p SymFive)
    (v : I → SymFive)
    (hv : ∀ g ∈ P.toSubgroup, ∀ i : I, (v (g • i))⁻¹ * w g i * v i ∈ V.toSubgroup)
    {g : G} {t : I → AltFive} (hg : g ∈ hit P P (productMap e t)) (i : I)
    (hf : freeCell V (gauge (v i) (t i))) (hi : g • i = i) : w g i = 1 := by
  obtain ⟨b,hb,he⟩ := common_equation h P V v hv hg i
  rw [hi] at he
  have hmem := hv g hg.1 i
  rw [hi] at hmem
  have ht := (freeCell_equation V hf hmem hb he).1
  rw [mul_eq_one_iff_eq_inv,inv_mul_eq_iff_eq_mul,mul_inv_cancel] at ht
  exact ht

theorem paint_invariant [DecidableEq I] [MulAction G I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w) (P : Sylow p G) (V : Sylow p SymFive)
    (v : I → SymFive)
    (hv : ∀ g ∈ P.toSubgroup, ∀ i : I, (v (g • i))⁻¹ * w g i * v i ∈ V.toSubgroup)
    {g : G} {t : I → AltFive} (hg : g ∈ hit P P (productMap e t)) (i : I) :
    paint V (gauge (v (g • i)) (t (g • i))) = paint V (gauge (v i) (t i)) := by
  obtain ⟨b,hb,he⟩ := common_equation h P V v hv hg i
  apply Eq.symm
  rw [paint_eq]
  exact ⟨_,hv g hg.1 i,b⁻¹,inv_mem hb,by rw [he,mul_inv_cancel_right]⟩

end Match

/- ## Odd regular cells and arbitrary powers of the alternating group on five letters -/

section Fill

variable {G Q I ι : Type} [Group G] [Group Q] {f : G →* Q} {p : ℕ}

/-- At one position, all odd tests must be regular, and each separate
partition must still have two colors on the common list. -/
def Palette (pr : ι → ℕ) : Prop :=
  ∀ (V : (j : ι) → Sylow (pr j) SymFive) (k : ι → AltFive) (v : ι → SymFive)
    (a : AltFive), freeCell baseSylow a →
    ∃ S : Set AltFive, S.Nonempty ∧
      (∀ t ∈ S, sameCell baseSylow a t) ∧
      (∀ t ∈ S, ∀ j, freeCell (V j) (gauge (v j) (t * k j))) ∧
      ∀ j, ((fun t : AltFive => paint (V j) (gauge (v j) (t * k j))) '' S).Nontrivial

theorem shadow_active [Finite G] [Fact p.Prime] (hf : Function.Surjective f)
    (P R : Sylow p G) (x : G)
    (hm : Minimal (· ∈ Set.range (shadow f P R)) (shadow f P R x)) :
    shadow f P R x ≤ active p Q := by
  have : Finite Q := Finite.of_surjective f hf
  apply minimal_le_active (P.mapSurjective hf) (R.mapSurjective hf)
  refine ⟨⟨f x,(shadow_eq_hit f hf P R x).symm⟩,?_⟩
  rintro _ ⟨q,rfl⟩ h
  obtain ⟨y,rfl⟩ := hf q
  rw [← shadow_eq_hit] at h ⊢
  exact hm.2 ⟨y,rfl⟩ h

theorem frame_permutations [DecidableEq I] [MulAction G I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w) {g s : G} (he : f g = f s) :
    toPermHom G I g = toPermHom G I s := by
  have hm : s⁻¹ * g ∈ f.ker := by
    change f (s⁻¹ * g) = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  rw [← productMap_range e] at hm
  obtain ⟨u,hu⟩ := hm
  symm
  rw [← inv_mul_eq_one,← map_inv,← map_mul]
  rw [← hu]
  exact Equiv.ext fun i => (frame_inside h u i).1

theorem frame_commutes [DecidableEq I] [MulAction G I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w) (D : ι → Subgroup G)
    (J : ι → Subgroup Q) (hd : ∀ i, D i ≤ (J i).comap f)
    (hc : Pairwise fun i j => ∀ u ∈ J i, ∀ v ∈ J j, Commute u v) :
    commutingActions (fun i => (D i).map (toPermHom G I)) := by
  rintro i j hij _ ⟨g,hg,rfl⟩ _ ⟨t,ht,rfl⟩
  change toPermHom G I g * toPermHom G I t = toPermHom G I t * toPermHom G I g
  rw [← map_mul,← map_mul]
  apply frame_permutations h
  rw [map_mul,map_mul]
  exact (hc hij (f g) (hd i hg) (f t) (hd j ht)).eq

variable {pr : ι → ℕ}

theorem lifted_lists [MulAction G I] [Finite I] {U C : Type}
    (hp : ∀ j, (pr j).Prime) (ho : ∀ j, Odd (pr j)) (hi : Function.Injective pr)
    (D : ι → Subgroup G) (hd : ∀ j, IsPGroup (pr j) (D j))
    (hc : commutingActions fun j => (D j).map (toPermHom G I))
    (S : I → Set U) (hs : ∀ i, (S i).Nonempty) (c : ι → I → U → C)
    (ht : ∀ j i, (c j i '' S i).Nontrivial) :
    ∃ t : I → U, (∀ i, t i ∈ S i) ∧ ∀ j, ∀ g ∈ D j,
      (∀ i, c j (g • i) (t (g • i)) = c j i (t i)) → ∀ i : I, g • i = i := by
  let H (j : ι) := (D j).map (toPermHom G I)
  obtain ⟨t,hts,hfix⟩ := joint_lists hp ho hi H (fun j => (hd j).map _) hc S hs c ht
  exact ⟨t,hts,fun j g hg => hfix j _ ⟨g,hg,rfl⟩⟩

theorem coordinate_lists [MulAction G I] [Finite I]
    (hp : ∀ j, (pr j).Prime) (ho : ∀ j, Odd (pr j)) (hi : Function.Injective pr)
    (D : ι → Subgroup G) (hd : ∀ j, IsPGroup (pr j) (D j))
    (hc : commutingActions fun j => (D j).map (toPermHom G I))
    (hl : Palette pr) (V : (j : ι) → Sylow (pr j) SymFive)
    (k : ι → I → AltFive) (v : ι → I → SymFive)
    (a : I → AltFive) (ha : ∀ i, freeCell baseSylow (a i)) :
    ∃ t : I → AltFive, (∀ i, sameCell baseSylow (a i) (t i)) ∧
      (∀ j i, freeCell (V j) (gauge (v j i) ((t * k j) i))) ∧
      ∀ j, ∀ g ∈ D j, (∀ i, paint (V j) (gauge (v j (g • i)) ((t * k j) (g • i))) =
        paint (V j) (gauge (v j i) ((t * k j) i))) → ∀ i : I, g • i = i := by
  choose S hs h2 hf ht using fun i =>
    hl V (fun j => k j i) (fun j => v j i) (a i) (ha i)
  let c (j : ι) (i : I) (t : AltFive) := paint (V j) (gauge (v j i) (t * k j i))
  obtain ⟨t,hts,hfix⟩ := lifted_lists hp ho hi D hd hc S hs c (fun j i => ht i j)
  exact ⟨t,fun i => h2 i _ (hts i),fun j i => hf i _ (hts i) j,hfix⟩

variable [∀ j, Fact (pr j).Prime]

/-- Simultaneously choose representatives of the regular cells at two.
Any common element at an odd prime with the prescribed shadow centralizes
the entire normal direct power. -/
theorem regular_coordinates [DecidableEq I] [MulAction G I] [Finite I]
    {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}
    (h : frame_rule (MonoidHom.id G) f.ker e w)
    (hi : Function.Injective pr) (hn : ∀ j, pr j ≠ 2)
    (hl : Palette pr)
    (hc : Pairwise fun i j => ∀ u ∈ active (pr i) Q, ∀ v ∈ active (pr j) Q, Commute u v)
    (X : (j : ι) → Sylow (pr j) G) (k : ι → I → AltFive)
    (a : I → AltFive) (ha : ∀ i, freeCell baseSylow (a i)) :
    ∃ t : I → AltFive, (∀ i, sameCell baseSylow (a i) (t i)) ∧
      ∀ j, ∀ g ∈ hit (X j) (X j) (productMap e (t * k j)), f g ∈ active (pr j) Q →
        ∀ u : I → AltFive, Commute g (productMap e u) := by
  classical
  have hp : ∀ j, (pr j).Prime := fun j => Fact.out
  have ho : ∀ j, Odd (pr j) := fun j => (hp j).odd_of_ne_two (hn j)
  let V (j : ι) : Sylow (pr j) SymFive := default
  choose v hv using fun j =>
    normalize_frame h (X j).toSubgroup (X j).isPGroup (V j)
  let D (j : ι) := (X j).toSubgroup ⊓ (active (pr j) Q).comap f
  have hD (j : ι) : IsPGroup (pr j) (D j) := (X j).isPGroup.to_inf_left
  obtain ⟨t,hs,hf,hfix⟩ := coordinate_lists hp ho hi D hD
    (frame_commutes h D _ (fun _ => inf_le_right) hc) hl V k v a ha
  refine ⟨t,hs,fun j g hg hg' => ?_⟩
  have fix := hfix j g ⟨hg.1,hg'⟩ (paint_invariant h (X j) (V j) _ (hv j) hg)
  exact frame_centralizes h fix fun i =>
    fixed_coeff h (X j) (V j) _ (hv j) hg i (hf j i) (fix i)

/-- Completion of the odd tests after the auxiliary-point construction.
The local input is entirely inside A5 and S5, independent of the number of factors. -/
theorem fill_at_five [Finite G] [Finite I] (hf : Function.Surjective f)
    (iso : (I → AltFive) ≃* f.ker) (hi : Function.Injective pr) (hn : ∀ j, pr j ≠ 2)
    (hl : Palette pr)
    {D : Subgroup G → Prop} {B : Subgroup Q → Prop}
    (hd : ∀ (P R : Sylow 2 G) (x : G), B (shadow f P R x) →
      ∀ a : f.ker, D (hit P R (a.val * x)))
    (hc : Pairwise fun i j => ∀ u ∈ active (pr i) Q, ∀ v ∈ active (pr j) Q, Commute u v) :
    FillRegular pr f D B := by
  classical
  intro P R X Y x hb hm a b ha
  obtain ⟨_,e,w,h,hw⟩ :=
    normalized_coordinates (MonoidHom.id G) f.ker iso _ P.isPGroup
  have hh := four_contained h P _ (Subgroup.map_id _) hw
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨m,h2⟩ := aligned_word f P R x e
  change hit P R (productMap e a * x) ⊓ f.ker = ⊥ at ha
  rw [h2] at ha
  choose k hk using fun j => aligned_word f (X j) (Y j) x e
  obtain ⟨t,hs,ht⟩ := regular_coordinates h hi hn hl hc X (fun j => m⁻¹ * k j)
    (a*m) (kernel_regular e P hh _ _ ha)
  let z := t * m⁻¹
  have he : z * m = t := inv_mul_cancel_right _ _
  obtain ⟨u,hu,heq⟩ := keep_cell e P R hh x m h2 (a:=a) (b:=z) (by rw [he]; exact hs)
  refine ⟨e z,u,hu,hd P R x hb (e z),heq.le,fun j => ?_⟩
  refine ⟨1,Subgroup.one_mem _,?_⟩
  rw [one_mul]
  obtain ⟨r,hr⟩ := e.surjective (b j)
  change hit (X j) (Y j) (productMap e z * x) ≤ hit (X j) (Y j) ((b j).val * x)
  rw [← hr]
  change hit (X j) (Y j) (productMap e z * x) ≤ hit (X j) (Y j) (productMap e r * x)
  rw [hk j,hk j]
  intro g hg
  have hu := shadow_active hf (X j) (Y j) x (hm j) hg.2
  have hm' : g ∈ hit (X j) (X j) (productMap e (t * (m⁻¹ * k j))) := by
    rw [← mul_assoc]
    exact hg.1
  have comm := ht j g hm' hu (r * k j)
  refine ⟨⟨hg.1.1,g,hg.1.1,?_⟩,hg.2⟩
  change productMap e (r * k j) * g * (productMap e (r * k j))⁻¹ = g
  rw [← comm.eq,mul_inv_cancel_right]

end Fill

/- ## Twelve regular values with six pairs of distinct colors -/

section Packets

abbrev PairIndex := Fin 6 × Bool

def tile (u : Klein × Klein) : AltFive :=
  insertFour u.1 * markerChange * insertFour u.2

def inTile (s : AltFive) := s ∈ Set.range tile

def tilePack (t : PairIndex → AltFive) : Prop :=
  Function.Injective t ∧ ∀ i, inTile (t i)

def goodAt (P Q : Subgroup SymFive) (x : AltFive) : Prop :=
  ∀ a ∈ P, ∀ b ∈ Q, a * x.val = x.val * b → a = 1

def apartAt (P Q : Subgroup SymFive) (x y : AltFive) : Prop :=
  ∀ a ∈ P, ∀ b ∈ Q, a * x.val * b ≠ y.val

def pairsAt (P Q : Subgroup SymFive) : Prop :=
  ∃ t : PairIndex → AltFive, tilePack t ∧
    (∀ i, goodAt P Q (t i)) ∧ ∀ r, apartAt P Q (t (r,false)) (t (r,true))

def testAt (p : ℕ) : Prop :=
  ∀ P Q : Sylow p SymFive, pairsAt P.toSubgroup Q.toSubgroup

theorem paired_overlap {t s : PairIndex → AltFive} (ht : tilePack t) (hs : tilePack s) :
    ∃ r, t (r,false) ∈ Set.range s ∧ t (r,true) ∈ Set.range s := by
  classical
  by_contra hn
  have h (r : Fin 6) : ∃ b : Bool, t (r,b) ∉ Set.range s := by
    by_cases hx : t (r,false) ∈ Set.range s
    · exact ⟨true,fun hy => hn ⟨r,hx,hy⟩⟩
    exact ⟨false,hx⟩
  choose b hb using h
  let u : Fin 6 ⊕ PairIndex → AltFive := Sum.elim (fun i => t (i,b i)) s
  have hinj : Function.Injective u := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (congrArg Prod.fst (ht.1 he))
    · exact (hb i ⟨j,he.symm⟩).elim
    · exact (hb j ⟨i,he⟩).elim
    exact congrArg Sum.inr (hs.1 he)
  have hx : ∀ i, ∃ j, tile j = u i := by
    rintro (i|i)
    · exact ht.2 _
    exact hs.2 _
  choose v hv using hx
  have hle := Nat.card_le_card_of_injective v (show Function.Injective v from fun i j hij =>
    hinj ((hv i).symm.trans ((congrArg tile hij).trans (hv j))))
  rw [Nat.card_sum,PairIndex,Nat.card_prod,Nat.card_prod,Nat.card_fin,
    show Nat.card Bool = 2 by simp,IsKleinFour.card_four] at hle
  contradiction

theorem right_factor {a : AltFive} (ha : freeCell baseSylow a) :
    ∃ l : AltFive, ∀ x, inTile x → sameCell baseSylow a (x*l) := by
  have hbase : fixedFive baseSylow = 4 :=
    (base_point _).mp (unique_common baseSylow).choose_spec.1
  have ha4 : a.val 4 ≠ 4 := by
    intro he
    have hs : a • baseSylow = baseSylow := by
      apply point_bijective.1
      rw [fixedFive_move,hbase,he]
    rw [freeCell,hs,inf_idem] at ha
    have hh : Nat.card insertFour.range = 1 := by
      simp [show insertFour.range = ⊥ from ha]
    exact absurd (hh.symm.trans inserted_card) (by decide)
  obtain ⟨u,hu⟩ := (by decide : ∀ i : Five, i ≠ 4 →
    ∃ t : Klein, (invol t * markerChange.val) 4 = i) _ ha4
  let c := insertFour u * markerChange
  let l := c⁻¹ * a
  have he : l • baseSylow = baseSylow := by
    change (c⁻¹ * a) • baseSylow = baseSylow
    rw [mul_smul,inv_smul_eq_iff]
    apply point_bijective.1
    rw [fixedFive_move,fixedFive_move,hbase]
    exact hu.symm
  refine ⟨l,?_⟩
  rintro _ ⟨⟨v,w⟩,rfl⟩
  have hm : l⁻¹ * insertFour w * l ∈ baseSylow.toSubgroup := by
    have hv : l⁻¹ • baseSylow = baseSylow := by rw [inv_smul_eq_iff,he]
    rw [← hv]
    exact ⟨insertFour w,show insertFour w ∈ insertFour.range from ⟨_,rfl⟩,
      show l⁻¹ * insertFour w * (l⁻¹)⁻¹ = _ by rw [inv_inv]⟩
  refine ⟨insertFour (v * u⁻¹),show insertFour (v * u⁻¹) ∈ insertFour.range from ⟨_,rfl⟩,
    _,hm,?_⟩
  have hac : a = c * l := (mul_inv_cancel_left c a).symm
  rw [map_mul,map_inv,hac]
  change insertFour v * (insertFour u)⁻¹ * (insertFour u * markerChange * l) * _ =
    insertFour v * markerChange * insertFour w * l
  group

variable {p : ℕ}

theorem test_cell {x : AltFive} (V : Sylow p SymFive) (v : SymFive) (k : AltFive)
    (h : goodAt (v • V).toSubgroup ((k.val * v) • V).toSubgroup x) :
    freeCell V (gauge v (x*k)) := by
  apply (eq_bot_iff_forall _).mpr
  rintro a ⟨ha,hb⟩
  obtain ⟨b,hb,he⟩ : ∃ b ∈ V.toSubgroup, gauge v (x*k) * b * (gauge v (x*k))⁻¹ = a := hb
  have hv := h (v * a * v⁻¹) ⟨a,ha,rfl⟩
    ((k.val * v) * b * (k.val * v)⁻¹) ⟨b,hb,rfl⟩
  have hz : v * a * v⁻¹ = 1 := by
    apply hv
    rw [← he,gauge]
    change v * (v⁻¹ * (x.val * k.val) * v * b * (v⁻¹ * (x.val * k.val) * v)⁻¹) * v⁻¹ *
      x.val = _
    group
  exact mul_left_cancel (a:=v) ((mul_inv_eq_iff_eq_mul.mp hz).trans (by rw [one_mul,mul_one]))

theorem apart_cell {x y : AltFive} (V : Sylow p SymFive) (v : SymFive) (k : AltFive)
    (h : apartAt (v • V).toSubgroup ((k.val * v) • V).toSubgroup x y) :
    paint V (gauge v (x*k)) ≠ paint V (gauge v (y*k)) := by
  rw [Ne,paint_eq]
  rintro ⟨a,ha,b,hb,he⟩
  apply h (v * a * v⁻¹) ⟨a,ha,rfl⟩ ((k.val * v) * b * (k.val * v)⁻¹) ⟨b,hb,rfl⟩
  change a * (v⁻¹ * (x.val * k.val) * v) * b = v⁻¹ * (y.val * k.val) * v at he
  calc
    _ = v * (a * (v⁻¹ * (x.val * k.val) * v) * b) * (k.val * v)⁻¹ := by group
    _ = _ := by rw [he]; group

variable {ι : Type} {pr : ι → ℕ}

def handles (V : Sylow p SymFive) (v : SymFive) (k : AltFive)
    (t : PairIndex → AltFive) : Prop :=
  (∀ i, freeCell V (gauge v (t i * k))) ∧ ∀ r,
    paint V (gauge v (t (r,false) * k)) ≠ paint V (gauge v (t (r,true) * k))

theorem choose_pack [Fact p.Prime] (h : testAt p) (hi : Function.Injective pr)
    (V : (j : ι) → Sylow (pr j) SymFive) (v : ι → SymFive) (k : ι → AltFive) :
    ∃ t : PairIndex → AltFive, tilePack t ∧ ∀ j, pr j = p → handles (V j) (v j) (k j) t := by
  by_cases he : ∃ i, pr i = p
  · obtain ⟨i,rfl⟩ := he
    obtain ⟨t,ht,hg,ha⟩ := h (v i • V i) (((k i).val * v i) • V i)
    refine ⟨t,ht,fun j hj => ?_⟩
    rw [hi hj]
    exact ⟨fun a => test_cell _ _ _ (hg a),fun r => apart_cell _ _ _ (ha r)⟩
  obtain ⟨t,ht,_⟩ := h default default
  exact ⟨t,ht,fun i hi => (he ⟨i,hi⟩).elim⟩

theorem pack_survives {t s : PairIndex → AltFive} (ht : tilePack t) (hs : tilePack s)
    {V : Sylow p SymFive} {v : SymFive} {k : AltFive} (hc : handles V v k t) :
    ((fun x : AltFive => paint V (gauge v (x * k))) ''
      (Set.range t ∩ Set.range s)).Nontrivial := by
  obtain ⟨r,h0,h1⟩ := paired_overlap ht hs
  exact ⟨_,⟨_,⟨⟨(r,false),rfl⟩,h0⟩,rfl⟩,_,⟨_,⟨⟨(r,true),rfl⟩,h1⟩,rfl⟩,hc.2 r⟩

theorem large_trivial [Fact p.Prime] (V : Sylow p SymFive)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : V.toSubgroup = ⊥ := by
  have hp : p.Prime := Fact.out
  have hd : ¬ p ∣ Nat.card SymFive := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,
      show Nat.factorial 5 = 2*2*2*3*5 by decide]
    simp only [hp.dvd_mul]
    have h (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : ¬ p ∣ q :=
      fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    simp [h 2 (by decide) h2,h 3 (by decide) h3,h 5 (by decide) h5]
  have hc := Sylow.card_eq_multiplicity V
  rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero] at hc
  exact Subgroup.card_eq_one.mp hc

theorem trivial_handles {V : Sylow p SymFive} (hv : V.toSubgroup = ⊥)
    (v : SymFive) (k : AltFive) {t : PairIndex → AltFive} (ht : tilePack t) :
    handles V v k t := by
  constructor
  · intro i
    rw [freeCell,hv,bot_inf_eq]
  intro r he
  obtain ⟨a,ha,b,hb,he⟩ := (paint_eq V).mp he
  rw [hv,mem_bot] at ha hb
  rw [ha,hb,one_mul,mul_one,gauge,gauge] at he
  have hh : t (r,false) * k = t (r,true) * k := Subtype.ext (mul_left_cancel (mul_right_cancel he))
  exact absurd (congrArg Prod.snd (ht.1 (mul_right_cancel hh))) (by decide : false ≠ true)

theorem palette_of_tests [∀ j, Fact (pr j).Prime] (hi : Function.Injective pr)
    (hn : ∀ j, pr j ≠ 2) (h3 : testAt 3) (h5 : testAt 5) : Palette pr := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro V k v a ha
  obtain ⟨l,hl⟩ := right_factor ha
  obtain ⟨t,ht,ht'⟩ := choose_pack h3 hi V v (fun j => l*k j)
  obtain ⟨s,hs,hs'⟩ := choose_pack h5 hi V v (fun j => l*k j)
  let S := Set.range t ∩ Set.range s
  have hfree (j : ι) (x : AltFive) (hx : x ∈ S) : freeCell (V j) (gauge (v j) (x * (l*k j))) := by
    by_cases h : pr j = 5
    · obtain ⟨i,rfl⟩ := hx.2
      exact (hs' j h).1 i
    obtain ⟨i,rfl⟩ := hx.1
    by_cases h' : pr j = 3
    · exact (ht' j h').1 i
    exact (trivial_handles (large_trivial (V j) (hn j) h' h) _ _ ht).1 i
  have hnt (j : ι) : ((fun x : AltFive => paint (V j) (gauge (v j) (x * (l*k j)))) ''
      S).Nontrivial := by
    by_cases h : pr j = 5
    · rw [show S = _ from Set.inter_comm (Set.range t) (Set.range s)]
      exact pack_survives hs ht (hs' j h)
    by_cases h' : pr j = 3
    · exact pack_survives ht hs (ht' j h')
    exact pack_survives ht hs (trivial_handles (large_trivial (V j) (hn j) h' h) _ _ ht)
  refine ⟨(· * l) '' S,?_,?_,?_,?_⟩
  · obtain ⟨r,hr,_⟩ := paired_overlap ht hs
    exact ⟨_,_,⟨⟨(r,false),rfl⟩,hr⟩,rfl⟩
  · rintro _ ⟨_,⟨⟨i,rfl⟩,_⟩,rfl⟩
    exact hl _ (ht.2 i)
  · rintro _ ⟨x,hx,rfl⟩ j
    rw [mul_assoc]
    exact hfree j x hx
  intro j
  rw [Set.image_image]
  simpa only [mul_assoc] using hnt j

end Packets

/- ## Cyclic subgroups in the degree-five permutation group -/

section Cycles

variable {p n : ℕ} [NeZero p]

/-- A row gives the permutations representing the elements of the additive cyclic group. -/
structure CycleRows (p n : ℕ) [NeZero p] where
  act : Fin n → Fin p → Five → Five
  zero : ∀ i x, act i 0 x = x
  add : ∀ i a b x, act i (a+b) x = act i a (act i b x)
  distinct : ∀ i a b, a ≠ b → ∃ x, act i a x ≠ act i b x

variable (c : CycleRows p n)

def cyclicPerm (i : Fin n) (a : Fin p) : SymFive where
  toFun := c.act i a
  invFun := c.act i (-a)
  left_inv x := by rw [← c.add,neg_add_cancel,c.zero]
  right_inv x := by rw [← c.add,add_neg_cancel,c.zero]

def cyclicRep (i : Fin n) : Multiplicative (Fin p) →* SymFive where
  toFun a := cyclicPerm c i a.toAdd
  map_one' := Equiv.Perm.ext (c.zero i)
  map_mul' a b := Equiv.Perm.ext (c.add i a.toAdd b.toAdd)

theorem cyclic_injective (i : Fin n) : Function.Injective (cyclicRep c i) := by
  intro a b he
  by_contra hn
  obtain ⟨x,hx⟩ := c.distinct i a.toAdd b.toAdd (fun h => hn (congrArg Multiplicative.ofAdd h))
  exact hx (congrArg (fun t : SymFive => t x) he)

theorem cyclic_card (i : Fin n) : Nat.card (cyclicRep c i).range = p := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (cyclic_injective c i)).toEquiv]
  exact (Nat.card_congr (@Multiplicative.toAdd (Fin p))).trans (Nat.card_fin p)

theorem cyclic_index (i : Fin n) : (cyclicRep c i).range.index * p = 120 := by
  have hc := (cyclicRep c i).range.index_mul_card
  rw [cyclic_card,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at hc
  exact hc.trans (by decide)

variable [Fact p.Prime]

def cyclicSylow (h : ¬p^2 ∣ 120) (i : Fin n) : Sylow p SymFive :=
  (IsPGroup.of_card (show Nat.card (cyclicRep c i).range = p^1 by
    rw [pow_one,cyclic_card])).toSylow (by
      intro hd
      apply h
      rw [pow_two,← cyclic_index c i]
      exact Nat.mul_dvd_mul hd dvd_rfl)

theorem cyclic_range (h : ¬p^2 ∣ 120) (i : Fin n) (g : SymFive) :
    g ∈ (cyclicSylow c h i).toSubgroup ↔ ∃ a, cyclicPerm c i a = g := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.toAdd,rfl⟩
  rintro ⟨a,rfl⟩
  exact ⟨Multiplicative.ofAdd a,rfl⟩

def shiftCycle (z : Fin n × Klein) (a : Fin p) (x : Five) : Five :=
  invol z.2 (c.act z.1 a ((invol z.2)⁻¹ x))

theorem cyclic_coverage {m : ℕ} (h : ¬p^2 ∣ 120)
    (hsize : Nat.card (Sylow p SymFive) ≤ m) (reps : Fin m → Fin n × Klein) (a : Fin p)
    (hd : ∀ i j, i ≠ j → ∀ b, ∃ x, shiftCycle c (reps i) a x ≠ shiftCycle c (reps j) b x)
    (P : Sylow p SymFive) : ∃ i u, P = invol u • cyclicSylow c h i := by
  let T (i : Fin m) := invol (reps i).2 • cyclicSylow c h (reps i).1
  have hinj : Function.Injective T := by
    intro i j he
    by_contra hne
    let g := invol (reps i).2 * cyclicPerm c (reps i).1 a * (invol (reps i).2)⁻¹
    have hg : g ∈ (T i).toSubgroup :=
      ⟨_, (cyclic_range c h (reps i).1 _).mpr ⟨a,rfl⟩,rfl⟩
    rw [he] at hg
    obtain ⟨s,hs,hg⟩ : ∃ s ∈ (cyclicSylow c h (reps j).1).toSubgroup,
      invol (reps j).2 * s * (invol (reps j).2)⁻¹ = g := hg
    obtain ⟨b,rfl⟩ := (cyclic_range c h _ _).mp hs
    obtain ⟨x,hx⟩ := hd i j hne b
    exact hx (congrArg (fun u : SymFive => u x) hg.symm)
  have hs := ((Nat.bijective_iff_injective_and_card T).mpr
    ⟨hinj,le_antisymm (Nat.card_le_card_of_injective T hinj) (by rw [Nat.card_fin]; exact hsize)⟩).2
  obtain ⟨i,hi⟩ := hs P
  exact ⟨_,_,hi.symm⟩

omit [Fact p.Prime] [NeZero p] in
theorem shift_pairs (P Q : Sylow p SymFive)
    (h : pairsAt P.toSubgroup Q.toSubgroup) (u v : Klein) :
    pairsAt (invol u • P).toSubgroup (invol v • Q).toSubgroup := by
  obtain ⟨t,ht,hg,ha⟩ := h
  refine ⟨fun i => insertFour u * t i * (insertFour v)⁻¹,⟨?_,?_⟩,?_,?_⟩
  · exact fun _ _ he => ht.1 (mul_left_cancel (mul_right_cancel he))
  · intro i
    obtain ⟨⟨k,l⟩,he⟩ := ht.2 i
    refine ⟨(u*k,l*v⁻¹),?_⟩
    change tile _ = insertFour u * t i * (insertFour v)⁻¹
    rw [← he]
    simp only [tile,map_mul,map_inv,mul_assoc]
  · rintro i _ ⟨a,hp,rfl⟩ _ ⟨b,hq,rfl⟩ he
    change invol u * a * (invol u)⁻¹ * (invol u * (t i).val * (invol v)⁻¹) =
      invol u * (t i).val * (invol v)⁻¹ * (invol v * b * (invol v)⁻¹) at he
    have h' := congrArg (fun z => (invol u)⁻¹ * z * invol v) he
    group at h'
    change invol u * a * (invol u)⁻¹ = 1
    rw [hg i _ hp _ hq h',mul_one,mul_inv_cancel]
  rintro i _ ⟨a,hp,rfl⟩ _ ⟨b,hq,rfl⟩ he
  change invol u * a * (invol u)⁻¹ * (invol u * (t (i,false)).val * (invol v)⁻¹) *
    (invol v * b * (invol v)⁻¹) = invol u * (t (i,true)).val * (invol v)⁻¹ at he
  have h' := congrArg (fun z => (invol u)⁻¹ * z * invol v) he
  group at h'
  exact ha i a hp b hq h'

end Cycles

/- ## Checking individual entries of the finite witness -/

section Checks

def unitAt : Fin 4 → Klein := ![1,axis 0,axis 1,axis 2]

def tileAt (i : Fin 16) : AltFive := tile
  (unitAt ⟨i.val / 4,by omega⟩,unitAt ⟨i.val % 4,by omega⟩)

def chart : Fin 16 → Five → Five :=
  ![![0,2,1,4,3],
   ![2,0,4,1,3],
   ![1,4,0,2,3],
   ![4,1,2,0,3],
   ![1,3,0,4,2],
   ![3,1,4,0,2],
   ![0,4,1,3,2],
   ![4,0,3,1,2],
   ![2,0,3,4,1],
   ![0,2,4,3,1],
   ![3,4,2,0,1],
   ![4,3,0,2,1],
   ![3,1,2,4,0],
   ![1,3,4,2,0],
   ![2,4,3,1,0],
   ![4,2,1,3,0]]

set_option maxHeartbeats 2500000 in
theorem tile_chart : ∀ i x, (tileAt i).val x = chart i x := by decide

theorem tile_inj : Function.Injective tileAt := by
  intro i j he
  by_contra hn
  obtain ⟨x,hx⟩ := (by decide : ∀ i j, i ≠ j → ∃ x, chart i x ≠ chart j x) i j hn
  rw [← tile_chart,← tile_chart,he] at hx
  contradiction

def readPair (z : Fin 2 → Fin 6 → Fin 16) (i : PairIndex) : Fin 16 :=
  z (if i.2 then 1 else 0) i.1

variable {p n : ℕ} [NeZero p] [Fact p.Prime] (c : CycleRows p n)

theorem check_pair (h : ¬p^2 ∣ 120) (i j : Fin n) (z : Fin 2 → Fin 6 → Fin 16)
    (hd : ∀ r s b d, z b r = z d s → b = d ∧ r = s)
    (hg : ∀ r b a t, a ≠ 0 → ∃ x,
      c.act i a (chart (z b r) x) ≠ chart (z b r) (c.act j t x))
    (ha : ∀ r a t, ∃ x,
      c.act i a (chart (z 0 r) (c.act j t x)) ≠ chart (z 1 r) x) :
    pairsAt (cyclicSylow c h i).toSubgroup (cyclicSylow c h j).toSubgroup := by
  refine ⟨fun k => tileAt (readPair z k),⟨?_,fun _ => ⟨_,rfl⟩⟩,?_,?_⟩
  · rintro ⟨r,b⟩ ⟨s,d⟩ he
    obtain ⟨hbd,hrs⟩ := hd _ _ _ _ (tile_inj he)
    apply Prod.ext hrs
    cases b <;> cases d <;> simp at hbd <;> rfl
  · rintro ⟨r,b⟩ a ha' t ht he
    obtain ⟨a,rfl⟩ := (cyclic_range c h i _).mp ha'
    obtain ⟨t,rfl⟩ := (cyclic_range c h j _).mp ht
    by_cases ha0 : a = 0
    · subst a
      exact Equiv.Perm.ext (c.zero i)
    obtain ⟨x,hx⟩ := hg r (if b then 1 else 0) a t ha0
    rw [← tile_chart,← tile_chart] at hx
    exact (hx (congrArg (fun u : SymFive => u x) he)).elim
  rintro r a ha' t ht he
  obtain ⟨a,rfl⟩ := (cyclic_range c h i _).mp ha'
  obtain ⟨t,rfl⟩ := (cyclic_range c h j _).mp ht
  obtain ⟨x,hx⟩ := ha r a t
  rw [← tile_chart,← tile_chart] at hx
  exact hx (congrArg (fun u : SymFive => u x) he)

theorem all_pairs {m : ℕ} (h : ¬p^2 ∣ 120) (hsize : Nat.card (Sylow p SymFive) ≤ m)
    (reps : Fin m → Fin n × Klein) (a : Fin p)
    (hr : ∀ i j, i ≠ j → ∀ b, ∃ x, shiftCycle c (reps i) a x ≠ shiftCycle c (reps j) b x)
    (z : Fin n → Fin n → Fin 2 → Fin 6 → Fin 16)
    (hd : ∀ i j r s b d, z i j b r = z i j d s → b = d ∧ r = s)
    (hg : ∀ i j r b a t, a ≠ 0 → ∃ x,
      c.act i a (chart (z i j b r) x) ≠ chart (z i j b r) (c.act j t x))
    (ha : ∀ i j r a t, ∃ x,
      c.act i a (chart (z i j 0 r) (c.act j t x)) ≠ chart (z i j 1 r) x) :
    testAt p := by
  intro P Q
  obtain ⟨i,u,rfl⟩ := cyclic_coverage c h hsize reps a hr P
  obtain ⟨j,v,rfl⟩ := cyclic_coverage c h hsize reps a hr Q
  exact shift_pairs _ _ (check_pair c h i j (z i j) (hd i j) (hg i j) (ha i j)) u v

end Checks

/- ## All odd cells at three -/

section Three

def row3 : Fin 4 → Fin 3 → Five → Five :=
  ![![![0,1,2,3,4],![0,1,3,4,2],![0,1,4,2,3]],
   ![![0,1,2,3,4],![0,2,3,1,4],![0,3,1,2,4]],
   ![![0,1,2,3,4],![0,2,4,3,1],![0,4,1,3,2]],
   ![![0,1,2,3,4],![0,3,2,4,1],![0,4,2,1,3]]]

def reps3 : Fin 10 → Fin 4 × Klein :=
  ![(0,unitAt 0),(0,unitAt 2),(1,unitAt 0),(1,unitAt 1),(1,unitAt 2),(1,unitAt 3),(2,unitAt 0),(2,unitAt 1),(3,unitAt 0),(3,unitAt 1)]

def select3 : Fin 4 → Fin 4 → Fin 2 → Fin 6 → Fin 16 :=
  ![![![![0,6,9,2,4,13],![8,3,5,12,10,15]],
     ![![0,6,2,4,3,5],![10,11,1,7,12,14]],
     ![![0,6,9,2,4,13],![8,15,1,7,14,3]],
     ![![9,13,15,3,5,8],![14,1,7,10,12,11]]],
   ![![![0,9,1,8,5,12],![13,2,10,14,3,11]],
     ![![0,6,9,2,5,8],![4,10,12,13,14,3]],
     ![![6,9,4,8,12,2],![1,14,5,10,7,11]],
     ![![0,6,8,14,10,12],![5,13,2,4,3,7]]],
   ![![![0,6,9,1,7,8],![4,11,13,2,15,5]],
     ![![6,9,1,2,3,7],![4,11,13,14,15,5]],
     ![![0,1,4,11,14,2],![7,8,13,15,3,12]],
     ![![0,6,9,1,15,7],![3,13,2,4,11,5]]],
   ![![![6,7,15,3,4,10],![13,2,5,11,12,14]],
     ![![0,9,2,11,3,10],![5,7,12,13,15,1]],
     ![![0,6,9,4,15,2],![7,12,3,5,10,1]],
     ![![0,6,9,3,10,12],![7,13,2,4,11,1]]]]

set_option maxHeartbeats 800000 in
def cycles3 : CycleRows 3 4 where
  act := row3
  zero := by decide
  add := by decide
  distinct := by decide

theorem count_three : Nat.card (Sylow 3 SymFive) ≤ 10 := by
  let P := cyclicSylow cycles3 (by decide) 0
  have hcard : Nat.card P.toSubgroup = 3 := cyclic_card cycles3 _
  have hidx : P.toSubgroup.index = 40 := by
    have h : P.toSubgroup.index * 3 = 120 := cyclic_index cycles3 _
    omega
  have hn : Equiv.swap 0 1 ∈ normalizer (P.toSubgroup : Set SymFive) := by
    apply centralizer_le_normalizer
    intro a ha
    obtain ⟨t,rfl⟩ := (cyclic_range cycles3 (by decide) 0 a).mp ha
    exact Equiv.Perm.ext ((by decide : ∀ (t : Fin 3) (x : Five),
      (cyclicPerm cycles3 0 t * (Equiv.swap 0 1 : SymFive)) x =
      ((Equiv.swap 0 1 : SymFive) * cyclicPerm cycles3 0 t) x) t)
  have hlt : P.toSubgroup < normalizer (P.toSubgroup : Set SymFive) := by
    refine lt_of_le_of_ne le_normalizer fun he => ?_
    rw [← he] at hn
    obtain ⟨t,ht⟩ := (cyclic_range cycles3 (by decide) 0 _).mp hn
    exact (by decide : ∀ t : Fin 3, cyclicPerm cycles3 0 t 0 ≠ Equiv.swap 0 1 (0 : Five)) t
      (congrArg (fun a : SymFive => a 0) ht)
  have hlarge := Subgroup.card_lt_of_lt hlt
  rw [hcard] at hlarge
  have hsize : Nat.card (Sylow 3 SymFive) < 40 := by
    rw [Sylow.card_eq_index_normalizer P]
    have hc := (normalizer (P.toSubgroup : Set SymFive)).index_mul_card
    have h120 : Nat.card SymFive = 120 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; decide
    rw [h120] at hc
    by_contra! he
    have hle : 40 * 4 ≤ 120 := (Nat.mul_le_mul he hlarge).trans_eq hc
    contradiction
  have hd := Sylow.card_dvd_index P
  rw [hidx] at hd
  exact (by decide : ∀ i : Fin 40, i.val ∣ 40 → i.val ≡ 1 [MOD 3] → i.val ≤ 10)
    ⟨_,hsize⟩ hd (card_sylow_modEq_one 3 SymFive)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem test_three : testAt 3 := by
  apply all_pairs cycles3 (by decide) count_three reps3 1 _ select3
  all_goals decide

end Three

/- ## All odd cells at five -/

section FiveChecks

def row5 : Fin 3 → Fin 5 → Five → Five :=
  ![![![0,1,2,3,4],![1,2,3,4,0],![2,3,4,0,1],![3,4,0,1,2],![4,0,1,2,3]],
   ![![0,1,2,3,4],![1,2,4,0,3],![2,4,3,1,0],![4,3,0,2,1],![3,0,1,4,2]],
   ![![0,1,2,3,4],![1,3,4,2,0],![3,2,0,4,1],![2,4,1,0,3],![4,0,3,1,2]]]

def reps5 : Fin 6 → Fin 3 × Klein :=
  ![(0,unitAt 0),(0,unitAt 1),(1,unitAt 0),(1,unitAt 2),(2,unitAt 0),(2,unitAt 1)]

def select5 : Fin 3 → Fin 3 → Fin 2 → Fin 6 → Fin 16 :=
  ![![![![2,3,5,7,8,10],![0,1,4,6,9,11]],
     ![![0,3,6,11,13,14],![1,2,7,10,12,15]],
     ![![3,4,7,9,10,13],![1,5,6,8,11,15]]],
   ![![![0,7,9,11,12,14],![3,4,8,10,13,15]],
     ![![1,3,4,6,9,12],![0,2,5,7,8,13]],
     ![![0,1,6,7,8,11],![2,3,4,5,9,10]]],
   ![![![1,6,7,10,12,13],![2,4,5,9,14,15]],
     ![![0,2,4,7,9,11],![1,3,5,6,8,10]],
     ![![0,1,4,10,11,14],![2,3,6,8,9,12]]]]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 1500000 in
def cycles5 : CycleRows 5 3 where
  act := row5
  zero := by decide
  add := by decide
  distinct := by decide

theorem count_at_five : Nat.card (Sylow 5 SymFive) ≤ 6 := by
  let P := cyclicSylow cycles5 (by decide) 0
  have hidx : P.toSubgroup.index = 24 := by
    have h : P.toSubgroup.index * 5 = 120 := cyclic_index cycles5 _
    omega
  have hd := Sylow.card_dvd_index P
  rw [hidx] at hd
  have he : Nat.card (Sylow 5 SymFive) < 25 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
  exact (by decide : ∀ i : Fin 25, i.val ∣ 24 → i.val ≡ 1 [MOD 5] → i.val ≤ 6)
    ⟨_,he⟩ hd (card_sylow_modEq_one 5 SymFive)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4000 in
theorem test_five : testAt 5 := by
  apply all_pairs cycles5 (by decide) count_at_five reps5 1 _ select5
  all_goals decide

theorem regular_palette {ι : Type} {pr : ι → ℕ} [∀ j, Fact (pr j).Prime]
    (hi : Function.Injective pr) (hn : ∀ j, pr j ≠ 2) : Palette pr :=
  palette_of_tests hi hn test_three test_five

end FiveChecks

end SylowPower

#print axioms SylowPower.nonzero_triangle
#print axioms SylowPower.four_sums
#print axioms SylowPower.unitColor_inj
#print axioms SylowPower.unitColor_ne
#print axioms SylowPower.histogram_apply
#print axioms SylowPower.histogram_pair
#print axioms SylowPower.histogram_one
#print axioms SylowPower.histogram_three
#print axioms SylowPower.mem_centerBlock
#print axioms SylowPower.block_choices
#print axioms SylowPower.quotient_lists
#print axioms SylowPower.nonzero_fixes
#print axioms SylowPower.histogram_equiv
#print axioms SylowPower.histogram_lift
#print axioms SylowPower.odd_lists
#print axioms SylowPower.coprime_meeting
#print axioms SylowPower.separate_axes
#print axioms SylowPower.extend_fixed
#print axioms SylowPower.choose_axis
#print axioms SylowPower.axis_value
#print axioms SylowPower.joint_lists
#print axioms SylowPower.aligned_word
#print axioms SylowPower.frame_inside
#print axioms SylowPower.frame_centralizes
#print axioms SylowPower.kernel_regular
#print axioms SylowPower.product_cell
#print axioms SylowPower.keep_cell
#print axioms SylowPower.paint_eq
#print axioms SylowPower.common_equation
#print axioms SylowPower.fixed_coeff
#print axioms SylowPower.paint_invariant
#print axioms SylowPower.shadow_active
#print axioms SylowPower.frame_permutations
#print axioms SylowPower.frame_commutes
#print axioms SylowPower.lifted_lists
#print axioms SylowPower.coordinate_lists
#print axioms SylowPower.regular_coordinates
#print axioms SylowPower.fill_at_five
#print axioms SylowPower.paired_overlap
#print axioms SylowPower.right_factor
#print axioms SylowPower.test_cell
#print axioms SylowPower.apart_cell
#print axioms SylowPower.choose_pack
#print axioms SylowPower.pack_survives
#print axioms SylowPower.large_trivial
#print axioms SylowPower.trivial_handles
#print axioms SylowPower.palette_of_tests
#print axioms SylowPower.cyclic_injective
#print axioms SylowPower.cyclic_card
#print axioms SylowPower.cyclic_index
#print axioms SylowPower.cyclic_range
#print axioms SylowPower.cyclic_coverage
#print axioms SylowPower.shift_pairs
#print axioms SylowPower.tile_chart
#print axioms SylowPower.tile_inj
#print axioms SylowPower.check_pair
#print axioms SylowPower.all_pairs
#print axioms SylowPower.count_three
#print axioms SylowPower.test_three
#print axioms SylowPower.count_at_five
#print axioms SylowPower.test_five
#print axioms SylowPower.regular_palette
