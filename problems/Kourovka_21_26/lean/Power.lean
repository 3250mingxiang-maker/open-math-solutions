import FormalConjecturesUtil

/-!
# Regular double cosets and actions on a direct power

The two local group hypotheses in this file are explicit. No classification
or assertion about all simple groups is assumed by the kernel.
-/

namespace SylowPower

open MulAction Subgroup

variable {G : Type} [Group G] {p : ℕ}

/-- Distinct colors mean distinct double cosets of the Sylow subgroup. -/
def sameCell (P : Sylow p G) (x y : G) : Prop :=
  ∃ a ∈ P.toSubgroup, ∃ b ∈ P.toSubgroup, a * x * b = y

def freeCell (P : Sylow p G) (x : G) : Prop :=
  P.toSubgroup ⊓ (x • P).toSubgroup = ⊥

theorem freeCell_translate (P : Sylow p G) {x n : G} (hx : freeCell P x)
    (hn : n ∈ normalizer (P.toSubgroup : Set G)) : freeCell P (n * x) := by
  unfold freeCell at *
  rw [mul_smul, eq_bot_iff_forall]
  rintro t ⟨ht, hu⟩
  obtain ⟨s, hs, he⟩ : ∃ s ∈ (x • P).toSubgroup, n * s * n⁻¹ = t := hu
  have hs' : s ∈ P.toSubgroup := (mem_normalizer_iff.mp hn s).mpr (by rwa [he])
  have ht' := (eq_bot_iff_forall _).mp hx s ⟨hs',hs⟩
  rw [← he, ht', mul_one, mul_inv_cancel]

theorem normalizer_cell (P : Sylow p G) {x n : G}
    (hn : n ∈ normalizer (P.toSubgroup : Set G))
    (he : sameCell P x (n * x)) : n ∈ P.toSubgroup := by
  obtain ⟨a,ha,b,hb,h⟩ := he
  have hp : a⁻¹ * n ∈ (x • P).toSubgroup := by
    refine ⟨b,hb,?_⟩
    change x * b * x⁻¹ = a⁻¹ * n
    calc
      _ = a⁻¹ * (a * x * b) * x⁻¹ := by group
      _ = _ := by rw [h]; group
  have hnp : a⁻¹ * n ∈ (x • P).toSubgroup ⊓ normalizer (P : Set G) :=
    ⟨hp, mul_mem (le_normalizer (P.toSubgroup.inv_mem ha)) hn⟩
  rw [(x • P).isPGroup.inf_normalizer_sylow P] at hnp
  simpa only [mul_inv_cancel_left] using P.toSubgroup.mul_mem ha hnp.2

/-- A non-self-normalizing Sylow with a regular cell has at least two. -/
theorem two_cells (P : Sylow p G) (hx : ∃ x, freeCell P x)
    (hn : ∃ n ∈ normalizer (P.toSubgroup : Set G), n ∉ P.toSubgroup) :
    ∃ x y, freeCell P x ∧ freeCell P y ∧ ¬sameCell P x y := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨n,hn,hne⟩ := hn
  exact ⟨x,n*x,hx,freeCell_translate P hx hn,fun h => hne (normalizer_cell P hn h)⟩

variable {X : Type} [MulAction G X]

/-- The quotient by the center acts on the orbits of the center. -/
@[instance_reducible] def centralAction (G X : Type) [Group G] [MulAction G X] :
    MulAction (G ⧸ center G) (Quotient (orbitRel (center G) X)) where
  smul := Quotient.map₂ (fun g x => g • x) (by
    intro a b h x y k
    have hc := QuotientGroup.leftRel_apply.mp h
    obtain ⟨z, hz⟩ := mem_orbit_iff.mp (orbitRel_apply.mp k)
    apply orbitRel_apply.mpr
    refine ⟨z * (⟨a⁻¹ * b, hc⟩ : center G)⁻¹, ?_⟩
    rw [← hz]
    change (z.val * (a⁻¹ * b)⁻¹) • (b • y) = a • (z.val • y)
    rw [← mul_smul, ← mul_smul, mem_center_iff.mp z.property a]
    congr 1
    rw [mul_assoc, ← mem_center_iff.mp ((center G).inv_mem hc) b]
    group)
  one_smul := by
    intro u
    refine Quotient.inductionOn u fun x => ?_
    exact congrArg (Quotient.mk (orbitRel (center G) X)) (one_smul G x)
  mul_smul := by
    intro g h u
    refine QuotientGroup.induction_on g fun a => ?_
    refine QuotientGroup.induction_on h fun b => ?_
    refine Quotient.inductionOn u fun x => ?_
    exact congrArg (Quotient.mk (orbitRel (center G) X)) (mul_smul a b x)


theorem no_swap (hG : IsPGroup p G) (hp : Odd p) (x : X) (g : G)
    (h : g • (g • x) = x) : g • x = x := by
  obtain ⟨n, hn⟩ := hG.exists_pow_pow_eq_one g
  obtain ⟨k,hk⟩ := hp.pow (n := n)
  have he : ∀ a : ℕ, g ^ (2 * a) • x = x := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ, add_comm, pow_add, mul_smul, ih, sq, mul_smul, h]
  have he' : g ^ (p ^ n) • x = x := by rw [hn, one_smul]
  rwa [hk, pow_succ', mul_smul, he] at he'

/-- Encode a bit on each central orbit by marking its representative
with that bit and giving the other points the complementary bit. -/
theorem color_lift (hG : IsPGroup p G) (hp : Odd p)
    (c : Quotient (orbitRel (center G) X) → Bool)
    (hc : ∀ g : G, (∀ x : X, c ⟦g • x⟧ = c ⟦x⟧) → ∀ x : X,
      (Quotient.mk (orbitRel (center G) X) (g • x)) = ⟦x⟧) :
    ∃ f : X → Bool, ∀ g : G, (∀ x, f (g • x) = f x) → ∀ x : X, g • x = x := by
  classical
  let q := Quotient.mk (orbitRel (center G) X)
  let f (x : X) := if x = (q x).out then c (q x) else !(c (q x))
  refine ⟨f, ?_⟩
  intro g h
  have comm (z : center G) (x : X) : g • (z • x) = z • (g • x) := by
    change g • (z.val • x) = z.val • (g • x)
    rw [← mul_smul, ← mul_smul, mem_center_iff.mp z.property g]
  have qz (z : center G) (x : X) : q (z • x) = q x :=
    Quotient.sound (orbitRel_apply.mpr ⟨z,rfl⟩)
  have rep (x : X) (hx : x = (q x).out) : g • x = (q (g • x)).out := by
    by_contra hy
    obtain ⟨z,hz⟩ : ∃ z : center G, z • (g • x) = (q (g • x)).out :=
      orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q (g • x))))
    have hn : z • (g • x) ≠ g • x := by rw [hz]; exact Ne.symm hy
    have hne : z • (z • (g • x)) ≠ g • x :=
      fun e => hn (no_swap hG hp (g • x) z.val e)
    have h1 : z • x ≠ (q x).out := by
      rw [← hx]
      exact fun e => hn (by rw [← comm, e])
    have h2 : z • (z • x) ≠ (q x).out := by
      rw [← hx]
      exact fun e => hne (by rw [← comm, ← comm, e])
    have h3 : z • (z • (g • x)) ≠ (q (g • x)).out := by
      rw [← hz]
      exact fun e => hn (MulAction.injective z e)
    have he : f (z • (g • x)) = f (z • (z • (g • x))) := by
      rw [← comm, ← comm, h, h]
      simp only [f, qz, ite_eq_right h1, ite_eq_right h2]
    simp only [f, qz, ite_eq_left hz, ite_eq_right h3, Bool.eq_not_self] at he
  have prop (x : X) : g • (q x).out = (q (g • x)).out ∧ c (q (g • x)) = c (q x) := by
    have e : q (q x).out = q x := Quotient.out_eq (q x)
    obtain ⟨z, hz⟩ : ∃ z : center G, z • x = (q x).out :=
      orbitRel_apply.mp (Quotient.exact e)
    have qe : q (g • (q x).out) = q (g • x) := by rw [← hz, comm, qz]
    have hrep := rep (q x).out (by rw [e])
    refine ⟨by rwa [qe] at hrep, ?_⟩
    have he := h (q x).out
    simp only [f, ite_eq_left hrep, qe, e, ite_true] at he
    exact he
  intro x
  have hq := hc g (fun x => (prop x).2) x
  obtain ⟨z, hz⟩ : ∃ z : center G, z • (q x).out = x :=
    orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q x)).symm)
  have he := (prop x).1
  change q (g • x) = q x at hq
  rw [hq] at he
  calc
    _ = g • (z • (q x).out) := by rw [hz]
    _ = x := by rw [comm, he, hz]

/-- Every finite odd p-group admits a two-coloring distinguishing its
permutation image, with no transitivity or faithfulness assumption. -/
theorem binary_color [Fact p.Prime] (hp : Odd p) [Finite G] (hG : IsPGroup p G) :
    ∃ f : X → Bool, ∀ g : G, (∀ x, f (g • x) = f x) → ∀ x : X, g • x = x := by
  classical
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G X with
  | ind n ih =>
    rcases subsingleton_or_nontrivial G with hs|hs
    · exact ⟨fun _ => false, fun g _ x => by rw [Subsingleton.elim g 1,one_smul]⟩
    have := hG.center_nontrivial
    have lt : Nat.card (G ⧸ center G) < n := by
      rw [← hn, ← index_eq_card]
      calc
        _ < (center G).index * Nat.card (center G) := by
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
            (Finite.one_lt_card (α := center G)) (center G).index_pos
        _ = _ := (center G).index_mul_card
    let := centralAction G X
    obtain ⟨c,hc⟩ := ih _ lt (X := Quotient (orbitRel (center G) X))
      (hG.to_quotient (center G)) rfl
    apply color_lift hG hp c
    intro g h x
    apply hc (g : G ⧸ center G) _ ⟦x⟧
    intro u
    exact Quotient.inductionOn u h


theorem sameCell_swap (P : Sylow p G) {a b : G} (h : sameCell P a b) : sameCell P b a := by
  obtain ⟨i,hi,j,hj,rfl⟩ := h
  exact ⟨_,P.toSubgroup.inv_mem hi,_,P.toSubgroup.inv_mem hj,by group⟩

theorem restrict_cells (P : Sylow p G) (N : Subgroup G)
    (hs : ∀ g : G, ∃ x ∈ N, ∃ a ∈ P.toSubgroup, x * a = g)
    (h : ∃ x y, freeCell P x ∧ freeCell P y ∧ ¬sameCell P x y) :
    ∃ s : Bool → N, (∀ b, freeCell P (s b).val) ∧ ∀ b c, sameCell P (s b).val (s c).val → b = c := by
  obtain ⟨u,v,hu,hv,hne⟩ := h
  obtain ⟨x,hx,a,ha,rfl⟩ := hs u
  obtain ⟨y,hy,b,hb,rfl⟩ := hs v
  have eq {c : G} (hc : c ∈ P.toSubgroup) : c • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer hc)
  rw [freeCell, mul_smul, eq ha] at hu
  rw [freeCell, mul_smul, eq hb] at hv
  have hxy : ¬sameCell P x y := by
    rintro ⟨i,hi,j,hj,hij⟩
    apply hne
    refine ⟨i,hi,_,P.toSubgroup.mul_mem (P.toSubgroup.mul_mem
      (P.toSubgroup.inv_mem ha) hj) hb, ?_⟩
    rw [← hij]
    group
  refine ⟨fun c => if c then ⟨y,hy⟩ else ⟨x,hx⟩,?_,?_⟩
  · rintro (_|_)
    · exact hu
    · exact hv
  · rintro (_|_) (_|_) h'
    · rfl
    · exact (hxy h').elim
    · exact (hxy (sameCell_swap P h')).elim
    · rfl

theorem freeCell_equation (P : Sylow p G) {x a b : G} (h : freeCell P x)
    (ha : a ∈ P.toSubgroup) (hb : b ∈ P.toSubgroup) (e : a * x = x * b) :
    a = 1 ∧ b = 1 := by
  have ha' : a ∈ (x • P).toSubgroup := by
    refine ⟨b,hb,?_⟩
    change x * b * x⁻¹ = a
    rw [← e, mul_inv_cancel_right]
  have he : a = 1 := (eq_bot_iff_forall _).mp h a ⟨ha,ha'⟩
  rw [he,one_mul] at e
  exact ⟨he,mul_left_cancel (a := x) (by rw [mul_one, ← e])⟩

/-- In wreath product coordinates a common element has a shared
permutation and a left and right coefficient at each position. These
equations force the permutation and all the coefficients to be trivial. -/
theorem clear_power {T I : Type} [Group T] [Finite T] [MulAction T I]
    [Fact p.Prime] (hp : Odd p) (ht : IsPGroup p T)
    (P : Sylow p G) (N : Subgroup G)
    (hs : ∀ g : G, ∃ x ∈ N, ∃ a ∈ P.toSubgroup, x * a = g)
    (hx : ∃ x, freeCell P x)
    (hn : ∃ n ∈ normalizer (P.toSubgroup : Set G), n ∉ P.toSubgroup) :
    ∃ s : I → N, ∀ (g : T) (a b : I → P.toSubgroup),
      (∀ i, (a i).val * (s i).val = (s (g • i)).val * (b i).val) →
      ∀ i, g • i = i ∧ (a i).val = 1 ∧ (b i).val = 1 := by
  obtain ⟨w,hw,hd⟩ := restrict_cells P N hs (two_cells P hx hn)
  obtain ⟨c,hc⟩ := binary_color (X := I) hp ht
  refine ⟨fun i => w (c i), ?_⟩
  intro g a b e i
  have hf : g • i = i := by
    apply hc g _ i
    intro j
    apply Eq.symm
    apply hd
    refine ⟨_,(a j).property,_,P.toSubgroup.inv_mem (b j).property,?_⟩
    dsimp only at e
    rw [e, mul_inv_cancel_right]
  refine ⟨hf,freeCell_equation P (hw (c i)) (a i).property (b i).property ?_⟩
  simpa only [hf] using e i

/-- With three colors the distinguished point of a central orbit can
be recognized even in an orbit of length two. On the other points use
the cyclic successor of the distinguished point's color. -/
theorem ternary_lift (c : Quotient (orbitRel (center G) X) → Fin 3)
    (hc : ∀ g : G, (∀ x : X, c ⟦g • x⟧ = c ⟦x⟧) → ∀ x : X,
      (Quotient.mk (orbitRel (center G) X) (g • x)) = ⟦x⟧) :
    ∃ f : X → Fin 3, ∀ g : G, (∀ x, f (g • x) = f x) → ∀ x : X, g • x = x := by
  classical
  let q := Quotient.mk (orbitRel (center G) X)
  let f (x : X) := if x = (q x).out then c (q x) else c (q x) + 1
  refine ⟨f, ?_⟩
  intro g h
  have comm (z : center G) (x : X) : g • (z • x) = z • (g • x) := by
    change g • (z.val • x) = z.val • (g • x)
    rw [← mul_smul, ← mul_smul, mem_center_iff.mp z.property g]
  have qz (z : center G) (x : X) : q (z • x) = q x :=
    Quotient.sound (orbitRel_apply.mpr ⟨z,rfl⟩)
  have rep (x : X) (hx : x = (q x).out) : g • x = (q (g • x)).out := by
    by_contra hy
    obtain ⟨z,hz⟩ : ∃ z : center G, z • (g • x) = (q (g • x)).out :=
      orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q (g • x))))
    have hn : z • x ≠ (q x).out := by
      rw [← hx]
      intro e
      exact hy (by rw [← hz, ← comm, e])
    have h₁ := h x
    have h₂ := h (z • x)
    simp only [f, ite_eq_left hx, ite_eq_right hy] at h₁
    simp only [f, comm, qz, ite_eq_left hz, ite_eq_right hn] at h₂
    have ne : ∀ a b : Fin 3, a + 1 = b → a = b + 1 → False := by decide
    exact ne _ _ h₁ h₂
  have prop (x : X) : g • (q x).out = (q (g • x)).out ∧ c (q (g • x)) = c (q x) := by
    have e : q (q x).out = q x := Quotient.out_eq (q x)
    obtain ⟨z,hz⟩ : ∃ z : center G, z • x = (q x).out :=
      orbitRel_apply.mp (Quotient.exact e)
    have qe : q (g • (q x).out) = q (g • x) := by rw [← hz, comm, qz]
    have hrep := rep (q x).out (by rw [e])
    refine ⟨by rwa [qe] at hrep, ?_⟩
    have he := h (q x).out
    simp only [f, ite_eq_left hrep, qe, e, ite_true] at he
    exact he
  intro x
  have hq := hc g (fun x => (prop x).2) x
  obtain ⟨z,hz⟩ : ∃ z : center G, z • (q x).out = x :=
    orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q x)).symm)
  have he := (prop x).1
  change q (g • x) = q x at hq
  rw [hq] at he
  calc
    _ = g • (z • (q x).out) := by rw [hz]
    _ = x := by rw [comm, he, hz]

/-- Free ternary coloring for the permutation image of a finite p-group.
The set on which it acts can have any cardinality. -/
theorem ternary_color [Fact p.Prime] [Finite G] (hG : IsPGroup p G) :
    ∃ f : X → Fin 3, ∀ g : G, (∀ x, f (g • x) = f x) → ∀ x : X, g • x = x := by
  classical
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G X with
  | ind n ih =>
    rcases subsingleton_or_nontrivial G with hs|hs
    · exact ⟨fun _ => 0, fun g _ x => by rw [Subsingleton.elim g 1,one_smul]⟩
    have := hG.center_nontrivial
    have lt : Nat.card (G ⧸ center G) < n := by
      rw [← hn, ← index_eq_card]
      calc
        _ < (center G).index * Nat.card (center G) := by
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
            (Finite.one_lt_card (α := center G)) (center G).index_pos
        _ = _ := (center G).index_mul_card
    let := centralAction G X
    obtain ⟨c,hc⟩ := ih _ lt (X := Quotient (orbitRel (center G) X))
      (hG.to_quotient (center G)) rfl
    apply ternary_lift c
    intro g h x
    apply hc (g : G ⧸ center G) _ ⟦x⟧
    intro u
    exact Quotient.inductionOn u h

section Planes

/- ### A two-vector base in odd characteristic

For even dimension use a subgroup of odd index preserving a partition
into planes. Each plane has at least three inequivalent ordered bases
under its Sylow 2-subgroup. -/

def linearOrder (q n : ℕ) := ∏ i : Fin n, (q ^ n - q ^ i.val)

theorem linearOrder_succ (q n : ℕ) :
    linearOrder q (n+1) = (q ^ (n+1) - 1) * (q ^ n * linearOrder q n) := by
  unfold linearOrder
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  conv_lhs =>
    arg 2
    ext i
    rw [pow_succ', pow_succ', ← Nat.mul_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem linearOrder_pos {q : ℕ} (hq : 1 < q) (n : ℕ) : 0 < linearOrder q n :=
  Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)

theorem odd_exponent {q : ℕ} (hq : 1 < q) (h : ¬2 ∣ q) (n : ℕ) :
    multiplicity 2 (q ^ (2*n+1) - 1) = multiplicity 2 (q - 1) := by
  have ho : Odd q := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  have nx : ¬2 ∣ ∑ i ∈ Finset.range (2*n+1), q ^ i := by
    rw [← even_iff_two_dvd, Finset.even_sum_iff_even_card_odd]
    simp only [ho.pow, Finset.filter_true, Finset.card_range, even_iff_two_dvd]
    exact Nat.not_two_dvd_bit1 n
  rw [← geom_sum_mul_of_one_le hq.le,
    Nat.multiplicity_mul (show (∑ i ∈ Finset.range (2*n+1), q ^ i) ≠ 0 from
      fun e => nx (by rw [e]; exact dvd_zero _)) (show q-1 ≠ 0 by omega),
    multiplicity_eq_zero_of_not_dvd nx,zero_add]

theorem linearOrder_step {q : ℕ} (hq : 1 < q) (h : ¬2 ∣ q) (n : ℕ) :
    multiplicity 2 (linearOrder q (n+1)) =
      multiplicity 2 (q ^ (n+1) - 1) + multiplicity 2 (linearOrder q n) := by
  have hn := Nat.one_lt_pow (Nat.succ_ne_zero n) hq
  have hp : q ^ n ≠ 0 := by positivity
  have hd := (linearOrder_pos hq n).ne'
  rw [linearOrder_succ, Nat.multiplicity_mul (show q^(n+1)-1 ≠ 0 from (Nat.sub_pos_of_lt hn).ne') (mul_ne_zero hp hd),
    Nat.multiplicity_mul hp hd, Nat.multiplicity_pow, multiplicity_eq_zero_of_not_dvd h,
    mul_zero,zero_add]

theorem plane_step {q : ℕ} (hq : 1 < q) (h : ¬2 ∣ q) (n : ℕ) :
    multiplicity 2 (linearOrder q (2*(n+1))) =
      multiplicity 2 (q+1) + 2 * multiplicity 2 (q-1) +
      multiplicity 2 (n+1) + multiplicity 2 (linearOrder q (2*n)) := by
  have e := Nat.multiplicity_pow_two_sub_one hq h
    (show 2*(n+1) ≠ 0 by omega) (even_two_mul _)
  rw [Nat.multiplicity_mul (by decide : (2:ℕ) ≠ 0) (by omega : n+1 ≠ 0),
    Nat.multiplicity_self (by decide : 1 < (2:ℕ))] at e
  rw [show 2*(n+1) = 2*n+1+1 by omega] at e ⊢
  rw [linearOrder_step hq h, linearOrder_step hq h, odd_exponent hq h]
  omega

theorem plane_order {q : ℕ} (hq : 1 < q) (h : ¬2 ∣ q) (n : ℕ) :
    multiplicity 2 (linearOrder q (2*n)) =
      n * multiplicity 2 (linearOrder q 2) + multiplicity 2 n.factorial := by
  have em : multiplicity (2 : ℕ) 1 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  have ez : multiplicity 2 (linearOrder q 0) = 0 := by simp [linearOrder]
  induction n with
  | zero => simp only [Nat.mul_zero, ez,zero_mul,Nat.factorial_zero,em,add_zero]
  | succ n ih =>
    have e := plane_step hq h 0
    simp only [zero_add, mul_one, mul_zero, ez, em, add_zero] at e
    rw [plane_step hq h,ih,Nat.factorial_succ,
      Nat.multiplicity_mul (by omega : n+1 ≠ 0) (Nat.factorial_pos n).ne', add_mul, one_mul]
    omega

variable {k W V I : Type} [Field k] [AddCommGroup W] [Module k W]
  [AddCommGroup V] [Module k V]

def byBlocks (σ : Equiv.Perm I) (g : I → W ≃ₗ[k] W) : (I → W) ≃ₗ[k] (I → W) where
  toFun v j := g j (v (σ.symm j))
  invFun w i := (g (σ i)).symm (w (σ i))
  left_inv v := by ext; simp
  right_inv w := by ext; simp
  map_add' v w := by ext; simp
  map_smul' a v := by ext; simp

theorem blocks_inj [Nontrivial W] {σ τ : Equiv.Perm I} {g h : I → W ≃ₗ[k] W}
    (he : byBlocks σ g = byBlocks τ h) : σ = τ ∧ g = h := by
  classical
  have eq (v : I → W) (i : I) : g i (v (σ.symm i)) = h i (v (τ.symm i)) :=
    congrFun (congrArg (fun f : (I → W) ≃ₗ[k] (I → W) => f v) he) i
  have eg : g = h := funext fun i => LinearEquiv.ext fun x => eq (fun _ => x) i
  subst h
  refine ⟨?_,rfl⟩
  have e : σ.symm = τ.symm := by
    apply Equiv.ext
    intro i
    obtain ⟨z,hz⟩ := exists_ne (0 : W)
    by_contra hx
    have h₁ := (g i).injective (eq (fun j => if j = σ.symm i then z else 0) i)
    simp [Ne.symm hx,hz] at h₁
  exact congrArg Equiv.symm e

variable (T : Subgroup (Equiv.Perm I)) (P : Subgroup (W ≃ₗ[k] W))

def planeGroup : Subgroup ((I → W) ≃ₗ[k] (I → W)) where
  carrier := {x | ∃ σ ∈ T, ∃ g : I → W ≃ₗ[k] W, (∀ i, g i ∈ P) ∧ x = byBlocks σ g}
  one_mem' := ⟨1,T.one_mem,fun _ => 1,fun _ => P.one_mem,LinearEquiv.ext fun _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨σ,hσ,g,hg,rfl⟩ ⟨τ,hτ,h,hh,rfl⟩
    exact ⟨σ * τ,T.mul_mem hσ hτ,fun i => g i * h (σ.symm i),
      fun i => P.mul_mem (hg i) (hh _),LinearEquiv.ext fun _ => rfl⟩
  inv_mem' := by
    rintro _ ⟨σ,hσ,g,hg,rfl⟩
    exact ⟨σ⁻¹,T.inv_mem hσ,fun i => (g (σ i))⁻¹,fun _ => P.inv_mem (hg _),
      LinearEquiv.ext fun _ => rfl⟩

theorem plane_card [Nontrivial W] [Finite I] :
    Nat.card (planeGroup T P) = Nat.card T * Nat.card P ^ Nat.card I := by
  let f : T × (I → P) → planeGroup T P := fun x =>
    ⟨byBlocks x.1.val (fun i => (x.2 i).val), x.1.val, x.1.property,
      fun i => (x.2 i).val, fun i => (x.2 i).property,rfl⟩
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨h₀,h₁⟩ := blocks_inj (congrArg Subtype.val h :
      byBlocks a.1.val (fun i => (a.2 i).val) = byBlocks b.1.val (fun i => (b.2 i).val))
    exact Prod.ext (Subtype.ext h₀) (funext fun i => Subtype.ext (congrFun h₁ i))
  have hs : Function.Surjective f := by
    rintro ⟨_,σ,hσ,g,hg,rfl⟩
    exact ⟨(⟨σ,hσ⟩,fun i => ⟨g i,hg i⟩),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_prod,Nat.card_fun]

def coordinateChange (e : V ≃ₗ[k] W) : (V ≃ₗ[k] V) ≃* (W ≃ₗ[k] W) where
  toFun f := (e.symm.trans f).trans e
  invFun h := (e.trans h).trans e.symm
  left_inv f := LinearEquiv.ext fun v => by simp
  right_inv h := LinearEquiv.ext fun w => by simp
  map_mul' f g := LinearEquiv.ext fun w => by simp

theorem linear_card (k V : Type) [Field k] [Fintype k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {n : ℕ} (hd : Module.finrank k V = n) :
    Nat.card (V ≃ₗ[k] V) = linearOrder (Fintype.card k) n := by
  let e : V ≃ₗ[k] (Fin n → k) := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd,Module.finrank_pi,Fintype.card_fin])
  rw [Nat.card_congr (coordinateChange e).toEquiv, ← Nat.card_congr
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k)).toEquiv,
    ← Nat.card_congr Matrix.GeneralLinearGroup.toLin.toEquiv]
  exact Matrix.card_GL_field n

theorem sylow_val [Finite G] (R : Sylow 2 G) :
    multiplicity 2 (Nat.card R) = multiplicity 2 (Nat.card G) := by
  rw [← R.toSubgroup.index_mul_card,
    Nat.multiplicity_mul R.toSubgroup.index_pos.ne' Nat.card_pos.ne',
    multiplicity_eq_zero_of_not_dvd R.not_dvd_index,zero_add]

theorem odd_index [Finite G] (H : Subgroup G)
    (he : multiplicity 2 (Nat.card H) = multiplicity 2 (Nat.card G)) :
    ¬2 ∣ H.index := by
  rw [← H.index_mul_card, Nat.multiplicity_mul H.index_pos.ne' Nat.card_pos.ne'] at he
  have hn := Nat.multiplicity_eq_zero_iff.mp (show multiplicity 2 H.index = 0 by omega)
  exact (hn.resolve_left (by decide)).resolve_left H.index_pos.ne'

abbrev Plane (k : Type) := Fin 2 → k

variable [Fintype k]

local instance finiteLinear [Finite W] : Finite (W ≃ₗ[k] W) :=
  Finite.of_injective _ LinearEquiv.coe_injective

theorem plane_index {n : ℕ} (h : ¬2 ∣ Fintype.card k)
    (Y : Sylow 2 (Equiv.Perm (Fin n))) (R : Sylow 2 (Plane k ≃ₗ[k] Plane k)) :
    ¬2 ∣ (planeGroup Y.toSubgroup R.toSubgroup).index := by
  have e : Module.finrank k (Plane k) = 2 := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have f : Module.finrank k (Fin n → Plane k) = 2*n := by
    rw [Module.finrank_pi_fintype]
    simp [e,mul_comm]
  apply odd_index
  rw [plane_card, Nat.card_fin, Nat.multiplicity_mul Nat.card_pos.ne'
    (pow_ne_zero _ Nat.card_pos.ne'),Nat.multiplicity_pow,sylow_val Y,sylow_val R,
    Nat.card_perm,Nat.card_fin, linear_card k (Plane k) e, linear_card k _ f,
    plane_order Fintype.one_lt_card h, add_comm]

theorem plane_min_index (h : ¬2 ∣ Fintype.card k) (R : Sylow 2 (Plane k ≃ₗ[k] Plane k)) :
    3 ≤ R.toSubgroup.index := by
  have e : Module.finrank k (Plane k) = 2 := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have hd : Fintype.card k ∣ Nat.card R * R.toSubgroup.index := by
    rw [R.toSubgroup.card_mul_index, linear_card k _ e, linearOrder_succ, pow_one]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hc : (Fintype.card k).Coprime (Nat.card R) := by
    obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp R.isPGroup
    rw [ha]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.pow_right a
  have hq := Fintype.one_lt_card (α := k)
  exact le_trans (by omega) (Nat.le_of_dvd R.toSubgroup.index_pos (hc.dvd_of_dvd_mul_left hd))

theorem three_cosets [Finite G] (H : Subgroup G) (hi : 3 ≤ H.index) :
    ∃ b : Fin 3 → G, ∀ (c d : Fin 3) (u : G), u ∈ H → u * b c = b d → d = c := by
  let := Fintype.ofFinite (G ⧸ H)
  rw [index_eq_card, Nat.card_eq_fintype_card] at hi
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := G ⧸ H) (by
    rwa [Fintype.card_fin])
  choose a ha using fun c => QuotientGroup.mk_surjective (e c)
  refine ⟨fun c => (a c)⁻¹,fun c d u hu he => ?_⟩
  apply e.injective
  change u * (a c)⁻¹ = (a d)⁻¹ at he
  rw [← ha, ← ha, QuotientGroup.eq, ← he, mul_assoc, inv_mul_cancel,mul_one]
  exact hu

theorem plane_pair [Finite I] (h : ¬2 ∣ Fintype.card k)
    (Y : Sylow 2 (Equiv.Perm I)) (R : Sylow 2 (Plane k ≃ₗ[k] Plane k)) :
    ∃ x y : I → Plane k, ∀ u ∈ planeGroup Y.toSubgroup R.toSubgroup,
      u x = x → u y = y → u = 1 := by
  obtain ⟨b,hb⟩ := three_cosets R.toSubgroup (plane_min_index h R)
  obtain ⟨c,hc⟩ := ternary_color (X := I) Y.isPGroup
  let v := fun (l : Fin 2) i => b (c i) (Pi.basisFun k (Fin 2) l)
  refine ⟨v 0,v 1,?_⟩
  rintro _ ⟨σ,hσ,g,hg,rfl⟩ hx hy
  have he (i : I) : g i * b (c (σ.symm i)) = b (c i) := by
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun k (Fin 2)).ext
    intro l
    fin_cases l
    · exact congrFun hx i
    exact congrFun hy i
  have es : σ = 1 := by
    apply Equiv.Perm.ext
    apply hc ⟨σ,hσ⟩
    intro j
    exact (hb _ _ _ (hg (σ j)) (he (σ j))).trans
      (congrArg c (σ.symm_apply_apply j))
  subst σ
  apply LinearEquiv.ext
  intro x
  funext i
  have eg : g i = 1 := mul_right_cancel ((he i).trans (one_mul _).symm)
  change g i (x i) = x i
  rw [eg]
  rfl

theorem conjugate_in [Finite G] {L : Type} [Group L] [Finite L]
    (hG : IsPGroup 2 G) (ρ : G →* L) (H : Subgroup L) (hi : ¬2 ∣ H.index) :
    ∃ t : L, ∀ g : G, t⁻¹ * (ρ g * t) ∈ H := by
  let := MulAction.compHom (L ⧸ H) ρ
  rw [index_eq_card] at hi
  obtain ⟨a,ha⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card (L ⧸ H) hi
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨t,fun g => QuotientGroup.eq.mp (ha g).symm⟩

variable [Finite G]

theorem pair_on_planes {n : ℕ} (h : ¬2 ∣ Fintype.card k) (hG : IsPGroup 2 G)
    (ρ : G →* (Fin n → Plane k) ≃ₗ[k] (Fin n → Plane k)) :
    ∃ x y, ∀ g, ρ g x = x → ρ g y = y → ρ g = 1 := by
  obtain ⟨Y⟩ := (inferInstance : Nonempty (Sylow 2 (Equiv.Perm (Fin n))))
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 2 (Plane k ≃ₗ[k] Plane k)))
  obtain ⟨x,y,hp⟩ := plane_pair h Y R
  obtain ⟨t,ht⟩ := conjugate_in hG ρ _ (plane_index h Y R)
  refine ⟨t x,t y,fun g hx hy => ?_⟩
  have e (v) (hv : ρ g (t v) = t v) : (t⁻¹ * (ρ g * t)) v = v := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hv]
    exact t.symm_apply_apply v
  have he := hp _ (ht g) (e x hx) (e y hy)
  exact mul_right_cancel ((inv_mul_eq_one.mp he).symm.trans (one_mul _).symm)

theorem even_pair [Module.Finite k V] {n : ℕ} (hd : Module.finrank k V = 2*n)
    (h : ¬2 ∣ Fintype.card k) (hG : IsPGroup 2 G) (ρ : G →* V ≃ₗ[k] V) :
    ∃ x y, ∀ g, ρ g x = x → ρ g y = y → ρ g = 1 := by
  let e : V ≃ₗ[k] (Fin n → Plane k) := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd,Module.finrank_pi_fintype]
    simp [Plane,mul_comm])
  let r := (coordinateChange e).toMonoidHom.comp ρ
  obtain ⟨x,y,hp⟩ := pair_on_planes h hG r
  refine ⟨e.symm x,e.symm y,fun g hx hy => ?_⟩
  have he (v) (hv : ρ g (e.symm v) = e.symm v) : r g v = v := by
    change e (ρ g (e.symm v)) = v
    rw [hv,e.apply_symm_apply]
  apply (coordinateChange e).injective
  rw [map_one]
  exact hp g (he x hx) (he y hy)

def extendByLine (ρ : G →* V ≃ₗ[k] V) : G →* (V × k) ≃ₗ[k] (V × k) where
  toFun g := (ρ g).prodCongr (LinearEquiv.refl k k)
  map_one' := by rw [map_one]; exact LinearEquiv.ext fun _ => rfl
  map_mul' g h := by rw [map_mul]; exact LinearEquiv.ext fun _ => rfl

theorem linear_pair [Module.Finite k V] (h : ¬2 ∣ Fintype.card k)
    (hG : IsPGroup 2 G) (ρ : G →* V ≃ₗ[k] V) :
    ∃ x y, ∀ g, ρ g x = x → ρ g y = y → ρ g = 1 := by
  by_cases he : 2 ∣ Module.finrank k V
  · obtain ⟨n,hn⟩ := he
    exact even_pair hn h hG ρ
  have hd : 2 ∣ Module.finrank k (V × k) := by
    rw [Module.finrank_prod,Module.finrank_self]
    omega
  obtain ⟨n,hn⟩ := hd
  obtain ⟨x,y,hp⟩ := even_pair hn h hG (extendByLine ρ)
  refine ⟨x.1,y.1,fun g hx hy => ?_⟩
  have hg := hp g (Prod.ext hx rfl) (Prod.ext hy rfl)
  exact LinearEquiv.ext fun z =>
    congrArg Prod.fst (congrArg (fun f : (V × k) ≃ₗ[k] (V × k) => f (z,0)) hg)

/-- A two-vector base for the image on a nonzero finite-dimensional
space, including odd dimension, small fields and nonfaithful actions. -/
theorem nonzero_pair [Module.Finite k V] [Nontrivial V] (h : ¬2 ∣ Fintype.card k)
    (hG : IsPGroup 2 G) (ρ : G →* V ≃ₗ[k] V) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ ∀ g, ρ g x = x → ρ g y = y → ρ g = 1 := by
  obtain ⟨x,y,hp⟩ := linear_pair h hG ρ
  have replace (v : V) : ∃ w : V, w ≠ 0 ∧ ∀ g, ρ g w = w → ρ g v = v := by
    by_cases hv : v = 0
    · obtain ⟨w,hw⟩ := exists_ne (0 : V)
      exact ⟨w,hw,fun _ _ => by rw [hv,map_zero]⟩
    exact ⟨v,hv,fun _ => id⟩
  obtain ⟨u,hu,hx⟩ := replace x
  obtain ⟨w,hw,hy⟩ := replace y
  exact ⟨u,w,hu,hw,fun g h₁ h₂ => hp g (hx g h₁) (hy g h₂)⟩

end Planes

section Weights

/- ### Encoding the positions seen by one odd layer

The supports are indexed by D, the nontrivial weights by A and the
positions in their union by I. The names of the three nontrivial
characters at a position are the three elements of Fin 3. -/

variable {I D A V : Type} [MulAction G I] [MulAction G A]

structure Supports (G I D A : Type) [Group G] [MulAction G I] [MulAction G A] where
  block : A → D
  sites : D → Set I
  name : A → I → Fin 3
  ne : ∀ d, (sites d).Nonempty
  cover : ∀ i, ∃ d, i ∈ sites d
  allNames : ∀ d (f : I → Fin 3), ∃ a, block a = d ∧ ∀ i ∈ sites d, name a i = f i
  permute : ∀ (g : G) a i, i ∈ sites (block a) →
    g • i ∈ sites (block (g • a)) ∧ name (g • a) (g • i) = name a i
  kernel : ∀ g : G, (∀ i : I, g • i = i) → ∀ a : A, g • a = a

variable (S : Supports G I D A)

def blank (f : I → Fin 3) (a : A) : Prop :=
  ∀ i ∈ S.sites (S.block a), S.name a i = f i

/-- The one vanishing component per support recovers the coloring. -/
theorem blank_detect (f : I → Fin 3) (g : G)
    (h : ∀ a, blank S f a → blank S f (g • a)) :
    ∀ i, f (g • i) = f i := by
  intro i
  obtain ⟨d,hi⟩ := S.cover i
  obtain ⟨a,ha,hf⟩ := S.allNames d f
  subst d
  obtain ⟨hm,he⟩ := S.permute g a i hi
  exact (h a hf (g • i) hm).symm.trans (he.trans (hf i hi))

/-- Two other components in the same support can hold a base. -/
theorem two_other (f : I → Fin 3) (d : D) :
    ∃ a b, S.block a = d ∧ S.block b = d ∧ a ≠ b ∧
      ¬ blank S f a ∧ ¬ blank S f b := by
  have sep : ∀ x : Fin 3, x + 1 ≠ x + 2 ∧ x + 1 ≠ x ∧ x + 2 ≠ x := by decide
  obtain ⟨i,hi⟩ := S.ne d
  obtain ⟨a,ha,ha'⟩ := S.allNames d (fun i => f i + 1)
  obtain ⟨b,hb,hb'⟩ := S.allNames d (fun i => f i + 2)
  obtain ⟨hne,h1,h2⟩ := sep (f i)
  refine ⟨a,b,ha,hb,?_,?_,?_⟩
  · rintro rfl
    exact hne ((ha' i hi).symm.trans (hb' i hi))
  · exact fun h => h1 ((ha' i hi).symm.trans (h i (by rwa [ha])))
  exact fun h => h2 ((hb' i hi).symm.trans (h i (by rwa [hb])))

variable [AddCommGroup V] [DistribMulAction G V]

/-- Equivariant projections on the nontrivial weight summands. They
need not sum to the identity, as the trivial summand may be present. -/
structure Projections (G A V : Type) [Group G] [MulAction G A]
    [AddCommGroup V] [DistribMulAction G V] where
  cut : A → V →+ V
  twice : ∀ a v, cut a (cut a v) = cut a v
  separate : ∀ a b v, a ≠ b → cut b v = v → cut a v = 0
  transport : ∀ (g : G) a v, cut (g • a) (g • v) = g • (cut a v)

variable (P : Projections G A V)

/-- The two vectors can be chosen in the indicated summand.
The group being tested is the kernel on the positions. -/
def PairBases (G : Type) [Group G] (I : Type) [MulAction G I]
    [MulAction G A] [DistribMulAction G V] (P : Projections G A V) : Prop :=
  ∀ a, ∃ x y, P.cut a x = x ∧ P.cut a y = y ∧ x ≠ 0 ∧ y ≠ 0 ∧
    ∀ g : G, (∀ i : I, g • i = i) → g • x = x → g • y = y →
      ∀ z, P.cut a z = z → g • z = z

/-- The changes of characters lift to maps commuting with the kernel. -/
def Intertwiners : Prop :=
  ∀ a b, S.block a = S.block b → ∃ φ : V ≃+ V,
    (∀ z, P.cut a z = z → P.cut b (φ z) = φ z) ∧
    ∀ g : G, (∀ i : I, g • i = i) → ∀ z, g • φ z = φ (g • z)

theorem fix_components (ht : Intertwiners S P) (g : G) (hk : ∀ i : I, g • i = i)
    (a b : A) (he : S.block a = S.block b)
    (ha : ∀ z, P.cut a z = z → g • z = z) :
    ∀ z, P.cut b z = z → g • z = z := by
  obtain ⟨φ,hφ,hg⟩ := ht b a he.symm
  intro z hz
  apply φ.injective
  rw [← hg g hk, ha (φ z) (hφ z hz)]

/-- Fill the nonzero components using a pair on one weight per support.
The assertion about the stabilizer is for the entire summands, including
their omitted components. -/
theorem encode_pairs (ht : Intertwiners S P) (hb : PairBases G I P)
    (f : I → Fin 3) :
    ∃ u : A → V, (∀ a, P.cut a (u a) = u a) ∧
      (∀ a, u a = 0 ↔ blank S f a) ∧
      ∀ g : G, (∀ i : I, g • i = i) → (∀ a, g • u a = u a) →
        ∀ a z, P.cut a z = z → g • z = z := by
  classical
  choose a b ha hb' hne hfa hfb using two_other S f
  choose x y hx hy hnx hny hpair using hb
  choose φ hφ hc using fun d => ht (a d) (b d) ((ha d).trans (hb' d).symm)
  let u : A → V := fun j => if blank S f j then 0
    else if j = b (S.block j) then φ (S.block j) (y (a (S.block j))) else x j
  have ha' (d : D) : u (a d) = x (a d) := by
    simp only [u, ite_eq_right (hfa d), ha, ite_eq_right (hne d)]
  have hbb (d : D) : u (b d) = φ d (y (a d)) := by
    simp only [u, ite_eq_right (hfb d), hb', ite_true]
  refine ⟨u,?_,?_,?_⟩
  · intro j
    by_cases he : j = b (S.block j)
    · rw [he,hbb]
      exact hφ _ _ (hy _)
    by_cases h : blank S f j
    · rw [show u j = 0 by simp [u,h],map_zero]
    rw [show u j = x j by simp [u,h,he], hx]
  · intro j
    by_cases he : j = b (S.block j)
    · rw [he,hbb]
      exact iff_of_false ((map_ne_zero_iff _ (φ _).injective).mpr (hny _)) (hfb _)
    by_cases h : blank S f j
    · simp [u,h]
    simp [u,he,h,hnx]
  intro g hk hu j
  let d := S.block j
  apply fix_components S P ht g hk (a d) j (ha d)
  apply hpair (a d) g hk
  · rw [← ha', hu]
  apply (φ d).injective
  rw [← hc d g hk, ← hbb, hu]

variable [Fintype A]

/-- Extract one summand of an array of components. -/
theorem cut_sum (z : A → V) (hz : ∀ a, P.cut a (z a) = z a) (i : A) :
    P.cut i (∑ a, z a) = z i := by
  classical
  rw [map_sum,Finset.sum_eq_single i]
  · exact hz i
  · intro j _ hj
    exact P.separate _ _ _ (Ne.symm hj) (hz j)
  intro h
  exact (h (Finset.mem_univ i)).elim

/-- Change the vector on precisely the nontrivial weight summands. -/
theorem reassemble (v : V) (u : A → V) (hu : ∀ a, P.cut a (u a) = u a) :
    ∃ w : V, (∀ a, P.cut a w = u a) ∧
      ∀ g : G, g • w = w → (∀ a z, P.cut a z = z → g • z = z) → g • v = v := by
  let d := ∑ a, (u a - P.cut a v)
  have he (a : A) : P.cut a (u a - P.cut a v) = u a - P.cut a v := by
    rw [map_sub,hu,P.twice]
  refine ⟨v + d,?_,?_⟩
  · intro a
    rw [map_add,show P.cut a d = u a - P.cut a v from cut_sum P _ he a]
    abel
  intro g hg hk
  have hd : g • d = d := by
    unfold d
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => hk a _ (he a)
  rw [smul_add,hd] at hg
  exact add_right_cancel hg

/-- The vector selection in section 98.2. If a 2-group permutes the
positions without changing the three character names, the new vector
forces every position fixed. Its stabilizer fixes the old vector and
acts trivially on every nontrivial weight space. -/
theorem change_vector [Finite G] (hG : IsPGroup 2 G)
    (ht : Intertwiners S P) (hb : PairBases G I P) (v : V) :
    ∃ w : V, ∀ g : G, g • w = w →
      (∀ i : I, g • i = i) ∧ g • v = v ∧
        ∀ a z, P.cut a z = z → g • z = z := by
  obtain ⟨f,hf⟩ := ternary_color (X := I) hG
  obtain ⟨u,hu,hn,hfix⟩ := encode_pairs S P ht hb f
  obtain ⟨w,hw,hv⟩ := reassemble P v u hu
  refine ⟨w,fun g hg => ?_⟩
  have he (a : A) : u (g • a) = g • u a := by
    rw [← hw,← hw,← P.transport,hg]
  have hk : ∀ i : I, g • i = i := by
    apply hf g
    apply blank_detect S f g
    intro a ha
    rw [← hn,he,(hn a).mpr ha,smul_zero]
  have hpt (a : A) : g • u a = u a := by rw [← he,S.kernel g hk]
  have h := hfix g hk hpt
  exact ⟨hk,hv g hg h,h⟩

section PairAction

variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) V]

/-- The summand cut out by an idempotent. -/
def summand (a : A) : Submodule (ZMod r) V where
  carrier := {z | P.cut a z = z}
  zero_mem' := map_zero _
  add_mem' := by
    intro x y hx hy
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro c x hx
    exact ((AddMonoidHom.toZModLinearMap r (P.cut a)).map_smul c x).trans
      (congrArg (c • ·) hx)

def onSubspace (H : Subgroup G) (U : Submodule (ZMod r) V)
    (hs : ∀ g : H, ∀ v ∈ U, g.val • v ∈ U) : H →* U ≃ₗ[ZMod r] U where
  toFun g :=
    { toFun v := ⟨g.val • v.val,hs g _ v.property⟩
      invFun v := ⟨g.val⁻¹ • v.val,hs g⁻¹ _ v.property⟩
      left_inv _ := Subtype.ext (inv_smul_smul _ _)
      right_inv _ := Subtype.ext (smul_inv_smul _ _)
      map_add' _ _ := Subtype.ext (smul_add _ _ _)
      map_smul' c v := Subtype.ext
        ((AddMonoidHom.toZModLinearMap r
          (DistribMulAction.toAddEquiv V g.val).toAddMonoidHom).map_smul c v.val) }
  map_one' := LinearEquiv.ext fun _ => Subtype.ext (one_smul _ _)
  map_mul' a b := LinearEquiv.ext fun v => Subtype.ext (mul_smul a.val b.val v.val)

omit [Fintype A] in
include S in
theorem pair_bases [Finite G] [Finite V] (hr : ¬2 ∣ r) (hG : IsPGroup 2 G)
    (hne : ∀ a, ∃ v ≠ (0 : V), P.cut a v = v) :
    PairBases G I P := by
  intro a
  let H := (MulAction.toPermHom G I).ker
  let U := summand P r a
  have hs (g : H) : ∀ v ∈ U, g.val • v ∈ U := by
    have hk : ∀ i : I, g.val • i = i := fun i =>
      DFunLike.congr_fun (MonoidHom.mem_ker.mp g.property) i
    intro v hv
    change P.cut a _ = _
    change P.cut a v = v at hv
    have he := P.transport g.val a v
    rwa [S.kernel g.val hk, hv] at he
  obtain ⟨v,hv,he⟩ := hne a
  have hu : Nontrivial U := ⟨⟨⟨v,he⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
  have hm : Module.Finite (ZMod r) U := Module.Finite.of_finite
  let ρ := onSubspace r H U hs
  obtain ⟨x,y,hx,hy,hp⟩ := nonzero_pair (by rwa [ZMod.card]) (hG.to_subgroup H) ρ
  refine ⟨x.val,y.val,x.property,y.property,fun e => hx (Subtype.ext e),
    fun e => hy (Subtype.ext e),fun g hk h₁ h₂ z hz => ?_⟩
  let t : H := ⟨g, MonoidHom.mem_ker.mpr (Equiv.Perm.ext hk)⟩
  have ht := hp t (Subtype.ext h₁) (Subtype.ext h₂)
  exact congrArg Subtype.val (DFunLike.congr_fun ht (⟨z,hz⟩ : U))

/-- Vector selection with no assumption on base sizes. -/
theorem odd_layer [Finite G] [Finite V] (hr : ¬2 ∣ r) (hG : IsPGroup 2 G)
    (hne : ∀ a, ∃ v ≠ (0 : V), P.cut a v = v) (ht : Intertwiners S P) (v : V) :
    ∃ w : V, ∀ g : G, g • w = w →
      (∀ i : I, g • i = i) ∧ g • v = v ∧
        ∀ a z, P.cut a z = z → g • z = z :=
  change_vector S P hG ht (pair_bases S P r hr hG hne) v

end PairAction

end Weights

section Characters

/- ### The projectors used by the odd layer

All vector spaces here are over the prime field. The additive maps
induced by the affine transports are therefore automatically linear. -/

variable {r : ℕ} [Fact r.Prime] {U : Type} [CommGroup U] [Fintype U]
  {V : Type} [AddCommGroup V] [Module (ZMod r) V] [DistribMulAction U V]

def Eigen (χ : U →* ZMod r) (v : V) : Prop := ∀ u, u • v = χ u • v

theorem add_linear (φ : V ≃+ V) (c : ZMod r) (v : V) : φ (c • v) = c • φ v :=
  (AddMonoidHom.toZModLinearMap r φ.toAddMonoidHom).map_smul c v

theorem action_linear {L : Type} [Group L] [DistribMulAction L V]
    (l : L) (c : ZMod r) (v : V) : l • (c • v) = c • (l • v) :=
  add_linear (DistribMulAction.toAddEquiv V l) c v

noncomputable def project (χ : U →* ZMod r) : V →+ V where
  toFun v := (Fintype.card U : ZMod r)⁻¹ • ∑ u : U, χ u⁻¹ • (u • v)
  map_zero' := by simp
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]

theorem project_eq (χ : U →* ZMod r) (v : V) :
    project χ v = (Fintype.card U : ZMod r)⁻¹ • ∑ u : U, χ u⁻¹ • (u • v) := rfl

theorem project_eigen (χ : U →* ZMod r) (v : V) : Eigen χ (project χ v) := by
  intro u
  rw [project_eq, action_linear,smul_comm (χ u)]
  apply congrArg (_ • ·)
  rw [Finset.smul_sum,Finset.smul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft u) (fun t => χ u • χ t⁻¹ • (t • v)))
  apply Finset.sum_congr rfl
  intro t _
  change u • (χ t⁻¹ • (t • v)) = χ u • χ (u*t)⁻¹ • ((u*t) • v)
  rw [action_linear, ← mul_smul _ t, ← mul_smul, ← map_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel, one_mul]

theorem eigen_project (hn : (Fintype.card U : ZMod r) ≠ 0)
    (χ : U →* ZMod r) (v : V) (hv : Eigen χ v) : project χ v = v := by
  rw [project_eq]
  have h (u : U) : χ u⁻¹ • (u • v) = v := by
    rw [hv, ← mul_smul, ← map_mul, inv_mul_cancel,map_one,one_smul]
  simp only [h,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul (ZMod r), ← mul_smul,inv_mul_cancel₀ hn,one_smul]

theorem project_transport (φ : V ≃+ V) (θ : U ≃* U) (χ ψ : U →* ZMod r)
    (ht : ∀ u, ψ (θ u) = χ u) (he : ∀ u v, θ u • φ v = φ (u • v)) (v : V) :
    project ψ (φ v) = φ (project χ v) := by
  rw [project_eq,project_eq,add_linear,map_sum]
  apply congrArg (_ • ·)
  rw [← θ.toEquiv.sum_comp (fun u => ψ u⁻¹ • (u • φ v))]
  apply Finset.sum_congr rfl
  intro u _
  change ψ (θ u)⁻¹ • (θ u • φ v) = φ (χ u⁻¹ • (u • v))
  rw [← map_inv, ht, he, add_linear]

theorem project_separate {χ ψ : U →* ZMod r} (h : χ ≠ ψ) (v : V)
    (hv : Eigen ψ v) : project χ v = 0 := by
  by_contra hn
  apply h
  ext u
  apply smul_left_injective (ZMod r) hn
  have comm (x : U) (z : V) : x • (u • z) = u • (x • z) := by
    rw [← mul_smul,mul_comm,mul_smul]
  have e : project χ (u • v) = u • project χ v :=
    project_transport (DistribMulAction.toAddEquiv V u) (MulEquiv.refl U)
      χ χ (fun _ => rfl) comm v
  change χ u • project χ v = ψ u • project χ v
  rw [← project_eigen χ v u, ← e, hv]
  exact (AddMonoidHom.toZModLinearMap r (project χ)).map_smul (ψ u) v

variable {I D A : Type} [MulAction G I] [MulAction G A] [DistribMulAction G V]

/-- Compatibility of a character family with the action on its labels. -/
def Conjugates (G : Type) [Group G] [MulAction G A] (V : Type) [AddCommGroup V]
    [DistribMulAction U V] [DistribMulAction G V] (χ : A → U →* ZMod r) : Prop :=
  ∀ (g : G), ∃ θ : U ≃* U, (∀ a u, χ (g • a) (θ u) = χ a u) ∧
    ∀ u (v : V), θ u • (g • v) = g • (u • v)

noncomputable def weightProjections (χ : A → U →* ZMod r)
    (hi : Function.Injective χ) (hn : (Fintype.card U : ZMod r) ≠ 0)
    (hc : Conjugates G V χ) : Projections G A V where
  cut a := project (χ a)
  twice a v := eigen_project hn _ _ (project_eigen _ _)
  separate := by
    intro a b v hab hv
    apply project_separate (hi.ne hab)
    exact hv ▸ project_eigen (χ b) v
  transport := by
    intro g a v
    obtain ⟨θ,ht,he⟩ := hc g
    exact project_transport (DistribMulAction.toAddEquiv V g) θ _ _ (ht a) he v

theorem two_card (hU : IsPGroup 2 U) (hr : ¬2 ∣ r) :
    (Fintype.card U : ZMod r) ≠ 0 := by
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp hU
  rw [Nat.card_eq_fintype_card] at hm
  rw [hm,Ne,ZMod.natCast_eq_zero_iff]
  exact ((Fact.out : r.Prime).coprime_iff_not_dvd).mp
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hr).symm.pow_right m)

variable (S : Supports G I D A)

/-- The character changes supplied by normalizing lifts. Only the
linear parts of the lifts are used here. -/
def CharacterMoves (V : Type) [AddCommGroup V] [DistribMulAction U V]
    [DistribMulAction G V] (χ : A → U →* ZMod r) : Prop :=
  ∀ a b, S.block a = S.block b → ∃ (φ : V ≃+ V) (θ : U ≃* U),
    (∀ u, χ b (θ u) = χ a u) ∧ (∀ u (v : V), θ u • φ v = φ (u • v)) ∧
    ∀ g : G, (∀ i : I, g • i = i) → ∀ v, g • φ v = φ (g • v)

theorem moves_intertwine (χ : A → U →* ZMod r)
    (hi : Function.Injective χ) (hn : (Fintype.card U : ZMod r) ≠ 0)
    (hc : Conjugates G V χ) (ht : CharacterMoves S V χ) :
    Intertwiners S (weightProjections χ hi hn hc) := by
  intro a b h
  obtain ⟨φ,θ,h₁,h₂,h₃⟩ := ht a b h
  refine ⟨φ,fun v hv => ?_,h₃⟩
  exact (project_transport φ θ _ _ h₁ h₂ v).trans (congrArg φ hv)

/-- The selection on one odd layer using actual eigenspaces.
There is no hypothesis on the sum of their dimensions. -/
theorem select_characters [Finite G] [Finite V] [Fintype A] (hG : IsPGroup 2 G)
    (hU : IsPGroup 2 U) (hr : ¬2 ∣ r) (χ : A → U →* ZMod r)
    (hi : Function.Injective χ) (hc : Conjugates G V χ) (ht : CharacterMoves S V χ)
    (hne : ∀ a, ∃ v ≠ (0 : V), Eigen (χ a) v) (v : V) :
    ∃ w : V, ∀ g : G, g • w = w →
      (∀ i : I, g • i = i) ∧ g • v = v ∧
        ∀ a (z : V), Eigen (χ a) z → g • z = z := by
  have hn := two_card hU hr
  let P := weightProjections χ hi hn hc
  have he : ∀ a, ∃ v ≠ (0 : V), P.cut a v = v := by
    intro a
    obtain ⟨x,hx,he⟩ := hne a
    exact ⟨x,hx,eigen_project hn _ _ he⟩
  obtain ⟨w,hw⟩ := odd_layer S P r hr hG he (moves_intertwine S χ hi hn hc ht) v
  refine ⟨w,fun g hg => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hw g hg
  exact ⟨h₁,h₂,fun a z hz => h₃ a z (eigen_project hn _ _ hz)⟩

omit [Fintype U] in
theorem character_of_sign (v : V) (hv : v ≠ 0) (h : ∀ u : U, u • v = v ∨ u • v = -v) :
    ∃ χ : U →* ZMod r, Eigen χ v := by
  have hs (u : U) : ∃ c : ZMod r, u • v = c • v := by
    rcases h u with e|e
    · exact ⟨1,by rw [one_smul,e]⟩
    exact ⟨-1,by rw [neg_one_smul,e]⟩
  choose f hf using hs
  have ho : f 1 = 1 := by
    apply smul_left_injective (ZMod r) hv
    change f 1 • v = (1 : ZMod r) • v
    rw [← hf,one_smul,one_smul]
  have hm (u t) : f (u*t) = f u * f t := by
    apply smul_left_injective (ZMod r) hv
    change f (u*t) • v = (f u * f t) • v
    rw [← hf,mul_smul,hf t,action_linear,hf u,mul_comm (f u), mul_smul]
  exact ⟨⟨⟨f,ho⟩,hm⟩,hf⟩

def signsOn (s : Finset U) (v : V) : Prop :=
  ∀ u ∈ s, u • v = v ∨ u • v = -v

omit [Fintype U] in
theorem signs_refine (hU : ∀ u : U, u*u = 1) (s : Finset U) [DecidableEq U]
    (u : U) (v : V) (h : signsOn s v) :
    signsOn (insert u s) (v + u • v) ∧ signsOn (insert u s) (v - u • v) := by
  have hc (t : U) : t • (u • v) = u • (t • v) := by
    rw [← mul_smul,mul_comm,mul_smul]
  constructor
  · intro t ht
    rw [smul_add]
    rcases Finset.mem_insert.mp ht with rfl|ht
    · left
      rw [← mul_smul,hU,one_smul,add_comm]
    rw [hc]
    rcases h t ht with he|he
    · exact Or.inl (by rw [he])
    exact Or.inr (by rw [he,smul_neg,neg_add])
  intro t ht
  rw [smul_sub]
  rcases Finset.mem_insert.mp ht with rfl|ht
  · right
    rw [← mul_smul,hU,one_smul,neg_sub]
  rw [hc]
  rcases h t ht with he|he
  · exact Or.inl (by rw [he])
  exact Or.inr (by rw [he,smul_neg]; abel)

/-- For an elementary abelian 2-group, equality with the identity
on all nonzero simultaneous eigenvectors suffices. -/
theorem fixed_on_weights (hU : ∀ u : U, u*u = 1) (hr : ¬2 ∣ r) (φ : V →+ V)
    (hf : ∀ (χ : U →* ZMod r) (v : V), v ≠ 0 → Eigen χ v → φ v = v) :
    ∀ v, φ v = v := by
  classical
  have h2 : (2 : ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff,
        Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two]
    exact fun he => hr (by rw [he])
  have full (s : Finset U) (h : ∀ v, signsOn s v → φ v = v) : ∀ v, φ v = v := by
    induction s using Finset.induction_on with
    | empty => exact fun v => h v (by simp [signsOn])
    | @insert u s _ ih =>
      apply ih
      intro v hv
      obtain ⟨hp,hm⟩ := signs_refine hU s u v hv
      apply smul_right_injective V h2
      change (2 : ZMod r) • φ v = (2 : ZMod r) • v
      have he : (v + u • v) + (v - u • v) = v + v := by abel
      rw [two_smul,two_smul,← map_add,← he,map_add,h _ hp,h _ hm]
  apply full Finset.univ
  intro v hv
  by_cases hz : v = 0
  · rw [hz,map_zero]
  obtain ⟨χ,hχ⟩ := character_of_sign (r := r) v hz (fun u => hv u (Finset.mem_univ u))
  exact hf χ v hz hχ

theorem unused_trivial (hU : ∀ u : U, u*u = 1) (hr : ¬2 ∣ r) (u : U)
    (h : ∀ (χ : U →* ZMod r), (∃ v ≠ (0 : V), Eigen χ v) → χ u = 1) :
    ∀ v : V, u • v = v := by
  apply fixed_on_weights hU hr (DistribMulAction.toAddEquiv V u).toAddMonoidHom
  intro χ v hv he
  change u • v = v
  rw [he, h χ ⟨v,hv,he⟩,one_smul]

end Characters

section Diagonal

/- ### Twisted diagonals in powers of the alternating group

The same three labels work for every block of size at least two,
with arbitrary bits specifying the outer twists. -/

theorem nonconstant_color [Finite G] [Nontrivial X] (hG : IsPGroup 2 G) :
    ∃ f : X → Fin 3, (∃ i j, f i ≠ f j) ∧
      ∀ g : G, (∀ i, f (g • i) = f i) → ∀ i : X, g • i = i := by
  classical
  obtain ⟨c,hc⟩ := ternary_color (X := X) hG
  by_cases hn : ∃ i j, c i ≠ c j
  · exact ⟨c,hn,hc⟩
  push Not at hn
  obtain ⟨x,y,h⟩ := exists_pair_ne X
  exact ⟨fun i => if i = x then 0 else 1,
    ⟨x,y,by simp [Ne.symm h]⟩,fun g _ => hc g (fun _ => hn _ _)⟩

theorem no_ternary_shift [Nonempty X] (hG : IsPGroup 2 G) (g : G) (f : X → Fin 3)
    (a b : Fin 3) (h : ∀ i, f (g • i) + b = f i + a) : a = b := by
  obtain ⟨n,hn⟩ := hG g
  induction n generalizing g a b with
  | zero =>
    rw [pow_zero,pow_one] at hn
    subst g
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have e := h x
    rw [one_smul] at e
    exact (add_left_cancel e).symm
  | succ n ih =>
    have hn' : (g^2)^(2^n) = 1 := by rw [← pow_mul, ← pow_succ',hn]
    have e : a + a = b + b := by
      apply ih _ _ _ _ hn'
      intro i
      rw [pow_two,mul_smul,← add_assoc,h,add_right_comm,h,add_assoc]
    exact (by decide : ∀ u v : Fin 3, u + u = v + v → u = v) a b e

abbrev SymFive := Equiv.Perm (Fin 5)

def label : Fin 3 → SymFive
  | 0 => 1
  | 1 => Equiv.swap 2 3 * Equiv.swap 3 4
  | 2 => Equiv.swap 1 2 * Equiv.swap 2 3

def twisted (e : Bool) (u : SymFive) : SymFive :=
  if e then Equiv.swap 0 1 * u * Equiv.swap 0 1 else u

theorem label_even (a : Fin 3) : label a ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  fin_cases a <;> simp [label,Equiv.Perm.sign_swap']

theorem label_inj : Function.Injective label := by
  have he : ∀ a b : Fin 3, (∀ i : Fin 5, label a i = label b i) → a = b := by decide
  exact fun a b h => he a b (Equiv.Perm.ext_iff.mp h)

theorem twist_twice (e : Bool) (s : SymFive) : twisted e (twisted e s) = s := by
  cases e
  · rfl
  simp [twisted,mul_assoc]

def ratio (a x : Fin 3) (e : Bool) := twisted e ((label a)⁻¹ * label x)

set_option maxHeartbeats 1600000 in
theorem label_disjoint :
    ∀ (a b x y : Fin 3) (e d : Bool), a ≠ b →
      (∀ i : Fin 5, ratio a x e i = ratio b y d i) → a = x := by
  decide

theorem ratio_eq {a x : Fin 3} {e : Bool} {s : SymFive}
    (h : label x = label a * twisted e s) : ratio a x e = s := by
  rw [ratio,h,inv_mul_cancel_left,twist_twice]

/-- A common multiplier with arbitrary outer twists cannot move a
nonconstant tuple of labels into the same alphabet. -/
theorem no_multiplier (f u : X → Fin 3) (hn : ∃ i j, f i ≠ f j)
    (e : X → Bool) (s : SymFive)
    (hs : ∀ i, label (u i) = label (f i) * twisted (e i) s) : s = 1 := by
  obtain ⟨i,j,hij⟩ := hn
  have he := (ratio_eq (hs i)).trans (ratio_eq (hs j)).symm
  have hi := label_disjoint _ _ _ _ _ _ hij (Equiv.Perm.ext_iff.mp he)
  rw [← ratio_eq (hs i), ← hi, ratio, inv_mul_cancel]
  cases e i <;> simp [twisted]

/-- Three inequivalent free types on any diagonal block of size at
least two. This equation tests equality in the left coset space of
a twisted diagonal, after a permutation of coordinates. -/
theorem diagonal_three [Finite G] [Nontrivial X] (hG : IsPGroup 2 G) :
    ∃ w : Fin 3 → X → SymFive, (∀ a i, w a i ∈ alternatingGroup (Fin 5)) ∧
      ∀ (g : G) (a b : Fin 3) (e : X → Bool) (s : SymFive),
        (∀ i, w b (g • i) = w a i * twisted (e (g • i)) s) →
          s = 1 ∧ a = b ∧ ∀ i : X, g • i = i := by
  obtain ⟨f,⟨i,j,hij⟩,hf⟩ := nonconstant_color (X := X) hG
  refine ⟨fun a i => label (f i + a),fun _ _ => label_even _,fun g a b e s hs => ?_⟩
  have hn : ∃ i j, f i + a ≠ f j + a := ⟨i,j,fun h => hij (add_right_cancel h)⟩
  have he := no_multiplier (fun i => f i + a) (fun i => f (g • i) + b)
    hn (fun i => e (g • i)) s hs
  subst s
  have heq (i : X) : f (g • i) + b = f i + a := by
    have h : label (f (g • i) + b) = label (f i + a) * twisted (e (g • i)) 1 := hs i
    apply label_inj
    rw [h]
    cases e (g • i) <;> simp [twisted]
  have hab := no_ternary_shift hG g f a b heq
  subst b
  exact ⟨rfl,rfl,hf g (fun i => add_right_cancel (heq i))⟩

end Diagonal

section Klein

/- ### The actual characters of a product of Klein four-groups

Name a nontrivial character on one Klein four by the unique nonidentity
element in its kernel. A three-cycle adds one to the name. -/

abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
def axis : Fin 3 → Klein :=
  ![Multiplicative.ofAdd (1,0), Multiplicative.ofAdd (0,1), Multiplicative.ofAdd (1,1)]

theorem axis_cases : ∀ x : Klein, x = 1 ∨ ∃ a, x = axis a := by decide

theorem axis_distinct : ∀ a b, axis a = axis b ↔ a = b := by decide

def turnOnce : Klein ≃* Klein where
  toFun x := Multiplicative.ofAdd (x.toAdd.2,x.toAdd.1 + x.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.toAdd.1 + x.toAdd.2,x.toAdd.1)
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_mul' := by decide

def turn (c : Fin 3) : MulAut Klein := (turnOnce : MulAut Klein) ^ c.val

theorem turn_axis : ∀ a i, turn a (axis i) = axis (a+i) := by decide

variable {r : ℕ} [Fact r.Prime]

def axisName (χ : Klein →* ZMod r) : Fin 3 :=
  if χ (axis 0) = 1 then 0 else if χ (axis 1) = 1 then 1 else 2

theorem char_sign (χ : Klein →* ZMod r) (u : Klein) : χ u = 1 ∨ χ u = -1 := by
  rw [← sq_eq_one_iff,sq,← map_mul,IsKleinFour.mul_self,map_one]

theorem axis_name (χ : Klein →* ZMod r) (hn : χ ≠ 1) (a : Fin 3) :
    χ (axis a) = 1 ↔ a = axisName χ := by
  have hm : χ (axis 2) = χ (axis 0) * χ (axis 1) := by
    rw [← map_mul,show axis 0 * axis 1 = axis 2 by decide]
  by_cases h₀ : χ (axis 0) = 1
  · have h₁ : χ (axis 1) ≠ 1 := by
      intro h
      apply hn
      apply MonoidHom.ext
      intro x
      rcases axis_cases x with rfl|⟨a,rfl⟩
      · exact map_one χ
      fin_cases a
      · exact h₀
      · exact h
      exact hm.trans (by rw [h₀,h,one_mul]; rfl)
    have h₂ : χ (axis 2) ≠ 1 := by rw [hm,h₀,one_mul]; exact h₁
    fin_cases a <;> simp [axisName,h₀,h₁,h₂]
  by_cases h₁ : χ (axis 1) = 1
  · have h₂ : χ (axis 2) ≠ 1 := by rw [hm,h₁,mul_one]; exact h₀
    fin_cases a <;> simp [axisName,h₀,h₁,h₂]
  have h₂ : χ (axis 2) = 1 := by
    rw [hm,(char_sign χ _).resolve_left h₀,(char_sign χ _).resolve_left h₁,neg_mul_neg,one_mul]
  fin_cases a <;> simp [axisName,h₀,h₁,h₂]

theorem axis_name_unique {χ ψ : Klein →* ZMod r} (hc : χ ≠ 1) (hp : ψ ≠ 1)
    (hn : axisName χ = axisName ψ) : χ = ψ := by
  apply MonoidHom.ext
  intro x
  rcases axis_cases x with rfl|⟨a,rfl⟩
  · rw [map_one,map_one]
  by_cases h : a = axisName χ
  · rw [(axis_name χ hc a).mpr h,(axis_name ψ hp a).mpr (h.trans hn)]
  rw [(char_sign χ _).resolve_left (mt (axis_name χ hc a).mp h),
      (char_sign ψ _).resolve_left (mt (axis_name ψ hp a).mp
        (fun e => h (e.trans hn.symm)))]

theorem name_turn {χ ψ : Klein →* ZMod r} (hc : χ ≠ 1)
    (c : Fin 3) (he : ∀ u, ψ (turn c u) = χ u) :
    ψ ≠ 1 ∧ axisName ψ = c + axisName χ := by
  have hp : ψ ≠ 1 := by
    intro h
    apply hc
    apply MonoidHom.ext
    intro x
    rw [← he,h]
    rfl
  refine ⟨hp,((axis_name ψ hp _).mp ?_).symm⟩
  rw [← turn_axis,he]
  exact (axis_name χ hc _).mpr rfl

variable {I : Type} [Fintype I] [DecidableEq I] [MulAction G I]

abbrev KleinPower (I : Type) := I → Klein

def pin (i : I) : Klein →* KleinPower I := MonoidHom.mulSingle (fun _ : I => Klein) i

def coordinateChar (χ : KleinPower I →* ZMod r) (i : I) := χ.comp (pin i)
def locus (χ : KleinPower I →* ZMod r) := {i | coordinateChar χ i ≠ 1}

omit [Fintype I] in
theorem locus_iff (χ : KleinPower I →* ZMod r) (i : I) : i ∈ locus χ ↔ coordinateChar χ i ≠ 1 := Iff.rfl

theorem char_ext {χ ψ : KleinPower I →* ZMod r} (h : ∀ i, coordinateChar χ i = coordinateChar ψ i) :
    χ = ψ := MonoidHom.pi_ext fun i t => DFunLike.congr_fun (h i) t

theorem nonempty_locus {χ : KleinPower I →* ZMod r} (h : χ ≠ 1) : (locus χ).Nonempty := by
  by_contra hn
  refine h (char_ext fun i => show coordinateChar χ i = 1 from ?_)
  exact by_contradiction fun e => hn ⟨i,e⟩

def spin (f : I → Fin 3) : KleinPower I ≃* KleinPower I := MulEquiv.piCongrRight fun i => turn (f i)

def reindex (g : G) : KleinPower I ≃* KleinPower I where
  toFun x i := x (g⁻¹ • i)
  invFun x i := x (g • i)
  left_inv x := funext fun i => congrArg x (inv_smul_smul g i)
  right_inv x := funext fun i => congrArg x (smul_inv_smul g i)
  map_mul' _ _ := rfl

omit [Fintype I] in
theorem spin_pin (f : I → Fin 3) (i : I) (t : Klein) :
    spin f (pin i t) = pin i (turn (f i) t) := by
  funext j
  change turn (f j) (Pi.mulSingle (M := fun _ => Klein) i t j) =
    Pi.mulSingle (M := fun _ => Klein) i (turn (f i) t) j
  by_cases h : j = i
  · simp [h]
  simp [Pi.mulSingle_eq_of_ne h]

omit [Fintype I] in
theorem reindex_pin (g : G) (i : I) (t : Klein) :
    reindex g (pin i t) = pin (g • i) t := by
  funext j
  change Pi.mulSingle (M := fun _ => Klein) i t (g⁻¹ • j) =
    Pi.mulSingle (M := fun _ => Klein) (g • i) t j
  simp only [Pi.mulSingle_apply,inv_smul_eq_iff]

omit [Fintype I] in
theorem spin_locus {χ ψ : KleinPower I →* ZMod r} {f : I → Fin 3}
    (he : ∀ t, ψ (spin f t) = χ t) :
    locus ψ = locus χ ∧ ∀ i ∈ locus χ, axisName (coordinateChar ψ i) = f i + axisName (coordinateChar χ i) := by
  have eq (i : I) (u : Klein) : coordinateChar ψ i (turn (f i) u) = coordinateChar χ i u := by
    change ψ (pin i (turn (f i) u)) = χ (pin i u)
    rw [← spin_pin,he]
  refine ⟨?_,fun i hi => (name_turn hi (f i) (eq i)).2⟩
  ext i
  refine ⟨fun h => ?_,fun h => (name_turn h (f i) (eq i)).1⟩
  intro hn
  apply h
  apply MonoidHom.ext
  intro t
  obtain ⟨u,rfl⟩ := (turn (f i)).surjective t
  change coordinateChar χ i = 1 at hn
  rw [eq,hn]
  rfl

def matchTurns (χ ψ : KleinPower I →* ZMod r) (i : I) :=
  axisName (coordinateChar ψ i) - axisName (coordinateChar χ i)

theorem matching_turns (χ ψ : KleinPower I →* ZMod r) (he : locus χ = locus ψ) (u : KleinPower I) :
    ψ (spin (matchTurns χ ψ) u) = χ u := by
  let ψ' := ψ.comp (spin (matchTurns χ ψ)).toMonoidHom
  have hl := spin_locus (χ := ψ') (ψ := ψ) (f := matchTurns χ ψ) (fun _ => rfl)
  have hh : locus ψ' = locus χ := hl.1.symm.trans he.symm
  have h : ψ' = χ := by
    apply char_ext
    intro i
    by_cases hi : i ∈ locus χ
    · have hj : i ∈ locus ψ' := hh.symm ▸ hi
      apply axis_name_unique hj hi
      have ht := hl.2 i hj
      unfold matchTurns at ht
      exact add_left_cancel (ht.symm.trans (sub_add_cancel (axisName (coordinateChar ψ i))
        (axisName (coordinateChar χ i))).symm)
    have hj : i ∉ locus ψ' := by rwa [hh]
    rw [locus_iff,not_not] at hi hj
    rw [hi,hj]
  exact DFunLike.congr_fun h u

variable {V : Type} [AddCommGroup V] [Module (ZMod r) V]
    [DistribMulAction (KleinPower I) V] [DistribMulAction G V]

abbrev Seen (r : ℕ) [Fact r.Prime] (I V : Type) [AddCommGroup V] [Module (ZMod r) V]
    [DistribMulAction (KleinPower I) V] :=
  {χ : KleinPower I →* ZMod r // χ ≠ 1 ∧ ∃ v ≠ (0 : V), Eigen χ v}

def CoordinatePermutations (G I V : Type) [Group G] [MulAction G I] [AddCommGroup V]
    [DistribMulAction (KleinPower I) V] [DistribMulAction G V] : Prop :=
  ∀ (g : G) (u : KleinPower I) (v : V), reindex g u • (g • v) = g • (u • v)

def CoordinateTurns (G I V : Type) [Group G] [MulAction G I] [AddCommGroup V]
    [DistribMulAction (KleinPower I) V] [DistribMulAction G V] : Prop :=
  ∀ f : I → Fin 3, ∃ φ : V ≃+ V,
    (∀ (u : KleinPower I) (v : V), spin f u • φ v = φ (u • v)) ∧
    ∀ g : G, (∀ i : I, g • i = i) → ∀ v, g • φ v = φ (g • v)

def transportWeight (a : Seen r I V) (θ : KleinPower I ≃* KleinPower I)
    (φ : V ≃+ V) (he : ∀ (u : KleinPower I) (v : V), θ u • φ v = φ (u • v)) : Seen r I V := by
  refine ⟨a.val.comp θ.symm.toMonoidHom,?_,?_⟩
  · intro h
    apply a.property.1
    apply MonoidHom.ext
    intro t
    have e := DFunLike.congr_fun h (θ t)
    change a.val (θ.symm (θ t)) = 1 at e
    rwa [θ.symm_apply_apply] at e
  obtain ⟨v,hv,h⟩ := a.property.2
  refine ⟨φ v,(map_ne_zero_iff φ φ.injective).mpr hv,?_⟩
  intro u
  obtain ⟨u,rfl⟩ := θ.surjective u
  change θ u • φ v = a.val (θ.symm (θ u)) • φ v
  rw [θ.symm_apply_apply,he,h,add_linear]

@[instance_reducible]
def permuteWeights (hp : CoordinatePermutations G I V) : MulAction G (Seen r I V) where
  smul g a := transportWeight a (reindex g) (DistribMulAction.toAddEquiv V g) (hp g)
  one_smul a := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro u
    change a.val (fun i => u ((1 : G) • i)) = a.val u
    simp
  mul_smul g h a := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro u
    change a.val (fun i => u ((g * h) • i)) = a.val (fun i => u (g • h • i))
    simp only [mul_smul]

omit [Fintype I] in
theorem permute_site (hp : CoordinatePermutations G I V) (a : Seen r I V) (g : G) (i : I) :
    letI := permuteWeights (r := r) hp
    coordinateChar (g • a).val (g • i) = coordinateChar a.val i := by
  let := permuteWeights (r := r) hp
  apply MonoidHom.ext
  intro t
  change a.val ((reindex g).symm (pin (g • i) t)) = a.val (pin i t)
  rw [← reindex_pin,(reindex g).symm_apply_apply]

omit [DecidableEq I] [Fintype I] in
theorem permute_compatible (hp : CoordinatePermutations G I V) :
    letI := permuteWeights (r := r) hp
    Conjugates G V (fun a : Seen r I V => a.val) := by
  let := permuteWeights (r := r) hp
  intro g
  refine ⟨reindex g,?_,hp g⟩
  intro a u
  change a.val ((reindex g).symm (reindex g u)) = a.val u
  rw [MulEquiv.symm_apply_apply]

def Visible (I V : Type) [DecidableEq I] [AddCommGroup V]
    [DistribMulAction (KleinPower I) V] : Prop :=
  ∀ i : I, ∃ (u : Klein) (v : V), pin i u • v ≠ v

theorem detected (hr : ¬2 ∣ r) (hh : Visible I V) (i : I) :
    ∃ a : Seen r I V, i ∈ locus a.val := by
  obtain ⟨t,v,hv⟩ := hh i
  by_contra hn
  have ht : ∀ χ : KleinPower I →* ZMod r, (∃ w ≠ (0 : V), Eigen χ w) → χ (pin i t) = 1 := by
    intro χ h
    by_cases hχ : χ = 1
    · rw [hχ]; rfl
    have e : coordinateChar χ i = 1 := by_contradiction fun e => hn ⟨⟨χ,hχ,h⟩,e⟩
    exact DFunLike.congr_fun e t
  exact hv (unused_trivial (fun u => funext fun j => IsKleinFour.mul_self (u j)) hr _ ht v)

omit [Fintype I] in
theorem reweight (ht : CoordinateTurns G I V) (a : Seen r I V) (f : I → Fin 3) :
    ∃ b : Seen r I V, locus b.val = locus a.val ∧
      ∀ i ∈ locus a.val, axisName (coordinateChar b.val i) = f i := by
  let c : I → Fin 3 := fun i => f i - axisName (coordinateChar a.val i)
  obtain ⟨φ,hφ,-⟩ := ht c
  let b := transportWeight a (spin c) φ hφ
  have hl := spin_locus (χ := a.val) (ψ := b.val) (f := c)
    (fun u => congrArg a.val ((spin c).symm_apply_apply u))
  exact ⟨b,hl.1,fun i hi => (hl.2 i hi).trans (sub_add_cancel _ _)⟩

abbrev SupportSets (r : ℕ) [Fact r.Prime] (I V : Type) [DecidableEq I] [AddCommGroup V]
    [Module (ZMod r) V] [DistribMulAction (KleinPower I) V] :=
  Set.range (fun a : Seen r I V => locus a.val)

def seenSystem (hr : ¬2 ∣ r) (hh : Visible I V)
    (hp : CoordinatePermutations G I V) (ht : CoordinateTurns G I V) :
    letI := permuteWeights (r := r) hp
    Supports G I (SupportSets r I V) (Seen r I V) := by
  letI := permuteWeights (r := r) hp
  refine {
    block := fun a => ⟨locus a.val,a,rfl⟩
    sites := fun s => s.val
    name := fun a i => axisName (coordinateChar a.val i)
    ne := ?_
    cover := ?_
    allNames := ?_
    permute := ?_
    kernel := ?_ }
  · rintro ⟨_,a,rfl⟩
    exact nonempty_locus a.property.1
  · intro i
    obtain ⟨a,ha⟩ := detected hr hh i
    exact ⟨⟨_,a,rfl⟩,ha⟩
  · rintro ⟨_,a,rfl⟩ f
    obtain ⟨b,hb,he⟩ := reweight ht a f
    exact ⟨b,Subtype.ext hb,he⟩
  · intro g a i hi
    have hl : coordinateChar (g • a).val (g • i) = coordinateChar a.val i := permute_site hp a g i
    exact ⟨show coordinateChar (g • a).val (g • i) ≠ 1 from hl ▸ hi,congrArg axisName hl⟩
  intro g h a
  refine Subtype.ext (char_ext fun i => ?_)
  have e : coordinateChar (g • a).val (g • i) = coordinateChar a.val i := permute_site hp a g i
  rwa [h] at e

theorem supports_move (hr : ¬2 ∣ r) (hh : Visible I V)
    (hp : CoordinatePermutations G I V) (ht : CoordinateTurns G I V) :
    letI := permuteWeights (r := r) hp
    CharacterMoves (seenSystem hr hh hp ht) V (fun a : Seen r I V => a.val) := by
  let := permuteWeights (r := r) hp
  intro a b h
  have e : locus a.val = locus b.val := congrArg Subtype.val h
  obtain ⟨φ,hφ,hc⟩ := ht (matchTurns a.val b.val)
  exact ⟨φ,spin (matchTurns a.val b.val),matching_turns a.val b.val e,hφ,hc⟩

/-- The odd-layer selection using just the action of the product of
the visible Klein fours, pure permutation transports and rotations.
There is no input on characters or on weight-space multiplicities. -/
theorem klein_select [Finite V] [Finite G] (hG : IsPGroup 2 G) (hr : ¬2 ∣ r)
    (hh : Visible I V) (hp : CoordinatePermutations G I V) (ht : CoordinateTurns G I V)
    (v : V) :
    ∃ w : V, ∀ g : G, g • w = w →
      (∀ i : I, g • i = i) ∧ g • v = v ∧
      ∀ χ : KleinPower I →* ZMod r, χ ≠ 1 → ∀ z : V, Eigen χ z → g • z = z := by
  classical
  let := permuteWeights (r := r) hp
  have hU : IsPGroup 2 (KleinPower I) := by
    intro u
    refine ⟨1,?_⟩
    rw [pow_one,sq]
    exact funext fun i => IsKleinFour.mul_self (u i)
  have : Finite (KleinPower I →* ZMod r) :=
    Finite.of_injective (fun f : KleinPower I →* ZMod r => (f : KleinPower I → ZMod r))
      (fun _ _ h => MonoidHom.ext (congrFun h))
  let := Fintype.ofFinite (Seen r I V)
  obtain ⟨w,hw⟩ := select_characters (seenSystem hr hh hp ht) hG hU hr
    (fun a : Seen r I V => a.val) Subtype.val_injective
    (permute_compatible hp) (supports_move hr hh hp ht) (fun a => a.property.2) v
  refine ⟨w,fun g hg => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hw g hg
  refine ⟨h₁,h₂,fun χ hχ z hz => ?_⟩
  by_cases h : z = 0
  · rw [h,smul_zero]
  exact h₃ ⟨χ,hχ,z,h,hz⟩ z hz

end Klein

section OddCover

/- ### Preserving all transport equations through a coprime kernel -/

variable {H E B : Type} [Group H] [Group E] [Group B]

/-- The two-sided stabilizer of the image of d. -/
def relations (π : E →* B) (ι : H →* E) (d : E) : Subgroup (H × H) where
  carrier := {t | π (ι t.1) * π d = π d * π (ι t.2)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change π (ι x.1) * π d = π d * π (ι x.2) at hx
    change π (ι y.1) * π d = π d * π (ι y.2) at hy
    change π (ι (x.1*y.1)) * π d = π d * π (ι (x.2*y.2))
    rw [map_mul,map_mul,map_mul,map_mul,mul_assoc,hy,← mul_assoc,hx,mul_assoc]
  inv_mem' := by
    intro x hx
    change π (ι x.1) * π d = π d * π (ι x.2) at hx
    change π (ι x.1⁻¹) * π d = π d * π (ι x.2⁻¹)
    rw [map_inv,map_inv,map_inv,map_inv,inv_mul_eq_iff_eq_mul,
      ← mul_assoc,hx,mul_inv_cancel_right]

@[instance_reducible]
def onLifts (π : E →* B) (ι : H →* E) (d : E) :
    MulAction (relations π ι d) {x : E // π x = π d} where
  smul t x := ⟨ι t.val.1 * x.val * (ι t.val.2)⁻¹,by
    have h : π (ι t.val.1) * π d = π d * π (ι t.val.2) := t.property
    rw [map_mul,map_mul,map_inv,x.property,h,mul_inv_cancel_right]⟩
  one_smul x := Subtype.ext (show ι 1 * x.val * (ι 1)⁻¹ = x.val by simp)
  mul_smul a b x := Subtype.ext (show ι (a.val.1 * b.val.1) * x.val * (ι (a.val.2 * b.val.2))⁻¹ =
    ι a.val.1 * (ι b.val.1 * x.val * (ι b.val.2)⁻¹) * (ι a.val.2)⁻¹ by
      rw [map_mul,map_mul]; group)

def liftsEquiv (π : E →* B) (d : E) : π.ker ≃ {x : E // π x = π d} where
  toFun k := ⟨k.val * d,by rw [map_mul,show π k.val = 1 from k.property,one_mul]⟩
  invFun x := ⟨x.val * d⁻¹,show π (x.val * d⁻¹) = 1 by
    rw [map_mul,map_inv,x.property,mul_inv_cancel]⟩
  left_inv k := Subtype.ext (mul_inv_cancel_right k.val d)
  right_inv x := Subtype.ext (inv_mul_cancel_right x.val d)

/-- On the fiber over π d find a representative respecting every
two-sided relation from a p-group. Surjectivity and injectivity of
the homomorphisms are unnecessary. -/
theorem lift_relations [Fact p.Prime] [Finite H] [Finite E] (π : E →* B)
    (ho : ¬p ∣ Nat.card π.ker) (ι : H →* E) (hH : IsPGroup p H) (d : E) :
    ∃ y : E, π y = π d ∧
      ∀ x z : H, π (ι x) * π d = π d * π (ι z) → ι x * y = y * ι z := by
  have h : IsPGroup p (H × H) := by
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hH
    exact IsPGroup.iff_card.mpr ⟨n+n,by rw [Nat.card_prod,hn,pow_add]⟩
  let := onLifts π ι d
  obtain ⟨y,hy⟩ := (h.to_subgroup (relations π ι d)).nonempty_fixed_point_of_prime_not_dvd_card
    {x : E // π x = π d} (by rw [← Nat.card_congr (liftsEquiv π d)]; exact ho)
  refine ⟨y.val,y.property,fun x z hz => ?_⟩
  exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hy ⟨(x,z),hz⟩))

theorem unique_p_lift [Fact p.Prime] [Finite E] (π : E →* B)
    (ho : ¬p ∣ Nat.card π.ker) (L : Subgroup E) (hL : IsPGroup p L) :
    Function.Injective (π.comp L.subtype) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hL
  have hd : Disjoint L π.ker := Subgroup.disjoint_of_coprime_natCard (by
    rw [hn]
    exact (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr ho).pow_left n)
  intro x y h
  refine Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hd
    (L.mul_mem x.property (L.inv_mem y.property)) ?_))
  change π (x.val * y.val⁻¹) = 1
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact h

variable {I V : Type} [MulAction G I] [AddCommGroup V] [DistribMulAction E V]

def PureImage (π : E →* B) (L : Subgroup E) (σ : G →* L) (τ : KleinPower I →* L) : Prop :=
  ∀ (g : G) (u : KleinPower I), π (τ (reindex g u)).val * π (σ g).val = π (σ g).val * π (τ u).val

def TurnsInImage (π : E →* B) (L : Subgroup E) (σ : G →* L) (τ : KleinPower I →* L) : Prop :=
  ∀ f : I → Fin 3, ∃ d : E,
    (∀ u, π (τ (spin f u)).val * π d = π d * π (τ u).val) ∧
    ∀ g : G, (∀ i : I, g • i = i) → π (σ g).val * π d = π d * π (σ g).val

theorem pure_image_lifts [Finite E] (π : E →* B) (ho : ¬2 ∣ Nat.card π.ker)
    (L : Subgroup E) (hL : IsPGroup 2 L) (σ : G →* L) (τ : KleinPower I →* L)
    (hp : PureImage π L σ τ) :
    letI := DistribMulAction.compHom V (L.subtype.comp σ)
    letI := DistribMulAction.compHom V (L.subtype.comp τ)
    CoordinatePermutations G I V := by
  intro g u v
  change (τ (reindex g u)).val • ((σ g).val • v) = (σ g).val • ((τ u).val • v)
  rw [← mul_smul,← mul_smul]
  have e : τ (reindex g u) * σ g = σ g * τ u := by
    apply unique_p_lift π ho L hL
    rw [map_mul,map_mul]
    exact hp g u
  exact congrArg (fun t : L => t.val • v) e

theorem turns_in_image_lift [Finite E] (π : E →* B) (ho : ¬2 ∣ Nat.card π.ker)
    (L : Subgroup E) (hL : IsPGroup 2 L) (σ : G →* L) (τ : KleinPower I →* L)
    (ht : TurnsInImage π L σ τ) :
    letI := DistribMulAction.compHom V (L.subtype.comp σ)
    letI := DistribMulAction.compHom V (L.subtype.comp τ)
    CoordinateTurns G I V := by
  intro f
  obtain ⟨d,hd,hk⟩ := ht f
  obtain ⟨y,-,hy⟩ := lift_relations π ho L.subtype hL d
  refine ⟨DistribMulAction.toAddEquiv V y,?_,?_⟩
  · intro u v
    change (τ (spin f u)).val • (y • v) = y • ((τ u).val • v)
    rw [← mul_smul,← mul_smul]
    exact congrArg (fun t : E => t • v) (hy _ _ (hd u))
  intro g h v
  change (σ g).val • (y • v) = y • ((σ g).val • v)
  rw [← mul_smul,← mul_smul]
  exact congrArg (fun t : E => t • v) (hy _ _ (hk g h))

/-- A version of the vector selection with the group relations required
only after projection. E can be the group stabilizing the current orbit,
acting on the translation space of the next fiber. -/
theorem select_lifted [Finite E] [Finite V] [Finite G] [Fintype I] [DecidableEq I]
    {r : ℕ} [Fact r.Prime] [Module (ZMod r) V] (hr : ¬2 ∣ r)
    (π : E →* B) (ho : ¬2 ∣ Nat.card π.ker)
    (L : Subgroup E) (hL : IsPGroup 2 L) (hG : IsPGroup 2 G)
    (σ : G →* L) (τ : KleinPower I →* L)
    (hp : PureImage π L σ τ) (ht : TurnsInImage π L σ τ)
    (hh : ∀ i : I, ∃ (t : Klein) (z : V), (τ (pin i t)).val • z ≠ z) (v : V) :
    ∃ w : V, ∀ g : G, (σ g).val • w = w →
      (∀ i : I, g • i = i) ∧ (σ g).val • v = v := by
  let := DistribMulAction.compHom V (L.subtype.comp σ)
  let := DistribMulAction.compHom V (L.subtype.comp τ)
  obtain ⟨w,hw⟩ := klein_select hG hr hh (pure_image_lifts π ho L hL σ τ hp)
    (turns_in_image_lift π ho L hL σ τ ht) v
  exact ⟨w,fun g hg => ⟨(hw g hg).1,(hw g hg).2.1⟩⟩

end OddCover

section Position

/- ### The fifteen letters, represented by involutions -/

abbrev AltFive := alternatingGroup (Fin 5)
abbrev Five := Fin 5

def doubleSwap (a : Fin 3) : SymFive :=
  ![Equiv.swap 0 1 * Equiv.swap 2 3,Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2] a

def invol (t : Klein) : SymFive :=
  if t = 1 then 1 else if t = axis 0 then doubleSwap 0
    else if t = axis 1 then doubleSwap 1 else doubleSwap 2

theorem doubleSwap_even (a : Fin 3) : doubleSwap a ∈ AltFive := by
  rw [Equiv.Perm.mem_alternatingGroup]
  fin_cases a <;> simp [doubleSwap,Equiv.Perm.sign_swap']

theorem invol_axis : ∀ (a : Fin 3) (i : Five), invol (axis a) i = doubleSwap a i := by
  decide

theorem invol_even (t : Klein) : invol t ∈ AltFive := by
  rcases axis_cases t with rfl|⟨a,rfl⟩
  · simp [invol]
  rw [Equiv.Perm.ext (invol_axis a)]
  exact doubleSwap_even a

theorem invol_mul : ∀ (t u : Klein) (i : Five), invol (t*u) i = (invol t * invol u) i := by
  decide

def insertFour : Klein →* AltFive where
  toFun t := ⟨invol t,invol_even t⟩
  map_one' := Subtype.ext (show invol 1 = 1 by simp [invol])
  map_mul' t u := Subtype.ext (Equiv.Perm.ext (invol_mul t u))

theorem insertFour_inj : Function.Injective insertFour := by
  have h : ∀ t u : Klein, invol t 0 = invol u 0 → t = u := by decide
  intro t u he
  exact h t u (congrArg (fun s : AltFive => s.val 0) he)

def rotor (a : Fin 3) : AltFive := (⟨label 2,label_even 2⟩ : AltFive) ^ a.val

theorem rotor_eq (a : Fin 3) (t : Klein) :
    rotor a * insertFour t = insertFour (turn a t) * rotor a := by
  have h : ∀ (a : Fin 3) (t : Klein) (i : Five),
      ((label 2)^a.val * invol t) i = (invol (turn a t) * (label 2)^a.val) i := by decide
  exact Subtype.ext (Equiv.Perm.ext (h a t))

def anchor := doubleSwap 0

def marker : SymFive := Equiv.swap 0 2 * Equiv.swap 1 4

def markerChange : AltFive := ⟨Equiv.swap 1 2 * Equiv.swap 3 4,by
  rw [Equiv.Perm.mem_alternatingGroup]
  simp [Equiv.Perm.sign_swap']⟩

theorem marker_reachable : markerChange.val * anchor = marker * markerChange.val := by
  apply Equiv.Perm.ext
  decide

theorem marker_separates {p : SymFive} (h : p * anchor = anchor * p)
    (e : p * marker = marker * p) : p = 1 := by
  have ha (i : Five) : p (anchor i) = anchor (p i) := Equiv.Perm.ext_iff.mp h i
  have hm (i : Five) : p (marker i) = marker (p i) := Equiv.Perm.ext_iff.mp e i
  have h4 : p 4 = 4 := by
    apply (by decide : ∀ i : Five, i = anchor i → i = 4)
    exact (congrArg p (by decide : (4 : Five) = anchor 4)).trans (ha 4)
  have h1 : p 1 = 1 := by
    rw [show (1 : Five) = marker 4 by decide,hm,h4]
  have h0 : p 0 = 0 := by
    rw [show (0 : Five) = anchor 1 by decide,ha,h1]
  have h2 : p 2 = 2 := by
    rw [show (2 : Five) = marker 0 by decide,hm,h0]
  have h3 : p 3 = 3 := by
    rw [show (3 : Five) = anchor 2 by decide,ha,h2]
  apply Equiv.Perm.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  exact h4

def Eight := centralizer ({anchor} : Set SymFive)
def realize (u : Klein × Bool) : SymFive := invol u.1 * (if u.2 then Equiv.swap 0 1 else 1)

theorem realize_commutes (u : Klein × Bool) : realize u * anchor = anchor * realize u := by
  exact Equiv.Perm.ext ((by decide : ∀ (t : Klein × Bool) (i : Five),
    (realize t * anchor) i = (anchor * realize t) i) u)

theorem fixes_last {p : SymFive} (hp : p * anchor = anchor * p) : p 4 = 4 := by
  apply (by decide : ∀ i : Five, i = anchor i → i = 4)
  exact (congrArg p (by decide : (4 : Five) = anchor 4)).trans (Equiv.Perm.ext_iff.mp hp 4)

set_option maxHeartbeats 1200000 in
theorem centralizer_cases {p : SymFive} (hp : p * anchor = anchor * p) :
    ∃ u, realize u = p := by
  have cover : ∀ i j : Five, i ≠ 4 → j ≠ 4 → j ≠ i → j ≠ anchor i →
      ∃ u, realize u 0 = i ∧ realize u 2 = j := by decide
  have eq (i : Five) : p (anchor i) = anchor (p i) := Equiv.Perm.ext_iff.mp hp i
  have h0 : p 0 ≠ 4 := by rw [← fixes_last hp,p.injective.ne_iff]; decide
  have h2 : p 2 ≠ 4 := by rw [← fixes_last hp,p.injective.ne_iff]; decide
  have h1 : p 2 ≠ anchor (p 0) := by rw [← eq,p.injective.ne_iff]; decide
  obtain ⟨u,e₀,e₂⟩ := cover (p 0) (p 2) h0 h2 (p.injective.ne (by decide)) h1
  have eu (i : Five) : realize u (anchor i) = anchor (realize u i) :=
    Equiv.Perm.ext_iff.mp (realize_commutes u) i
  refine ⟨u,Equiv.Perm.ext fun i => ?_⟩
  fin_cases i
  · exact e₀
  · exact show realize u (anchor 0) = p (anchor 0) from by rw [eu,eq,e₀]
  · exact e₂
  · exact show realize u (anchor 2) = p (anchor 2) from by rw [eu,eq,e₂]
  exact (fixes_last (realize_commutes u)).trans (fixes_last hp).symm

theorem eight_card : Nat.card Eight = 8 := by
  let f : Klein × Bool → Eight :=
    fun t => ⟨realize t,mem_centralizer_singleton_iff.mpr (realize_commutes t)⟩
  have inj : Function.Injective f := by
    have hh : ∀ t u, realize t 0 = realize u 0 → realize t 2 = realize u 2 → t = u := by decide
    intro t u h
    exact hh t u (congrArg (fun e : Eight => e.val 0) h) (congrArg (fun e : Eight => e.val 2) h)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨t,ht⟩ := centralizer_cases (mem_centralizer_singleton_iff.mp x.property)
    exact ⟨t,Subtype.ext ht⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_prod,IsKleinFour.card_four]
  simp

theorem fifteen : Eight.index = 15 := by
  have h := Eight.index_mul_card
  rw [eight_card,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at h
  norm_num [Nat.factorial] at h
  omega

set_option maxHeartbeats 1500000 in
theorem normalizes_four {p : SymFive} (hp : p ∈ Eight) (t : Klein) :
    ∃ u, p * invol t = invol u * p := by
  obtain ⟨a,rfl⟩ := centralizer_cases (mem_centralizer_singleton_iff.mp hp)
  have h : ∀ (a : Klein × Bool) (t : Klein), ∃ u : Klein, ∀ i : Five,
      (realize a * invol t) i = (invol u * realize a) i := by decide
  obtain ⟨b,hb⟩ := h a t
  exact ⟨b,Equiv.Perm.ext hb⟩

theorem invol_mem (t : Klein) : invol t ∈ Eight := by
  apply mem_centralizer_singleton_iff.mpr
  have h := realize_commutes (t,false)
  change invol t * anchor = anchor * invol t
  simpa [realize] using h

def RegularLetter (x : SymFive) := ∀ t : Klein, invol t * x = x * invol t → t = 1

theorem marker_regular : RegularLetter marker := by
  intro t ht
  have h := marker_separates (mem_centralizer_singleton_iff.mp (invol_mem t)) ht
  exact insertFour_inj (show insertFour t = 1 from Subtype.ext h |>.trans
    (map_one insertFour).symm)

theorem anchor_even : anchor ∈ AltFive := doubleSwap_even 0

theorem marker_even : marker ∈ AltFive := by
  rw [Equiv.Perm.mem_alternatingGroup]
  simp [marker,Equiv.Perm.sign_swap']

/-- The action of the full symmetric group by conjugation on the simple group
has trivial kernel. It suffices to compare these two involutions. -/
theorem coefficient_unique (p q : SymFive)
    (h : ∀ s : AltFive, p * s.val * p⁻¹ = q * s.val * q⁻¹) : p = q := by
  have hc (s : AltFive) : q⁻¹ * p * s.val = s.val * (q⁻¹*p) := by
    rw [mul_assoc,inv_mul_eq_iff_eq_mul]
    calc
      _ = (p * s.val * p⁻¹) * p := (inv_mul_cancel_right _ _).symm
      _ = _ := by rw [h]; group
  exact inv_mul_eq_one.mp (marker_separates (hc ⟨anchor,anchor_even⟩)
    (hc ⟨marker,marker_even⟩)) |>.symm

def legal (x : SymFive) := ∃ s : AltFive, s.val * anchor = x * s.val

theorem marker_legal : legal marker := ⟨markerChange,marker_reachable⟩

theorem letter_eq_iff (a b : SymFive) :
    a * anchor * a⁻¹ = b * anchor * b⁻¹ ↔ b⁻¹ * a ∈ Eight := by
  rw [Eight,mem_centralizer_singleton_iff]
  change _ ↔ b⁻¹ * a * anchor = anchor * (b⁻¹ * a)
  rw [mul_assoc b⁻¹,inv_mul_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc]

theorem even_eight {p : SymFive} (hp : p ∈ Eight) (he : p ∈ AltFive) :
    ∃ t, invol t = p := by
  obtain ⟨⟨t,b⟩,rfl⟩ := centralizer_cases (mem_centralizer_singleton_iff.mp hp)
  cases b
  · exact ⟨t,by simp [realize]⟩
  have h : invol t * Equiv.swap 0 1 ∈ AltFive := he
  have hes : Equiv.swap (0 : Five) 1 ∈ AltFive := by
    simpa using AltFive.mul_mem (AltFive.inv_mem (invol_even t)) h
  rw [Equiv.Perm.mem_alternatingGroup] at hes
  simp [Equiv.Perm.sign_swap'] at hes

theorem letter_eq_four (a b : AltFive) :
    a.val * anchor * a.val⁻¹ = b.val * anchor * b.val⁻¹ ↔ b⁻¹ * a ∈ insertFour.range := by
  rw [letter_eq_iff]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := even_eight h (AltFive.mul_mem (AltFive.inv_mem b.property) a.property)
    exact ⟨t,Subtype.ext ht⟩
  rintro ⟨t,ht⟩
  rw [← show invol t = b.val⁻¹ * a.val from congrArg Subtype.val ht]
  exact invol_mem t

theorem fifteen_inner : insertFour.range.index = 15 := by
  have h := insertFour.range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective insertFour_inj).toEquiv,
    IsKleinFour.card_four] at h
  have hc : Nat.card AltFive = 60 := by
    rw [AltFive,nat_card_alternatingGroup,Nat.card_fin]
    decide
  rw [hc] at h
  omega

variable {I E B : Type} [DecidableEq I] [Group E] [Group B] [MulAction E I]

def putFive (i : I) : AltFive →* (I → AltFive) :=
  MonoidHom.mulSingle (fun _ : I => AltFive) i

theorem put_inj (i : I) : Function.Injective (putFive i) := by
  intro x y h
  simpa [putFive] using congrFun h i

theorem put_at {i j : I} {s t : AltFive} (hs : s ≠ 1)
    (he : putFive i s = putFive j t) : i = j := by
  by_contra h
  apply hs
  simpa [putFive,Pi.mulSingle_eq_of_ne h] using congrFun he i

theorem put_commute {i j : I} (h : i ≠ j) (s t : AltFive) :
    Commute (putFive i s) (putFive j t) := by
  change putFive i s * putFive j t = putFive j t * putFive i s
  funext k
  by_cases hk : k = i
  · simp [putFive,hk,h]
  simp [putFive,Pi.mulSingle_eq_of_ne hk]

/-- Data of the normalized action at two. The coefficients are allowed
to have a kernel. The homomorphism into B records a copy of the direct
power, and U is the lift of its inner Sylow. -/
structure FiveAction (E B I : Type) [Group E] [Group B] [DecidableEq I] [MulAction E I] where
  π : E →* B
  odd : ¬2 ∣ Nat.card π.ker
  L : Subgroup E
  two : IsPGroup 2 L
  N : (I → AltFive) →* B
  inj : Function.Injective N
  U : KleinPower I →* E
  inside : ∀ u, U u ∈ L
  coord : ∀ i t, π (U (pin i t)) = N (putFive i (insertFour t))
  coeff : E → I → SymFive
  coeff_mem : ∀ g ∈ L, ∀ i, coeff g i ∈ Eight
  transport : ∀ g ∈ L, ∀ i (x : AltFive), ∃ y : AltFive,
    y.val * coeff g i = coeff g i * x.val ∧
    π g * N (putFive i x) = N (putFive (g • i) y) * π g

variable (F : FiveAction E B I)

def factor (i : I) := F.N.comp (putFive i)
def letter (i : I) := F.U.comp (pin i)

theorem factor_inj (i : I) : Function.Injective (factor F i) := F.inj.comp (put_inj i)

theorem letter_proj (i : I) (t : Klein) :
    F.π (letter F i t) = factor F i (insertFour t) := F.coord i t

theorem letter_inj (i : I) : Function.Injective (letter F i) := by
  intro t u he
  apply insertFour_inj
  apply factor_inj F i
  rw [← letter_proj,← letter_proj,he]

theorem letter_mem (i : I) (t : Klein) : letter F i t ∈ F.L := F.inside _

theorem factor_rule {g : E} (hg : g ∈ F.L) (i : I) (x : AltFive) :
    ∃ y : AltFive, F.coeff g i * x.val * (F.coeff g i)⁻¹ = y.val ∧
      F.π g * factor F i x = factor F (g • i) y * F.π g := by
  obtain ⟨y,hy,h⟩ := F.transport g hg i x
  exact ⟨y,mul_inv_eq_iff_eq_mul.mpr hy.symm,h⟩

theorem coeff_mul {g h : E} (hg : g ∈ F.L) (hh : h ∈ F.L) (i : I) :
    F.coeff (g*h) i = F.coeff g (h • i) * F.coeff h i := by
  apply coefficient_unique
  intro x
  obtain ⟨y,ey,hy⟩ := factor_rule F hh i x
  obtain ⟨z,ez,hz⟩ := factor_rule F hg (h • i) y
  obtain ⟨w,ew,hw⟩ := factor_rule F (F.L.mul_mem hg hh) i x
  rw [map_mul,mul_smul,mul_assoc,hy,← mul_assoc,hz,mul_assoc] at hw
  have e : z = w := factor_inj F _ (mul_right_cancel hw)
  rw [ew,← e,← ez,← ey]
  group

theorem coeff_one (i : I) : F.coeff 1 i = 1 := by
  have h := coeff_mul F F.L.one_mem F.L.one_mem i
  rw [one_mul,one_smul] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

theorem coeff_inv {g : E} (hg : g ∈ F.L) (i : I) :
    F.coeff g⁻¹ (g • i) = (F.coeff g i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← coeff_mul F (F.L.inv_mem hg) hg,inv_mul_cancel,coeff_one]

theorem conjugate_factor (n : I → AltFive) (i : I) (x : AltFive) :
    F.N n * factor F i x = factor F i (n i * x * (n i)⁻¹) * F.N n := by
  change F.N n * F.N (putFive i x) = F.N (putFive i _) * F.N n
  rw [← map_mul,← map_mul]
  apply congrArg F.N
  funext j
  by_cases e : j = i
  · simp [e,putFive]
  simp [putFive,Pi.mulSingle_eq_of_ne e]

theorem inside_action {g : E} (hg : g ∈ F.L) (n : I → AltFive)
    (hn : F.π g = F.N n) (i : I) : g • i = i ∧ F.coeff g i = (n i).val := by
  have eq (x : AltFive) : ∃ y : AltFive,
      F.coeff g i * x.val * (F.coeff g i)⁻¹ = y.val ∧
      putFive i (n i * x * (n i)⁻¹) = putFive (g • i) y := by
    obtain ⟨y,hy,h⟩ := factor_rule F hg i x
    rw [hn,conjugate_factor] at h
    exact ⟨y,hy,F.inj (mul_right_cancel h)⟩
  have hi : g • i = i := by
    obtain ⟨_,_,he⟩ := eq ((n i)⁻¹ * insertFour (axis 0) * n i)
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at he
    exact (put_at (fun h => (by decide : axis 0 ≠ 1)
      (insertFour_inj (h.trans (map_one _).symm))) he).symm
  refine ⟨hi,coefficient_unique _ _ fun x => ?_⟩
  obtain ⟨y,hy,h⟩ := eq x
  rw [hi] at h
  exact hy.trans (congrArg Subtype.val (put_inj i h).symm)

theorem letter_position (i : I) (t : Klein) (j : I) : letter F i t • j = j :=
  (inside_action F (letter_mem F i t) _ (F.coord i t) j).1

theorem letter_here (i : I) (t : Klein) : F.coeff (letter F i t) i = invol t := by
  rw [(inside_action F (letter_mem F i t) _ (F.coord i t) i).2]
  simp [putFive,insertFour]

theorem letter_else {i j : I} (t : Klein) (h : j ≠ i) :
    F.coeff (letter F i t) j = 1 := by
  rw [(inside_action F (letter_mem F i t) _ (F.coord i t) j).2]
  simp [putFive,Pi.mulSingle_eq_of_ne h]

theorem pure_factor {g : E} (hg : g ∈ F.L) {i : I} (hi : F.coeff g i = 1)
    (x : AltFive) : F.π g * factor F i x = factor F (g • i) x * F.π g := by
  obtain ⟨y,hy,h⟩ := factor_rule F hg i x
  rw [hi,one_mul,inv_one,mul_one] at hy
  rwa [← show x = y from Subtype.ext hy] at h

theorem letter_transport [Finite E] {g : E} (hg : g ∈ F.L) (i : I) (t : Klein) :
    ∃ u : Klein, g * letter F i t = letter F (g • i) u * g := by
  obtain ⟨u,hu⟩ := normalizes_four (F.coeff_mem g hg i) t
  obtain ⟨y,hy,h⟩ := factor_rule F hg i (insertFour t)
  have he : y = insertFour u := Subtype.ext (hy.symm.trans (mul_inv_eq_iff_eq_mul.mpr hu))
  subst y
  have inj := unique_p_lift F.π F.odd F.L F.two
  refine ⟨u,congrArg Subtype.val (inj (a₁ := ⟨_,F.L.mul_mem hg (letter_mem F i t)⟩)
    (a₂ := ⟨_,F.L.mul_mem (letter_mem F (g • i) u) hg⟩) ?_)⟩
  change F.π (g * letter F i t) = F.π (letter F (g • i) u * g)
  rw [map_mul,map_mul,letter_proj,letter_proj,h]

def Retains (g : E) (w : I → SymFive) : Prop :=
  ∀ i, F.coeff g i * w i = w (g • i) * F.coeff g i

def Quiet (g : E) (J : Set I) : Prop :=
  ∀ i ∉ J, g • i = i ∧ F.coeff g i = 1

theorem quiet_stable {g : E} {J : Set I} (h : Quiet F g J) (i : I) (hi : i ∈ J) :
    g • i ∈ J := by
  by_contra hn
  have he : g • i = i := MulAction.injective g (h _ hn).1
  exact hn (he.symm ▸ hi)

theorem letter_retains (w : I → SymFive) (i : I) (t : Klein) :
    Retains F (letter F i t) w ↔ invol t * w i = w i * invol t := by
  constructor
  · intro h
    simpa only [letter_position,letter_here] using h i
  intro h j
  rw [letter_position]
  by_cases e : j = i
  · rw [e,letter_here,h]
  rw [letter_else F t e,one_mul,mul_one]

theorem all_letters [Finite I] (u : KleinPower I) :
    F.π (F.U u) = F.N (fun i => insertFour (u i)) := by
  induction u using Pi.mulSingle_induction with
  | one =>
    simp
    exact (map_one F.N).symm
  | mul a b ha hb =>
    rw [map_mul,map_mul,ha,hb,← map_mul]
    apply congrArg F.N
    exact funext fun j => (map_mul insertFour (a j) (b j)).symm
  | mulSingle i t =>
    refine (F.coord i t).trans (congrArg F.N (funext fun j => ?_))
    by_cases e : j = i
    · simp [putFive,e]
    simp [putFive,Pi.mulSingle_eq_of_ne e]

theorem regular_trivial [Finite I] (w : I → SymFive) (hr : ∀ i, RegularLetter (w i))
    (u : KleinPower I) (hu : Retains F (F.U u) w) : F.U u = 1 := by
  suffices u = 1 by rw [this,map_one]
  funext i
  obtain ⟨a,b⟩ := inside_action F (F.inside u) _ (all_letters F u) i
  have he := hu i
  rw [a,b] at he
  exact hr i (u i) he

variable {X : Type} [MulAction E X]

/-- J consists of the positions on which we have not yet imposed the
marker. The last implication applies to every completion, so a partial
test never presumes that the old and new positions cannot be exchanged. -/
structure Ready (x : X) (c : E) (J : Set I) : Prop where
  inside : F.π c ∈ F.N.range
  fixed : ∀ i ∈ J, ∀ t : Klein, letter F i t • (c • x) = c • x
  available : ∀ i ∈ J, ∀ s : AltFive, ∃ e : E, F.π e = factor F i s ∧ e • (c • x) = c • x
  protect : ∀ g ∈ F.L, g • (c • x) = c • x → ∀ w : I → SymFive,
    (∀ i ∉ J, w i = marker) → Retains F g w → Quiet F g J ∧ Commute g c

/-- Complete the remaining positions, proving the joint stabilizer
containment in (158) for the actual fifteen letters. -/
theorem finish_word [Finite I] (x : X) (w : I → SymFive) (hl : ∀ i, legal (w i))
    (hb : ∀ u, F.U u • x = x → Retains F (F.U u) w → F.U u = 1)
    {c : E} {J : Set I} (h : Ready F x c J) :
    ∃ v : I → SymFive, (∀ i, legal (v i) ∧ RegularLetter (v i)) ∧
      (∀ u, Retains F (F.U u) v → F.U u = 1) ∧
      ∀ g ∈ F.L, g • (c • x) = c • x → Retains F g v → g • x = x ∧ Retains F g w := by
  classical
  let v := fun i => if i ∈ J then w i else marker
  have hf (g : E) (hg : g ∈ F.L) (he : g • (c • x) = c • x) (hv : Retains F g v) :
      g • x = x ∧ Retains F g w := by
    obtain ⟨h₁,h₂⟩ := h.protect g hg he v (fun i hi => ite_eq_right hi) hv
    have h₃ : g • x = x := by
      apply MulAction.injective c
      change c • (g • x) = c • x
      rw [← mul_smul,h₂.symm.eq,mul_smul,he]
    refine ⟨h₃,fun i => ?_⟩
    by_cases hi : i ∈ J
    · simpa only [v,ite_eq_left hi,ite_eq_left (quiet_stable F h₁ i hi)] using hv i
    obtain ⟨ei,ep⟩ := h₁ i hi
    rw [ei,ep,one_mul,mul_one]
  have hr (i : I) : legal (v i) ∧ RegularLetter (v i) := by
    by_cases hi : i ∈ J
    · rw [show v i = w i from ite_eq_left hi]
      refine ⟨hl i,fun t ht => ?_⟩
      have hv : Retains F (letter F i t) v := (letter_retains F v i t).mpr (by
        rw [show v i = w i from ite_eq_left hi]; exact ht)
      obtain ⟨he,hw⟩ := hf _ (letter_mem F i t) (h.fixed i hi t) hv
      exact letter_inj F i ((hb (pin i t) he hw).trans (map_one _).symm)
    rw [show v i = marker from ite_eq_right hi]
    exact ⟨marker_legal,marker_regular⟩
  exact ⟨v,hr,regular_trivial F v (fun i => (hr i).2),hf⟩

/- ### The tested subgroups and the supported rotations -/

def untouched (J : Set I) : Subgroup E where
  carrier := {g | g ∈ F.L ∧ Quiet F g J}
  one_mem' := ⟨F.L.one_mem,fun i _ => ⟨one_smul _ _,coeff_one F i⟩⟩
  mul_mem' := by
    rintro g h ⟨hg,eg⟩ ⟨hh,eh⟩
    refine ⟨F.L.mul_mem hg hh,fun i hi => ?_⟩
    obtain ⟨a,b⟩ := eg i hi
    obtain ⟨c,d⟩ := eh i hi
    rw [mul_smul,coeff_mul F hg hh,c,d,mul_one]
    exact ⟨a,b⟩
  inv_mem' := by
    rintro g ⟨hg,e⟩
    refine ⟨F.L.inv_mem hg,fun i hi => ?_⟩
    obtain ⟨a,b⟩ := e i hi
    have h := coeff_inv F hg i
    rw [a,b,inv_one] at h
    exact ⟨inv_smul_eq_iff.mpr a.symm,h⟩

def remaining (y : X) (J : Set I) : Subgroup (stabilizer E y) :=
  (untouched F J).subgroupOf (stabilizer E y)

theorem remaining_two (y : X) (J : Set I) : IsPGroup 2 (remaining F y J) :=
  (F.two.of_injective (Subgroup.inclusion (show untouched F J ≤ F.L from fun _ hg => hg.1))
    (Subgroup.inclusion_injective _)).comap_of_injective _ (stabilizer E y).subtype_injective

variable {y : X} {J : Set I}

theorem remains (g : remaining F y J) : g.val.val ∈ F.L ∧ Quiet F g.val.val J := g.property

theorem letter_remains {c : E} {x : X} (h : Ready F x c J) {i : I} (hi : i ∈ J)
    (t : Klein) : ∃ g : remaining F (c • x) J, g.val.val = letter F i t := by
  refine ⟨⟨⟨_,h.fixed i hi t⟩,letter_mem F i t,?_⟩,rfl⟩
  intro j hj
  exact ⟨letter_position F i t j,letter_else F t (fun e => hj (e.symm ▸ hi))⟩

theorem restriction_odd [Finite E] (D : Subgroup E) :
    ¬2 ∣ Nat.card (F.π.domRestrict D).ker := by
  rw [MonoidHom.ker_domRestrict]
  let f : (F.π.ker.subgroupOf D) →* F.π.ker := D.subtype.restrict (show Set.MapsTo D.subtype (F.π.ker.subgroupOf D) F.π.ker
    from fun _ h => h)
  have h : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext
    (congrArg (fun w : F.π.ker => w.val) e))
  exact fun hd => F.odd (hd.trans (Subgroup.card_dvd_of_injective f h))

variable {A : Set I}

def stable (y : X) (J A : Set I) : Prop :=
  ∀ g : remaining F y J, ∀ i ∈ A, g.val.val • i ∈ A

def purePart (hs : stable F y J A) : Subgroup (remaining F y J) where
  carrier := {g | ∀ i ∈ A, F.coeff g.val.val i = 1}
  one_mem' := fun i _ => coeff_one F i
  mul_mem' := by
    intro g h eg eh i hi
    exact (coeff_mul F (remains F g).1 (remains F h).1 i).trans (by
      rw [eg _ (hs h i hi),eh i hi,one_mul])
  inv_mem' := by
    intro g eg i hi
    have he := coeff_inv F (remains F g).1 (g.val.val⁻¹ • i)
    have ee : F.coeff g.val.val (g.val.val⁻¹ • i) = 1 := eg _ (hs g⁻¹ i hi)
    rw [smul_inv_smul,ee,inv_one] at he
    exact he

@[instance_reducible]
def purePerm (hs : stable F y J A) : MulAction (purePart F hs) A where
  smul g i := ⟨g.val.val.val • i.val,hs _ _ i.property⟩
  one_smul i := Subtype.ext (one_smul E i.val)
  mul_smul g h i := Subtype.ext (mul_smul g.val.val.val h.val.val.val i.val)

variable {T : Type} [Group T]

noncomputable def extendSites (A : Set I) : (A → T) →* (I → T) := by
  classical
  exact {
    toFun := fun u i => if h : i ∈ A then u ⟨i,h⟩ else 1
    map_one' := funext fun i => by simp
    map_mul' := fun u v => funext fun i => by
      by_cases h : i ∈ A <;> simp [h] }

omit [DecidableEq I] in
theorem extend_here (i : A) (u : A → T) : extendSites A u i.val = u i := by
  classical
  simp [extendSites,i.property]

theorem extend_single (i : A) (t : T) :
    extendSites A (Pi.mulSingle (M := fun _ => T) i t) =
      Pi.mulSingle (M := fun _ => T) i.val t := by
  classical
  funext j
  by_cases hj : j ∈ A
  · rw [show extendSites A _ j = _ from extend_here (⟨j,hj⟩ : A)
      (Pi.mulSingle (M := fun _ => T) i t)]
    simp [Pi.mulSingle_apply,Subtype.ext_iff]
  have h : j ≠ i.val := fun e => hj (e.symm ▸ i.property)
  simp [extendSites,hj,Pi.mulSingle_eq_of_ne h]

theorem extend_mem [Finite I] {C : Type} [Group C]
    (f : (I → T) →* C) (H : Subgroup C)
    (h : ∀ i ∈ A, ∀ t : T, f (Pi.mulSingle (M := fun _ => T) i t) ∈ H)
    (v : A → T) : f (extendSites A v) ∈ H := by
  change v ∈ H.comap (f.comp (extendSites A))
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  rw [Subgroup.mem_comap,MonoidHom.comp_apply,extend_single]
  exact h i.val i.property _

variable [Finite I]

theorem extend_five (H : Subgroup B) (h : ∀ i ∈ A, ∀ t, factor F i t ∈ H)
    (v : A → AltFive) : F.N (extendSites A v) ∈ H :=
  extend_mem F.N H h v

variable {c : E} {x : X} (h : Ready F x c J) (hA : A ⊆ J)

include h hA in
theorem letter_sub (u : KleinPower A) :
    F.U (extendSites A u) ∈ untouched F J ⊓ stabilizer E (c • x) := by
  refine extend_mem F.U _ (fun i hi t => ?_) u
  obtain ⟨g,hg⟩ := letter_remains F h (hA hi) t
  change letter F i t ∈ _
  rw [← hg]
  exact ⟨g.property,g.val.property⟩

noncomputable def innerPart (h : Ready F x c J) (hA : A ⊆ J) :
    KleinPower A →* remaining F (c • x) J where
  toFun u := ⟨⟨F.U (extendSites A u),(letter_sub F h hA u).2⟩,(letter_sub F h hA u).1⟩
  map_one' := Subtype.ext (Subtype.ext (show F.U (extendSites A 1) = 1 by rw [map_one,map_one]))
  map_mul' u v := Subtype.ext (Subtype.ext (show F.U (extendSites A (u*v)) =
    F.U (extendSites A u) * F.U (extendSites A v) by rw [map_mul,map_mul]))

theorem inner_pin (h : Ready F x c J) (hA : A ⊆ J) (i : A) (t : Klein) :
    (innerPart F h hA (pin i t)).val.val = letter F i.val t := by
  change F.U (extendSites A (pin i t)) = F.U (pin i.val t)
  simp only [pin,MonoidHom.mulSingle_apply,extend_single]

/-- A homomorphism equation on a direct power can be tested on
the individual factors. -/
theorem coeff_check {I T B : Type} [Finite I] [DecidableEq I] [Group T] [Group B]
    (a b : (I → T) →* B) (g : B)
    (h : ∀ i (t : T), a (Pi.mulSingle (M := fun _ => T) i t) * g =
      g * b (Pi.mulSingle (M := fun _ => T) i t)) (u : I → T) : a u * g = g * b u := by
  have he : a = (MulAut.conj g).toMonoidHom.comp b :=
    MonoidHom.pi_ext fun i t => (eq_mul_inv_iff_mul_eq.mpr (h i t))
  rw [he,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_mul_cancel_right]

theorem pure_image (h : Ready F x c J) (hA : A ⊆ J) (hs : stable F (c • x) J A) :
    letI := purePerm F hs
    PureImage (F.π.domRestrict (stabilizer E (c • x))) (remaining F (c • x) J)
      (purePart F hs).subtype (innerPart F h hA) := by
  let := purePerm F hs
  intro g u
  let k := g.val.val.val
  let f := F.π.comp (F.U.comp (extendSites (T := Klein) A))
  refine coeff_check (f.comp (reindex g).toMonoidHom) f (F.π k) (fun i t => ?_) u
  change F.π (F.U (extendSites A (reindex g (pin i t)))) * F.π k =
    F.π k * F.π (F.U (extendSites A (pin i t)))
  rw [reindex_pin]
  simp only [pin,MonoidHom.mulSingle_apply,extend_single]
  change F.π (letter F (k • i.val) t) * F.π k = F.π k * F.π (letter F i.val t)
  rw [letter_proj,letter_proj]
  exact (pure_factor F (remains F g.val).1 (g.property i.val i.property) _).symm

theorem turns_image (h : Ready F x c J) (hA : A ⊆ J) (hs : stable F (c • x) J A) :
    letI := purePerm F hs
    TurnsInImage (F.π.domRestrict (stabilizer E (c • x))) (remaining F (c • x) J)
      (purePart F hs).subtype (innerPart F h hA) := by
  let := purePerm F hs
  intro f
  let n := extendSites A (fun i => rotor (f i))
  have ha : F.N n ∈ (stabilizer E (c • x)).map F.π := by
    apply extend_five
    intro i hi t
    obtain ⟨d,hd,he⟩ := h.available i (hA hi) t
    exact ⟨d,he,hd⟩
  obtain ⟨d,hd,he⟩ := ha
  refine ⟨⟨d,hd⟩,?_,?_⟩
  · intro u
    let z := F.π.comp (F.U.comp (extendSites (T := Klein) A))
    refine coeff_check (z.comp (spin f).toMonoidHom) z (F.π d) (fun i t => ?_) u
    change F.π (F.U (extendSites A (spin f (pin i t)))) * F.π d =
      F.π d * F.π (F.U (extendSites A (pin i t)))
    rw [spin_pin]
    simp only [pin,MonoidHom.mulSingle_apply,extend_single]
    change F.π (letter F i.val (turn (f i) t)) * F.π d = F.π d * F.π (letter F i.val t)
    rw [letter_proj,letter_proj,he,conjugate_factor,show n i.val = rotor (f i) from extend_here i _,
      rotor_eq,mul_inv_cancel_right]
  intro g hg
  let l := g.val.val.val
  change F.π l * F.π d = F.π d * F.π l
  rw [he]
  have H : F.N n ∈ centralizer {F.π l} := by
    apply extend_five
    intro i hi t
    have e : l • i = i := congrArg Subtype.val (hg ⟨i,hi⟩)
    have hm := pure_factor F (remains F g.val).1 (g.property i hi) t
    rw [show g.val.val.val • i = i from e] at hm
    exact mem_centralizer_singleton_iff.mpr hm.symm
  exact (mem_centralizer_singleton_iff.mp H).symm

theorem select_here [Finite E] {V : Type} [AddCommGroup V] [Finite V]
    {r : ℕ} [Fact r.Prime] [Module (ZMod r) V] (hr : ¬2 ∣ r)
    (h : Ready F x c J) (hA : A ⊆ J) (hs : stable F (c • x) J A)
    [DistribMulAction (stabilizer E (c • x)) V]
    (hv : ∀ i : A, ∃ (t : Klein) (a : stabilizer E (c • x)) (z : V),
      a.val = letter F i.val t ∧ a • z ≠ z) (v : V) :
    ∃ w : V, ∀ g : remaining F (c • x) J,
      (∀ i ∈ A, F.coeff g.val.val i = 1) → g.val • w = w →
      (∀ i ∈ A, g.val.val • i = i) ∧ g.val • v = v := by
  classical
  let := purePerm F hs
  let := Fintype.ofFinite A
  have ht (i : A) : ∃ (t : Klein) (z : V),
      (innerPart F h hA (pin i t)).val • z ≠ z := by
    obtain ⟨t,a,z,ha,hz⟩ := hv i
    have he : (innerPart F h hA (pin i t)).val = a :=
      Subtype.ext ((inner_pin F h hA i t).trans ha.symm)
    exact ⟨t,z,he.symm ▸ hz⟩
  obtain ⟨w,hw⟩ := select_lifted hr _ (restriction_odd F (stabilizer E (c • x)))
    _ (remaining_two F _ J) ((remaining_two F _ J).to_subgroup (purePart F hs))
    _ _ (pure_image F h hA hs) (turns_image F h hA hs) ht v
  refine ⟨w,fun g hg he => ?_⟩
  obtain ⟨hi,hf⟩ := hw ⟨g,hg⟩ he
  exact ⟨fun i h => congrArg Subtype.val (hi ⟨i,h⟩),hf⟩

end Position

section Shift

variable {E B X Y Z : Type} [Group E] [Group B]

section Linearization

variable [MulAction E Z]

/-- The subgroup of translations, as permutations of a fiber. -/

def translateGroup (E Z : Type) [Group E] [MulAction E Z] (T : Subgroup E) :=
  T.map (MulAction.toPermHom E Z)

theorem translated_mem (T : Subgroup E) [T.Normal] (g : E) (t : translateGroup E Z T) :
    (toPermHom E Z) g * t.val * ((toPermHom E Z) g)⁻¹ ∈ translateGroup E Z T := by
  obtain ⟨_,t,ht,rfl⟩ := t
  refine ⟨_,Subgroup.Normal.conj_mem _ ht g,?_⟩
  rw [map_mul,map_mul,map_inv]

@[instance_reducible]
def onTranslations (T : Subgroup E) [T.Normal] :
    DistribMulAction E (Additive (translateGroup E Z T)) where
  smul g t := Additive.ofMul
    ⟨_,translated_mem T g t.toMul⟩
  one_smul t := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (toPermHom E Z) 1 * t.toMul.val * ((toPermHom E Z) 1)⁻¹ = t.toMul.val
    rw [map_one,one_mul,inv_one,mul_one]
  mul_smul g h t := by
    apply Additive.toMul.injective
    apply Subtype.ext
    let ρ := toPermHom E Z
    change ρ (g*h) * t.toMul.val * (ρ (g*h))⁻¹ =
      ρ g * (ρ h * t.toMul.val * (ρ h)⁻¹) * (ρ g)⁻¹
    rw [map_mul]; group
  smul_zero g := by
    apply Additive.toMul.injective
    apply Subtype.ext
    let ρ := toPermHom E Z
    change ρ g * 1 * (ρ g)⁻¹ = 1
    rw [mul_one,mul_inv_cancel]
  smul_add g a b := by
    apply Additive.toMul.injective
    apply Subtype.ext
    let ρ := toPermHom E Z
    change ρ g * (a.toMul.val * b.toMul.val) * (ρ g)⁻¹ =
      ρ g * a.toMul.val * (ρ g)⁻¹ * (ρ g * b.toMul.val * (ρ g)⁻¹)
    group

theorem odd_transitive [Finite E] [Finite Z] [Nonempty Z] (T : Subgroup E)
    (ho : ¬2 ∣ Nat.card T) (ht : ∀ x y : Z, ∃ t ∈ T, t • x = y) : ¬2 ∣ Nat.card Z := by
  let x := Classical.choice (inferInstance : Nonempty Z)
  have he : orbit T x = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨t,hm,h⟩ := ht x y
    exact ⟨⟨t,hm⟩,h⟩
  have hc := (stabilizer T x).index_mul_card
  rw [Subgroup.index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer T x),
      Nat.card_coe_set_eq,he,Set.ncard_univ] at hc
  exact fun hd => ho (hd.trans ⟨_,hc.symm⟩)

theorem translate_comm (T : Subgroup E)
    (hc : ∀ t ∈ T, ∀ u ∈ T, ∀ z : Z, t • (u • z) = u • (t • z)) :
    ∀ a b : translateGroup E Z T, a * b = b * a := by
  rintro ⟨_,t,ht,rfl⟩ ⟨_,u,hu,rfl⟩
  exact Subtype.ext (Equiv.Perm.ext (hc t ht u hu))

theorem translate_exp (T : Subgroup E) (r : ℕ)
    (hp : ∀ t ∈ T, ∀ z : Z, t^r • z = z) :
    ∀ z : Additive (translateGroup E Z T), r • z = 0 := by
  intro z
  apply Additive.toMul.injective
  change z.toMul ^ r = 1
  obtain ⟨t,ht,he⟩ := z.toMul.property
  apply Subtype.ext
  rw [Subgroup.coe_pow,← he,← map_pow]
  exact Equiv.Perm.ext (hp t ht)

theorem translate_bijection (T : Subgroup E) (o : Z)
    (ht : ∀ x y : Z, ∃ t ∈ T, t • x = y)
    (hc : ∀ a b : translateGroup E Z T, a * b = b * a) :
    Function.Bijective (fun v : Additive (translateGroup E Z T) => v.toMul.val o) := by
  constructor
  · intro a b h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro z
    obtain ⟨t,hm,rfl⟩ := ht o z
    let k : translateGroup E Z T := ⟨toPermHom E Z t,t,hm,rfl⟩
    have he (w : Additive (translateGroup E Z T)) :
        w.toMul.val (t • o) = t • w.toMul.val o :=
      congrArg (fun u : translateGroup E Z T => u.val o) (hc w.toMul k)
    change a.toMul.val o = b.toMul.val o at h
    rw [he,he,h]
  intro z
  obtain ⟨t,hm,rfl⟩ := ht o z
  exact ⟨Additive.ofMul ⟨toPermHom E Z t,t,hm,rfl⟩,rfl⟩

/-- Equivariant linear coordinates for T's transitive permutation action.
Only the action of L has to fix the origin. -/
def LinearCoordinates (Z : Type) [MulAction E Z] (L : Subgroup E) (r : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod r) V)
    (_ : DistribMulAction E V) (e : V ≃ Z),
    ∀ g ∈ L, ∀ v, e (g • v) = g • e v

theorem linearize [Finite E] [Finite Z] [Nonempty Z] {r : ℕ} [Fact r.Prime]
    (L : Subgroup E) (hL : IsPGroup 2 L)
    (T : Subgroup E) [T.Normal] (ho : ¬2 ∣ Nat.card T)
    (ht : ∀ x y : Z, ∃ t ∈ T, t • x = y)
    (hc : ∀ t ∈ T, ∀ u ∈ T, ∀ z : Z, t • (u • z) = u • (t • z))
    (hp : ∀ t ∈ T, ∀ z : Z, t^r • z = z) : LinearCoordinates Z L r := by
  obtain ⟨o,he⟩ := hL.nonempty_fixed_point_of_prime_not_dvd_card Z (odd_transitive T ho ht)
  let K := translateGroup E Z T
  let : CommGroup K := { (inferInstance : Group K) with mul_comm := translate_comm T hc }
  let V := Additive K
  let : Module (ZMod r) V := AddCommGroup.zmodModule (translate_exp T r hp)
  let : DistribMulAction E V := onTranslations T
  let e : V ≃ Z := Equiv.ofBijective _ (translate_bijection T o ht (translate_comm T hc))
  refine ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,e,?_⟩
  intro g hg v
  let ρ := toPermHom E Z
  change (ρ g * v.toMul.val * (ρ g)⁻¹) o = g • v.toMul.val o
  have ho' : (ρ g)⁻¹ o = o := by
    change g⁻¹ • o = o
    exact he (⟨g⁻¹,L.inv_mem hg⟩ : L)
  rw [Equiv.Perm.mul_apply,ho']
  rfl

end Linearization

section Change

variable {I : Type} [DecidableEq I] [MulAction E I] [MulAction E X]
    (F : FiveAction E B I) {x : X} {c : E} {J : Set I}

def detectedSites (y : X) (J : Set I) (Z : Type) [MulAction (stabilizer E y) Z] : Set I :=
  {i | i ∈ J ∧ ∃ (t : Klein) (a : stabilizer E y) (z : Z),
    a.val = letter F i t ∧ a • z ≠ z}

theorem detected_stable [Finite E] (y : X) (J : Set I) (Z : Type)
    [MulAction (stabilizer E y) Z] : stable F y J (detectedSites F y J Z) := by
  rintro g i ⟨hi,t,a,z,ha,hz⟩
  obtain ⟨hg,hq⟩ := remains F g
  obtain ⟨u,hu⟩ := letter_transport F hg i t
  refine ⟨quiet_stable F hq i hi,u,g.val*a*g.val⁻¹,g.val • z,?_,?_⟩
  · change g.val.val * a.val * g.val.val⁻¹ = _
    rw [ha,hu,mul_inv_cancel_right]
  rw [mul_smul,inv_smul_smul,mul_smul]
  exact fun h => hz (MulAction.injective g.val h)

theorem not_detected {y : X} (Z : Type) [MulAction (stabilizer E y) Z] {i : I}
    (hi : i ∈ J \ detectedSites F y J Z) (t : Klein) (a : stabilizer E y)
    (he : a.val = letter F i t) : ∀ z : Z, a • z = z :=
  fun z => by_contradiction fun h => hi.2 ⟨hi.1,t,a,z,he,h⟩

theorem select_point [Finite I] [Finite E] (h : Ready F x c J)
    [MulAction (stabilizer E (c • x)) Z] {r : ℕ} [Fact r.Prime] (hr : ¬2 ∣ r)
    (hc : LinearCoordinates Z (remaining F (c • x) J) r) (z : Z) :
    let A := detectedSites F (c • x) J Z
    ∃ w : Z, ∀ g : remaining F (c • x) J,
      (∀ i ∈ A, F.coeff g.val.val i = 1) → g.val • w = w →
      (∀ i ∈ A, g.val.val • i = i) ∧ g.val • z = z := by
  obtain ⟨V,_,_,_,_,e,he⟩ := hc
  let A := detectedSites F (c • x) J Z
  have hv (i : A) : ∃ (t : Klein) (a : stabilizer E (c • x)) (v : V),
      a.val = letter F i.val t ∧ a • v ≠ v := by
    obtain ⟨hi,t,a,v,ha,hm⟩ := i.property
    obtain ⟨l,hl⟩ := letter_remains F h hi t
    have ha' : a = l.val := Subtype.ext (ha.trans hl.symm)
    obtain ⟨v,rfl⟩ := e.surjective v
    refine ⟨t,a,v,ha,fun h => hm ?_⟩
    rw [← he a (ha'.symm ▸ l.property),h]
  obtain ⟨v,rfl⟩ := e.surjective z
  obtain ⟨w,hw⟩ := select_here F hr h (show A ⊆ J from fun _ hi => hi.1)
    (detected_stable F _ _ Z) hv v
  refine ⟨e w,fun g hg ha => ?_⟩
  have eh : g.val • w = w := e.injective ((he _ g.property w).trans ha)
  obtain ⟨hi,hv⟩ := hw g hg eh
  exact ⟨hi,(he _ g.property v).symm.trans (congrArg e hv)⟩

/-- If one nonidentity element of a simple subgroup has a lift in a
normal subgroup, all its elements do. -/
theorem simple_lifts {S : Type} [Group S] [IsSimpleGroup S]
    (π : E →* B) (a : S →* B) (K : Subgroup E) [K.Normal]
    (h : ∀ s, a s ∈ π.range) (t : S) (ht : t ≠ 1)
    (he : a t ∈ K.map π) : ∀ s, a s ∈ K.map π := by
  let C := (K.map π).comap a
  have hC : C.Normal := by
    constructor
    intro x hx y
    obtain ⟨u,hu,he⟩ := (show a x ∈ K.map π from hx)
    obtain ⟨v,hv⟩ := h y
    exact ⟨v * u * v⁻¹,Subgroup.Normal.conj_mem u hu v,by
      rw [map_mul,map_mul,map_inv,hv,he,map_mul,map_mul,map_inv]⟩
  rcases Subgroup.Normal.eq_bot_or_eq_top C with h₁|h₁
  · exact (ht (show t ∈ (⊥ : Subgroup S) from h₁ ▸ show t ∈ C from he)).elim
  intro s
  show s ∈ C
  rw [h₁]
  trivial

theorem retained_factor (h : Ready F x c J) (Z : Type)
    [MulAction (stabilizer E (c • x)) Z] {i : I}
    (hi : i ∈ J \ detectedSites F (c • x) J Z) (s : AltFive) :
    ∃ e : stabilizer E (c • x), F.π e.val = factor F i s ∧ ∀ z : Z, e • z = z := by
  let H := stabilizer E (c • x)
  let K := (toPermHom H Z).ker
  let π := F.π.domRestrict H
  have hs : IsSimpleGroup AltFive := alternatingGroup.isSimpleGroup (by simp)
  have hsub (u : AltFive) : factor F i u ∈ π.range := by
    obtain ⟨d,hd,he⟩ := h.available i hi.1 u
    exact ⟨⟨d,he⟩,hd⟩
  have ht : insertFour (axis 0) ≠ 1 := fun e =>
    (by decide : axis 0 ≠ 1) (insertFour_inj (e.trans (map_one _).symm))
  have hmap : factor F i (insertFour (axis 0)) ∈ K.map π := by
    let a : H := ⟨_,h.fixed i hi.1 (axis 0)⟩
    exact ⟨a,MonoidHom.mem_ker.mpr (Equiv.Perm.ext (not_detected F Z hi _ a rfl)),
      letter_proj F i _⟩
  obtain ⟨e,he,eq⟩ := simple_lifts π (factor F i) K hsub _ ht hmap s
  exact ⟨e,eq,fun z => Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp he) z⟩

end Change

section Corrections
variable [MulAction E Z]

def movingElements (T : Subgroup E) (x y : Z) := {t : E | t ∈ T ∧ t • x = y}

def transporterEquiv (T : Subgroup E) {x y : Z} (t : E) (ht : t ∈ T) (he : t • x = y) :
    (T ⊓ stabilizer E x : Subgroup E) ≃ movingElements T x y where
  toFun z := ⟨t*z.val,T.mul_mem ht z.property.1,by
    rw [mul_smul,show z.val • x = x from z.property.2,he]⟩
  invFun s := ⟨t⁻¹*s.val,T.mul_mem (T.inv_mem ht) s.property.1,
    show (t⁻¹*s.val) • x = x by rw [mul_smul,s.property.2,← he,inv_smul_smul]⟩
  left_inv z := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv s := Subtype.ext (mul_inv_cancel_left _ _)

/-- A change within a layer, centralized by every member of the given
2-group fixing both endpoints. -/
theorem commuting_change [Finite E] (T : Subgroup E) [T.Normal] (ho : ¬2 ∣ Nat.card T)
    (L : Subgroup E) (hl : IsPGroup 2 L)
    (x y : Z) (ht : ∃ t ∈ T, t • x = y) :
    ∃ t ∈ T, t • x = y ∧ ∀ g ∈ L, g • x = x → g • y = y → Commute g t := by
  obtain ⟨d,hd,he⟩ := ht
  let H := L ⊓ stabilizer E x ⊓ stabilizer E y
  have hH : IsPGroup 2 H := hl.of_injective
    (Subgroup.inclusion (show H ≤ L from (inf_le_left.trans inf_le_left)))
    (Subgroup.inclusion_injective _)
  let A := movingElements T x y
  have hc : ¬2 ∣ Nat.card A := by
    rw [← Nat.card_congr (transporterEquiv T d hd he)]
    exact fun h => ho (h.trans (Subgroup.card_dvd_of_le inf_le_left))
  have hm (g : H) (a : A) : g.val * a.val * g.val⁻¹ ∈ A := by
    have hx : g.val • x = x := g.property.1.2
    have hy : g.val • y = y := g.property.2
    refine ⟨Subgroup.Normal.conj_mem _ a.property.1 _,?_⟩
    rw [mul_smul,inv_smul_eq_iff.mpr hx.symm,mul_smul,a.property.2,hy]
  let : MulAction H A := {
    smul := fun g a => ⟨_,hm g a⟩
    one_smul a := Subtype.ext (show 1 * a.val * (1:E)⁻¹ = a.val by group)
    mul_smul g h a := Subtype.ext (show (g.val * h.val) * a.val * (g.val * h.val)⁻¹ =
      g.val * (h.val * a.val * h.val⁻¹) * g.val⁻¹ by group) }
  obtain ⟨t,ht⟩ := hH.nonempty_fixed_point_of_prime_not_dvd_card A hc
  refine ⟨t.val,t.property.1,t.property.2,fun g hg hx hy => ?_⟩
  exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (ht ⟨g,⟨hg,hx⟩,hy⟩))

end Corrections

section Fibers

variable [MulAction E Z] [MulAction E X] {r : ℕ} {π : E →* B} {T : Subgroup E}
    {q : Z → X}

/-- The fibers of q are the T-orbits. T acts there through an elementary
abelian quotient of odd characteristic r. -/
structure LayerMap (π : E →* B) (T : Subgroup E) (r : ℕ) (q : Z → X) : Prop where
  inside : T ≤ π.ker
  equivariant : ∀ (g : E) z, q (g • z) = g • q z
  orbits : ∀ z w, q z = q w ↔ ∃ t ∈ T, t • z = w
  commute : ∀ a ∈ T, ∀ b ∈ T, ∀ z : Z, a • (b • z) = b • (a • z)
  exponent : ∀ a ∈ T, ∀ z : Z, a^r • z = z

abbrev Over (q : Z → X) (x : X) := {z : Z // q z = x}

@[instance_reducible]
def overAction (d : LayerMap π T r q) (x : X) : MulAction (stabilizer E x) (Over q x) where
  smul g z := ⟨g.val • z.val,by rw [d.equivariant,z.property]; exact g.property⟩
  one_smul z := Subtype.ext (one_smul E z.val)
  mul_smul g h z := Subtype.ext (mul_smul g.val h.val z.val)

theorem over_odd (ho : ¬2 ∣ Nat.card π.ker) (d : LayerMap π T r q) (x : X) :
    ¬2 ∣ Nat.card (T.subgroupOf (stabilizer E x)) := by
  let H := stabilizer E x
  let f : T.subgroupOf H →* T :=
    H.subtype.restrict (show Set.MapsTo H.subtype (T.subgroupOf H) T from fun _ h => h)
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun t : T => t.val) he))
  exact fun h => ho ((h.trans (Subgroup.card_dvd_of_injective f hf)).trans
    (Subgroup.card_dvd_of_le d.inside))

theorem over_transitive (d : LayerMap π T r q) (x : X) :
    letI := overAction d x
    ∀ z w : Over q x, ∃ t ∈ T.subgroupOf (stabilizer E x), t • z = w := by
  intro z w
  obtain ⟨t,ht,he⟩ := (d.orbits _ _).mp (z.property.trans w.property.symm)
  have hv : t • x = x := by rw [← z.property,← d.equivariant,he,w.property,z.property]
  exact ⟨⟨t,hv⟩,ht,Subtype.ext he⟩

theorem over_linear [Finite E] [Finite Z] [T.Normal] [Fact r.Prime]
    (ho : ¬2 ∣ Nat.card π.ker) (d : LayerMap π T r q) (x : X) [Nonempty (Over q x)]
    (L : Subgroup (stabilizer E x)) (hL : IsPGroup 2 L) :
    letI := overAction d x
    LinearCoordinates (Over q x) L r := by
  let := overAction d x
  refine linearize L hL _ (over_odd ho d x) (over_transitive d x) ?_ ?_
  · intro a ha b hb z
    exact Subtype.ext (d.commute a.val ha b.val hb z.val)
  intro t ht z
  apply Subtype.ext
  change (t^r).val • z.val = z.val
  rw [Subgroup.coe_pow]
  exact d.exponent t.val ht z.val

variable {I : Type} [Finite I] [DecidableEq I] [MulAction E I] (F : FiveAction E B I)

/-- One descent step with the full invariant, including the condition
on every possible completion of the marked word. -/
theorem ready_lift [Finite E] [Finite Z] [T.Normal] [Fact r.Prime]
    (hr : ¬2 ∣ r) (d : LayerMap F.π T r q)
    (z : Z) {c : E} {J : Set I} (h : Ready F (q z) c J) :
    ∃ b : E, ∃ J' ⊆ J, Ready F z b J' := by
  let x := c • q z
  let := overAction d x
  let v : Over q x := ⟨c • z,d.equivariant c z⟩
  have : Nonempty (Over q x) := ⟨v⟩
  let L := remaining F x J
  let A := detectedSites F x J (Over q x)
  have hs : stable F x J A := detected_stable F _ _ _
  have hl : IsPGroup 2 L := remaining_two F x J
  have hc := over_linear F.odd d x L hl
  obtain ⟨w,hw⟩ := select_point F h hr hc v
  obtain ⟨t,ht,he,hcomm⟩ := commuting_change _ (over_odd F.odd d x) L hl v w
    (over_transitive d x v w)
  have e : (t.val * c) • z = w.val := by
    rw [mul_smul]
    exact congrArg Subtype.val he
  refine ⟨t.val*c,J \ A,Set.sdiff_subset,⟨?_,?_,?_,?_⟩⟩
  · rw [map_mul,show F.π t.val = 1 from d.inside ht,one_mul]
    exact h.inside
  · intro i hi u
    let g : stabilizer E x := ⟨_,h.fixed i hi.1 u⟩
    rw [e]
    exact congrArg Subtype.val (not_detected F (Over q x) hi u g rfl w)
  · intro i hi s
    obtain ⟨a,h₁,h₂⟩ := retained_factor F h (Over q x) hi s
    refine ⟨a.val,h₁,?_⟩
    rw [e]
    exact congrArg Subtype.val (h₂ w)
  intro g hg hg' p hp hp'
  rw [e] at hg'
  have hx : g • x = x := by
    rw [← w.property,← d.equivariant,hg']
  have hOld (i : I) (hi : i ∉ J) : p i = marker := hp i (fun h => hi h.1)
  obtain ⟨hquiet,hc'⟩ := h.protect g hg hx p hOld hp'
  let l : L := ⟨⟨g,hx⟩,hg,hquiet⟩
  have hpure (i : I) (hi : i ∈ A) : F.coeff g i = 1 := by
    have h₂ : g • i ∈ A := hs l i hi
    have hm := hp' i
    rw [hp i (fun h => h.2 hi),hp _ (fun h => h.2 h₂)] at hm
    exact marker_separates (mem_centralizer_singleton_iff.mp (F.coeff_mem g hg i)) hm
  have hg₁ : l.val • w = w := Subtype.ext hg'
  obtain ⟨hf,hg₂⟩ := hw l hpure hg₁
  constructor
  · intro i hi
    by_cases ha : i ∈ A
    · exact ⟨hf i ha,hpure i ha⟩
    exact hquiet i (fun h => hi ⟨h,ha⟩)
  have hc₁ : Commute g t.val := congrArg Subtype.val (hcomm l.val l.property hg₂ hg₁).eq
  exact hc₁.mul_right hc'

end Fibers

end Shift

section Tower

open scoped commutatorElement

variable {E B X I : Type} [Group E] [Group B]

theorem odd_section [Finite E] (O : Subgroup E) [O.Normal] [Group.IsSolvable O]
    (ho : ¬2 ∣ Nat.card O) (hne : O ≠ ⊥) :
    ∃ (T : Subgroup E) (_ : T.Normal) (r : ℕ),
      T < O ∧ r.Prime ∧ ¬2 ∣ r ∧ ⁅O,O⁆ ≤ T ∧ ∀ a ∈ O, a^r ∈ T := by
  have : Nontrivial O := (Subgroup.nontrivial_iff_ne_bot O).mpr hne
  let C := ⁅O,O⁆
  have hlt : C < O := by
    rw [show C = _ from (Subgroup.map_subtype_commutator O).symm]
    have h := Group.IsSolvable.commutator_lt_top_of_nontrivial O
    refine lt_of_le_of_ne (by rintro _ ⟨x,_,rfl⟩; exact x.property) ?_
    intro h'
    apply h.not_ge
    intro x _
    obtain ⟨y,hy,he⟩ := (show x.val ∈ (_root_.commutator O).map O.subtype from
      h'.symm ▸ x.property)
    exact (Subtype.ext he : y = x) ▸ hy
  let f := QuotientGroup.mk' C
  let A := O.map f
  have hc : Nat.card A ≠ 1 := by
    intro he
    have hb : A = ⊥ := Subgroup.card_eq_one.mp he
    apply hlt.not_ge
    intro x hx
    exact (QuotientGroup.eq_one_iff x).mp (show f x ∈ (⊥ : Subgroup (E ⧸ C)) from
      hb ▸ show f x ∈ A from ⟨x,hx,rfl⟩)
  have comm (x : E) (hx : x ∈ O) (y : E) (hy : y ∈ O) : Commute (f x) (f y) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have e : f ⁅x,y⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator hx hy)
    simpa only [commutatorElement_def,map_mul,map_inv] using e
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hc
  have : Fact r.Prime := ⟨hr⟩
  have hro : ¬2 ∣ r := fun h => ho ((h.trans hd).trans (O.card_map_dvd f))
  let T : Subgroup E := {
    carrier := {x | x ∈ O ∧ ∃ y ∈ O, f y ^ r = f x}
    one_mem' := ⟨O.one_mem,1,O.one_mem,by rw [map_one,one_pow]⟩
    mul_mem' := by
      rintro x y ⟨hx,a,ha,ea⟩ ⟨hy,b,hb,eb⟩
      exact ⟨O.mul_mem hx hy,a*b,O.mul_mem ha hb,by
        rw [map_mul,(comm a ha b hb).mul_pow,ea,eb,map_mul]⟩
    inv_mem' := by
      rintro x ⟨hx,a,ha,ea⟩
      exact ⟨O.inv_mem hx,a⁻¹,O.inv_mem ha,by rw [map_inv,inv_pow,ea,map_inv]⟩ }
  have hn : T.Normal := by
    constructor
    rintro x ⟨hx,a,ha,ea⟩ g
    exact ⟨Subgroup.Normal.conj_mem _ hx _,_,Subgroup.Normal.conj_mem _ ha g,by
      rw [map_mul,map_mul,map_inv,conj_pow,ea,map_mul,map_mul,map_inv]⟩
  refine ⟨T,hn,r,lt_of_le_of_ne (fun _ h => h.1) ?_,hr,hro,?_,
    fun a ha => ⟨O.pow_mem ha r,a,ha,(map_pow f a r).symm⟩⟩
  · intro eq
    have hs : Function.Surjective (fun x : A => x ^ r) := by
      rintro ⟨_,x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := (show x ∈ T from eq.symm ▸ hx).2
      exact ⟨⟨_,y,hy,rfl⟩,Subtype.ext he⟩
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' r hd
    have he : a = 1 := Finite.injective_iff_surjective.mpr hs (show a^r = 1^r by
      rw [one_pow,← ha,pow_orderOf_eq_one])
    rw [he,orderOf_one] at ha
    exact hr.ne_one ha.symm
  intro x hx
  exact ⟨hlt.le hx,1,O.one_mem,by rw [map_one,one_pow]; exact
    ((QuotientGroup.eq_one_iff x).mpr hx).symm⟩

variable [MulAction E X]

def OrbitSpace (O : Subgroup E) (X : Type) [MulAction E X] :=
  Quotient (orbitRel O X)

instance orbit_finite [Finite X] (O : Subgroup E) : Finite (OrbitSpace O X) :=
  Quotient.finite _

def atOrbit (O : Subgroup E) (x : X) : OrbitSpace O X := Quotient.mk _ x

theorem orbit_same {O : Subgroup E} {x y : X} :
    atOrbit O x = atOrbit O y ↔ ∃ t ∈ O, t • x = y := by
  change Quotient.mk (orbitRel O X) x = Quotient.mk _ y ↔ _
  rw [eq_comm,Quotient.eq,orbitRel_apply]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t.val,t.property,ht⟩
  rintro ⟨t,ht,h⟩
  exact ⟨⟨t,ht⟩,h⟩

instance orbit_action (O : Subgroup E) [O.Normal] : MulAction E (OrbitSpace O X) where
  smul g := Quotient.map (fun x => g • x) (by
    rintro x y ⟨t,ht⟩
    refine ⟨⟨g*t.val*g⁻¹,Subgroup.Normal.conj_mem _ t.property g⟩,?_⟩
    change (g*t.val*g⁻¹) • (g • y) = g • x
    rw [mul_smul,inv_smul_smul,mul_smul,show t.val • y = x from ht])
  one_smul z := Quotient.inductionOn z (fun x => congrArg (atOrbit O) (one_smul E x))
  mul_smul g h z := Quotient.inductionOn z (fun x =>
    congrArg (atOrbit O) (mul_smul g h x))

theorem orbit_move {O : Subgroup E} [O.Normal] (g : E) (x : X) :
    g • atOrbit O x = atOrbit O (g • x) := rfl

theorem orbit_fixed {O : Subgroup E} [O.Normal] {g : E} (hg : g ∈ O)
    (z : OrbitSpace O X) : g • z = z := by
  refine Quotient.inductionOn z fun x => ?_
  exact (orbit_same.mpr ⟨g,hg,rfl⟩).symm

def orbitMap {T O : Subgroup E} (h : T ≤ O) : OrbitSpace T X → OrbitSpace O X :=
  Quotient.map id (by
    rintro x y ⟨g,hg⟩
    exact ⟨⟨g.val,h g.property⟩,hg⟩)

theorem orbit_layer {π : E →* B} {O T : Subgroup E} [O.Normal] [T.Normal] {r : ℕ}
    (ht : T ≤ O) (ho : O ≤ π.ker) (hc : ⁅O,O⁆ ≤ T) (hp : ∀ a ∈ O, a^r ∈ T) :
    LayerMap π O r (orbitMap (X:=X) ht) := by
  refine ⟨ho,?_,?_,?_,?_⟩
  · intro g z
    exact Quotient.inductionOn z (fun x => rfl)
  · intro z w
    refine Quotient.inductionOn₂ z w (fun x y => ?_)
    change atOrbit O x = atOrbit O y ↔ ∃ t ∈ O, atOrbit T (t • x) = atOrbit T y
    rw [orbit_same]
    constructor
    · rintro ⟨t,hu,rfl⟩
      exact ⟨t,hu,rfl⟩
    rintro ⟨t,hu,he⟩
    obtain ⟨a,ha,e⟩ := orbit_same.mp he
    exact ⟨a*t,O.mul_mem (ht ha) hu,by rw [mul_smul,e]⟩
  · intro a ha b hb z
    have h := orbit_fixed (hc (commutator_mem_commutator ha hb)) (b • (a • z))
    rw [commutatorElement_def,mul_smul,inv_smul_smul,mul_smul,inv_smul_smul,mul_smul] at h
    exact h
  exact fun a ha z => orbit_fixed (hp a ha) z

variable [DecidableEq I] [MulAction E I] (F : FiveAction E B I)

theorem ready_bottom (x : X) {c : E} {J : Set I} (h : Ready F (atOrbit (⊥ : Subgroup E) x) c J) :
    Ready F x c J := by
  have hin : Function.Injective (atOrbit (X:=X) (⊥ : Subgroup E)) := by
    intro x y he
    obtain ⟨t,ht,rfl⟩ := orbit_same.mp he
    rw [show t = 1 from ht,one_smul]
  refine ⟨h.inside,fun i hi t => hin (h.fixed i hi t),?_,?_⟩
  · intro i hi s
    obtain ⟨e,he,ha⟩ := h.available i hi s
    exact ⟨e,he,hin ha⟩
  exact fun g hg he => h.protect g hg (congrArg (atOrbit (⊥ : Subgroup E)) he)

/-- Descent through a solvable subgroup of the odd kernel. No bound on
derived length, exponents, dimension or number of positions. -/
theorem ready_down [Finite E] [Finite I] [Finite X] (x : X) (O : Subgroup E) [O.Normal]
    [Group.IsSolvable O] (ho : O ≤ F.π.ker)
    {c : E} {J : Set I} (h : Ready F (atOrbit O x) c J) :
    ∃ b : E, ∃ J' ⊆ J, Ready F x b J' := by
  by_cases hb : O = ⊥
  · subst O
    exact ⟨c,J,Set.Subset.rfl,ready_bottom F x h⟩
  have he : ¬2 ∣ Nat.card O := fun h => F.odd (h.trans (Subgroup.card_dvd_of_le ho))
  obtain ⟨T,hT,r,hlt,hr,hr',hc,hp⟩ := odd_section O he hb
  have : Fact r.Prime := ⟨hr⟩
  have : Group.IsSolvable T := Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective hlt.le)
  obtain ⟨d,K,hK,h'⟩ := ready_lift F hr' (orbit_layer hlt.le ho hc hp) (atOrbit T x) h
  obtain ⟨b,J',hJ,h''⟩ := ready_down x T (hlt.le.trans ho) h'
  exact ⟨b,J',hJ.trans hK,h''⟩
termination_by Nat.card O
decreasing_by exact Subgroup.card_lt_of_lt hlt

end Tower

section Automorphisms

open scoped Pointwise

theorem alt_five_card : Nat.card AltFive = 60 := by
  rw [AltFive,nat_card_alternatingGroup,Nat.card_fin]
  decide

theorem inserted_card : Nat.card insertFour.range = 4 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective insertFour_inj).toEquiv,IsKleinFour.card_four]

def baseSylow : Sylow 2 AltFive :=
  (IsPGroup.of_card (show Nat.card insertFour.range = 2^2 by rw [inserted_card]; decide)).toSylow
    (by rw [fifteen_inner]; decide)

theorem normalizer_large : 4 < Nat.card (normalizer (insertFour.range : Set AltFive)) := by
  rw [← inserted_card]
  apply Subgroup.card_lt_of_lt
  refine lt_of_le_of_ne le_normalizer ?_
  have h : rotor 1 ∈ normalizer (insertFour.range : Set AltFive) := by
    apply mem_normalizer_iff.mpr
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,(mul_inv_eq_iff_eq_mul.mpr (rotor_eq 1 a)).symm⟩
    rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := (turn 1).surjective b
    rw [← mul_inv_eq_iff_eq_mul.mpr (rotor_eq 1 a)] at hb
    exact ⟨a,mul_left_cancel (mul_right_cancel hb)⟩
  intro he
  obtain ⟨t,ht⟩ := (show rotor 1 ∈ insertFour.range from he.symm ▸ h)
  have hne : ∀ a : Klein, ∃ i : Five, invol a i ≠ label 2 i := by decide
  obtain ⟨i,hi⟩ := hne t
  exact hi (congrArg (fun s : AltFive => s.val i) ht)

theorem count_five : Nat.card (Sylow 2 AltFive) ≤ 5 := by
  have hd : Nat.card (Sylow 2 AltFive) ∣ 15 := fifteen_inner ▸ Sylow.card_dvd_index baseSylow
  have h := (normalizer (insertFour.range : Set AltFive)).index_mul_card
  rw [alt_five_card] at h
  have hm : Nat.card (Sylow 2 AltFive) < 15 := by
    rw [Sylow.card_eq_index_normalizer baseSylow]
    by_contra! hl
    have hc := Nat.mul_le_mul hl normalizer_large
    change 15 * 5 ≤ (normalizer (insertFour.range : Set AltFive)).index * _ at hc
    omega
  generalize Nat.card (Sylow 2 AltFive) = k at *
  interval_cases k <;> first | decide | contradiction

def commonPoint (P : Sylow 2 AltFive) (i : Five) : Prop := ∀ x ∈ P, x.val i = i

theorem base_point (i : Five) : commonPoint baseSylow i ↔ i = 4 := by
  constructor
  · intro h
    exact (by decide : ∀ j : Five, invol (axis 0) j = j → j = 4) i
      (h _ ⟨axis 0,rfl⟩)
  rintro rfl _ ⟨t,rfl⟩
  exact (by decide : ∀ t : Klein, invol t 4 = 4) t

theorem common_moved {P : Sylow 2 AltFive} {i : Five} (h : commonPoint P i) (g : AltFive) :
    commonPoint (g • P) (g.val i) := by
  rintro _ ⟨x,hx,rfl⟩
  change (g.val * x.val * g.val⁻¹) (g.val i) = _
  change g.val (x.val (g.val.symm (g.val i))) = _
  rw [Equiv.symm_apply_apply,h _ hx]

theorem unique_common (P : Sylow 2 AltFive) : ∃! i, commonPoint P i := by
  obtain ⟨g,rfl⟩ := exists_smul_eq AltFive baseSylow P
  refine ⟨g.val 4,common_moved ((base_point 4).mpr rfl) g,fun j hj => ?_⟩
  have h := common_moved hj g⁻¹
  rw [inv_smul_smul,base_point] at h
  rw [← h]
  exact (g.val.apply_symm_apply _).symm

noncomputable def fixedFive (P : Sylow 2 AltFive) : Five :=
  (unique_common P).choose

theorem fixedFive_move (g : AltFive) (P : Sylow 2 AltFive) :
    fixedFive (g • P) = g.val (fixedFive P) :=
  ((unique_common _).choose_spec.2 _ (common_moved (unique_common P).choose_spec.1 g)).symm

theorem point_bijective : Function.Bijective fixedFive := by
  classical
  have hs : Function.Surjective fixedFive := by
    intro i
    have hbase : fixedFive baseSylow = 4 :=
      (base_point _).mp (unique_common baseSylow).choose_spec.1
    by_cases hi : i = 4
    · exact ⟨baseSylow,hbase.trans hi.symm⟩
    obtain ⟨t,ht⟩ := (by decide : ∀ i : Five, i ≠ 4 →
      ∃ t : Klein, (invol t * marker) 4 = i) i hi
    let g : AltFive := insertFour t * ⟨marker,marker_even⟩
    exact ⟨g • baseSylow,by rw [fixedFive_move,hbase]; exact ht⟩
  have hc : Nat.card (Sylow 2 AltFive) = Nat.card Five := le_antisymm
    (by rw [Nat.card_fin]; exact count_five) (Nat.card_le_card_of_surjective _ hs)
  let := Fintype.ofFinite (Sylow 2 AltFive)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,hc⟩

theorem automorphism_sylow (f : MulAut AltFive) (g : AltFive) (P : Sylow 2 AltFive) :
    f • (g • P) = f g • (f • P) := by
  apply Sylow.ext
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨_,⟨u,hu,rfl⟩,?_⟩
    change f g * f u * (f g)⁻¹ = f (g * u * g⁻¹)
    rw [map_mul,map_mul,map_inv]
  rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
  refine ⟨_,⟨u,hu,rfl⟩,?_⟩
  change f (g * u * g⁻¹) = f g * f u * (f g)⁻¹
  rw [map_mul,map_mul,map_inv]

theorem automorphism_five (f : MulAut AltFive) :
    ∃ p : SymFive, ∀ g : AltFive, (f g).val = p * g.val * p⁻¹ := by
  let e := Equiv.ofBijective fixedFive point_bijective
  let p : SymFive := (e.symm.trans (MulAction.toPerm f)).trans e
  have he (P : Sylow 2 AltFive) : p (fixedFive P) = fixedFive (f • P) := by
    change e (f • e.symm (e P)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨p,fun g => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Equiv.Perm.ext
  intro i
  obtain ⟨P,rfl⟩ := point_bijective.surjective i
  rw [Equiv.Perm.mul_apply,he,← fixedFive_move,Equiv.Perm.mul_apply,
    ← fixedFive_move,he,automorphism_sylow]

theorem alt_index {D : Subgroup AltFive} (hd : D ≠ ⊤) : 3 ≤ D.index := by
  have hlt := Subgroup.one_lt_index_of_ne_top hd
  by_contra! h
  have he : D.index = 2 := by omega
  have : IsSimpleGroup AltFive := alternatingGroup.isSimpleGroup (by simp)
  have : D.Normal := Subgroup.normal_of_index_eq_two he
  rcases Subgroup.Normal.eq_bot_or_eq_top D with h₀|h₀
  · rw [h₀,Subgroup.index_bot,alt_five_card] at he
    contradiction
  exact hd h₀

def outerRep (e : Bool) : SymFive := if e then Equiv.swap 0 1 else 1

theorem normalize_rep (p : SymFive) : ∃ (a : AltFive) (e : Bool),
    a.val * p = outerRep e := by
  by_cases h : p ∈ AltFive
  · exact ⟨⟨p⁻¹,AltFive.inv_mem h⟩,false,inv_mul_cancel p⟩
  rw [Equiv.Perm.mem_alternatingGroup] at h
  have h' := (Int.units_eq_one_or (Equiv.Perm.sign p)).resolve_left h
  have he : Equiv.swap 0 1 * p⁻¹ ∈ AltFive := by
    rw [Equiv.Perm.mem_alternatingGroup,map_mul,map_inv,h']
    simp [Equiv.Perm.sign_swap']
  exact ⟨⟨_,he⟩,true,inv_mul_cancel_right _ _⟩

theorem outer_sign (a : Bool) :
    Equiv.Perm.sign (outerRep a) = if a then -1 else 1 := by
  cases a <;> simp [outerRep,Equiv.Perm.sign_swap']

theorem outer_twist (a : Bool) (p : SymFive) :
    twisted a p = (outerRep a)⁻¹ * p * outerRep a := by
  cases a <;> simp [twisted,outerRep]

theorem common_outer {a b c d : Bool} {p q : AltFive}
    (h : (outerRep a)⁻¹ * p.val * outerRep b = (outerRep c)⁻¹ * q.val * outerRep d) :
    twisted a p.val = twisted c q.val := by
  have hp : Equiv.Perm.sign p.val = 1 := Equiv.Perm.mem_alternatingGroup.mp p.property
  have hq : Equiv.Perm.sign q.val = 1 := Equiv.Perm.mem_alternatingGroup.mp q.property
  have he := congrArg Equiv.Perm.sign h
  simp only [map_mul,map_inv,hp,hq,mul_one,outer_sign] at he
  have htest : ∀ a b c d : Bool, ((if a then -1 else 1) : ℤˣ)⁻¹ * (if b then -1 else 1) =
      (if c then -1 else 1)⁻¹ * (if d then -1 else 1) →
      ∀ i : Five, ((outerRep b)⁻¹ * outerRep a) i = ((outerRep d)⁻¹ * outerRep c) i := by
    decide
  have hs := Equiv.Perm.ext (htest a b c d he)
  rw [outer_twist,outer_twist]
  calc
    _ = ((outerRep a)⁻¹ * p.val * outerRep b) * ((outerRep b)⁻¹ * outerRep a) := by group
    _ = _ := by rw [h,hs]; group

end Automorphisms

section Coordinates

open scoped commutatorElement

theorem alt_perfect : ⁅(⊤ : Subgroup AltFive),(⊤ : Subgroup AltFive)⁆ = ⊤ := by
  have : IsSimpleGroup AltFive := alternatingGroup.isSimpleGroup (by simp)
  rcases Subgroup.Normal.eq_bot_or_eq_top ⁅(⊤ : Subgroup AltFive),(⊤ : Subgroup AltFive)⁆ with h|h
  · let a : AltFive := ⟨anchor,anchor_even⟩
    let b : AltFive := ⟨marker,marker_even⟩
    have hc : a * b = b * a := commutatorElement_eq_one_iff_mul_comm.mp
      (show ⁅a,b⁆ ∈ (⊥ : Subgroup AltFive) from h ▸
        commutator_mem_commutator (mem_top a) (mem_top b))
    have he : anchor * marker = marker * anchor := congrArg Subtype.val hc
    exact absurd (Equiv.Perm.ext_iff.mp he 4) (by decide)
  exact h

variable {H : Type} [Group H]

theorem same_projection [Finite H] {p q : H →* AltFive}
    (hq : Function.Surjective q) (h : p.ker ≤ q.ker) :
    p.ker = q.ker ∧ Function.Surjective p := by
  have hm := q.ker.index_mul_card
  rw [index_ker,MonoidHom.range_eq_top.mpr hq,card_top,alt_five_card] at hm
  have hn := p.ker.index_mul_card
  have hi : p.ker.index ≤ 60 := by
    rw [index_ker,← alt_five_card]
    exact Subgroup.card_le_card_group _
  have hk : p.ker = q.ker := by
    apply Subgroup.eq_of_le_of_card_ge h
    exact (Nat.le_of_mul_le_mul_left (by rw [hm,← hn]; exact Nat.mul_le_mul_right _ hi)
      (by decide : 0 < 60))
  refine ⟨hk,MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq _ ?_)⟩
  rw [← index_ker,hk,index_ker,MonoidHom.range_eq_top.mpr hq,card_top]

theorem relates_projection {p q : H →* AltFive} (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : p.ker = q.ker) :
    ∃ f : MulAut AltFive, ∀ x : H, f (p x) = q x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective p hp
  let k := QuotientGroup.lift p.ker q h.le
  have he (x : H) : k (e.symm (p x)) = q x := by
    change k (e.symm (e (QuotientGroup.mk x))) = _
    rw [e.symm_apply_apply]
    rfl
  let f := k.comp e.symm.toMonoidHom
  have hs : Function.Surjective f := by
    intro s
    obtain ⟨x,rfl⟩ := hq s
    exact ⟨p x,he x⟩
  exact ⟨MulEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,he⟩

theorem independent_projection [Finite H] {p q : H →* AltFive}
    (hq : Function.Surjective q) (h : p.ker ≠ q.ker) : p.ker.map q = ⊤ := by
  have : IsSimpleGroup AltFive := alternatingGroup.isSimpleGroup (by simp)
  have : (p.ker.map q).Normal := Subgroup.Normal.map inferInstance q hq
  rcases Subgroup.Normal.eq_bot_or_eq_top (p.ker.map q) with he|he
  · exact (h (same_projection hq ((Subgroup.map_eq_bot_iff _).mp he)).1).elim
  exact he

theorem independent_intersection [Finite H] {I : Type} (p : I → H →* AltFive)
    {q : H →* AltFive} (hq : Function.Surjective q) (s : Finset I)
    (h : ∀ i ∈ s, (p i).ker ≠ q.ker) :
    (⨅ i ∈ s, (p i).ker).map q = ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp [Subgroup.map_top,MonoidHom.range_eq_top.mpr hq]
  | @insert i s _ ih =>
    rw [Finset.iInf_insert]
    apply top_unique
    let K := ⨅ j ∈ s, (p j).ker
    have : K.Normal := Subgroup.normal_iInf_normal fun _ =>
      Subgroup.normal_iInf_normal fun _ => inferInstance
    have hc := Subgroup.map_mono (f:=q) (Subgroup.commutator_le_inf (p i).ker K)
    rw [Subgroup.map_commutator,independent_projection hq (h i (Finset.mem_insert_self _ _)),
      show K.map q = ⊤ from ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),alt_perfect] at hc
    exact hc

variable {I : Type} (C : Subgroup (I → AltFive))

def projection (i : I) : C →* AltFive := (Pi.evalMonoidHom _ i).comp C.subtype

def fullAt (i : I) := Function.Surjective (projection C i)
def kernelAt (i : I) := (projection C i).ker

theorem kernel_full {i j : I} (hi : fullAt C i)
    (he : kernelAt C i = kernelAt C j) [Finite I] : fullAt C j :=
  (same_projection hi he.ge).2

theorem diagonal_partner [Finite I] [DecidableEq I] {i : I}
    (hi : fullAt C i) (hs : ¬∀ x, putFive i x ∈ C) :
    ∃ j, j ≠ i ∧ kernelAt C j = kernelAt C i := by
  classical
  let := Fintype.ofFinite I
  by_contra! h
  have he := independent_intersection (projection C) hi (Finset.univ.erase i)
    (fun j hj => h j (Finset.mem_erase.mp hj).1)
  apply hs
  intro x
  obtain ⟨z,hz,he⟩ := (show x ∈ _ from he.symm ▸ (mem_top x))
  have hu : putFive i x = z.val := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa [putFive] using (show x = z.val i from he.symm)
    have h₀ : z.val j = 1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hz j)
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    simp [putFive,Pi.mulSingle_eq_of_ne hj,h₀]
  rw [hu]
  exact z.property

/-- All projections with the same kernel are put in common coordinates.
The tuple u consists of inner changes, the e record the possible outer twists. -/
def atlas (u : I → AltFive) (e : I → Bool) (i : I) := (outerRep (e i))⁻¹ * (u i).val

def inCoordinates (u : I → AltFive) (e : I → Bool) (i : I) (x : AltFive) :=
  atlas u e i * x.val * (atlas u e i)⁻¹

theorem normalize_blocks [Finite I] :
    ∃ (u : I → AltFive) (e : I → Bool), ∀ i j,
      fullAt C i → kernelAt C i = kernelAt C j → ∀ x ∈ C,
        inCoordinates u e i (x i) = inCoordinates u e j (x j) := by
  classical
  let κ : I → Set.range (kernelAt C) := fun i => ⟨_,i,rfl⟩
  let base (k : Set.range (kernelAt C)) := k.property.choose
  have hb (i : I) : kernelAt C (base (κ i)) = kernelAt C i := (κ i).property.choose_spec
  have hex (i : I) : ∃ (u : AltFive) (e : Bool), fullAt C i → ∀ x ∈ C,
      (outerRep e)⁻¹ * u.val * (x i).val * ((outerRep e)⁻¹ * u.val)⁻¹ =
        (x (base (κ i))).val := by
    by_cases hi : fullAt C i
    · have hk := kernel_full C hi (hb i).symm
      obtain ⟨f,hf⟩ := relates_projection hk hi (hb i)
      obtain ⟨p,hp⟩ := automorphism_five f
      obtain ⟨u,e,hu⟩ := normalize_rep p
      refine ⟨u,e,fun _ x hx => ?_⟩
      have he : f (x (base (κ i))) = x i := hf ⟨x,hx⟩
      rw [← he,hp,← hu]
      group
    exact ⟨1,false,fun h => (hi h).elim⟩
  choose u e he using hex
  refine ⟨u,e,fun i j hi heq x hx => ?_⟩
  have hk : κ i = κ j := Subtype.ext heq
  exact (he i hi x hx).trans ((congrArg (fun k => (x (base k)).val) hk).trans
    (he j (kernel_full C hi heq) x hx).symm)

end Coordinates

section FiberColor

variable {G I D : Type} [Group G] [Finite G] [MulAction G I] [MulAction G D]
    (q : I → D) (hq : Function.Surjective q) (he : ∀ (g : G) (i : I), q (g • i) = g • q i)

include hq he in
theorem one_fiber (hG : IsPGroup 2 G) (b : D) :
    ∃ f : I → Fin 3,
      (∀ i j, q i = b → q j = b → i ≠ j → ∃ k, q k = b ∧ f i ≠ f k) ∧
      ∀ (g : G) (a c : Fin 3), g • b = b →
        (∀ i, q i = b → f (g • i) + c = f i + a) →
        a = c ∧ ∀ i, q i = b → g • i = i := by
  classical
  let Y := {i : I // q i = b}
  let H := stabilizer G b
  let : MulAction H Y := {
    smul := fun g i => ⟨g.val • i.val,by rw [he,i.property]; exact g.property⟩
    one_smul := fun i => Subtype.ext (one_smul G i.val)
    mul_smul := fun g h i => Subtype.ext (mul_smul g.val h.val i.val) }
  obtain ⟨i₀,hi₀⟩ := hq b
  have : Nonempty Y := ⟨⟨i₀,hi₀⟩⟩
  have hH : IsPGroup 2 H := hG.of_injective H.subtype H.subtype_injective
  rcases subsingleton_or_nontrivial Y with hs|hn
  · have eq (i j : I) (hi : q i = b) (hj : q j = b) : i = j :=
      congrArg Subtype.val (hs.elim (⟨i,hi⟩ : Y) ⟨j,hj⟩)
    refine ⟨fun _ => 0,fun i j hi hj hij => (hij (eq i j hi hj)).elim,
      fun g a c hg ht => ⟨?_,fun i hi => eq _ _ (by rw [he,hi,hg]) hi⟩⟩
    exact (add_left_cancel (ht i₀ hi₀)).symm
  obtain ⟨f,⟨u,v,huv⟩,hf⟩ := nonconstant_color (X:=Y) hH
  let w (i : I) := if hi : q i = b then f ⟨i,hi⟩ else 0
  have hw (i : Y) : w i.val = f i := dite_eq_left i.property
  refine ⟨w,?_,?_⟩
  · intro i j hi hj hij
    by_cases h : w i = w u.val
    · exact ⟨v.val,v.property,by rw [h,hw,hw]; exact huv⟩
    exact ⟨u.val,u.property,h⟩
  intro g a c hg ht
  let t : H := ⟨g,hg⟩
  have h (i : Y) : f (t • i) + c = f i + a := by
    rw [← hw,← hw]
    exact ht i.val i.property
  have e := no_ternary_shift hH t f a c h
  exact ⟨e,fun i hi => congrArg Subtype.val
    (hf t (fun j => add_right_cancel (e ▸ h j : f (t • j) + c = f j + c)) ⟨i,hi⟩)⟩

theorem orbit_choice (G D : Type) [Group G] [MulAction G D] :
    ∃ (u : D → G) (r : D → D), (∀ b, u b • b = r b) ∧
      ∀ (g : G) b, r (g • b) = r b := by
  let q := Quotient.mk (orbitRel G D)
  let r (b : D) := (q b).out
  have hr (b : D) : ∃ g : G, g • b = r b := Quotient.exact (Quotient.out_eq (q b))
  choose u hu using hr
  refine ⟨u,r,hu,fun g b => ?_⟩
  exact congrArg Quotient.out (show q (g • b) = q b from Quotient.sound ⟨g,rfl⟩)

include hq he in
/-- A free coloring of the permutation image, nonconstant on
every nonsingleton fiber of an equivariant surjection. -/
theorem fiber_color (hG : IsPGroup 2 G) :
    ∃ f : I → Fin 3, (∀ g : G, (∀ i, f (g • i) = f i) → ∀ i : I, g • i = i) ∧
      ∀ i j, q i = q j → i ≠ j → ∃ k, q i = q k ∧ f i ≠ f k := by
  obtain ⟨u,r,hu,hr⟩ := orbit_choice G D
  choose w hw ht using one_fiber q hq he hG
  obtain ⟨c,hc⟩ := ternary_color (X:=D) hG
  let f (i : I) := w (r (q i)) (u (q i) • i) + c (q i)
  refine ⟨f,?_,?_⟩
  · intro g hg
    have main (b : D) : c b = c (g • b) ∧ ∀ i, q i = b → u (g • b) • (g • i) = u b • i := by
      let t := u (g • b) * g * (u b)⁻¹
      have hb : t • r b = r b := by
        rw [show t = _ from rfl,mul_smul,← hu,inv_smul_smul,mul_smul,hu,hr,hu]
      have hf (i : I) (hi : q i = b) :
          w (r b) (u (g • b) • (g • i)) + c (g • b) = w (r b) (u b • i) + c b := by
        simpa only [f,he,hi,hr] using hg i
      have heq (j : I) (hj : q j = r b) :
          w (r b) (t • j) + c (g • b) = w (r b) j + c b := by
        have ha : q ((u b)⁻¹ • j) = b := by rw [he,hj,← hu,inv_smul_smul]
        simpa only [t,mul_smul,smul_inv_smul] using hf _ ha
      obtain ⟨ha,h'⟩ := ht _ t _ _ hb heq
      refine ⟨ha,fun i hi => ?_⟩
      simpa only [t,mul_smul,inv_smul_smul] using h' (u b • i) (by rw [he,hi,hu])
    have hfix := hc g (fun b => (main b).1.symm)
    intro i
    have h := (main (q i)).2 i rfl
    rw [hfix] at h
    exact MulAction.injective _ h
  intro i j heq hne
  have hi : q (u (q i) • i) = r (q i) := by rw [he,hu]
  have hj : q (u (q i) • j) = r (q i) := by rw [he,← heq,hu]
  obtain ⟨k,hk,hcol⟩ := hw (r (q i)) _ _ hi hj ((MulAction.injective _).ne hne)
  have hm : q ((u (q i))⁻¹ • k) = q i := by rw [he,hk,← hu,inv_smul_smul]
  refine ⟨_,hm.symm,?_⟩
  simpa only [f,hm,smul_inv_smul,ne_eq,add_left_inj] using hcol

/-- Version for any invariant equivalence relation specified as equality
of the values of a map. Its codomain needs no given group action. -/
theorem partition_color (hG : IsPGroup 2 G) {Y : Type} (k : I → Y)
    (hk : ∀ (g : G) i j, k i = k j → k (g • i) = k (g • j)) :
    ∃ f : I → Fin 3, (∀ g : G, (∀ i, f (g • i) = f i) → ∀ i : I, g • i = i) ∧
      ∀ i j, k i = k j → i ≠ j → ∃ v, k i = k v ∧ f i ≠ f v := by
  let R := Setoid.ker k
  let q := Quotient.mk R
  let : MulAction G (Quotient R) := {
    smul := fun g => Quotient.map (fun i => g • i) (fun {i j} h => hk g i j h)
    one_smul := fun z => Quotient.inductionOn z (fun i => congrArg q (one_smul G i))
    mul_smul := fun g h z => Quotient.inductionOn z (fun i => congrArg q (mul_smul g h i)) }
  obtain ⟨f,hf,hn⟩ := fiber_color q Quotient.mk_surjective (fun (_ : G) _ => rfl) hG
  refine ⟨f,hf,fun i j hij hne => ?_⟩
  obtain ⟨v,hv,hc⟩ := hn i j (Quotient.sound hij) hne
  exact ⟨v,Quotient.exact hv,hc⟩

end FiberColor

section Transports

/-- For a pure action on an orbit of the direct power and a point η,
R g d means that g sends η to the translate with entry d i at g • i.
The transporter may have more than one representative. -/
structure Transports (G I : Type) [Group G] [MulAction G I] where
  R : G → (I → AltFive) → Prop
  total : ∀ g, ∃ d, R g d
  one : R 1 1
  mult : ∀ {g h d e}, R g d → R h e → R (g*h) (fun i => e i * d (h • i))
  inv : ∀ {g d}, R g d → R g⁻¹ (fun i => (d (g⁻¹ • i))⁻¹)

variable {G I : Type} [Group G] [MulAction G I] (T : Transports G I)

def reference : Subgroup (I → AltFive) where
  carrier := {x | T.R 1 x}
  one_mem' := T.one
  mul_mem' := by
    intro x y hx hy
    change T.R 1 (fun i => x i * y i)
    simpa only [one_mul,one_smul] using T.mult (h:=1) (g:=1) (e:=x) (d:=y) hy hx
  inv_mem' := by
    intro x hx
    change T.R 1 (fun i => (x i)⁻¹)
    simpa only [inv_one,one_smul] using T.inv (g:=1) (d:=x) hx

theorem transported {g : G} {d x : I → AltFive} (hd : T.R g d)
    (hx : x ∈ reference T) : ∃ y ∈ reference T,
      ∀ i, y (g • i) = (d i)⁻¹ * x i * d i := by
  have h := T.mult hd (T.mult (show T.R 1 x from hx) (T.inv hd))
  rw [one_mul,mul_inv_cancel] at h
  exact ⟨_,h,fun i => by simp only [inv_smul_smul]⟩

theorem transported_back {g : G} {d y : I → AltFive} (hd : T.R g d)
    (hy : y ∈ reference T) : ∃ x ∈ reference T,
      ∀ i, x i = d i * y (g • i) * (d i)⁻¹ := by
  obtain ⟨x,hx,he⟩ := transported T (T.inv hd) hy
  exact ⟨x,hx,fun i => by simpa only [inv_smul_smul,inv_inv] using he (g • i)⟩

theorem kernel_eq_iff (C : Subgroup (I → AltFive)) (i j : I) :
    kernelAt C i = kernelAt C j ↔ ∀ x ∈ C, (x i = 1 ↔ x j = 1) := by
  constructor
  · intro h x hx
    change (⟨x,hx⟩ : C) ∈ kernelAt C i ↔ (⟨x,hx⟩ : C) ∈ kernelAt C j
    rw [h]
  intro h
  exact SetLike.ext fun x => h x.val x.property

theorem kernel_moves (g : G) (i j : I) (h : kernelAt (reference T) i = kernelAt (reference T) j) :
    kernelAt (reference T) (g • i) = kernelAt (reference T) (g • j) := by
  obtain ⟨d,hd⟩ := T.total g
  rw [kernel_eq_iff] at h ⊢
  intro y hy
  obtain ⟨x,hx,he⟩ := transported_back T hd hy
  simpa only [he,conj_eq_one_iff] using h x hx

theorem full_moves (g : G) {i : I} (h : fullAt (reference T) i) :
    fullAt (reference T) (g • i) := by
  obtain ⟨d,hd⟩ := T.total g
  intro s
  obtain ⟨x,hx⟩ := h (d i * s * (d i)⁻¹)
  obtain ⟨y,hy,he⟩ := transported T hd x.property
  refine ⟨⟨y,hy⟩,(he i).trans ?_⟩
  rw [show x.val i = _ from hx]
  group

def loops (i : I) : Subgroup AltFive where
  carrier := {s | ∃ g : G, ∃ d, T.R g d ∧ g • i = i ∧ d i = s}
  one_mem' := ⟨1,1,T.one,one_smul _ _,rfl⟩
  mul_mem' := by
    rintro x y ⟨g,d,hd,hg,rfl⟩ ⟨h,e,he,hh,rfl⟩
    exact ⟨h*g,_,T.mult he hd,by rw [mul_smul,hg,hh],by rw [hg]⟩
  inv_mem' := by
    rintro x ⟨g,d,hd,hg,rfl⟩
    have h := inv_smul_eq_iff.mpr hg.symm
    exact ⟨g⁻¹,_,T.inv hd,h,by rw [h]⟩

theorem repeated {g : G} {d : I → AltFive} {i : I} (hd : T.R g d) (hg : g • i = i)
    (n : ℕ) : ∃ e, T.R (g^n) e ∧ e i = d i ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨1,T.one,rfl⟩
  | succ n ih =>
    obtain ⟨e,he,hi⟩ := ih
    rw [pow_succ,pow_succ']
    exact ⟨_,T.mult he hd,by rw [hg,hi]⟩

theorem loops_proper [Finite G] (hG : IsPGroup 2 G) {i : I}
    (hi : ¬fullAt (reference T) i) : loops T i ≠ ⊤ := by
  intro h
  let p := projection (reference T) i
  have hs (x : AltFive) := (show x ∈ loops T i from h.symm ▸ mem_top x)
  have : p.range.Normal := by
    constructor
    rintro _ ⟨x,rfl⟩ y
    obtain ⟨g,d,hd,hg,h₁⟩ := hs y
    obtain ⟨z,hz,he⟩ := transported_back T hd x.property
    refine ⟨⟨z,hz⟩,?_⟩
    change z i = y * x.val i * y⁻¹
    simpa only [hg,h₁] using he i
  have : IsSimpleGroup AltFive := alternatingGroup.isSimpleGroup (by simp)
  have hb : p.range = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top p.range).resolve_right
    (fun h => hi (MonoidHom.range_eq_top.mp h))
  have ht : IsPGroup 2 AltFive := by
    intro s
    obtain ⟨g,d,hd,hg,rfl⟩ := hs s
    obtain ⟨k,hk⟩ := hG g
    obtain ⟨e,he,he'⟩ := repeated T hd hg (2^k)
    rw [hk] at he
    exact ⟨k,show d i ^ (2^k) ∈ (⊥ : Subgroup AltFive) from
      hb ▸ show d i ^ (2^k) ∈ p.range from ⟨⟨e,he⟩,he'⟩⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp ht
  rw [alt_five_card] at hk
  exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow
    (show 3 ∣ 2 ^ k by rw [← hk]; decide))

theorem loop_compare {i j b : I} {g v w : G} (hg : g • i = j)
    (hv : v • i = b) (hw : w • j = b) {d a t : I → AltFive}
    (hd : T.R g d) (ha : T.R v a) (ht : T.R w t) :
    (a i)⁻¹ * d i * t j ∈ loops T b := by
  have he := inv_smul_eq_iff.mpr hv.symm
  refine ⟨w*(g*v⁻¹),_,T.mult ht (T.mult hd (T.inv ha)),?_,?_⟩
  · rw [mul_smul,mul_smul,he,hg,hw]
  rw [mul_smul,he,hg]

theorem coset_labels (D : Subgroup AltFive) :
    ∃ f : Fin 3 → AltFive, ∀ a b, D ≠ ⊤ → (f a)⁻¹ * f b ∈ D → a = b := by
  classical
  by_cases hd : D = ⊤
  · exact ⟨1,fun _ _ h => (h hd).elim⟩
  let := Fintype.ofFinite (AltFive ⧸ D)
  have hc : Fintype.card (Fin 3) ≤ Fintype.card (AltFive ⧸ D) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card]
    exact alt_index hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun a => (f a).out,fun a b _ h => f.injective ?_⟩
  exact (Quotient.out_eq (f a)).symm.trans
    ((QuotientGroup.eq.mpr h).trans (Quotient.out_eq (f b)))

theorem proper_labels [Finite G] (hG : IsPGroup 2 G) (f : I → Fin 3) :
    ∃ n : I → AltFive, ∀ (g : G) d, T.R g d → ∀ i, ¬fullAt (reference T) i →
      d i = (n i)⁻¹ * n (g • i) → f (g • i) = f i := by
  obtain ⟨u,r,hu,hr⟩ := orbit_choice G I
  choose a ha using fun i => T.total (u i)
  choose s hs using fun i => coset_labels (loops T i)
  let n (i : I) := s (r i) (f i) * (a i i)⁻¹
  refine ⟨n,fun g d hd i hi e => ?_⟩
  have h₀ : ¬fullAt (reference T) (r i) := by
    intro h
    apply hi
    have h' := full_moves T (u i)⁻¹ h
    rwa [← hu,inv_smul_smul] at h'
  have h₁ := loop_compare T rfl (hu i) ((hu _).trans (hr g i)) hd (ha i) (ha (g • i))
  apply Eq.symm
  apply hs (r i) _ _ (loops_proper T hG h₀)
  have he : (a i i)⁻¹ * d i * a (g • i) (g • i) =
      (s (r i) (f i))⁻¹ * s (r i) (f (g • i)) := by
    rw [e]
    unfold n
    rw [hr]
    group
  exact he ▸ h₁

variable (u : I → AltFive) (e : I → Bool)

def aligned : Prop := ∀ i j, fullAt (reference T) i →
    kernelAt (reference T) i = kernelAt (reference T) j → ∀ x ∈ reference T,
      inCoordinates u e i (x i) = inCoordinates u e j (x j)

def parameter (g : G) (d : I → AltFive) (i : I) :=
    atlas u e i * (d i).val * (atlas u e (g • i))⁻¹

theorem change_coordinates {g : G} {d x y : I → AltFive}
    (h : ∀ i, y (g • i) = (d i)⁻¹ * x i * d i) (i : I) :
    (parameter u e g d i)⁻¹ * inCoordinates u e i (x i) * ((parameter u e g d i)⁻¹)⁻¹ =
      inCoordinates u e (g • i) (y (g • i)) := by
  rw [h]
  unfold parameter inCoordinates
  simp only [Subgroup.coe_mul,Subgroup.coe_inv]
  group

theorem coordinates_surjective {i : I} (hi : fullAt (reference T) i) (s : AltFive) :
    ∃ x ∈ reference T, inCoordinates u e i (x i) = s.val := by
  let f : MulAut AltFive := MulAut.conjNormal (atlas u e i)
  obtain ⟨t,ht⟩ := f.surjective s
  obtain ⟨x,hx⟩ := hi t
  exact ⟨x.val,x.property,congrArg Subtype.val ((congrArg f hx).trans ht)⟩

theorem common_parameter (ha : aligned T u e) {g : G} {d : I → AltFive}
    (hd : T.R g d) {i j : I} (hi : fullAt (reference T) i)
    (hk : kernelAt (reference T) i = kernelAt (reference T) j) :
    parameter u e g d i = parameter u e g d j := by
  apply inv_injective
  apply coefficient_unique
  intro s
  obtain ⟨x,hx,h₁⟩ := coordinates_surjective T u e hi s
  obtain ⟨y,hy,he⟩ := transported T hd hx
  have h₂ := ha i j hi hk x hx
  have h₃ := ha _ _ (full_moves T g hi) (kernel_moves T g i j hk) y hy
  rw [← h₁,change_coordinates u e he i,h₂,change_coordinates u e he j,h₃]

def asLabel (a : Fin 3) : AltFive := ⟨label a,label_even a⟩

theorem parameter_value {g : G} {d : I → AltFive} {f : I → Fin 3} {i : I}
    (hd : d i = (asLabel (f i) * u i)⁻¹ * (asLabel (f (g • i)) * u (g • i))) :
    parameter u e g d i =
      (outerRep (e i))⁻¹ * ((asLabel (f i))⁻¹ * asLabel (f (g • i))).val * outerRep (e (g • i)) := by
  unfold parameter atlas
  rw [hd]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv]
  group

theorem full_labels [Finite I] (ha : aligned T u e) {g : G} {d : I → AltFive}
    (hd : T.R g d) (f : I → Fin 3)
    (he : ∀ i, fullAt (reference T) i →
      d i = (asLabel (f i) * u i)⁻¹ * (asLabel (f (g • i)) * u (g • i)))
    {i j : I} (hi : fullAt (reference T) i)
    (hk : kernelAt (reference T) i = kernelAt (reference T) j) (hn : f i ≠ f j) :
    f (g • i) = f i := by
  have h := common_parameter T u e ha hd hi hk
  rw [parameter_value u e (he i hi),parameter_value u e (he j (kernel_full _ hi hk))] at h
  have heq : ratio (f i) (f (g • i)) (e i) = ratio (f j) (f (g • j)) (e j) :=
    common_outer h
  exact (label_disjoint _ _ _ _ _ _ hn (Equiv.Perm.ext_iff.mp heq)).symm

/-- Separation of every active coordinate, including the case of
proper projections linked in an arbitrary subdirect product. -/
theorem separate_positions [Finite I] [DecidableEq I] [Finite G] (hG : IsPGroup 2 G)
    (h : ∀ i, ¬∀ x, putFive i x ∈ reference T) :
    ∃ n : I → AltFive, ∀ g : G,
      T.R g (fun i => (n i)⁻¹ * n (g • i)) → ∀ i : I, g • i = i := by
  classical
  let C := reference T
  obtain ⟨f,hf,hn⟩ := partition_color hG (kernelAt C) (kernel_moves T)
  obtain ⟨u,e,ha⟩ := normalize_blocks C
  obtain ⟨b,hb⟩ := proper_labels T hG f
  let n (i : I) := if fullAt C i then asLabel (f i) * u i else b i
  refine ⟨n,fun g hd => hf g (fun i => ?_)⟩
  by_cases hi : fullAt C i
  · obtain ⟨j,hj,hk⟩ := diagonal_partner C hi (h i)
    obtain ⟨k,hk',hne⟩ := hn i j hk.symm (Ne.symm hj)
    refine full_labels T u e ha hd f ?_ hi hk' hne
    intro t ht
    rw [show n t = _ from ite_eq_left ht,show n (g • t) = _ from
      ite_eq_left (full_moves T g ht)]
  have hg : ¬fullAt C (g • i) := by
    intro hx
    have hy := full_moves T g⁻¹ hx
    rw [inv_smul_smul] at hy
    exact hi hy
  refine hb g _ hd i hi ?_
  simp only [n,ite_eq_right hi,ite_eq_right hg]

end Transports

section TopOrbit

variable {E B I Y : Type} [Group E] [Group B] [DecidableEq I] [MulAction E I]
    (F : FiveAction E B I)

def pushFive (g : E) : (I → AltFive) →* (I → AltFive) where
  toFun n i := MulAut.conjNormal (F.coeff g (g⁻¹ • i)) (n (g⁻¹ • i))
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem push_here (g : E) (n : I → AltFive) (i : I) :
    pushFive F g n (g • i) = MulAut.conjNormal (F.coeff g i) (n i) := by
  simp [pushFive]

theorem push_factor (g : E) (i : I) (x : AltFive) :
    pushFive F g (putFive i x) =
      putFive (g • i) (MulAut.conjNormal (F.coeff g i) x) := by
  funext k
  obtain ⟨j,rfl⟩ := MulAction.surjective g k
  rw [push_here]
  by_cases h : j = i
  · simp [h,putFive]
  simp [putFive,Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne ((MulAction.injective g).ne h)]

theorem push_equation [Finite I] {g : E} (hg : g ∈ F.L) (n : I → AltFive) :
    F.π g * F.N n = F.N (pushFive F g n) * F.π g := by
  rw [← mul_inv_eq_iff_eq_mul]
  let a := (MulAut.conj (F.π g)).toMonoidHom.comp F.N
  let b := F.N.comp (pushFive F g)
  change n ∈ MonoidHom.eqLocus a b
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  let s := n i
  change F.π g * F.N (putFive i s) * (F.π g)⁻¹ = F.N (pushFive F g (putFive i s))
  obtain ⟨t,ht,he⟩ := factor_rule F hg i s
  rw [push_factor,show MulAut.conjNormal (F.coeff g i) s = t from Subtype.ext ht,
    mul_inv_eq_iff_eq_mul]
  exact he

variable [MulAction B Y]

def inactive (y : Y) : Set I := {i | ∀ s : AltFive, factor F i s • y = y}

def atReference (y : Y) (g : E) (n : I → AltFive) := F.π g • y = F.N n • y

theorem inactive_translate (n : I → AltFive) (y : Y) (i : I) (hi : i ∈ inactive F y) :
    i ∈ inactive F (F.N n • y) := by
  intro s
  let t := (n i)⁻¹ * s * n i
  have he := conjugate_factor F n i t
  rw [show n i * t * (n i)⁻¹ = s by unfold t; group] at he
  rw [← mul_smul,← he,mul_smul,hi t]

theorem inactive_moves {g : E} (hg : g ∈ F.L) (y : Y) (i : I) (hi : i ∈ inactive F y) :
    g • i ∈ inactive F (F.π g • y) := by
  intro s
  obtain ⟨t,rfl⟩ := (MulAut.conjNormal (F.coeff g i)).surjective s
  obtain ⟨u,hu,he⟩ := factor_rule F hg i t
  rw [show MulAut.conjNormal _ t = u from Subtype.ext hu,← mul_smul,← he,mul_smul,hi t]

theorem active_moves {y : Y} {g : E} (hg : g ∈ F.L) {n : I → AltFive}
    (h : atReference F y g n) {i : I} (hi : i ∉ inactive F y) : g • i ∉ inactive F y := by
  intro hh
  have h₁ := inactive_translate F n y _ hh
  rw [← show F.π g • y = F.N n • y from h] at h₁
  have h₂ := inactive_moves F (F.L.inv_mem hg) _ _ h₁
  rw [map_inv,inv_smul_smul,inv_smul_smul] at h₂
  exact hi h₂

variable [Finite I]

theorem active_determines {y : Y} {n m : I → AltFive}
    (h : ∀ i ∉ inactive F y, n i = m i) : F.N n • y = F.N m • y := by
  have hx : F.N (m⁻¹*n) ∈ stabilizer B y := by
    change (m⁻¹*n) ∈ (stabilizer B y).comap F.N
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    by_cases hi : i ∈ inactive F y
    · exact hi ((m⁻¹*n) i)
    rw [Pi.mul_apply,Pi.inv_apply,h i hi,inv_mul_cancel,Pi.mulSingle_one]
    exact one_mem _
  have he : F.N (m⁻¹*n) • y = y := hx
  rw [map_mul,map_inv,mul_smul,inv_smul_eq_iff] at he
  exact he

theorem reference_mul {y : Y} {g h : E} {n m : I → AltFive} (hg : g ∈ F.L)
    (hn : atReference F y g n) (hm : atReference F y h m) :
    atReference F y (g*h) (pushFive F g m * n) := by
  unfold atReference at *
  rw [map_mul,mul_smul,hm,← mul_smul,push_equation F hg,mul_smul,hn,map_mul,mul_smul]

theorem reference_inverse {y : Y} {g : E} {n : I → AltFive} (hg : g ∈ F.L)
    (hn : atReference F y g n) : atReference F y g⁻¹ (pushFive F g⁻¹ n⁻¹) := by
  have h₁ : y = F.N n⁻¹ • (F.π g • y) := by rw [show _ = _ from hn,map_inv,inv_smul_smul]
  unfold atReference
  calc
    _ = F.π g⁻¹ • (F.N n⁻¹ • (F.π g • y)) := congrArg (F.π g⁻¹ • ·) h₁
    _ = _ := by rw [← mul_smul,push_equation F (F.L.inv_mem hg),mul_smul,map_inv F.π,inv_smul_smul]

def pureAt (y : Y) (g : E) := ∀ i ∉ inactive F y, F.coeff g i = 1

def referenceGroup (y : Y) : Subgroup E where
  carrier := {g | g ∈ F.L ∧ pureAt F y g ∧ ∃ n, atReference F y g n}
  one_mem' := ⟨F.L.one_mem,fun i _ => coeff_one F i,1,by simp [atReference]⟩
  mul_mem' := by
    rintro g h ⟨hg,pg,n,hn⟩ ⟨hh,ph,m,hm⟩
    refine ⟨F.L.mul_mem hg hh,fun i hi => ?_,_,reference_mul F hg hn hm⟩
    rw [coeff_mul F hg hh,ph i hi,pg _ (active_moves F hh hm hi),one_mul]
  inv_mem' := by
    rintro g ⟨hg,pg,n,hn⟩
    have he := reference_inverse F hg hn
    refine ⟨F.L.inv_mem hg,fun i hi => ?_,_,he⟩
    have e := coeff_inv F hg (g⁻¹ • i)
    rwa [smul_inv_smul,pg _ (active_moves F (F.L.inv_mem hg) he hi),inv_one] at e

abbrev Active (y : Y) := ↥((inactive F y)ᶜ : Set I)

@[instance_reducible]
def topPerm (y : Y) : MulAction (referenceGroup F y) (Active F y) where
  smul g i := ⟨g.val • i.val,active_moves F g.property.1 g.property.2.2.choose_spec i.property⟩
  one_smul i := Subtype.ext (one_smul E i.val)
  mul_smul g h i := Subtype.ext (mul_smul g.val h.val i.val)

theorem top_pure (y : Y) (g : referenceGroup F y) (i : Active F y) (n : I → AltFive) :
    letI := topPerm F y
    pushFive F g.val n (g • i).val = n i.val := by
  change pushFive F g.val n (g.val • i.val) = _
  rw [push_here,g.property.2.1 _ i.property]
  simp

def topTransports (y : Y) :
    letI := topPerm F y
    Transports (referenceGroup F y) (Active F y) := by
  let := topPerm F y
  refine {
    R := fun g d => ∃ n, atReference F y g.val n ∧ ∀ i : Active F y, n (g • i).val = d i
    total := fun g => ?_
    one := ⟨1,by simp [atReference],fun _ => rfl⟩
    mult := ?_
    inv := ?_ }
  · obtain ⟨n,hn⟩ := g.property.2.2
    exact ⟨_,n,hn,fun i => rfl⟩
  · rintro g h d e ⟨n,hn,ed⟩ ⟨m,hm,ee⟩
    refine ⟨_,reference_mul F g.property.1 hn hm,fun i => ?_⟩
    rw [mul_smul,Pi.mul_apply,top_pure,ee,ed]
  rintro g d ⟨n,hn,e⟩
  refine ⟨_,reference_inverse F g.property.1 hn,fun i => ?_⟩
  simp only [← Subgroup.coe_inv,top_pure,Pi.inv_apply,← e,smul_inv_smul]

theorem active_not_whole (y : Y) :
    letI := topPerm F y
    ∀ i : Active F y, ¬∀ s, putFive i s ∈ reference (topTransports F y) := by
  let := topPerm F y
  intro i hi
  apply i.property
  intro s
  obtain ⟨n,hn,he⟩ := hi s
  change F.π 1 • y = F.N n • y at hn
  rw [map_one,one_smul] at hn
  change F.N (putFive i.val s) • y = y
  refine (active_determines F ?_).trans hn.symm
  intro j hj
  have h := he (⟨j,hj⟩ : Active F y)
  rw [one_smul] at h
  have h' := extend_here (⟨j,hj⟩ : Active F y) (putFive i s)
  rw [putFive,MonoidHom.mulSingle_apply,extend_single] at h'
  exact h'.trans h.symm

theorem top_test {y : Y} {g : E} (hg : g ∈ F.L) {n : I → AltFive}
    (hx : F.π g • (F.N n • y) = F.N n • y) :
    atReference F y g ((pushFive F g n)⁻¹ * n) := by
  rw [← mul_smul,push_equation F hg,mul_smul] at hx
  unfold atReference
  rw [map_mul,map_inv,mul_smul,eq_inv_smul_iff]
  exact hx

theorem mark_pure {y : Y} {g : E} (hg : g ∈ F.L) {n : I → AltFive}
    (hx : F.π g • (F.N n • y) = F.N n • y)
    {w : I → SymFive} (hm : ∀ i ∉ inactive F y, w i = marker) (hw : Retains F g w) :
    g ∈ referenceGroup F y := by
  have h := top_test F hg hx
  refine ⟨hg,fun i hi => ?_,_,h⟩
  have he := hw i
  rw [hm i hi,hm _ (active_moves F hg h hi)] at he
  exact marker_separates (mem_centralizer_singleton_iff.mp (F.coeff_mem g hg i)) he

theorem top_separation [Finite E] (y : Y) :
    ∃ a : Active F y → AltFive, ∀ g : E, g ∈ referenceGroup F y →
      F.π g • (F.N (extendSites (inactive F y)ᶜ a) • y) = F.N (extendSites (inactive F y)ᶜ a) • y →
        Quiet F g (inactive F y) := by
  let := topPerm F y
  have ht : IsPGroup 2 (referenceGroup F y) :=
    F.two.of_injective (Subgroup.inclusion (show referenceGroup F y ≤ F.L from fun _ h => h.1))
      (Subgroup.inclusion_injective _)
  obtain ⟨a,ha⟩ := separate_positions (topTransports F y) ht (active_not_whole F y)
  let n := extendSites (inactive F y)ᶜ a
  refine ⟨a,fun g hg hx i hi => ?_⟩
  let t : referenceGroup F y := ⟨g,hg⟩
  refine ⟨?_,hg.2.1 i hi⟩
  have he : (topTransports F y).R t (fun j => (a j)⁻¹ * a (t • j)) := by
    refine ⟨_,top_test F hg.1 hx,fun j => ?_⟩
    change ((pushFive F t.val n)⁻¹ * n) (t • j).val = _
    rw [Pi.mul_apply,Pi.inv_apply,top_pure]
    exact congrArg₂ (· * ·) (congrArg Inv.inv (extend_here j a)) (extend_here (t • j) a)
  exact congrArg Subtype.val (ha t he ⟨i,hi⟩)

theorem quiet_centralizes {g : E} (hg : g ∈ F.L) {J : Set I} (hq : Quiet F g J)
    (a : (Jᶜ : Set I) → AltFive) :
    F.π g * F.N (extendSites Jᶜ a) = F.N (extendSites Jᶜ a) * F.π g := by
  have h (i : I) (hi : i ∉ J) (s : AltFive) :
      factor F i s ∈ centralizer ({F.π g} : Set B) := by
    obtain ⟨t,ht,he⟩ := factor_rule F hg i s
    obtain ⟨eg,ec⟩ := hq i hi
    rw [ec,one_mul,inv_one,mul_one] at ht
    rw [eg,← show s = t from Subtype.ext ht] at he
    exact mem_centralizer_singleton_iff.mpr he.symm
  exact (mem_centralizer_singleton_iff.mp (extend_five F _ (A:=Jᶜ) h a)).symm

theorem initial_ready [Finite E] [MulAction E Y] (hs : Function.Surjective F.π)
    (hl : ∀ (g : E) (z : Y), g • z = F.π g • z) (y : Y) :
    ∃ c, Ready F y c (inactive F y) := by
  obtain ⟨a,ha⟩ := top_separation F y
  let n := extendSites (inactive F y)ᶜ a
  obtain ⟨d,hd⟩ := hs (F.N n)
  obtain ⟨c,hc,hrel⟩ := lift_relations F.π F.odd F.L.subtype F.two d
  have he : c • y = F.N n • y := by rw [hl,hc,hd]
  refine ⟨c,⟨n,(hc.trans hd).symm⟩,?_,?_,?_⟩
  · intro i hi t
    rw [he,hl,letter_proj]
    exact inactive_translate F n y i hi _
  · intro i hi s
    obtain ⟨e,h₁⟩ := hs (factor F i s)
    exact ⟨e,h₁,by rw [he,hl,h₁]; exact inactive_translate F n y i hi s⟩
  intro g hg hx w hw hw'
  rw [he,hl] at hx
  have hq := ha g (mark_pure F hg hx hw hw') hx
  exact ⟨hq,hrel ⟨g,hg⟩ ⟨g,hg⟩ (by rw [hd]; exact quiet_centralizes F hg hq a)⟩

variable {Z : Type} [MulAction E Z]

theorem same_above {π : E →* B} {g h : E} (e : π g = π h) (x : OrbitSpace π.ker Z) :
    g • x = h • x := by
  have he : h⁻¹ * g ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  rw [← inv_smul_eq_iff,← mul_smul]
  exact orbit_fixed he x

theorem factors_above {π : E →* B} (hs : Function.Surjective π) :
    ∃ _ : MulAction B (OrbitSpace π.ker Z),
      ∀ (g : E) (x : OrbitSpace π.ker Z), g • x = π g • x := by
  choose s h using hs
  let act : MulAction B (OrbitSpace π.ker Z) := {
    smul := fun b x => s b • x
    one_smul := fun x => (same_above ((h 1).trans (map_one π).symm) x).trans (one_smul E x)
    mul_smul := fun a b x => (same_above
      (show π (s (a*b)) = π (s a * s b) by rw [h,map_mul,h,h]) x).trans
        (mul_smul (s a) (s b) x) }
  exact ⟨act,fun g x => same_above (h (π g)).symm x⟩

theorem ready_action [Finite E] [Finite Z] [Group.IsSolvable F.π.ker]
    (hs : Function.Surjective F.π) (x : Z) : ∃ c J, Ready F x c J := by
  obtain ⟨_,hl⟩ := factors_above (Z:=Z) hs
  obtain ⟨c,hc⟩ := initial_ready F hs hl (atOrbit F.π.ker x)
  obtain ⟨b,J,_,hb⟩ := ready_down F x _ le_rfl hc
  exact ⟨b,J,hb⟩

/-- The point-and-word replacement (158), for a normalized direct power.
The kernel is explicitly assumed solvable here. In the application this
follows from odd order by the odd-order theorem. -/
theorem regularize [Finite E] [Finite Z] [Group.IsSolvable F.π.ker]
    (hs : Function.Surjective F.π) (x : Z) (w : I → SymFive) (hl : ∀ i, legal (w i))
    (hb : ∀ u, F.U u • x = x → Retains F (F.U u) w → F.U u = 1) :
    ∃ (c : E) (v : I → SymFive), F.π c ∈ F.N.range ∧
      (∀ i, legal (v i) ∧ RegularLetter (v i)) ∧
      (∀ u, Retains F (F.U u) v → F.U u = 1) ∧
      ∀ g ∈ F.L, g • (c • x) = c • x → Retains F g v → g • x = x ∧ Retains F g w := by
  obtain ⟨c,J,h⟩ := ready_action F hs x
  obtain ⟨v,hv,h₁,h₂⟩ := finish_word F x w hl hb h
  exact ⟨c,v,h.inside,hv,h₁,h₂⟩

end TopOrbit

section Frames

variable {I : Type}

section SingleFactor

variable [DecidableEq I]

theorem five_injective {p : AltFive →* AltFive} {s : AltFive}
    (h : p s ≠ 1) : Function.Injective p := by
  have : IsSimpleGroup AltFive := alternatingGroup.isSimpleGroup (by simp)
  refine (MonoidHom.ker_eq_bot_iff _).mp ?_
  exact (Subgroup.Normal.eq_bot_or_eq_top p.ker).resolve_right
    (fun he => h (show s ∈ p.ker from he.symm ▸ mem_top s))

theorem single_conjugate (x : I → AltFive) (i : I) (s : AltFive) :
    x * putFive i s = putFive i (x i * s * (x i)⁻¹) * x := by
  funext j
  by_cases e : j = i
  · simp [e,putFive]
  simp [putFive,Pi.mulSingle_eq_of_ne e]

theorem off_image (e : MulAut (I → AltFive)) (i j : I)
    (h : Function.Injective (fun s => e (putFive i s) j)) (k : I) (hk : k ≠ j)
    (s : AltFive) : e (putFive i s) k = 1 := by
  apply Subtype.ext
  refine coefficient_unique _ _ (fun t => ?_)
  obtain ⟨x,hx⟩ := e.surjective (putFive k t)
  have he := congrArg e (single_conjugate x i s)
  rw [map_mul,map_mul,hx] at he
  have ha : s = x i * s * (x i)⁻¹ := by
    apply h
    simpa [putFive,Pi.mulSingle_eq_of_ne (Ne.symm hk)] using congrFun he j
  rw [← ha] at he
  have hc : t * e (putFive i s) k = e (putFive i s) k * t := by
    simpa [putFive] using congrFun he k
  change (e (putFive i s) k).val * t.val * (e (putFive i s) k).val⁻¹ =
    (1 : SymFive) * t.val * (1 : SymFive)⁻¹
  rw [one_mul,inv_one,mul_one,mul_inv_eq_iff_eq_mul]
  exact congrArg Subtype.val hc.symm

theorem automorphism_factor (e : MulAut (I → AltFive)) (i : I) :
    ∃ (j : I) (c : SymFive), ∀ s : AltFive,
      e (putFive i s) = putFive j (MulAut.conjNormal c s) := by
  let a : AltFive := ⟨anchor,anchor_even⟩
  have h : ∃ j, e (putFive i a) j ≠ 1 := by
    by_contra! h
    have ha := put_inj i (e.injective (show e (putFive i a) = e (putFive i 1) by
      rw [map_one,map_one]; exact funext h))
    exact absurd (congrArg (fun s : AltFive => s.val 0) ha) (by decide)
  obtain ⟨j,hj⟩ := h
  let p := (Pi.evalMonoidHom (fun _ : I => AltFive) j).comp (e.toMonoidHom.comp (putFive i))
  have hp := five_injective (p:=p) (s:=a) hj
  let f := MulEquiv.ofBijective p ⟨hp,Finite.injective_iff_surjective.mp hp⟩
  obtain ⟨c,hc⟩ := automorphism_five f
  refine ⟨j,c,fun s => funext fun k => ?_⟩
  by_cases hk : k = j
  · subst k
    have hv : e (putFive i s) j = MulAut.conjNormal c s := Subtype.ext (hc s)
    rw [hv]
    simp [putFive]
  rw [off_image e i j hp k hk]
  simp [putFive,Pi.mulSingle_eq_of_ne hk]

end SingleFactor

variable {B E : Type} [Group B] [Group E]

def actsOn (π : E →* B) (A : Subgroup B) [A.Normal]
    (e : (I → AltFive) ≃* A) (g : E) : MulAut (I → AltFive) :=
  (e.trans (MulAut.conjNormal (π g))).trans e.symm

theorem acts_equation (π : E →* B) (A : Subgroup B) [A.Normal]
    (e : (I → AltFive) ≃* A) (g : E) (x : I → AltFive) :
    (e (actsOn π A e g x)).val = π g * (e x).val * (π g)⁻¹ := by
  change (e (e.symm _)).val = _
  rw [e.apply_symm_apply]
  rfl

theorem acts_mul (π : E →* B) (A : Subgroup B) [A.Normal]
    (e : (I → AltFive) ≃* A) (g h : E) (x : I → AltFive) :
    actsOn π A e (g*h) x = actsOn π A e g (actsOn π A e h x) := by
  apply e.injective
  apply Subtype.ext
  rw [acts_equation,acts_equation,acts_equation,map_mul]; group

theorem acts_one (π : E →* B) (A : Subgroup B) [A.Normal]
    (e : (I → AltFive) ≃* A) (x : I → AltFive) : actsOn π A e 1 x = x := by
  apply e.injective
  apply Subtype.ext
  rw [acts_equation,map_one,one_mul,inv_one,mul_one]

variable [DecidableEq I]

def frame_rule [MulAction E I] (π : E →* B) (A : Subgroup B) [A.Normal]
    (e : (I → AltFive) ≃* A) (w : E → I → SymFive) : Prop :=
  ∀ (g : E) (i : I) (s : AltFive),
    actsOn π A e g (putFive i s) = putFive (g • i) (MulAut.conjNormal (w g i) s)

theorem initial_frame (π : E →* B) (A : Subgroup B) [A.Normal]
    (e : (I → AltFive) ≃* A) :
    ∃ _ : MulAction E I, ∃ w, frame_rule π A e w := by
  choose t w hw using fun g i => automorphism_factor (actsOn π A e g) i
  let s : AltFive := ⟨anchor,anchor_even⟩
  have hs : s ≠ 1 := fun he => absurd (congrArg (fun u : AltFive => u.val 0) he) (by decide)
  have hne (g : E) (i : I) : MulAut.conjNormal (w g i) s ≠ 1 := fun h =>
    hs ((MulAut.conjNormal _).injective (h.trans (map_one _).symm))
  let act : MulAction E I := {
    smul := t
    one_smul := fun i => put_at (hne 1 i) ((hw 1 i s).symm.trans (acts_one π A e _))
    mul_smul := fun g h i => put_at (hne (g*h) i)
      ((hw (g*h) i s).symm.trans ((acts_mul π A e g h _).trans
        ((congrArg _ (hw h i s)).trans (hw g _ _)))) }
  exact ⟨act,w,hw⟩

variable [MulAction E I] {π : E →* B} {A : Subgroup B} [A.Normal]
    {e : (I → AltFive) ≃* A} {w : E → I → SymFive}

theorem frame_mul (h : frame_rule π A e w) (g t : E) (i : I) :
    w (g*t) i = w g (t • i) * w t i := by
  apply coefficient_unique
  intro s
  have he := h (g*t) i s
  rw [acts_mul,h t,h g,mul_smul] at he
  have hu := congrArg Subtype.val (put_inj _ he.symm)
  simp only [MulAut.conjNormal_apply] at hu
  rw [hu]
  group

theorem frame_one (h : frame_rule π A e w) (i : I) : w 1 i = 1 := by
  have he := frame_mul h 1 1 i
  rw [one_mul,one_smul] at he
  exact mul_left_cancel ((mul_one _).trans he).symm

theorem frame_inv (h : frame_rule π A e w) (g : E) (i : I) :
    w g⁻¹ (g • i) = (w g i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← frame_mul h,inv_mul_cancel,frame_one h]

def adjusted (e : (I → AltFive) ≃* A) (v : I → SymFive) : (I → AltFive) ≃* A :=
  (MulEquiv.piCongrRight fun i => MulAut.conjNormal (v i)).trans e

omit [A.Normal] in
theorem adjusted_single (v : I → SymFive) (i : I) (s : AltFive) :
    adjusted e v (putFive i s) = e (putFive i (MulAut.conjNormal (v i) s)) := by
  apply congrArg e
  funext j
  change MulAut.conjNormal (v j) (putFive i s j) = _
  by_cases he : j = i
  · simp [putFive,he]
  simp [putFive,Pi.mulSingle_eq_of_ne he]

theorem adjusted_frame (h : frame_rule π A e w) (v : I → SymFive) :
    frame_rule π A (adjusted e v) (fun g i => (v (g • i))⁻¹ * w g i * v i) := by
  intro g i s
  have he := congrArg (fun u => (e u).val) (h g i (MulAut.conjNormal (v i) s))
  rw [acts_equation] at he
  apply (adjusted e v).injective
  apply Subtype.ext
  rw [acts_equation,adjusted_single,adjusted_single,he]
  apply congrArg Subtype.val
  apply congrArg e
  apply congrArg (putFive (g • i))
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply]; group

theorem frame_stabilizer {p : ℕ} [Fact p.Prime] (h : frame_rule π A e w)
    (L : Subgroup E) (hL : IsPGroup p L) (P : Sylow p SymFive) (i : I) :
    ∃ s : SymFive, ∀ g : L, g • i = i → s⁻¹ * w g.val i * s ∈ P.toSubgroup := by
  let H := stabilizer L i
  let f : H →* SymFive := {
    toFun := fun g => w g.val.val i
    map_one' := frame_one h i
    map_mul' := fun g t => by
      change w (g.val.val * t.val.val) i = _
      rw [frame_mul h,show t.val.val • i = i from t.property] }
  have ht : IsPGroup p f.range := (hL.to_subgroup H).of_surjective
    f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨Q,hQ⟩ := ht.exists_le_sylow
  obtain ⟨s,rfl⟩ := MulAction.exists_smul_eq SymFive P Q
  refine ⟨s,fun g hg => ?_⟩
  obtain ⟨x,hx,he⟩ := hQ (show w g.val i ∈ f.range from ⟨⟨g,hg⟩,rfl⟩)
  change s * x * s⁻¹ = w g.val i at he
  rwa [← he,mul_assoc,inv_mul_cancel_right,inv_mul_cancel_left]

theorem normalize_frame {p : ℕ} [Fact p.Prime] (h : frame_rule π A e w)
    (L : Subgroup E) (hL : IsPGroup p L) (P : Sylow p SymFive) :
    ∃ v : I → SymFive, ∀ g ∈ L, ∀ i : I, (v (g • i))⁻¹ * w g i * v i ∈ P.toSubgroup := by
  choose s hs using frame_stabilizer h L hL P
  obtain ⟨u,r,hu,hr⟩ := orbit_choice L I
  let v (i : I) := (w (u i).val i)⁻¹ * s (r i)
  refine ⟨v,fun g hg i => ?_⟩
  let t : L := ⟨g,hg⟩
  let k := u (g • i) * t * (u i)⁻¹
  have hk : k • r i = r i := by
    change (u (t • i) * t * (u i)⁻¹) • r i = r i
    rw [mul_smul,← hu,inv_smul_smul,mul_smul,hu,hr,hu]
  have he : w k.val (r i) = w (u (g • i)).val (g • i) * w g i * (w (u i).val i)⁻¹ := by
    have hi : (u i).val • i = r i := hu i
    change w ((u (g • i)).val * g * (u i).val⁻¹) (r i) = _
    rw [frame_mul h,← hi,frame_inv h,inv_smul_smul,frame_mul h]
  have hh := hs _ k hk
  rw [he] at hh
  unfold v
  rw [show r (g • i) = r i from hr t i]
  convert hh using 1
  group

def sylowEight : Sylow 2 SymFive :=
  (IsPGroup.of_card (show Nat.card Eight = 2^3 by rw [eight_card]; decide)).toSylow
    (by rw [fifteen]; decide)

omit [MulAction E I] in
theorem normalized_coordinates (π : E →* B) (A : Subgroup B) [A.Normal]
    (e : (I → AltFive) ≃* A) (L : Subgroup E) (hL : IsPGroup 2 L) :
    ∃ _ : MulAction E I, ∃ (e' : (I → AltFive) ≃* A) (w : E → I → SymFive),
      frame_rule π A e' w ∧ ∀ g ∈ L, ∀ i, w g i ∈ Eight := by
  obtain ⟨_,w,h⟩ := initial_frame π A e
  obtain ⟨v,hv⟩ := normalize_frame h L hL sylowEight
  exact ⟨inferInstance,adjusted e v,_,adjusted_frame h v,hv⟩

end Frames

section Create

variable {E B I : Type} [Group E] [Group B] {A : Subgroup B}

def productMap (e : (I → AltFive) ≃* A) : (I → AltFive) →* B :=
  A.subtype.comp e.toMonoidHom

theorem productMap_inj (e : (I → AltFive) ≃* A) : Function.Injective (productMap e) :=
  A.subtype_injective.comp e.injective

theorem productMap_range (e : (I → AltFive) ≃* A) : (productMap e).range = A := by
  ext b
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x).property
  intro h
  obtain ⟨x,hx⟩ := e.surjective ⟨b,h⟩
  exact ⟨x,congrArg Subtype.val hx⟩

def productFour (e : (I → AltFive) ≃* A) : KleinPower I →* B where
  toFun x := productMap e fun i => insertFour (x i)
  map_one' := by simp only [Pi.one_apply,map_one]; exact map_one (productMap e)
  map_mul' x y := by
    rw [← map_mul]
    exact congrArg (productMap e) (funext fun i => map_mul insertFour (x i) (y i))

theorem productFour_two (e : (I → AltFive) ≃* A) : IsPGroup 2 (productFour e).range := by
  rintro ⟨_,u,rfl⟩
  refine ⟨1,Subtype.ext ?_⟩
  change (productFour e u)^(2^1) = 1
  rw [pow_one,pow_two,← map_mul,show u*u = 1 from funext fun i => IsKleinFour.mul_self (u i),
    map_one]

variable [DecidableEq I]

theorem productFour_single (e : (I → AltFive) ≃* A) (i : I) (t : Klein) :
    productFour e (pin i t) = productMap e (putFive i (insertFour t)) := by
  change productMap e _ = _
  apply congrArg (productMap e)
  funext j
  by_cases he : j = i
  · simp [pin,putFive,he]
  simp [pin,putFive,Pi.mulSingle_eq_of_ne he]

variable [MulAction E I] {π : E →* B} [A.Normal]
    {e : (I → AltFive) ≃* A} {w : E → I → SymFive}

theorem carries_factor (h : frame_rule π A e w) (g : E) (i : I) (s : AltFive) :
    π g * productMap e (putFive i s) = productMap e
      (putFive (g • i) (MulAut.conjNormal (w g i) s)) * π g := by
  rw [← mul_inv_eq_iff_eq_mul,← h]
  exact (acts_equation π A e g _).symm

theorem conjugates_four [Finite I] (h : frame_rule π A e w)
    {g : E} (hg : ∀ i, w g i ∈ Eight) {x : B} (hx : x ∈ (productFour e).range) :
    π g * x * (π g)⁻¹ ∈ (productFour e).range := by
  obtain ⟨u,rfl⟩ := hx
  let φ := (MulAut.conj (π g)).toMonoidHom.comp (productFour e)
  change u ∈ (productFour e).range.comap φ
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  change π g * productFour e (pin i (u i)) * (π g)⁻¹ ∈ (productFour e).range
  obtain ⟨t,ht⟩ := normalizes_four (hg i) (u i)
  have he : MulAut.conjNormal (w g i) (insertFour (u i)) = insertFour t :=
    Subtype.ext (mul_inv_eq_iff_eq_mul.mpr ht)
  refine ⟨pin (g • i) t,?_⟩
  rw [productFour_single,productFour_single,carries_factor h,he,mul_inv_cancel_right]

theorem four_contained [Finite I] (h : frame_rule π A e w) (P : Sylow 2 B)
    (L : Subgroup E) (hL : L.map π = P.toSubgroup)
    (hw : ∀ g ∈ L, ∀ i, w g i ∈ Eight) : (productFour e).range ≤ P.toSubgroup := by
  have hnorm : P.toSubgroup ≤ normalizer ((productFour e).range : Set B) := by
    rw [← hL]
    rintro _ ⟨g,hg,rfl⟩
    apply mem_normalizer_iff.mpr
    intro x
    refine ⟨conjugates_four h (hw g hg),fun hx => ?_⟩
    have ht := conjugates_four h (hw g⁻¹ (L.inv_mem hg)) hx
    simpa only [map_inv,inv_inv,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using ht
  exact sup_eq_right.mp (P.maximal_isPGroup.eq_of_ge
    ((productFour_two e).to_sup_of_normal_left' P.isPGroup hnorm) le_sup_right)

omit [DecidableEq I] [MulAction E I] in
theorem lift_group [Finite E] {H : Type} [Group H] (π : E →* B)
    (ho : ¬2 ∣ Nat.card π.ker) (L : Subgroup E) (ht : IsPGroup 2 L) (f : H →* B)
    (hs : f.range ≤ L.map π) : ∃ t : H →* E, (∀ a, t a ∈ L) ∧ ∀ a, π (t a) = f a := by
  choose u hu he using fun a => hs (show f a ∈ f.range from ⟨a,rfl⟩)
  have hi := unique_p_lift π ho L ht
  let t : H →* E := {
    toFun := u
    map_one' := congrArg Subtype.val (hi (a₁:=⟨u 1,hu 1⟩) (a₂:=1)
      (show π (u 1) = π 1 by rw [he,map_one,map_one]))
    map_mul' := fun a b => congrArg Subtype.val
      (hi (a₁:=⟨u (a*b),hu _⟩) (a₂:=⟨_,L.mul_mem (hu a) (hu b)⟩)
        (show π (u (a*b)) = π (u a * u b) by rw [map_mul,he,he,he,map_mul])) }
  exact ⟨t,hu,he⟩

theorem framed_action [Finite I] [Finite E] (h : frame_rule π A e w)
    (ho : ¬2 ∣ Nat.card π.ker) (P : Sylow 2 B) (L : Sylow 2 E)
    (hL : L.toSubgroup.map π = P.toSubgroup)
    (hw : ∀ g ∈ L.toSubgroup, ∀ i, w g i ∈ Eight) :
    ∃ F : FiveAction E B I, F.π = π ∧ F.L = L.toSubgroup ∧ F.N.range = A := by
  have hs := four_contained h P _ hL hw
  rw [← hL] at hs
  obtain ⟨U,hU,hv⟩ := lift_group π ho _ L.isPGroup (productFour e) hs
  refine ⟨{
    π := π
    odd := ho
    L := L.toSubgroup
    two := L.isPGroup
    N := productMap e
    inj := productMap_inj e
    U := U
    inside := hU
    coord := fun i t => (hv _).trans (productFour_single e i t)
    coeff := w
    coeff_mem := hw
    transport := ?_ },rfl,rfl,productMap_range e⟩
  intro g _ i s
  exact ⟨_,by rw [MulAut.conjNormal_apply,inv_mul_cancel_right],carries_factor h g i s⟩

omit [MulAction E I] in
theorem create_action [Finite I] [Finite E] (π : E →* B) (ho : ¬2 ∣ Nat.card π.ker)
    (P : Sylow 2 B) (L : Sylow 2 E) (hL : L.toSubgroup.map π = P.toSubgroup)
    (A : Subgroup B) [A.Normal] (e : (I → AltFive) ≃* A) :
    ∃ _ : MulAction E I, ∃ F : FiveAction E B I,
      F.π = π ∧ F.L = L.toSubgroup ∧ F.N.range = A := by
  obtain ⟨_,_,_,h,hw⟩ := normalized_coordinates π A e _ L.isPGroup
  exact ⟨inferInstance,framed_action h ho P L hL hw⟩

end Create

section Words

variable {I E B : Type} [DecidableEq I] [Finite I] [Group E] [Group B] [MulAction E I]

def spell (a : I → AltFive) (i : I) := (a i).val * anchor * (a i).val⁻¹

omit [DecidableEq I] [Finite I] in
theorem spelled_legal (a : I → AltFive) (i : I) : legal (spell a i) :=
  ⟨a i,(inv_mul_cancel_right _ _).symm⟩

omit [DecidableEq I] [Finite I] in
theorem can_spell (w : I → SymFive) (h : ∀ i, legal (w i)) : ∃ a, spell a = w := by
  choose a ha using h
  exact ⟨a,funext fun i => mul_inv_eq_iff_eq_mul.mpr (ha i)⟩

theorem conjugate_eight (p : SymFive) (hp : p ∈ Eight) (a b : AltFive) :
    p * (a.val * anchor * a.val⁻¹) = (b.val * anchor * b.val⁻¹) * p ↔
      b⁻¹ * (MulAut.conjNormal p) a ∈ insertFour.range := by
  rw [← mul_inv_eq_iff_eq_mul,← letter_eq_four,MulAut.conjNormal_apply]
  have he : p⁻¹ * anchor * p = anchor := by
    rw [mul_assoc,← (mem_centralizer_singleton_iff.mp hp).eq,inv_mul_cancel_left]
  have he' : p * a.val * p⁻¹ * anchor * (p * a.val * p⁻¹)⁻¹ =
      p * (a.val * anchor * a.val⁻¹) * p⁻¹ := by
    calc
      _ = p * a.val * (p⁻¹ * anchor * p) * a.val⁻¹ * p⁻¹ := by group
      _ = _ := by rw [he]; group
  rw [he']

variable (F : FiveAction E B I)

omit [Finite I] in
theorem retains_iff {g : E} (hg : g ∈ F.L) (a : I → AltFive) :
    Retains F g (spell a) ↔ ∀ j, (a⁻¹ * pushFive F g a) j ∈ insertFour.range := by
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := MulAction.surjective g j
    rw [Pi.mul_apply,Pi.inv_apply,push_here]
    exact (conjugate_eight _ (F.coeff_mem g hg i) _ _).mp (h i)
  intro h i
  have he := h (g • i)
  rw [Pi.mul_apply,Pi.inv_apply,push_here] at he
  exact (conjugate_eight _ (F.coeff_mem g hg i) _ _).mpr he

theorem projected_four (n : I → AltFive) :
    F.N n ∈ F.L.map F.π ↔ ∀ i, n i ∈ insertFour.range := by
  constructor
  · rintro ⟨g,hg,h⟩ i
    have h₁ := F.coeff_mem g hg i
    rw [(inside_action F hg n h i).2] at h₁
    obtain ⟨u,hu⟩ := even_eight h₁ (n i).property
    exact ⟨u,Subtype.ext hu⟩
  intro h
  choose u hu using h
  exact ⟨_,F.inside u,(all_letters F u).trans (congrArg F.N (funext hu))⟩

theorem projected_lift {b : B} (hb : b ∈ F.L.map F.π) (ha : b ∈ F.N.range) :
    ∃ u, F.π (F.U u) = b := by
  obtain ⟨n,rfl⟩ := ha
  choose u hu using (projected_four F n).mp hb
  exact ⟨u,(all_letters F u).trans (congrArg F.N (funext hu))⟩

/-- Membership in a conjugate, with a fixed convention on orientation. -/
def conjugated {G : Type} [Group G] (x : G) (H : Subgroup G) :=
  H.map (MulAut.conj x).toMonoidHom

theorem conjugated_iff {G : Type} [Group G] {x y : G} {H : Subgroup G} :
    x ∈ conjugated y H ↔ y⁻¹ * x * y ∈ H := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    change y⁻¹ * (y * a * y⁻¹) * y ∈ H
    rwa [mul_assoc,inv_mul_cancel_right,inv_mul_cancel_left]
  exact fun hx => ⟨_,hx,show y * (y⁻¹ * x * y) * y⁻¹ = x by group⟩

theorem word_stabilizer {H : Subgroup B} (hh : H ≤ F.L.map F.π)
    (hn : F.L.map F.π ⊓ F.N.range ≤ H) {g : E} (hg : g ∈ F.L)
    (hπ : F.π g ∈ H) (a : I → AltFive) :
    Retains F g (spell a) ↔ F.π g ∈ conjugated (F.N a) H := by
  have he : (F.N a)⁻¹ * F.π g * F.N a = F.N (a⁻¹ * pushFive F g a) * F.π g := by
    rw [mul_assoc,push_equation F hg,map_mul,map_inv,mul_assoc]
  rw [retains_iff F hg,← projected_four F,conjugated_iff,he]
  constructor
  · exact fun ht => H.mul_mem (hn ⟨ht,_,rfl⟩) hπ
  exact fun ht => hh (by simpa using H.mul_mem ht (H.inv_mem hπ))

variable {Z : Type} [MulAction E Z]

def pointImage (x : Z) := (F.L ⊓ stabilizer E x : Subgroup E).map F.π

def wordMeet (H : Subgroup B) (a : I → AltFive) : Subgroup B :=
  H ⊓ conjugated (F.N a) H

theorem point_word [Finite E] (x : Z) {H : Subgroup B} (hh : H ≤ F.L.map F.π)
    (hn : F.L.map F.π ⊓ F.N.range ≤ H) (a : I → AltFive)
    (h : pointImage F x ⊓ wordMeet F H a ⊓ F.N.range = ⊥) :
    ∀ u, F.U u • x = x → Retains F (F.U u) (spell a) → F.U u = 1 := by
  intro u hx hu
  have he : F.π (F.U u) ∈ F.N.range := ⟨_,(all_letters F u).symm⟩
  have ht : F.π (F.U u) ∈ H := hn ⟨⟨_,F.inside u,rfl⟩,he⟩
  have hz := (word_stabilizer F hh hn (F.inside u) ht a).mp hu
  have h₀ : F.π (F.U u) = 1 := (eq_bot_iff_forall _).mp h _
    ⟨⟨⟨_,⟨F.inside u,hx⟩,rfl⟩,ht,hz⟩,he⟩
  have hi := unique_p_lift F.π F.odd F.L F.two
  exact congrArg Subtype.val (hi (a₁:=⟨_,F.inside u⟩) (a₂:=1) (h₀.trans (map_one F.π).symm))

theorem regular_meet {H : Subgroup B} (hh : H ≤ F.L.map F.π)
    (hn : F.L.map F.π ⊓ F.N.range ≤ H) (a : I → AltFive)
    (h : ∀ u, Retains F (F.U u) (spell a) → F.U u = 1) :
    wordMeet F H a ⊓ F.N.range = ⊥ := by
  rw [eq_bot_iff_forall]
  rintro x ⟨⟨hx,hy⟩,hz⟩
  obtain ⟨u,rfl⟩ := projected_lift F (hh hx) hz
  rw [h _ ((word_stabilizer F hh hn (F.inside u) hx a).mpr hy),map_one]

theorem clear_joint [Finite E] [Finite Z] [Group.IsSolvable F.π.ker]
    (hs : Function.Surjective F.π) (x : Z) {H : Subgroup B} (hh : H ≤ F.L.map F.π)
    (hn : F.L.map F.π ⊓ F.N.range ≤ H) (a : I → AltFive)
    (h : pointImage F x ⊓ wordMeet F H a ⊓ F.N.range = ⊥) :
    ∃ (b : I → AltFive) (z : E), wordMeet F H b ⊓ F.N.range = ⊥ ∧
      pointImage F (z • x) ⊓ wordMeet F H b ≤ pointImage F x ⊓ wordMeet F H a := by
  obtain ⟨z,w,_,hw,hu,hg⟩ := regularize F hs x (spell a) (spelled_legal a)
    (point_word F x hh hn a h)
  obtain ⟨b,rfl⟩ := can_spell w (fun i => (hw i).1)
  refine ⟨b,z,regular_meet F hh hn b hu,?_⟩
  rintro _ ⟨⟨g,⟨hl,hf⟩,rfl⟩,ht,hb⟩
  obtain ⟨h₁,h₂⟩ := hg g hl hf ((word_stabilizer F hh hn hl ht b).mpr hb)
  exact ⟨⟨g,⟨hl,h₁⟩,rfl⟩,ht,(word_stabilizer F hh hn hl ht a).mp h₂⟩

theorem coset_stabilizer (C : Subgroup E) (v : E) :
    stabilizer E (QuotientGroup.mk v : E ⧸ C) = conjugated v C := by
  ext x
  rw [conjugated_iff,mem_stabilizer_iff]
  change (QuotientGroup.mk (x*v) : E ⧸ C) = QuotientGroup.mk v ↔ _
  rw [eq_comm,QuotientGroup.eq,mul_assoc]

def restrictPoint (π : E →* B) (U C : Subgroup E) (v : E) :=
  (U ⊓ conjugated v C : Subgroup E).map π

def meetConjugate (H : Subgroup B) (y : B) := H ⊓ conjugated y H

theorem clear_orbit [Finite E] [Group.IsSolvable F.π.ker]
    (hs : Function.Surjective F.π) {H : Subgroup B} (hh : H ≤ F.L.map F.π)
    (hn : F.L.map F.π ⊓ F.N.range ≤ H) (C : Subgroup E) (y : B) (hy : y ∈ F.N.range)
    (v : E) (h : restrictPoint F.π F.L C v ⊓ meetConjugate H y ⊓ F.N.range = ⊥) :
    ∃ (c : B) (w : E), c ∈ F.N.range ∧ meetConjugate H c ⊓ F.N.range = ⊥ ∧
      restrictPoint F.π F.L C w ⊓ meetConjugate H c ≤
        restrictPoint F.π F.L C v ⊓ meetConjugate H y := by
  obtain ⟨a,rfl⟩ := hy
  have he (u : E) : pointImage F (QuotientGroup.mk u : E ⧸ C) = restrictPoint F.π F.L C u := by
    rw [pointImage,coset_stabilizer]; rfl
  rw [← he] at h
  obtain ⟨b,z,hb,hz⟩ := clear_joint F hs (QuotientGroup.mk v : E ⧸ C) hh hn a h
  refine ⟨F.N b,z*v,⟨b,rfl⟩,hb,?_⟩
  rw [← he,← he]
  exact hz

omit [MulAction E I] in
theorem clear_normal [Finite E] (π : E →* B) [Group.IsSolvable π.ker]
    (hs : Function.Surjective π) (ho : ¬2 ∣ Nat.card π.ker)
    (P : Sylow 2 B) (L : Sylow 2 E) (hL : L.toSubgroup.map π = P.toSubgroup)
    (A : Subgroup B) [A.Normal] (e : (I → AltFive) ≃* A) {H : Subgroup B}
    (hh : H ≤ P.toSubgroup) (hn : P.toSubgroup ⊓ A ≤ H)
    (C : Subgroup E) (a : A) (v : E)
    (h : restrictPoint π L.toSubgroup C v ⊓ meetConjugate H a.val ⊓ A = ⊥) :
    ∃ (c : A) (w : E), meetConjugate H c.val ⊓ A = ⊥ ∧
      restrictPoint π L.toSubgroup C w ⊓ meetConjugate H c.val ≤
        restrictPoint π L.toSubgroup C v ⊓ meetConjugate H a.val := by
  obtain ⟨_,F,hπ,ht,hA⟩ := create_action π ho P L hL A e
  have hsol : Group.IsSolvable F.π.ker := by rw [hπ]; infer_instance
  have h₁ : H ≤ F.L.map F.π := by rw [ht,hπ,hL]; exact hh
  have h₂ : F.L.map F.π ⊓ F.N.range ≤ H := by rw [ht,hπ,hL,hA]; exact hn
  have h₃ : Function.Surjective F.π := hπ.symm ▸ hs
  have h₄ := clear_orbit F h₃ h₁ h₂ C a.val (by rw [hA]; exact a.property) v
  rw [hπ,ht,hA] at h₄
  obtain ⟨c,w,hc,hc',hw⟩ := h₄ h
  exact ⟨⟨c,hc⟩,w,hc',hw⟩

variable {Q : Type} [Group Q]

/-- Same local obligation as SylowTransfer.ClearPoint, given just the
odd-order theorem and an isomorphism with the direct power. -/
def ClearPoint (f : B →* Q) : Prop :=
  ∀ (P : Sylow 2 B) (J : Subgroup Q), J ≤ P.toSubgroup.map f →
    let H := P.toSubgroup ⊓ J.comap f
    ∀ (E : Type) [Group E] [Finite E] (π : E →* B), Function.Surjective π →
    ¬2 ∣ Nat.card π.ker →
    ∀ (L : Sylow 2 E), L.toSubgroup.map π = P.toSubgroup →
    ∀ (C : Subgroup E) (a : f.ker) (v : E),
    restrictPoint π L.toSubgroup C v ⊓ meetConjugate H a.val ⊓ f.ker = ⊥ →
      ∃ (c : f.ker) (w : E), meetConjugate H c.val ⊓ f.ker = ⊥ ∧
        restrictPoint π L.toSubgroup C w ⊓ meetConjugate H c.val ≤
          restrictPoint π L.toSubgroup C v ⊓ meetConjugate H a.val

omit [MulAction E I] [DecidableEq I] in
theorem clear_point (odd : ∀ (T : Type) [Group T] [Finite T],
      ¬2 ∣ Nat.card T → Group.IsSolvable T)
    (f : B →* Q) (e : (I → AltFive) ≃* f.ker) : ClearPoint f := by
  classical
  intro P J _ H E _ _ π hs ho L hL C a v
  have : Group.IsSolvable π.ker := odd π.ker ho
  apply clear_normal π hs ho P L hL _ e (H:=H) inf_le_left _ C a v
  rintro x ⟨hx,hf⟩
  exact ⟨hx,show f x ∈ J from (show f x = 1 from hf).symm ▸ J.one_mem⟩

end Words

end SylowPower

#print axioms SylowPower.freeCell_translate
#print axioms SylowPower.normalizer_cell
#print axioms SylowPower.two_cells
#print axioms SylowPower.no_swap
#print axioms SylowPower.color_lift
#print axioms SylowPower.binary_color
#print axioms SylowPower.sameCell_swap
#print axioms SylowPower.restrict_cells
#print axioms SylowPower.freeCell_equation
#print axioms SylowPower.clear_power
#print axioms SylowPower.ternary_lift
#print axioms SylowPower.ternary_color
#print axioms SylowPower.linearOrder_succ
#print axioms SylowPower.linearOrder_pos
#print axioms SylowPower.odd_exponent
#print axioms SylowPower.linearOrder_step
#print axioms SylowPower.plane_step
#print axioms SylowPower.plane_order
#print axioms SylowPower.blocks_inj
#print axioms SylowPower.plane_card
#print axioms SylowPower.linear_card
#print axioms SylowPower.sylow_val
#print axioms SylowPower.odd_index
#print axioms SylowPower.plane_index
#print axioms SylowPower.plane_min_index
#print axioms SylowPower.three_cosets
#print axioms SylowPower.plane_pair
#print axioms SylowPower.conjugate_in
#print axioms SylowPower.pair_on_planes
#print axioms SylowPower.even_pair
#print axioms SylowPower.linear_pair
#print axioms SylowPower.nonzero_pair
#print axioms SylowPower.blank_detect
#print axioms SylowPower.two_other
#print axioms SylowPower.fix_components
#print axioms SylowPower.encode_pairs
#print axioms SylowPower.cut_sum
#print axioms SylowPower.reassemble
#print axioms SylowPower.change_vector
#print axioms SylowPower.pair_bases
#print axioms SylowPower.odd_layer
#print axioms SylowPower.add_linear
#print axioms SylowPower.action_linear
#print axioms SylowPower.project_eq
#print axioms SylowPower.project_eigen
#print axioms SylowPower.eigen_project
#print axioms SylowPower.project_transport
#print axioms SylowPower.project_separate
#print axioms SylowPower.two_card
#print axioms SylowPower.moves_intertwine
#print axioms SylowPower.select_characters
#print axioms SylowPower.character_of_sign
#print axioms SylowPower.signs_refine
#print axioms SylowPower.fixed_on_weights
#print axioms SylowPower.unused_trivial
#print axioms SylowPower.nonconstant_color
#print axioms SylowPower.no_ternary_shift
#print axioms SylowPower.label_even
#print axioms SylowPower.label_inj
#print axioms SylowPower.twist_twice
#print axioms SylowPower.label_disjoint
#print axioms SylowPower.ratio_eq
#print axioms SylowPower.no_multiplier
#print axioms SylowPower.diagonal_three
#print axioms SylowPower.axis_cases
#print axioms SylowPower.axis_distinct
#print axioms SylowPower.turn_axis
#print axioms SylowPower.char_sign
#print axioms SylowPower.axis_name
#print axioms SylowPower.axis_name_unique
#print axioms SylowPower.name_turn
#print axioms SylowPower.locus_iff
#print axioms SylowPower.char_ext
#print axioms SylowPower.nonempty_locus
#print axioms SylowPower.spin_pin
#print axioms SylowPower.reindex_pin
#print axioms SylowPower.spin_locus
#print axioms SylowPower.matching_turns
#print axioms SylowPower.permute_site
#print axioms SylowPower.permute_compatible
#print axioms SylowPower.detected
#print axioms SylowPower.reweight
#print axioms SylowPower.supports_move
#print axioms SylowPower.klein_select
#print axioms SylowPower.lift_relations
#print axioms SylowPower.unique_p_lift
#print axioms SylowPower.pure_image_lifts
#print axioms SylowPower.turns_in_image_lift
#print axioms SylowPower.select_lifted
#print axioms SylowPower.doubleSwap_even
#print axioms SylowPower.invol_axis
#print axioms SylowPower.invol_even
#print axioms SylowPower.invol_mul
#print axioms SylowPower.insertFour_inj
#print axioms SylowPower.rotor_eq
#print axioms SylowPower.marker_reachable
#print axioms SylowPower.marker_separates
#print axioms SylowPower.realize_commutes
#print axioms SylowPower.fixes_last
#print axioms SylowPower.centralizer_cases
#print axioms SylowPower.eight_card
#print axioms SylowPower.fifteen
#print axioms SylowPower.normalizes_four
#print axioms SylowPower.invol_mem
#print axioms SylowPower.marker_regular
#print axioms SylowPower.anchor_even
#print axioms SylowPower.marker_even
#print axioms SylowPower.coefficient_unique
#print axioms SylowPower.marker_legal
#print axioms SylowPower.letter_eq_iff
#print axioms SylowPower.even_eight
#print axioms SylowPower.letter_eq_four
#print axioms SylowPower.fifteen_inner
#print axioms SylowPower.put_inj
#print axioms SylowPower.put_at
#print axioms SylowPower.put_commute
#print axioms SylowPower.factor_inj
#print axioms SylowPower.letter_proj
#print axioms SylowPower.letter_inj
#print axioms SylowPower.letter_mem
#print axioms SylowPower.factor_rule
#print axioms SylowPower.coeff_mul
#print axioms SylowPower.coeff_one
#print axioms SylowPower.coeff_inv
#print axioms SylowPower.conjugate_factor
#print axioms SylowPower.inside_action
#print axioms SylowPower.letter_position
#print axioms SylowPower.letter_here
#print axioms SylowPower.letter_else
#print axioms SylowPower.pure_factor
#print axioms SylowPower.letter_transport
#print axioms SylowPower.quiet_stable
#print axioms SylowPower.letter_retains
#print axioms SylowPower.all_letters
#print axioms SylowPower.regular_trivial
#print axioms SylowPower.finish_word
#print axioms SylowPower.remaining_two
#print axioms SylowPower.remains
#print axioms SylowPower.letter_remains
#print axioms SylowPower.restriction_odd
#print axioms SylowPower.extend_here
#print axioms SylowPower.extend_single
#print axioms SylowPower.extend_mem
#print axioms SylowPower.extend_five
#print axioms SylowPower.letter_sub
#print axioms SylowPower.inner_pin
#print axioms SylowPower.coeff_check
#print axioms SylowPower.pure_image
#print axioms SylowPower.turns_image
#print axioms SylowPower.select_here
#print axioms SylowPower.translated_mem
#print axioms SylowPower.odd_transitive
#print axioms SylowPower.translate_comm
#print axioms SylowPower.translate_exp
#print axioms SylowPower.translate_bijection
#print axioms SylowPower.linearize
#print axioms SylowPower.detected_stable
#print axioms SylowPower.not_detected
#print axioms SylowPower.select_point
#print axioms SylowPower.simple_lifts
#print axioms SylowPower.retained_factor
#print axioms SylowPower.commuting_change
#print axioms SylowPower.over_odd
#print axioms SylowPower.over_transitive
#print axioms SylowPower.over_linear
#print axioms SylowPower.ready_lift
#print axioms SylowPower.odd_section
#print axioms SylowPower.orbit_same
#print axioms SylowPower.orbit_move
#print axioms SylowPower.orbit_fixed
#print axioms SylowPower.orbit_layer
#print axioms SylowPower.ready_bottom
#print axioms SylowPower.ready_down
#print axioms SylowPower.alt_five_card
#print axioms SylowPower.inserted_card
#print axioms SylowPower.normalizer_large
#print axioms SylowPower.count_five
#print axioms SylowPower.base_point
#print axioms SylowPower.common_moved
#print axioms SylowPower.unique_common
#print axioms SylowPower.fixedFive_move
#print axioms SylowPower.point_bijective
#print axioms SylowPower.automorphism_sylow
#print axioms SylowPower.automorphism_five
#print axioms SylowPower.alt_index
#print axioms SylowPower.normalize_rep
#print axioms SylowPower.outer_sign
#print axioms SylowPower.outer_twist
#print axioms SylowPower.common_outer
#print axioms SylowPower.alt_perfect
#print axioms SylowPower.same_projection
#print axioms SylowPower.relates_projection
#print axioms SylowPower.independent_projection
#print axioms SylowPower.independent_intersection
#print axioms SylowPower.kernel_full
#print axioms SylowPower.diagonal_partner
#print axioms SylowPower.normalize_blocks
#print axioms SylowPower.one_fiber
#print axioms SylowPower.orbit_choice
#print axioms SylowPower.fiber_color
#print axioms SylowPower.partition_color
#print axioms SylowPower.transported
#print axioms SylowPower.transported_back
#print axioms SylowPower.kernel_eq_iff
#print axioms SylowPower.kernel_moves
#print axioms SylowPower.full_moves
#print axioms SylowPower.repeated
#print axioms SylowPower.loops_proper
#print axioms SylowPower.loop_compare
#print axioms SylowPower.coset_labels
#print axioms SylowPower.proper_labels
#print axioms SylowPower.change_coordinates
#print axioms SylowPower.coordinates_surjective
#print axioms SylowPower.common_parameter
#print axioms SylowPower.parameter_value
#print axioms SylowPower.full_labels
#print axioms SylowPower.separate_positions
#print axioms SylowPower.push_here
#print axioms SylowPower.push_factor
#print axioms SylowPower.push_equation
#print axioms SylowPower.inactive_translate
#print axioms SylowPower.inactive_moves
#print axioms SylowPower.active_moves
#print axioms SylowPower.active_determines
#print axioms SylowPower.reference_mul
#print axioms SylowPower.reference_inverse
#print axioms SylowPower.top_pure
#print axioms SylowPower.active_not_whole
#print axioms SylowPower.top_test
#print axioms SylowPower.mark_pure
#print axioms SylowPower.top_separation
#print axioms SylowPower.quiet_centralizes
#print axioms SylowPower.initial_ready
#print axioms SylowPower.same_above
#print axioms SylowPower.factors_above
#print axioms SylowPower.ready_action
#print axioms SylowPower.regularize
#print axioms SylowPower.five_injective
#print axioms SylowPower.single_conjugate
#print axioms SylowPower.off_image
#print axioms SylowPower.automorphism_factor
#print axioms SylowPower.acts_equation
#print axioms SylowPower.acts_mul
#print axioms SylowPower.acts_one
#print axioms SylowPower.initial_frame
#print axioms SylowPower.frame_mul
#print axioms SylowPower.frame_one
#print axioms SylowPower.frame_inv
#print axioms SylowPower.adjusted_single
#print axioms SylowPower.adjusted_frame
#print axioms SylowPower.frame_stabilizer
#print axioms SylowPower.normalize_frame
#print axioms SylowPower.normalized_coordinates
#print axioms SylowPower.productMap_inj
#print axioms SylowPower.productMap_range
#print axioms SylowPower.productFour_two
#print axioms SylowPower.productFour_single
#print axioms SylowPower.carries_factor
#print axioms SylowPower.conjugates_four
#print axioms SylowPower.four_contained
#print axioms SylowPower.lift_group
#print axioms SylowPower.framed_action
#print axioms SylowPower.create_action
#print axioms SylowPower.spelled_legal
#print axioms SylowPower.can_spell
#print axioms SylowPower.conjugate_eight
#print axioms SylowPower.retains_iff
#print axioms SylowPower.projected_four
#print axioms SylowPower.projected_lift
#print axioms SylowPower.conjugated_iff
#print axioms SylowPower.word_stabilizer
#print axioms SylowPower.point_word
#print axioms SylowPower.regular_meet
#print axioms SylowPower.clear_joint
#print axioms SylowPower.coset_stabilizer
#print axioms SylowPower.clear_orbit
#print axioms SylowPower.clear_normal
#print axioms SylowPower.clear_point
