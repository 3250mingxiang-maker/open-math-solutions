import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/- Results toward Kourovka 17.118. The unrestricted conjecture is not asserted. -/
namespace Kourovka.«17.118».Partial
open Subgroup
variable {G : Type*} [Group G] {p : ℕ}

def Good (p : ℕ) (H : Subgroup G) : Prop :=
  H.index = p ∧ ∀ x ∈ H, x ^ p = 1

def common (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  sInf {H : Subgroup G | Good p H}

theorem common_characteristic : (common p G).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro e g hg
  apply mem_comap.mpr
  apply mem_sInf.mpr
  intro H hH
  apply mem_comap.mp (show g ∈ H.comap e.toMonoidHom from ?_)
  apply mem_sInf.mp hg
  change Good p _
  refine ⟨(H.index_comap_of_surjective (f := e.toMonoidHom) e.surjective).trans hH.1, ?_⟩
  intro x hx
  apply e.injective
  rw [map_pow, map_one]
  exact hH.2 _ (mem_comap.mp hx)

theorem common_pow (h : ∃ H : Subgroup G, Good p H) :
    ∀ g ∈ common p G, g ^ p = 1 := by
  obtain ⟨H,hH⟩ := h
  exact fun g hg => hH.2 g (mem_sInf.mp hg H hH)

variable [Finite G]

theorem good_normal (hp : p.Prime) (hG : IsPGroup p G)
    {H : Subgroup G} (h : Good p H) : H.Normal := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  exact NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent
    (isCoatom_of_index_prime (h.1.symm ▸ hp : H.index.Prime))

/-- A large common index gives as many independent good subgroups as requested.
Every element can be expressed in the corresponding coordinate directions. -/
theorem coordinates (hp : p.Prime) (hG : IsPGroup p G)
    (hs : ∃ H : Subgroup G, Good p H) (n : ℕ)
    (hi : p ^ n < (common p G).index) :
    ∃ H : Fin (n+1) → Subgroup G, (∀ i, Good p (H i)) ∧
      ∀ g : G, ∃ x : Fin (n+1) → G, (List.ofFn x).prod = g ∧
        ∀ i j, i ≠ j → x i ∈ H j := by
  induction n with
  | zero =>
    obtain ⟨M,hM⟩ := hs
    refine ⟨fun _ => M, fun _ => hM, fun g => ⟨fun _ => g, ?_, ?_⟩⟩
    · simp [List.ofFn_succ]
    · exact fun i j h => False.elim (h (Fin.ext (by omega)))
  | succ n ih =>
    obtain ⟨H, hH, decomp⟩ := ih (lt_of_le_of_lt
      (Nat.pow_le_pow_right hp.pos (Nat.le_succ n)) hi)
    let K := ⨅ i, H i
    have : K.Normal := normal_iInf_normal (fun i => good_normal hp hG (hH i))
    have hK : K.index ≤ p ^ (n+1) := by
      simpa only [fun i => (hH i).1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using index_iInf_le H
    have missing : ∃ L : Subgroup G, Good p L ∧ ¬ K ≤ L := by
      by_contra! h
      have hle : K ≤ common p G := le_sInf fun L hL => h L hL
      exact hi.not_ge ((index_antitone hle).trans hK)
    obtain ⟨L,hL,hKL⟩ := missing
    have hmax : IsCoatom L := isCoatom_of_index_prime (by rw [hL.1]; exact hp)
    have ht : L ⊔ K = ⊤ := hmax.2 _ (lt_iff_le_not_ge.mpr
      ⟨le_sup_left, fun h => hKL (le_trans le_sup_right h)⟩)
    let q := QuotientGroup.mk' K
    have adjust (a : G) : ∃ b ∈ L, q b = q a ∧ ∀ i, a ∈ H i → b ∈ H i := by
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup_of_normal_right.mp
        (show a ∈ L ⊔ K by rw [ht]; exact mem_top _)
      have hqc : q c = 1 := (QuotientGroup.eq_one_iff c).mpr hc
      refine ⟨b,hb,by rw [map_mul, hqc, mul_one], fun i h => ?_⟩
      exact (H i).mul_mem_cancel_right (mem_iInf.mp hc i) |>.mp h
    refine ⟨Fin.cons L H, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hL
      | succ j => simpa only [Fin.cons_succ] using hH j
    intro g
    obtain ⟨x,hx,axes⟩ := decomp g
    choose y hy using fun i => adjust (x i)
    have hq : q (List.ofFn y).prod = q g := by
      rw [← hx, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      have eq : q ∘ y = q ∘ x := funext fun i => (hy i).2.1
      rw [eq]
    let a := g * (List.ofFn y).prod⁻¹
    have ha : a ∈ K := by
      apply (QuotientGroup.eq_one_iff a).mp
      change q (g * (List.ofFn y).prod⁻¹) = 1
      rw [map_mul, map_inv, hq, mul_inv_cancel]
    refine ⟨Fin.cons a y, by rw [List.ofFn_cons, List.prod_cons]; exact inv_mul_cancel_right _ _, ?_⟩
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (h rfl)
    · rename_i j
      simpa only [Fin.cons_zero, Fin.cons_succ] using mem_iInf.mp ha j
    · rename_i i
      simpa only [Fin.cons_zero, Fin.cons_succ] using (hy i).1
    · rename_i i j
      simpa only [Fin.cons_succ] using
        (hy i).2.2 j (axes i j (fun e => h (congrArg Fin.succ e)))

theorem bounded_of_product (hp : p.Prime) (hG : IsPGroup p G)
    (hs : ∃ H : Subgroup G, Good p H) (n : ℕ)
    (hprod : ∀ (H : Fin (n+1) → Subgroup G), (∀ i, Good p (H i)) →
      ∀ x : Fin (n+1) → G, (∀ i j, i ≠ j → x i ∈ H j) → (List.ofFn x).prod ^ p = 1) :
    ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ p ^ n := by
  by_cases hi : (common p G).index ≤ p ^ n
  · exact ⟨common p G, common_characteristic, common_pow hs, hi⟩
  obtain ⟨H,hH,decomp⟩ := coordinates hp hG hs n (lt_of_not_ge hi)
  refine ⟨⊤, by rw [characteristic_iff_le_comap]; simp, ?_, ?_⟩
  · intro g _
    obtain ⟨x,rfl,axes⟩ := decomp g
    exact hprod H hH x axes
  · rw [index_top]
    exact Nat.one_le_pow n p hp.pos

omit [Finite G] in
private theorem commute_two {H : Subgroup G} (hH : Good 2 H)
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) : Commute a b := by
  have hinv (x : G) (hx : x ∈ H) : x⁻¹ = x := by
    exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hH.2 x hx)
  have eq := hinv (a*b) (H.mul_mem ha hb)
  rw [mul_inv_rev, hinv a ha, hinv b hb] at eq
  exact eq.symm

/-- The exact conclusion for p = 2 with the sharp bound 4. -/
theorem kourovka_two (hG : IsPGroup 2 G)
    (hs : ∃ H : Subgroup G, H.index = 2 ∧ ∀ x ∈ H, x ^ 2 = 1) :
    ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ 2 = 1) ∧ K.index ≤ 4 := by
  apply bounded_of_product Nat.prime_two hG hs 2
  intro H hH x hx
  have h01 := commute_two (hH 2) (hx 0 2 (by decide)) (hx 1 2 (by decide))
  have h02 := commute_two (hH 1) (hx 0 1 (by decide)) (hx 2 1 (by decide))
  change (x 0 * (x 1 * (x 2 * 1))) ^ 2 = 1
  rw [mul_one, (h01.mul_right h02).mul_pow, (hH 1).2 _ (hx 0 1 (by decide)),
      (hH 0).2 _ ((H 0).mul_mem (hx 1 0 (by decide)) (hx 2 0 (by decide))), one_mul]

-- BEGIN generated proof of the three case
private theorem cube_step {M : Type*} [Group M] (u c : M) {r v w : M}
    (hr : r ^ 3 = 1) (hv : v = 1)
    (he : w = u * r ^ 3 * c * v * c⁻¹ * u⁻¹) : w = 1 := by
  rw [he, hr, hv]
  group

set_option maxHeartbeats 3000000 in
private theorem cube_word (hG : IsPGroup 3 G)
    (A B C D : Subgroup G) (hA : Good 3 A) (hB : Good 3 B)
    (hC : Good 3 C) (hD : Good 3 D) (a b c d : G)
    (haB : a ∈ B) (haC : a ∈ C) (haD : a ∈ D)
    (hbA : b ∈ A) (hbC : b ∈ C) (hbD : b ∈ D)
    (hcA : c ∈ A) (hcB : c ∈ B) (hcD : c ∈ D)
    (hdA : d ∈ A) (hdB : d ∈ B) (hdC : d ∈ C) :
    (a * b * c * d) ^ 3 = 1 := by
  have nB := good_normal Nat.prime_three hG hB
  have nD := good_normal Nat.prime_three hG hD
  have ra := hB.2 a haB
  have rab := hC.2 _ (C.mul_mem haC hbC)
  have rB := hA.2 _ (A.inv_mem hbA)
  have rAbcdB := hB.2 _ (B.mul_mem (B.inv_mem haB)
    (nB.conj_mem _ (B.mul_mem hcB hdB) b))
  have rbDC := hA.2 _ (A.mul_mem (A.mul_mem hbA (A.inv_mem hdA)) (A.inv_mem hcA))
  have rcdA := hB.2 _ (B.mul_mem (B.mul_mem hcB hdB) (B.inv_mem haB))
  have rc := hA.2 c hcA
  have rCAb := hD.2 _ (D.mul_mem (D.mul_mem (D.inv_mem hcD) (D.inv_mem haD)) hbD)
  have rBacdBaD := hD.2 _ (D.mul_mem (D.mul_mem (D.mul_mem (D.inv_mem hbD) haD) hcD)
    (nD.conj_mem _ (D.mul_mem (D.inv_mem hbD) haD) d))
  have rCdAbD := hD.2 _ (D.mul_mem (D.inv_mem hcD)
    (nD.conj_mem _ (D.mul_mem (D.inv_mem haD) hbD) d))
  have rdBa := hC.2 _ (C.mul_mem (C.mul_mem hdC (C.inv_mem hbC)) haC)
  have rDAbD := hC.2 _ (C.mul_mem (C.mul_mem
    (C.mul_mem (C.inv_mem hdC) (C.inv_mem haC)) hbC) (C.inv_mem hdC))
  have rd := hA.2 d hdA
  have h14 : (1 : G) = 1 := rfl
  have h13 : d * d * d = 1 :=
    cube_step (1) (1) rd h14 (by simp [pow_three, mul_assoc])
  have h12 : d⁻¹ * a⁻¹ * b * d⁻¹ * d⁻¹ * a⁻¹ * b * d * a⁻¹ * b * d⁻¹ = 1 :=
    cube_step (1) (d * b⁻¹ * a) rDAbD h13 (by simp [pow_three, mul_assoc])
  have h11 : d * b⁻¹ * a * d⁻¹ * a⁻¹ * b * d * a⁻¹ * b * d⁻¹ * b⁻¹ * a = 1 :=
    cube_step (1) (a⁻¹ * b) rdBa h12 (by simp [pow_three, mul_assoc])
  have h10 : d * a⁻¹ * b * d⁻¹ * c⁻¹ * a⁻¹ * b * d * a⁻¹ * b * d⁻¹ * b⁻¹ * a * c⁻¹ * d * a⁻¹ * b * d⁻¹ * c⁻¹ = 1 :=
    cube_step (d * a⁻¹ * b * d⁻¹ * c⁻¹ * a⁻¹ * b * d * a⁻¹ * b * d⁻¹ * b⁻¹ * a) (1) rCdAbD h11 (by simp [pow_three, mul_assoc])
  have h9 : b⁻¹ * a * c * b⁻¹ * a * c⁻¹ * d * a⁻¹ * b * d⁻¹ * c⁻¹ * b⁻¹ * a * c * d * b⁻¹ * a * d⁻¹ = 1 :=
    cube_step (b⁻¹ * a * c * b⁻¹ * a * c⁻¹ * d * a⁻¹ * b * d⁻¹ * c⁻¹) (1) rBacdBaD h10 (by simp [pow_three, mul_assoc])
  have h8 : c⁻¹ * c⁻¹ * d * a⁻¹ * b * d⁻¹ * c⁻¹ * b⁻¹ * a * c * d * b⁻¹ * a * d⁻¹ * c⁻¹ * a⁻¹ * b = 1 :=
    cube_step (c⁻¹ * c⁻¹ * d * a⁻¹ * b * d⁻¹ * c⁻¹ * b⁻¹ * a * c * d * b⁻¹ * a * d⁻¹) (1) rCAb h9 (by simp [pow_three, mul_assoc])
  have h7 : a⁻¹ * b * c * d * a⁻¹ * b * d⁻¹ * c⁻¹ * b⁻¹ * a * c * d * b⁻¹ * a * d⁻¹ * c⁻¹ = 1 :=
    cube_step (a⁻¹ * b) (1) rc h8 (by simp [pow_three, mul_assoc])
  have h6 : a * d⁻¹ * c⁻¹ * a * a * b * c * d * a⁻¹ * b * d⁻¹ * c⁻¹ * b⁻¹ * a * c * d * b⁻¹ = 1 :=
    cube_step (a * d⁻¹ * c⁻¹) (1) ra h7 (by simp [pow_three, mul_assoc])
  have h5 : c * d * b⁻¹ * c * d * a⁻¹ * c * d * a * b * c * d * a⁻¹ * b * d⁻¹ * c⁻¹ * b⁻¹ * a = 1 :=
    cube_step (c * d * b⁻¹) (1) rcdA h6 (by simp [pow_three, mul_assoc])
  have h4 : b * d⁻¹ * c⁻¹ * b⁻¹ * a * b * d⁻¹ * c⁻¹ * b * a⁻¹ * c * d * a * b * c * d * a⁻¹ = 1 :=
    cube_step (b * d⁻¹ * c⁻¹ * b⁻¹ * a) (1) rbDC h5 (by simp [pow_three, mul_assoc])
  have h3 : b * b * a⁻¹ * c * d * a * b * c * d * a⁻¹ * a⁻¹ * b * c * d * b⁻¹ * a⁻¹ = 1 :=
    cube_step (b * b * a⁻¹ * c * d * a * b * c * d * a⁻¹) (1) rAbcdB h4 (by simp [pow_three, mul_assoc])
  have h2 : b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * c * d * a * b * c * d * a⁻¹ * a⁻¹ * b * c * d = 1 :=
    cube_step (b⁻¹ * a⁻¹) (1) rB h3 (by simp [pow_three, mul_assoc])
  have h1 : a⁻¹ * a⁻¹ * b * c * d * a * b * c * d * a * b * c * d = 1 :=
    cube_step (a⁻¹ * a⁻¹ * b * c * d) (1) rab h2 (by simp [pow_three, mul_assoc])
  have h0 : (a * b * c * d) ^ 3 = 1 :=
    cube_step (1) (1) ra h1 (by simp [pow_three, mul_assoc])
  exact h0

/-- The exact conclusion for p = 3 with the sharp bound 27. -/
theorem kourovka_three (hG : IsPGroup 3 G)
    (hs : ∃ H : Subgroup G, H.index = 3 ∧ ∀ x ∈ H, x ^ 3 = 1) :
    ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ 3 = 1) ∧ K.index ≤ 27 := by
  apply bounded_of_product Nat.prime_three hG hs 3
  intro H hH x hx
  have h := cube_word hG _ _ _ _ (hH 0) (hH 1) (hH 2) (hH 3) (x 0) (x 1) (x 2) (x 3)
    (hx 0 1 (by decide)) (hx 0 2 (by decide)) (hx 0 3 (by decide))
    (hx 1 0 (by decide)) (hx 1 2 (by decide)) (hx 1 3 (by decide))
    (hx 2 0 (by decide)) (hx 2 1 (by decide)) (hx 2 3 (by decide))
    (hx 3 0 (by decide)) (hx 3 1 (by decide)) (hx 3 2 (by decide))
  change (x 0 * (x 1 * (x 2 * (x 3 * 1)))) ^ 3 = 1
  simpa only [mul_one, mul_assoc] using h

#print axioms kourovka_three
-- END generated proof of the three case

#print axioms coordinates
#print axioms bounded_of_product
#print axioms kourovka_two
end Kourovka.«17.118».Partial

namespace Kourovka.«17.118».Partial
open Subgroup
open scoped commutatorElement
namespace Cube
variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]

/-- The function supported on subsets containing T, with value g there. -/
def face (T : Finset ι) (g : G) (U : Finset ι) := if T ⊆ U then g else 1

/-- Keep track of the indices used in a left-normed commutator. -/
inductive Term : Finset ι → G → Prop
  | atom (i : ι) (x : G) : Term {i} x
  | step {T : Finset ι} {x : G} (h : Term T x) (i : ι) (y : G) :
      Term (insert i T) ⁅x,y⁆

def layer (S : Finset ι) (G : Type*) [Group G] : Subgroup (Finset ι → G) :=
  closure { f | ∃ (T : Finset ι) (g : G), S ⊆ T ∧ Term T g ∧ f = face T g }

theorem face_mem {S T : Finset ι} {g : G} (hst : S ⊆ T) (h : Term T g) :
    face T g ∈ layer S G :=
  subset_closure ⟨T,g,hst,h,rfl⟩

theorem face_comm (T : Finset ι) (i : ι) (x y : G) :
    ⁅face T x, face {i} y⁆ = face (insert i T) ⁅x,y⁆ := by
  funext U
  by_cases h : T ⊆ U <;> by_cases hi : i ∈ U <;>
    simp [commutatorElement_def, face, Finset.insert_subset_iff, h, hi]

theorem conj_face (S : Finset ι) (i : ι) (y : G) {f : Finset ι → G}
    (hf : f ∈ layer S G) : face {i} y * f * (face {i} y)⁻¹ ∈ layer S G := by
  induction hf using Subgroup.closure_induction with
  | mem f h =>
    obtain ⟨T,x,hst,hx,rfl⟩ := h
    have hc : ⁅face T x, face {i} y⁆ ∈ layer S G := by
      rw [face_comm]
      exact face_mem (hst.trans (Finset.subset_insert _ _)) (hx.step i y)
    convert (layer S G).mul_mem ((layer S G).inv_mem hc) (face_mem hst hx) using 1
    simp [commutatorElement_def, mul_assoc]
  | one => simp
  | mul f g _ _ ihf ihg =>
    convert (layer S G).mul_mem ihf ihg using 1
    simp [mul_assoc]
  | inv f _ ih =>
    convert (layer S G).inv_mem ih using 1
    simp [mul_assoc]

theorem atom_normalizes (S : Finset ι) (i : ι) (x : G) :
    face {i} x ∈ normalizer (layer S G : Set (Finset ι → G)) := by
  apply mem_normalizer_iff.mpr
  intro f
  refine ⟨conj_face S i x, fun hf => ?_⟩
  have e : face {i} x⁻¹ = (face {i} x)⁻¹ := by
    funext U
    by_cases h : i ∈ U <;> simp [face, h]
  have hc := conj_face S i x⁻¹ hf
  simpa only [e, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using hc

theorem normalizes (R S : Finset ι) :
    layer R G ≤ normalizer (layer S G : Set (Finset ι → G)) := by
  rw [layer, closure_le]
  rintro f ⟨T,x,hst,hx,rfl⟩
  clear hst
  induction hx with
  | atom i x => exact atom_normalizes S i x
  | @step T x h i y ih =>
    rw [← face_comm]
    have hy := atom_normalizes S i y
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ih hy) (inv_mem ih)) (inv_mem hy)

def dropIndex (i : ι) : (Finset ι → G) →* (Finset ι → G) where
  toFun f U := f (U.erase i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The difference associated with deleting coordinate i adds i to the support. -/
theorem diff_mem (S : Finset ι) (i : ι) {f : Finset ι → G} (hf : f ∈ layer S G) :
    f * (dropIndex i f)⁻¹ ∈ layer (insert i S) G := by
  induction hf using Subgroup.closure_induction with
  | mem f h =>
    obtain ⟨T,x,hst,hx,rfl⟩ := h
    by_cases hi : i ∈ T
    · have he : dropIndex i (face T x) = 1 := by
        funext U
        have hn : ¬ T ⊆ U.erase i := fun hh => Finset.notMem_erase i U (hh hi)
        change face T x (U.erase i) = 1
        simp [face, hn]
      rw [he, inv_one, mul_one]
      exact face_mem (Finset.insert_subset_iff.mpr ⟨hi,hst⟩) hx
    · have he : dropIndex i (face T x) = face T x := by
        funext U
        change face T x (U.erase i) = face T x U
        simp [face, Finset.subset_erase, hi]
      rw [he, mul_inv_cancel]
      exact one_mem _
  | one => simp
  | mul f g hf _ ihf ihg =>
    have hc := (mem_normalizer_iff.mp (normalizes S (insert i S) hf) _).mp ihg
    convert (layer (insert i S) G).mul_mem hc ihf using 1
    simp [mul_assoc]
  | inv f hf ih =>
    have hc := (mem_normalizer_iff''.mp (normalizes S (insert i S) hf) _).mp
      ((layer (insert i S) G).inv_mem ih)
    convert hc using 1
    simp [mul_assoc]

theorem term_lower {T : Finset ι} {x : G} (ht : Term T x) :
    x ∈ lowerCentralSeries (⊤ : Subgroup G) (T.card - 1) := by
  induction ht with
  | atom => simp
  | @step T x h i y ih =>
    have hc : ⁅x,y⁆ ∈ lowerCentralSeries (⊤ : Subgroup G) (T.card - 1 + 1) :=
      commutator_mem_commutator ih (mem_top y)
    exact (lowerCentralSeries_antitone _ (show (insert i T).card - 1 ≤ T.card - 1 + 1 by
      have := Finset.card_insert_le i T
      omega)) hc

theorem full_lower [Fintype ι] {f : Finset ι → G} (hf : f ∈ layer ∅ G)
    (ho : ∀ U : Finset ι, U ≠ Finset.univ → f U = 1) :
    f Finset.univ ∈ lowerCentralSeries (⊤ : Subgroup G) (Fintype.card ι - 1) := by
  have hs (S : Finset ι) : f ∈ layer S G := by
    induction S using Finset.induction_on with
    | empty => exact hf
    | @insert i S _ ih =>
      have he : dropIndex i f = 1 := by
        funext U
        exact ho (U.erase i) (fun eq => Finset.notMem_erase i U
          (eq.symm ▸ Finset.mem_univ i))
      simpa only [he,inv_one,mul_one] using diff_mem S i ih
  have hm := hs Finset.univ
  clear hs hf ho
  induction hm using Subgroup.closure_induction with
  | mem f h =>
    obtain ⟨T,x,hst,hx,rfl⟩ := h
    have he := Finset.Subset.antisymm (Finset.subset_univ T) hst
    subst T
    simpa [face] using term_lower hx
  | one => exact one_mem _
  | mul f g _ _ h k => exact mul_mem h k
  | inv f _ h => exact inv_mem h

end Cube

/-- Given m+1 independent good hyperplanes, every p-th power lies in the
(m+1)st lower central subgroup. Mathlib numbers the series from zero. -/
theorem deep_powers {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hs : ∃ H : Subgroup G, Good p H) (m : ℕ)
    (hi : p ^ m < (common p G).index) (g : G) :
    g ^ p ∈ lowerCentralSeries (⊤ : Subgroup G) m := by
  obtain ⟨H,hH,decomp⟩ := coordinates hp hG hs m hi
  obtain ⟨x,hx,axes⟩ := decomp g
  let y := fun i => Cube.face {i} (x i)
  let f := (List.ofFn y).prod ^ p
  have hf : f ∈ Cube.layer ∅ G := by
    apply pow_mem
    apply list_prod_mem
    rw [List.forall_mem_ofFn_iff]
    exact fun i => Cube.face_mem (Finset.empty_subset _) (Cube.Term.atom i (x i))
  have hev (U : Finset (Fin (m+1))) :
      f U = (List.ofFn (fun i => if i ∈ U then x i else 1)).prod ^ p := by
    change Pi.evalMonoidHom (fun _ : Finset (Fin (m+1)) => G) U ((List.ofFn y).prod ^ p) = _
    rw [map_pow, map_list_prod, List.map_ofFn]
    simp [Function.comp_def, y, Cube.face]
  have hzero (U : Finset (Fin (m+1))) (hu : U ≠ Finset.univ) : f U = 1 := by
    obtain ⟨j,hj⟩ : ∃ j, j ∉ U := by
      by_contra! hall
      exact hu (Finset.eq_univ_of_forall hall)
    rw [hev]
    apply (hH j).2
    apply list_prod_mem
    rw [List.forall_mem_ofFn_iff]
    intro i
    split
    · rename_i hi'
      exact axes i j (by rintro rfl; contradiction)
    · exact one_mem _
  have hd := Cube.full_lower hf hzero
  simpa only [hev, Finset.mem_univ, ite_true, hx, Fintype.card_fin, Nat.add_sub_cancel] using hd

/-- Explicit class-dependent bound valid for every prime. -/
theorem kourovka_of_class {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hs : ∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1)
    (c : ℕ) (hc : Group.nilpotencyClass G ≤ c) :
    ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ p ^ c := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  by_cases hi : (common p G).index ≤ p ^ c
  · exact ⟨common p G, common_characteristic, common_pow hs, hi⟩
  refine ⟨⊤, by rw [characteristic_iff_le_comap]; simp, ?_, ?_⟩
  · intro g _
    have hd := deep_powers hp hG hs c (lt_of_not_ge hi) g
    rwa [lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc, mem_bot] at hd
  · rw [index_top]
    exact Nat.one_le_pow c p hp.pos

#print axioms deep_powers
#print axioms kourovka_of_class
end Kourovka.«17.118».Partial

namespace Kourovka.«17.118».Partial
open Subgroup
namespace Cube
variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]

/-- A block of equal singleton labels contributes one power for each
retained label in the block. -/
theorem block_mem (S : Finset ι) (a : G) :
    (fun U : Finset ι => a ^ (S ∩ U).card) ∈ layer ∅ G := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero]
    exact (layer (ι := ι) ∅ G).one_mem
  | @insert i S hi ih =>
    have he : (fun U : Finset ι => a ^ (insert i S ∩ U).card) =
        (fun U : Finset ι => a ^ (S ∩ U).card) * face {i} a := by
      funext U
      have hn : i ∉ S ∩ U := fun h => hi (Finset.mem_inter.mp h).1
      by_cases hu : i ∈ U
      · simp [face, Finset.insert_inter_of_mem hu, Finset.card_insert_of_notMem hn,
          pow_succ, hu]
      · simp [face, Finset.insert_inter_of_notMem hu, hu]
    rw [he]
    exact mul_mem ih (face_mem (Finset.empty_subset _) (Term.atom i a))

variable [Finite G] {p : ℕ}

omit [Finite G] in
theorem block_count (hp : p.Prime) (hG : IsPGroup p G)
    (M : Subgroup G) {a : G} (ha : a ∉ M) {n : ℕ}
    (hle : n ≤ p) (hm : a ^ n ∈ M) : n = 0 ∨ n = p := by
  by_contra! h
  have hcop : p.Coprime n := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) hd
    exact h.2 (Nat.le_antisymm hle this)
  obtain ⟨b,hb⟩ := ((hG.to_subgroup M).powEquiv hcop).surjective ⟨a ^ n,hm⟩
  have he : (b : G) = a := (hG.powEquiv hcop).injective (congrArg Subtype.val hb)
  exact ha (he ▸ b.property : a ∈ M)

/-- Construct a word on one distinguished label and h blocks of p-1 labels.
An evaluation in H is trivial unless every label was retained. -/
theorem hughes_word (hp : p.Prime) (hG : IsPGroup p G)
    (H : Subgroup G) (hout : ∀ a ∉ H, a ^ p = 1)
    {s : ℕ} (hcard : Nat.card H = p ^ s) {x : G} (hx : x ∈ H)
    (i : ι) (h : ℕ) (K : Subgroup G) (hHK : H ≤ K) (hK : Nat.card K = p ^ (s+h))
    (S : Finset ι) (hS : S.card = h * (p-1)) :
    ∃ f ∈ layer (ι := ι) ∅ G,
      (∀ U, f U ∈ K) ∧
      (∀ U, insert i S ⊆ U → f U = x) ∧
      (∀ U, f U ∈ H → f U = 1 ∨ insert i S ⊆ U) := by
  induction h generalizing K S with
  | zero =>
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    subst S
    refine ⟨face {i} x, face_mem (Finset.empty_subset _) (Term.atom i x), ?_, ?_, ?_⟩
    · intro U
      by_cases hi : i ∈ U <;> simp [face, hi, hHK hx]
    · intro U hU
      exact ite_eq_left hU
    · intro U _
      by_cases hi : i ∈ U <;> simp [face, hi]
  | succ h ih =>
    obtain ⟨M,hM,hHM,hMK⟩ := Sylow.exists_subgroup_card_pow_prime_le_le hp
      (show Nat.card H ∣ p^(s+h) by rw [hcard]; exact Nat.pow_dvd_pow p (by omega))
      (show p^(s+h) ∣ Nat.card K by rw [hK]; exact Nat.pow_dvd_pow p (by omega)) hHK
    have hlt : M < K := lt_of_le_of_ne hMK (by
      intro e
      have hc : Nat.card M < Nat.card K := by
        rw [hM, hK]
        exact Nat.pow_lt_pow_right hp.one_lt (by omega)
      rw [e] at hc
      exact lt_irrefl _ hc)
    obtain ⟨a,ha,han⟩ := IsConcreteLE.exists_of_lt hlt
    have hap := hout a (fun h => han (hHM h))
    rw [Nat.succ_mul] at hS
    obtain ⟨R,hRS,hR⟩ := Finset.exists_subset_card_eq
      (show h * (p-1) ≤ S.card by omega)
    let T := S \ R
    have hT : T.card = p-1 := by
      rw [show T = S \ R from rfl, Finset.card_sdiff_of_subset hRS, hS, hR]
      omega
    obtain ⟨f,hf,hfM,hfull,hproper⟩ := ih M hHM hM R hR
    let n := fun U : Finset ι => (T ∩ U).card + if i ∈ U then 1 else 0
    have hn (U : Finset ι) : n U ≤ p := by
      have hc := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := U))
      have := hp.pos
      unfold n
      split <;> omega
    have he : (fun U => a ^ n U) =
        (fun U : Finset ι => a ^ (T ∩ U).card) * face {i} a := by
      funext U
      by_cases hi : i ∈ U <;> simp [face,n,pow_add,hi]
    have hm : (fun U => a ^ n U) ∈ layer ∅ G := by
      rw [he]
      exact mul_mem (block_mem T a) (face_mem (Finset.empty_subset _) (Term.atom i a))
    refine ⟨f * (fun U => a ^ n U), mul_mem hf hm, ?_, ?_, ?_⟩
    · exact fun U => K.mul_mem (hMK (hfM U)) (K.pow_mem ha _)
    · intro U hU
      obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp hU
      have ht : T ⊆ U := Finset.sdiff_subset.trans hs
      have heq : n U = p := by
        simp only [n, Finset.inter_eq_left.mpr ht, hi, ite_true, hT]
        have := hp.pos
        omega
      change f U * a ^ n U = x
      rw [heq, hap, mul_one, hfull U (Finset.insert_subset_iff.mpr ⟨hi,hRS.trans hs⟩)]
    · intro U hU
      change f U * a ^ n U ∈ H at hU
      have hmem : a ^ n U ∈ M := (M.mul_mem_cancel_left (hfM U)).mp (hHM hU)
      have hnp := block_count hp hG M han (hn U) hmem
      have ht : a ^ n U = 1 := hnp.elim (fun e => by rw [e,pow_zero])
        (fun e => by rw [e,hap])
      rw [ht,mul_one] at hU
      change f U * a ^ n U = 1 ∨ _
      rw [ht,mul_one]
      rcases hproper U hU with e | hR'
      · exact Or.inl e
      obtain ⟨hi,hr⟩ := Finset.insert_subset_iff.mp hR'
      have htu : T ⊆ U := by
        apply Finset.inter_eq_left.mp
        apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        simp only [n,hi,ite_true] at hnp
        omega
      right
      apply Finset.insert_subset_iff.mpr
      refine ⟨hi,?_⟩
      rw [← Finset.sdiff_union_of_subset hRS]
      exact Finset.union_subset htu hr
end Cube

/-- If all p-th powers outside a subgroup of index p^h are trivial,
every p-th power lies in gamma_{1+h(p-1)} of the original group. -/
theorem hughes_deep {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (H : Subgroup G)
    (hout : ∀ a ∉ H, a ^ p = 1) (h : ℕ) (hind : H.index = p ^ h) (x : G) :
    x ^ p ∈ lowerCentralSeries (⊤ : Subgroup G) (h * (p-1)) := by
  by_cases hx : x ∈ H
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨s,hs⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
    let ι := Fin (h * (p-1) + 1)
    let i : ι := 0
    have hK : Nat.card (⊤ : Subgroup G) = p ^ (s+h) := by
      rw [card_top, ← H.card_mul_index, hs, hind, pow_add]
    have hS : (Finset.univ.erase i).card = h * (p-1) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp [ι]
    obtain ⟨f,hf,_,hfull,hproper⟩ :=
      Cube.hughes_word hp hG H hout hs hx i h ⊤ le_top hK _ hS
    have he := Finset.insert_erase (Finset.mem_univ i)
    have hl := Cube.full_lower (pow_mem hf p) (by
      intro U hu
      change f U ^ p = 1
      by_cases hm : f U ∈ H
      · rcases hproper U hm with e | hle
        · rw [e,one_pow]
        · rw [he] at hle
          exact False.elim (hu (Finset.Subset.antisymm (Finset.subset_univ _) hle))
      exact hout _ hm)
    have hx' := hfull Finset.univ (Finset.subset_univ _)
    change f Finset.univ ^ p ∈ lowerCentralSeries (⊤ : Subgroup G) (Fintype.card ι - 1) at hl
    rw [hx'] at hl
    simpa only [ι, Fintype.card_fin, Nat.add_sub_cancel] using hl
  rw [hout _ hx]
  exact one_mem _

theorem hughes_class {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (H : Subgroup G)
    (hout : ∀ a ∉ H, a ^ p = 1) (h : ℕ) (hind : H.index = p ^ h)
    (hbad : ∃ x : G, x ^ p ≠ 1) :
    h * (p-1) + 1 ≤ Group.nilpotencyClass G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨x,hx⟩ := hbad
  have ht := hughes_deep hp hG H hout h hind x
  by_contra! hc
  have he : Group.nilpotencyClass G ≤ h * (p-1) := by omega
  rw [lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr he, mem_bot] at ht
  exact hx ht

#print axioms hughes_deep
#print axioms hughes_class
end Kourovka.«17.118».Partial
