import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

/- A group-theoretic transfer lemma. The input power test is a hypothesis,
   proved for the new example by the separate algebra and certificate. -/
namespace Kourovka.«17.118».Lower
open Subgroup
variable {A G I : Type} [CommGroup A] [Group G]

def Miss (v : I → A) := ∃ i, v i = 1
def Maps (I A : Type) [CommGroup A] :=
  {f : (I → A) →* (I → A) // ∀ v, Miss v → Miss (f v)}

instance [Finite I] [Finite A] : Finite (Maps I A) :=
  Finite.of_injective (fun f : Maps I A => (f.val : (I → A) → (I → A)))
    (fun _ _ h => Subtype.ext (MonoidHom.ext fun v => congrFun h v))

def fiber (π : G →* (I → A)) : Subgroup ((I → A) × (Maps I A → G)) where
  carrier := {g | ∀ f : Maps I A, π (g.2 f) = f.val g.1}
  one_mem' := fun f => (map_one π).trans (map_one f.val).symm
  mul_mem' := by
    intro a b ha hb f
    change π (a.2 f * b.2 f) = f.val (a.1 * b.1)
    rw [map_mul, map_mul, ha f, hb f]
  inv_mem' := by
    intro a ha f
    change π (a.2 f)⁻¹ = f.val a.1⁻¹
    rw [map_inv, map_inv, ha f]

def proj (π : G →* (I → A)) : fiber π →* (I → A) :=
  (MonoidHom.fst _ _).comp (fiber π).subtype

theorem proj_onto (π : G →* (I → A)) (hπ : Function.Surjective π) :
    Function.Surjective (proj π) := by
  intro v
  choose g hg using fun f : Maps I A => hπ (f.val v)
  exact ⟨⟨(v,g),hg⟩, rfl⟩

def after (f b : Maps I A) : Maps I A :=
  ⟨f.val.comp b.val, fun v h => f.property _ (b.property v h)⟩

def act (π : G →* (I → A)) (b : Maps I A) : fiber π →* fiber π where
  toFun g := ⟨(b.val g.val.1,fun f => g.val.2 (after f b)),fun f => g.property (after f b)⟩
  map_one' := Subtype.ext (Prod.ext (map_one b.val) rfl)
  map_mul' x y := Subtype.ext (Prod.ext (map_mul b.val x.val.1 y.val.1) rfl)

theorem stable (π : G →* (I → A)) (K : Subgroup (fiber π)) (hk : K.Characteristic)
    (b : Maps I A) (hinv : Function.Involutive b.val) {v} (hv : v ∈ K.map (proj π)) :
    b.val v ∈ K.map (proj π) := by
  have hi : Function.Involutive (act π b) := by
    intro x
    refine Subtype.ext (Prod.ext (hinv _) (funext fun f => ?_))
    change x.val.2 (after (after f b) b) = x.val.2 f
    apply congrArg x.val.2
    exact Subtype.ext (MonoidHom.ext fun t => congrArg f.val (hinv t))
  let e := MulEquiv.ofBijective (act π b) hi.bijective
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨e x,mem_comap.mp (characteristic_iff_le_comap.mp hk e hx),rfl⟩

variable [DecidableEq I]

def flipAt (i : I) : Maps I A :=
  ⟨{ toFun := fun v j => if j = i then (v j)⁻¹ else v j
     map_one' := by ext; simp
     map_mul' := by
       intro v w
       funext j
       by_cases e : j = i <;> simp [e, mul_comm] },
    by
      rintro v ⟨j,h⟩
      exact ⟨j, by change (if j = i then (v j)⁻¹ else v j) = 1; simp [h]⟩⟩

def swapAt (i j : I) : Maps I A :=
  ⟨{ toFun := fun v k => v (Equiv.swap i j k)
     map_one' := rfl
     map_mul' := fun _ _ => rfl },
    by
      rintro v ⟨k,h⟩
      refine ⟨Equiv.swap i j k, ?_⟩
      change v (Equiv.swap i j (Equiv.swap i j k)) = 1
      rw [Equiv.swap_apply_self,h]⟩

variable [Fintype I]

theorem no_image (π : G →* (I → A)) (K : Subgroup (fiber π)) (hk : K.Characteristic)
    (hodd : ∀ a : A, a ^ 2 = 1 → a = 1)
    (hm : ∀ v ∈ K.map (proj π), Miss v) : K ≤ (proj π).ker := by
  intro x hx
  let S := K.map (proj π)
  let v := proj π x
  have hv : v ∈ S := ⟨x,hx,rfl⟩
  apply MonoidHom.mem_ker.mpr
  funext i
  change v i = 1
  apply hodd
  have hf : (flipAt i).val v ∈ S := stable π K hk _ (by
    intro t
    funext j
    by_cases e : j = i <;> simp [flipAt, e]) hv
  let u := v * ((flipAt i).val v)⁻¹
  have hu : u ∈ S := S.mul_mem hv (S.inv_mem hf)
  have ui : u i = v i ^ 2 := by simp [u,flipAt,pow_two]
  have uz (k : I) (hn : k ≠ i) : u k = 1 := by simp [u,flipAt,hn]
  let w := fun j : I => (swapAt i j).val u
  have hw (j : I) : w j ∈ S := stable π K hk _ (by
    intro t
    funext k
    change t (Equiv.swap i j (Equiv.swap i j k)) = t k
    rw [Equiv.swap_apply_self]) hu
  obtain ⟨k,hh⟩ := hm _ (S.prod_mem (t := Finset.univ) (fun j _ => hw j))
  rw [Finset.prod_apply, Finset.prod_eq_single k] at hh
  · change u (Equiv.swap i k k) = 1 at hh
    rw [Equiv.swap_apply_right,ui] at hh
    exact hh
  · intro j _ hj
    apply uz
    intro he
    exact hj ((Equiv.swap i j).injective ((Equiv.swap_apply_right i j).trans he.symm))
  · simp

omit [DecidableEq I] [Fintype I] in
theorem power_test {p : ℕ} (π : G →* (I → A)) (ha : Nat.card A = p)
    (h : ∀ x, x ^ p = 1 ↔ Miss (π x)) (x : fiber π) :
    x ^ p = 1 ↔ Miss (proj π x) := by
  constructor
  · intro hx
    let f : Maps I A := ⟨MonoidHom.id _, fun _ h => h⟩
    have h0 : (x.val.2 f) ^ p = 1 := congrArg (fun y : fiber π => y.val.2 f) hx
    have he := (h _).mp h0
    rw [x.property f] at he
    exact he
  · intro hm
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_) (funext fun f => ?_)
    · change x.val.1 i ^ p = 1
      rw [← ha]
      exact pow_card_eq_one'
    · change (x.val.2 f) ^ p = 1
      apply (h _).mpr
      rw [x.property f]
      exact f.property _ hm

/-- From any finite power-map realization with this zero set produce a finite
p-group with a good hyperplane and a lower bound for *every* characteristic
subgroup satisfying the power identity. The statement is uniform in the rank. -/
theorem transfer [Finite A] [Finite G] [Nonempty I] {p : ℕ}
    (π : G →* (I → A)) (hs : Function.Surjective π) (ha : Nat.card A = p)
    (hodd : ∀ a : A, a ^ 2 = 1 → a = 1)
    (h : ∀ x, x ^ p = 1 ↔ Miss (π x)) :
    ∃ (Y : Type) (_ : Group Y), Finite Y ∧ IsPGroup p Y ∧
      (∃ H : Subgroup Y, H.index = p ∧ ∀ y ∈ H, y ^ p = 1) ∧
      ∀ K : Subgroup Y, K.Characteristic → (∀ y ∈ K, y ^ p = 1) →
        p ^ Nat.card I ≤ K.index := by
  have hon := proj_onto π hs
  let i := Classical.choice (inferInstance : Nonempty I)
  let f := (Pi.evalMonoidHom (fun _ : I => A) i).comp (proj π)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x,hx⟩ := hon (fun _ => a)
    exact ⟨x,congrFun hx i⟩
  refine ⟨fiber π,inferInstance,inferInstance,?_,⟨f.ker,?_,?_⟩,?_⟩
  · intro x
    refine ⟨2,?_⟩
    rw [pow_two, pow_mul]
    apply (power_test π ha h _).mpr
    rw [map_pow]
    refine ⟨i,?_⟩
    change (proj π x i)^p = 1
    rw [← ha]
    exact pow_card_eq_one'
  · rw [index_ker, f.range_eq_top_of_surjective hf, card_top,ha]
  · intro y hy
    exact (power_test π ha h y).mpr ⟨i,MonoidHom.mem_ker.mp hy⟩
  · intro K hk hp
    have hm : ∀ v ∈ K.map (proj π), Miss v := by
      rintro _ ⟨y,hy,rfl⟩
      exact (power_test π ha h y).mp (hp y hy)
    have hb := index_antitone (no_image π K hk hodd hm)
    rw [index_ker, (proj π).range_eq_top_of_surjective hon, card_top, Nat.card_fun, ha] at hb
    exact hb


/-- The numerical restriction on *any* candidate function in the question
from the input group with the nineteen-coordinate power test. -/
theorem lower_at_seven [Finite G]
    (π : G →* (Fin 19 → Multiplicative (ZMod 7))) (hs : Function.Surjective π)
    (h : ∀ x, x ^ 7 = 1 ↔ Miss (π x)) (f : ℕ → ℕ)
    (hf : ∀ (p : ℕ), p.Prime → ∀ (Y : Type) (_ : Group Y), Finite Y → IsPGroup p Y →
      (∃ H : Subgroup Y, H.index = p ∧ ∀ y ∈ H, y ^ p = 1) →
        ∃ K : Subgroup Y, K.Characteristic ∧ (∀ y ∈ K, y ^ p = 1) ∧ K.index ≤ f p) :
    11398895185373143 ≤ f 7 := by
  have ha : Nat.card (Multiplicative (ZMod 7)) = 7 := by
    change Nat.card (ZMod 7) = 7
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have ho : ∀ a : Multiplicative (ZMod 7), a ^ 2 = 1 → a = 1 := by
    simp only [pow_two]
    change ∀ a : ZMod 7, a + a = 0 → a = 0
    decide
  obtain ⟨Y,grp,fin,pg,H,lb⟩ := transfer π hs ha ho h
  obtain ⟨K,hc,hk,hf'⟩ := hf 7 (by decide) Y grp fin pg H
  have e := le_trans (lb K hc hk) hf'
  rw [Nat.card_fin] at e
  exact e

/-- The Hughes subgroup under a line-supported power law. -/
theorem hughes_line {B : Type} [Group B] (p : ℕ) (q : G →* B) (t : G →* A)
    (hs : Function.Surjective q)
    (h : ∀ x : G, x ^ p ≠ 1 ↔ q x = 1 ∧ t x ≠ 1)
    (hex : ∃ x : G, x ^ p ≠ 1) :
    let H := Subgroup.closure {x : G | x ^ p ≠ 1}
    H ≠ ⊥ ∧ H = q.ker ∧ H.index = Nat.card B := by
  intro H
  obtain ⟨a,ha⟩ := hex
  have hmem : a ∈ H := Subgroup.subset_closure ha
  have hqa := (h a).mp ha
  have eq : H = q.ker := by
    apply le_antisymm
    · exact (Subgroup.closure_le q.ker).mpr fun x hx => MonoidHom.mem_ker.mpr ((h x).mp hx).1
    · intro x hx
      have hxq := MonoidHom.mem_ker.mp hx
      by_cases he : t x = 1
      · have hxa : x * a ∈ H := by
          apply Subgroup.subset_closure
          exact (h _).mpr ⟨by rw [map_mul,hxq,hqa.1,mul_one],
            by rw [map_mul,he,one_mul]; exact hqa.2⟩
        exact (H.mul_mem_cancel_right hmem).mp hxa
      · exact Subgroup.subset_closure ((h x).mpr ⟨hxq,he⟩)
  refine ⟨?_,eq,?_⟩
  · intro e
    rw [e,Subgroup.mem_bot] at hmem
    exact ha (by rw [hmem, one_pow])
  · rw [eq,index_ker,q.range_eq_top_of_surjective hs,card_top]

#print axioms lower_at_seven
#print axioms hughes_line


#print axioms stable
#print axioms no_image
#print axioms power_test
#print axioms transfer
end Kourovka.«17.118».Lower



