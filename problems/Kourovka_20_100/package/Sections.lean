import Partial

/-!
The translation step at the half-order boundary.
A section of a quotient with trivial translation stabilizer can be used
against any other section. The quotient just needs to be a finite commutative group.
-/
namespace Kourovka.«20.100».Sections
open Kourovka.«20.100».Partial

variable {H Q : Type*} [CommGroup H] [CommGroup Q] [Fintype Q]

/-- Start with the one-spare theorem, then complete the permutation arbitrarily. -/
theorem near :
    ∃ p : Q → Q, Function.Injective p ∧
      ∀ x y, x ≠ 1 → y ≠ 1 → x * p x = y * p y → x = y := by
  classical
  let S := (Finset.univ : Finset Q).erase 1
  have sc : S.card < (Finset.univ : Finset Q).card :=
    Finset.card_erase_lt_of_mem (Finset.mem_univ _)
  obtain ⟨f,_,hf,hp⟩ := spare_position S Finset.univ (fun x : Q => x) sc
  have ht : (S.image f).card < (Finset.univ : Finset Q).card := by
    rwa [Finset.card_image_of_injOn hf]
  obtain ⟨t,_,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  let p := Function.update f 1 t
  have pu : p 1 = t := Function.update_self ..
  have pe (x : Q) (hx : x ≠ 1) : p x = f x := Function.update_of_ne hx ..
  have hs (x : Q) (hx : x ≠ 1) : x ∈ S := Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩
  have pn (x : Q) (hx : x ≠ 1) : p x ≠ p 1 := by
    rw [pe x hx,pu]
    exact fun e => hnot (Finset.mem_image.mpr ⟨x,hs x hx,e⟩)
  refine ⟨p,?_,?_⟩
  · intro x y he
    by_cases hx : x = 1
    · subst x
      exact (by_contra fun h => pn y (Ne.symm h) he.symm)
    by_cases hy : y = 1
    · exact (pn x hx (by rw [he,hy])).elim
    rw [pe x hx,pe y hy] at he
    exact hf (hs x hx) (hs y hy) he
  · intro x y hx hy he
    rw [pe x hx,pe y hy] at he
    apply hp (hs x hx) (hs y hy)
    simpa only [mul_comm] using he

theorem section_pairing (φ : H →* Q) (a b : Q → H)
    (ha : ∀ i, φ (a i) = i) (hb : ∀ i, φ (b i) = i)
    (hst : ∀ z : H, (∀ i, ∃ j, z * b i = b j) → z = 1) :
    ∃ f : Q → Q, Function.Injective f ∧ Function.Injective (fun i => a i * b (f i)) := by
  classical
  obtain ⟨p,ip,hp⟩ := near (Q := Q)
  by_contra! h
  have coll (t : Q) :
      ∃ y, y ≠ 1 ∧ a 1 * b (t * p 1) = a y * b (t * p y) ∧ 1 * p 1 = y * p y := by
    have inj : Function.Injective fun i => t * p i :=
      fun _ _ he => ip (mul_left_cancel he)
    obtain ⟨x,y,he,hxy⟩ := Function.not_injective_iff.mp (h _ inj)
    change a x * b (t * p x) = a y * b (t * p y) at he
    have he' := congrArg φ he
    simp only [map_mul,ha,hb] at he'
    have eq : x * p x = y * p y := by
      apply mul_left_cancel (a := t)
      simpa only [mul_left_comm] using he'
    by_cases hx : x = 1
    · subst x
      exact ⟨y,Ne.symm hxy,he,eq⟩
    have hy : y = 1 := by_contra fun hy => hxy (hp x y hx hy eq)
    subst y
    exact ⟨x,hx,he.symm,eq.symm⟩
  obtain ⟨y,hy,_,ey⟩ := coll 1
  have hper : a 1 / a y = 1 := by
    apply hst
    intro i
    obtain ⟨z,hz,hc,ez⟩ := coll (i / p 1)
    have e : z = y := hp z y hz hy (ez.symm.trans ey)
    subst z
    rw [div_mul_cancel] at hc
    refine ⟨i / p 1 * p y, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, hc, mul_comm]
  have ee : a 1 = a y := div_eq_one.mp hper
  exact hy (by simpa only [ha] using congrArg φ ee.symm)

/-- For a set of nonzero elements in a field, a nonzero sum rules out any
nontrivial multiplicative period. -/
theorem no_period {K : Type*} [Field K] {ι : Type*} [Fintype ι] (b : ι → Kˣ)
    (hi : Function.Injective b) (hs : (∑ i, (b i : K)) ≠ 0) (z : Kˣ)
    (hz : ∀ i, ∃ j, z * b i = b j) : z = 1 := by
  classical
  choose f hf using hz
  have inj : Function.Injective f := by
    intro i j he
    apply hi
    apply mul_left_cancel (a := z)
    rw [hf i,hf j,he]
  have e : (z : K) * (∑ i, (b i : K)) = ∑ i, (b i : K) := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ ((Fintype.bijective_iff_injective_and_card f |>.mpr ⟨inj,rfl⟩).sum_comp
      (fun i => (b i : K)))
    exact Finset.sum_congr rfl (fun i _ => by simpa using congrArg Units.val (hf i))
  apply Units.ext
  exact mul_right_cancel₀ hs (by simpa using e)

#print axioms near
#print axioms section_pairing
#print axioms no_period
end Kourovka.«20.100».Sections
