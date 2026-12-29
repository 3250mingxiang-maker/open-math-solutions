import Reduction

/-! Independent-set estimates and permutation identities for large_alternating.md.
The hypotheses below isolate the combinatorial inputs. This file does not
assume or assert the universal conjecture. -/

namespace Kourovka.«19.12»
open Equiv Equiv.Perm Finset

section
variable {α : Type*} [DecidableEq α] (x σ : Perm α) (u v : α)

theorem join_both :
    (x * swap u v) * (swap u v * σ) = x * σ := by
  rw [← mul_assoc, mul_assoc x, swap_mul_self, mul_one]

theorem join_marked :
    x * (swap u v * σ * swap u v) =
      x * σ * swap (σ⁻¹ u) (σ⁻¹ v) * swap u v := by
  rw [swap_mul_eq_mul_swap σ u v, ← mul_assoc, ← mul_assoc]

theorem joined_predecessor (hu : σ⁻¹ v ≠ u) (hv : σ⁻¹ v ≠ v) :
    (swap u v * σ * swap u v)⁻¹ u = σ⁻¹ v := by
  simp only [mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_left]
  exact swap_apply_of_ne_of_ne hu hv

end

/-- Integer form of summing the bounds H/((i+1)(i+2)). -/
theorem telescope_rows (f : ℕ → ℕ) (H n : ℕ)
    (hf : ∀ i < n, (i+1)*(i+2)*f i ≤ H) :
    (n+1) * (∑ i ∈ range n, f i) ≤ n * H := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => hf i (by omega))
    rw [sum_range_succ]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      _ = (n+2) * ((n+1)*(∑ i ∈ range n, f i)) + (n+1)*(n+2)*f n := by
        simp only [Nat.succ_eq_add_one]
        ring
      _ ≤ (n+2) * (n*H) + H :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h) (hf n (by omega))
      _ = _ := by
        simp only [Nat.succ_eq_add_one]
        ring

/-- At support s there are at most s+1 possible long masses. The hypotheses
    are bounds on each individual fibre, with no assumptions on overlaps
    between the sets of neighbours of distinct vertices. -/
theorem table_count {α : Type*} (J : Finset α) (s L : α → ℕ) (H n : ℕ)
    (hs : ∀ x ∈ J, 1 ≤ s x ∧ s x ≤ n ∧ L x ≤ s x)
    (hb : ∀ i < n, ∀ j ≤ i+1,
      (i+2)^4 * ((J.filter (fun x => s x - 1 = i)).filter (fun x => L x = j)).card ≤ H) :
    J.card ≤ H := by
  let R (i : ℕ) := J.filter (fun x => s x - 1 = i)
  have total : J.card = ∑ i ∈ range n, (R i).card := by
    apply card_eq_sum_card_fiberwise (f := fun x => s x - 1)
    intro x hx
    have h := hs x hx
    apply mem_range.mpr
    change s x - 1 < n
    omega
  have row : ∀ i < n, (i+1)*(i+2)*(R i).card ≤ H := by
    intro i hi
    have split : (R i).card = ∑ j ∈ range (i+2), ((R i).filter (fun x => L x = j)).card := by
      apply card_eq_sum_card_fiberwise (f := L)
      intro x hx
      obtain ⟨hj, he⟩ := mem_filter.mp hx
      have h := hs x hj
      exact mem_range.mpr (by omega)
    have hbig : (i+2)^4 * (R i).card ≤ (i+2)*H := by
      rw [split, mul_sum]
      apply (sum_le_sum (g := fun _ => H) ?_).trans
      · simp
      · intro j hj
        exact hb i hi j (by have := mem_range.mp hj; omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (i+1))
    apply le_trans _ hbig
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ (i+2)*((i+2)*(i+2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = (i+2)^3 := by ring
      _ ≤ (i+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h := telescope_rows (fun i => (R i).card) H n row
  rw [← total] at h
  exact Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right H (by omega : n ≤ n+1)))
    (Nat.succ_pos n)

section
variable {G : Type*} [Group G] [Finite G]
open scoped Classical

/-- Sufficient condition for the original property. B is reserved with
    images in P. A(s,L) bounds a fibre of the remaining loopless classes.
    For the alternating argument use (s+1)^K times the partition number of L. -/
theorem expansive_of_degree_table
    (h : ∀ C : ConjClasses G, ∃ (B P : Finset (ConjClasses G))
      (f : ConjClasses G → ConjClasses G) (s L : ConjClasses G → ℕ)
      (A : ℕ → ℕ → ℕ) (n : ℕ),
      Set.InjOn f ↑B ∧ (∀ x ∈ B, f x ∈ P ∧ Edge C x (f x)) ∧
      (∀ x ∉ B, ¬Edge C x x →
        1 ≤ s x ∧ s x ≤ n ∧ L x ≤ s x ∧
        (s x + 1)^4 * A (s x) (L x) ≤ (nbr C {x} \ P).card) ∧
      ∀ (T : Finset (ConjClasses G)) (u v : ℕ),
        (∀ x ∈ T, x ∉ B ∧ ¬Edge C x x ∧ s x = u ∧ L x = v) → T.card ≤ A u v) :
    IsConjugacyExpansive G := by
  classical
  apply expansive_of_reservations
  intro C
  obtain ⟨B,P,f,s,L,A,n,hinj,hed,hdeg,hcard⟩ := h C
  refine ⟨B,P,f,hinj,hed,?_⟩
  intro J hdis hind
  have outside : ∀ x ∈ J, x ∉ B := fun _ hx => disjoint_left.mp hdis hx
  have deg := fun x hx => hdeg x (outside x hx) (hind x hx x hx)
  apply table_count J s L _ n
  · intro x hx
    exact ⟨(deg x hx).1,(deg x hx).2.1,(deg x hx).2.2.1⟩
  intro i hi j hj
  let T := (J.filter (fun x => s x - 1 = i)).filter (fun x => L x = j)
  have ht : ∀ x ∈ T, x ∈ J ∧ s x = i+1 ∧ L x = j := by
    intro x hx
    obtain ⟨hh, hl⟩ := mem_filter.mp hx
    obtain ⟨hxJ, hs⟩ := mem_filter.mp hh
    have hh' := (deg x hxJ).1
    exact ⟨hxJ, by omega, hl⟩
  rcases T.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · change (i+2)^4 * T.card ≤ _
    simp [h0]
  obtain ⟨hxJ,hs,hl⟩ := ht x hx
  have hb := hcard T (i+1) j (by
    intro y hy
    obtain ⟨hyJ,hys,hyl⟩ := ht y hy
    exact ⟨outside y hyJ, hind y hyJ y hyJ, hys, hyl⟩)
  have hd := (deg x hxJ).2.2.2
  rw [hs,hl] at hd
  refine (Nat.mul_le_mul_left ((i+2)^4) hb).trans (hd.trans (card_le_card ?_))
  apply sdiff_subset_sdiff_left
  intro y hy
  obtain ⟨z,hz,he⟩ := mem_nbr.mp hy
  obtain rfl := mem_singleton.mp hz
  exact mem_nbr.mpr ⟨z,hxJ,he⟩

end

#print axioms join_both
#print axioms join_marked
#print axioms joined_predecessor
#print axioms telescope_rows
#print axioms table_count
#print axioms expansive_of_degree_table

end Kourovka.«19.12»
