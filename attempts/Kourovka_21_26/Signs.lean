import FormalConjecturesUtil

/-!
# Signs on the support of a product of permutation sets

The sign constraints are in a binary code on each factor. The averaging
step only uses the odd order of the permuting group. A separate argument
handles the projective action on three nonzero entries.
-/

namespace SylowSigns

section Projective

variable {V : Type} [AddCommGroup V]

def FixedSign (g : V → V) (v : V) : Prop := g v = v ∨ g v = -v

theorem same_sign (g : V →+ V) (x y : V)
    (hx : FixedSign g x) (hy : FixedSign g y) (hz : FixedSign g (x+y)) :
    (g x = x ∧ g y = y) ∨ (g x = -x ∧ g y = -y) := by
  unfold FixedSign at hz
  rw [map_add, neg_add] at hz
  rcases hx with h | h
  · rw [h] at hz
    rcases hz with h' | h'
    · exact Or.inl ⟨h,add_left_cancel h'⟩
    rcases hy with e | e
    · exact Or.inl ⟨h,e⟩
    rw [e] at h'
    exact Or.inr ⟨h.trans (add_right_cancel h'),e⟩
  · rw [h] at hz
    rcases hz with h' | h'
    · rcases hy with e | e
      · rw [e] at h'
        exact Or.inl ⟨h.trans (add_right_cancel h'),e⟩
      · exact Or.inr ⟨h,e⟩
    exact Or.inr ⟨h,add_left_cancel h'⟩

theorem projective_triple {G : Type} [Group G] (ρ : G →* AddMonoid.End V)
    (x y : V) (hpair : ∀ g : G, ρ g x = x → ρ g y = y → ρ g = 1)
    (hneg : ∃ a, ρ a = -1) (g : G)
    (hx : FixedSign (ρ g) x) (hy : FixedSign (ρ g) y) (hz : FixedSign (ρ g) (x+y)) :
    ρ g = 1 ∨ ρ g = -1 := by
  rcases same_sign (ρ g) x y hx hy hz with h | h
  · exact Or.inl (hpair g h.1 h.2)
  obtain ⟨a,ha⟩ := hneg
  have eq : ρ (a*g) = -(ρ g) := by rw [map_mul,ha,neg_mul,one_mul]
  have t : ρ (a*g) = 1 := by
    apply hpair
    · rw [eq]
      exact (congrArg Neg.neg h.1).trans (neg_neg x)
    · rw [eq]
      exact (congrArg Neg.neg h.2).trans (neg_neg y)
  rw [eq] at t
  exact Or.inr ((neg_neg _).symm.trans (congrArg Neg.neg t))

end Projective

section SignWords

variable {ι : Type} [Fintype ι] {α : ι → Type}
variable {G : Type} [Group G] [Fintype G]

abbrev Bit := ZMod 2

omit [Group G] in
theorem odd_sum (h : Odd (Fintype.card G)) (a : Bit) :
    ∑ _g : G, a = a := by
  obtain ⟨k,hk⟩ := h
  rw [Finset.sum_const, Finset.card_univ, hk, add_smul, one_smul, two_mul,
    add_smul, CharTwo.add_self_eq_zero, zero_add]

variable [MulAction G (∀ i, α i)]

def word (a : ∀ i, α i → Bit) (x : ∀ i, α i) : Bit :=
  ∑ i, a i (x i)

theorem average_word (E : ∀ i, AddSubgroup (α i → Bit))
    (z : (∀ i, α i) → Bit) (hG : Odd (Fintype.card G))
    (hd : ∀ g : G, ∃ a : ∀ i, α i → Bit, (∀ i, a i ∈ E i) ∧
        ∀ x, z x - z (g • x) = word a x) :
    ∃ f : ∀ i, α i → Bit, (∀ i, f i ∈ E i) ∧
       ∀ (g : G) x, z (g • x) - word f (g • x) = z x - word f x := by
  choose a ha hd' using hd
  let f := fun i => ∑ g : G, a g i
  refine ⟨f, fun i => (E i).sum_mem fun g _ => ha g i, ?_⟩
  have he (x : ∀ i, α i) : z x - word f x = ∑ g : G, z (g • x) := by
    have ht : word f x = ∑ g : G, (z x - z (g • x)) := by
      simp only [hd', word, f, Finset.sum_apply]
      exact Finset.sum_comm
    rw [ht, Finset.sum_sub_distrib, odd_sum hG, sub_sub_cancel]
  intro g x
  rw [he,he]
  simpa only [mul_smul, Equiv.coe_mulRight] using
    Equiv.sum_comp (Equiv.mulRight g) (fun b : G => z (b • x))

theorem rectangle (W : ∀ i, AddSubgroup (α i → Bit))
    (S : ∀ i, Set (α i)) (b : ∀ i, α i) (hb : ∀ i, b i ∈ S i)
    (rigid : ∀ i, ∀ w ∈ W i, (∀ x ∈ S i, w x = 0) → w = 0)
    (a : ∀ i, α i → Bit) (ha : ∀ i, a i ∈ W i)
    (ha0 : ∀ i, a i (b i) = 0)
    (hw : ∀ x, (∀ i, x i ∈ S i) → word a x = 0) :
    ∀ x, word a x = 0 := by
  classical
  have hall (i : ι) : a i = 0 := by
    refine rigid i _ (ha i) ?_
    intro y hy
    have ht : ∀ j, Function.update b i y j ∈ S j := by
      intro j
      by_cases e : j = i
      · subst j
        simpa using hy
      · rw [Function.update_of_ne e]
        exact hb j
    have hv := hw _ ht
    unfold word at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa using hv
    · intro j _ hji
      rw [Function.update_of_ne hji, ha0]
    · simp
  intro x
  exact Finset.sum_eq_zero (fun i _ => show a i (x i) = 0 by rw [hall]; rfl)

theorem signs_rigid (E W : ∀ i, AddSubgroup (α i → Bit))
    (S : ∀ i, Set (α i)) (b : ∀ i, α i) (hb : ∀ i, b i ∈ S i)
    (s : ∀ i, α i → α i) (hs : ∀ i x, s i x ∈ S i) (hsb : ∀ i, s i (b i) = b i)
    (horb : ∀ x : ∀ i, α i, ∃ g : G, g • x = fun i => s i (x i))
    (hEW : ∀ i, ∀ w ∈ E i, w - w ∘ s i ∈ W i)
    (rigid : ∀ i, ∀ w ∈ W i, (∀ x ∈ S i, w x = 0) → w = 0)
    (z : (∀ i, α i) → Bit) (hG : Odd (Fintype.card G))
    (hd : ∀ g : G, ∃ a : ∀ i, α i → Bit, (∀ i, a i ∈ E i) ∧
        ∀ x, z x - z (g • x) = word a x)
    (hz : ∀ x, (∀ i, x i ∈ S i) → z x = 0) : z = 0 := by
  obtain ⟨f,hf,hi⟩ := average_word E z hG hd
  let a := fun i => f i - f i ∘ s i
  have he (x : ∀ i, α i) : z x = word a x := by
    obtain ⟨g,hg⟩ := horb x
    have h := hi g x
    rw [hg,hz _ (fun i => hs i (x i))] at h
    have hs' : word a x = word f x - word f (fun i => s i (x i)) := by
      simp only [word, a, Pi.sub_apply, Function.comp_apply, Finset.sum_sub_distrib]
    rw [hs']
    exact sub_eq_iff_eq_add.mp h.symm |>.trans (by abel)
  have h0 (i : ι) : a i (b i) = 0 := by
    simp [a, hsb]
  exact funext fun x => (he x).trans (rectangle W S b hb rigid a (fun i => hEW i _ (hf i))
    h0 (fun y hy => (he y).symm.trans (hz y hy)) x)

end SignWords

end SylowSigns

#print axioms SylowSigns.same_sign
#print axioms SylowSigns.projective_triple
#print axioms SylowSigns.odd_sum
#print axioms SylowSigns.average_word
#print axioms SylowSigns.rectangle
#print axioms SylowSigns.signs_rigid
