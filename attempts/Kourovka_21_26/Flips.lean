import FormalConjecturesUtil

/-!
# Binary colorings with flips

The coordinate permutations may be accompanied by any compatible bit flips.
An orbit sum of squarefree monomials detects the free orbits. Coefficient
extraction here uses sums over binary subcubes, without a polynomial API.
-/

namespace SylowFlips

abbrev Bits (ι : Type) := ι → ZMod 2

variable {G ι : Type} [Group G]

structure FlipAction (G ι : Type) [Group G] where
  perm : G → Equiv.Perm ι
  offset : G → Bits ι
  act : G → Bits ι → Bits ι
  coordinate : ∀ g x i, act g x i = x (perm g i) + offset g i
  identity : ∀ x, act 1 x = x
  compose : ∀ g h x, act (g*h) x = act g (act h x)
  perm_one : perm 1 = Equiv.refl ι

def Free (a : FlipAction G ι) (x : Bits ι) : Prop := ∀ g, a.act g x = x → g = 1

variable [Fintype G] [Fintype ι]

def mon (s : Finset ι) (x : Bits ι) : ZMod 2 := ∏ i ∈ s, x i

def orbital (a : FlipAction G ι) (s : Finset ι) (x : Bits ι) : ZMod 2 :=
  ∑ g : G, mon s (a.act g x)

open scoped Classical in
noncomputable def cube (t : Finset ι) : Finset (Bits ι) :=
  Finset.univ.filter fun x => ∀ i ∉ t, x i = 0

variable (a : FlipAction G ι)

omit [Fintype ι] in
theorem orbital_invariant (s : Finset ι) (h : G) (x : Bits ι) :
    orbital a s (a.act h x) = orbital a s x := by
  unfold orbital
  simpa only [a.compose, Equiv.coe_mulRight] using
    Equiv.sum_comp (Equiv.mulRight h) (fun g => mon s (a.act g x))

omit [Fintype G] [Fintype ι] in
theorem involutive_fixer (hG : IsPGroup 2 G) (x : Bits ι) (h : ¬Free a x) :
    ∃ u, a.act u x = x ∧ u ≠ 1 ∧ u*u = 1 := by
  classical
  unfold Free at h
  push Not at h
  obtain ⟨g,hgx,hg⟩ := h
  have hp (n : ℕ) : a.act (g^n) x = x := by
    induction n with
    | zero => rw [pow_zero, a.identity]
    | succ n ih => rw [pow_succ, a.compose, hgx, ih]
  have e := hG.exists_pow_pow_eq_one g
  have hx := Nat.find_spec e
  generalize hn : Nat.find e = n at hx
  cases n with
  | zero => exact (hg (by simpa using hx)).elim
  | succ n =>
    refine ⟨g ^ 2 ^ n,hp _,Nat.find_min e (by omega : n < Nat.find e),?_⟩
    rwa [pow_succ, pow_mul, sq] at hx

omit [Fintype ι] in
theorem orbital_vanish (hG : IsPGroup 2 G) (s : Finset ι)
    (x : Bits ι) (h : ¬Free a x) : orbital a s x = 0 := by
  obtain ⟨u,hu,hn,he⟩ := involutive_fixer a hG x h
  unfold orbital
  refine Finset.sum_ninvolution (fun g => g*u) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro g
    rw [a.compose, hu, CharTwo.add_self_eq_zero]
  · exact fun g _ hgu => hn (mul_left_cancel (hgu.trans (mul_one g).symm))
  · exact fun g => by rw [mul_assoc, he, mul_one]

omit [Fintype G] in
theorem mon_cube_miss (s t : Finset ι) (g : G)
    (h : ¬ t ⊆ s.map (a.perm g).toEmbedding) :
    ∑ x ∈ cube t, mon s (a.act g x) = 0 := by
  classical
  obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp h
  let v : Bits ι := Pi.single i 1
  have vi : v i = 1 := Pi.single_eq_same i 1
  have hv : v ≠ 0 := by
    intro he
    rw [he] at vi
    exact zero_ne_one vi
  refine Finset.sum_involution (fun x _ => x+v) ?_ ?_ ?_ ?_
  · intro x _
    have ht : mon s (a.act g (x+v)) = mon s (a.act g x) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hn : (a.perm g) j ≠ i :=
        fun e => hout (Finset.mem_map.mpr ⟨j,hj,e⟩)
      rw [a.coordinate, a.coordinate, Pi.add_apply,
          show v (a.perm g j) = 0 from Pi.single_eq_of_ne hn 1, add_zero]
    rw [ht, CharTwo.add_self_eq_zero]
  · exact fun x _ _ he => hv (add_left_cancel (he.trans (add_zero x).symm))
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => hj (e ▸ hi)
    rw [Pi.add_apply, (Finset.mem_filter.mp hx).2 j hj, zero_add]
    exact Pi.single_eq_of_ne hji 1
  · intro x _
    funext j
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem mon_cube_self (s : Finset ι) : ∑ x ∈ cube s, mon s x = 1 := by
  classical
  let v : Bits ι := fun i => if i ∈ s then 1 else 0
  have hv : v ∈ cube s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi => ?_⟩
    exact ite_eq_right hi
  rw [Finset.sum_eq_single_of_mem v hv]
  · exact Finset.prod_eq_one fun i hi => ite_eq_left hi
  · intro x hx hne
    by_contra h
    refine hne (funext fun i => ?_)
    by_cases hi : i ∈ s
    · have h0 : x i ≠ 0 := fun he => h (Finset.prod_eq_zero hi he)
      have h1 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact (h1 _ h0).trans (ite_eq_left hi).symm
    · exact ((Finset.mem_filter.mp hx).2 i hi).trans (ite_eq_right hi).symm

theorem orbital_cube_self (s : Finset ι)
    (hs : ∀ g, s = s.map (a.perm g).toEmbedding → g = 1) :
    ∑ x ∈ cube s, orbital a s x = 1 := by
  unfold orbital
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [a.identity, mon_cube_self]
  · intro g _ hne
    exact mon_cube_miss a s s g fun h =>
      hne (hs g (Finset.eq_of_subset_of_card_le h (Finset.card_map _).le))

theorem orbital_cube_other (s t : Finset ι) (hcard : s.card ≤ t.card)
    (hd : ∀ g, t ≠ s.map (a.perm g).toEmbedding) :
    ∑ x ∈ cube t, orbital a s x = 0 := by
  unfold orbital
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => mon_cube_miss a s t g ?_
  exact fun h => hd g (Finset.eq_of_subset_of_card_le h ((Finset.card_map _).le.trans hcard))

variable {I : Type} [Fintype I]

theorem orbital_independent (s : I → Finset ι)
    (hs : ∀ i j g, s i = (s j).map (a.perm g).toEmbedding → i = j ∧ g = 1)
    (b : I → ZMod 2)
    (h : ∀ x, ∑ i, b i * orbital a (s i) x = 0) : b = 0 := by
  classical
  by_contra hb
  have he : (Finset.univ.filter fun i => b i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ (fun i => (s i).card) he
  have ht : ∑ x ∈ cube (s i), ∑ j, b j * orbital a (s j) x = 0 :=
    Finset.sum_eq_zero fun x _ => h x
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at ht
  · rw [← Finset.mul_sum, orbital_cube_self a (s i) (fun g e => (hs i i g e).2),
        mul_one] at ht
    exact (Finset.mem_filter.mp hi).2 ht
  · intro j _ hne
    rw [← Finset.mul_sum]
    by_cases hz : b j = 0
    · rw [hz, zero_mul]
    · have hc := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hz⟩)
      rw [orbital_cube_other a _ _ hc (fun g e => hne (hs i j g e).1.symm), mul_zero]

/-- Any list of representatives covering the free orbits with flips
is at least as large as any list of distinct free orbits without them. -/
theorem free_orbit_bound (hG : IsPGroup 2 G) (s : I → Finset ι)
    (hs : ∀ i j g, s i = (s j).map (a.perm g).toEmbedding → i = j ∧ g = 1)
    {J : Type} [Fintype J] (z : J → Bits ι)
    (hz : ∀ x, Free a x → ∃ j g, a.act g (z j) = x) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  let F (b : I → ZMod 2) : J → ZMod 2 :=
    fun j => ∑ i, b i * orbital a (s i) (z j)
  have hi : Function.Injective F := by
    intro b c he
    apply sub_eq_zero.mp
    refine orbital_independent a s hs (b-c) fun x => ?_
    by_cases hf : Free a x
    · obtain ⟨j,g,rfl⟩ := hz x hf
      simp only [Pi.sub_apply, sub_mul, orbital_invariant, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun he j)
    · exact Finset.sum_eq_zero fun i _ => by rw [orbital_vanish a hG _ x hf, mul_zero]
  have hh := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

theorem free_with_flips (hG : IsPGroup 2 G) (s : Finset ι)
    (hs : ∀ g, s = s.map (a.perm g).toEmbedding → g = 1) :
    ∃ x, Free a x := by
  by_contra! h
  have he : ∑ x ∈ cube s, orbital a s x = 0 :=
    Finset.sum_eq_zero fun x _ => orbital_vanish a hG s x (h x)
  rw [orbital_cube_self a s hs] at he
  exact one_ne_zero he

end SylowFlips

#print axioms SylowFlips.orbital_invariant
#print axioms SylowFlips.involutive_fixer
#print axioms SylowFlips.orbital_vanish
#print axioms SylowFlips.mon_cube_miss
#print axioms SylowFlips.mon_cube_self
#print axioms SylowFlips.orbital_cube_self
#print axioms SylowFlips.orbital_cube_other
#print axioms SylowFlips.orbital_independent
#print axioms SylowFlips.free_orbit_bound
#print axioms SylowFlips.free_with_flips
