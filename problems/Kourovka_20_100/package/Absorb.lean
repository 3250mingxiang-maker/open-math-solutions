import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
The deterministic part of the dense matching argument.
A matching is encoded by a multiset of zero-sum triples. Its three
projections specify the exact multiplicities of the vertices consumed.
No assertion about random sampling is made here.
-/
namespace Kourovka.«20.100».Absorb
open Finset
variable {G : Type*} [AddCommGroup G]

abbrev Triple (G : Type*) := G × G × G
abbrev Cover (G : Type*) := Multiset G × Multiset G × Multiset G

def Good (M : Multiset (Triple G)) : Prop :=
  ∀ t ∈ M, t.1 + t.2.1 + t.2.2 = 0

def vertices (x y z : G) : Cover G := ({x}, {y}, {z})

def countParts : Multiset (Triple G) →+ Cover G where
  toFun M := (M.map Prod.fst, M.map (fun t => t.2.1), M.map (fun t => t.2.2))
  map_zero' := by simp
  map_add' A B := by simp [Multiset.map_add]

omit [AddCommGroup G] in
@[simp] lemma count_one (x y z : G) :
    countParts ({(x,y,z)} : Multiset (Triple G)) = vertices x y z := by
  rfl

theorem good_add {M L : Multiset (Triple G)} (h : Good M) (k : Good L) :
    Good (M + L) := by
  intro t ht
  rcases Multiset.mem_add.mp ht with ht | ht
  · exact h t ht
  · exact k t ht

theorem good_sum {ι : Type*} [Fintype ι] (M : ι → Multiset (Triple G))
    (h : ∀ i, Good (M i)) : Good (∑ i, M i) := by
  classical
  suffices ∀ A : Finset ι, Good (∑ i ∈ A, M i) from this univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp [Good]
  | @insert i A hi ih =>
    rw [sum_insert hi]
    exact good_add (h i) ih

def old (x y z : G) : Multiset (Triple G) :=
  {(x,x,-(x+x))} + {(-(y+y),y,y)} + {(z,-(z+z),z)}

def rest (x y z : G) : Multiset (Triple G) :=
  {(z,x,y)} + {(-(y+y),-(z+z),-(x+x))}

theorem release (x y z : G) (h : x + y + z = 0) :
    Good (old x y z) ∧ Good (rest x y z) ∧
    countParts (old x y z) = countParts (rest x y z) + vertices x y z := by
  have ez : z = -(x+y) := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact h
  subst z
  refine ⟨?_,?_,?_⟩
  · intro t ht
    simp only [old,Multiset.mem_add,Multiset.mem_singleton] at ht
    rcases ht with (rfl | rfl) | rfl <;> dsimp <;> abel
  · intro t ht
    simp only [rest,Multiset.mem_add,Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> dsimp <;> abel
  · simp only [old,rest,map_add,count_one,vertices,Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ac_rfl

variable {ι : Type*} [Fintype ι]

def leftPort (p : Equiv.Perm ι) (a y : ι → G) (i : ι) := a (p i) - a i + y (p i)
def rightPort (p : Equiv.Perm ι) (a x y : ι → G) (i : ι) := -x i - leftPort p a y i

def assigned (x y z a c b d : G) : Multiset (Triple G) :=
  {(x,b,d)} + {(a,y,-a-y)} + {(c,-c-z,z)}

theorem assigned_good (x y z a c b d : G) (hd : d = -x-b) :
    Good (assigned x y z a c b d) := by
  subst d
  intro t ht
  simp only [assigned,Multiset.mem_add,Multiset.mem_singleton] at ht
  rcases ht with (rfl | rfl) | rfl <;> dsimp <;> abel

theorem reindex (p : Equiv.Perm ι) (x y z a c b d : ι → G) :
    (∑ i, countParts (assigned (x i) (y i) (z i) (a i) (c i) (b i) (d i))) =
    (∑ i, (vertices (a i) (b i) (-a (p i) - y (p i)) +
          vertices (c i) (-c (p i) - z (p i)) (d i))) +
    ∑ i, vertices (x i) (y i) (z i) := by
  have hz := Equiv.sum_comp p (fun i => ({-a i - y i} : Multiset G))
  have hy := Equiv.sum_comp p (fun i => ({-c i - z i} : Multiset G))
  simp only [assigned,map_add,count_one,vertices,sum_add_distrib]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,hz,hy]
  all_goals ac_rfl

theorem absorb (p : Equiv.Perm ι) (x y z s a : ι → G)
    (hs : ∀ i, s i = s (p i) + x i + y (p i) + z (p i)) :
    let c := fun i => s i - a i
    let b := leftPort p a y
    let d := rightPort p a x y
    let M := ∑ i, (old (a i) (b i) (-a (p i)-y (p i)) +
                    old (c i) (-c (p i)-z (p i)) (d i))
    Good M ∧ ∃ L : Multiset (Triple G), Good L ∧
      countParts L = countParts M + ∑ i, vertices (x i) (y i) (z i) := by
  dsimp only
  let c := fun i => s i - a i
  let b := leftPort p a y
  let d := rightPort p a x y
  let A := fun i => rest (a i) (b i) (-a (p i)-y (p i))
  let B := fun i => rest (c i) (-c (p i)-z (p i)) (d i)
  let T := fun i => assigned (x i) (y i) (z i) (a i) (c i) (b i) (d i)
  have h₁ (i : ι) := release (a i) (b i) (-a (p i)-y (p i))
    (by dsimp [b,leftPort]; abel)
  have h₂ (i : ι) := release (c i) (-c (p i)-z (p i)) (d i)
    (by dsimp [c,d,rightPort,leftPort]; rw [hs i]; abel)
  refine ⟨good_sum _ (fun i => good_add (h₁ i).1 (h₂ i).1),
    (∑ i, (A i + B i)) + ∑ i, T i,
    good_add (good_sum _ fun i => good_add (h₁ i).2.1 (h₂ i).2.1)
      (good_sum _ fun i => assigned_good _ _ _ _ _ _ _ rfl), ?_⟩
  rw [map_add,map_sum,map_sum,map_sum]
  change _ + (∑ i, countParts (assigned (x i) (y i) (z i) (a i) (c i) (b i) (d i))) = _
  rw [reindex p x y z a c b d,← add_assoc,← sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [A,B]
  rw [map_add,map_add,(h₁ i).2.2,(h₂ i).2.2]
  ac_rfl


/-- A zero total is exactly what is needed to integrate the increments on a cycle. -/
theorem potential {n : ℕ} (x y z : Fin (n+1) → G)
    (h : (∑ i, x i) + (∑ i, y i) + (∑ i, z i) = 0) :
    ∃ s : Fin (n+1) → G, ∀ i, s (finRotate _ i) = s i + x (finRotate _ i) + y i + z i := by
  let f (k : ℕ) := if hk : k < n+1 then
    x (finRotate _ ⟨k,hk⟩) + y ⟨k,hk⟩ + z ⟨k,hk⟩ else 0
  have hf (i : Fin (n+1)) : f i.val = x (finRotate _ i) + y i + z i := by
    simp only [f, dite_eq_left i.isLt]
  have he : (∑ j ∈ range (n+1), f j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range f]
    simp only [hf,sum_add_distrib,Equiv.sum_comp (finRotate (n+1)) x,h]
  refine ⟨fun i => ∑ j ∈ range i.val, f j, ?_⟩
  intro i
  change (∑ j ∈ range (finRotate _ i).val, f j) =
    (∑ j ∈ range i.val, f j) + x (finRotate _ i) + y i + z i
  rw [add_assoc,add_assoc,← add_assoc (x _),← hf,← sum_range_succ]
  obtain ⟨k,hk⟩ := i
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
  · rw [finRotate_last']
    simpa using he.symm
  · rw [finRotate_of_lt lt]

/-- A common shift of the potential avoids both exceptional coincidences. -/
theorem avoid [Fintype G] (s y z : ι → G)
    (h : 2 * Fintype.card ι < Fintype.card G) :
    ∃ t : G, ∀ i, s i + t ≠ -y i ∧ s i + t ≠ -z i := by
  classical
  let A := univ.image (fun i => -y i - s i)
  let B := univ.image (fun i => -z i - s i)
  have hh : (A ∪ B).card < Fintype.card G := by
    have hA : A.card ≤ Fintype.card ι := card_image_le.trans (le_of_eq card_univ)
    have hB : B.card ≤ Fintype.card ι := card_image_le.trans (le_of_eq card_univ)
    have hU := card_union_le A B
    omega
  obtain ⟨t,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < (univ : Finset G).card by simpa using hh)
  refine ⟨t,fun i => ⟨fun e => ht.2 ?_, fun e => ht.2 ?_⟩⟩
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,by rw [← e]; abel⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,by rw [← e]; abel⟩)


/-- Each fiber of doubling in a finite cyclic group has size at most two. -/
theorem double_fiber {N : ℕ} [NeZero N] (b : ZMod N) :
    (univ.filter (fun t : ZMod N => t+t = b)).card ≤ 2 := by
  let f : ZMod N → ℕ := fun t => t.val + t.val
  have inj : Function.Injective f := by
    intro t u e
    apply ZMod.val_injective N
    dsimp [f] at e
    omega
  rw [← card_image_of_injective _ inj]
  apply le_trans (b := ({b.val, b.val + N} : Finset ℕ).card)
  · apply card_le_card
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have eq := (mem_filter.mp ht).2
    simp only [mem_insert,mem_singleton,f]
    rcases lt_or_ge (t.val + t.val) N with h|h
    · exact Or.inl (by rw [← eq,ZMod.val_add_of_lt h])
    · have e := ZMod.val_add_val_of_le (a := t) (b := t) h
      rw [eq] at e
      exact Or.inr (by omega)
  · exact (card_insert_le _ _).trans (by simp)

/-- The stronger avoidance used in the six-request probability bound. -/
theorem avoid_double {N : ℕ} [NeZero N] (s y z : ι → ZMod N)
    (h : 4 * Fintype.card ι < N) :
    ∃ t : ZMod N, ∀ i,
      (s i + t) + (s i + t) ≠ -(y i + y i) ∧
      (s i + t) + (s i + t) ≠ -(z i + z i) := by
  classical
  let bad (v : ι → ZMod N) (i : ι) :=
    univ.filter fun t : ZMod N => t+t = -(v i+v i) - (s i+s i)
  have cb (v : ι → ZMod N) : (univ.biUnion (bad v)).card ≤ Fintype.card ι * 2 := by
    simpa only [card_univ] using
      (card_biUnion_le_card_mul univ (bad v) 2 (fun i _ => double_fiber _))
  have bound : ((univ.biUnion (bad y)) ∪ (univ.biUnion (bad z))).card <
      (univ : Finset (ZMod N)).card := by
    rw [card_univ,ZMod.card]
    exact (card_union_le _ _).trans_lt ((add_le_add (cb y) (cb z)).trans_lt (by omega))
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  have aux (i : ι) (v : ι → ZMod N)
      (e : (s i + t) + (s i + t) = -(v i + v i)) : t ∈ univ.biUnion (bad v) := by
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [← e]
    abel
  exact ⟨t,fun i => ⟨fun e => ht (mem_union_left _ (aux i y e)),
    fun e => ht (mem_union_right _ (aux i z e))⟩⟩

/-- Greedy step for the four lists of offsets. The old values in each list
    may repeat. The bound is on the sum of the four multiplicities. -/
theorem batch_choice [DecidableEq G] {j : ℕ} (S : Finset G)
    (offset : Fin 4 → G) (prev : Fin 4 → Fin j → G) (h : j < S.card) :
    ∃ x ∈ S, (∑ r : Fin 4,
      (univ.filter (fun i => x + offset r = prev r i)).card) ≤ 3 := by
  let score (x : G) (r : Fin 4) :=
    (univ.filter (fun i => x + offset r = prev r i)).card
  have one (r : Fin 4) (i : Fin j) :
      (∑ x ∈ S, if x + offset r = prev r i then (1 : ℕ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact add_right_cancel ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have bound (r : Fin 4) : (∑ x ∈ S, score x r) ≤ j := by
    calc
      _ = ∑ x ∈ S, ∑ i : Fin j, if x + offset r = prev r i then (1 : ℕ) else 0 := by
        simp only [score, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ i : Fin j, ∑ x ∈ S, if x + offset r = prev r i then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ ≤ ∑ _i : Fin j, (1 : ℕ) := sum_le_sum fun i _ => one r i
      _ = j := by simp
  by_contra! no
  have lower : S.card * 4 ≤ ∑ x ∈ S, ∑ r : Fin 4, score x r := by
    calc
      _ = ∑ _x ∈ S, (4 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun x hx => no x hx
  rw [sum_comm] at lower
  have upper := lower.trans (sum_le_sum (s := (univ : Finset (Fin 4))) (fun r _ => bound r))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at upper
  omega

#print axioms batch_choice
#print axioms double_fiber
#print axioms avoid_double
#print axioms potential
#print axioms avoid
#print axioms release
#print axioms assigned_good
#print axioms reindex
#print axioms absorb
end Kourovka.«20.100».Absorb
