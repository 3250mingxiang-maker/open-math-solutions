import FormalConjecturesUtil

/-!
# Parity constraints and ternary trees

A linear condition on the sign evaluations at the unsigned marks. The tree
calculation uses binary labels and compares the three child types up to
cyclic rotation. It applies to actual lists which need not be binary.
-/

namespace SylowParity

open Finset

section Marks
variable {I V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable [DecidableEq I]

/-- Each evaluation can be moved by a linear map which permutes all the
other evaluations with their multiplicities. -/
def Movable (s : Finset I) (v : I → V) : Prop :=
  ∀ i ∈ s, ∃ f : V →ₗ[ZMod 2] V, f (v i) ≠ v i ∧
    ∃ σ : Equiv.Perm I, (s.erase i).map σ.toEmbedding = s.erase i ∧
      ∀ j ∈ s.erase i, f (v j) = v (σ j)

variable {s : Finset I} {v : I → V}

theorem nonzero (h : Movable s v) {i : I} (hi : i ∈ s) : v i ≠ 0 := by
  obtain ⟨f,hf,_⟩ := h i hi
  exact fun hh => hf (by simp [hh])

theorem others_sum (h : Movable s v) {i : I} (hi : i ∈ s) :
    ∃ f : V →ₗ[ZMod 2] V, f (v i) ≠ v i ∧
       f (∑ j ∈ s.erase i, v j) = ∑ j ∈ s.erase i, v j := by
  obtain ⟨f,hf,σ,hs,he⟩ := h i hi
  refine ⟨f,hf,?_⟩
  rw [map_sum]
  calc
    _ = ∑ j ∈ s.erase i, v (σ j) := sum_congr rfl he
    _ = ∑ j ∈ (s.erase i).map σ.toEmbedding, v j := (sum_map (s.erase i) σ.toEmbedding v).symm
    _ = _ := by rw [hs]

theorem sum_ne_zero (h : Movable s v) (hs : s.Nonempty) :
    ∑ i ∈ s, v i ≠ 0 := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨f,hf,he⟩ := others_sum h hi
  intro bad
  rw [← sum_erase_add _ _ hi] at bad
  have eq := congrArg f bad
  rw [map_add,map_zero,he] at eq
  exact hf (add_left_cancel (eq.trans bad.symm))

theorem nonconstant (h : Movable s v) (hs : 2 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, v i ≠ v j := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨j,hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi]; omega : 0 < (s.erase i).card)
  obtain ⟨f,hf,σ,he,hg⟩ := h i hi
  have hk : σ j ∈ s.erase i := by
    rw [← he]
    exact mem_map.mpr ⟨j,hj,rfl⟩
  by_contra! eq
  apply hf
  calc
    f (v i) = f (v j) := congrArg f (eq i hi j (mem_erase.mp hj).2)
    _ = v (σ j) := hg j hj
    _ = v i := eq _ (mem_erase.mp hk).2 _ hi

theorem rank_two (h : Movable s v) (hs : 2 ≤ s.card)
    [Fintype V] : 2 ≤ Module.finrank (ZMod 2) V := by
  obtain ⟨i,hi,j,hj,hij⟩ := nonconstant h hs
  classical
  have small := card_le_univ ({0,v i,v j} : Finset V)
  have hi' := nonzero h hi
  have hj' := nonzero h hj
  have he : ({0,v i,v j} : Finset V).card = 3 := by
    simp [Ne.symm hi', Ne.symm hj', hij]
  rw [he,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at small
  by_contra! hlt
  have bound := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show Module.finrank (ZMod 2) V ≤ 1 by omega)
  omega

end Marks


section Triple
variable {A : Type}

/-- A free assignment of the child types at a ternary join. -/
def Mixed (a b c : A) : Prop := ¬(a = b ∧ b = c)

def maj (x y z : Bool) := (x && y) || (y && z) || (z && x)

/-- The required bit need only agree when the actual type is forced. -/
def Tracks (p : A → Bool) (S : Set A) (x : Bool) : Prop :=
  ∀ a ∈ S, (∀ b ∈ S, a = b) → p a = x

theorem mixed_choice {p : A → Bool} {S T U : Set A} {x y z : Bool}
    (hx : Tracks p S x) (hy : Tracks p T y) (hz : Tracks p U z)
    (hs : S.Nonempty) (ht : T.Nonempty) (hu : U.Nonempty) (hm : Mixed x y z) :
    ∃ a ∈ S, ∃ b ∈ T, ∃ c ∈ U, Mixed a b c := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  obtain ⟨c,hc⟩ := hu
  by_contra! bad
  have eq (i) (hi : i ∈ S) (j) (hj : j ∈ T) (k) (hk : k ∈ U) :
      i=j ∧ j=k := not_not.mp (bad i hi j hj k hk)
  obtain ⟨ab,bc⟩ := eq _ ha _ hb _ hc
  have ex := hx a ha (fun i hi => ab.trans (eq _ hi _ hb _ hc).1.symm)
  have ey := hy b hb (fun j hj => bc.trans (eq _ ha _ hj _ hc).2.symm)
  have ez := hz c hc (fun k hk => bc.symm.trans (eq _ ha _ hb _ hk).2)
  exact hm ⟨ex.symm.trans ((congrArg p ab).trans ey),ey.symm.trans ((congrArg p bc).trans ez)⟩

/-- If a mixed triple is forced up to cyclic permutation, changing one
child must make it constant. Therefore opposite unequal entries force the
third type. This version takes just those three implications as hypotheses. -/
theorem majority_forced {p : A → Bool} {S T U : Set A} {x y z : Bool}
    (hx : Tracks p S x) (hy : Tracks p T y) (hz : Tracks p U z)
    {a b c : A} (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ U)
    (hm : Mixed a b c)
    (sa : b ≠ c → ∀ t ∈ S, a = t)
    (sb : a ≠ c → ∀ t ∈ T, b = t)
    (sc : a ≠ b → ∀ t ∈ U, c = t) :
    maj (p a) (p b) (p c) = maj x y z := by
  by_cases ab : a=b
  · have bc : b ≠ c := fun e => hm ⟨ab,e⟩
    have ax := hx a ha (sa bc)
    have by' := hy b hb (sb (ab.symm ▸ bc))
    have xy : x=y := ax.symm.trans ((congrArg p ab).trans by')
    rw [ax,by',xy]
    cases y <;> cases z <;> cases p c <;> rfl
  have cz := hz c hc (sc ab)
  by_cases ac : a=c
  · have bc : b ≠ c := fun e => ab (ac.trans e.symm)
    have ax := hx a ha (sa bc)
    have xz : x=z := ax.symm.trans ((congrArg p ac).trans cz)
    rw [ax,cz,xz]
    cases z <;> cases y <;> cases p b <;> rfl
  have by' := hy b hb (sb ac)
  by_cases bc : b=c
  · have yz : y=z := by'.symm.trans ((congrArg p bc).trans cz)
    rw [by',cz,yz]
    cases z <;> cases x <;> cases p a <;> rfl
  rw [hx a ha (sa bc),by',cz]

theorem invert_join {x y z : ZMod 2} (h : Mixed x y z) :
    x+y+z+1 = (if x=y then x else z) := by
  have hy : ∀ v : ZMod 2, v=0 ∨ v=1 := by decide
  rcases hy x with rfl|rfl <;> rcases hy y with rfl|rfl <;> rcases hy z with rfl|rfl <;>
    first | rfl | exact (h ⟨rfl,rfl⟩).elim

end Triple

end SylowParity

#print axioms SylowParity.nonzero
#print axioms SylowParity.others_sum
#print axioms SylowParity.sum_ne_zero
#print axioms SylowParity.nonconstant
#print axioms SylowParity.rank_two
#print axioms SylowParity.mixed_choice
#print axioms SylowParity.majority_forced
#print axioms SylowParity.invert_join
