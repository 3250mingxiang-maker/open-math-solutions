/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import tight_sides

/-!
# Kourovka 20.12. Decomposition into as many tight sets as the contact deficit
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- A partition of the inputs and their selected contacts into tight parts. -/
structure ContactPartition (L R T D : Finset G) (k : ℕ) (f g : G → ℕ) : Prop where
  onInput : ∀ a ∈ T, f a < k
  onOutput : ∀ a ∈ D, g a < k
  tight : ∀ i < k, TightContacts L R (T.filter fun a => f a = i) (D.filter fun a => g a = i)

def paint (S : Finset G) (f : G → ℕ) := fun a => if a ∈ S then 0 else f a + 1

omit [Group G] in
theorem paint_zero (hs : S ⊆ T) (f : G → ℕ) : (T.filter fun a => paint S f a = 0) = S := by
  ext a
  rw [mem_filter,paint]
  by_cases ha : a ∈ S
  · simp [ha,hs ha]
  simp [ha]

omit [Group G] in
theorem paint_succ (T S : Finset G) (f : G → ℕ) (i : ℕ) :
    (T.filter fun a => paint S f a = i+1) = ((T \ S).filter fun a => f a = i) := by
  ext a
  rw [mem_filter,mem_filter,mem_sdiff,paint]
  by_cases ha : a ∈ S <;> simp [ha]

omit [Group G] in
theorem paint_bound {f : G → ℕ} (h : ∀ a ∈ T \ S, f a < k) :
    ∀ a ∈ T, paint S f a < k+1 := by
  intro a ha
  by_cases b : a ∈ S
  · simp [paint,b]
  simpa only [paint,ite_eq_right b,Nat.succ_lt_succ_iff] using
    Nat.succ_lt_succ (h a (mem_sdiff.mpr ⟨ha,b⟩))

theorem ContactPartition.add {f g : G → ℕ}
    (d : ContactPartition L R (T \ S) (D \ P) k f g)
    (s : S ⊆ T) (p : P ⊆ D) (m : TightContacts L R S P) :
    ContactPartition L R T D (k+1) (paint S f) (paint P g) := by
  refine ⟨paint_bound d.onInput,paint_bound d.onOutput,?_⟩
  intro i hi
  cases i with
  | zero => rwa [paint_zero s,paint_zero p]
  | succ i =>
    rw [paint_succ,paint_succ]
    exact d.tight i (Nat.lt_of_succ_lt_succ hi)

theorem CommonOutputs.partition (d : CommonOutputs L R T D)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R) :
    ∃ f g, ContactPartition L R T D (#T - #D) f g := by
  induction T using Finset.strongInductionOn generalizing D with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|⟨a,ha⟩
    · subst T
      have z := d.left
      simp only [mul_empty,subset_empty] at z
      subst D
      exact ⟨fun _ => 0,fun _ => 0,by constructor <;> simp⟩
    obtain ⟨P,p,S,s,ain,h,no⟩ := d.max_part pr eq sep ha
    obtain ⟨f,g,c⟩ := ih _ (sdiff_ssubset s ⟨_,ain⟩) (d.remainder eq no)
    have w := h.full
    have q := card_le_card s
    have y := card_le_card p
    have lt := d.bound pr eq sep ⟨a,ha⟩
    have n : #T - #D = #(T \ S) - #(D \ P) + 1 := by
      rw [card_sdiff_of_subset s,card_sdiff_of_subset p]
      omega
    rw [n]
    exact ⟨_,_,c.add s p h⟩

#print axioms paint_zero
#print axioms paint_succ
#print axioms paint_bound
#print axioms ContactPartition.add
#print axioms CommonOutputs.partition

end Kourovka.«20.12»
