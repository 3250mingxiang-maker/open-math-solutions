/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import coset_band

/-!
# Kourovka 20.12. Aligning the two parts simultaneously at every level
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}


theorem CosetBand.segment (s : CosetBand H E F y n)
    (comm : AbelianInside H) (ne : E.Nonempty) :
    ∃ T : ℕ → Finset G, T n = F^n ∧ (T 0).Nonempty ∧
      (∀ i < n, T i * F = T (i+1) * E) ∧ (∀ i ≤ n, InBand H y i (T i)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,by simp,by simp,by simp,?_⟩
    intro i hi u hu
    rw [Finset.mem_one] at hu
    simp [hu,show i = 0 by omega]
  | succ n ih =>
    obtain ⟨T,top,start,align,sub⟩ := ih (s.shorter (Nat.le_succ _))
    let R := bandImage E y (n+1)
    let V := fun i => if i ≤ n then R*T i else F^(n+1)
    have low (i : ℕ) (le : i ≤ n) : V i = R*T i := by simp [V,le]
    have high : V (n+1) = F^(n+1) := by simp [V]
    refine ⟨V,high,?_,?_,?_⟩
    · rw [low _ (Nat.zero_le n)]
      exact (ne.image _).mul start
    · intro i hi
      by_cases h : i = n
      · subst i
        rw [low _ le_rfl,high,top,mul_assoc,← pow_succ]
        exact s.exchange comm
      rw [low i (by omega),low (i+1) (by omega),mul_assoc,align i (by omega),mul_assoc]
    intro i hi
    by_cases h : i = n+1
    · rw [h,high]
      exact s.powers
    have small : i ≤ n := by omega
    rw [low i small]
    intro u hu
    obtain ⟨q,mq,w,mw,rfl⟩ := mem_mul.mp hu
    obtain ⟨a,ma,rfl⟩ := mem_image.mp mq
    rw [mul_assoc _ w]
    exact H.mul_mem (s.first (n+1) le_rfl _ ma) (sub i small _ mw)

theorem CosetBand.aligned (s : CosetBand H E F y n)
    (comm : AbelianInside H) (ne : E.Nonempty) :
    ∃ T : ℕ → Finset G, AlignedRows H E F T n := by
  obtain ⟨T,_,start,align,sub⟩ := s.segment comm ne
  refine ⟨T,start,align,?_,?_⟩
  · intro i le
    exact (sub i le).guards (t := 1) (fun a ha => by simpa using s.first _ le a ha)
  intro i le
  exact (sub i le).guards (s.second i le)

#print axioms CosetBand.segment
#print axioms CosetBand.aligned

end Kourovka.«20.12»
