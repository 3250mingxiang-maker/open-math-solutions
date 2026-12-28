/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import block_limits
public import short435

/-!
# Kourovka 20.12. Excluding the mixed marking entirely in the kernel
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem no_chains (x y u : G) : ¬ ChainCase x y u := by
  rintro (⟨v,h,none⟩|⟨v,h,none⟩)
  · obtain ⟨f,rfl,rfl,_⟩ := word_model h.mixed.up h.dir
    have k := lower_d_three h.mixed.up h.dir h.total
    have l := h.small_chains none
    omega
  obtain ⟨f,rfl,rfl,_⟩ := word_model h.mixed.up h.dir
  have k := lower_d_four h.mixed.up h.dir h.total
  have l := h.small_chains none
  omega

theorem no_forks (x y u : G) : ¬ ForkCase x y u := by
  rintro (⟨v,h,p⟩|⟨v,h,p⟩)
  · have r : Fork x y u v (forkThree x y v) := ⟨h,p,by simp [forkThree]⟩
    obtain ⟨f,rfl,rfl,_⟩ := word_model h.mixed.up h.dir
    have k := lower_f_three h.mixed.up h.dir h.total
    have l := r.low_tones k
    have m := lower_tones h.mixed.up h.dir h.total
    omega
  have r : Fork x y u (x⁻¹*y*x⁻¹) (forkFour x y v) := ⟨h,p,by simp [forkFour]⟩
  obtain ⟨f,rfl,rfl,_⟩ := word_model h.mixed.up h.dir
  have k := lower_f_four h.mixed.up h.dir h.total
  have l := r.four_small rfl
  omega

theorem no_twelve (x y u : G) (C : Finset G) : ¬ Twelve x y u C := by
  intro h
  rcases h.forms with k|k|k
  · exact no_chains _ _ _ k
  · exact no_forks _ _ _ k
  exact no_forks _ _ _ k

/-- This exclusion holds for any group with binary unique products. -/
theorem no_85 (h2 : HasUniqueNProd 2 G) (x y u v w : G) : ¬ MarkedWords x y y x x u v w :=
  fun g => no_twelve x y u _ (twelve_85 h2 g)

theorem reduce_parallel_435 (h2 : HasUniqueNProd 2 G)
    (case71 : ∀ x y u v w : G, ShortGrid x y u v w → ¬ MarkedWords x y x 1 1 u v w)
    (case72 : ∀ x y u v w : G, ShortGrid x y u v w → ¬ MarkedWords x y x 1 x u v w)
    (V : Fin 3 → Finset G) (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g :=
  reduce_short_435 h2 case71 case72 (fun x y u v w _ => no_85 h2 x y u v w) V cb ends

#print axioms no_chains
#print axioms no_forks
#print axioms no_twelve
#print axioms no_85
#print axioms reduce_parallel_435

end Kourovka.«20.12»
