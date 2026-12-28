/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import block_overlap

/-!
# Kourovka 20.12. Comparison tests requiring a single commensurator exclusion
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f : Alphabet →* G} {F : ℕ → Alphabet} {g : G}
variable {E : List (List ℕ)} {codes : List ℕ} {r : List ℕ}

/-- Use the first basis only, except for a positive power of y. -/
def oneBase (t : ℕ) : Prop :=
  t%3 = 0 ∨ (t%3 = 1 ∧ t/6%5 = 0 ∧ t/960%32 = 0)

instance (t : ℕ) : Decidable (oneBase t) := by unfold oneBase;infer_instance

omit [DecidableEq G] in
theorem axis_banned (h2 : HasUniqueNProd 2 G) (h : Beyond (f wx) (f wy)) (ok : oneBase k) :
    f (banned k) ≠ 1 := by
  classical
  rw [banned,map_pow]
  apply positive_power_ne h2 _ (Nat.zero_lt_succ _)
  rcases ok with a|⟨a,b,c⟩
  · apply banShape_ne
    simp only [a,banFirst,banSecond,signWord,↓reduceIte,zero_ne_one]
    split
    · exact h
    rw [map_inv];exact h.flip
  simp only [a,b,c,banFirst,one_ne_zero,↓reduceIte,banShape,pow_zero,mul_one,map_pow]
  exact positive_power_ne h2 h.ne_one (Nat.zero_lt_succ _)

omit [DecidableEq G] in
theorem axis_conflicts (h2 : HasUniqueNProd 2 G) (h : Beyond (f wx) (f wy))
    (ok : ∀ c ∈ codes, oneBase (c/8192%1048576)) (e : verifyCaps F E codes = true) :
    Rejects (fun i => f (F i) = g) E := by
  induction E generalizing codes with
  | nil => simp [Rejects]
  | cons a E ih =>
    cases codes with
    | nil => simp [verifyCaps] at e
    | cons k z =>
      rw [verifyCaps,Bool.and_eq_true] at e
      intro s hs
      rcases List.mem_cons.mp hs with rfl|m
      · intro hit
        have r := (turnRel_eval (f := f) _ (k%128)).mpr (relProof_eval hit (k/8589934592))
        rw [of_decide_eq_true e.1,testShift_eval] at r
        exact axis_banned h2 h (ok _ (List.mem_cons_self ..)) r
      exact ih (fun _ hz => ok _ (List.mem_cons_of_mem _ hz)) e.2 _ m

theorem disjoint_zero {X Y : Finset Alphabet} {M : Multiset Alphabet}
    (avoid : Disjoint (band (X.image f) b) (band (Y.image f) a))
    (sub : M.toFinset ⊆ (crossWords X Y).toFinset) : hits f (b*a⁻¹) M = 0 := by
  apply Multiset.countP_eq_zero.mpr
  intro w hw e
  have h := Multiset.mem_toFinset.mp (sub (Multiset.mem_toFinset.mpr hw))
  obtain ⟨⟨r,s⟩,m,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨hr,hs⟩ := mem_product.mp (show (r,s) ∈ X ×ˢ Y from m)
  change f (r⁻¹*s) = _ at e
  rw [map_mul,map_inv] at e
  have eq : f s*a = f r*b := by
    rw [inv_mul_eq_iff_eq_mul.mp e];group
  exact disjoint_left.mp avoid (mem_band.mpr ⟨_,mem_image_of_mem f hr,rfl⟩)
    (mem_band.mpr ⟨_,mem_image_of_mem f hs,eq⟩)

#print axioms axis_banned
#print axioms axis_conflicts
#print axioms disjoint_zero

end Kourovka.«20.12»
