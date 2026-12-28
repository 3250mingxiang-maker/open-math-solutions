/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import triangle_bound

/-!
# Kourovka 20.12. Comparison bounds with one extra assumed identity
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w V : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i : ℕ}
variable {C T : List Alphabet} {A B : Finset Alphabet} {u v p q : Alphabet} {s : List ℕ}

variable {b : G} {Y : List Bin} {M : Multiset Alphabet} {codes late : List ℕ}

/-- Even indices retain the catalog. The next index prefixes the extra relator. -/
def extraKey (w : ℕ → Alphabet) (p : Alphabet) (i : ℕ) :=
  if i % 2 = 0 then w (i/2) else p*w (i/2)

def extraSet : List ℕ → List ℕ
  | [] => []
  | i::t => ((i::t).map (2*·)) ++ [2*i+1]

theorem Together.extra (h : Together (fun j => f (w j) = b) s) (a : f p = 1) :
    Together (fun j => f (extraKey w p j) = b) (extraSet s) := by
  cases s with
  | nil => simp [Together,extraSet]
  | cons i t =>
    intro j hj
    rw [extraSet,List.mem_append] at hj
    rcases hj with l|r
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp l
      rw [extraKey,ite_eq_left (by omega),show 2*k/2 = k by omega]
      exact h k hk
    rw [List.mem_singleton.mp r,extraKey,ite_eq_right (by omega),show (2*i+1)/2 = i by omega,
      map_mul,a,one_mul]
    exact h i (List.mem_cons_self ..)

def BinTest (w : ℕ → Alphabet) (p : Alphabet) (M : Multiset Alphabet) (n : ℕ)
    (Y : List Bin) (codes late : List ℕ) : Prop :=
  binWords w Y = M ∧
  verifyCaps w (Y.flatMap binPairs) codes = true ∧
  verifyCaps (extraKey w p) ((excesses [] n Y).map extraSet) late = true

instance (w : ℕ → Alphabet) (p : Alphabet) (M : Multiset Alphabet) (n : ℕ)
    (Y : List Bin) (codes late : List ℕ) : Decidable (BinTest w p M n Y codes late) := by
  unfold BinTest
  infer_instance

theorem BinTest.limit [DecidableEq G] (h : BinTest w p M n Y codes late)
    (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) (a : f p = 1) (b : G) :
    hits f b M ≤ n := by
  rw [← h.1]
  apply bin_limit (s := []) (by simp [Together]) (verifyCaps_sound h2 d h.2.1)
  intro r hr q
  exact verifyCaps_sound h2 d h.2.2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩) (q.extra a)

def jointTest (p q : Alphabet) (i : ℕ) :=
  certHit (labelAt [1,p,q]) [0,1,2] i

theorem jointTest_sound (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (ok : jointTest p q i = true) : f p = 1 → f q ≠ 1 := by
  intro a b
  apply certHit_sound (g := (1:G)) (s := [0,1,2]) (w := labelAt [1,p,q]) h2 d ok
  simp [Together,labelAt,a,b]

#print axioms Together.extra
#print axioms BinTest.limit
#print axioms jointTest_sound

end Kourovka.«20.12»
