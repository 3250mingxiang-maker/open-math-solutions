/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import maskresolve

/-!
# Kourovka 20.12. Packed integer inputs for the covering checker
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

/-- The lowest bit of the page number chooses the first branch. A
page is a single natural number, with its first entry in the low bits.
There are no assumptions about balance, field widths or padding. -/
inductive Pages where
  | data (x : ℕ)
  | join (l r : Pages)

def Pages.get : Pages → ℕ → ℕ
  | .data x, _ => x
  | .join l r, i => if i%2 = 0 then l.get (i/2) else r.get (i/2)

def Pages.field (table : Pages) (width stride i : ℕ) : ℕ :=
  (table.get (i/stride) >>> ((i%stride)*width)) % (2^width)

/-- Source lines can be split at arbitrary offsets. -/
def segment (verify : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => segment verify i n && verify (i+n)

theorem segment_at {verify : ℕ → Bool} (h : segment verify i n = true)
    (lo : i ≤ j) (hi : j < i+n) : verify j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [segment,Bool.and_eq_true] at h
    by_cases eq : j = i+n
    · exact eq ▸ h.2
    exact ih h.1 (by omega)

theorem segment_add {verify : ℕ → Bool} (h : segment verify i n = true)
    (k : segment verify (i+n) m = true) : segment verify i (n+m) = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [segment,Bool.and_eq_true] at k
    rw [Nat.add_succ,segment,Bool.and_eq_true,← Nat.add_assoc]
    exact ⟨ih k.1,k.2⟩

theorem coverRun_segment {M : ℕ → ℕ} {D : ℕ → List ℕ} {data : ℕ → ℕ} :
    coverRun M D data i n = segment (fun j => coverLine M D j (data j)) i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coverRun,ih,segment]

#print axioms segment_at
#print axioms segment_add
#print axioms coverRun_segment

end Kourovka.«20.12»
