/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import rup_rules

/-!
# Kourovka 20.12. Bit streams for the two parallel exclusions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

/-- A branch consumes the low bit of its index. All functions below
are total, including on malformed tables. Soundness will only use
the actual values of the decoded naturals. -/
def Pages.lookup : Pages → ℕ → ℕ
  | .data x, _ => x
  | .join l r, i => bif Nat.beq (Nat.land i 1) 0 then l.lookup (Nat.shiftRight i 1)
                   else r.lookup (Nat.shiftRight i 1)

def Pages.readNat (p : Pages) (stride width mask i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (p.lookup (Nat.div i stride)) (Nat.mul (Nat.mod i stride) width)) mask

/-- Extract an integer of variable bit length. A long entry may use a
page of its own, since only the initial offset must fit the stride. -/
def Pages.readStream (p : Pages) (stride width v : ℕ) : ℕ :=
  let pos := Nat.land v 67108863
  let size := Nat.shiftRight v 26
  let high := Nat.shiftRight (p.lookup (Nat.div pos stride)) (Nat.mul (Nat.mod pos stride) width)
  Nat.land high (Nat.sub (Nat.shiftLeft 1 (Nat.mul width size)) 1)

def clauseBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => bif Nat.beq v 0 then 0 else
    Nat.lor (Nat.shiftLeft 1 (Nat.land v 8191)) (clauseBits n (Nat.shiftRight v 13))

def clauseEntry (extra : Pages) (v : ℕ) : ℕ :=
  bif Nat.ble 549755813888 v then
    clauseBits 8191 (extra.readStream 2048 13 (Nat.land v 549755813887))
  else clauseBits 3 v

def clauseTable (short extra : Pages) (i : ℕ) : ℕ :=
  fetch (clauseEntry extra) (short.readNat 512 40 1099511627775 i)

def stepTable (ranges rows : Pages) (first i : ℕ) : ℕ :=
  fetch (rows.readStream 512 33) (ranges.readNat 512 40 1099511627775 (Nat.sub i first))

theorem rup_end {M : ℕ → ℕ} (h : ForbidRange (OffLit P) M 0 n) (lo : i < n)
    (e : M i = 0) : False := by
  have b := h.start lo
  rw [e] at b
  exact b (AllOn.zero _)

#print axioms rup_end

end Kourovka.«20.12»
