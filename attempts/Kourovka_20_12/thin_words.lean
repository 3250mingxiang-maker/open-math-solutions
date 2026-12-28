/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import separate_inputs

/-!
# Kourovka 20.12. Multiplicity two outside the forbidden suffix quotients
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f : Alphabet →* G} {M : Multiset Alphabet} {H : Finset Alphabet}

def thinWords (M : Multiset Alphabet) (H : Finset Alphabet) :=
  (M.filter (· ∉ H)).toFinset

def qqWords (a : Alphabet) := thinWords (pairCross a) qqForbidden
def qsWords (a : Alphabet) := thinWords (pairLossWords a) qsForbidden

def qqList := qqWords wx ∪ qqWords wy
def qsList := qsWords wx ∪ qsWords wy

def TwiceThin (M : Multiset Alphabet) (H : Finset Alphabet) : Prop :=
  M.filter (· ∉ H) ≤ (thinWords M H).val + (thinWords M H).val

instance (M : Multiset Alphabet) (H : Finset Alphabet) : Decidable (TwiceThin M H) := by
  unfold TwiceThin
  infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem twice_thin_tables :
    TwiceThin (pairCross wx) qqForbidden ∧ TwiceThin (pairCross wy) qqForbidden ∧
    TwiceThin (pairLossWords wx) qsForbidden ∧ TwiceThin (pairLossWords wy) qsForbidden ∧
    Disjoint (qqWords wx) (qqWords wy) ∧ Disjoint (qsWords wx) (qsWords wy) ∧
    #qqList = 36 ∧ #qsList = 24 := by decide +kernel

theorem TwiceThin.bound (d : TwiceThin M H) (out : ∀ t, f t = g → t ∉ H) :
    hits f g M ≤ 2 * hits f g (thinWords M H).val := by
  have h : hits f g (M.filter (· ∉ H)) = hits f g M := by
    unfold hits
    rw [Multiset.countP_filter]
    apply Multiset.countP_congr rfl
    intro t _
    exact propext ⟨And.left,fun e => ⟨e,out t e⟩⟩
  rw [← h,two_mul,← hits_add]
  exact Multiset.countP_le_of_le _ d

theorem thin_tables (a : Alphabet) (ha : a = wx ∨ a = wy) :
    TwiceThin (pairCross a) qqForbidden ∧ TwiceThin (pairLossWords a) qsForbidden := by
  obtain ⟨l,r,x,y,_⟩ := twice_thin_tables
  rcases ha with rfl|rfl
  · exact ⟨l,x⟩
  exact ⟨r,y⟩

#print axioms twice_thin_tables
#print axioms TwiceThin.bound
#print axioms thin_tables

end Kourovka.«20.12»
