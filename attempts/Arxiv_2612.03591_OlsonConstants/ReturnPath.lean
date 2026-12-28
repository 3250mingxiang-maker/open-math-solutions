/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Fee

/-!
# From a short progression to the restored interval
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A C : Finset G} {q L : ℕ} [NeZero q] {p : G →+ ZMod q}
  {f g : G → G × ℤ} {B : ℤ}

omit [Fintype G] [NeZero q] in
theorem covers_congr (same : ∀ i ∈ C, g i = f i)
    (seed : Covers p C g B (weight C g-B)) : Covers p C f B (weight C f-B) := by
  have hw : weight C g = weight C f := congrArg Prod.snd (sum_congr rfl same)
  rw [hw] at seed
  intro j lo hi x hx
  have hr : reps C g (x,j) = reps C f (x,j) := by
    apply filter_congr
    intro D hD
    rw [sum_congr rfl (show ∀ i ∈ D, g i = f i from fun i hi => same i (mem_powerset.mp hD hi))]
  rw [← hr]
  exact seed j lo hi x hx

theorem initial_coverage (seeds : IntervalSeeds)
    (sub : C ⊆ A) (hc : 720 ≤ C.card) (ha : IsZeroSumFree C) (onto : Function.Surjective p)
    (align : Oriented A p f) (hl : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*C.card)
    (box : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ B, EndpointSize (Nat.card p.ker) C.card B ∧ Covers p C f B (weight C f-B) := by
  obtain ⟨g,hg,same⟩ := orient_subset sub align
  have cap := headroom ha hg
  obtain ⟨B,size,cov⟩ := seeds G q p C g L hc ha onto hg hl short
    (fun i hi => by rw [same _ hi]; exact box _ hi) cap
  exact ⟨B,size,covers_congr same cov⟩

omit [NeZero q] in
theorem restore_interval (sub : C ⊆ A) (hm : 1000 ≤ A.card)
    (hc : 720 ≤ C.card) (low : 18*A.card < 25*C.card) (ha : IsZeroSumFree A)
    (crit : Critical A) (onto : Function.Surjective p) (align : Oriented A p f)
    (short : 10*Nat.card p.ker < 13*C.card)
    (cap : KernelBounds (Nat.card p.ker) (zeros A f)) (size : EndpointSize (Nat.card p.ker) C.card B)
    (start : Covers p C f B (weight C f-B)) : Covers p A f B (weight A f-B) := by
  have le := card_le_card sub
  have hf := fee_bound hc short cap size
  obtain ⟨hp,nn,_,R,hr,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  have steps : Chain C f (fun _ => (sums A id).card) A :=
    path sub (by rw [eq,signed_card hr])
  exact recover steps onto start hp nn inj rfl le_rfl cap.1 hf
    (fun k hk _ => room_bound hm low hk le (budget (by omega) crit))

theorem window_estimate {r : ℕ} {Z : Finset G} (progressions : ShortProgressions)
    (seeds : IntervalSeeds) (ends : TightEnds) (ha : IsZeroSumFree A) (crit : Critical A)
    (hm : 1000 ≤ A.card) (sub : C ⊆ A) (low : 18*A.card < 25*C.card)
    (data : Window r C Z) : Estimate A := by
  have hc : 720 ≤ C.card := by omega
  obtain ⟨q,p,L,hq,onto,hl,short,box⟩ := progressions G r C Z data
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨B,size,start⟩ := initial_coverage seeds sub hc data.free onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  have hi : 10*Nat.card p.ker < 13*C.card := by
    nlinarith [Nat.mul_le_mul_right (Nat.card p.ker) hl]
  have le := card_le_card sub
  have cap := headroom ha align
  have final := restore_interval sub hm hc low ha crit onto align hi cap size start
  have sat := ends G q p A f C.card B hm hc le ha crit onto align hi cap size final
  exact settled onto ha align sat (by omega)

theorem generated_estimate (progressions : ShortProgressions)
    (seeds : IntervalSeeds) (ends : TightEnds) (prior : Prior G A.card (sums A id).card)
    (ha : IsZeroSumFree A) (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (hm : 1000 ≤ A.card) : Estimate A := by
  by_cases crit : Critical A
  case neg => exact outside crit
  obtain ⟨C,sub,lo,Z,data⟩ := find_window hm prior rfl ha gen (budget (by omega) crit)
  exact window_estimate progressions seeds ends ha crit hm sub
    (by omega) data

#print axioms covers_congr
#print axioms initial_coverage
#print axioms restore_interval
#print axioms window_estimate
#print axioms generated_estimate

end Arxiv.«2612.03591».Threshold
