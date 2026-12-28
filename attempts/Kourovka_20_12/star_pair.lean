/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import star_start
public import turn_words

/-!
# Kourovka 20.12. A pair of free positive generators from the middle star
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

theorem ThreeMarks.star_injective (H : ThreeMarks A B C a b p treeStar)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty) :
    Set.InjOn (turnRead a) {l | TurnWord l} :=
  (H.two_starts h2 bad hc).injective

def starEncode : List Bool → List (Fin 3)
  | [] => []
  | false::l => 0::starEncode l
  | true::l => 2::1::0::starEncode l

theorem star_unique : Function.Injective starEncode := by
  intro l
  induction l with
  | nil =>
    rintro (_|⟨_|_,r⟩) e <;> simp [starEncode] at e ⊢
  | cons i l ih =>
    rintro (_|⟨_|_,r⟩) e <;> cases i <;> simp [starEncode] at e ⊢ <;> exact ih e

theorem star_valid (l : List Bool) : TurnWord (0 :: starEncode l) := by
  induction l with
  | nil => exact List.IsChain.singleton _
  | cons i l ih =>
    cases i
    · exact List.isChain_cons_cons.mpr ⟨by decide,ih⟩
    · exact List.isChain_cons_cons.mpr ⟨by decide,List.isChain_cons_cons.mpr
        ⟨by decide,List.isChain_cons_cons.mpr ⟨by decide,ih⟩⟩⟩

def PositivePair (u v : G) : Prop :=
  Function.Injective (fun l : List Bool => (l.map (fun i => if i then v else u)).prod)

def starShort (a : Fin 3 → G) : G := turnStep a 0
def starLong (a : Fin 3 → G) : G := turnStep a 2 * turnStep a 1 * turnStep a 0

omit [DecidableEq G] in
theorem star_read (a : Fin 3 → G) (l : List Bool) :
    turnRead a (starEncode l) =
    (l.map (fun i => if i then starLong a else starShort a)).prod := by
  induction l with
  | nil => simp [turnRead,starEncode]
  | cons i l ih =>
    cases i <;> simp [starEncode,turnRead_cons,ih,starShort,starLong,mul_assoc]

theorem ThreeMarks.star_positive (H : ThreeMarks A B C a b p treeStar)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty) :
    PositivePair (starShort a) (starLong a) := by
  intro l r eq
  apply star_unique
  apply H.star_injective h2 bad hc (List.IsChain.tail (star_valid l))
    (List.IsChain.tail (star_valid r))
  simp only [List.tail_cons,star_read]
  exact eq


def unsignedWord (l : List Bool) := l.map (fun i => (i,true))

theorem unsigned_reduced (l : List Bool) : FreeGroup.IsReduced (unsignedWord l) := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons i l ih =>
    cases l with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons j r => exact List.IsChain.cons_cons (fun _ => rfl) ih

omit [DecidableEq G] in
theorem freeTwo.positive (f : freeTwo x y) : PositivePair x y := by
  intro l r eq
  have same : FreeGroup.mk (unsignedWord l) = FreeGroup.mk (unsignedWord r) := by
    apply f
    simpa only [FreeGroup.lift_mk,unsignedWord,List.map_map,Function.comp_def,Bool.cond_true] using eq
  have e := FreeGroup.reduce.sound same
  rw [(unsigned_reduced l).reduce_eq,(unsigned_reduced r).reduce_eq] at e
  simpa [unsignedWord,Function.comp_def] using congrArg (List.map Prod.fst) e

#print axioms ThreeMarks.star_injective
#print axioms star_unique
#print axioms star_valid
#print axioms star_read
#print axioms ThreeMarks.star_positive
#print axioms unsigned_reduced
#print axioms freeTwo.positive

end Kourovka.«20.12»
