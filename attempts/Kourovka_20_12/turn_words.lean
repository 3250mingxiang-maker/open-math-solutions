/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import turn_paths

/-!
# Kourovka 20.12. Different directed words have different products
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {E F : Finset (G × Fin 3)} {a : Fin 3 → G} {x y z s t g : G}
variable {i j k h : Fin 3} {e : G × Fin 3}

variable {l r : List (Fin 3)} {m n : ℕ}

def TurnWord (l : List (Fin 3)) : Prop :=
  l.IsChain (fun i j => turn3 i ≠ j)

def turnStep (a : Fin 3 → G) (i : Fin 3) := (a i)⁻¹ * a (turn3 i)
def turnRead (a : Fin 3 → G) (l : List (Fin 3)) := (l.map (turnStep a)).prod

omit [DecidableEq G] in
theorem turnRead_single (a : Fin 3 → G) (i : Fin 3) : turnRead a [i] = turnStep a i := by
  simp [turnRead]

omit [DecidableEq G] in
theorem turnRead_cons (a : Fin 3 → G) (i : Fin 3) (l : List (Fin 3)) :
    turnRead a (i :: l) = turnStep a i * turnRead a l := by simp [turnRead]

omit [DecidableEq G] in
theorem turnRead_end (a : Fin 3 → G) (l : List (Fin 3)) (i : Fin 3) :
    turnRead a (l ++ [i]) = turnRead a l * turnStep a i := by simp [turnRead]

theorem TurnWord.path (w : TurnWord l) (ne : l ≠ []) (a : Fin 3 → G) (s : G) :
    ∃ E, TurnPath a E s (s * turnRead a l) (l.head ne) (l.getLast ne) := by
  induction l generalizing s with
  | nil => contradiction
  | cons i l ih =>
    let d : G × Fin 3 := (s * (a i)⁻¹,i)
    have one := TurnPath.one a d
    have first : begins a d = s := inv_mul_cancel_right s (a i)
    have last : finishes a d = s * turnStep a i := mul_assoc _ _ _
    rw [first,last] at one
    cases l with
    | nil =>
      rw [turnRead_single]
      exact ⟨_,one⟩
    | cons j l =>
      have c := List.isChain_cons_cons.mp w
      obtain ⟨E,e⟩ := ih c.2 (by simp) (s * turnStep a i)
      rw [turnRead_cons,← mul_assoc,List.getLast_cons_cons]
      exact ⟨_,one.join e c.1⟩

def ShortTurns (a : Fin 3 → G) (n : ℕ) : Prop :=
  ∀ u v : List (Fin 3), u.length + v.length ≤ n →
    TurnWord u → TurnWord v → turnRead a u = turnRead a v → u = v

omit [DecidableEq G] in
theorem turnStep_three (a : Fin 3 → G) (i : Fin 3) :
    turnStep a i * turnStep a (turn3 i) * turnStep a (turn3 (turn3 i)) = 1 := by
  simp [turnStep,turn_cycle,mul_assoc]

theorem ShortTurns.no_return (short : ShortTurns a n) (stop : TwoStarts a)
    (w : TurnWord l) (len : l.length ≤ n+1) (eq : turnRead a l = 1) : l = [] := by
  cases l with
  | nil => rfl
  | cons i l =>
    exfalso
    obtain ⟨F,path⟩ := w.path (by simp) a 1
    rw [eq,one_mul,List.head_cons] at path
    have endpt := path.no_loop stop
    rcases List.eq_nil_or_concat' l with rfl|⟨s,j,rfl⟩
    · exact (show ∀ t, turn3 t ≠ t by decide) i endpt
    rw [List.getLast_cons (show s ++ [j] ≠ [] by simp),List.getLast_concat] at endpt
    have last : j = turn3 (turn3 i) := by
      rw [← endpt,turn_cycle]
    subst j
    rw [turnRead_cons,turnRead_end,← mul_assoc] at eq
    have e : turnRead a s = turnRead a [turn3 i] := by
      rw [turnRead_single]
      exact mul_left_cancel (mul_right_cancel (eq.trans (turnStep_three a i).symm))
    have valid : TurnWord s := (List.IsChain.tail w).left_of_append
    have size : s.length + [turn3 i].length ≤ n := by simp at len ⊢;omega
    have same := short _ _ size valid (List.IsChain.singleton _) e
    subst s
    exact (List.isChain_cons_cons.mp w).1 rfl

theorem ShortTurns.increase (short : ShortTurns a n) (stop : TwoStarts a) :
    ShortTurns a (n+1) := by
  intro u v size hu hv eq
  by_cases nu : u = []
  · subst u
    exact (short.no_return stop hv (by simpa using size)
      (eq.symm.trans (by simp [turnRead]))).symm
  by_cases nv : v = []
  · subst v
    exact short.no_return stop hu (by simpa using size)
      (eq.trans (by simp [turnRead]))
  by_cases heads : u.head nu = v.head nv
  · cases u with
    | nil => contradiction
    | cons i l =>
      cases v with
      | nil => contradiction
      | cons j r =>
        simp only [List.head_cons] at heads
        subst j
        rw [turnRead_cons,turnRead_cons] at eq
        have et := short l r (by simp at size;omega) (List.IsChain.tail hu)
          (List.IsChain.tail hv) (mul_left_cancel eq)
        rw [et]
  by_cases lasts : u.getLast nu = v.getLast nv
  · have su := List.dropLast_append_getLast nu
    have sv := List.dropLast_append_getLast nv
    have eq' : turnRead a u.dropLast = turnRead a v.dropLast := by
      apply mul_right_cancel (b := turnStep a (v.getLast nv))
      rw [← turnRead_end,← turnRead_end,← lasts,su,lasts,sv]
      exact eq
    have et := short _ _ (by
      simp only [List.length_dropLast]
      have pu := List.length_pos_of_ne_nil nu
      have pv := List.length_pos_of_ne_nil nv
      omega) (List.IsChain.dropLast hu) (List.IsChain.dropLast hv) eq'
    exact su.symm.trans ((congrArg₂ (· ++ ·) et (congrArg (fun i => [i]) lasts)).trans sv)
  obtain ⟨F,path⟩ := hu.path nu a 1
  obtain ⟨D,other⟩ := hv.path nv a 1
  rw [eq] at path
  exact (path.no_merge other stop heads lasts).elim

theorem TwoStarts.injective (stop : TwoStarts a) :
    Set.InjOn (turnRead a) {l | TurnWord l} := by
  have small : ∀ n, ShortTurns a n := by
    intro n
    induction n with
    | zero =>
      intro u v le _ _ _
      simp at le
      exact le.1.trans le.2.symm
    | succ n ih => exact ih.increase stop
  exact fun u hu v hv => small _ u v le_rfl hu hv

#print axioms turnRead_single
#print axioms turnRead_cons
#print axioms turnRead_end
#print axioms TurnWord.path
#print axioms turnStep_three
#print axioms ShortTurns.no_return
#print axioms ShortTurns.increase
#print axioms TwoStarts.injective

end Kourovka.«20.12»
