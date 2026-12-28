/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import round3

/-!
# Kourovka 20.12. Nonmerging paths with cyclically oriented turns
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {E F : Finset (G × Fin 3)} {a : Fin 3 → G} {x y z s t g : G}
variable {i j k h : Fin 3} {e : G × Fin 3}

def turn3 (i : Fin 3) : Fin 3 := ![1,2,0] i

theorem turn_cycle : ∀ i, turn3 (turn3 (turn3 i)) = i := by decide

def begins (a : Fin 3 → G) (e : G × Fin 3) := e.1 * a e.2
def finishes (a : Fin 3 → G) (e : G × Fin 3) := e.1 * a (turn3 e.2)

def HasArrival (a : Fin 3 → G) (E : Finset (G × Fin 3)) (e : G × Fin 3) : Prop :=
  ∃ d ∈ E, finishes a d = begins a e ∧ turn3 d.2 ≠ e.2

def HasExit (a : Fin 3 → G) (E : Finset (G × Fin 3)) (e : G × Fin 3) : Prop :=
  ∃ d ∈ E, begins a d = finishes a e ∧ d.2 ≠ turn3 e.2

def ContactAt (a : Fin 3 → G) (E : Finset (G × Fin 3)) (x : G) (i : Fin 3) : Prop :=
  ∃ d ∈ E, ∃ j ≠ i, d.1 * a j = x * a i

/-- A path certificate retains the incident edges at each end. It works
also when some of the intermediate points or steps coincide. -/
structure TurnPath (a : Fin 3 → G) (E : Finset (G × Fin 3)) (s t : G) (i j : Fin 3) : Prop where
  first : ∃ d ∈ E, begins a d = s ∧ d.2 = i
  last : ∃ d ∈ E, finishes a d = t ∧ d.2 = j
  before : ∀ e ∈ E, HasArrival a E e ∨ (begins a e = s ∧ e.2 = i)
  after : ∀ e ∈ E, HasExit a E e ∨ (finishes a e = t ∧ e.2 = j)

def TwoStarts (a : Fin 3 → G) : Prop :=
  ∀ E : Finset (G × Fin 3), E.Nonempty →
    (∀ e ∈ E, ContactAt a E e.1 e.2) →
    (∀ e ∈ E, ContactAt a E e.1 (turn3 e.2)) →
    ∀ u, ∃ e ∈ E, begins a e ≠ u ∧ ¬ HasArrival a E e

omit [DecidableEq G] in
theorem HasArrival.subset (h : HasArrival a E e) (inc : E ⊆ F) : HasArrival a F e := by
  obtain ⟨d,hd,m⟩ := h
  exact ⟨d,inc hd,m⟩

omit [DecidableEq G] in
theorem HasExit.subset (h : HasExit a E e) (inc : E ⊆ F) : HasExit a F e := by
  obtain ⟨d,hd,m⟩ := h
  exact ⟨d,inc hd,m⟩

omit [DecidableEq G] in
theorem HasArrival.contact (h : HasArrival a E e) : ContactAt a E e.1 e.2 := by
  obtain ⟨d,hd,v,ne⟩ := h
  exact ⟨d,hd,_,ne,v⟩

omit [DecidableEq G] in
theorem HasExit.contact (h : HasExit a E e) : ContactAt a E e.1 (turn3 e.2) := by
  obtain ⟨d,hd,v,ne⟩ := h
  exact ⟨d,hd,_,ne,v⟩

omit [DecidableEq G] in
theorem TurnPath.one (a : Fin 3 → G) (d : G × Fin 3) :
    TurnPath a {d} (begins a d) (finishes a d) d.2 d.2 := by
  refine ⟨⟨d,mem_singleton_self _,rfl,rfl⟩,⟨d,mem_singleton_self _,rfl,rfl⟩,?_,?_⟩
  · intro e he; rw [mem_singleton.mp he];exact Or.inr ⟨rfl,rfl⟩
  intro e he; rw [mem_singleton.mp he];exact Or.inr ⟨rfl,rfl⟩

theorem TurnPath.join (f : TurnPath a E s t i j) (g : TurnPath a F t x k h)
    (ne : turn3 j ≠ k) : TurnPath a (E ∪ F) s x i h := by
  obtain ⟨u,hu,eu,ui⟩ := f.first
  obtain ⟨v,hv,ev,vj⟩ := f.last
  obtain ⟨w,hw,ew,wk⟩ := g.first
  obtain ⟨z,hz,ez,zh⟩ := g.last
  refine ⟨⟨u,mem_union_left _ hu,eu,ui⟩,⟨z,mem_union_right _ hz,ez,zh⟩,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · exact (f.before e h).imp_left fun c => c.subset subset_union_left
    left
    rcases g.before e h with c|⟨m,r⟩
    · exact c.subset subset_union_right
    exact ⟨v,mem_union_left _ hv,ev.trans m.symm,by rw [vj,r];exact ne⟩
  intro e he
  rcases mem_union.mp he with h|h
  · left
    rcases f.after e h with c|⟨m,r⟩
    · exact c.subset subset_union_left
    exact ⟨w,mem_union_right _ hw,ew.trans m.symm,by rw [wk,r];exact ne.symm⟩
  exact (g.after e h).imp_left fun c => c.subset subset_union_right

omit [DecidableEq G] in
theorem TurnPath.no_loop (f : TurnPath a E s s i j) (u : TwoStarts a) : turn3 j = i := by
  by_contra ne
  obtain ⟨v,hv,ev,vj⟩ := f.last
  obtain ⟨w,hw,ew,wi⟩ := f.first
  have enter : ∀ e ∈ E, HasArrival a E e := by
    intro e he
    rcases f.before e he with l|⟨l,r⟩
    · exact l
    exact ⟨v,hv,ev.trans l.symm,by rw [vj,r];exact ne⟩
  have exit : ∀ e ∈ E, HasExit a E e := by
    intro e he
    rcases f.after e he with l|⟨l,r⟩
    · exact l
    exact ⟨w,hw,ew.trans l.symm,by rw [wi,r];exact Ne.symm ne⟩
  obtain ⟨e,he,_,no⟩ := u E ⟨w,hw⟩ (fun y hy => (enter y hy).contact)
    (fun y hy => (exit y hy).contact) s
  exact no (enter e he)

theorem TurnPath.no_merge (f : TurnPath a E s t i j) (g : TurnPath a F s t k h)
    (u : TwoStarts a) (left : i ≠ k) (right : j ≠ h) : False := by
  obtain ⟨p,hp,ep,pi⟩ := f.first
  obtain ⟨q,hq,eq,qk⟩ := g.first
  obtain ⟨v,hv,ev,vj⟩ := f.last
  obtain ⟨w,hw,ew,wh⟩ := g.last
  have ne : turn3 j ≠ turn3 h := by
    intro e
    apply right
    exact (turn_cycle j).symm.trans ((congrArg (fun z => turn3 (turn3 z)) e).trans (turn_cycle h))
  have l : ∀ e ∈ E ∪ F, ContactAt a (E ∪ F) e.1 e.2 := by
    intro e he
    rcases mem_union.mp he with m|m
    · rcases f.before e m with c|⟨l,r⟩
      · exact (c.subset subset_union_left).contact
      exact ⟨q,mem_union_right _ hq,q.2,by rw [qk,r];exact left.symm,eq.trans l.symm⟩
    rcases g.before e m with c|⟨l,r⟩
    · exact (c.subset subset_union_right).contact
    exact ⟨p,mem_union_left _ hp,p.2,by rw [pi,r];exact left,ep.trans l.symm⟩
  have r : ∀ e ∈ E ∪ F, ContactAt a (E ∪ F) e.1 (turn3 e.2) := by
    intro e he
    rcases mem_union.mp he with m|m
    · rcases f.after e m with c|⟨l,r⟩
      · exact (c.subset subset_union_left).contact
      exact ⟨w,mem_union_right _ hw,turn3 w.2,by rw [wh,r];exact ne.symm,ew.trans l.symm⟩
    rcases g.after e m with c|⟨l,r⟩
    · exact (c.subset subset_union_right).contact
    exact ⟨v,mem_union_left _ hv,turn3 v.2,by rw [vj,r];exact ne,ev.trans l.symm⟩
  obtain ⟨e,he,ns,no⟩ := u _ ⟨p,mem_union_left _ hp⟩ l r s
  rcases mem_union.mp he with m|m
  · exact no (((f.before e m).resolve_right fun t => ns t.1).subset subset_union_left)
  exact no (((g.before e m).resolve_right fun t => ns t.1).subset subset_union_right)

#print axioms turn_cycle
#print axioms HasArrival.subset
#print axioms HasExit.subset
#print axioms HasArrival.contact
#print axioms HasExit.contact
#print axioms TurnPath.one
#print axioms TurnPath.join
#print axioms TurnPath.no_loop
#print axioms TurnPath.no_merge

end Kourovka.«20.12»
