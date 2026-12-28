/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import distinct_edges
public import mark_orbits

/-!
# Kourovka 20.12. Seven candidates for the repeated products, with all lifts specified
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {D : Fin 3 → Fin 3 → G} {q s t : Fin 3}

variable {d : MarkTable}

def Records (b : Fin 4 → G) (d : MarkTable) (D : Fin 3 → Fin 3 → G) :=
  ∀ q i, i ≠ q → b (d q i) = D q i

structure ExactMarks (A B C : Finset G) (a : Fin 3 → G) (b : Fin 4 → G)
    (p : Fin 3 → G) (d : MarkTable) : Prop extends ThreeMarks A B C a b p d where
  outer : Numbering A a
  middle : Numbering B b
  live : ∀ q, Active A B C (p q)
  distinct : Function.Injective p
  repeated : ∀ i j, Multiple A B (a i * b j) → ∃ q, i ≠ q ∧ d q i = j

theorem Triad.admissible (h : Triad A B C a p D)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (N : Numbering B b) (e0 : b 0 = D 2 0) (e1 : b 1 = D 2 1) :
    ∃ u v w z, AdmissibleSix u v w z ∧ Records b (normalSix u v w z) D := by
  obtain ⟨u,eu⟩ := N.onto _ (h.mid 1 0)
  obtain ⟨v,ev⟩ := N.onto _ (h.mid 1 2)
  obtain ⟨w,ew⟩ := N.onto _ (h.mid 0 1)
  obtain ⟨z,ez⟩ := N.onto _ (h.mid 0 2)
  refine ⟨u,v,w,z,?_,?_⟩
  · refine ⟨ne_of_apply_ne b ?_,ne_of_apply_ne b ?_,ne_of_apply_ne b ?_,
      ne_of_apply_ne b ?_,ne_of_apply_ne b ?_,?_,?_,?_⟩
    · rw [eu,ev]
      exact h.edge_ne (by decide) (by decide) (by decide)
    · rw [ew,ez]
      exact h.edge_ne (by decide) (by decide) (by decide)
    · rw [eu,e0]
      exact h.row_ne (by decide) (by decide) (by decide)
    · rw [ew,e1]
      exact h.row_ne (by decide) (by decide) (by decide)
    · rw [ev,ez]
      exact h.row_ne (by decide) (by decide) (by decide)
    · rintro ⟨l,r⟩
      apply h.no_reverse h2 bad hc (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      rw [← e0,← e1,← ev,← eu,l,r]
      exact ⟨rfl,rfl⟩
    · rintro ⟨l,r⟩
      apply h.no_reverse h2 bad hc (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      rw [← e1,← e0,← ez,← ew,l,r]
      exact ⟨rfl,rfl⟩
    · rintro ⟨l,r⟩
      apply h.no_reverse h2 bad hc (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
      rw [← ev,← eu,← ew,← ez,l,r]
      exact ⟨rfl,rfl⟩
  intro q i ne
  fin_cases q <;> fin_cases i <;>
    first | exact (ne rfl).elim | exact e0 | exact e1 | exact eu | exact ev | exact ew | exact ez

theorem Triad.exact (h : Triad A B C a p D)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty)
    (N : Numbering B b) (R : Records b d D) : ExactMarks A B C a b p d := by
  have repeats (i j) (m : Multiple A B (a i * b j)) : ∃ q, i ≠ q ∧ d q i = j := by
    obtain ⟨q,ne,eq⟩ := h.only h2 bad ca cb hc (N.mem j) m
    exact ⟨q,ne,N.inj ((R q i ne).trans eq)⟩
  refine ⟨⟨h.list.mem,N.mem,?_,fun i j act => repeats i j (act.multiple bad),
    fun _ act => h.lists h2 bad ca cb hc (act.multiple bad)⟩,
    h.list,N,h.active,h.injective,repeats⟩
  intro q i ne
  rw [R q i ne,h.mark q i ne]

theorem Triad.rename (h : Triad A B C a p D) {f : Fin 3 → Fin 3} (inj : Function.Injective f) :
    Triad A B C (a ∘ f) (p ∘ f) (fun q i => D (f q) (f i)) :=
  ⟨h.list.reindex inj,fun q => h.active (f q),fun q => h.missing (f q),
    fun q i => h.mid (f q) (f i),fun q i ne => h.mark (f q) (f i) (inj.ne ne)⟩

theorem seven_candidates (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) :
    ∃ a b p t, ExactMarks A B C a b p (markShape t) := by
  obtain ⟨a,p,D,h⟩ := make_triad h2 bad ca (card_pos.mp (by omega)) hc
  obtain ⟨b,N,e0,e1⟩ := name_first_two cb (h.mid 2 0) (h.mid 2 1)
    (h.edge_ne (by decide) (by decide) (by decide))
  obtain ⟨u,v,w,z,adm,R⟩ := h.admissible h2 bad hc N e0 e1
  obtain ⟨r,t,M,J⟩ := seven_shapes _ _ _ _ adm
  have inj : Function.Injective (permRow r) := fun _ _ => permRow_inj r _ _
  refine ⟨_,_,_,t,(h.rename inj).exact h2 bad ca cb hc
    (N.reindex (w := colors t (swapRows r (normalSix u v w z))) (fun _ _ => J _ _)) ?_⟩
  intro q i ne
  exact (congrArg b (M q i ne)).trans (R _ _ (inj.ne ne))

#print axioms Triad.admissible
#print axioms Triad.exact
#print axioms Triad.rename
#print axioms seven_candidates

end Kourovka.«20.12»
