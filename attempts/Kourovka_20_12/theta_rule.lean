/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import theta_transfer

/-!
# Kourovka 20.12. A local elimination rule for three paths
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}
variable {d : MarkTable} {T : ThetaPlan} {R : MarkRank} {n : Fin 4} {q : Fin 3} {m : ℕ}
variable {e : G × Fin 3}

theorem ThreeMarks.from_end (H : ThreeMarks A B C a b p d)
    (closed : NoThetaLeaves (T.value a) E)
    (u : UniqueMul (T.spots a E * (A * B)) C g c) (hc : c ∈ C)
    (low : FloorRank T a p E R g m) (he : e ∈ E) (eq : T.place a e * p q = g) :
    FromEnd T d R m q e.2 := by
  obtain ⟨f,hf,ne,ef⟩ := closed.target e he
  refine ⟨f.2,ne,H.pass u hc low eq (T.at_end a hf) ?_⟩
  rw [T.terminal,T.terminal,ef]

theorem ThreeMarks.from_start (H : ThreeMarks A B C a b p d)
    (closed : NoThetaLeaves (T.value a) E)
    (u : UniqueMul (T.spots a E * (A * B)) C g c) (hc : c ∈ C)
    (low : FloorRank T a p E R g m) (he : e ∈ E) (eq : e.1 * p q = g) :
    FromStart T d R m q e.2 := by
  unfold FromStart
  split
  · rename_i h
    have v := H.pass u hc low eq (T.at_end a he) (T.join a e h)
    simpa only [ThetaPlan.tip,h,ite_true] using v
  rename_i h
  refine H.from_end closed u hc low he ?_
  simpa [ThetaPlan.place,ThetaPlan.move,h] using eq

theorem ThreeMarks.eliminate (H : ThreeMarks A B C a b p d)
    (closed : NoThetaLeaves (T.value a) E)
    (u : UniqueMul (T.spots a E * (A * B)) C g c) (hc : c ∈ C)
    (low : FloorRank T a p E R g (R n q)) (here : T.site a E x n) (eq : x * p q = g)
    (test : Prunes T d R) : False := by
  have root (e : G × Fin 3) (he : e ∈ E) (ex : e.1 * p q = g)
      (l : FloorRank T a p E R g (R 3 q)) : False := by
    obtain ⟨j,dif,hj⟩ := closed.source e he
    exact test.1 q j e.2 dif (H.from_start closed u hc l hj ex)
      (H.from_start closed u hc l he ex)
  obtain ⟨f,hf,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := here
  · exact root f hf eq low
  by_cases h : T.long f.2 = true
  · rw [ThetaPlan.tip,ite_eq_left h] at low
    exact test.2 q f.2 h (H.pass u hc low eq (T.at_source a hf) (T.join a f h).symm)
      (H.from_end closed u hc low hf eq)
  rw [ThetaPlan.tip,ite_eq_right h] at low
  exact root f hf (by simpa [ThetaPlan.place,ThetaPlan.move,h] using eq) low

/-- Any nonempty finite set of translated paths has a private endpoint.
The rank is a small table of natural numbers checked separately. -/
theorem ThreeMarks.leaves (H : ThreeMarks A B C a b p d)
    (h2 : HasUniqueNProd 2 G) (hc : C.Nonempty) (test : Prunes T d R) :
    ThetaLeaves (T.value a) := by
  classical
  intro F ne
  by_contra none
  have closed := noTheta_of_closed none
  have nx : (T.spots a F).Nonempty := by
    obtain ⟨e,he⟩ := ne
    exact ⟨e.1,ThetaPlan.mem_spots.mpr ⟨3,T.at_source a he⟩⟩
  have np : (A * B).Nonempty := ⟨_,mul_mem_mul (H.row 0) (H.mid 0)⟩
  obtain ⟨g,hg,c,hc',u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (nx.mul np) hc
  let P : ℕ → Prop := fun k =>
    ∃ x n q, T.site a F x n ∧ x * p q = g ∧ R n q = k
  have ex : ∃ k, P k := by
    obtain ⟨x,hx,w,hw,e⟩ := mem_mul.mp hg
    obtain ⟨n,hn⟩ := ThetaPlan.mem_spots.mp hx
    have active : Active A B C w := ⟨hw,c,hc',drop_multiplier hx (by rw [e];exact u)⟩
    obtain ⟨q,rfl⟩ := H.covers w active
    exact ⟨_,x,n,q,hn,e,rfl⟩
  obtain ⟨x,n,q,here,eq,rank⟩ := Nat.find_spec ex
  have low : FloorRank T a p F R g (R n q) := by
    intro y j k h e
    exact rank.le.trans (Nat.find_min' ex ⟨y,j,k,h,e,rfl⟩)
  exact H.eliminate closed u hc' low here eq test

theorem ThreeMarks.free (H : ThreeMarks A B C a b p d)
    (h2 : HasUniqueNProd 2 G) (hc : C.Nonempty) (test : Prunes T d R) :
    freeTwo (T.value a 0 * (T.value a 2)⁻¹) (T.value a 1 * (T.value a 2)⁻¹) :=
  (H.leaves h2 hc test).free

#print axioms ThreeMarks.from_end
#print axioms ThreeMarks.from_start
#print axioms ThreeMarks.eliminate
#print axioms ThreeMarks.leaves
#print axioms ThreeMarks.free

end Kourovka.«20.12»
