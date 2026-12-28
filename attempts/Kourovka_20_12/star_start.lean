/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import turn_paths
public import theta_tables

/-!
# Kourovka 20.12. At least two starting positions in the star case
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {E F : Finset (G × Fin 3)} {a : Fin 3 → G} {x y z s t g : G}
variable {i j k h : Fin 3} {e : G × Fin 3}
variable {A B C : Finset G} {p : Fin 3 → G} {b : Fin 4 → G} {c : G}

theorem star_geometry : ∀ i, i ≠ turn3 (turn3 i) ∧
    turn3 i ≠ turn3 (turn3 i) ∧ treeStar (turn3 (turn3 i)) (turn3 i) = 1 ∧
    ∀ q j, j ≠ q → treeStar q j = treeStar (turn3 (turn3 i)) i → j = i := by decide

theorem third_turn : ∀ i j, i ≠ j → i ≠ turn3 j → turn3 i = j := by decide

theorem ThreeMarks.center (H : ThreeMarks A B C a b p treeStar) (i : Fin 3) :
    a (turn3 i) * b 1 = p (turn3 (turn3 i)) := by
  have eq := H.mark (turn3 (turn3 i)) (turn3 i) (star_geometry i).2.1
  rwa [(star_geometry i).2.2.1] at eq

/-- At a surviving central letter the preceding outer row must be private. -/
theorem ThreeMarks.protect (H : ThreeMarks A B C a b p treeStar)
    (hu : UniqueMul (E.image Prod.fst * (A * B)) C g c) (hc : c ∈ C)
    (eq : x * a (turn3 i) * b 1 = g) : ¬ ContactAt a E x i := by
  rintro ⟨d,hd,j,ne,back⟩
  let q := turn3 (turn3 i)
  let t := treeStar q i
  have hit : d.1 * (a j * b t) = g := by
    rw [← mul_assoc,back,mul_assoc,H.mark q i (star_geometry i).1,
      ← H.center i,← mul_assoc,eq]
  have hx : d.1 ∈ E.image Prod.fst := mem_image_of_mem _ hd
  have live : Active A B C (a j * b t) :=
    ⟨mul_mem_mul (H.row _) (H.mid _),c,hc,drop_multiplier hx (by rw [hit];exact hu)⟩
  obtain ⟨r,hr,er⟩ := H.only _ _ live
  exact ne ((star_geometry i).2.2.2 r j hr er)

theorem ThreeMarks.star_outside (H : ThreeMarks A B C a b p treeStar)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (ne : E.Nonempty) (u : G) :
    ∃ e ∈ E, ∃ i, ∃ c ∈ C, begins a (e.1,turn3 i) ≠ u ∧
      UniqueMul (E.image Prod.fst * (A * B)) C (e.1 * a (turn3 i) * b 1) c := by
  let X := E.image Prod.fst
  have ha : (X * A).Nonempty := (ne.image _).mul ⟨_,H.row 0⟩
  obtain ⟨z,hz,hit⟩ : ∃ z ∈ X*A, u ∈ X*A → z = u := by
    by_cases h : u ∈ X*A
    · exact ⟨u,h,fun _ => rfl⟩
    exact ⟨ha.choose,ha.choose_spec,fun e => (h e).elim⟩
  obtain ⟨g,hg,c,hc',hu,away⟩ := avoid_row h2 (bad_left_pad bad X) ⟨_,H.mid 1⟩ hc hz
  rw [mul_assoc] at hg hu
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_mul.mp hg
  obtain ⟨q,rfl⟩ := H.covers w ⟨hw,c,hc',drop_multiplier hx hu⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  have eq : e.1 * a (turn3 (turn3 q)) * b 1 = e.1 * p q := by
    rw [mul_assoc,H.center,turn_cycle]
  refine ⟨e,he,turn3 q,c,hc',?_,by rw [eq];exact hu⟩
  intro equal
  change e.1 * a (turn3 (turn3 q)) = u at equal
  have mem : u ∈ X*A := by
    rw [← equal]
    exact mul_mem_mul (show e.1 ∈ X from mem_image_of_mem _ he) (H.row _)
  exact away _ (H.mid 1) (by rw [hit mem,← equal];exact eq)

theorem ThreeMarks.two_starts (H : ThreeMarks A B C a b p treeStar)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty) : TwoStarts a := by
  intro F ne starts ends u
  obtain ⟨e,he,i,c,mem,diff,un⟩ := H.star_outside h2 bad hc ne u
  have out := H.protect un mem (i := i) (x := e.1) rfl
  have e1 : i ≠ e.2 := fun l => out (l.symm ▸ starts e he)
  have e2 : i ≠ turn3 e.2 := fun l => out (l.symm ▸ ends e he)
  have r := third_turn i e.2 e1 e2
  rw [r] at diff un
  refine ⟨e,he,diff,?_⟩
  rintro ⟨f,hf,eq,_⟩
  exact H.protect un mem (i := f.2) (x := f.1) (congrArg (· * b 1) eq) (starts f hf)

#print axioms star_geometry
#print axioms third_turn
#print axioms ThreeMarks.center
#print axioms ThreeMarks.protect
#print axioms ThreeMarks.star_outside
#print axioms ThreeMarks.two_starts

end Kourovka.«20.12»
