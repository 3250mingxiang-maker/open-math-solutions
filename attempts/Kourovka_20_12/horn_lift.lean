/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_demand
public import internal

/-!
# Kourovka 20.12. Realizing all five symbols in the group
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

omit [DecidableEq G] in
theorem five_assign (x y u v w : G) :
    ∃ f : Alphabet →* G, f wx=x ∧ f wy=y ∧ f wu=u ∧ f colV=v ∧ f colW=w := by
  let gen : ℕ → G := fun n => if n=0 then x else if n=1 then y else if n=2 then u else
    if n=3 then v else w
  exact ⟨FreeGroup.lift gen,by simp [wx,gen],by simp [wy,gen],by simp [wu,gen],
    by simp [colV,gen],by simp [colW,gen]⟩

theorem encode71 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y x 1 1 u v w) :
    ∃ f : Alphabet →* G, ParallelGrid f false := by
  obtain ⟨f,hx,hy,hu,hv,hw⟩ := five_assign x y u v w
  have b := (g.internal h2 (middle_x _ _) (inside_71 h2 g)).beyond
  refine ⟨f,h2,?_,?_⟩
  · simpa only [choiceWord,Bool.cond_false,map_one,hx,hy,hu,hv,hw] using g
  rwa [hx,hy]

theorem encode72 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y x 1 x u v w) :
    ∃ f : Alphabet →* G, ParallelGrid f true := by
  obtain ⟨f,hx,hy,hu,hv,hw⟩ := five_assign x y u v w
  have b := (g.internal h2 (middle_x _ _) (inside_72 h2 g)).beyond
  refine ⟨f,h2,?_,?_⟩
  · simpa only [choiceWord,Bool.cond_true,hx,hy,hu,hv,hw] using g
  rwa [hx,hy]

#print axioms five_assign
#print axioms encode71
#print axioms encode72

end Kourovka.«20.12»
