/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import weighted_padding

/-!
# Kourovka 20.12. A padding criterion for extending unique products by one factor
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}

/-- Multiplying the first two entries after applying a left multiplier. -/
def packTwo (x : G) (a : Fin (n+2) → G) : Fin (n+1) → G :=
  Fin.cons (x*(a 0*a (Fin.succ 0))) (fun i => a i.succ.succ)

omit [DecidableEq G] in
theorem packTwo_prod (x : G) (a : Fin (n+2) → G) :
    (List.ofFn (packTwo x a)).prod = x*(List.ofFn a).prod := by
  simp [packTwo,List.ofFn_succ,mul_assoc]

/-- If X(AB) is unchanged on retaining only the single labels of AB,
one can recover the original tuple at a unique shorter output. -/
theorem absorbed_front (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (hx : X.Nonempty)
    (cover : Absorbs X (P 0*P (Fin.succ 0))
      (fun p => ¬ Multiple (P 0) (P (Fin.succ 0)) p)) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  let W : Fin (n+1) → Finset G :=
    Fin.cons (X*(P 0*P (Fin.succ 0))) (fun i => P i.succ.succ)
  have nw : ∀ i, (W i).Nonempty := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx.mul ((ne 0).mul (ne (Fin.succ 0)))
    | succ j => exact ne j.succ.succ
  obtain ⟨g,r,⟨hr,eg⟩,unique⟩ := h W nw
  obtain ⟨x,mx,p,mp,ep⟩ := mem_mul.mp
    (show r 0 ∈ X*(P 0*P (Fin.succ 0)) from hr 0)
  obtain ⟨y,my,q,mq,single,eq⟩ := cover x mx p mp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp mq
  let z : Fin (n+2) → G := Fin.cons a (Fin.cons b (fun i : Fin n => r i.succ))
  have mz : ∀ i, z i ∈ P i := by
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hb
      | succ k => exact hr k.succ
  have ez : packTwo y z = r := by
    funext i
    cases i using Fin.cases with
    | zero => exact eq.trans ep
    | succ j => rfl
  refine ⟨_,z,⟨mz,rfl⟩,?_⟩
  rintro t ⟨mt,et⟩
  have mem : ∀ i, packTwo y t i ∈ W i := by
    intro i
    cases i using Fin.cases with
    | zero => exact mul_mem_mul my (mul_mem_mul (mt 0) (mt (Fin.succ 0)))
    | succ j => exact mt j.succ.succ
  have eq' : packTwo y t = packTwo y z := by
    rw [ez]
    exact unique _ ⟨mem,by rw [packTwo_prod,et,← packTwo_prod,ez,eg]⟩
  have first : t 0*t (Fin.succ 0) = a*b := mul_left_cancel
    (show y*(t 0*t (Fin.succ 0)) = y*(a*b) from congrFun eq' 0)
  have same : t 0 = a := by
    by_contra neq
    exact single ⟨t 0,mt 0,t (Fin.succ 0),mt _,a,ha,b,hb,neq,first,rfl⟩
  rw [same] at first
  funext i
  cases i using Fin.cases with
  | zero => exact same
  | succ j =>
    cases j using Fin.cases with
    | zero => exact mul_left_cancel first
    | succ k => exact congrFun eq' k.succ

theorem weighted_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (d : WeightedFront (P 0) H M) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  obtain ⟨_,hx,cover⟩ := d.absorbs h2 (P (Fin.succ 0))
  exact absorbed_front h P ne hx cover

#print axioms packTwo_prod
#print axioms absorbed_front
#print axioms weighted_front

end Kourovka.«20.12»
