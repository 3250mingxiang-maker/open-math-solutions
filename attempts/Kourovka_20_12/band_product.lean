/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import aligned_return
public import band_stages
public import row_tests
public import shift_layers

/-!
# Kourovka 20.12. A short positive relation or a unique ordered tuple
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


theorem AlignedRows.absorption {T : ℕ → Finset G} (s : AlignedRows H E F T #B)
    (h2 : HasUniqueNProd 2 G) (sh : SupportsShifts H)
    (avoid : ∀ k, 0 < k → k ≤ #B → (1 : G) ∉ (E⁻¹*F)^k) :
    ∃ X : Finset G, X.Nonempty ∧ Absorbs X ((E ∪ F)*B) (fun p => ¬ Multiple (E ∪ F) B p) := by
  let W := stages T #B
  obtain ⟨Z,ne,_,cover⟩ := sh.absorption h2 (W*((E ∪ F)*B))
  obtain ⟨u,hu⟩ := s.start
  have nw : W.Nonempty := ⟨u,mem_stages.mpr ⟨0,Nat.zero_le _,hu⟩⟩
  refine ⟨Z*W,ne.mul nw,absorb_source ?_⟩
  intro z mz p mp
  obtain ⟨x,mx,q,mq,peak,eq⟩ := cover z mz p mp
  refine ⟨x,mx,q,mq,?_,eq⟩
  by_contra none
  obtain ⟨k,pos,le,word⟩ := s.return_word ⟨peak,none⟩ mq
  exact avoid k pos le word

theorem band_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (eq : P 0 = E ∪ F) (he : E.Nonempty) (comm : AbelianInside H)
    (s : CosetBand H E F y #(P (Fin.succ 0)))
    (avoid : ∀ k, 0 < k → k ≤ #(P (Fin.succ 0)) → (1 : G) ∉ (E⁻¹*F)^k) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  obtain ⟨T,frame⟩ := s.aligned comm he
  obtain ⟨X,hx,cover⟩ := frame.absorption (B := P (Fin.succ 0)) h2 comm.shifts avoid
  exact absorbed_front h P ne hx (by rwa [eq])

theorem CosetBand.steps (s : CosetBand H E F y n) : CosetBand H E (E⁻¹*F) y n := by
  refine ⟨s.first,?_⟩
  intro i le d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hd
  have m : a⁻¹ ∈ E := by simpa using ha
  have r := H.inv_mem (s.first i le _ m)
  rw [show y^i*(a*b*y⁻¹)*(y^i)⁻¹ =
    (y^i*a⁻¹*(y^i)⁻¹)⁻¹*(y^i*(b*y⁻¹)*(y^i)⁻¹) by group]
  exact H.mul_mem r (s.second i le b hb)

theorem CosetBand.power_mem (s : CosetBand H E F y n)
    (le : k ≤ n) (one : (1 : G) ∈ (E⁻¹*F)^k) : y^k ∈ H := by
  have m := (s.steps.shorter le).powers 1 one
  simpa using H.inv_mem m

theorem band_obstruction (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple (E ∪ F) B C)
    (he : E.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (comm : AbelianInside H)
    (s : CosetBand H E F y #B) :
    ∃ k, 0 < k ∧ k ≤ #B ∧ (1 : G) ∈ (E⁻¹*F)^k ∧ y^k ∈ H := by
  by_contra! miss
  have avoid : ∀ k, 0 < k → k ≤ #B → (1 : G) ∉ (E⁻¹*F)^k :=
    fun k pos le one => miss k pos le one (s.power_mem le one)
  apply bad
  apply unpack_three
  refine band_front (n := 1) h2 h2 ![E ∪ F,B,C] ?_ rfl he comm s avoid
  intro i
  fin_cases i
  · exact he.mono subset_union_left
  · exact hb
  exact hc

#print axioms AlignedRows.absorption
#print axioms band_front
#print axioms CosetBand.steps
#print axioms CosetBand.power_mem
#print axioms band_obstruction

end Kourovka.«20.12»
