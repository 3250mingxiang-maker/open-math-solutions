/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import layer_corridor
public import path_return

/-!
# Kourovka 20.12. An identity of bounded positive length from two aligned parts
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


variable {D₀ : ℕ → Finset G}

theorem AlignedRows.origin (s : AlignedRows H E F D₀ n)
    (no : NoSingle H (stages D₀ n) (E ∪ F) B g)
    (le : m ≤ n) (mg : g ∈ D₀ m * ((E ∪ F)*B)) :
    g ∈ D₀ 0 * (E*B) := by
  induction m with
  | zero =>
    obtain ⟨x,mx,p,mp,eq⟩ := mem_mul.mp mg
    have ms := mem_stages.mpr ⟨0,le,mx⟩
    have peak : LocalPeak H (stages D₀ n*((E ∪ F)*B)) (x*p) := eq.symm ▸ no.1
    have first := (s.second 0 le).force peak mx ms subset_union_right
      (le_of_eq (union_comm E F)) (no.multi ms mp eq)
    exact mem_mul.mpr ⟨x,mx,p,first,eq⟩
  | succ m ih =>
    obtain ⟨x,mx,p,mp,eq⟩ := mem_mul.mp mg
    have ms := mem_stages.mpr ⟨m+1,le,mx⟩
    have peak : LocalPeak H (stages D₀ n*((E ∪ F)*B)) (x*p) := eq.symm ▸ no.1
    have first := (s.second (m+1) le).force peak mx ms subset_union_right
      (le_of_eq (union_comm E F)) (no.multi ms mp eq)
    have prior : g ∈ D₀ m * (F*B) := by
      rw [← mul_assoc,s.align m le,mul_assoc]
      exact mem_mul.mpr ⟨x,mx,p,first,eq⟩
    exact ih (by omega) (mul_subset_mul_left (mul_subset_mul_right subset_union_right) prior)

theorem AlignedRows.return_word (s : AlignedRows H E F D₀ #B)
    (no : NoSingle H (stages D₀ #B) (E ∪ F) B g)
    (mg : g ∈ stages D₀ #B * ((E ∪ F)*B)) :
    ∃ k, 0 < k ∧ k ≤ #B ∧ (1 : G) ∈ (E⁻¹*F)^k := by
  let state := fun (i : ℕ) (b : G) => ∃ x ∈ D₀ i, ∃ a ∈ E, x*(a*b) = g
  apply finite_path_return B (E⁻¹*F) state
  · obtain ⟨z,hz,p,hp,eq⟩ := mem_mul.mp mg
    obtain ⟨i,le,mz⟩ := mem_stages.mp hz
    have start := s.origin no le (mem_mul.mpr ⟨z,mz,p,hp,eq⟩)
    obtain ⟨x,mx,q,mq,f⟩ := mem_mul.mp start
    obtain ⟨a,ma,b,mb,rfl⟩ := mem_mul.mp mq
    exact ⟨b,mb,x,mx,a,ma,f⟩
  rintro i le b hb ⟨x,mx,a,ma,eq⟩
  have ms := mem_stages.mpr ⟨i,le.le,mx⟩
  have peak : LocalPeak H (stages D₀ #B*((E ∪ F)*B)) (x*(a*b)) := eq.symm ▸ no.1
  have mult := no.multi ms (mul_mem_mul (mem_union_left F ma) hb) eq
  have other := (s.first i le.le).force peak mx ms subset_union_left (Subset.rfl) mult
  obtain ⟨c,mc,d,md,cd⟩ := mem_mul.mp other
  have next : x*c ∈ D₀ (i+1)*E := s.align i le ▸ (mul_mem_mul mx mc)
  obtain ⟨z,mz,u,mu,zu⟩ := mem_mul.mp next
  refine ⟨a⁻¹*c,mul_mem_mul (by simpa using ma) mc,d,md,?_,z,mz,u,mu,?_⟩
  · rw [mul_assoc,cd,inv_mul_cancel_left]
  rw [← mul_assoc,zu,mul_assoc,cd,eq]

#print axioms AlignedRows.origin
#print axioms AlignedRows.return_word

end Kourovka.«20.12»
