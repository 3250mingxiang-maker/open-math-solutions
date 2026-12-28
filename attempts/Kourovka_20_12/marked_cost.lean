/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import one_exception

/-!
# Kourovka 20.12. An extra repeated product survives arbitrary right padding
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- The relevant suffix set may omit repeated suffixes. -/
structure KeepsSingles (B C T : Finset G) : Prop where
  sub : T ⊆ B*C
  keep : ∀ b ∈ B, ∀ c ∈ C, UniqueMul B C b c → b*c ∈ T

theorem KeepsSingles.pad (h : KeepsSingles B C T) (V : Finset G) :
    KeepsSingles B (C*V) (T*V) := by
  constructor
  · rw [← mul_assoc]
    exact mul_subset_mul h.sub (Subset.refl _)
  intro b hb d hd k
  obtain ⟨c,hc,v,hv,rfl⟩ := mem_mul.mp hd
  rw [← mul_assoc]
  exact mul_mem_mul (h.keep b hb c hc (drop_last hv k)) hv

theorem KeepsSingles.repeat (h : KeepsSingles B C T) (hl : L ⊆ A) (m : Multiple L B p)
    (hc : c ∈ C) (un : UniqueMul (A*B) C p c) : Multiple L T (p*c) := by
  obtain ⟨i,hi,b,hb,j,hj,d,hd,n,e,f⟩ := m
  have a : Uses A B p b := ⟨hb,i,hl hi,e⟩
  have v : Uses A B p d := ⟨hd,j,hl hj,f⟩
  exact ⟨i,hi,b*c,h.keep b hb c hc (a.free_cell un),
    j,hj,d*c,h.keep d hd c hc (v.free_cell un),n,
    by rw [← mul_assoc,e],by rw [← mul_assoc,f]⟩

theorem Marking.other_side (h : Marking A B C p q) (hr : R ⊆ rowSet A B q)
    (un : UniqueMul (A*B) V p c) (sub : T ⊆ B*V) : p*c ∉ R*T := by
  intro k
  obtain ⟨r,hr',s,hs,g⟩ := mem_mul.mp k
  obtain ⟨b,hb,v,hv,rfl⟩ := mem_mul.mp (sub hs)
  have a := hr hr'
  have ar := rowSet_subset a
  have f := (un (mul_mem_mul ar hb) hv (by rw [mul_assoc,g])).1
  exact disjoint_left.mp h.disjoint (mem_rowSet.mpr ⟨ar,b,hb,f⟩) a

theorem Marking.pad_cost (h : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (hl : Multiple L B p) (hr : R ⊆ rowSet A B q) (hi : i ∈ R) (hj : j ∈ R) (ij : i ≠ j)
    (t : KeepsSingles B C T) (ne : V.Nonempty) (d : CommonOutputs L R (T*V) D) :
    #D + 1 < #(T*V) := by
  obtain ⟨a,ha,_,_,_,un,_⟩ := h.survives h2 bad ca cb hc ne
  have ls : L ⊆ A := by rw [eq];exact subset_union_left
  obtain ⟨b,hb,c,hc',j,hj',r,hk,n,e,f⟩ := (t.pad V).repeat ls hl ha un
  exact d.extra pr eq sep hi hj ij
    (show Multiple A (T*V) (p*a) from ⟨b,ls hb,c,hc',j,ls hj',r,hk,n,e,f⟩)
    (mem_mul.mpr ⟨b,hb,c,hc',e⟩) (fun k => h.other_side hr un (t.pad V).sub (d.right k))

#print axioms KeepsSingles.pad
#print axioms KeepsSingles.repeat
#print axioms Marking.other_side
#print axioms Marking.pad_cost

end Kourovka.«20.12»
