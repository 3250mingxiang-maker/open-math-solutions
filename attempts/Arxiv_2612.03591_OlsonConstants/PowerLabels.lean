/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds

/-!
# Applying the prime power generator bound to an elementary divisor list
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds

def powers (p : ℕ) (es : List ℕ) : List ℕ := es.map (p ^ ·)

def capacity (p : ℕ) (es : List ℕ) : ℕ := (es.map (fun a => p^a-1)).sum

def Realization (p : ℕ) (es : List ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (ι : Type) (_ : Fintype ι)
    (b : ι → G) (a : ι → ℕ), Nonempty (Labels (powers p es) G) ∧
    Fintype.card G = (powers p es).prod ∧
    (∀ i, p^a i • b i = 0) ∧
    (∀ x, x ∈ AddSubgroup.closure (Set.range b)) ∧
    (∑ i, (p^a i-1)) = capacity p es

theorem realize (p : ℕ) [Fact p.Prime] (es : List ℕ) : Realization p es := by
  induction es with
  | nil =>
    refine ⟨ZMod 1,inferInstance,inferInstance,Fin 0,inferInstance,
      fun _ => 0,fun _ => 0,?_,?_,?_,?_,?_⟩
    · refine ⟨⟨fun _ => 0,fun _ => by simp [powers],fun _ _ _ => Subsingleton.elim _ _,rfl,?_⟩⟩
      intro x y
      rfl
    · simp [powers]
    · exact fun i => Fin.elim0 i
    · intro x
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    simp [capacity]
  | cons e es ih =>
    obtain ⟨G,ag,fg,ι,fi,b,a,⟨lab⟩,size,kill,gen,total⟩ := ih
    let D := ZMod (p^e)
    let b' : Option ι → D × G := fun j => j.elim (1,0) (fun i => (0,b i))
    let a' : Option ι → ℕ := fun j => j.elim e a
    refine ⟨D × G,inferInstance,inferInstance,Option ι,inferInstance,b',a',?_,?_,?_,?_,?_⟩
    · exact add_digit (AddMonoidHom.fst D G) (AddMonoidHom.snd D G)
        lab (fun _ _ l r => Prod.ext l r)
    · rw [Fintype.card_prod,size]
      simp [D,ZMod.card,powers]
    · intro j
      cases j with
      | none =>
        change p^e • ((1,0) : ZMod (p^e) × G) = 0
        ext <;> simp [nsmul_eq_mul]
      | some i =>
        change p^a i • ((0,b i) : D × G) = 0
        simp [Prod.smul_mk,kill]
    · rintro ⟨x,y⟩
      let L := AddSubgroup.closure (Set.range b')
      have head : ((1,0) : D × G) ∈ L := AddSubgroup.subset_closure ⟨none,rfl⟩
      have left : (x,0) ∈ L := by
        have hx := L.nsmul_mem head (ZMod.val x)
        change x.val • ((1,0) : ZMod (p^e) × G) ∈ L at hx
        simpa [Prod.smul_mk,nsmul_eq_mul] using hx
      let tail := AddMonoidHom.inr D G
      have incl : AddSubgroup.closure (Set.range b) ≤ L.comap tail := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨i,rfl⟩
        change (0,b i) ∈ L
        exact AddSubgroup.subset_closure ⟨some i,rfl⟩
      have right : (0,y) ∈ L := incl (gen y)
      simpa using L.add_mem left right
    rw [Fintype.sum_option]
    change p^e-1+(∑ i, (p^a i-1)) = _
    rw [total]
    simp [capacity]

theorem power_exclusion (p : ℕ) [Fact p.Prime] (es : List ℕ) {k : ℕ}
    (enough : capacity p es < k) : Eliminated (powers p es) k := by
  classical
  intro G _ _ size h A card hf
  obtain ⟨H,ah,fh,ι,fi,b,a,⟨lab⟩,order,kill,gen,total⟩ := realize p es
  obtain ⟨e⟩ := same_labels h lab size.symm order
  have bound := generated_bound p b a kill gen (free_transport e hf)
  rw [card_image_of_injective _ e.injective,card,total] at bound
  omega

#print axioms realize
#print axioms power_exclusion

end Arxiv.«2612.03591».Exhaust.Orbit
