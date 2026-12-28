/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import stable_fiber

/-!
# Kourovka 20.12. All local peaks can be retained at once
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


/-- A nonempty fiber containing no local peak grows at each step of
the padding construction. The signs are needed only at the outer step. -/
theorem SupportsShifts.grow (sh : SupportsShifts H)
    (h2 : HasUniqueNProd 2 G) (P : Finset G) (n : ℕ) :
    ∃ W : Finset G, W.Nonempty ∧ (∀ w ∈ W, w ∈ H) ∧
      ∀ g, (sources W P g).Nonempty →
        (∀ p ∈ sources W P g, ¬ LocalPeak H P p) → n < #(sources W P g) := by
  induction n with
  | zero => exact ⟨{1},by simp,by simp,fun _ ne _ => card_pos.mpr ne⟩
  | succ k ih =>
    obtain ⟨W,hw,sw,grow⟩ := ih
    obtain ⟨Z,hz,sz,move⟩ := sh (conjList W (peakDirections P H))
      (conjList_inside sw (fun _ m => peakDirections_sub m))
    refine ⟨Z*W,hz.mul hw,?_,?_⟩
    · intro x hx
      obtain ⟨z,mz,w,mw,rfl⟩ := mem_mul.mp hx
      exact H.mul_mem (sz _ mz) (sw _ mw)
    intro g ne bad
    by_contra! small
    have st : StableFiber Z W P g := by
      intro z mz child
      have sub : sources W P (z⁻¹*g) ⊆ sources (Z*W) P g := sources_child mz
      exact eq_of_subset_of_card_le sub (small.trans (grow _ child (fun _ m => bad _ (sub m))))
    obtain ⟨p,m,peak⟩ := sh.peak h2 ne
    exact bad p m (st.lift move m peak)

theorem SupportsShifts.absorption (sh : SupportsShifts H) (h2 : HasUniqueNProd 2 G)
    (P : Finset G) :
    ∃ W : Finset G, W.Nonempty ∧ (∀ w ∈ W, w ∈ H) ∧ Absorbs W P (LocalPeak H P) := by
  obtain ⟨W,ne,sub,grow⟩ := sh.grow h2 P #P
  refine ⟨W,ne,sub,?_⟩
  intro w hw p hp
  by_contra miss
  have m : p ∈ sources W P (w*p) := mem_sources.mpr ⟨hp,w,hw,rfl⟩
  have none : ∀ q ∈ sources W P (w*p), ¬ LocalPeak H P q := by
    intro q mq peak
    obtain ⟨hq,z,hz,eq⟩ := mem_sources.mp mq
    exact miss ⟨z,hz,q,hq,peak,eq⟩
  exact (Nat.not_lt_of_ge (card_le_card (filter_subset _ _))) (grow _ ⟨_,m⟩ none)

theorem SupportsShifts.absorb_front (sh : SupportsShifts H)
    (h2 : HasUniqueNProd 2 G) (hy : y ∈ A) (bound : RatioBound A y (#B-1) H) :
    ∃ X : Finset G, X.Nonempty ∧ Absorbs X (A*B) (fun p => ¬ Multiple A B p) := by
  let S := rowSteps A y ^ (#B-1)
  obtain ⟨Z,hz,_,cover⟩ := sh.absorption h2 (S*(A*B))
  refine ⟨Z*S,hz.mul ⟨1,keep_one (row_step_one hy) _⟩,absorb_source ?_⟩
  intro z mz p mp
  obtain ⟨w,mw,q,mq,peak,e⟩ := cover z mz p mp
  exact ⟨w,mw,q,mq,peak_single h2 hy bound mq peak,e⟩

theorem SupportsShifts.front (sh : SupportsShifts H)
    (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (hy : y ∈ P 0) (bound : RatioBound (P 0) y (#(P (Fin.succ 0))-1) H) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  obtain ⟨X,hx,cover⟩ := sh.absorb_front h2 hy bound
  exact absorbed_front h P ne hx cover

#print axioms SupportsShifts.grow
#print axioms SupportsShifts.absorption
#print axioms SupportsShifts.absorb_front
#print axioms SupportsShifts.front

end Kourovka.«20.12»
