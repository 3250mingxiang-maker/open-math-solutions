/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import ratio_peak
public import weighted_arity

/-!
# Kourovka 20.12. From local peaks to an ordered product at any arity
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

noncomputable def localLabels (H : Subgroup G) (P : Finset G) (y : G) : Finset G := by
  classical
  exact (P.image (· * y⁻¹)).filter (· ∈ H)

theorem mem_localLabels : g ∈ localLabels H P y ↔ g*y ∈ P ∧ g ∈ H := by
  classical
  constructor
  · intro h
    obtain ⟨r,m⟩ := mem_filter.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp r
    exact ⟨by rwa [inv_mul_cancel_right],m⟩
  rintro ⟨m,h⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,m,mul_inv_cancel_right _ _⟩,h⟩

theorem local_absorption (h2 : HasUniqueNProd 2 G) (comm : AbelianInside H)
    {U : G → Prop} (atPeak : ∀ g ∈ P, LocalPeak H P g → U g) :
    ∃ Z : Finset G, Z.Nonempty ∧ Absorbs Z P U := by
  classical
  have mid (y p : G) (m : p ∈ localLabels H P y) (bad : ¬ U (p*y)) :
      ∃ q ∈ localLabels H P y, ∃ r ∈ localLabels H P y, q ≠ p ∧ q*r = p*p := by
    obtain ⟨mp,hp⟩ := mem_localLabels.mp m
    have missed : ¬ LocalPeak H P (p*y) := fun h => bad (atPeak _ mp h)
    unfold LocalPeak Gap at missed
    push Not at missed
    obtain ⟨d,hd,ne,up,dn⟩ := missed
    refine ⟨d*p,mem_localLabels.mpr ⟨by rwa [mul_assoc],H.mul_mem hd hp⟩,
      d⁻¹*p,mem_localLabels.mpr ⟨by rwa [mul_assoc],H.mul_mem (H.inv_mem hd) hp⟩,?_,?_⟩
    · exact fun e => ne (mul_right_cancel (e.trans (one_mul p).symm))
    rw [comm d hd p hp,mul_assoc p,mul_inv_cancel_left]
  obtain ⟨Z,ne,_,cover⟩ := simultaneous_absorption h2 comm
    (localLabels H P) (fun y p => U (p*y)) P (fun _ _ m => (mem_localLabels.mp m).2) mid
  refine ⟨Z,ne,?_⟩
  intro z hz p hp
  have mem : (1 : G) ∈ localLabels H P p := mem_localLabels.mpr ⟨by simpa using hp,H.one_mem⟩
  obtain ⟨w,hw,q,hq,good,eq⟩ := cover p hp z hz 1 mem
  exact ⟨w,hw,q*p,(mem_localLabels.mp hq).1,good,by rw [← mul_assoc,eq,mul_one]⟩

theorem absorb_source (cover : Absorbs Z (X*(A*B)) (SingleSource X A B)) :
    Absorbs (Z*X) (A*B) (fun p => ¬ Multiple A B p) := by
  intro w hw p hp
  obtain ⟨z,hz,x,hx,rfl⟩ := mem_mul.mp hw
  obtain ⟨s,hs,_,_,⟨t,ht,q,hq,single,rfl⟩,eq⟩ := cover z hz _ (mul_mem_mul hx hp)
  exact ⟨_,mul_mem_mul hs ht,q,hq,single,by rw [mul_assoc,eq,mul_assoc]⟩

theorem bounded_absorption (h2 : HasUniqueNProd 2 G) (comm : AbelianInside H)
    (hy : y ∈ A) (bound : RatioBound A y (#B-1) H) :
    ∃ X : Finset G, X.Nonempty ∧ Absorbs X (A*B) (fun p => ¬ Multiple A B p) := by
  obtain ⟨Z,hz,cover⟩ := local_absorption h2 comm
    (fun _ hg peak => peak_single h2 hy bound hg peak)
  exact ⟨_,hz.mul ⟨1,keep_one (row_step_one hy) _⟩,absorb_source cover⟩

theorem bounded_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (comm : AbelianInside H) (hy : y ∈ P 0)
    (bound : RatioBound (P 0) y (#(P (Fin.succ 0))-1) H) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  obtain ⟨X,hx,cover⟩ := bounded_absorption h2 comm hy bound
  exact absorbed_front h P ne hx cover

#print axioms mem_localLabels
#print axioms local_absorption
#print axioms absorb_source
#print axioms bounded_absorption
#print axioms bounded_front

end Kourovka.«20.12»
