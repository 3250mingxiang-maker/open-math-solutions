/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import extra_link

/-!
# Kourovka 20.12. Normal forms with three equalities between the two nonidentity letters
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

def chainThree (x y v : G) : Finset G :=
  {1,y⁻¹*x,(y⁻¹*x)*(y⁻¹*x),v,y⁻¹*x*v}

def chainFour (x y w : G) : Finset G :=
  {1,y⁻¹*x,(y⁻¹*x)*(y⁻¹*x),(y⁻¹*x)*((y⁻¹*x)*(y⁻¹*x)),w}

def ChainCase (x y u : G) : Prop :=
  (∃ v, Twelve x y u (chainThree x y v) ∧ otherEnds x y (chainThree x y v) = ∅) ∨
    ∃ w, Twelve x y u (chainFour x y w) ∧ otherEnds x y (chainFour x y w) = ∅

theorem PairPattern.replace (pat : PairPattern x y a b C) (n : #C = 5)
    (ht : t ∈ C) (ta : t ≠ a) (tb : t ≠ b) (ea : t ≠ y⁻¹*x*a) (eb : t ≠ y⁻¹*x*b) :
    C = {a,y⁻¹*x*a,b,y⁻¹*x*b,t} := by
  obtain ⟨w,e⟩ := pat.list n
  rw [e] at ht
  simp only [mem_insert,mem_singleton,ta,tb,ea,eb,false_or] at ht
  rwa [ht]

theorem shift_none (none : otherEnds x y C = ∅) (g : G) : otherEnds x y (band C g) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨t,ht,f⟩ := mem_band.mp (mem_inter.mp hs).1
  have aux {z : G} (k : s ∈ (band C g).image (z*·)) : t ∈ C.image (z*·) := by
    obtain ⟨i,hi,e⟩ := mem_image.mp k
    obtain ⟨j,hj,rfl⟩ := mem_band.mp hi
    rw [← mul_assoc] at e
    exact mem_image.mpr ⟨_,hj,mul_right_cancel (e.trans f.symm)⟩
  have k : t ∈ otherEnds x y C :=
    mem_inter.mpr ⟨ht,mem_union.mpr ((mem_union.mp (mem_inter.mp hs).2).imp aux aux)⟩
  rw [none] at k
  exact notMem_empty _ k

theorem Twelve.short_chain (h : Twelve x y u C) (none : otherEnds x y C = ∅) (a b : G)
    (e : C = {a,y⁻¹*x*a,y⁻¹*x*(y⁻¹*x*a),b,y⁻¹*x*b}) : ChainCase x y u := by
  have eq : band C a⁻¹ = chainThree x y (b*a⁻¹) := by
    simp only [e,chainThree,band,image_insert,image_singleton,← mul_assoc,mul_inv_cancel_right,
      mul_inv_cancel]
  exact .inl ⟨_,eq ▸ h.shift a⁻¹,eq ▸ shift_none none a⁻¹⟩

theorem Twelve.link_end (h : Twelve x y u C) (pat : PairPattern x y a b C)
    (none : otherEnds x y C = ∅) (next : y⁻¹*x*(y⁻¹*x*a) ∈ C) : ChainCase x y u := by
  let d := y⁻¹*x
  have ne : d ≠ 1 := fun e => (three_distinct h.mixed.size rfl).2.2
    (by calc
      x = y*d := by unfold d;group
      _ = y := by rw [e,mul_one])
  have m : d*(d*a) ≠ a := by
    intro e
    apply positive_power_ne h.mixed.up ne (m := 2) (by decide)
    rw [pow_two]
    exact mul_right_cancel ((mul_assoc d d a).trans (e.trans (one_mul _).symm))
  by_cases f : d*(d*a) = b
  · obtain ⟨w,e⟩ := pat.list h.size
    have eq : band C a⁻¹ = chainFour x y (w*a⁻¹) := by
      change C = {a,d*a,b,d*b,w} at e
      rw [← f] at e
      change band C a⁻¹ = {1,d,d*d,d*(d*d),w*a⁻¹}
      simp only [e,band,image_insert,image_singleton,← mul_assoc,mul_inv_cancel_right,
        mul_inv_cancel]
    exact .inr ⟨_,eq ▸ h.shift a⁻¹,eq ▸ shift_none none a⁻¹⟩
  have e := pat.replace h.size next m f
    (fun k => pat.apart a (by simp) a (by simp) (mul_left_cancel k).symm)
    (fun k => pat.apart b (by simp) a (by simp) (mul_left_cancel k).symm)
  apply h.short_chain none a b
  rw [e]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem Twelve.link_start (h : Twelve x y u C) (none : otherEnds x y C = ∅)
    (e : C = {a,y⁻¹*x*a,b,y⁻¹*x*b,t}) (f : y⁻¹*x*t = a) : ChainCase x y u := by
  apply h.short_chain none t b
  rw [f,e]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem Twelve.chains (h : Twelve x y u C) (none : otherEnds x y C = ∅) :
    ChainCase x y u := by
  obtain ⟨a,b,pat⟩ := h.pair
  obtain ⟨t,ht,hd,ta,tb⟩ := h.third pat none
  by_cases ea : t = y⁻¹*x*a
  · exact h.link_end pat none (ea ▸ hd)
  by_cases eb : t = y⁻¹*x*b
  · exact h.link_end pat.exchange none (eb ▸ hd)
  have e := pat.replace h.size ht ta tb ea eb
  rw [e] at hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with k|k|k|k|k
  · exact h.link_start none e k
  · exact (ta (mul_left_cancel k)).elim
  · exact h.link_start none (pat.exchange.replace h.size ht tb ta eb ea) k
  · exact (tb (mul_left_cancel k)).elim
  have ne := pat.apart a (by simp) a (by simp)
  have j := mul_right_cancel (k.trans (one_mul t).symm)
  exact (ne (by rw [j,one_mul])).elim

#print axioms PairPattern.replace
#print axioms shift_none
#print axioms Twelve.short_chain
#print axioms Twelve.link_end
#print axioms Twelve.link_start
#print axioms Twelve.chains

end Kourovka.«20.12»
