/-
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests
/-!
A binary split with a further arbitrary factor and a right segment.
The matching forces both inner coordinates. A right gap fixes the last one.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
namespace CrossEight
variable {G : Type*} [Group G] [DecidableEq G]
variable {U E B F X Y M V : Finset G} {x y z : G}

def OneLift (E B F : Finset G) (d : G) : Prop :=
  ∃ a ∈ E, ∃ b ∈ B, ∃ c ∈ F, a*b*c = d ∧
    ∀ i ∈ E, ∀ j ∈ B, ∀ k ∈ F, i*j*k = d → i = a ∧ j = b ∧ k = c

def OneEnd (V : Finset G) (z : G) : Prop :=
  ∀ r ∈ V, ∀ t ∈ V, r*z ∉ V → t*z ∉ V → t = r

theorem two_ends (hz : z ≠ 1) :
    OneEnd {1,z} z ∧ OneEnd {1,z} z⁻¹ := by
  constructor
  · intro r hr t ht rr tt
    simp only [mem_insert,mem_singleton] at hr ht
    rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all
  · intro r hr t ht rr tt
    simp only [mem_insert,mem_singleton] at hr ht
    rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all

theorem matched_extension (up : HasUniqueNProd 2 G)
    (hu : U.Nonempty) (hx : X.Nonempty) (hy : Y.Nonempty)
    (hm : M.Nonempty) (hv : V.Nonempty)
    (hz : z ≠ 1) (ends : OneEnd V z ∧ OneEnd V z⁻¹)
    (matchXY : UniqueMatching X Y) (covers : E*B*F ⊆ X*Y*M)
    (lifts : ∀ x ∈ X, ∀ y ∈ Y, UniqueMul X Y x y →
      ∀ m ∈ M, OneLift E B F (x*y*m)) :
    Triple (U*E) B (F*V) := by
  obtain ⟨p,hp,q,hq,uniq,_,gap⟩ :=
    directional_unique up (hu.mul hx) (hy.mul (hm.mul hv)) hz hz
  obtain ⟨u,uh,a,ah,ua⟩ := mem_mul.mp hp
  obtain ⟨b,bh,t,th,bt⟩ := mem_mul.mp hq
  have cross : ∀ i ∈ U, ∀ j ∈ X, i*j = p →
      ∀ k ∈ Y, ∀ l ∈ M*V, k*l = q → UniqueMul X Y j k := by
    intro i hi j hj ij k hk l hl kl c d hc hd cd
    have h := uniq (mul_mem_mul hi hc) (mul_mem_mul hd hl) (by
      rw [← ij, ← kl, mul_assoc, ← mul_assoc c, cd, mul_assoc i, mul_assoc j])
    exact ⟨mul_left_cancel (h.1.trans ij.symm), mul_right_cancel (h.2.trans kl.symm)⟩
  have ab := cross u uh a ah ua b bh t th bt
  obtain ⟨left,right⟩ := matchXY a ah b bh ab
  obtain ⟨m,mh,r,rh,mr⟩ := mem_mul.mp th
  have boundary : ∀ s : G, p*q*s ∉ U*X*(Y*(M*V)) →
      ∀ d ∈ M, ∀ f ∈ V, d*f = t → f*s ∉ V := by
    intro s miss d hd f hf df fs
    apply miss
    rw [← bt, ← df, mul_assoc, mul_assoc, mul_assoc]
    exact mul_mem_mul hp (mul_mem_mul bh (mul_mem_mul hd fs))
  obtain ⟨e,he,g,hg,f,hf,egf,only⟩ := lifts a ah b bh ab m mh
  refine ⟨u*e,mul_mem_mul uh he,g,hg,f*r,mul_mem_mul hf rh,?_⟩
  intro i hi j hj k hk eq
  obtain ⟨u',hu',e',he',rfl⟩ := mem_mul.mp hi
  obtain ⟨f',hf',r',hr',rfl⟩ := mem_mul.mp hk
  obtain ⟨h,hh,m',hm',dec⟩ := mem_mul.mp (covers (mul_mem_mul (mul_mem_mul he' hj) hf'))
  obtain ⟨a',ha',b',hb',rfl⟩ := mem_mul.mp hh
  have h := uniq (mul_mem_mul hu' ha') (mul_mem_mul hb' (mul_mem_mul hm' hr')) (by
    calc
      _ = u'*(a'*b'*m')*r' := by simp only [mul_assoc]
      _ = u*(e*g*f)*r := by rw [dec]; simpa only [mul_assoc] using eq
      _ = p*q := by rw [egf, ← ua, ← bt, ← mr]; simp only [mul_assoc])
  have ab' := cross u' hu' a' ha' h.1 b' hb' _ (mul_mem_mul hm' hr') h.2
  have ea := left a' ha' (cross u' hu' a' ha' h.1 b bh t th bt)
  subst a'
  have eb := right b' hb' ab'
  subst b'
  have eu := mul_right_cancel (h.1.trans ua.symm)
  have em := mul_left_cancel (h.2.trans bt.symm)
  have er : r' = r := by
    rcases gap with gap | gap
    · exact ends.1 r rh r' hr' (boundary _ gap m mh r rh mr) (boundary _ gap m' hm' r' hr' em)
    · exact ends.2 r rh r' hr' (boundary _ gap m mh r rh mr) (boundary _ gap m' hm' r' hr' em)
  subst r'
  have en := mul_right_cancel (em.trans mr.symm)
  subst m'
  obtain ⟨ee,ej,ef⟩ := only e' he' j hj f' hf' dec.symm
  exact ⟨by rw [eu,ee],ej,by rw [ef]⟩

theorem three_ends (hz : z ≠ 1)
    (hx : x ∈ ({1,z,z⁻¹} : Finset G)) (hy : y ∈ ({1,z,z⁻¹} : Finset G))
    (un : UniqueMul ({1,z,z⁻¹} : Finset G) ({1,z,z⁻¹} : Finset G) x y) :
    y = x ∧ (x = z ∨ x = z⁻¹) := by
  have comm : y*x = x*y := by
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp
  have eq := (un hy hx comm).1
  refine ⟨eq,?_⟩
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | he
  · have p : z ∈ ({1,z,z⁻¹} : Finset G) := by simp
    have q : z⁻¹ ∈ ({1,z,z⁻¹} : Finset G) := by simp
    exact (hz (un p q (by rw [eq]; simp)).1).elim
  · exact he

#print axioms two_ends
#print axioms matched_extension
#print axioms three_ends
end CrossEight
end Kourovka.«20.12»
