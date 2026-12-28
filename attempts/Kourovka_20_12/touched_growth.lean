/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import forest_growth

/-!
Right padding at a single isolated column, and the proper-subset bound.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {z : G}

def Touched (B C : Finset G) (c : G) : Prop :=
  ∃ b ∈ B, ∃ d ∈ B, ∃ r ∈ C, c ≠ r ∧ b*c = d*r

theorem touched_away (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hz : z ∈ C) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ Touched B C u ∧ Touched B C v := by
  have back : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun h => bad (reverse_triple h)
  obtain ⟨p,hp,a,ca,un,out⟩ := avoid_row h2 back hb.inv ha.inv (inv_mem_inv hz)
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ne,e,f⟩ := multiple_left back hp ca un
  obtain ⟨u,hu,rfl⟩ := mem_inv.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp hk
  obtain ⟨b,bm,rfl⟩ := mem_inv.mp hj
  obtain ⟨d,dm,rfl⟩ := mem_inv.mp hl
  have uv : u ≠ v := fun eq => ne (congrArg Inv.inv eq)
  have eq : b*u = d*v := inv_injective (by rw [mul_inv_rev,mul_inv_rev,e,f])
  exact ⟨u,hu,v,hv,uv,fun h => out _ hj (by rwa [← h]),fun h => out _ hl (by rwa [← h]),
    ⟨b,bm,d,dm,v,hv,uv,eq⟩,⟨d,dm,b,bm,u,hu,uv.symm,eq.symm⟩⟩

theorem one_untouched (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (sc : #C ≤ 4) :
    ∃ z ∈ C, ∀ c ∈ C, c ≠ z → Touched B C c := by
  classical
  obtain ⟨a,ac⟩ := hc
  obtain ⟨u,hu,v,hv,uv,_,_,tu,tv⟩ := touched_away h2 bad ha hb ac
  obtain ⟨i,hi,j,hj,ij,iu,ju,ti,tj⟩ := touched_away h2 bad ha hb hu
  have ex : ∃ w ∈ C, w ≠ u ∧ w ≠ v ∧ Touched B C w := by
    by_cases e : i = v
    · exact ⟨j,hj,ju,e ▸ ij.symm,tj⟩
    exact ⟨i,hi,iu,e,ti⟩
  obtain ⟨w,hw,wu,wv,tw⟩ := ex
  let S : Finset G := {w,u,v}
  have sub : S ⊆ C := by
    intro x hx
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have sz : #S = 3 := by simp [S,wu,wv,uv]
  have sm : #(C \ S) ≤ 1 := by rw [card_sdiff_of_subset sub, sz]; omega
  have st : ∀ c ∈ S, Touched B C c := by simp [S,tu,tv,tw]
  rcases (C \ S).eq_empty_or_nonempty with emp|⟨z,hz⟩
  · exact ⟨a,ac,fun c h _ => st c (sdiff_eq_empty_iff_subset.mp emp h)⟩
  refine ⟨z,(mem_sdiff.mp hz).1,fun c h ne => st c ?_⟩
  by_contra nh
  exact ne (card_le_one.mp sm _ (mem_sdiff.mpr ⟨h,nh⟩) _ hz)

theorem touch_pad (hz : z ∈ C) (hit : ∀ c ∈ C, c ≠ z → Touched B C c)
    {b d : G} (bm : b ∈ B) (dm : d ∈ B) (ne : b ≠ d) :
    ∃ Y : Finset G, Y.Nonempty ∧ ∀ c ∈ C*Y, Touched B (C*Y) c := by
  let t := z⁻¹*d⁻¹*b*z
  have eq : b*(z*1) = d*(z*t) := by dsimp [t]; group
  have diff : z*1 ≠ z*t := fun h => ne (mul_right_cancel (eq.trans (congrArg (d*·) h.symm)))
  let Y : Finset G := {1,t}
  have l : 1 ∈ Y := by simp [Y]
  have r : t ∈ Y := by simp [Y]
  refine ⟨Y,⟨1,l⟩,?_⟩
  intro q hq
  obtain ⟨c,hc,y,hy,rfl⟩ := mem_mul.mp hq
  by_cases e : c = z
  · subst c
    rcases mem_insert.mp hy with rfl|hy'
    · exact ⟨b,bm,d,dm,z*t,mul_mem_mul hz r,diff,eq⟩
    rw [mem_singleton.mp hy']
    exact ⟨d,dm,b,bm,z*1,mul_mem_mul hz l,diff.symm,eq.symm⟩
  obtain ⟨i,hi,j,hj,u,hu,cu,ij⟩ := hit c hc e
  exact ⟨i,hi,j,hj,u*y,mul_mem_mul hu hy,fun h => cu (mul_right_cancel h),
    by rw [← mul_assoc,← mul_assoc,ij]⟩

def ProperForest (A B : Finset G) : Prop :=
  ∀ E ⊆ A*B, E.Nonempty → (∀ p ∈ E, Multiple A B p) →
    incident A B E ≠ B → #E < #(incident A B E)

theorem touched_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 5) (hc : C.Nonempty)
    (tree : ProperForest A B) (hit : ∀ c ∈ C, Touched B C c) (hx : X.Nonempty) :
    4 * #X + 5 ≤ 3 * #(X*A) := by
  have ha := card_pos.mp (show 0 < #A by omega)
  have hb := card_pos.mp (show 0 < #B by omega)
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨g,hg,c,cc,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (hx.mul (ha.mul hb)) hc
    let E := source X (A*B) g
    obtain ⟨b,bm,d,dm,r,hr,ne,eq⟩ := hit c cc
    have miss : b ∉ incident A B E := by
      intro inc
      obtain ⟨a,am,mem⟩ := (mem_filter.mp inc).2
      exact ne (source_unique un mem (mul_mem_mul am dm) hr
        (by rw [mul_assoc,mul_assoc,eq])).2.symm
    have le : #(incident A B E) < #B := card_lt_card
      ⟨filter_subset _ _,fun h => miss (h bm)⟩
    have lt := tree E (filter_subset _ _) (source_nonempty hg)
      (fun _ hp => multiple_left bad (mem_source.mp hp).1 cc (source_unique un hp))
      (fun e => miss (e.symm ▸ bm))
    obtain ⟨T,sub,ct,loss⟩ := source_delete X A B g
    have ne' : T.Nonempty := card_pos.mp (by rw [ct]; exact card_pos.mpr (source_nonempty hg))
    have sz := card_sdiff_add_card_eq_card sub
    unfold E at le lt
    rcases (X \ T).eq_empty_or_nonempty with emp|rem
    · rw [emp,card_empty] at sz
      by_cases big : 2 ≤ #X
      · have hh := larger_sum h2 bad ha hb hc big
        omega
      · have hh : #A ≤ #(X*A) := card_le_card_mul_left hx
        omega
    · have old := ih _ (sdiff_ssubset sub ne') rem
      have budget := card_sdiff_add_card_eq_card
        (show (X \ T)*A ⊆ X*A from mul_subset_mul sdiff_subset (Subset.refl _))
      omega

theorem five_four_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 5) (hc : C.Nonempty) (sc : #C ≤ 4)
    (tree : ProperForest A B) (hx : X.Nonempty) : 4 * #X + 5 ≤ 3 * #(X*A) := by
  have ha := card_pos.mp (show 0 < #A by omega)
  have hb := card_pos.mp (show 0 < #B by omega)
  obtain ⟨z,hz,hit⟩ := one_untouched h2 bad ha hb hc sc
  obtain ⟨b,bm,d,dm,ne⟩ := one_lt_card.mp (show 1 < #B by omega)
  obtain ⟨Y,hy,all⟩ := touch_pad hz hit bm dm ne
  exact touched_growth h2 (bad_right_pad bad Y) ca cb (hc.mul hy) tree all hx

#print axioms touched_away
#print axioms one_untouched
#print axioms touch_pad
#print axioms touched_growth
#print axioms five_four_growth
end Kourovka.«20.12»
