/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import round3

/-!
# Kourovka 20.12. Two disjoint row sets or three intersecting marks
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {α β : Type*} {A : Finset α} {D U : Finset β} {R : α → β → Prop}

def EmptyMeet (A : Finset α) (D : Finset β) (R : α → β → Prop) : Prop :=
  ∀ a ∈ A, ∃ p ∈ D, ¬ R a p

def SeparateMarks (A : Finset α) (D : Finset β) (R : α → β → Prop) : Prop :=
  ∃ p ∈ D, ∃ q ∈ D, ∀ a ∈ A, R a p → ¬ R a q

/-- All three pairwise intersections have a private row, even when some
of the labels have additional lifts. -/
def TriangleMarks (A : Finset α) (D : Finset β) (R : α → β → Prop) : Prop :=
  ∃ p ∈ D, ∃ q ∈ D, ∃ r ∈ D, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    R a p ∧ R b p ∧ ¬ R c p ∧ R a q ∧ ¬ R b q ∧ R c q ∧ ¬ R a r ∧ R b r ∧ R c r

theorem EmptyMeet.irredundant (h : EmptyMeet A D R) :
    ∃ U ⊆ D, EmptyMeet A U R ∧ ∀ p ∈ U, ∃ a ∈ A, ¬ R a p ∧ ∀ q ∈ U, q ≠ p → R a q := by
  classical
  let P (k : ℕ) := ∃ S ⊆ D, EmptyMeet A S R ∧ #S = k
  have ex : ∃ k, P k := ⟨_,D,Subset.refl _,h,rfl⟩
  obtain ⟨S,sd,hs,he⟩ := Nat.find_spec ex
  refine ⟨S,sd,hs,?_⟩
  intro p hp
  have no : ¬ EmptyMeet A (S.erase p) R := by
    intro m
    have le := Nat.find_min' ex ⟨_,(erase_subset _ _).trans sd,m,rfl⟩
    exact (card_erase_lt_of_mem hp).not_ge (he.le.trans le)
  unfold EmptyMeet at no
  push Not at no
  obtain ⟨a,ha,cover⟩ := no
  have all (q) (hq : q ∈ S) (ne : q ≠ p) : R a q := cover q (mem_erase.mpr ⟨ne,hq⟩)
  obtain ⟨t,ht,f⟩ := hs a ha
  have eq : t = p := Classical.byContradiction fun e => f (all t ht e)
  subst t
  exact ⟨a,ha,f,all⟩

theorem EmptyMeet.select (h : EmptyMeet A D R) (ne : A.Nonempty) :
    SeparateMarks A D R ∨ TriangleMarks A D R := by
  classical
  by_cases out : SeparateMarks A D R
  · exact Or.inl out
  right
  unfold SeparateMarks at out
  push Not at out
  obtain ⟨S,sub,miss,keep⟩ := h.irredundant
  obtain ⟨x,hx⟩ := ne
  obtain ⟨p,hp,_⟩ := miss x hx
  obtain ⟨v,hv,vp,_⟩ := out p (sub hp) p (sub hp)
  obtain ⟨q,hq,vq⟩ := miss v hv
  have pq : p ≠ q := fun e => vq (e ▸ vp)
  obtain ⟨w,hw,wp,wq⟩ := out p (sub hp) q (sub hq)
  obtain ⟨r,hr,wr⟩ := miss w hw
  have pr : p ≠ r := fun e => wr (e ▸ wp)
  have qr : q ≠ r := fun e => wr (e ▸ wq)
  obtain ⟨a,ha,ar,xa⟩ := keep r hr
  obtain ⟨b,hb,bq,xb⟩ := keep q hq
  obtain ⟨c,hc,cp,xc⟩ := keep p hp
  have ap := xa p hp pr
  have aq := xa q hq qr
  have bp := xb p hp pq
  refine ⟨p,sub hp,q,sub hq,r,sub hr,a,ha,b,hb,c,hc,?_,?_,?_,ap,bp,cp,aq,bq,
    xc q hq pq.symm,ar,xb r hr qr.symm,xc r hr pr.symm⟩
  · exact fun e => bq (e ▸ aq)
  · exact fun e => cp (e ▸ ap)
  · exact fun e => cp (e ▸ bp)


variable {G : Type*} [Group G] [DecidableEq G]
variable {L B C : Finset G} {t : G}

/-- Incidence with the first coordinate of a marked grouped pair. -/
def LiftRow (B : Finset G) (a : G) (e : G × G) : Prop :=
  ∃ b ∈ B, a*b = e.1

noncomputable def GapMarks (A B C : Finset G) (t : G) : Finset (G × G) :=
  (grouped A B C).filter (fun e => e.1*e.2*t ∉ A*B*C ∨ e.1*e.2*t⁻¹ ∉ A*B*C)

theorem avoid_one_pair (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple L B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (f : G × G) :
    EmptyMeet L ((grouped L B C).erase f) (LiftRow B) := by
  intro a ha
  obtain ⟨e,he,g,hg,ne,u,v⟩ := two_avoiding h2 bad hb hc ha
  by_cases eq : e = f
  · refine ⟨g,mem_erase.mpr ⟨fun h => ne (eq.trans h.symm),hg⟩,?_⟩
    rintro ⟨b,mb,eqb⟩
    exact v b mb eqb
  refine ⟨e,mem_erase.mpr ⟨eq,he⟩,?_⟩
  rintro ⟨b,mb,eqb⟩
  exact u b mb eqb

theorem avoid_direction_marks (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple L B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (ht : t ≠ 1) :
    EmptyMeet L (GapMarks L B C t) (LiftRow B) := by
  intro a ha
  obtain ⟨p,hp,c,hc',u,o,gap⟩ := avoid_row_right h2 bad hb hc ha ht
  refine ⟨(p,c),mem_filter.mpr ⟨mem_grouped.mpr ⟨hp,hc',u⟩,gap⟩,?_⟩
  rintro ⟨b,mb,eqb⟩
  exact o b mb eqb

theorem survives_deletion (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple L B C)
    (ha : L.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (f : G × G) :
    SeparateMarks L ((grouped L B C).erase f) (LiftRow B) ∨
      TriangleMarks L ((grouped L B C).erase f) (LiftRow B) :=
  (avoid_one_pair h2 bad hb hc f).select ha

theorem survives_direction (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple L B C)
    (ha : L.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (ht : t ≠ 1) :
    SeparateMarks L (GapMarks L B C t) (LiftRow B) ∨
      TriangleMarks L (GapMarks L B C t) (LiftRow B) :=
  (avoid_direction_marks h2 bad hb hc ht).select ha

#print axioms EmptyMeet.irredundant
#print axioms EmptyMeet.select
#print axioms avoid_one_pair
#print axioms avoid_direction_marks
#print axioms survives_deletion
#print axioms survives_direction

end Kourovka.«20.12»
