/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-! A formal reduction and a sharp bound for pairwise conflicting edges. -/

@[expose] public section

namespace Arxiv.«2606.06831»

open SimpleGraph

variable {V : Type*}

/-- An edge coloring `c` of `G` is a D-coloring if it is proper and every diamond subgraph is
rainbow. The coloring is a function on the edges of `G`, that is on the subtype `G.edgeSet`, so
that a graph with no edges has the empty coloring and uses no colors.

A diamond has a vertex pair $a, b$ joined to two vertices $x, y$, with $a \sim b$, and `x`, `y` both
adjacent to `a` and `b`. Its only pairs of disjoint edges are $ax, by$ and $ay, bx$; all other pairs
of edges meet and are separated by properness. -/
def IsDColoring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  (∀ u v w (huv : G.Adj u v) (huw : G.Adj u w), v ≠ w →
    c ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ≠ c ⟨s(u, w), G.mem_edgeSet.mpr huw⟩) ∧
  ∀ a b x y (hax : G.Adj a x) (hay : G.Adj a y) (hbx : G.Adj b x) (hby : G.Adj b y),
    G.Adj a b → x ≠ y →
    c ⟨s(a, x), G.mem_edgeSet.mpr hax⟩ ≠ c ⟨s(b, y), G.mem_edgeSet.mpr hby⟩ ∧
    c ⟨s(a, y), G.mem_edgeSet.mpr hay⟩ ≠ c ⟨s(b, x), G.mem_edgeSet.mpr hbx⟩

/-- The D-chromatic index of `G`: the least number of colors in a D-coloring. -/
noncomputable def dChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : G.edgeSet → Fin k, IsDColoring G c}

/-- Reflexive conflict on the two (unoriented) edges ab and xy. -/
def Sees (G : SimpleGraph V) (a b x y : V) : Prop :=
  a = x ∨ a = y ∨ b = x ∨ b = y ∨
  (G.Adj a x ∧ G.Adj a y ∧ G.Adj b x) ∨
  (G.Adj a x ∧ G.Adj a y ∧ G.Adj b y) ∨
  (G.Adj a x ∧ G.Adj b x ∧ G.Adj b y) ∨
  (G.Adj a y ∧ G.Adj b x ∧ G.Adj b y)

def actualEdge {G : SimpleGraph V} {a b : V} (h : G.Adj a b) : G.edgeSet :=
  ⟨s(a,b), G.mem_edgeSet.mpr h⟩

lemma actualEdge_swap {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    actualEdge h.symm = actualEdge h :=
  Subtype.ext Sym2.eq_swap

theorem isDColoring_iff_sees {G : SimpleGraph V} {k : ℕ} (c : G.edgeSet → Fin k) :
    IsDColoring G c ↔
      ∀ a b x y (e : G.Adj a b) (f : G.Adj x y), s(a,b) ≠ s(x,y) →
        Sees G a b x y → c (actualEdge e) ≠ c (actualEdge f) := by
  constructor
  · rintro ⟨hp,hd⟩ a b x y e f ne h
    have star : ∀ (p q r : V) (i : G.Adj p q) (j : G.Adj p r), q ≠ r →
        c (actualEdge i) ≠ c (actualEdge j) := hp
    by_cases hax : a = x
    · subst x
      exact star a b y e f (by grind [Sym2.eq_iff])
    by_cases hay : a = y
    · subst y
      rw [← actualEdge_swap f]
      exact star a b x e f.symm (by grind [Sym2.eq_iff])
    by_cases hbx : b = x
    · subst x
      rw [← actualEdge_swap e]
      exact star b a y e.symm f (by grind [Sym2.eq_iff])
    by_cases hby : b = y
    · subst y
      rw [← actualEdge_swap e, ← actualEdge_swap f]
      exact star b a x e.symm f.symm (by grind [Sym2.eq_iff])
    rcases h with h | h | h | h | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact (hd a x b y e q r.symm f p hby).1
    · rw [← actualEdge_swap f]
      exact (hd a y b x e p r.symm f.symm q hbx).1
    · rw [← actualEdge_swap e]
      exact (hd b x a y e.symm r p.symm f q hay).1
    · rw [← actualEdge_swap e, ← actualEdge_swap f]
      exact (hd b y a x e.symm q p.symm f.symm r hax).1
  · intro h
    constructor
    · intro a b y e f ne
      exact h a b a y e f (by grind [Sym2.eq_iff]) (Or.inl rfl)
    · intro a b x y ax ay bx hy ab ne
      have ha := ab.ne
      have hb := bx.ne
      have hc := hy.ne
      exact ⟨h a x b y ax hy (by grind [Sym2.eq_iff])
                (by unfold Sees; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inl ⟨ab,ay,bx.symm⟩),
             h a y b x ay bx (by grind [Sym2.eq_iff])
                (by unfold Sees; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inl ⟨ab,ax,hy.symm⟩)⟩

variable [Fintype V] (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]

/-- A clique in the conflict graph, encoded as a spanning subgraph. -/
def ConflictClique : Prop :=
  F ≤ G ∧ ∀ ⦃a b x y⦄, F.Adj a b → F.Adj x y → Sees G a b x y

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel F.Adj] in
private lemma missing_cross (h : ConflictClique G F) {a b x y : V}
    (e : F.Adj a b) (f : F.Adj x y) (ne : a ≠ x) (na : ¬G.Adj a x) :
    G.Adj a y ∧ G.Adj x b ∧ (b = y ∨ G.Adj y b) := by
  have he : G.Adj a b := h.1 e
  have hf : G.Adj x y := h.1 f
  have hh := h.2 e f
  rcases hh with h' | h' | h' | h' | ⟨p,_,_⟩ | ⟨p,_,_⟩ | ⟨p,_,_⟩ | ⟨p,q,r⟩
  · exact (ne h').elim
  · subst y
    exact (na hf.symm).elim
  · subst b
    exact (na he).elim
  · subst y
    exact ⟨he, hf, Or.inl rfl⟩
  · exact (na p).elim
  · exact (na p).elim
  · exact (na p).elim
  · exact ⟨p, q.symm, Or.inr r.symm⟩

/-- A clique obstruction alone can never disprove the proposed bound. -/
theorem conflictClique_card_le (h : ConflictClique G F) :
    F.edgeFinset.card ≤ (G.maxDegree + 1).choose 2 := by
  classical
  let S := F.support.toFinset
  let B (x : V) := insert x (G.neighborFinset x)
  have size (x : V) : (B x).card ≤ G.maxDegree + 1 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x)]
    exact Nat.add_le_add_right (G.degree_le_maxDegree x) 1
  have deg (x : V) : F.degree x ≤ G.maxDegree :=
    (SimpleGraph.degree_le_of_le h.1).trans (G.degree_le_maxDegree x)
  have point (a : V) (_ha : a ∈ S) :
      S.card * F.degree a ≤ (G.maxDegree + 1) * G.maxDegree := by
    by_cases small : S.card ≤ G.maxDegree + 1
    · exact Nat.mul_le_mul small (deg a)
    have outside : ¬S ⊆ B a := fun sub => small ((Finset.card_le_card sub).trans (size a))
    obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp outside
    simp only [B, Finset.mem_insert, mem_neighborFinset, not_or] at hxa
    obtain ⟨y,f⟩ := F.mem_support.mp (Set.mem_toFinset.mp hx)
    have cover : S ⊆ B x ∪ B y := by
      intro z hz
      obtain ⟨w,e⟩ := F.mem_support.mp (Set.mem_toFinset.mp hz)
      simp only [B, Finset.mem_union, Finset.mem_insert, mem_neighborFinset]
      by_cases hzx : z = x
      · exact Or.inl (Or.inl hzx)
      by_cases hzx' : G.Adj x z
      · exact Or.inl (Or.inr hzx')
      exact Or.inr (Or.inr (missing_cross G F h e f hzx (fun hz' => hzx' hz'.symm)).1.symm)
    have common : insert x (F.neighborFinset a) ⊆ B x ∩ B y := by
      intro b hb
      simp only [Finset.mem_insert, mem_neighborFinset] at hb
      simp only [B, Finset.mem_inter, Finset.mem_insert, mem_neighborFinset]
      rcases hb with rfl | e
      · exact ⟨Or.inl rfl, Or.inr (h.1 f).symm⟩
      obtain ⟨_,p,q⟩ := missing_cross G F h e f (Ne.symm hxa.1) hxa.2
      exact ⟨Or.inr p, q⟩
    have hc := Finset.card_le_card common
    have nx : x ∉ F.neighborFinset a :=
      fun hx' => hxa.2 (h.1 ((F.mem_neighborFinset a x).mp hx'))
    rw [Finset.card_insert_of_notMem nx, F.card_neighborFinset_eq_degree] at hc
    have bound : S.card + F.degree a ≤ 2 * G.maxDegree + 1 := by
      have hu := Finset.card_le_card cover
      have hi := Finset.card_union_add_card_inter (B x) (B y)
      have hx' := size x
      have hy' := size y
      omega
    have aux := Nat.mul_le_mul_left (F.degree a) bound
    have hle := deg a
    nlinarith [Nat.mul_le_mul_left (F.degree a) hle, sq_nonneg ((G.maxDegree : ℤ) - F.degree a)]
  have goal2 : 2 * F.edgeFinset.card ≤ (G.maxDegree + 1) * G.maxDegree := by
    rw [← F.sum_degrees_support_eq_twice_card_edges]
    change ∑ a ∈ S, F.degree a ≤ _
    by_cases hs : S = ∅
    · simp [hs]
    apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum point).trans (by simp)
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  omega

/-- Numerical bound on the exterior conflicts, for normalized degree at least 50.
The indices i,j are the fractions of common and private vertices outside the ball. -/
theorem exterior_estimate (x i j r p ε : ℝ)
    (hxt : x ≤ 43/100) (he₀ : 0 ≤ ε) (he : ε ≤ 1/50)
    (hi : i ≤ 43/200) (hj : 0 ≤ j) (hei : ε ≤ i) (hp : 0 ≤ p)
    (hrp : 1/2 ≤ r+p) (hjp : j+p ≤ 2*x)
    (hw : i*(1/2-x) + (i-ε)*p + j*max 0 (r-ε) ≤ x-2*x^2-1/16) :
    i*((i-ε)/2+j) < 1/32 := by
  have hi₀ : 0 ≤ i := he₀.trans hei
  let m := max 0 (r-ε)
  have hm : 0 ≤ m := le_max_left _ _
  have hr : r-ε ≤ m := le_max_right _ _
  change i*(1/2-x) + (i-ε)*p + j*m ≤ _ at hw
  by_cases h : j ≤ i-ε
  · have hcost : i*(1/2-x) + j*(1/2-ε) ≤ x-2*x^2-1/16 := by
      nlinarith [mul_le_mul_of_nonneg_right h hp, mul_le_mul_of_nonneg_left
        (show 1/2-ε ≤ p+m by linarith) hj]
    have hbound : (i-ε)/2+j ≤ 1/8+i^2/4 := by
      nlinarith [sq_nonneg (x-(1+i)/4),
        mul_le_mul_of_nonneg_left (show j ≤ 1/4 by linarith) he₀]
    have hfac : (i-ε)/2+j ≤ 7/50 := by
      nlinarith [mul_self_le_mul_self hi₀ hi]
    nlinarith [mul_le_mul_of_nonneg_left hfac hi₀]
  · push Not at h
    let D := x-2*x^2-1/16+1/100-(49/50-x)*i
    have hD : (j-i+ε)*m ≤ D := by
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_left (show 1/2-ε ≤ p+m by linarith)
        (sub_nonneg.mpr hei), mul_le_mul_of_nonneg_left he hi₀, sq_nonneg ε]
    have hD₀ : 0 ≤ D := (mul_nonneg (by linarith : 0 ≤ j-i+ε) hm).trans hD
    have hi' : i ≤ 21/200 := by
      by_contra! hf
      dsimp [D] at hD₀
      nlinarith [sq_nonneg (x-221/800),
        mul_nonneg (by linarith : 0 ≤ i-21/200) (by linarith : 0 ≤ 49/50-x)]
    by_cases hgap : j-i+ε ≤ 1/8
    · have hfac : (i-ε)/2+j ≤ 29/100 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hfac hi₀]
    · push Not at hgap
      have hb : j ≤ 2*x-12/25+8*D := by
        nlinarith [mul_le_mul_of_nonneg_right hgap.le hm]
      dsimp [D] at hb
      have hfac : (i-ε)/2+j ≤ 53/80-4*i := by
        nlinarith [sq_nonneg (x-(5/16+i/4)), mul_le_mul_of_nonneg_left hi' hi₀]
      nlinarith [mul_le_mul_of_nonneg_left hfac hi₀, sq_nonneg (i-53/640)]

#print axioms isDColoring_iff_sees
#print axioms conflictClique_card_le
#print axioms exterior_estimate

end Arxiv.«2606.06831»
