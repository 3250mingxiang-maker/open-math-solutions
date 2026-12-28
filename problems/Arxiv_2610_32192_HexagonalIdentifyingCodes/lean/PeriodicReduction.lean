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

/-!
# Identifying codes of the hexagonal grid

An *identifying code* of a graph is a dominating set $C$ such that the sets $N[v] \cap C$, with
$N[v]$ the closed neighborhood of $v$, are pairwise distinct. The minimum density of an identifying
code is known to be $1/4$ for the triangular grid and $7/20$ for the square grid. For the hexagonal
grid it is open, and lies between $5/12$ and $53/126$.

The hexagonal grid is modelled as the brick wall on $\mathbb{Z} \times \mathbb{Z}$: each vertex is
adjacent to its two horizontal neighbors, and $(i, j)$ is adjacent to $(i, j + 1)$ when $i + j$ is
even. The density of a code is the upper limit of its density in the square boxes $[-n, n]^2$.

*Reference:* [arxiv/2610.32192](https://arxiv.org/abs/2610.32192)
**Identifying codes of Archimedean grids**
by *Rudini Sampaio*
-/



@[expose] public section
namespace Arxiv.«2610.32192»

open Filter

/-- The hexagonal grid in the brick-wall representation on $\mathbb{Z} \times \mathbb{Z}$. -/
def hexGrid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q =>
    (q.2 = p.2 ∧ q.1 = p.1 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ Even (p.1 + p.2))

/-- The closed neighborhood of a vertex of the hexagonal grid. -/
def closedNbhd (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  insert v (hexGrid.neighborSet v)

/-- A set `C` of vertices is an identifying code of the hexagonal grid if it dominates every
vertex and the sets $N[v] \cap C$ are pairwise distinct. -/
def IsIdentifyingCode (C : Set (ℤ × ℤ)) : Prop :=
  (∀ v, (closedNbhd v ∩ C).Nonempty) ∧
    ∀ u v, closedNbhd u ∩ C = closedNbhd v ∩ C → u = v

/-- The upper density of a set `C` of vertices, measured in the boxes $[-n, n]^2$. -/
noncomputable def upperDensity (C : Set (ℤ × ℤ)) : ℝ :=
  limsup (fun n : ℕ =>
    ((C ∩ (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n)).ncard : ℝ) / (2 * n + 1) ^ 2) atTop

/-! A finite-cell reduction retaining the exact upper density from the question. -/
namespace PeriodicReduction
open scoped Topology

lemma closed_explicit (x y : ℤ) :
    closedNbhd (x,y) =
      {(x,y), (x-1,y), (x+1,y), (x, if (x+y)%2 = 0 then y+1 else y-1)} := by
  ext ⟨a,b⟩
  simp only [closedNbhd, hexGrid, SimpleGraph.neighborSet, Set.mem_insert_iff,
    Set.mem_ofPred_eq, SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Prod.mk.injEq,
    Int.even_iff, ne_eq]
  split <;> constructor <;> intro h <;> omega

lemma symm_closed {v w : ℤ × ℤ} (h : w ∈ closedNbhd v) : v ∈ closedNbhd w := by
  change w = v ∨ hexGrid.Adj v w at h
  change v = w ∨ hexGrid.Adj w v
  exact h.imp Eq.symm fun a => a.symm

lemma short_distance {p q : ℤ × ℤ} (h : p ∈ closedNbhd q) :
    -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1 ∧ -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  rw [closed_explicit] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  dsimp
  split at h <;> omega

def box (n : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n

theorem box_size (n : ℕ) : (box n).ncard = (2*n+1)^2 := by
  have ht : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2*n+1 := by omega
  rw [box, Set.ncard_prod, Set.ncard_Icc, Int.card_Icc, ht, pow_two]

noncomputable def ratio (C : Set (ℤ × ℤ)) (n : ℕ) : ℝ :=
  ((C ∩ box n).ncard : ℝ) / (2*(n:ℝ)+1)^2

theorem general_nonneg (C : Set (ℤ × ℤ)) : 0 ≤ upperDensity C := by
  have bd (n : ℕ) : ratio C n ≤ 1 := by
    have hf : (box n).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    have hn := Set.ncard_le_ncard (Set.inter_subset_right (s := C) (t := box n)) hf
    rw [box_size] at hn
    unfold ratio
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (2*(n:ℝ)+1)^2)).mpr
    rw [one_mul]
    exact_mod_cast hn
  change 0 ≤ limsup (ratio C) atTop
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall bd))
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  exact le_trans (by unfold ratio; positivity : 0 ≤ ratio C n) hn


abbrev V := ℤ × ℤ

def Shift (n : ℕ) (t : V) : Prop :=
  (2*(n:ℤ)+6) ∣ t.1 ∧ (2*(n:ℤ)+6) ∣ t.2

def Repeats (n : ℕ) (A : Set V) : Prop :=
  ∀ p t, Shift n t → (p+t ∈ A ↔ p ∈ A)

def tile (n : ℕ) : Set V :=
  Set.Icc (-(n:ℤ)) (n+5) ×ˢ Set.Icc (-(n:ℤ)) (n+5)

/-- Copy the square of radius n, filling every gap. -/
def patched (n : ℕ) (C : Set V) : Set V :=
  {p | ∀ t, Shift n t → p+t ∈ box n → p+t ∈ C}

lemma patch_repeats (n : ℕ) (C : Set V) : Repeats n (patched n C) := by
  intro p t ht
  constructor
  · intro h u hu a
    have b : Shift n (u-t) := ⟨dvd_sub hu.1 ht.1, dvd_sub hu.2 ht.2⟩
    have eq : p+t+(u-t) = p+u := by abel
    rw [← eq] at a ⊢
    exact h (u-t) b a
  · intro h u hu a
    have b : Shift n (t+u) := ⟨dvd_add ht.1 hu.1, dvd_add ht.2 hu.2⟩
    rw [add_assoc] at a ⊢
    exact h (t+u) b a

lemma shift_closed {n : ℕ} {t : V} (ht : Shift n t) (w p : V) :
    w+t ∈ closedNbhd (p+t) ↔ w ∈ closedNbhd p := by
  have e : (2:ℤ) ∣ 2*(n:ℤ)+6 := ⟨n+3, by ring⟩
  have h₁ := Int.emod_eq_zero_of_dvd (dvd_trans e ht.1)
  have h₂ := Int.emod_eq_zero_of_dvd (dvd_trans e ht.2)
  rcases w with ⟨a,b⟩
  rcases p with ⟨x,y⟩
  change (a+t.1,b+t.2) ∈ closedNbhd (x+t.1,y+t.2) ↔ _
  rw [closed_explicit, closed_explicit]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  split_ifs <;> omega

def Near (p w : V) : Prop :=
  -2 ≤ p.1-w.1 ∧ p.1-w.1 ≤ 2 ∧ -2 ≤ p.2-w.2 ∧ p.2-w.2 ≤ 2

lemma near_of_common {p w u : V} (hp : p ∈ closedNbhd u) (hw : w ∈ closedNbhd u) :
    Near p w := by
  have a := short_distance hp
  have b := short_distance hw
  unfold Near
  omega

lemma small_dvd {m a b : ℤ} (ha : m ∣ a) (hb : m ∣ b)
    (h₁ : a-b < m) (h₂ : b-a < m) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub hb ha)
    omega
  · exact h
  · have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub ha hb)
    omega

/-- In any radius-two square the patch contains a translate of the code. -/
lemma patch_local (n : ℕ) (C : Set V) (w : V) :
    ∃ t, Shift n t ∧ ∀ p, Near p w → p+t ∈ C → p ∈ patched n C := by
  by_cases h : ∃ a t, Near a w ∧ Shift n t ∧ a+t ∈ box n
  · obtain ⟨a,t,ha,ht,hat⟩ := h
    refine ⟨t,ht,?_⟩
    intro p hp hc s hs hps
    have eq : s = t := by
      simp only [box, Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add] at hat hps
      unfold Near at ha hp
      exact Prod.ext (small_dvd hs.1 ht.1 (by omega) (by omega))
        (small_dvd hs.2 ht.2 (by omega) (by omega))
    rw [eq]
    exact hc
  · refine ⟨0, ⟨dvd_zero _,dvd_zero _⟩, ?_⟩
    intro p hp _ s hs a
    exact (h ⟨p,s,hp,hs,a⟩).elim

theorem patch_identifying (n : ℕ) {C : Set V} (hc : IsIdentifyingCode C) :
    IsIdentifyingCode (patched n C) := by
  have dom (u : V) : (closedNbhd u ∩ patched n C).Nonempty := by
    obtain ⟨t,ht,hh⟩ := patch_local n C u
    obtain ⟨p,hp,cp⟩ := hc.1 (u+t)
    have hu : p-t ∈ closedNbhd u := (shift_closed ht _ _).mp (by simpa using hp)
    have hu' : u ∈ closedNbhd u := Set.mem_insert _ _
    exact ⟨p-t,hu,hh _ (near_of_common hu hu') (by simpa using cp)⟩
  refine ⟨dom,?_⟩
  intro u v he
  obtain ⟨w,hw⟩ := dom u
  have hv : w ∈ closedNbhd v ∩ patched n C := he ▸ hw
  obtain ⟨t,ht,hh⟩ := patch_local n C w
  have inc (x y : V) (hx : w ∈ closedNbhd x)
      (e : closedNbhd x ∩ patched n C = closedNbhd y ∩ patched n C) :
      closedNbhd (x+t) ∩ C ⊆ closedNbhd (y+t) ∩ C := by
    rintro p ⟨hp,cp⟩
    have ha : p-t ∈ closedNbhd x := (shift_closed ht _ _).mp (by simpa using hp)
    have hb : p-t ∈ closedNbhd x ∩ patched n C :=
      ⟨ha,hh _ (near_of_common ha hx) (by simpa using cp)⟩
    rw [e] at hb
    exact ⟨by simpa using (shift_closed ht _ _).mpr hb.1,cp⟩
  exact add_right_cancel (hc.2 (u+t) (v+t)
    (Set.Subset.antisymm (inc u v hw.1 he) (inc v u hv.1 he.symm)))

lemma tile_size (n : ℕ) : (tile n).ncard = (2*n+6)^2 := by
  have ht : ((n:ℤ)+5+1 - -(n:ℤ)).toNat = 2*n+6 := by omega
  rw [tile, Set.ncard_prod, Set.ncard_Icc, Int.card_Icc, ht, pow_two]

lemma patch_weight (n : ℕ) (C : Set V) :
    (patched n C ∩ tile n).ncard + (2*n+1)^2 ≤ (C ∩ box n).ncard + (2*n+6)^2 := by
  have f : (tile n).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have b : box n ⊆ tile n := by
    simp only [Set.subset_def, box, tile, Set.mem_prod, Set.mem_Icc]
    intro p h
    omega
  have sub : patched n C ∩ tile n ⊆ (C ∩ box n) ∪ (tile n \ box n) := by
    rintro p ⟨hp,ht⟩
    by_cases h : p ∈ box n
    · have h0 := hp 0 ⟨dvd_zero _,dvd_zero _⟩ (by simpa using h)
      exact Or.inl ⟨by simpa using h0,h⟩
    · exact Or.inr ⟨ht,h⟩
  have fin : (C ∩ box n ∪ (tile n \ box n)).Finite :=
    ((f.subset b).subset Set.inter_subset_right).union f.sdiff
  have hn := (Set.ncard_le_ncard sub fin).trans (Set.ncard_union_le _ _)
  have h := Set.ncard_sdiff_add_ncard_of_subset b f
  rw [box_size,tile_size] at h
  omega

theorem finite_lower_transfer (b : ℝ)
    (hl : ∀ (n : ℕ) (A : Set V), Repeats n A → IsIdentifyingCode A →
      b * (2*(n:ℝ)+6)^2 ≤ ((A ∩ tile n).ncard : ℝ))
    {C : Set V} (hC : IsIdentifyingCode C) : b ≤ upperDensity C := by
  let g (n : ℕ) := 1 + (b-1) * (1 + 5 / (2*(n:ℝ)+1))^2
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg : Tendsto g atTop (𝓝 b) := by
    have hz : Tendsto (fun n : ℕ => (5:ℝ)/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := b-1)).mul
        (((tendsto_const_nhds (x := (1:ℝ))).add hz).pow 2))
    simpa [g] using h
  have hb (n : ℕ) : g n ≤ ratio C n := by
    have hn : ((patched n C ∩ tile n).ncard : ℝ) + (2*(n:ℝ)+1)^2 ≤
        ((C ∩ box n).ncard : ℝ) + (2*(n:ℝ)+6)^2 := by exact_mod_cast patch_weight n C
    have h := hl n _ (patch_repeats n C) (patch_identifying n hC)
    have hpos : (0:ℝ) < 2*(n:ℝ)+1 := by positivity
    unfold g ratio
    field_simp
    linarith
  have bd (n : ℕ) : ratio C n ≤ 1 := by
    have hf : (box n).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    have hn := Set.ncard_le_ncard (Set.inter_subset_right (s := C) (t := box n)) hf
    rw [box_size] at hn
    unfold ratio
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (2*(n:ℝ)+1)^2)).mpr
    rw [one_mul]
    exact_mod_cast hn
  change b ≤ limsup (ratio C) atTop
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall bd))
  intro d hd
  exact le_of_tendsto hg (hd.mono (fun n h => (hb n).trans h))

#print axioms patch_identifying
#print axioms finite_lower_transfer

lemma univ_identifying : IsIdentifyingCode (Set.univ : Set V) := by
  constructor
  · intro u
    exact ⟨u,Set.mem_insert _ _,Set.mem_univ _⟩
  · rintro ⟨x,y⟩ ⟨a,b⟩ h
    rw [Set.inter_univ, Set.inter_univ] at h
    have l : (x-1,y) ∈ closedNbhd (a,b) := by
      rw [← h, closed_explicit]
      simp
    have r : (x+1,y) ∈ closedNbhd (a,b) := by
      rw [← h, closed_explicit]
      simp
    have hr := short_distance r
    dsimp at hr
    rw [closed_explicit] at l
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at l
    simp only [Prod.mk.injEq]
    split at l <;> omega

def foldInt (n : ℕ) (x : ℤ) : ℤ := (x+n) % (2*(n:ℤ)+6) - n

def rep (n : ℕ) (p : V) : V := (foldInt n p.1,foldInt n p.2)

lemma fold_bounds (n : ℕ) (x : ℤ) :
    -(n:ℤ) ≤ foldInt n x ∧ foldInt n x ≤ (n:ℤ)+5 := by
  have h : 0 < 2*(n:ℤ)+6 := by omega
  have hu := Int.emod_lt_of_pos (x+n) h
  have hl := Int.emod_nonneg (x+n) (ne_of_gt h)
  unfold foldInt
  omega

lemma fold_dvd (n : ℕ) (x : ℤ) : 2*(n:ℤ)+6 ∣ foldInt n x - x := by
  refine ⟨-((x+n) / (2*(n:ℤ)+6)),?_⟩
  unfold foldInt
  linarith [Int.emod_add_mul_ediv (x+n) (2*(n:ℤ)+6)]

lemma rep_shift (n : ℕ) (p : V) : Shift n (rep n p - p) :=
  ⟨fold_dvd n p.1,fold_dvd n p.2⟩

def pack (n : ℕ) (u : V × V) : V × V := (u.1+u.2,rep n u.1)

lemma pack_inj (n k : ℕ) (A : Set V) :
    Set.InjOn (pack n) ((A ∩ box k) ×ˢ tile n) := by
  rintro ⟨p,d⟩ hd ⟨q,e⟩ he h
  change (p+d,rep n p) = (q+e,rep n q) at h
  rw [Prod.mk.injEq] at h
  have b := rep_shift n p
  rw [h.2] at b
  have c := rep_shift n q
  have hde : Shift n (d-e) := by
    rw [show d-e = (rep n q - p) - (rep n q - q) by
      rw [← show q-p = d-e by rw [sub_eq_sub_iff_add_eq_add]; exact h.1.symm.trans (add_comm _ _)]
      abel]
    exact ⟨dvd_sub b.1 c.1,dvd_sub b.2 c.2⟩
  have dd : d ∈ tile n := hd.2
  have ee : e ∈ tile n := he.2
  simp only [tile,Set.mem_prod,Set.mem_Icc] at dd ee
  simp only [Shift,Prod.fst_sub,Prod.snd_sub] at hde
  have deq : d = e := by
    have uniq (a b : ℤ) (hdvd : 2*(n:ℤ)+6 ∣ a-b)
        (ha : -(n:ℤ) ≤ a ∧ a ≤ (n:ℤ)+5) (hb : -(n:ℤ) ≤ b ∧ b ≤ (n:ℤ)+5) :
        a = b := by
      have := small_dvd hdvd (dvd_zero _) (by omega) (by omega)
      omega
    exact Prod.ext (uniq _ _ hde.1 dd.1 ee.1) (uniq _ _ hde.2 dd.2 ee.2)
  have h0 := h.1
  rw [deq] at h0
  exact Prod.ext (add_right_cancel h0) deq

theorem cell_count (n k : ℕ) {A : Set V} (ha : Repeats n A) :
    (A ∩ box k).ncard * (2*n+6)^2 ≤ (2*(k+n+5)+1)^2 * (A ∩ tile n).ncard := by
  have hm : ∀ u ∈ (A ∩ box k) ×ˢ tile n,
      pack n u ∈ box (k+n+5) ×ˢ (A ∩ tile n) := by
    rintro ⟨p,d⟩ ⟨⟨hp,hb⟩,hd⟩
    refine ⟨?_,?_,fold_bounds n p.1,fold_bounds n p.2⟩
    · simp only [box,tile,pack,Set.mem_prod,Set.mem_Icc,Prod.fst_add,Prod.snd_add] at hb hd ⊢
      omega
    · have h := (ha p _ (rep_shift n p)).mpr hp
      rw [show p+(rep n p-p) = rep n p by abel] at h
      exact h
  have f : (tile n).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have ft : (box (k+n+5) ×ˢ (A ∩ tile n)).Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod
      (f.subset Set.inter_subset_right)
  have h := Set.ncard_le_ncard_of_injOn (pack n) hm (pack_inj n k A) ft
  rw [Set.ncard_prod,Set.ncard_prod,box_size,tile_size] at h
  exact h

noncomputable def rate (n : ℕ) (A : Set V) : ℝ :=
  ((A ∩ tile n).ncard : ℝ) / (2*(n:ℝ)+6)^2

theorem upper_cell (n : ℕ) {A : Set V} (ha : Repeats n A) :
    upperDensity A ≤ rate n A := by
  let g (k : ℕ) := rate n A * (1 + (2*(n:ℝ)+10)/(2*(k:ℝ)+1))^2
  have ht : Tendsto (fun k : ℕ => 2*(k:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
    intro k
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hg : Tendsto g atTop (𝓝 (rate n A)) := by
    have hz : Tendsto (fun k : ℕ => (2*(n:ℝ)+10)/(2*(k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have h := (tendsto_const_nhds (x := rate n A)).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add hz).pow 2)
    simpa [g] using h
  have hb (k : ℕ) : ratio A k ≤ g k := by
    have hn : ((A ∩ box k).ncard : ℝ) * (2*(n:ℝ)+6)^2 ≤
        (2*((k:ℝ)+n+5)+1)^2 * ((A ∩ tile n).ncard : ℝ) := by
      exact_mod_cast cell_count n k ha
    unfold ratio g rate
    have hpos : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
    have hpos' : (0:ℝ) < 2*(n:ℝ)+6 := by positivity
    field_simp
    linarith
  change limsup (ratio A) atTop ≤ rate n A
  rw [← hg.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall hb)
    (isCoboundedUnder_le_of_le _ (x := 0) (fun i => by unfold ratio; positivity))
    hg.isBoundedUnder_le

/-- The original infimum equals the infimum of the cell fractions on
even square periods of side at least six. No bound on the period is assumed. -/
theorem periodic_reduction :
    sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} =
    sInf {d : ℝ | ∃ (n : ℕ) (A : Set V), Repeats n A ∧ IsIdentifyingCode A ∧ d = rate n A} := by
  let S := {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C}
  let P := {d : ℝ | ∃ (n : ℕ) (A : Set V), Repeats n A ∧ IsIdentifyingCode A ∧ d = rate n A}
  have ns : S.Nonempty := ⟨_,_,univ_identifying,rfl⟩
  have np : P.Nonempty := ⟨_,0,Set.univ,by intro p t _; simp,univ_identifying,rfl⟩
  have bs : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨C,_,rfl⟩
    exact general_nonneg C
  have bp : BddBelow P := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,A,_,_,rfl⟩
    unfold rate
    positivity
  change sInf S = sInf P
  apply le_antisymm
  · apply le_csInf np
    rintro _ ⟨n,A,ha,hA,rfl⟩
    exact (csInf_le bs (show upperDensity A ∈ S from ⟨A,hA,rfl⟩)).trans (upper_cell n ha)
  · apply le_csInf ns
    rintro _ ⟨C,hC,rfl⟩
    apply finite_lower_transfer _ _ hC
    intro n A ha hA
    have h := csInf_le bp (show rate n A ∈ P from ⟨n,A,ha,hA,rfl⟩)
    exact (le_div_iff₀ (by positivity : (0:ℝ) < (2*(n:ℝ)+6)^2)).mp h

#print axioms upper_cell
#print axioms periodic_reduction

end PeriodicReduction
end Arxiv.«2610.32192»

