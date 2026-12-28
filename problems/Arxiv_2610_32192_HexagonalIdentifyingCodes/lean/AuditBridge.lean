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

/-! # A certified periodic upper bound
The local computation uses ordinary kernel reduction on 126 residues.
The comparison of box counts is an explicit injection.
-/
namespace PeriodicBound

def red (n : ℤ) : ℕ := (n % 126).toNat

def phase (p : ℤ × ℤ) : ℕ :=
  red (-6*p.1 - 4*p.2 + (p.1+p.2)%2)

def bit (k : ℕ) : Bool :=
  (26973497722367974736872614604099959047 / 2^k) % 2 == 1

def periodicCode : Set (ℤ × ℤ) := {p | bit (phase p) = true}

def fan (k : ℕ) : List ℕ :=
  if k % 2 = 0 then [k, red (k+7), red ((k : ℤ)-5), red ((k : ℤ)-3)]
  else [k, red (k+5), red ((k : ℤ)-7), red (k+3)]

def separates (u v : ℕ) : Bool :=
  (fan u ++ fan v).any fun k =>
    bit k && (decide (k ∈ fan u) != decide (k ∈ fan v))

def test (w : ℕ) : Bool :=
  (fan w).any bit && (fan w).all fun u =>
    (fan w).all fun v => u == v || separates u v

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem finite_check : ∀ w : Fin 126, test w.val = true := by
  decide +kernel

theorem phase_lt (p : ℤ × ℤ) : phase p < 126 := by
  unfold phase red
  omega

lemma red_add (n m : ℤ) : red ((red n : ℤ) + m) = red (n + m) := by
  unfold red
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (126 : ℤ) ≠ 0)),
    Int.emod_add_emod]

lemma closed_explicit (x y : ℤ) :
    closedNbhd (x,y) =
      {(x,y), (x-1,y), (x+1,y), (x, if (x+y)%2 = 0 then y+1 else y-1)} := by
  ext ⟨a,b⟩
  simp only [closedNbhd, hexGrid, SimpleGraph.neighborSet, Set.mem_insert_iff,
    Set.mem_ofPred_eq, SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Prod.mk.injEq,
    Int.even_iff, ne_eq]
  split <;> constructor <;> intro h <;> omega

lemma fan_iff (p : ℤ × ℤ) (k : ℕ) :
    k ∈ fan (phase p) ↔ ∃ w ∈ closedNbhd p, phase w = k := by
  rcases p with ⟨x,y⟩
  rw [closed_explicit]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right,
    exists_or, exists_eq_left]
  by_cases h : (x+y)%2 = 0
  · have ht : phase (x,y) % 2 = 0 := by unfold phase red; dsimp; omega
    have hl : phase (x-1,y) = red ((phase (x,y) : ℤ) + 7) := by
      unfold phase; rw [red_add]; congr 1; dsimp; omega
    have hr : phase (x+1,y) = red ((phase (x,y) : ℤ) - 5) := by
      unfold phase; rw [sub_eq_add_neg _ (5 : ℤ), red_add]; congr 1; dsimp; omega
    have hu : phase (x,y+1) = red ((phase (x,y) : ℤ) - 3) := by
      unfold phase; rw [sub_eq_add_neg _ (3 : ℤ), red_add]; congr 1; dsimp; omega
    simp [fan, ht, h, hl, hr, hu, eq_comm]
  · have ht : phase (x,y) % 2 ≠ 0 := by unfold phase red; dsimp; omega
    have hl : phase (x-1,y) = red ((phase (x,y) : ℤ) + 5) := by
      unfold phase; rw [red_add]; congr 1; dsimp; omega
    have hr : phase (x+1,y) = red ((phase (x,y) : ℤ) - 7) := by
      unfold phase; rw [sub_eq_add_neg _ (7 : ℤ), red_add]; congr 1; dsimp; omega
    have hd : phase (x,y-1) = red ((phase (x,y) : ℤ) + 3) := by
      unfold phase; rw [red_add]; congr 1; dsimp; omega
    simp [fan, ht, h, hl, hr, hd, eq_comm]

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

lemma phase_eq {p q : ℤ × ℤ} (he : phase p = phase q) :
    ∃ k : ℤ, 3*(p.1-q.1) + 2*(p.2-q.2) = 63*k ∧
      (p.1+p.2)%2 = (q.1+q.2)%2 := by
  unfold phase red at he
  have e := congrArg Int.ofNat he
  change (((_ : ℤ).toNat : ℤ)) = (((_ : ℤ).toNat : ℤ)) at e
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (126 : ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (126 : ℤ) ≠ 0))] at e
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  have aux (r s t : ℤ) (a : r%2 - s%2 = 2*t) : r%2 = s%2 := by omega
  have h := aux (p.1+p.2) (q.1+q.2)
    (63*k+3*(p.1-q.1)+2*(p.2-q.2)) (by linarith)
  exact ⟨-k, by linarith, h⟩

lemma local_inj {p q w : ℤ × ℤ} (hp : p ∈ closedNbhd w) (hq : q ∈ closedNbhd w)
    (he : phase p = phase q) : p = q := by
  have h₁ := short_distance hp
  have h₂ := short_distance hq
  obtain ⟨k,hk,_⟩ := phase_eq he
  have h₀ : k = 0 := by omega
  have h₃ : p.1-q.1 = -2 ∨ p.1-q.1 = -1 ∨ p.1-q.1 = 0 ∨ p.1-q.1 = 1 ∨
      p.1-q.1 = 2 := by omega
  apply Prod.ext <;> rcases h₃ with h|h|h|h|h <;> omega

theorem periodic_identifying : IsIdentifyingCode periodicCode := by
  have ok (w : ℤ × ℤ) := finite_check ⟨phase w, phase_lt w⟩
  simp only [test, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at ok
  have dom (v : ℤ × ℤ) : (closedNbhd v ∩ periodicCode).Nonempty := by
    obtain ⟨k, hk, hb⟩ := (ok v).1
    obtain ⟨w, hw, rfl⟩ := (fan_iff v k).mp hk
    exact ⟨w, hw, hb⟩
  refine ⟨dom, ?_⟩
  intro u v huv
  obtain ⟨w, hw⟩ := dom u
  have hv : w ∈ closedNbhd v ∩ periodicCode := huv ▸ hw
  have hu' := symm_closed hw.1
  have hv' := symm_closed hv.1
  have tu := (fan_iff w _).mpr ⟨u,hu',rfl⟩
  have tv := (fan_iff w _).mpr ⟨v,hv',rfl⟩
  rcases (ok w).2 _ tu _ tv with he | hs
  · exact local_inj hu' hv' he
  · simp only [separates, List.any_eq_true, Bool.and_eq_true] at hs
    obtain ⟨k, _, hb, hn⟩ := hs
    have link (p : ℤ × ℤ) : k ∈ fan (phase p) ↔
        ∃ t ∈ closedNbhd p ∩ periodicCode, phase t = k := by
      rw [fan_iff]
      constructor
      · rintro ⟨t, h, rfl⟩
        exact ⟨t, ⟨h,hb⟩,rfl⟩
      · rintro ⟨t, h, rfl⟩
        exact ⟨t,h.1,rfl⟩
    have eq : k ∈ fan (phase u) ↔ k ∈ fan (phase v) := by rw [link, link, huv]
    simp [eq] at hn

def box (n : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n

theorem box_size (n : ℕ) : (box n).ncard = (2*n+1)^2 := by
  have ht : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2*n+1 := by omega
  rw [box, Set.ncard_prod, Set.ncard_Icc, Int.card_Icc, ht, pow_two]

def selected : Finset ℕ := (Finset.range 126).filter (fun i => bit i = true)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem selected_size : selected.card = 53 := by decide +kernel

def pack (u : (ℤ × ℤ) × ℤ) : (ℤ × ℤ) × ℕ :=
  ((u.1.1 - u.2/2 - 2*(u.2%2), u.1.2 + u.2/2 + 3*(u.2%2)), phase u.1)

lemma pack_inj (n : ℕ) :
    Set.InjOn pack ((periodicCode ∩ box n) ×ˢ Set.Icc (0 : ℤ) 125) := by
  rintro ⟨p,a⟩ ha ⟨q,b⟩ hb he
  have ha' : 0 ≤ a ∧ a ≤ 125 := ha.2
  have hb' : 0 ≤ b ∧ b ≤ 125 := hb.2
  simp only [pack, Prod.mk.injEq] at he
  obtain ⟨k,hk,hp⟩ := phase_eq he.2
  have h₁ : a/2 - b/2 = 63*k := by linarith [he.1.1, he.1.2]
  have h₂ : a/2 = b/2 := by omega
  have h₃ : a%2 = b%2 := by omega
  have heq : a = b := by omega
  have heqp : p = q := by apply Prod.ext <;> omega
  rw [heq, heqp]

theorem box_estimate (n : ℕ) :
    (periodicCode ∩ box n).ncard * 126 ≤ (2*(n+65)+1)^2 * 53 := by
  have hm : ∀ u ∈ (periodicCode ∩ box n) ×ˢ Set.Icc (0 : ℤ) 125,
      pack u ∈ box (n+65) ×ˢ (↑selected : Set ℕ) := by
    rintro ⟨p,i⟩ ⟨⟨hc, hp⟩, hi⟩
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (phase_lt p),hc⟩⟩
    simp only [pack,box,Set.mem_prod,Set.mem_Icc] at hp hi ⊢
    omega
  have ht : (box (n+65) ×ˢ (↑selected : Set ℕ)).Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod selected.finite_toSet
  have h := Set.ncard_le_ncard_of_injOn pack hm (pack_inj n) ht
  rw [Set.ncard_prod, Set.ncard_prod, box_size, Set.ncard_Icc, Int.card_Icc] at h
  simpa [selected_size] using h

open scoped Topology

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

theorem estimate : upperDensity periodicCode ≤ 53 / 126 := by
  let g (n : ℕ) := (53/126 : ℝ) * (1 + 130/(2*(n:ℝ)+1))^2
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg : Tendsto g atTop (𝓝 (53/126)) := by
    have hz : Tendsto (fun n : ℕ => (130:ℝ)/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have h := (tendsto_const_nhds (x := (53/126 : ℝ))).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add hz).pow 2)
    simpa [g] using h
  have hb (n : ℕ) : ratio periodicCode n ≤ g n := by
    have hn : ((periodicCode ∩ box n).ncard : ℝ) * 126 ≤
        (2*((n:ℝ)+65)+1)^2 * 53 := by exact_mod_cast box_estimate n
    unfold ratio g
    have hpos : (0:ℝ) < 2*(n:ℝ)+1 := by positivity
    field_simp
    nlinarith
  change limsup (ratio periodicCode) atTop ≤ 53 / 126
  rw [← hg.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall hb)
    (isCoboundedUnder_le_of_le _ (x := 0) (fun i => by unfold ratio; positivity))
    hg.isBoundedUnder_le

theorem upper_bound :
    sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} ≤ 53 / 126 := by
  apply le_trans _ estimate
  apply csInf_le _ (show upperDensity periodicCode ∈
      {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} from
    ⟨periodicCode,periodic_identifying,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨C,_,rfl⟩
  exact general_nonneg C

#print axioms periodic_identifying
#print axioms upper_bound
end PeriodicBound
end Arxiv.«2610.32192»


/- Added by the referee. Count the unmarked residues with the same injection. -/
namespace Arxiv.«2610.32192».PeriodicBound
open Filter
open scoped Topology

def absentAudit : Finset ℕ := (Finset.range 126).filter (fun i => bit i = false)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem absentAudit_size : absentAudit.card = 73 := by decide +kernel

lemma pack_absent_inj (n : ℕ) :
    Set.InjOn pack ((box n \ periodicCode) ×ˢ Set.Icc (0 : ℤ) 125) := by
  rintro ⟨p,a⟩ ha ⟨q,b⟩ hb he
  have ha' : 0 ≤ a ∧ a ≤ 125 := ha.2
  have hb' : 0 ≤ b ∧ b ≤ 125 := hb.2
  simp only [pack, Prod.mk.injEq] at he
  obtain ⟨k,hk,hp⟩ := phase_eq he.2
  have h₁ : a/2 - b/2 = 63*k := by linarith [he.1.1, he.1.2]
  have h₂ : a/2 = b/2 := by omega
  have h₃ : a%2 = b%2 := by omega
  have heq : a = b := by omega
  have heqp : p = q := by apply Prod.ext <;> omega
  rw [heq, heqp]


theorem absent_estimate (n : ℕ) :
    (box n \ periodicCode).ncard * 126 ≤ (2*(n+65)+1)^2 * 73 := by
  have hm : ∀ u ∈ (box n \ periodicCode) ×ˢ Set.Icc (0 : ℤ) 125,
      pack u ∈ box (n+65) ×ˢ (↑absentAudit : Set ℕ) := by
    rintro ⟨p,i⟩ ⟨⟨hp,hc⟩,hi⟩
    have hb : bit (phase p) = false := by
      change ¬ bit (phase p) = true at hc
      simpa using hc
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (phase_lt p),hb⟩⟩
    simp only [pack,box,Set.mem_prod,Set.mem_Icc] at hp hi ⊢
    omega
  have hf : (box (n+65) ×ˢ (↑absentAudit : Set ℕ)).Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod absentAudit.finite_toSet
  have h := Set.ncard_le_ncard_of_injOn pack hm (pack_absent_inj n) hf
  rw [Set.ncard_prod, Set.ncard_prod, box_size, Set.ncard_Icc, Int.card_Icc] at h
  simpa [absentAudit_size] using h

theorem exact_witness_density : upperDensity periodicCode = 53 / 126 := by
  refine le_antisymm estimate ?_
  let g (n : ℕ) := 1 - (73/126 : ℝ) * (1 + 130/(2*(n:ℝ)+1))^2
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg : Tendsto g atTop (𝓝 (53/126)) := by
    have hz : Tendsto (fun n : ℕ => (130:ℝ)/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    rw [show (53/126:ℝ) = 1 - (73/126) * (1 + 0)^2 by norm_num]
    exact (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (73/126:ℝ))).mul
        (((tendsto_const_nhds (x := (1:ℝ))).add hz).pow 2))
  have hf (n : ℕ) : (box n).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hb (n : ℕ) : g n ≤ ratio periodicCode n := by
    have hsub : periodicCode ∩ box n ⊆ box n := Set.inter_subset_right
    have hs := Set.ncard_sdiff_add_ncard_of_subset hsub (hf n)
    have eq : box n \ (periodicCode ∩ box n) = box n \ periodicCode := by
      ext x
      simp only [Set.mem_sdiff,Set.mem_inter_iff]
      tauto
    rw [eq,box_size] at hs
    have hs' : ((box n \ periodicCode).ncard : ℝ) +
        ((periodicCode ∩ box n).ncard : ℝ) = (2*(n:ℝ)+1)^2 := by exact_mod_cast hs
    have ha : ((box n \ periodicCode).ncard : ℝ) * 126 ≤
        (2*((n:ℝ)+65)+1)^2 * 73 := by exact_mod_cast absent_estimate n
    have hp : (0:ℝ) < 2*(n:ℝ)+1 := by positivity
    unfold g ratio
    field_simp
    nlinarith
  have bd (n : ℕ) : ratio periodicCode n ≤ 1 := by
    have hn := Set.ncard_le_ncard (Set.inter_subset_right (s := periodicCode) (t := box n)) (hf n)
    rw [box_size] at hn
    unfold ratio
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (2*(n:ℝ)+1)^2)).mpr
    rw [one_mul]
    exact_mod_cast hn
  change 53 / 126 ≤ limsup (ratio periodicCode) atTop
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall bd))
  intro d hd
  exact le_of_tendsto hg (hd.mono (fun n h => (hb n).trans h))

#print axioms exact_witness_density
end Arxiv.«2610.32192».PeriodicBound

namespace Arxiv.«2610.32192»
open Filter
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

/-!
Algebraic part of the second discharging, on a finite period.
Each incidence is a face with one of its six sides. Incidences are
never merged, including in short periods. The score mean, first
local floor, low-neighbor test, and active-face inequality are inputs.
The finite enumerations establishing those inputs are external.
-/

namespace HexagonalCharge

abbrev Side := Fin 6

def highPayment (e : ℤ) : ℤ :=
  if 5368204 ≤ e then e - 481604 else 0

lemma high_nonneg (e : ℤ) : 0 ≤ highPayment e := by
  unfold highPayment
  split <;> omega

def share (w : ℤ) (s : Finset Side) (i : Side) : ℤ :=
  if i ∈ s then w / (s.card : ℤ) else 0

lemma share_nonneg {w : ℤ} (hw : 0 ≤ w) (s : Finset Side) (i : Side) :
    0 ≤ share w s i := by
  unfold share
  split
  · exact Int.ediv_nonneg hw (by positivity)
  · exact le_rfl

theorem share_bound {w : ℤ} (hw : 0 ≤ w) (s : Finset Side) :
    ∑ i, share w s i ≤ w := by
  have h : ∑ i, share w s i = (s.card : ℤ) * (w / (s.card : ℤ)) := by
    simp [share]
  rw [h, mul_comm]
  by_cases hs : (s.card : ℤ) = 0
  · simpa [hs] using hw
  · exact Int.ediv_mul_le w hs

variable {V : Type} [Fintype V]

def sent (p : V × Side → ℤ) (x : V) : ℤ := ∑ i, p (x,i)

def received (rev : Equiv.Perm (V × Side)) (p : V × Side → ℤ) (x : V) : ℤ :=
  ∑ i, p (rev (x,i))

theorem conserved (rev : Equiv.Perm (V × Side)) (p : V × Side → ℤ) :
    ∑ x, received rev p x = ∑ x, sent p x := by
  have h : (∑ z, p (rev z)) = ∑ z, p z := Equiv.sum_comp rev p
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

theorem cancellation (rev : Equiv.Perm (V × Side)) (p : V × Side → ℤ)
    (hp : ∀ z, p (rev z) = -p z) : ∑ x, sent p x = 0 := by
  have h : (∑ z, p (rev z)) = ∑ z, p z := Equiv.sum_comp rev p
  simp_rw [hp] at h
  rw [Finset.sum_neg_distrib] at h
  have hz : ∑ z, p z = 0 := by omega
  rw [Fintype.sum_prod_type] at hz
  exact hz

/-- The two orientations of the raw face charge have the same selected
count m. Combine their vertex tables into a single incidence function r
and their edge tables into a single incidence function phi. The two
permutations a,b visit the other two faces at each vertex. -/
def paired (m : V → ℤ) (r phi : V × Side → ℤ)
    (a b : Equiv.Perm (V × Side)) (x : V) : ℤ :=
  2 * (3 * 66220 * (55 * m x - 6 * 23) - 3 * 9240) +
  (2 * sent r x - received a r x - received b r x) + 3 * sent phi x

def excess (m : V → ℤ) (r phi p : V × Side → ℤ)
    (a b : Equiv.Perm (V × Side)) (sh : Fin 7 → Equiv.Perm V) (x : V) : ℤ :=
  (∑ j, paired m r phi a b (sh j x)) + sent p x - 1381796

/-- Algebra of the first score. U counts selected vertices. The inputs
include the incidence count and antisymmetry of both payment tables. -/
theorem first_mean (m : V → ℤ) (r phi p : V × Side → ℤ)
    (a b rev : Equiv.Perm (V × Side)) (sh : Fin 7 → Equiv.Perm V)
    (U : ℤ) (d : ℝ) (hm : ∑ x, m x = 3 * U)
    (hd : (U : ℝ) = 2 * Fintype.card V * d)
    (hphi : ∀ z, phi (rev z) = -phi z) (hp : ∀ z, p (rev z) = -p z) :
    ((∑ x, excess m r phi p a b sh x : ℤ) : ℝ) =
      Fintype.card V * (917809200 * (d - 18 / 43) - 1381796) := by
  have pair_sum : ∑ x, paired m r phi a b x =
      2 * (3 * 66220 * (55 * (3 * U) - (Fintype.card V : ℤ) * (6 * 23)) -
        (Fintype.card V : ℤ) * (3 * 9240)) := by
    simp only [paired, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hm, conserved, cancellation rev phi hphi,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have copies : (∑ x, ∑ j, paired m r phi a b (sh j x)) =
      7 * ∑ x, paired m r phi a b x := by
    rw [Finset.sum_comm]
    have h (j : Fin 7) : (∑ x, paired m r phi a b (sh j x)) =
        ∑ x, paired m r phi a b x := Equiv.sum_comp (sh j) _
    simp [h]
  simp only [excess, Finset.sum_add_distrib, Finset.sum_sub_distrib, copies, pair_sum,
    cancellation rev p hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [hd]
  ring



def first (e : V → ℤ) (z : V × Side) : ℤ := highPayment (e z.1)

def balance (rev : Equiv.Perm (V × Side)) (e : V → ℤ) (x : V) : ℤ :=
  6 * e x + (received rev (first e) x - sent (first e) x)

def second (rev : Equiv.Perm (V × Side)) (e : V → ℤ)
    (recipients : V → Finset Side) (z : V × Side) : ℤ :=
  share (balance rev e z.1 - 2889624) (recipients z.1) z.2

omit [Fintype V] in
theorem inactive_balance (rev : Equiv.Perm (V × Side)) (e : V → ℤ) (x : V)
    (he : 0 ≤ e x)
    (hn : e x < 5368204 → ∃ i, 5368204 ≤ e (rev (x,i)).1) :
    2889624 ≤ balance rev e x := by
  have hout : sent (first e) x = 6 * highPayment (e x) := by
    simp [sent, first]
  have nn (i : Side) : 0 ≤ first e (rev (x,i)) := high_nonneg _
  unfold balance
  rw [hout]
  by_cases h : 5368204 ≤ e x
  · have hi : 0 ≤ received rev (first e) x :=
      Finset.sum_nonneg (fun i _ => nn i)
    simp only [highPayment, h, ↓reduceIte]
    omega
  · obtain ⟨i,hi⟩ := hn (by omega)
    have ha : first e (rev (x,i)) ≤ received rev (first e) x :=
      Finset.single_le_sum (f := fun j => first e (rev (x,j))) (fun j _ => nn j)
        (Finset.mem_univ i)
    have hb : first e (rev (x,i)) = e (rev (x,i)).1 - 481604 := by
      simp [first, highPayment, hi]
    simp only [highPayment, h, ↓reduceIte]
    omega

/-- On any finite set of faces, the active inequalities and the local
conditions on inactive faces suffice for the required mean excess. -/
theorem total_excess (rev : Equiv.Perm (V × Side)) (e : V → ℤ)
    (active : V → Prop) (r : V → Finset Side) (p : V × Side → ℤ)
    (he : ∀ x, 0 ≤ e x)
    (hn : ∀ x, ¬ active x → e x < 5368204 → ∃ i, 5368204 ≤ e (rev (x,i)).1)
    (hr : ∀ x, active x → r x = ∅)
    (hz : ∀ x, ¬ active x → ∀ i, p (x,i) = 0)
    (hp : ∀ z, p (rev z) = -p z)
    (ha : ∀ x, active x →
      2889624 ≤ balance rev e x + received rev (second rev e r) x + sent p x) :
    481604 * (Fintype.card V : ℤ) ≤ ∑ x, e x := by
  let q := second rev e r
  have fund (x : V) (h : ¬ active x) : 0 ≤ balance rev e x - 2889624 :=
    sub_nonneg.mpr (inactive_balance rev e x (he x) (hn x h))
  have qzero (x : V) (hx : active x) (i : Side) : q (x,i) = 0 := by
    simp [q, second, hr x hx, share]
  have qpos (z : V × Side) : 0 ≤ q z := by
    obtain ⟨x,i⟩ := z
    by_cases hx : active x
    · exact le_of_eq (qzero x hx i).symm
    · exact share_nonneg (fund x hx) (r x) i
  have hpoint (x : V) : 2889624 ≤ balance rev e x +
      (received rev q x - sent q x) + sent p x := by
    by_cases hx : active x
    · have hs : sent q x = 0 := by simp [sent, qzero x hx]
      rw [hs, sub_zero]
      exact ha x hx
    · have hs : sent q x ≤ balance rev e x - 2889624 :=
        share_bound (fund x hx) (r x)
      have hi : 0 ≤ received rev q x :=
        Finset.sum_nonneg (fun i _ => qpos (rev (x,i)))
      have h0 : sent p x = 0 := by simp [sent, hz x hx]
      omega
  have h : (∑ _x : V, (2889624 : ℤ)) ≤ ∑ x, (balance rev e x +
      (received rev q x - sent q x) + sent p x) :=
    Finset.sum_le_sum (fun x _ => hpoint x)
  simp only [balance, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    conserved, sub_self, add_zero, cancellation rev p hp, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  omega

/-- Numerical conversion of the integer excess to the cell fraction. -/
theorem mean_to_fraction (N : ℕ) (hN : 0 < N) (E : ℤ) (d : ℝ)
    (he : 481604 * (N : ℤ) ≤ E)
    (hm : (E : ℝ) = N * (917809200 * (d - 18 / 43) - 1381796)) :
    53 / 126 ≤ d := by
  have h : (481604 : ℝ) * N ≤ E := by exact_mod_cast he
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hm, mul_comm (481604 : ℝ)] at h
  have h' := le_of_mul_le_mul_left h pos
  linarith

#print axioms share_bound
#print axioms inactive_balance
#print axioms first_mean
#print axioms total_excess
#print axioms mean_to_fraction

end HexagonalCharge

/- Added by the referee. This is a conditional statement. It does not
   formalize the construction of the ledger or the finite enumerations. -/
namespace Arxiv.«2610.32192».Audit
open HexagonalCharge PeriodicReduction

abbrev Cell (n : ℕ) := Fin (2*(n+3)^2)

structure Ledger (n : ℕ) where
  m : Cell n → ℤ
  rule : Cell n × Side → ℤ
  phi : Cell n × Side → ℤ
  firstPrice : Cell n × Side → ℤ
  a : Equiv.Perm (Cell n × Side)
  b : Equiv.Perm (Cell n × Side)
  reverse : Equiv.Perm (Cell n × Side)
  shifts : Fin 7 → Equiv.Perm (Cell n)
  active : Cell n → Prop
  beneficiaries : Cell n → Finset Side
  lastPrice : Cell n × Side → ℤ

def Ledger.e {n : ℕ} (z : Ledger n) :=
  excess z.m z.rule z.phi z.firstPrice z.a z.b z.shifts

structure Satisfies {n : ℕ} (A : Set V) (z : Ledger n) : Prop where
  count : ∑ x, z.m x = 3 * ((A ∩ tile n).ncard : ℤ)
  phiRev : ∀ i, z.phi (z.reverse i) = -z.phi i
  priceRev : ∀ i, z.firstPrice (z.reverse i) = -z.firstPrice i
  localFloor : ∀ x, 0 ≤ z.e x
  highNeighbor : ∀ x, ¬ z.active x → z.e x < 5368204 →
    ∃ i, 5368204 ≤ z.e (z.reverse (x,i)).1
  noActivePayer : ∀ x, z.active x → z.beneficiaries x = ∅
  support : ∀ x, ¬ z.active x → ∀ i, z.lastPrice (x,i) = 0
  lastRev : ∀ i, z.lastPrice (z.reverse i) = -z.lastPrice i
  activeBalance : ∀ x, z.active x → 2889624 ≤
    balance z.reverse z.e x + received z.reverse (second z.reverse z.e z.beneficiaries) x
      + sent z.lastPrice x

theorem value_of_finite_ledgers
    (h : ∀ (n : ℕ) (A : Set V), Repeats n A → IsIdentifyingCode A →
      ∃ z : Ledger n, Satisfies A z) :
    sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} = 53 / 126 := by
  refine le_antisymm PeriodicBound.upper_bound ?_
  have ns : Set.Nonempty {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} :=
    ⟨_,_,PeriodicBound.periodic_identifying,rfl⟩
  apply le_csInf ns
  rintro _ ⟨C,hC,rfl⟩
  apply finite_lower_transfer _ _ hC
  intro n A ha hi
  obtain ⟨z,hz⟩ := h n A ha hi
  have hc : 0 < Fintype.card (Cell n) := by
    rw [show Fintype.card (Cell n) = 2*(n+3)^2 from Fintype.card_fin _]
    positivity
  have hd : (((A ∩ tile n).ncard : ℤ) : ℝ) = 2 * Fintype.card (Cell n) * rate n A := by
    rw [show Fintype.card (Cell n) = 2*(n+3)^2 from Fintype.card_fin _]
    unfold rate
    push_cast
    have hv : 0 < 2*(n:ℝ)+6 := by positivity
    field_simp
    ring
  have hm := first_mean z.m z.rule z.phi z.firstPrice z.a z.b z.reverse z.shifts
    ((A ∩ tile n).ncard : ℤ) (rate n A) hz.count hd hz.phiRev hz.priceRev
  have he := total_excess z.reverse z.e z.active z.beneficiaries z.lastPrice
    hz.localFloor hz.highNeighbor hz.noActivePayer hz.support hz.lastRev hz.activeBalance
  have hl := mean_to_fraction (Fintype.card (Cell n)) hc (∑ x, z.e x) (rate n A) he hm
  exact (le_div_iff₀ (by positivity : (0:ℝ) < (2*(n:ℝ)+6)^2)).mp hl

#print axioms value_of_finite_ledgers
end Arxiv.«2610.32192».Audit
