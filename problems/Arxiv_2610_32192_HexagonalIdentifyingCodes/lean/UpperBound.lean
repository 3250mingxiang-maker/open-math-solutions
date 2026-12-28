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

