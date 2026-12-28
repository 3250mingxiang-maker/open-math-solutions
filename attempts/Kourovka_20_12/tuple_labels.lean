/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relative_extension

@[expose] public section

/-!
## Minimal bad inputs and closure under a single choice of partners
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}

/-- Two different ordered tuples with the same value. -/
def TupleMate (a b : Fin n → G) : Prop :=
  a ≠ b ∧ (List.ofFn a).prod = (List.ofFn b).prod

theorem BadTuple.partner (h : BadTuple A) (ha : ∀ i, a i ∈ A i) :
    ∃ b, (∀ i, b i ∈ A i) ∧ TupleMate a b := by
  by_contra no
  apply h.2
  refine ⟨_,a,⟨ha,rfl⟩,?_⟩
  rintro b ⟨hb,e⟩
  by_contra ne
  exact no ⟨b,hb,Ne.symm ne,e.symm⟩

theorem bad_of_partner (ne : ∀ i, (A i).Nonempty)
    (h : ∀ a, (∀ i, a i ∈ A i) → ∃ b, (∀ i, b i ∈ A i) ∧ TupleMate a b) :
    BadTuple A := by
  refine ⟨ne,?_⟩
  rintro ⟨d,a,⟨ha,rfl⟩,one⟩
  obtain ⟨b,hb,neq,e⟩ := h a ha
  exact neq (one b ⟨hb,e.symm⟩).symm

/-- Minimality only among the subfamilies of the given input. -/
structure MinimalTuple (A : Fin n → Finset G) : Prop where
  bad : BadTuple A
  filled : ∀ B : Fin n → Finset G, (∀ i, B i ⊆ A i) → BadTuple B → B = A

def tupleCost (A : Fin n → Finset G) : ℕ := ∑ i, #(A i)

omit [Group G] in
theorem tupleCost_rigid (sub : ∀ i, B i ⊆ A i) (le : tupleCost A ≤ tupleCost B) :
    B = A := by
  funext i
  apply eq_of_subset_of_card_le (sub i)
  by_contra! low
  exact le.not_gt (sum_lt_sum (fun j _ => card_le_card (sub j)) ⟨i,mem_univ _,low⟩)

theorem BadTuple.minimal (h : BadTuple A) :
    ∃ B : Fin n → Finset G, (∀ i, B i ⊆ A i) ∧ MinimalTuple B := by
  classical
  let p : ℕ → Prop := fun k => ∃ B, (∀ i, B i ⊆ A i) ∧ BadTuple B ∧ tupleCost B = k
  have ex : ∃ k, p k := ⟨_,A,fun _ => Subset.refl _,h,rfl⟩
  obtain ⟨B,sub,bad,e⟩ := Nat.find_spec ex
  refine ⟨B,sub,bad,?_⟩
  intro C inc b
  refine tupleCost_rigid inc (e.le.trans ?_)
  exact Nat.find_min' ex ⟨C,fun i => (inc i).trans (sub i),b,rfl⟩

theorem MinimalTuple.closed (h : MinimalTuple A) (sub : ∀ i, B i ⊆ A i)
    (ha : ∀ i, a i ∈ B i)
    (p : ∀ u, (∀ i, u i ∈ B i) → ∃ v, (∀ i, v i ∈ B i) ∧ TupleMate u v) :
    B = A :=
  h.filled B sub (bad_of_partner (fun i => ⟨a i,ha i⟩) p)

/-- An isolated rectangle, if nonempty, fills the entire input. -/
theorem MinimalTuple.rectangle (h : MinimalTuple A) (sub : ∀ i, B i ⊆ A i)
    (ha : ∀ i, a i ∈ B i) (r : ∀ u v, (∀ i, u i ∈ B i) → (∀ i, v i ∈ A i) →
      (List.ofFn u).prod = (List.ofFn v).prod → ∀ i, v i ∈ B i) : B = A := by
  apply h.closed sub ha
  intro u hu
  obtain ⟨v,hv,m⟩ := h.bad.partner (fun i => sub i (hu i))
  exact ⟨v,r u v hu hv m.2,m⟩

#print axioms BadTuple.partner
#print axioms bad_of_partner
#print axioms tupleCost_rigid
#print axioms BadTuple.minimal
#print axioms MinimalTuple.closed
#print axioms MinimalTuple.rectangle

end Kourovka.«20.12»

/-!
## A single mate per position suffices for every labeling obstruction
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}

variable {f : Fin n → G → D}

def readAt (f : Fin n → G → D) (a : Fin n → G) (i : Fin n) : D := f i (a i)

/-- The labeling needs to preserve just one partner at every position. -/
def KeepsMate (A : Fin n → Finset G) (f : Fin n → G → D) : Prop :=
  ∀ a, (∀ i, a i ∈ A i) → ∃ b, (∀ i, b i ∈ A i) ∧ TupleMate a b ∧
    (List.ofFn (readAt f a)).prod = (List.ofFn (readAt f b)).prod

def TupleFlat (A : Fin n → Finset G) (f : Fin n → G → D) : Prop :=
  ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, f i x = f i y

theorem BadTuple.keeps (h : BadTuple A)
    (e : ∀ a b, (∀ i, a i ∈ A i) → (∀ i, b i ∈ A i) →
      (List.ofFn a).prod = (List.ofFn b).prod →
      (List.ofFn (readAt f a)).prod = (List.ofFn (readAt f b)).prod) :
    KeepsMate A f := by
  intro a ha
  obtain ⟨b,hb,m⟩ := h.partner ha
  exact ⟨b,hb,m,e a b ha hb m.2⟩

theorem BadTuple.keeps_hom (h : BadTuple A) (l : G →* D) :
    KeepsMate A (fun _ x => l x) := by
  apply h.keeps
  intro a b _ _ e
  have v := congrArg l e
  rw [hom_tuple_prod,hom_tuple_prod] at v
  exact v

theorem MinimalTuple.flat_image [DecidableEq D] (h : MinimalTuple A)
    (q : KeepsMate A f) (u : OneTuple (fun i => (A i).image (f i))) : TupleFlat A f := by
  obtain ⟨d,b,⟨hb,eb⟩,one⟩ := u
  choose a ha eq using fun i => mem_image.mp (hb i)
  let B : Fin n → Finset G := fun i => (A i).filter fun g => f i g = b i
  have sub (i : Fin n) : B i ⊆ A i := filter_subset _ _
  have hit (i : Fin n) : a i ∈ B i := mem_filter.mpr ⟨ha i,eq i⟩
  have full : B = A := by
    apply h.closed sub hit
    intro v hv
    obtain ⟨w,hw,m,e⟩ := q v (fun i => sub i (hv i))
    have r : readAt f v = b := funext fun i => (mem_filter.mp (hv i)).2
    have s := one (readAt f w) ⟨fun i => mem_image_of_mem _ (hw i),by rw [← e,r,eb]⟩
    exact ⟨w,fun i => mem_filter.mpr ⟨hw i,congrFun s i⟩,m⟩
  have same (i) (g) (hg : g ∈ A i) : f i g = b i :=
    (mem_filter.mp (show g ∈ B i by rw [full];exact hg)).2
  exact fun i x hx y hy => (same i x hx).trans (same i y hy).symm

theorem MinimalTuple.flat (h : MinimalTuple A) (q : KeepsMate A f)
    (p : HasUniqueNProd n D) : TupleFlat A f := by
  classical
  exact h.flat_image q (p _ (fun i => (h.bad.1 i).image _))

theorem MinimalTuple.flat_hom (h : MinimalTuple A) (l : G →* D)
    (p : HasUniqueNProd n D) : TupleFlat A (fun _ x => l x) :=
  h.flat (h.bad.keeps_hom l) p

theorem MinimalTuple.nontrivial_image [DecidableEq D]
    (h : MinimalTuple A) (q : KeepsMate A f) (diff : ¬ TupleFlat A f) :
    BadTuple (fun i => (A i).image (f i)) :=
  ⟨fun i => (h.bad.1 i).image _,fun u => diff (h.flat_image q u)⟩

#print axioms BadTuple.keeps
#print axioms BadTuple.keeps_hom
#print axioms MinimalTuple.flat_image
#print axioms MinimalTuple.flat
#print axioms MinimalTuple.flat_hom
#print axioms MinimalTuple.nontrivial_image

end Kourovka.«20.12»

/-!
## When projected products have a single sequence of intermediate points
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}
variable {X : Type*} [MulAction D X] {x d : X} {f : Fin n → G → D}

/-- The point reached from the right, starting just after the first k letters. -/
def stateAt (f : Fin n → G → D) (x : X) (a : Fin n → G) (k : ℕ) : X :=
  post (readAt f a) k • x

omit [Group G] in
theorem state_start (f : Fin n → G → D) (x : X) (a : Fin n → G) :
    stateAt f x a 0 = (List.ofFn (readAt f a)).prod • x := by
  rw [stateAt,post_zero]

omit [Group G] in
theorem state_end (f : Fin n → G → D) (x : X) (a : Fin n → G) : stateAt f x a n = x := by
  rw [stateAt,post_end,one_smul]

omit [Group G] in
theorem state_step (f : Fin n → G → D) (x : X) (a : Fin n → G) (i : Fin n) :
    f i (a i) • stateAt f x a (i.val+1) = stateAt f x a i.val := by
  unfold stateAt
  change readAt f a i • _ = _
  rw [← mul_smul,post_here]

def PathMate (A : Fin n → Finset G) (f : Fin n → G → D) (x : X) : Prop :=
  ∀ a, (∀ i, a i ∈ A i) → ∃ b, (∀ i, b i ∈ A i) ∧ TupleMate a b ∧
    stateAt f x a 0 = stateAt f x b 0

theorem KeepsMate.paths (h : KeepsMate A f) (x : X) : PathMate A f x := by
  intro a ha
  obtain ⟨b,hb,m,e⟩ := h a ha
  exact ⟨b,hb,m,by rw [state_start,state_start,e]⟩

/-- The rectangle of individual transitions on a fixed path. -/
def samePath [DecidableEq X] (A : Fin n → Finset G) (f : Fin n → G → D) (x : X)
    (a : Fin n → G) (i : Fin n) : Finset G :=
  (A i).filter fun t => f i t • stateAt f x a (i.val+1) = stateAt f x a i.val

omit [Group G] in
theorem samePath_iff [DecidableEq X] :
    (∀ i, b i ∈ samePath A f x a i) ↔
      (∀ i, b i ∈ A i) ∧ ∀ k ≤ n, stateAt f x b k = stateAt f x a k := by
  constructor
  · intro hb
    refine ⟨fun i => (mem_filter.mp (hb i)).1,?_⟩
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => rw [state_end,state_end]
    | of_succ l lt ih =>
      let i : Fin n := ⟨l,lt⟩
      rw [← state_step f x b i,ih]
      exact (mem_filter.mp (hb i)).2
  rintro ⟨hb,e⟩ i
  refine mem_filter.mpr ⟨hb i,?_⟩
  rw [← e _ i.isLt,← e _ i.isLt.le,state_step]

/-- One output determines every state along all paths if it does so on
its own fiber. Actual partners need only respect the final point. -/
theorem MinimalTuple.rigid_path (h : MinimalTuple A) (m : PathMate A f x)
    (ha : ∀ i, a i ∈ A i)
    (rigid : ∀ v, (∀ i, v i ∈ A i) → stateAt f x v 0 = stateAt f x a 0 →
      ∀ k ≤ n, stateAt f x v k = stateAt f x a k) :
    ∀ b, (∀ i, b i ∈ A i) → ∀ k ≤ n, stateAt f x b k = stateAt f x a k := by
  classical
  have sub (i) : samePath A f x a i ⊆ A i := filter_subset _ _
  have hit : ∀ i, a i ∈ samePath A f x a i :=
    samePath_iff.mpr ⟨ha,fun _ _ => rfl⟩
  have full : samePath A f x a = A := by
    apply h.closed sub hit
    intro u hu
    obtain ⟨su,eu⟩ := samePath_iff.mp hu
    obtain ⟨v,hv,r,e⟩ := m u su
    exact ⟨v,samePath_iff.mpr ⟨hv,rigid v hv (e.symm.trans (eu _ (Nat.zero_le _)))⟩,r⟩
  intro b hb
  exact (samePath_iff.mp (show ∀ i, b i ∈ samePath A f x a i by rw [full];exact hb)).2

theorem MinimalTuple.fork (h : MinimalTuple A) (m : PathMate A f x)
    (ha : ∀ i, a i ∈ A i)
    (hb : ∀ i, b i ∈ A i) (diff : stateAt f x b 0 ≠ stateAt f x a 0) :
    ∃ v, (∀ i, v i ∈ A i) ∧ stateAt f x v 0 = stateAt f x a 0 ∧
      ∃ k, 0 < k ∧ k < n ∧ stateAt f x v k ≠ stateAt f x a k := by
  by_contra! no
  apply diff
  refine h.rigid_path m ha ?_ b hb _ (Nat.zero_le _)
  intro v hv e k hk
  by_cases z : k = 0
  · rwa [z]
  by_cases l : k = n
  · rw [l,state_end,state_end]
  exact no v hv e k (Nat.pos_of_ne_zero z) (lt_of_le_of_ne hk l)

#print axioms state_start
#print axioms state_end
#print axioms state_step
#print axioms KeepsMate.paths
#print axioms samePath_iff
#print axioms MinimalTuple.rigid_path
#print axioms MinimalTuple.fork

end Kourovka.«20.12»

/-!
## Collapse or two different paths at every projected product
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}
variable {X : Type*} [MulAction D X] {x d : X} {f : Fin n → G → D}

variable [DecidableEq D] [DecidableEq X]

def readSets (A : Fin n → Finset G) (f : Fin n → G → D) (i : Fin n) :=
  (A i).image (f i)

omit [Group G] [Group D] [DecidableEq X] in
theorem readAt_mem (f : Fin n → G → D) (ha : ∀ i, a i ∈ A i) (i : Fin n) :
    readAt f a i ∈ readSets A f i := mem_image_of_mem _ (ha i)

omit [Group G] in
theorem mem_read_orbit : d ∈ tupleOrbit (readSets A f) x ↔
    ∃ a, (∀ i, a i ∈ A i) ∧ stateAt f x a 0 = d := by
  rw [mem_tupleOrbit]
  constructor
  · rintro ⟨c,hc,rfl⟩
    choose u hu e using fun i => mem_image.mp (hc i)
    have eq : readAt f u = c := funext e
    exact ⟨u,hu,by rw [state_start,eq]⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨readAt f a,readAt_mem f ha,(state_start f x a).symm⟩

theorem MinimalTuple.extreme_collapse (h : MinimalTuple A) (m : PathMate A f x)
    (ext : ExtremeAt D (tupleOrbit (readSets A f) x) d)
    (ha : ∀ i, a i ∈ A i) (ea : stateAt f x a 0 = d) :
    ∀ b, (∀ i, b i ∈ A i) → ∀ k ≤ n, stateAt f x b k = stateAt f x a k := by
  apply h.rigid_path m ha
  intro v hv e k hk
  have ev := e.trans ea
  rw [state_start] at ea ev
  exact ext.suffix (readAt_mem f hv) (readAt_mem f ha) ev ea hk

omit [DecidableEq D] [DecidableEq X] in
theorem MinimalTuple.action_collapse (h : MinimalTuple A) (m : PathMate A f x)
    (order : DiffuseAction D X) (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∈ A i)
    (hk : k ≤ n) : stateAt f x b k = stateAt f x a k := by
  classical
  obtain ⟨d,r,e⟩ := order (tupleOrbit (readSets A f) x)
    ⟨_,mem_read_orbit.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨u,hu,eu⟩ := mem_read_orbit.mp r
  have c := h.extreme_collapse m e hu eu
  exact (c b hb k hk).trans (c a ha k hk).symm

omit [DecidableEq D] [DecidableEq X] in
theorem MinimalTuple.all_fixed (h : MinimalTuple A) (m : PathMate A f x)
    (order : DiffuseAction D X) (one : ∀ i, 1 ∈ A i) (zero : ∀ i, f i 1 = 1) :
    ∀ i, ∀ g ∈ A i, f i g • x = x := by
  classical
  let a : Fin n → G := fun _ => 1
  have z (j : ℕ) (hj : j ≤ n) : stateAt f x a j = x := by
    induction hj using Nat.decreasingInduction with
    | self => rw [state_end]
    | of_succ l lt ih =>
      let i : Fin n := ⟨l,lt⟩
      rw [← state_step f x a i,ih,show a i = 1 from rfl,zero,one_smul]
  intro i g hg
  let b (j : Fin n) := if j = i then g else (1:G)
  have mb (j) : b j ∈ A j := by
    by_cases e : j = i
    · simpa [b,e] using hg
    simpa [b,e] using one j
  have both (k : ℕ) (hk : k ≤ n) : stateAt f x b k = x :=
    (h.action_collapse m order (a := a) one mb hk).trans (z k hk)
  have eq := state_step f x b i
  rw [both _ i.isLt,both _ i.isLt.le,show b i = g by simp [b]] at eq
  exact eq

#print axioms readAt_mem
#print axioms mem_read_orbit
#print axioms MinimalTuple.extreme_collapse
#print axioms MinimalTuple.action_collapse
#print axioms MinimalTuple.all_fixed

end Kourovka.«20.12»
