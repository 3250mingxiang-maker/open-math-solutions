/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relative_turns
public import square_pads
public import pad_checks
public import relative_powers

@[expose] public section

/-!
## Finite strips for commuting powers

For a finite set V, the copies a^i V can be made disjoint by
replacing an element of infinite order by a sufficiently large power.
The strip keeps the exit estimates for old right multipliers.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D : Type*} [Group D] [DecidableEq D]
variable {x a s : D} {V : Finset D} {M : Subgroup D} {n k : ℕ}

def SparsePowers (a : D) (V : Finset D) : Prop :=
  ∀ i j : ℕ, ∀ v ∈ V, ∀ w ∈ V, a^i * v = a^j * w → i = j ∧ v = w

theorem sparse_of_outside (h : ∀ i : ℕ, 0 < i → a^i ∉ V*V⁻¹) : SparsePowers a V := by
  have ordered (i j : ℕ) (lt : i < j) (v : D) (hv : v ∈ V) (w : D) (hw : w ∈ V) :
      a^i*v ≠ a^j*w := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt lt)
    intro e
    rw [pow_add,mul_assoc] at e
    have f := mul_left_cancel e
    exact h m (by omega) (mem_mul.mpr ⟨v,hv,w⁻¹,inv_mem_inv hw,by rw [f,mul_inv_cancel_right]⟩)
  intro i j v hv w hw eq
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact False.elim (ordered _ _ lt _ hv _ hw eq)
  · exact ⟨rfl,mul_left_cancel eq⟩
  · exact False.elim (ordered _ _ lt _ hw _ hv eq.symm)

theorem sparse_power (inj : Function.Injective (fun i : ℕ => x^i))
    (power : ∃ i : ℕ, 0 < i ∧ x^i ∈ M) (V : Finset D) :
    ∃ q : ℕ, 0 < q ∧ x^q ∈ M ∧ SparsePowers (x^q) V := by
  have h (g : D) : ∃ n : ℕ, ∀ i ≥ n, x^i ≠ g := by
    by_cases e : ∃ i : ℕ, x^i = g
    · obtain ⟨i,rfl⟩ := e
      exact ⟨i+1,fun j hj eq => (show j ≠ i by omega) (inj eq)⟩
    · exact ⟨0,fun j _ eq => e ⟨j,eq⟩⟩
  choose b hb using h
  obtain ⟨i,hi,ip⟩ := power
  let r := (V*V⁻¹).sup b + 1
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨i*r,Nat.mul_pos hi hr,by rw [pow_mul];exact M.pow_mem ip r,?_⟩
  apply sparse_of_outside
  intro j hj
  rw [← pow_mul]
  intro mem
  refine hb _ (i*r*j) ?_ rfl
  exact le_trans (le_sup (f := b) mem) (le_trans (Nat.le_succ _)
    (le_trans (Nat.le_mul_of_pos_left r hi) (Nat.le_mul_of_pos_right _ hj)))

def strip (a : D) (n : ℕ) (V : Finset D) : Finset D :=
  ((range n) ×ˢ V).image (fun p => a^p.1*p.2)

theorem mem_strip {g : D} : g ∈ strip a n V ↔
    ∃ i : ℕ, i < n ∧ ∃ v ∈ V, a^i*v = g := by
  simp [strip]
  grind

theorem strip_size (sp : SparsePowers a V) (n : ℕ) :
    #(strip a n V) = n * #V := by
  unfold strip
  rw [card_image_of_injOn,card_product,card_range]
  intro p hp q hq e
  have h := sp _ _ _ (mem_product.mp hp).2 _ (mem_product.mp hq).2 e
  exact Prod.ext h.1 h.2

theorem strip_le (a : D) (n : ℕ) (V : Finset D) :
    #(strip a n V) ≤ n * #V := by
  refine card_image_le.trans ?_
  rw [card_product,card_range]

theorem strip_subgroup (ha : a ∈ M) (sub : ∀ v ∈ V, v ∈ M) (n : ℕ) :
    ∀ g ∈ strip a n V, g ∈ M := by
  intro g hg
  obtain ⟨i,_,v,hv,rfl⟩ := mem_strip.mp hg
  exact M.mul_mem (M.pow_mem ha i) (sub _ hv)

def exitCount (V : Finset D) (s : D) : ℕ := #(V.image (·*s) \ V)

theorem strip_exits (a : D) (n : ℕ) (V : Finset D) (s : D) :
    exitCount (strip a n V) s ≤ n * exitCount V s := by
  apply le_trans _ (strip_le a n (V.image (·*s) \ V))
  apply card_le_card
  intro g hg
  obtain ⟨h,out⟩ := mem_sdiff.mp hg
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  obtain ⟨i,hi,v,hv,rfl⟩ := mem_strip.mp hw
  refine mem_strip.mpr ⟨i,hi,v*s,mem_sdiff.mpr ⟨mem_image_of_mem _ hv,?_⟩,(mul_assoc _ _ _).symm⟩
  exact fun e => out (mem_strip.mpr ⟨i,hi,_,e,(mul_assoc _ _ _).symm⟩)

theorem strip_almost (sp : SparsePowers a V) (hn : 0 < n)
    (gt : k * exitCount V s < #V) : k * exitCount (strip a n V) s < #(strip a n V) := by
  rw [strip_size sp]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left k (strip_exits _ _ _ _)) ?_
  rw [mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left gt hn

#print axioms sparse_of_outside
#print axioms sparse_power
#print axioms mem_strip
#print axioms strip_size
#print axioms strip_le
#print axioms strip_subgroup
#print axioms strip_exits
#print axioms strip_almost

end Kourovka.«20.12»

/-!
## One more direction on a finite strip

When a right step moves every initial point only a bounded distance
along its progression, all sufficiently central points remain inside.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D : Type*} [Group D] [DecidableEq D]
variable {x a s : D} {V : Finset D} {n k j : ℕ}

def Drift (a s v : D) (j : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ j ∧ (v*s = a^r*v ∨ v*s = (a^r)⁻¹*v)

theorem Drift.room {v : D} (h : Drift a s v j) (hv : v ∈ V)
    {i : ℕ} (hi : i < n) : a^(i+j)*v*s ∈ strip a (n+2*j) V := by
  obtain ⟨r,hr,e⟩ := h
  rw [mul_assoc]
  rcases e with h|h
  · rw [h,← mul_assoc,← pow_add]
    exact mem_strip.mpr ⟨_,by omega,_,hv,rfl⟩
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [h,show i+(r+m) = (i+m)+r by omega,pow_add]
    exact mem_strip.mpr ⟨i+m,by omega,_,hv,by group⟩

theorem strip_common (sp : SparsePowers a V) (dr : ∀ v ∈ V, Drift a s v j)
    (n : ℕ) :
    n * #V ≤ #((strip a (n+2*j) V).image (·*s) ∩ strip a (n+2*j) V) := by
  conv_lhs => rw [← card_range n,← card_product]
  apply card_le_card_of_injOn (fun p => a^(p.1+j)*p.2*s)
  · intro p hp
    obtain ⟨pi,pv⟩ := mem_product.mp hp
    rw [mem_range] at pi
    exact mem_inter.mpr ⟨mem_image_of_mem _
      (mem_strip.mpr ⟨p.1+j,by omega,p.2,pv,rfl⟩),(dr _ pv).room pv pi⟩
  · intro p hp q hq e
    have h := sp (p.1+j) (q.1+j) _ (mem_product.mp hp).2 _ (mem_product.mp hq).2
      (mul_right_cancel e)
    exact Prod.ext (Nat.add_right_cancel h.1) h.2

theorem strip_new (sp : SparsePowers a V) (dr : ∀ v ∈ V, Drift a s v j) (n : ℕ) :
    exitCount (strip a (n+2*j) V) s ≤ 2*j * #V := by
  have h := strip_common sp dr n
  have l := card_image_le (s := strip a (n+2*j) V) (f := (·*s))
  rw [strip_size sp,Nat.add_mul] at l
  unfold exitCount
  rw [card_sdiff,inter_comm]
  omega

theorem strip_new_almost (sp : SparsePowers a V) (hv : V.Nonempty)
    (dr : ∀ v ∈ V, Drift a s v j) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ k * exitCount (strip a N V) s < #(strip a N V) := by
  let n := k*(2*j)+1
  refine ⟨n+2*j,by dsimp [n];omega,?_⟩
  rw [strip_size sp]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left k (strip_new sp dr n))
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by dsimp [n];omega) (card_pos.mpr hv)

#print axioms Drift.room
#print axioms strip_common
#print axioms strip_new
#print axioms strip_new_almost

end Kourovka.«20.12»

/-!
## Adjoining a direction with bounded displacement
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D : Type*} [Group D] [DecidableEq D]
variable {x a s v : D} {V : Finset D} {j b : ℕ}

omit [DecidableEq D] in
theorem Drift.weaken (d : Drift a s v j) (le : j ≤ b) : Drift a s v b := by
  obtain ⟨r,hr,e⟩ := d
  exact ⟨_,le_trans hr le,e⟩

omit [DecidableEq D] in
theorem Drift.pow (d : Drift a s v j) (q : ℕ) : Drift a (s^q) v (j*q) := by
  obtain ⟨r,hr,e⟩ := d
  refine ⟨r*q,Nat.mul_le_mul_right _ hr,?_⟩
  rcases e with h|h
  · have e' : v*s*v⁻¹ = a^r := by rw [h,mul_inv_cancel_right]
    left
    rw [pow_mul,← e',conj_pow]
    group
  · have e' : v*s*v⁻¹ = (a^r)⁻¹ := by rw [h,mul_inv_cancel_right]
    right
    rw [pow_mul,← inv_pow,← e',conj_pow]
    group

omit [DecidableEq D] in
theorem Drift.scale (d : Drift a s v j) (q : ℕ) : Drift (a^q) (s^q) v j := by
  obtain ⟨r,hr,e⟩ := d
  refine ⟨r,hr,?_⟩
  rcases e with h|h
  · have e' : v*s*v⁻¹ = a^r := by rw [h,mul_inv_cancel_right]
    left
    rw [← pow_mul,Nat.mul_comm,pow_mul,← e',conj_pow]
    group
  · have e' : v*s*v⁻¹ = (a^r)⁻¹ := by rw [h,mul_inv_cancel_right]
    right
    rw [← pow_mul,Nat.mul_comm,pow_mul,← inv_pow,← e',conj_pow]
    group

def ShiftsCyclic (x v : D) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ j, Drift x (x^n) v j

theorem common_drift (all : ∀ v ∈ V, ShiftsCyclic x v) :
    ∃ n : ℕ, 0 < n ∧ ∃ j, ∀ v ∈ V, Drift x (x^n) v j := by
  induction V using Finset.induction_on with
  | empty => exact ⟨1,by decide,0,by simp⟩
  | @insert v V _ ih =>
    obtain ⟨m,hm,b,h⟩ := all _ (mem_insert_self _ _)
    obtain ⟨n,hn,c,e⟩ := ih (fun v hv => all v (mem_insert_of_mem hv))
    refine ⟨m*n,Nat.mul_pos hm hn,max (b*n) (c*m),?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hv
    · rw [pow_mul]
      exact (h.pow n).weaken (le_max_left _ _)
    rw [Nat.mul_comm m,pow_mul]
    exact ((e _ hv).pow m).weaken (le_max_right _ _)

#print axioms Drift.weaken
#print axioms Drift.pow
#print axioms Drift.scale
#print axioms common_drift

def PowerIn (M : Subgroup D) (x : D) : Prop :=
  ∃ n : ℕ, 0 < n ∧ x^n ∈ M

omit [DecidableEq D] in
theorem PowerIn.inf {M N : Subgroup D} (h : PowerIn M x) (p : PowerIn N x) :
    PowerIn (M ⊓ N) x := by
  obtain ⟨m,hm,e⟩ := h
  obtain ⟨n,hn,f⟩ := p
  refine ⟨m*n,Nat.mul_pos hm hn,?_,?_⟩
  · rw [pow_mul]
    exact M.pow_mem e _
  rw [Nat.mul_comm,pow_mul]
  exact N.pow_mem f _

def NearlyFixed (V : Finset D) (k : ℕ) (s : D) : Prop :=
  ∃ n : ℕ, 0 < n ∧ k * exitCount V (s^n) < #V

def AllowsPowers (S : Finset D) : Prop :=
  ∀ (k : ℕ) (M : Subgroup D), (∀ s ∈ S, PowerIn M s) →
    ∃ V : Finset D, V.Nonempty ∧ (∀ v ∈ V, v ∈ M) ∧ ∀ s ∈ S, NearlyFixed V k s

theorem allows_empty : AllowsPowers (∅ : Finset D) :=
  fun _ M _ => ⟨{1},singleton_nonempty _,by simp,by simp⟩

omit [DecidableEq D] in
theorem finite_period (inj : ¬Function.Injective (fun i : ℕ => x^i)) :
    ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  have aux (i j : ℕ) (lt : i < j) (eq : x^i = x^j) : ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt lt)
    rw [pow_add] at eq
    exact ⟨n,by omega,mul_left_cancel (eq.symm.trans (mul_one _).symm)⟩
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨i,j,e,h⟩ := inj
  rcases lt_or_gt_of_ne h with lt|lt
  · exact aux i j lt e
  · exact aux j i lt e.symm

theorem AllowsPowers.adjoin {S : Finset D} {M : Subgroup D} (h : AllowsPowers S)
    (cyc : ∀ v ∈ M, ShiftsCyclic x v) (inM : ∀ s ∈ S, PowerIn M s) :
    AllowsPowers (insert x S) := by
  intro k H all
  obtain ⟨V,hv,sub,old⟩ := h k (H ⊓ M)
    (fun s hs => (all _ (mem_insert_of_mem hs)).inf (inM _ hs))
  have sub' : ∀ w ∈ V, w ∈ H := fun _ hw => (sub _ hw).1
  by_cases inj : Function.Injective (fun i : ℕ => x^i)
  · obtain ⟨q,hq,xq,sp⟩ := sparse_power inj (all x (mem_insert_self _ _)) V
    obtain ⟨n,hn,j,e⟩ := common_drift (fun v hv => cyc v (sub v hv).2)
    obtain ⟨l,hl,t⟩ := strip_new_almost sp hv (fun v hw => (e v hw).scale q) k
    have pos : (strip (x^q) l V).Nonempty :=
      card_pos.mp (by rw [strip_size sp];exact Nat.mul_pos hl (card_pos.mpr hv))
    refine ⟨strip (x^q) l V,pos,strip_subgroup xq sub' l,?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|ss
    · exact ⟨n*q,Nat.mul_pos hn hq,by rw [pow_mul];exact t⟩
    obtain ⟨d,hd,g⟩ := old s ss
    exact ⟨d,hd,strip_almost sp hl g⟩
  · obtain ⟨n,hn,eq⟩ := finite_period inj
    refine ⟨V,hv,sub',?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|ss
    · exact ⟨n,hn,by simpa [exitCount,eq] using (card_pos.mpr hv)⟩
    · exact old s ss

#print axioms PowerIn.inf
#print axioms allows_empty
#print axioms finite_period
#print axioms AllowsPowers.adjoin

end Kourovka.«20.12»

/-!
## Power choices in quotient actions

The axes can be raised to different powers. A common finite almost
invariant set for such choices contradicts isolation, also after
projection through an amenable kernel.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {S : Finset G} {V : Finset D} {π : G →* D}

omit [Group G] [DecidableEq G] in
theorem exit_union (S : Finset G) (V : Finset D) (f : G → D) :
    #(V * insert 1 (S.image f)) ≤ #V + ∑ s ∈ S, exitCount V (f s) := by
  let E (s : G) := V.image (·*f s) \ V
  have sub : V * insert 1 (S.image f) ⊆ V ∪ S.biUnion E := by
    intro g hg
    by_cases m : g ∈ V
    · exact mem_union_left _ m
    obtain ⟨v,hv,a,ha,rfl⟩ := mem_mul.mp hg
    rcases mem_insert.mp ha with rfl|h
    · rw [mul_one] at m
      exact False.elim (m hv)
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨s,hs,mem_sdiff.mpr
      ⟨mem_image_of_mem _ hv,m⟩⟩)
  exact le_trans (card_le_card sub) (le_trans (card_union_le _ _)
    (Nat.add_le_add_left card_biUnion_le _))

omit [Group G] [DecidableEq G] in
theorem small_union (f : G → D) (hs : S.Nonempty) (hv : V.Nonempty)
    (small : ∀ s ∈ S, (#S * #S) * exitCount V (f s) < #V) :
    #S * #(V * insert 1 (S.image f)) < (#S+1)*#V := by
  have pos := card_pos.mpr hs
  have posV := card_pos.mpr hv
  have l : #S * (#S * ∑ s ∈ S, exitCount V (f s)) ≤ #S * (#V-1) := by
    rw [← mul_assoc,Finset.mul_sum]
    refine le_trans (sum_le_sum (g := fun _ => #V - 1) ?_) ?_
    · intro s ms
      have h := small s ms
      omega
    · simp
  have h := Nat.le_of_mul_le_mul_left l pos
  have t := Nat.mul_le_mul_left #S (exit_union S V f)
  rw [Nat.mul_add] at t
  rw [Nat.add_mul,one_mul]
  omega

#print axioms exit_union
#print axioms small_union

theorem Isolates.powers (iso : Isolates S) (n : G → ℕ) (pos : ∀ s ∈ S, 0 < n s) :
    Isolates (S.image (fun s => s^(n s))) := by
  intro X hx
  obtain ⟨x,hx,s,hs,e⟩ := iso X hx
  refine ⟨x,hx,_,mem_image_of_mem _ hs,?_⟩
  intro j hj
  have h : x*s^((n s : ℤ)*j) ∈ X := by
    rw [zpow_mul,zpow_natCast]
    exact hj
  have ne : (n s : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (pos s hs))
  exact (mul_eq_zero.mp (e _ h)).resolve_left ne

theorem Isolates.powers_growth (iso : Isolates S)
    (h2 : HasUniqueNProd 2 G) (one : (1:G) ∉ S)
    (n : G → ℕ) (pos : ∀ s ∈ S, 0 < n s) :
    ∀ T : Finset G, T.Nonempty →
      (#S + 1)*#T ≤ #S * #(T * insert 1 (S.image (fun s => s^(n s)))) := by
  let F := S.image (fun s => s^(n s))
  have le : #F ≤ #S := card_image_le
  have no : (1:G) ∉ F := by
    intro h
    obtain ⟨s,hs,e⟩ := mem_image.mp h
    exact positive_power_ne h2 (fun eq => one (eq ▸ hs)) (pos s hs) e
  intro T ht
  have lo := (iso.powers n pos).strong h2 no ht
  have b : #T ≤ #(T * insert 1 F) := card_le_card (fun t h =>
    mem_mul.mpr ⟨t,h,1,mem_insert_self _ _,mul_one _⟩)
  have inc := Nat.mul_le_mul_left (#S-#F) b
  rw [Nat.sub_mul,Nat.sub_mul] at inc
  have d := Nat.mul_le_mul_right #T le
  have e := Nat.mul_le_mul_right #(T * insert 1 F) le
  change (#F+1)*#T ≤ #F * #(T * insert 1 F) at lo
  change (#S+1)*#T ≤ #S * #(T * insert 1 F)
  rw [Nat.add_mul,Nat.one_mul] at lo ⊢
  omega

#print axioms Isolates.powers
#print axioms Isolates.powers_growth

theorem lift_image (π : G →* D) (sub : ∀ v ∈ V, v ∈ π.range) :
    ∃ W : Finset G, W.image π = V := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert v V _ ih =>
    obtain ⟨W,e⟩ := ih (fun _ hv => sub _ (mem_insert_of_mem hv))
    obtain ⟨x,hx⟩ := sub _ (mem_insert_self _ _)
    exact ⟨insert x W,by rw [image_insert,hx,e]⟩

theorem image_steps (π : G →* D) (f : G → G) (W S : Finset G) :
    (W * insert 1 (S.image f)).image π =
      W.image π * insert 1 (S.image (fun s => π (f s))) := by
  ext d
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,s,hs,rfl⟩ := mem_mul.mp ht
    refine mem_mul.mpr ⟨_,mem_image_of_mem _ hv,π s,?_,(map_mul π _ _).symm⟩
    rcases mem_insert.mp hs with rfl|m
    · simp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp m
    exact mem_insert_of_mem (mem_image_of_mem _ hu)
  · intro h
    obtain ⟨u,hu,s,hs,rfl⟩ := mem_mul.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rcases mem_insert.mp hs with rfl|m
    · rw [mul_one]
      exact mem_image_of_mem _ (mem_mul.mpr ⟨_,hv,1,mem_insert_self _ _,mul_one _⟩)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp m
    rw [← map_mul]
    exact mem_image_of_mem _ (mul_mem_mul hv (mem_insert_of_mem (mem_image_of_mem _ ht)))

theorem Isolates.no_almost (iso : Isolates S)
    (h2 : HasUniqueNProd 2 G) (one : (1:G) ∉ S)
    (amen : LeftFoelner π.ker) : ¬ AllowsPowers (S.image π) := by
  classical
  intro al
  have hs : S.Nonempty := by
    obtain ⟨_,_,s,h,_⟩ := iso {1} (singleton_nonempty _)
    exact ⟨s,h⟩
  obtain ⟨V,hv,sub,old⟩ := al (#S*#S) π.range (by
    intro s h
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    exact ⟨1,by decide,by rw [pow_one];exact ⟨g,rfl⟩⟩)
  obtain ⟨W,rfl⟩ := lift_image π sub
  have e (s : G) (h : s ∈ S) : ∃ n : ℕ, 0 < n ∧
      (#S*#S) * exitCount (W.image π) (π (s^n)) < #(W.image π) := by
    simpa only [NearlyFixed,map_pow] using old (π s) (mem_image_of_mem _ h)
  choose! n hn h using e
  have large := (hom_fibers π).project amen (iso.powers_growth h2 one n hn) W
  rw [image_steps] at large
  exact (small_union _ hs hv h).not_ge large

#print axioms lift_image
#print axioms image_steps
#print axioms Isolates.no_almost

end Kourovka.«20.12»

/-!
## A closed walk of infinite orbits
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {S : Finset G} {F : Finset D} {M : D → Subgroup D} {π : G →* D}

def ClosedWalk (M : D → Subgroup D) (F : Finset D) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ #F ∧ ∃ v : ℕ → D, v n = v 0 ∧
    ∀ i < n, v i ∈ F ∧ ¬ PowerIn (M (v i)) (v (i+1))

theorem find_core (h : ¬ AllowsPowers F)
    (cyc : ∀ x ∈ F, ∀ v ∈ M x, ShiftsCyclic x v) :
    ∃ U ⊆ F, U.Nonempty ∧ ∀ x ∈ U, ∃ y ∈ U, ¬ PowerIn (M x) y := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have ne : F.Nonempty := by
      rcases F.eq_empty_or_nonempty with rfl|e
      · exact False.elim (h allows_empty)
      exact e
    by_cases escape : ∀ x ∈ F, ∃ y ∈ F, ¬ PowerIn (M x) y
    · exact ⟨F,Subset.refl _,ne,escape⟩
    push Not at escape
    obtain ⟨x,hx,all⟩ := escape
    have sub := erase_subset x F
    have bad : ¬ AllowsPowers (F.erase x) := by
      intro allow
      have f := allow.adjoin (cyc _ hx) (fun s hs => all _ (sub hs))
      rw [insert_erase hx] at f
      exact h f
    obtain ⟨U,su,e⟩ := ih (F.erase x) (erase_ssubset hx) bad
      (fun x hh => cyc x (sub hh))
    exact ⟨U,su.trans sub,e⟩

omit [Group D] in
theorem finite_return (w : ℕ → D) (inside : ∀ n, w n ∈ F) :
    ∃ i j : ℕ, i < j ∧ j ≤ #F ∧ w i = w j := by
  by_contra! h
  have inj : Set.InjOn w (range (#F+1) : Finset ℕ) := by
    intro i hi j hj e
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    rcases lt_trichotomy i j with lt|eq|lt
    · exact False.elim (h _ _ lt (by omega) e)
    · exact eq
    · exact False.elim (h _ _ lt (by omega) e.symm)
  have c : #((range (#F+1)).image w) ≤ #F :=
    card_le_card (image_subset_iff.mpr fun i _ => inside i)
  rw [card_image_of_injOn inj,card_range] at c
  omega

theorem force_walk (h : ¬ AllowsPowers F)
    (loop : ∀ x ∈ F, x ∈ M x)
    (cyc : ∀ x ∈ F, ∀ v ∈ M x, ShiftsCyclic x v) : ClosedWalk M F := by
  classical
  obtain ⟨U,sub,⟨x,hx⟩,succ⟩ := find_core h cyc
  choose! step stay esc using succ
  let w : ℕ → D := fun i => step^[i] x
  have nxt (i : ℕ) : w (i+1) = step (w i) := Function.iterate_succ_apply' step i x
  have path (i : ℕ) : w i ∈ U := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [nxt];exact stay _ ih
  obtain ⟨i,j,ij,b,eq⟩ := finite_return w (fun i => sub (path i))
  have len : 2 ≤ j-i := by
    by_contra! short
    have ee := esc _ (path i)
    rw [show j = i+1 by omega,nxt] at eq
    exact ee ⟨1,by decide,by rw [pow_one,← eq];exact loop _ (sub (path i))⟩
  refine ⟨j-i,len,by omega,(fun a => w (i+a)),?_,?_⟩
  · simp only [Nat.add_zero,show i+(j-i) = j by omega]
    exact eq.symm
  intro l _
  refine ⟨sub (path _),?_⟩
  change ¬ PowerIn (M (w (i+l))) (w (i+(l+1)))
  rw [← Nat.add_assoc,nxt]
  exact esc _ (path _)

theorem Isolates.walk (iso : Isolates S)
    (h2 : HasUniqueNProd 2 G) (one : (1:G) ∉ S)
    (amen : LeftFoelner π.ker)
    (loop : ∀ x ∈ S.image π, x ∈ M x)
    (cyc : ∀ x ∈ S.image π, ∀ v ∈ M x, ShiftsCyclic x v) :
    ClosedWalk M (S.image π) :=
  force_walk (iso.no_almost h2 one amen) loop cyc

#print axioms find_core
#print axioms finite_return
#print axioms force_walk
#print axioms Isolates.walk

end Kourovka.«20.12»

/-!
## The relative translation with an arbitrary third site

The two active ends share a letter. A possible extra double is
either an intermediate site of a progression, or a few translated
copies reduce all candidates to three successive sites.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {p q i j k t : G} {H : Subgroup G} {z : Alphabet}

theorem Marking.frame (d : Marking A B C p q) (cb : #B = 3) :
    ∃ i j k t, B = {i,j,k} ∧ LettersAt A B p i j ∧
      LettersAt A B q i t ∧ (t = j ∨ t = k) := by
  obtain ⟨y,op⟩ := omitted_of_double cb d.left
  obtain ⟨x,oq⟩ := omitted_of_double cb d.right
  by_cases same : x = y
  · subst x
    obtain ⟨i,hi,j,hj,ij,iy,jy,_⟩ := other_two cb op.1
    exact ⟨i,j,y,j,name_three cb hi hj op.1 ij iy jy,
      op.names hi hj ij iy jy,oq.names hi hj ij iy jy,Or.inl rfl⟩
  · obtain ⟨o,ho,ox,oy⟩ := third_letter cb oq.1 op.1 same
    exact ⟨o,x,y,y,name_three cb ho oq.1 op.1 ox oy same,
      op.names ho oq.1 ox oy same,oq.names ho op.1 oy ox (Ne.symm same),Or.inr rfl⟩

theorem square_grid (d : Marking A B C 1 p)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (f : Alphabet →* G) (hx : f wx ≠ 1) (hz : f z ≠ 1)
    (ea : (alphabetA z wu).image f = A) (eb : alphabetB.image f = B)
    (eu : f wu = p) (ez : z ∈ alphabetB) (sub : ∀ w, f w ∈ H)
    (table : ∀ s t, s ∈ halfGrid wx → t ∈ halfGrid z → s ≠ 1 → t ≠ 1 →
      SquarePlan z (s*t⁻¹) s) :
    LocalTurns H (p^2) := by
  have hb : (1:G) ∈ B := by rw [← eb];simp [alphabetB]
  have h1 : Uses A B 1 1 := ⟨hb,1,by rw [← ea];simp [alphabetA],mul_one _⟩
  have h2' : Uses A B p 1 := ⟨hb,p,by rw [← ea];simp [alphabetA,eu],mul_one _⟩
  have mp := d.first.multiple bad
  have mq := d.second.multiple bad
  by_cases extra : ∃ r, Multiple A B r ∧ r ≠ 1 ∧ r ≠ p
  · obtain ⟨r,mr,r1,rp⟩ := extra
    obtain ⟨size,live⟩ := d.cell_count h2 bad ca cb hc mr r1 rp
    obtain ⟨h,g⟩ := marked_rows d f hx hz ea eb eu ez
    obtain ⟨s,hs,sn,e⟩ := half_intersection f eb h (d.symm.crosses h2 bad ca cb hc mr rp) r1
    obtain ⟨t,ht,tn,a⟩ := half_intersection f eb g (d.crosses h2 bad ca cb hc mr r1) rp
    rw [one_mul] at e
    have hu : f (s*t⁻¹) = p := by rw [map_mul,map_inv,e,← a,mul_inv_cancel_right]
    have er : (alphabetA z (s*t⁻¹)).image f = A := by
      rw [← ea]
      simp [alphabetA,hu,eu]
    have mem : r ∈ A*B := by
      obtain ⟨b,hb,c,hc,_,_,_,_,_,eq,_⟩ := mr
      exact mem_mul.mpr ⟨_,hb,_,hc,eq⟩
    rw [← hu]
    refine (table _ _ hs ht sn tn).apply f h2 bad ca hc er eb size ?_ sub mp ?_ ?_ h1 ?_ ?_
    · rwa [hu,e]
    · rwa [hu]
    · rw [hu];exact d.ne.symm
    · rwa [hu]
    · rwa [e]
  · have live : ActiveIn (A*B) C {1,p} := by
      intro r hr c hc' un
      by_contra out
      simp only [mem_insert,mem_singleton,not_or] at out
      exact extra ⟨_,multiple_left bad hr hc' un,out⟩
    have left : ∀ a ∈ A, a ∈ H := by
      rw [← ea]
      intro a ha
      obtain ⟨w,_,rfl⟩ := mem_image.mp ha
      exact sub _
    have mid : ∀ b ∈ B, b ∈ H := by
      rw [← eb]
      intro b hb'
      obtain ⟨w,_,rfl⟩ := mem_image.mp hb'
      exact sub _
    have lt := live.relative_turns h2 bad hc mp mq d.ne h1 h2' left mid
    rw [inv_one,one_mul] at lt
    exact lt.power 2 (by decide)

#print axioms Marking.frame
#print axioms square_grid

theorem Marking.square_table (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ep : LettersAt A B p i j) (eq : LettersAt A B q i t)
    (letters : B = {i,j,k}) (choice : z = wx ∧ t = j ∨ z = wy ∧ t = k)
    (ratios : ∀ s ∈ B, i⁻¹*s ∈ H) (shift : p⁻¹*q ∈ H)
    (table : ∀ s t, s ∈ halfGrid wx → t ∈ halfGrid z → s ≠ 1 → t ≠ 1 →
      SquarePlan z (s*t⁻¹) s) :
    LocalTurns H ((p⁻¹*q)^2) := by
  obtain ⟨f,fx,fy,fu,sub⟩ := alphabet_lift (ratios j ep.second) (ratios k (by simp [letters])) shift
  have fz : f z = i⁻¹*t := by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have ez : z ∈ alphabetB := by
    rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [alphabetB]
  have hx : f wx ≠ 1 := by rw [fx];exact fun e => ep.ne (inv_mul_eq_one.mp e)
  have hz : f z ≠ 1 := by rw [fz];exact fun e => eq.ne (inv_mul_eq_one.mp e)
  have ea : (alphabetA z wu).image f = move p⁻¹ i⁻¹ A := by
    rw [d.relative_rows ca ep eq]
    simp only [alphabetA,image_insert,image_singleton,map_one,map_inv,map_mul,fx,fz,fu]
  have eb : alphabetB.image f = move i⁻¹ 1 B := by simp [alphabetB,move,letters,fx,fy]
  have D := d.move_to p⁻¹ i⁻¹ 1 1
  simp only [inv_one,mul_one,inv_mul_cancel] at D
  exact square_grid D h2 (move_bad bad _ _ _ _) (by rw [move_card,ca]) (by rw [move_card,cb])
    (hc.image _) f hx hz ea eb fu ez sub table

theorem Marking.relative_square (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ratios : ∀ i ∈ B, ∀ j ∈ B, i⁻¹*j ∈ H) (shift : p⁻¹*q ∈ H) :
    LocalTurns H ((p⁻¹*q)^2) := by
  obtain ⟨i,j,k,t,letters,ep,eq,choice⟩ := d.frame cb
  rcases choice with a|a
  · exact d.square_table h2 bad ca cb hc ep eq letters (Or.inl ⟨rfl,a⟩)
      (ratios i ep.first) shift square_x
  · exact d.square_table h2 bad ca cb hc ep eq letters (Or.inr ⟨rfl,a⟩)
      (ratios i ep.first) shift square_y

theorem Marking.relative_outside (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ratios : ∀ i ∈ B, ∀ j ∈ B, i⁻¹*j ∈ H) (shift : p⁻¹*q ∈ H)
    {N : Subgroup G} (amen : LeftFoelner N)
    (stable : ∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) (m : ℕ) (hm : 0 < m) :
    (p⁻¹*q)^m ∉ N := by
  have sq := d.relative_square h2 bad ca cb hc ratios shift
  have ne := positive_power_ne h2 (show p⁻¹*q ≠ 1 from fun e => d.ne (inv_mul_eq_one.mp e))
    (show 0 < 2 by decide)
  intro h
  apply sq.quotient h2 ne amen stable m hm
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact N.pow_mem h _

#print axioms Marking.square_table
#print axioms Marking.relative_square
#print axioms Marking.relative_outside

end Kourovka.«20.12»

/-!
## Visibility of a marking under a homomorphism

An amenable kernel allows an arbitrary target, including one with
torsion and one without unique products.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G]
variable {A B C : Finset G} {p q r i j k : G} {n : ℕ}
variable {π : G →* D} {H : Subgroup G}

omit [DecidableEq G] in
theorem kernel_stable (π : G →* D) (H : Subgroup G) :
    ∀ x ∈ H, ∀ y ∈ π.ker, x*y*x⁻¹ ∈ π.ker := by
  intro x _ y hy
  simp only [MonoidHom.mem_ker] at hy ⊢
  rw [map_mul,map_mul,map_inv,hy,mul_one,mul_inv_cancel]

theorem Marking.relative_infinite (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (amen : LeftFoelner π.ker) (hn : 0 < n) : (π (p⁻¹*q))^n ≠ 1 := by
  have h := d.relative_outside h2 bad ca cb hc (H := ⊤)
    (fun _ _ _ _ => Subgroup.mem_top _) (Subgroup.mem_top _) amen (kernel_stable _ _) n hn
  simpa only [MonoidHom.mem_ker,map_pow] using h

theorem Marking.separated_image (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (amen : LeftFoelner π.ker) : π p ≠ π q := by
  simpa only [pow_one,map_mul,map_inv,ne_eq,inv_mul_eq_one] using
    d.relative_infinite h2 bad ca cb hc amen (show 0 < 1 by decide)

theorem common_row_ratio (cross : ∃ a ∈ rowSet A B p, a ∈ rowSet A B r) :
    ∃ i ∈ B, ∃ j ∈ B, p⁻¹*r = i⁻¹*j := by
  obtain ⟨a,ap,ar⟩ := cross
  obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp ap
  obtain ⟨_,j,hj,f⟩ := mem_rowSet.mp ar
  exact ⟨i,hi,j,hj,by rw [← e,← f];group⟩

theorem Marking.induced_shift (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (ratios : ∀ b ∈ B, i⁻¹*b ∈ H) : p⁻¹*q ∈ H := by
  have all (a : G) (ha : a ∈ B) (b : G) (hb : b ∈ B) : a⁻¹*b ∈ H := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      H.mul_mem (H.inv_mem (ratios _ ha)) (ratios _ hb)
  obtain ⟨a,ha,b,hb,e⟩ := common_row_ratio (d.symm.crosses h2 bad ca cb hc mr rq)
  obtain ⟨v,hv,w,hw,f⟩ := common_row_ratio (d.crosses h2 bad ca cb hc mr rp)
  rw [show p⁻¹*q = (p⁻¹*r)*(q⁻¹*r)⁻¹ by group,e,f]
  exact H.mul_mem (all _ ha _ hb) (H.inv_mem (all _ hv _ hw))

#print axioms kernel_stable
#print axioms Marking.relative_infinite
#print axioms Marking.separated_image
#print axioms common_row_ratio
#print axioms Marking.induced_shift

def commutingPreimage (π : G →* D) (v : D) : Subgroup G where
  carrier := {a | Commute (π a) v}
  one_mem' := by simp [Commute,SemiconjBy]
  mul_mem' := by
    intro a b h f
    change Commute (π a) v at h
    change Commute (π b) v at f
    change Commute (π (a*b)) v
    rw [map_mul]
    exact h.mul_left f
  inv_mem' := by
    intro a h
    change Commute (π a) v at h
    change Commute (π a⁻¹) v
    rw [map_inv]
    exact h.inv_left

theorem Marking.third_not_central (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (ep : LettersAt A B p i j) (letters : B = {i,j,k})
    (amen : LeftFoelner π.ker) (hn : 0 < n) :
    ¬ Commute ((π (i⁻¹*j))^n) (π (i⁻¹*k)) := by
  classical
  intro cm
  let H := commutingPreimage π ((π (i⁻¹*j))^n)
  have ratios : ∀ a ∈ B, i⁻¹*a ∈ H := by
    intro a ha
    rw [letters,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with h|h|h <;> subst a
    · rw [inv_mul_cancel];exact H.one_mem
    · exact (Commute.refl (π (i⁻¹*j))).pow_right _
    · exact cm.symm
  have shift := d.induced_shift h2 bad ca cb hc mr rp rq ratios
  obtain ⟨L,_,sub,h⟩ := d.eight_turns h2 bad ca cb hc
    ⟨ep.first,ep.left⟩ ⟨ep.second,ep.right⟩ ep.ne ratios shift
  obtain ⟨w,hw,no⟩ := h.moved h2 (fun e => ep.ne (inv_mul_eq_one.mp e)) amen _ hn
  apply no
  rw [map_pow]
  exact sub _ hw

#print axioms Marking.third_not_central

end Kourovka.«20.12»

/-!
## All four rows persist in the presence of a third edge
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C : Finset G} {p q r i j k s t u z : G}

theorem LettersAt.cross_value (ep : LettersAt A B p i j) (letters : B = {i,j,k})
    (cross : ∃ a ∈ rowSet A B p, a ∈ rowSet A B r)
    (two : #(rowSet A B p) = 2) (ne : r ≠ p) :
    p⁻¹*r ∈ ({i⁻¹*j,i⁻¹*k,(i⁻¹*j)⁻¹,(i⁻¹*j)⁻¹*(i⁻¹*k)} : Finset G) := by
  obtain ⟨a,_,e,rows⟩ := ep.rows two
  obtain ⟨b,hb,m⟩ := cross
  obtain ⟨_,c,hc,f⟩ := mem_rowSet.mp m
  rw [letters,mem_insert,mem_insert,mem_singleton] at hc
  rw [rows,mem_insert,mem_singleton] at hb
  simp only [mem_insert,mem_singleton]
  rcases hb with d|d <;> rw [← f,d,← e] <;> rcases hc with g|g|g <;> subst c
  · exact False.elim (ne (f.symm.trans (by rw [d,e])))
  · left;group
  · right;left;group
  · right;right;left;group
  · exact False.elim (ne (f.symm.trans (by rw [d,inv_mul_cancel_right,e])))
  · right;right;right;group

theorem four_rows_apart (size : #({1,s,u,u*z⁻¹} : Finset G) = 4) :
    ¬ (u = 1 ∨ u = s ∨ u = z ∨ u = s*z) := by
  intro hit
  have small (a b c : G) : #({a,b,c} : Finset G) ≤ 3 :=
    le_trans (card_insert_le _ _) (Nat.add_le_add_right (le_trans (card_insert_le _ _)
      (by simp)) 1)
  have le : #({1,s,u,u*z⁻¹} : Finset G) ≤ 3 := by
    rcases hit with e|e|e|e
    · rw [e]
      exact le_trans (card_le_card (show ({1,s,1,1*z⁻¹} : Finset G) ⊆ {1,s,1*z⁻¹} by
        simp [insert_subset_iff,singleton_subset_iff])) (small _ _ _)
    · rw [e]
      exact le_trans (card_le_card (show ({1,s,s,s*z⁻¹} : Finset G) ⊆ {1,s,s*z⁻¹} by
        simp)) (small _ _ _)
    · rw [e,mul_inv_cancel]
      exact le_trans (card_le_card (show ({1,s,z,1} : Finset G) ⊆ {1,s,z} by
        simp [insert_subset_iff,singleton_subset_iff])) (small _ _ _)
    · rw [e,mul_inv_cancel_right]
      exact le_trans (card_le_card (show ({1,s,s*z,s} : Finset G) ⊆ {1,s,s*z} by
        simp [insert_subset_iff,singleton_subset_iff])) (small _ _ _)
  omega

theorem four_rows_count (hs : s ≠ 1) (hz : z ≠ 1)
    (apart : ¬ (u = 1 ∨ u = s ∨ u = z ∨ u = s*z)) :
    #({1,s,u,u*z⁻¹} : Finset G) = 4 := by
  simp only [not_or] at apart
  obtain ⟨a,b,c,d⟩ := apart
  have e : u*z⁻¹ ≠ 1 := fun h => c (mul_inv_eq_one.mp h)
  have f : u*z⁻¹ ≠ s := fun h => d (by rw [← h,inv_mul_cancel_right])
  have g : u*z⁻¹ ≠ u := fun h => hz (inv_eq_one.mp
    (mul_left_cancel (h.trans (mul_one _).symm)))
  simp [hs.symm,Ne.symm a,Ne.symm b,e.symm,f.symm,g.symm]

theorem image_move_card (π : G →* D) (a b : G) (A : Finset G) :
    #((move a b A).image π) = #(A.image π) := by
  rw [← move_card (π a) (π b) (A.image π)]
  simp [move,image_image,Function.comp_def]

theorem three_image_letters (π : G →* D) (letters : B = {i,j,k})
    (nc : ¬ Commute (π (i⁻¹*j)) (π (i⁻¹*k))) :
    #(B.image π) = 3 ∧ π (i⁻¹*j) ≠ 1 ∧ π (i⁻¹*k) ≠ 1 := by
  have f : π (i⁻¹*j) ≠ 1 := fun e => nc (by rw [e];exact Commute.one_left _)
  have g : π (i⁻¹*k) ≠ 1 := fun e => nc (by rw [e];exact Commute.one_right _)
  have h : π (i⁻¹*j) ≠ π (i⁻¹*k) := fun e => nc (by rw [e])
  refine ⟨?_,f,g⟩
  rw [letters]
  simp only [ne_eq,map_mul,map_inv,inv_mul_eq_one,mul_right_inj] at f g h
  simp [f,g,h]

#print axioms LettersAt.cross_value
#print axioms four_rows_apart
#print axioms four_rows_count
#print axioms image_move_card
#print axioms three_image_letters

end Kourovka.«20.12»

/-!
## Separating the entire first and middle factors

If the marked grid has any additional repeated cell value then
every homomorphism with amenable kernel is one-to-one on each of
the first two factors.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C : Finset G} {p q r i j k : G} {π : G →* D}

theorem move_row_count (d : Marking A B C p q) (ca : #A = 4)
    (ep : LettersAt A B p i j) (eq : LettersAt A B q i k)
    (π : G →* D) (hs : π ((i⁻¹*j)⁻¹) ≠ 1) (hz : π (i⁻¹*k) ≠ 1)
    (good : ¬ (π (p⁻¹*q) = 1 ∨ π (p⁻¹*q) = π ((i⁻¹*j)⁻¹) ∨
      π (p⁻¹*q) = π (i⁻¹*k) ∨ π (p⁻¹*q) = π ((i⁻¹*j)⁻¹) * π (i⁻¹*k))) :
    #(A.image π) = 4 := by
  rw [← image_move_card π p⁻¹ i⁻¹ A,d.relative_rows ca ep eq]
  simp only [image_insert,image_singleton,map_one]
  rw [map_mul π (p⁻¹*q),map_inv π (i⁻¹*k)]
  exact four_rows_count hs hz good

theorem Marking.projected_sizes (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (amen : LeftFoelner π.ker) :
    #(A.image π) = 4 ∧ #(B.image π) = 3 := by
  obtain ⟨i,j,k,t,letters,ep,eq,choice⟩ := d.frame cb
  let x := i⁻¹*j
  let y := i⁻¹*k
  let s := x⁻¹
  let u := p⁻¹*q
  have nc (n : ℕ) (hn : 0 < n) : ¬ Commute ((π x)^n) (π y) :=
    d.third_not_central h2 bad ca cb hc mr rp rq ep letters amen hn
  have basic : ¬ Commute (π x) (π y) := by simpa only [pow_one] using nc 1 (by decide)
  obtain ⟨bsize,hx,hy⟩ := three_image_letters π letters basic
  have hs : π s ≠ 1 := by rw [show s = x⁻¹ from rfl,map_inv];exact fun h => hx (inv_eq_one.mp h)
  have nd (n : ℕ) (hn : 0 < n) : ¬ Commute ((π s)^n) (π y) := by
    intro h
    apply nc n hn
    simpa only [s,map_inv,inv_pow,inv_inv] using h.inv_left
  have e1 : ¬ Commute (π s) (π y) := by simpa only [pow_one] using nd 1 (by decide)
  have pside : p⁻¹*r ∈ ({s⁻¹,y,s,s*y} : Finset G) := by
    simpa only [s,inv_inv] using
      ep.cross_value letters (d.symm.crosses h2 bad ca cb hc mr rq) d.left rp
  have qside := d.crosses h2 bad ca cb hc mr rp
  have rel : u = (p⁻¹*r)*(q⁻¹*r)⁻¹ := by unfold u;group
  have size : #({1,s,u,u*(i⁻¹*t)⁻¹} : Finset G) = 4 := by
    rw [← d.relative_rows ca ep eq,move_card,ca]
  have no := four_rows_apart size
  refine ⟨?_,bsize⟩
  rcases choice with c|c <;> subst t
  · have side := eq.cross_value letters qside d.right rq
    have cross : CrossAt s y u s⁻¹ y := by
      refine ⟨_,pside,q⁻¹*r,?_,rel⟩
      simpa only [s,inv_inv] using side
    have apart : ¬ repeatMeets s u := by
      intro m
      apply no
      rcases m with e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · rw [show s⁻¹ = i⁻¹*j by simp [s,x]] at e
        exact Or.inr (Or.inr (Or.inl e))
    have vis := repeat_visible e1 (nd 2 (by decide)) (nd 3 (by decide))
      ((repeat_list cross apart).map π)
    apply move_row_count d ca ep eq π hs hx
    change ¬ (π u = 1 ∨ π u = π s ∨ π u = π x ∨ π u = π s * π x)
    rw [show π s = (π x)⁻¹ from map_inv π x,inv_mul_cancel]
    simp only [repeatMeets,s,map_inv,inv_inv] at vis
    tauto
  · have swap : B = {i,k,j} := by rw [letters];ext a;simp only [mem_insert,mem_singleton];tauto
    have side := eq.cross_value swap qside d.right rq
    have cross : CrossAt s y u y s⁻¹ := by
      refine ⟨_,pside,q⁻¹*r,?_,rel⟩
      simp only [s,y,x,inv_inv,mem_insert,mem_singleton] at side ⊢
      tauto
    have vn : π u ≠ 1 := by
      simpa only [pow_one] using
        d.relative_infinite h2 bad ca cb hc amen (show 0 < 1 by decide)
    have nc2 : ¬ Commute (π s) ((π y)^2) := by
      intro e
      have h := d.symm.third_not_central h2 bad ca cb hc mr rq rp eq swap amen
        (show 0 < 2 by decide)
      apply h
      simpa only [s,x,map_inv,inv_inv] using e.inv_left.symm
    have vis := mixed_visible e1 (nd 2 (by decide)) nc2
      ((mixed_list cross no).map π (fun _ => vn))
    exact move_row_count d ca ep eq π hs hy vis

#print axioms move_row_count
#print axioms Marking.projected_sizes

end Kourovka.«20.12»

/-!
## Cycles of commensurator cosets in images

A cycle gives a nontrivial obstruction even when commensurators are
nonamenable and the image has torsion.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {S L : Finset G} {H : Subgroup G} {z : G} {π : G →* D}

omit [DecidableEq D] in
theorem power_shifts {x y : D} (h : y ∈ powerGroup x) : ShiftsCyclic x y := by
  obtain ⟨m,n,_,hn,h⟩ := mem_powerGroup.mp h
  refine ⟨n,by omega,m,m,le_rfl,?_⟩
  rcases h with e|e
  · exact Or.inl e.symm
  · exact Or.inr (by simpa only [inv_inv] using (reverse_increment e).symm)

theorem Isolates.coset_walk (iso : Isolates S)
    (h2 : HasUniqueNProd 2 G) (one : (1:G) ∉ S)
    (amen : LeftFoelner π.ker) : ClosedWalk powerGroup (S.image π) :=
  iso.walk h2 one amen (fun x _ => powerGroup_self x) (fun _ _ _ h => power_shifts h)

omit [DecidableEq D] in
theorem power_base {x y : D} (h : y ∈ powerGroup x) (k : ℕ) :
    y ∈ powerGroup (x^k) := by
  obtain ⟨m,n,hm,hn,g⟩ := mem_powerGroup.mp h
  refine ⟨m,n,hm,hn,?_⟩
  have e := g.scale k
  unfold PowerRatio at e ⊢
  rw [Nat.mul_comm m k,Nat.mul_comm n k,pow_mul,pow_mul] at e
  exact e

omit [DecidableEq D] in
theorem power_conjugate {x y p : D} (h : y ∈ powerGroup x) (hp : p ∈ powerGroup x)
    (k : ℕ) : y ∈ powerGroup (p*x^k*p⁻¹) := by
  let M := powerGroup x
  have v : p⁻¹*y*p ∈ M := M.mul_mem (M.mul_mem (M.inv_mem hp) h) hp
  have e := transport_conj (power_base v k) p 1
  simpa only [pow_one,show p*(p⁻¹*y*p)*p⁻¹ = y by group] using e

#print axioms power_shifts
#print axioms Isolates.coset_walk
#print axioms power_base
#print axioms power_conjugate

theorem TurnList.escapes_commensurator (l : TurnList L z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (amen : LeftFoelner π.ker) :
    ∃ w ∈ L, π w ∉ powerGroup (π z) := by
  by_contra! stay
  let S := L.image (fun v => v*z^2*v⁻¹)
  have h : ClosedWalk powerGroup (S.image π) :=
    (l 2 le_rfl).coset_walk h2 (conjugates_out h2 hz (by decide)) amen
  obtain ⟨n,hn,_,v,_,step⟩ := h
  obtain ⟨h0,e⟩ := step 0 (by omega)
  have h1 := (step 1 (by omega)).1
  obtain ⟨x,hx,hx'⟩ := mem_image.mp h0
  obtain ⟨y,hy,hy'⟩ := mem_image.mp h1
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  let M := powerGroup (π z)
  apply e
  refine ⟨1,by decide,?_⟩
  change (v 1)^1 ∈ powerGroup (v 0)
  rw [pow_one,← hx',← hy']
  simp only [map_mul,map_inv,map_pow]
  exact power_conjugate
    (M.mul_mem (M.mul_mem (stay b hb) (M.pow_mem (powerGroup_self _) _))
      (M.inv_mem (stay b hb))) (stay a ha) _

theorem LocalTurns.escapes_commensurator (l : LocalTurns H z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (amen : LeftFoelner π.ker) :
    ∃ w ∈ H, π w ∉ powerGroup (π z) := by
  classical
  obtain ⟨_,sub,h⟩ := l
  obtain ⟨w,hw,no⟩ := h.escapes_commensurator h2 hz amen
  exact ⟨w,sub _ hw,no⟩

#print axioms TurnList.escapes_commensurator
#print axioms LocalTurns.escapes_commensurator

end Kourovka.«20.12»
