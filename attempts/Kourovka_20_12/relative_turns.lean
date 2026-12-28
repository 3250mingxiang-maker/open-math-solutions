/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import pad_checks
public import coset_growth
public import extra_edges

@[expose] public section

/-!
## Two conjugates of one free generator

An isolated progression can be read off from a longest reduced word
in one orbit. This gives a uniform list of size two inside any
subgroup containing a free pair.
-/

namespace Kourovka.«20.12»
open Finset FreeGroup
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {z : G} {L : Finset G}

theorem repeated_head (w : FreeGroup Bool) (a b : Bool)
    (h : w.toWord.head? ≠ some (a,!b)) (n : ℕ) :
    (mk (List.replicate n (a,b)) * w).toWord = List.replicate n (a,b) ++ w.toWord := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    have e : mk (List.replicate (n+1) (a,b)) =
        mk [(a,b)] * mk (List.replicate n (a,b)) := by rw [mul_mk,List.replicate_succ];rfl
    rw [e,mul_assoc,toWord_mk_mul_eq,ih,ite_eq_right]
    · rw [List.replicate_succ,List.cons_append]
    · cases n with
      | zero => exact h
      | succ n => simp [List.replicate_succ]

theorem power_head (w : FreeGroup Bool) (a : Bool)
    (h : ∀ b, w.toWord.head? ≠ some (a,b)) (n : ℤ) :
    (of a ^ n * w).toWord = List.replicate n.natAbs (a,decide (0 ≤ n)) ++ w.toWord := by
  have e : of a ^ n = mk (List.replicate n.natAbs (a,decide (0 ≤ n))) := by
    rw [← toWord_of_zpow,mk_toWord]
  rw [e,repeated_head _ _ _ (h _)]

theorem head_increase (w : FreeGroup Bool) :
    ∃ b ∈ ({1,of true} : Finset (FreeGroup Bool)), ∀ n : ℤ, n ≠ 0 →
      w.toWord.length < (b*(of false)^n*b⁻¹*w).toWord.length := by
  by_cases safe : ∀ b, w.toWord.head? ≠ some (false,b)
  · refine ⟨1,by simp,?_⟩
    intro n hn
    rw [one_mul,inv_one,mul_one,power_head w false safe,List.length_append,List.length_replicate]
    exact Nat.lt_add_of_pos_left (Int.natAbs_pos.mpr hn)
  push Not at safe
  obtain ⟨b,first⟩ := safe
  refine ⟨of true,by simp,?_⟩
  intro n hn
  have inv : ((of true)⁻¹*w).toWord = (true,false)::w.toWord := by
    rw [← mk_eq_inv_of,toWord_mk_mul_eq,first]
    simp
  have guard : ∀ b, ((of true)⁻¹*w).toWord.head? ≠ some (false,b) := by simp [inv]
  have pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [mul_assoc,mul_assoc,← mk_eq_of true,toWord_mk_mul_eq]
  rw [mk_eq_of,power_head _ _ guard,inv,eq,List.replicate_succ]
  simp
  omega

#print axioms repeated_head
#print axioms power_head
#print axioms head_increase

theorem free_turns (f : Bool → G) (inj : Function.Injective (FreeGroup.lift f)) :
    TurnList {1,f true} (f false) := by
  classical
  intro m hm X hx
  obtain ⟨r,hr⟩ := hx
  let F := FreeGroup.lift f
  let loc (w : FreeGroup Bool) := r*(F w)⁻¹
  have one : loc 1 = r := by simp [loc]
  have hloc : Function.Injective loc :=
    fun _ _ e => inj (inv_injective (mul_left_cancel e))
  let W := X.preimage loc hloc.injOn
  have reach (w : FreeGroup Bool) : w ∈ W ↔ loc w ∈ X := mem_preimage
  have nw : W.Nonempty := ⟨1,(reach _).mpr (by rwa [one])⟩
  obtain ⟨w,hw,out⟩ := W.exists_max_image (fun g => g.toWord.length) nw
  obtain ⟨b,hb,inc⟩ := head_increase w
  have h : F b ∈ ({1,f true} : Finset G) := by
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [F]
  refine ⟨loc w,(reach w).mp hw,_,mem_image_of_mem _ h,?_⟩
  intro n hn
  by_contra ne
  have mn : -((m : ℤ)*n) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by omega) ne)
  let w' := b * of false ^ (-((m : ℤ)*n)) * b⁻¹ * w
  have eq : loc w' = loc w*(F b * f false ^ m * (F b)⁻¹)^n := by
    have f0 : F (of false) = f false := FreeGroup.lift_apply_of
    rw [conj_zpow]
    simp only [loc,w',_root_.map_mul,_root_.map_inv,map_zpow,_root_.map_pow,f0,zpow_neg,zpow_mul,zpow_natCast,
      mul_inv_rev,inv_inv,mul_assoc]
  exact (inc _ mn).not_ge (out w' ((reach _).mpr (eq.symm ▸ hn)))

theorem TurnList.change (h : TurnList L z) (v : G) :
    TurnList (L.image (·*v)) (v⁻¹*z*v) := by
  intro m hm
  rw [image_image]
  have eq : (fun w => w*(v⁻¹*z*v)^m*w⁻¹) ∘ (·*v) = (fun w => w*z^m*w⁻¹) := by
    funext w
    simp only [Function.comp_apply,show v⁻¹*z*v = v⁻¹*z*(v⁻¹)⁻¹ by rw [inv_inv],conj_pow]
    group
  rw [eq]
  exact h m hm

#print axioms free_turns
#print axioms TurnList.change

end Kourovka.«20.12»

/-!
## Interior shifts from two sources

If a left padding has no unique triple, all its surviving first
coordinates have two different sources. A direction present on both
sides of their combined neighborhoods is then interior.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X P A B C : Finset G} {p q z i j : G} {H : Subgroup G}
variable {L R : Bool → G}

theorem two_sources (bad : ¬ Triple X P C) {g c : G}
    (hg : g ∈ X*P) (hc : c ∈ C) (u : UniqueMul (X*P) C g c) :
    ∃ v ∈ source X P g, ∃ w ∈ source X P g, v ≠ w := by
  by_contra! small
  exact bad (triple_at_source hg hc u (card_le_one.mpr small))

theorem source_step {v g : G} (hv : v ∈ source X P g) (hz : v*z ∈ P) : g*z ∈ X*P := by
  simpa only [← mul_assoc,inv_mul_cancel_right] using mul_mem_mul (mem_source.mp hv).2 hz

theorem ActiveIn.both_sources (only : ActiveIn P C {p,q}) (bad : ¬ Triple X P C)
    {g c : G} (hg : g ∈ X*P) (hc : c ∈ C) (u : UniqueMul (X*P) C g c) :
    p ∈ source X P g ∧ q ∈ source X P g := by
  obtain ⟨v,hv,w,hw,ne⟩ := two_sources bad hg hc u
  have a := source_subset only hc u hv
  have b := source_subset only hc u hw
  simp only [mem_insert,mem_singleton] at a b
  grind only

theorem ActiveIn.relative_inside (only : ActiveIn P C {p,q}) (bad : ¬ Triple X P C) :
    Inside (X*P) C (p⁻¹*q) := by
  intro g hg c hc u
  obtain ⟨v,w⟩ := only.both_sources bad hg hc u
  exact ⟨source_step v (by rw [mul_inv_cancel_left];exact (mem_source.mp w).1),
    source_step w (by rw [mul_inv_rev,inv_inv,mul_inv_cancel_left];exact (mem_source.mp v).1)⟩

theorem ActiveIn.joint_inside (only : ActiveIn (A*B) C {p,q})
    (bad : ¬ Triple X (A*B) C) (pi : Uses A B p i) (qj : Uses A B q j) :
    Inside (X*(A*B)) C (i⁻¹*j) := by
  intro g hg c hc u
  obtain ⟨v,w⟩ := only.both_sources bad hg hc u
  obtain ⟨hi,a,ha,e⟩ := pi
  obtain ⟨hj,b,hb,f⟩ := qj
  exact ⟨source_step v (by rw [← e,← mul_assoc,mul_inv_cancel_right];exact mul_mem_mul ha hj),
    source_step w (by rw [← f,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right]
                      exact mul_mem_mul hb hi)⟩

theorem sources_inside (bad : ¬ Triple X (A*B) C)
    (all : ∀ p ∈ A*B, ∀ q ∈ A*B, p ≠ q → ∀ c, CommonLast (A*B) C p q c →
      (Uses A B p i ∨ Uses A B q i) ∧ (Uses A B p j ∨ Uses A B q j)) :
    Inside (X*(A*B)) C (i⁻¹*j) := by
  intro g hg c hc u
  obtain ⟨v,hv,w,hw,ne⟩ := two_sources bad hg hc u
  obtain ⟨l,r⟩ := all v (mem_source.mp hv).1 w (mem_source.mp hw).1 ne c
    ⟨hc,source_unique u hv,source_unique u hw⟩
  have get (b : G) (h : Uses A B v b ∨ Uses A B w b) :
      ∃ p ∈ source X (A*B) g, Uses A B p b :=
    h.elim (fun t => ⟨v,hv,t⟩) (fun t => ⟨w,hw,t⟩)
  obtain ⟨p,hp,hi,a,ha,e⟩ := get _ l
  obtain ⟨q,hq,hj,b,hb,f⟩ := get _ r
  exact ⟨source_step hp (by rw [← e,← mul_assoc,mul_inv_cancel_right];exact mul_mem_mul ha hj),
    source_step hq (by rw [← f,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right]
                       exact mul_mem_mul hb hi)⟩

#print axioms two_sources
#print axioms source_step
#print axioms ActiveIn.both_sources
#print axioms ActiveIn.relative_inside
#print axioms ActiveIn.joint_inside
#print axioms sources_inside

/-- To decide whether row pairings are free it suffices to test the
multipliers in any subgroup containing the row set. -/
theorem RowPairing.local_free (d : RowPairing A L R)
    (sub : ∀ a ∈ A, a ∈ H)
    (inside : ∀ Y : Finset G, Y.Nonempty → (∀ y ∈ Y, y ∈ H) → PrivatePairs A Y L R) :
    Function.Injective (FreeGroup.lift (ratios L R)) := by
  classical
  apply d.free_pairs
  intro T ht
  obtain ⟨r,hr⟩ := ht
  let Y := (T.image (r⁻¹*·)).filter (· ∈ H)
  have one : (1 : G) ∈ Y :=
    mem_filter.mpr ⟨mem_image.mpr ⟨r,hr,inv_mul_cancel _⟩,H.one_mem⟩
  obtain ⟨x,hx,pr⟩ := inside Y ⟨_,one⟩ (fun _ h => (mem_filter.mp h).2)
  obtain ⟨htx,hh⟩ := mem_filter.mp hx
  obtain ⟨v,hv,e⟩ := mem_image.mp htx
  have lift {a : G} (ha : a ∈ A) (ua : UniqueMul Y A x a) : UniqueMul T A v a := by
    intro w b hw hb g
    have eq : r⁻¹*w*b = x*a := by rw [mul_assoc,g,← mul_assoc,e]
    have h : r⁻¹*w ∈ H := by
      have k := H.mul_mem (H.mul_mem hh (sub _ ha)) (H.inv_mem (sub _ hb))
      rwa [← eq,mul_inv_cancel_right] at k
    have mem : r⁻¹*w ∈ Y := mem_filter.mpr ⟨mem_image_of_mem _ hw,h⟩
    obtain ⟨l,m⟩ := ua mem hb eq
    exact ⟨mul_left_cancel (l.trans e.symm),m⟩
  exact ⟨v,hv,fun i => (pr i).imp (lift (d.2.2.1 i)) (lift (d.2.2.2.1 i))⟩

theorem paired_sites (sep : Disjoint (rowSet A B p) (rowSet A B q))
    (mp : Multiple A B p) (mq : Multiple A B q)
    (pi : Uses A B p i) (qi : Uses A B q i) :
    ∃ L R : Bool → G, RowPairing A L R ∧
      (∀ j, L j ∈ rowSet A B p) ∧ (∀ j, R j ∈ rowSet A B q) ∧
      p⁻¹*q = i⁻¹ * ratios L R false * i := by
  obtain ⟨hi,a,ha,e⟩ := pi
  obtain ⟨_,b,hb,f⟩ := qi
  have ap := mem_rowSet.mpr ⟨ha,i,hi,e⟩
  have bq := mem_rowSet.mpr ⟨hb,i,hi,f⟩
  have other (v g : G) (_j : v ∈ rowSet A B g) (h : Multiple A B g) :
      ∃ t ∈ rowSet A B g, t ≠ v := by
    by_contra! no
    have le : #(rowSet A B g) ≤ 1 :=
      card_le_one.mpr (fun r hr s hs => (no _ hr).trans (no _ hs).symm)
    exact absurd h.row_card (by omega)
  obtain ⟨u,hu,ua⟩ := other a p ap mp
  obtain ⟨v,hv,vb⟩ := other b q bq mq
  let L : Bool → G := fun j => if j then u else a
  let R : Bool → G := fun j => if j then v else b
  have left (j : Bool) : L j ∈ rowSet A B p := by cases j <;> simp [L,ap,hu]
  have right (j : Bool) : R j ∈ rowSet A B q := by cases j <;> simp [R,bq,hv]
  refine ⟨L,R,⟨?_,?_,fun j => rowSet_subset (left j),fun j => rowSet_subset (right j),
    fun j k h => disjoint_left.mp sep (left j) (h.symm ▸ right k)⟩,left,right,?_⟩
  · intro j k;cases j <;> cases k <;> simp [L,ua,ua.symm]
  · intro j k;cases j <;> cases k <;> simp [R,vb,vb.symm]
  · rw [← e,← f]
    simp only [ratios,L,R,Bool.false_eq_true,↓reduceIte]
    group

theorem active_row_pair (d : ActiveIn (A*B) C {p,q})
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (mp : Multiple A B p) (mq : Multiple A B q)
    (pi : Uses A B p i) (qi : Uses A B q i) :
    ∃ L R : Bool → G, RowPairing A L R ∧ HitsRows A B C L R ∧
      p⁻¹*q = i⁻¹ * ratios L R false * i := by
  obtain ⟨L,R,pair,left,right,e⟩ := paired_sites (d.disjoint h2 bad ⟨i,pi.1⟩ hc) mp mq pi qi
  refine ⟨L,R,pair,?_,e⟩
  rintro g ⟨hg,c,hh,uc⟩ j
  have m := d _ hg _ hh uc
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact .inl (left j)
  · exact .inr (right j)

#print axioms RowPairing.local_free
#print axioms paired_sites
#print axioms active_row_pair

end Kourovka.«20.12»

/-!
## The relative translation of two active labels

Either all finite left paddings have a unique triple, which makes
paired ratios free, or one padding makes the relative shift interior.
Both alternatives give a fixed finite list of conjugating elements.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X P A B C : Finset G} {p q z i j : G} {H N : Subgroup G}

def LocalTurns (H : Subgroup G) (z : G) : Prop :=
  ∃ L : Finset G, (∀ w ∈ L, w ∈ H) ∧ TurnList L z

theorem LocalTurns.ray (h : LocalTurns H z) (h2 : HasUniqueNProd 2 G)
    (hz : z ≠ 1) (amen : LeftFoelner N) :
    ∃ w ∈ H, ∀ n : ℕ, 0 < n → w*z^n*w⁻¹ ∉ N := by
  obtain ⟨_,sub,t⟩ := h
  obtain ⟨w,hw,out,_⟩ := t.ray h2 hz amen
  exact ⟨w,sub _ hw,out⟩

theorem LocalTurns.quotient (h : LocalTurns H z) (h2 : HasUniqueNProd 2 G)
    (hz : z ≠ 1) (amen : LeftFoelner N)
    (stable : ∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) :
    ∀ m : ℕ, 0 < m → z^m ∉ N := by
  obtain ⟨w,hw,out⟩ := h.ray h2 hz amen
  exact fun m hm hh => out _ hm (stable w hw _ hh)

theorem Inside.local_turns (hit : Inside (X*(A*B)) C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hx : X.Nonempty) (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (pad : ∀ g ∈ X, g ∈ H) (left : ∀ g ∈ A, g ∈ H) (mid : ∀ g ∈ B, g ∈ H) :
    LocalTurns H z := by
  obtain ⟨L,sub,l⟩ := hit.short_list h2 hz (hx.mul (ha.mul hb)) hc
  refine ⟨L,?_,l⟩
  intro t ht
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_mul.mp (sub ht)
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hv
  exact H.mul_mem (pad x hx) (H.mul_mem (left a ha) (mid b hb))

theorem ActiveIn.relative_turns (d : ActiveIn (A*B) C {p,q})
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (mp : Multiple A B p) (mq : Multiple A B q) (pq : p ≠ q)
    (pi : Uses A B p i) (qi : Uses A B q i)
    (left : ∀ g ∈ A, g ∈ H) (mid : ∀ g ∈ B, g ∈ H) :
    LocalTurns H (p⁻¹*q) := by
  by_cases ok : ∀ X : Finset G, X.Nonempty → (∀ x ∈ X, x ∈ H) → Triple X (A*B) C
  · obtain ⟨L,R,pair,hit,e⟩ := active_row_pair d h2 bad hc mp mq pi qi
    have inj := pair.local_free left (fun X hx sub => hit.private_pairs (ok X hx sub))
    have turns := (free_turns _ inj).change i
    rw [e]
    refine ⟨_,?_,turns⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    apply H.mul_mem _ (mid _ pi.1)
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact H.one_mem
    · exact H.mul_mem (H.inv_mem (left _ (pair.2.2.1 true))) (left _ (pair.2.2.2.1 true))
  · push Not at ok
    obtain ⟨Y,hy,sub,fail⟩ := ok
    obtain ⟨a,ha,_⟩ := pi.2
    exact (d.relative_inside fail).local_turns h2 (fun e => pq (inv_mul_eq_one.mp e))
      hy ⟨a,ha⟩ ⟨i,pi.1⟩ hc sub left mid

#print axioms LocalTurns.ray
#print axioms LocalTurns.quotient
#print axioms Inside.local_turns
#print axioms ActiveIn.relative_turns

theorem FullShared.all_inside (full : FullShared A B C)
    (fail : ¬ Triple X (A*B) C) (hi : i ∈ B) (hj : j ∈ B) :
    Inside (X*(A*B)) C (i⁻¹*j) :=
  sources_inside fail (fun v hv w hw ne c h =>
    ⟨full v hv w hw ne c h i hi,full v hv w hw ne c h j hj⟩)

theorem Marking.all_inside (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3)
    (hc : C.Nonempty) (no : ¬ HasFreePair G)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j)
    (left : ∀ g ∈ A, g ∈ H) :
    ∃ X : Finset G, X.Nonempty ∧ (∀ x ∈ X, x ∈ H) ∧
        ∀ a ∈ B, ∀ b ∈ B, Inside (X*(A*B)) C (a⁻¹*b) := by
  obtain ⟨L,R,pair,hit⟩ := d.pairs h2 bad ca cb hc
  have h : ¬ ∀ X : Finset G, X.Nonempty → (∀ x ∈ X, x ∈ H) → Triple X (A*B) C :=
    fun ok => no ⟨_,pair.local_free left (fun X hx sub => hit.private_pairs (ok X hx sub))⟩
  push Not at h
  obtain ⟨X,hx,sub,fail⟩ := h
  have full := d.mixed_full h2 bad ca cb hc no op oq ij
  exact ⟨X,hx,sub,fun _ ha _ hb => full.all_inside fail ha hb⟩

theorem Marking.all_ratios (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3)
    (hc : C.Nonempty) (no : ¬ HasFreePair G)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j)
    (left : ∀ g ∈ A, g ∈ H) (mid : ∀ g ∈ B, g ∈ H)
    {a b : G} (ha : a ∈ B) (hb : b ∈ B) (ab : a ≠ b) : LocalTurns H (a⁻¹*b) := by
  obtain ⟨X,hx,sub,hit⟩ := d.all_inside h2 bad ca cb hc no op oq ij left
  exact (hit _ ha _ hb).local_turns h2 (fun e => ab (inv_mul_eq_one.mp e)) hx
    (card_pos.mp (by omega)) ⟨_,ha⟩ hc sub left mid

#print axioms FullShared.all_inside
#print axioms Marking.all_inside
#print axioms Marking.all_ratios

end Kourovka.«20.12»

/-!
## Transferring expansion to arbitrary coset actions

Use any map whose fibers are the right cosets of an amenable subgroup.
Contrary expansion after projection would give a single finite Følner
test contradicting the given expansion before projection.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [DecidableEq G] [DecidableEq D]
variable {V Y K : Finset G} {N : Subgroup G} {π : G → D} {a b : ℕ}

def RightCosets (N : Subgroup G) (π : G → D) : Prop :=
  ∀ x y, π x = π y ↔ x*y⁻¹ ∈ N

omit [DecidableEq G] in
theorem choose_reps (π : G → D) (V : Finset G) :
    ∃ v : D → G, ∀ t ∈ V.image π, v t ∈ V ∧ π (v t) = t := by
  have h : ∀ t ∈ V.image π, ∃ v ∈ V, π v = t := fun _ ht => mem_image.mp ht
  choose! f hv eq using h
  exact ⟨f,fun t ht => ⟨hv _ ht,eq _ ht⟩⟩

theorem RightCosets.lower (fib : RightCosets N π) (sub : ∀ y ∈ Y, y ∈ N) (V : Finset G) :
    #Y * #(V.image π) ≤ #(Y*V) := by
  obtain ⟨v,hv⟩ := choose_reps π V
  rw [← card_product]
  apply card_le_card_of_injOn (fun t => t.1 * v t.2)
  · intro t ht
    obtain ⟨y,z⟩ := mem_product.mp ht
    exact mul_mem_mul y (hv _ z).1
  · rintro ⟨y,u⟩ hx ⟨z,t⟩ hy eq
    obtain ⟨yY,uV⟩ := mem_product.mp hx
    obtain ⟨zY,tV⟩ := mem_product.mp hy
    change y * v u = z * v t at eq
    have g : v u * (v t)⁻¹ ∈ N := by
      have h := N.mul_mem (N.inv_mem (sub y yY)) (sub z zY)
      rwa [show y⁻¹*z = v u*(v t)⁻¹ by
        calc
          _ = y⁻¹*(z * v t)*(v t)⁻¹ := by group
          _ = _ := by rw [← eq]; group] at h
    have e := (fib _ _).mpr g
    rw [(hv _ uV).2,(hv _ tV).2] at e
    change u = t at e
    subst t
    exact Prod.ext (mul_right_cancel eq) rfl

def corrections (N : Subgroup G) (V : Finset G) [DecidablePred (· ∈ N)] :=
  (V*V⁻¹).filter (· ∈ N)

theorem RightCosets.upper (fib : RightCosets N π) [DecidablePred (· ∈ N)]
    (Y V : Finset G) : #(Y*V) ≤ #(Y*corrections N V) * #(V.image π) := by
  obtain ⟨v,hv⟩ := choose_reps π V
  have sub : Y * V ⊆ Y * corrections N V * ((V.image π).image v) := by
    intro w hw
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hw
    have m := mem_image_of_mem π hz
    obtain ⟨vV,eq⟩ := hv _ m
    have k : z * (v (π z))⁻¹ ∈ corrections N V :=
      mem_filter.mpr ⟨mul_mem_mul hz (inv_mem_inv vV),(fib _ _).mp eq.symm⟩
    exact mem_mul.mpr ⟨_,mul_mem_mul hy k,_,mem_image_of_mem v m,by group⟩
  exact le_trans (card_le_card sub) (le_trans card_mul_le
    (Nat.mul_le_mul_left _ card_image_le))

theorem RightCosets.project (fib : RightCosets N π) (amen : LeftFoelner N)
    (growth : ∀ T : Finset G, T.Nonempty → a*#T ≤ b*#(T*K)) (V : Finset G) :
    a * #(V.image π) ≤ b * #((V*K).image π) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl|hv
  · simp
  let r := b * #((V*K).image π)
  let S := corrections N (V*K)
  have sub : ∀ x ∈ S, x ∈ N := fun _ h => (mem_filter.mp h).2
  obtain ⟨Y,hy,yn,lt⟩ := right_sample amen sub r
  by_contra! rev
  have plus : r+1 ≤ a * #(V.image π) := rev
  apply lt.not_ge
  calc
    (r+1)*#Y ≤ a * #(V.image π) * #Y := Nat.mul_le_mul_right _ plus
    _ = a * (#Y * #(V.image π)) := by rw [mul_assoc,mul_comm #(V.image π)]
    _ ≤ a * #(Y*V) := Nat.mul_le_mul_left _ (fib.lower yn V)
    _ ≤ b * #(Y*V*K) := growth _ (hy.mul hv)
    _ = b * #(Y*(V*K)) := by rw [mul_assoc]
    _ ≤ b * (#(Y*S) * #((V*K).image π)) := Nat.mul_le_mul_left b (fib.upper _ _)
    _ = r*#(Y*S) := by unfold r;rw [mul_assoc,mul_comm #((V*K).image π)]

#print axioms choose_reps
#print axioms RightCosets.lower
#print axioms RightCosets.upper
#print axioms RightCosets.project

end Kourovka.«20.12»

/-!
## Packing centers in translates of two active sites

Select a surviving endpoint, remove every copy using it, and repeat.
Each original pair is touched by a center. No two centers can be
neighbors in a direction blocked from both endpoints.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X Y Z P C : Finset G} {u t g : G}

def Blocked (P : Finset G) (u t : G) : Prop :=
  ∀ f ∈ ({1,u} : Finset G), f*t ∈ P \ {1,u} ∧ f*t⁻¹ ∈ P \ {1,u}

structure Centers (X Z : Finset G) (u t : G) : Prop where
  sub : Z ⊆ X*{1,u}
  cover : ∀ x ∈ X, x ∈ Z ∨ x*u ∈ Z
  apart : ∀ x ∈ Z, x*t ∉ Z

theorem ActiveIn.centers (only : ActiveIn P C {1,u})
    (h2 : HasUniqueNProd 2 G) (hp : P.Nonempty) (hc : C.Nonempty)
    (h : Blocked P u t) (X : Finset G) : ∃ Z, Centers X Z u t := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|hx
    · exact ⟨∅,by constructor <;> simp⟩
    obtain ⟨g,hg,c,hc',un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (hx.mul hp) hc
    obtain ⟨x,hx',f,hf,rfl⟩ := mem_mul.mp hg
    have ff := only _ hf _ hc' (drop_multiplier hx' un)
    let Y := X.filter (fun v => v ≠ x*f ∧ v*u ≠ x*f)
    have sub : Y ⊆ X := filter_subset _ _
    have xn : x ∉ Y := by
      intro m
      obtain ⟨_,d,e⟩ := mem_filter.mp m
      simp only [mem_insert,mem_singleton] at ff
      rcases ff with rfl|rfl
      · exact d (mul_one _).symm
      · exact e rfl
    obtain ⟨Z,z⟩ := ih Y ⟨sub,fun rev => xn (rev hx')⟩
    have no : ∀ v ∈ X*({1,u} : Finset G), v*t ≠ x*f ∧ v*t⁻¹ ≠ x*f := by
      intro v hv
      obtain ⟨w,hw,b,hb,rfl⟩ := mem_mul.mp hv
      have out := unmasked only hc' un
      constructor
      · intro e
        exact out (mem_mul.mpr ⟨w,hw,_,(h _ hb).1,by rwa [← mul_assoc]⟩)
      · intro e
        exact out (mem_mul.mpr ⟨w,hw,_,(h _ hb).2,by rwa [← mul_assoc]⟩)
    have zs : Z ⊆ X*{1,u} := z.sub.trans (mul_subset_mul sub (Subset.refl _))
    have center := mul_mem_mul hx' ff
    refine ⟨insert (x*f) Z,insert_subset center zs,?_,?_⟩
    · intro w hw
      by_cases m : w ∈ Y
      · exact (z.cover _ m).imp mem_insert_of_mem mem_insert_of_mem
      · simp only [Y,mem_filter,hw,true_and,not_and,not_not] at m
        simp only [mem_insert]
        exact or_iff_not_imp_left.mpr (fun l => .inl (m (fun e => l (.inl e))))
    · intro w hw
      rw [mem_insert] at hw ⊢
      have hX : w ∈ X*({1,u} : Finset G) := hw.elim (fun e => e.symm ▸ center) (fun m => zs m)
      rw [not_or]
      refine ⟨(no _ hX).1,?_⟩
      rcases hw with rfl|m
      · intro bad
        exact (no _ (zs bad)).2 (mul_inv_cancel_right _ _)
      · exact z.apart _ m

def fourRows (u t : G) : Finset G := ({1,u} : Finset G)*{1,t}

theorem Centers.inside (d : Centers X Z u t) : Z ⊆ X*fourRows u t := by
  rw [fourRows,← mul_assoc]
  exact fun z hz => mem_mul.mpr ⟨_,d.sub hz,1,mem_insert_self _ _,mul_one _⟩

theorem Centers.row (d : Centers X Z u t) : ∀ x ∈ Z, x*t ∈ X*fourRows u t := by
  rw [fourRows,← mul_assoc]
  exact fun x hx => mul_mem_mul (d.sub hx) (by simp)

theorem Centers.lower (d : Centers X Z u t) : #X ≤ 2*#Z := by
  have sub : X ⊆ Z*({1,u⁻¹} : Finset G) := by
    intro x hx
    rcases d.cover _ hx with z|z
    · exact mem_mul.mpr ⟨_,z,1,by simp,mul_one _⟩
    · exact mem_mul.mpr ⟨_,z,u⁻¹,by simp,mul_inv_cancel_right _ _⟩
  have size : #({1,u⁻¹} : Finset G) ≤ 2 :=
    le_trans (card_insert_le _ _) (by simp)
  rw [mul_comm]
  exact le_trans (card_le_card sub) (le_trans card_mul_le (Nat.mul_le_mul_left _ size))

theorem Centers.upper (d : Centers X Z u t) : 2*#Z ≤ #(X*fourRows u t) := by
  have le : #Z ≤ #((X*fourRows u t) \ Z) := by
    apply card_le_card_of_injOn (·*t) (fun w hw => mem_sdiff.mpr ⟨d.row _ hw,d.apart _ hw⟩)
    exact fun _ _ _ _ eq => mul_right_cancel eq
  rw [card_sdiff_of_subset d.inside] at le
  have s := card_le_card d.inside
  omega

#print axioms ActiveIn.centers
#print axioms Centers.inside
#print axioms Centers.row
#print axioms Centers.lower
#print axioms Centers.upper

end Kourovka.«20.12»

/-!
## Color changes under a word of odd length

The error of a step counts all exits and all same-colored edges in
a fixed finite two-colored set. It is invariant under reversing the
step and subadditive along a word with the prescribed parity.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X Y Z A B K S : Finset G} {u s t : G} {d n : ℕ}

def defects (Y Z : Finset G) (s : G) (n : ℕ) :=
  Y.filter fun g => ¬(g*s ∈ Y ∧ ((g ∈ Z ↔ g*s ∈ Z) ↔ n%2 = 0))

theorem mem_defects {g : G} :
    g ∈ defects Y Z s n ↔ g ∈ Y ∧ ¬(g*s ∈ Y ∧ ((g ∈ Z ↔ g*s ∈ Z) ↔ n%2 = 0)) := mem_filter

theorem reverse_defects (Y Z : Finset G) (s : G) :
    #(defects Y Z s⁻¹ 1) ≤ #(defects Y Z s 1) := by
  have le : #(Y \ defects Y Z s 1) ≤ #(Y \ defects Y Z s⁻¹ 1) := by
    apply card_le_card_of_injOn (·*s)
    · intro g hg
      obtain ⟨gy,out⟩ := mem_sdiff.mp hg
      obtain ⟨hy,col⟩ := not_not.mp (fun no => out (mem_defects.mpr ⟨gy,no⟩))
      refine mem_sdiff.mpr ⟨hy,fun bad => (mem_defects.mp bad).2 ?_⟩
      rw [mul_inv_cancel_right]
      exact ⟨gy,by rwa [iff_comm (a := g*s ∈ Z) (b := g ∈ Z)]⟩
    · exact fun _ _ _ _ eq => mul_right_cancel eq
  have sub (t : G) : defects Y Z t 1 ⊆ Y := filter_subset _ _
  rw [card_sdiff_of_subset (sub s),card_sdiff_of_subset (sub s⁻¹)] at le
  have h := card_le_card (sub s)
  have k := card_le_card (sub s⁻¹)
  omega

theorem step_defects (Y Z : Finset G) (s t : G) (n : ℕ) :
    #(defects Y Z (s*t) (n+1)) ≤ #(defects Y Z s 1) + #(defects Y Z t n) := by
  let D := defects Y Z (s*t) (n+1)
  let E := defects Y Z s 1
  have le : #(D \ E) ≤ #(defects Y Z t n) := by
    apply card_le_card_of_injOn (·*s)
    · intro g hg
      obtain ⟨gd,off⟩ := mem_sdiff.mp hg
      obtain ⟨gy,bad⟩ := mem_defects.mp gd
      have h : g*s ∈ Y ∧ ((g ∈ Z ↔ g*s ∈ Z) ↔ 1%2 = 0) :=
        not_not.mp (fun no => off (mem_defects.mpr ⟨gy,no⟩))
      refine mem_defects.mpr ⟨h.1,?_⟩
      rintro ⟨v,l⟩
      rw [← mul_assoc] at bad
      have k := h.2
      have flip : ¬(g ∈ Z ↔ g*s ∈ Z) := fun eq => absurd (k.mp eq) (by decide)
      have opp : (n+1)%2 = 0 ↔ ¬ n%2 = 0 := by omega
      apply bad
      exact ⟨v,by rw [opp,← l]; clear *- flip; tauto⟩
    · exact fun _ _ _ _ eq => mul_right_cancel eq
  have base : #D ≤ #(D \ E) + #E := by
    rw [card_sdiff]
    have h : #(E ∩ D) ≤ #E := card_le_card inter_subset_left
    omega
  change #D ≤ #E + _
  omega

theorem word_defects (Y Z : Finset G) (w : List G)
    (h : ∀ s ∈ w, #(defects Y Z s 1) ≤ d) :
    #(defects Y Z w.prod w.length) ≤ w.length * d := by
  induction w with
  | nil =>
    have e : defects Y Z 1 0 = ∅ := by ext x; simp [mem_defects]
    simp [e]
  | cons s w ih =>
    rw [List.prod_cons,List.length_cons,Nat.succ_mul]
    exact le_trans (step_defects Y Z s w.prod w.length)
      (by rw [add_comm (w.length*d)]
          exact Nat.add_le_add (h _ (by simp)) (ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))))

theorem odd_defects (Y Z : Finset G) (w : List G) (rel : w.prod = 1) (odd : w.length%2 = 1)
    (h : ∀ s ∈ w, #(defects Y Z s 1) ≤ d) : #Y ≤ w.length * d := by
  have eq : defects Y Z w.prod w.length = Y := by
    ext g
    simp [mem_defects,rel,odd]
  simpa only [eq] using word_defects _ _ _ h

#print axioms mem_defects
#print axioms reverse_defects
#print axioms step_defects
#print axioms word_defects
#print axioms odd_defects

end Kourovka.«20.12»

/-!
## Odd relations force first-factor expansion

In the repeated marking let t be the ratio pointing to the second
row, and u the relative translation of the two markings. An arbitrary
odd relation in t and u forces growth of the four rows alone.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X Y Z B P C K : Finset G} {u s t : G}

theorem defect_bound (sub : X ⊆ Y)
    (safe : ∀ g ∈ K, g ∉ defects Y Z s 1 ∧ g*s ∈ B)
    (bad : ∀ g ∈ X, g ∈ defects Y Z s 1 → g*s ∈ B) :
    #(defects Y Z s 1) + #K ≤ (#Y - #X) + #B := by
  let D := defects Y Z s 1
  have le : #((D ∩ X) ∪ K) ≤ #B := by
    apply card_le_card_of_injOn (·*s)
    · intro g hg
      rcases mem_union.mp hg with hx|hk
      · obtain ⟨hd,hx⟩ := mem_inter.mp hx
        exact bad _ hx hd
      exact (safe _ hk).2
    exact fun _ _ _ _ eq => mul_right_cancel eq
  have dis : Disjoint (D ∩ X) K :=
    disjoint_left.mpr (fun _ hd hk => (safe _ hk).1 (mem_inter.mp hd).1)
  rw [card_union_of_disjoint dis] at le
  have lt : #(D \ X) ≤ #(Y \ X) :=
    card_le_card (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))
  rw [card_sdiff_of_subset sub,card_sdiff,inter_comm X D] at lt
  change #D + #K ≤ _
  omega

theorem four_in (X : Finset G) (u t : G) :
    X ⊆ X*fourRows u t ∧ (∀ g ∈ X, g*u ∈ X*fourRows u t) ∧
      ∀ g ∈ X, g*t ∈ X*fourRows u t := by
  have he (v : G) (hv : v ∈ ({1,u} : Finset G)) : v ∈ fourRows u t :=
    mem_mul.mpr ⟨_,hv,1,by simp,mul_one _⟩
  have e : t ∈ fourRows u t := mem_mul.mpr ⟨1,by simp,t,by simp,one_mul _⟩
  exact ⟨fun g hg => mem_mul.mpr ⟨_,hg,1,he _ (by simp),mul_one _⟩,
    fun g hg => mul_mem_mul hg (he _ (by simp)),fun g hg => mul_mem_mul hg e⟩

theorem Centers.first_defects (d : Centers X Z u t) :
    #(defects (X*fourRows u t) Z t 1) ≤ 2 * (#(X*fourRows u t) - #X) := by
  let Y := X*fourRows u t
  obtain ⟨sub,_,step⟩ := four_in X u t
  have le : #(defects Y Z t 1) + #Z ≤ (#Y - #X) + #(Y \ Z) := by
    apply defect_bound sub
    · intro g hg
      have h := d.row _ hg
      exact ⟨fun e => (mem_defects.mp e).2 ⟨h,by simp [hg,d.apart _ hg]⟩,
        mem_sdiff.mpr ⟨h,d.apart _ hg⟩⟩
    · intro g hg e
      have h := step g hg
      refine mem_sdiff.mpr ⟨h,?_⟩
      intro m
      have out : g ∉ Z := fun gZ => d.apart _ gZ m
      exact (mem_defects.mp e).2 ⟨h,by simp [m,out]⟩
  rw [card_sdiff_of_subset d.inside] at le
  have l := d.lower
  have f := card_le_card sub
  change #(defects Y Z t 1) ≤ 2*(#Y-#X)
  change #X ≤ #Y at f
  have c := card_le_card d.inside
  dsimp [Y] at le f ⊢
  omega

theorem Centers.second_defects (d : Centers X Z u t) :
    #(defects (X*fourRows u t) Z u 1) ≤ 2 * (#(X*fourRows u t) - #X) := by
  let Y := X*fourRows u t
  obtain ⟨sub,step,_⟩ := four_in X u t
  have le : #(defects Y Z u 1) + #(X \ Z) ≤ (#Y - #X) + #Z := by
    apply defect_bound sub
    · intro g hg
      obtain ⟨gx,off⟩ := mem_sdiff.mp hg
      have h := (d.cover _ gx).resolve_left off
      exact ⟨fun e => (mem_defects.mp e).2 ⟨step _ gx,by simp [off,h]⟩,h⟩
    · intro g hg e
      by_contra off
      have h := (d.cover _ hg).resolve_right off
      exact (mem_defects.mp e).2 ⟨step _ hg,by simp [off,h]⟩
  rw [card_sdiff] at le
  have v : #(Z ∩ X) ≤ #Z := card_le_card inter_subset_left
  have w : 2*#Z ≤ #Y := d.upper
  have f : #X ≤ #Y := card_le_card sub
  change #(defects Y Z u 1) ≤ 2*(#Y-#X)
  omega

#print axioms defect_bound
#print axioms four_in
#print axioms Centers.first_defects
#print axioms Centers.second_defects

def RowWord (u t : G) (w : List G) : Prop :=
  ∀ s ∈ w, s = t ∨ s = t⁻¹ ∨ s = u ∨ s = u⁻¹

theorem Centers.odd_growth (d : Centers X Z u t) {w : List G} (hw : RowWord u t w)
    (rel : w.prod = 1) (odd : w.length%2 = 1) :
    (2*w.length)*#X ≤ (2*w.length-1) * #(X*fourRows u t) := by
  let Y := X*fourRows u t
  have b : #Y ≤ w.length * (2 * (#Y - #X)) := by
    apply odd_defects _ Z w rel odd
    intro r hr
    rcases hw r hr with rfl|rfl|rfl|rfl
    · exact d.first_defects
    · exact le_trans (reverse_defects _ _ _) d.first_defects
    · exact d.second_defects
    · exact le_trans (reverse_defects _ _ _) d.second_defects
  change (2*w.length)*#X ≤ (2*w.length-1)*#Y
  rw [← mul_assoc,mul_comm w.length,Nat.mul_sub] at b
  rw [Nat.sub_mul,Nat.one_mul]
  have pos : 0 < w.length := by omega
  have le : #Y ≤ 2 * w.length * #Y := Nat.le_mul_of_pos_left _ (by omega)
  have base : #X ≤ #Y := card_le_card (four_in X u t).1
  have k := Nat.mul_le_mul_left (2*w.length) base
  omega

theorem ActiveIn.odd_growth (only : ActiveIn P C {1,u})
    (h2 : HasUniqueNProd 2 G) (hp : P.Nonempty) (hc : C.Nonempty)
    (h : Blocked P u t) {w : List G} (hw : RowWord u t w)
    (rel : w.prod = 1) (odd : w.length%2 = 1) (X : Finset G) :
    (2*w.length)*#X ≤ (2*w.length-1) * #(X*fourRows u t) := by
  obtain ⟨Z,d⟩ := only.centers h2 hp hc h X
  exact d.odd_growth hw rel odd

theorem ActiveIn.no_odd (only : ActiveIn P C {1,u})
    (h2 : HasUniqueNProd 2 G) (hp : P.Nonempty) (hc : C.Nonempty)
    (h : Blocked P u t) {H : Subgroup G} (one : u ∈ H) (two : t ∈ H)
    (amen : LeftFoelner H) {w : List G} (hw : RowWord u t w) (rel : w.prod = 1) :
    w.length%2 = 0 := by
  have sub : ∀ g ∈ fourRows u t, g ∈ H := by
    intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
    simp only [mem_insert,mem_singleton] at ha hb
    exact H.mul_mem (ha.elim (fun e => e.symm ▸ H.one_mem) (fun e => e.symm ▸ one))
      (hb.elim (fun e => e.symm ▸ H.one_mem) (fun e => e.symm ▸ two))
  by_contra ne
  obtain ⟨X,hx,_,lt⟩ := right_sample amen sub (2*w.length-1)
  have odd : w.length%2 = 1 := by omega
  rw [show 2*w.length-1+1 = 2*w.length by omega] at lt
  exact lt.not_ge (only.odd_growth h2 hp hc h hw rel odd X)

#print axioms Centers.odd_growth
#print axioms ActiveIn.odd_growth
#print axioms ActiveIn.no_odd

end Kourovka.«20.12»
