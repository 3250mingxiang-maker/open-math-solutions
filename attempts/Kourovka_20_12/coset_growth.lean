/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relative_powers

@[expose] public section

/-!
## Mutual transport of powers

Two cyclic subgroups which each have a nonzero power of the other
in their commensurator have powers that commute.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {a b z : G} {m n k l r s : ℕ}

omit [DecidableEq G] in
theorem PowerRatio.pow (h : PowerRatio z a m n) (r : ℕ) :
    PowerRatio z (a^r) (m^r) (n^r) := by
  induction r with
  | zero => simp [PowerRatio]
  | succ r ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact ih.mul h

omit [DecidableEq G] in
theorem PowerRatio.base (h : PowerRatio z a m n) (r : ℕ) :
    PowerRatio (z^r) a m n := by
  have e := h.scale r
  unfold PowerRatio at e ⊢
  rwa [Nat.mul_comm m r,Nat.mul_comm n r,pow_mul,pow_mul] at e

theorem PowerRatio.compare (h : PowerRatio z a m n) (g : PowerRatio z a k l)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) : n*k = l*m := by
  have t := g.scale m
  rw [Nat.mul_comm k m] at t
  exact (h.scale k).unique t h2 hz

theorem PowerRatio.atOne (h : PowerRatio z z m n)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) : m = n :=
  (h.unique (g := .inl (by group)) h2 hz).symm

theorem crossed_pow_eq (hm : 0 < m) (hn : 0 < n) (diff : k ≠ l)
    (eq : n^k*m^l = n^l*m^k) : m = n := by
  have aux {i j : ℕ} (less : i < j) (e : n^i*m^j = n^j*m^i) : m = n := by
    have w : m^(j-i) = n^(j-i) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n^i*m^i from Nat.mul_pos
        (Nat.pow_pos hn) (Nat.pow_pos hm))
      calc
        n^i*m^i*m^(j-i) = n^i*m^j := by rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le less.le]
        _ = n^j*m^i := e
        _ = n^i*m^i*n^(j-i) := by rw [Nat.mul_right_comm,← pow_add,Nat.add_sub_of_le less.le]
    exact Nat.pow_left_injective (by omega : j-i ≠ 0) w
  rcases Nat.lt_or_gt_of_ne diff with lt|lt
  · exact aux lt eq
  · exact aux lt eq.symm

theorem PowerRatio.balance (h : PowerRatio z a m n) (g : PowerRatio a z k l)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    m = n ∨ k = l := by
  have id : PowerRatio z z 1 1 := .inl (by simp)
  rcases g with yes|rev
  · by_cases same : k = l
    · exact .inr same
    have x := (h.pow k).mul id
    have y := id.mul (h.pow l)
    rw [yes,Nat.mul_one,Nat.mul_one] at x
    rw [Nat.one_mul,Nat.one_mul] at y
    exact .inl (crossed_pow_eq hm hn same (x.compare y h2 hz))
  · have x := ((h.pow k).mul id).mul (h.pow l)
    rw [rev,inv_mul_cancel_right,Nat.mul_one,Nat.mul_one,← pow_add,← pow_add] at x
    exact .inl (Nat.pow_left_injective (by omega : k+l ≠ 0) (x.atOne h2 hz))

#print axioms PowerRatio.pow
#print axioms PowerRatio.base
#print axioms PowerRatio.compare
#print axioms PowerRatio.atOne
#print axioms crossed_pow_eq
#print axioms PowerRatio.balance

def CommutePowers (a b : G) : Prop := ∃ r : ℕ, 0 < r ∧ Commute (a^r) (b^r)

omit [DecidableEq G] in
theorem raise_commute (h : Commute (a^r) (b^s)) (hr : 0 < r) (hs : 0 < s) :
    CommutePowers a b := by
  refine ⟨r*s,Nat.mul_pos hr hs,?_⟩
  have e := (h.pow_left s).pow_right r
  rwa [← pow_mul,← pow_mul,Nat.mul_comm s r] at e

omit [DecidableEq G] in
theorem PowerRatio.commutes (h : PowerRatio z a m m) : Commute (z^m) (a^2) := by
  rw [pow_two]
  exact (Preserves.square (show Preserves (z^m) a from h)).symm

theorem mutual_commutes (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (hr : 0 < r) (hs : 0 < s)
    (az : a^r ∈ powerGroup z) (za : z^s ∈ powerGroup a) :
    CommutePowers z a := by
  obtain ⟨m,n,hm,hn,v⟩ := mem_powerGroup.mp az
  obtain ⟨k,l,hk,_,w⟩ := mem_powerGroup.mp za
  have g := v.base s
  have f := w.base r
  rcases g.balance f h2 (positive_power_ne h2 hz hs) (by omega) (by omega) (by omega) with e|e
  · subst n
    have c := g.commutes
    rw [← pow_mul,← pow_mul] at c
    exact raise_commute c (Nat.mul_pos hs (by omega)) (Nat.mul_pos hr (by omega))
  · subst l
    have c := f.commutes.symm
    rw [← pow_mul,← pow_mul] at c
    exact raise_commute c (Nat.mul_pos hs (by omega)) (Nat.mul_pos hr (by omega))

#print axioms raise_commute
#print axioms PowerRatio.commutes
#print axioms mutual_commutes

end Kourovka.«20.12»

/-!
## An infinite ray for the interior condition

If all unique first coordinates lie in the interior of their right
progressions, a pair of short progressions yields an unbounded orbit.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {P C S : Finset G} {z p q : G}

theorem uniform_exponent {V : Finset (G × G)}
    (h : ∀ t ∈ V, CommutePowers t.1 t.2) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ t ∈ V, Commute (t.1^m) (t.2^m) := by
  induction V using Finset.induction_on with
  | empty => exact ⟨2,le_rfl,by simp⟩
  | @insert t V _ ih =>
    obtain ⟨m,hm,cm⟩ := ih (fun s hs => h s (mem_insert_of_mem hs))
    obtain ⟨n,hn,cn⟩ := h t (mem_insert_self _ _)
    refine ⟨m*n,le_trans hm (Nat.le_mul_of_pos_right _ hn),?_⟩
    intro s hs
    rcases mem_insert.mp hs with e|v
    · subst s
      rw [Nat.mul_comm,pow_mul,pow_mul]
      exact (cn.pow_left m).pow_right m
    · rw [pow_mul,pow_mul]
      exact ((cm s v).pow_left n).pow_right n

theorem Inside.noncommuting (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty) (hc : C.Nonempty) :
    ∃ p ∈ P, ∃ q ∈ P, ¬ Along P z p ∧ ¬ Along P z q ∧
      ¬ CommutePowers (p*z*p⁻¹) (q*z*q⁻¹) := by
  classical
  by_contra! all
  let V := (P.filter (fun p => ¬ Along P z p)).image fun p => p*z*p⁻¹
  have each : ∀ t ∈ V ×ˢ V, CommutePowers t.1 t.2 := by
    intro t ht
    obtain ⟨a,b⟩ := mem_product.mp ht
    obtain ⟨p,hp,e⟩ := mem_image.mp a
    obtain ⟨q,hq,f⟩ := mem_image.mp b
    obtain ⟨hp,l⟩ := mem_filter.mp hp
    obtain ⟨hq,r⟩ := mem_filter.mp hq
    rw [← e,← f]
    exact all p hp q hq l r
  obtain ⟨m,hm,cm⟩ := uniform_exponent each
  have com : CommutingSet (V.image (·^m)) := by
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact cm (u,v) (mk_mem_product hu hv)
  obtain ⟨p,hp',short,out⟩ := hit.no_commuting h2 hz hp hc com
  have pv : p*z*p⁻¹ ∈ V :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hp',short⟩)
  exact out _ (mem_image_of_mem (·^m) pv) ⟨m,hm,.inl (by rw [conj_pow,inv_mul_cancel_right])⟩

omit [DecidableEq G] in
theorem transfer_ray {n : ℕ} (h : (p⁻¹*q)*z^n*(p⁻¹*q)⁻¹ ∈ powerGroup z) :
    (q*z*q⁻¹)^n ∈ powerGroup (p*z*p⁻¹) := by
  have v := transport_conj h p 1
  rw [pow_one,pow_one] at v
  rwa [conj_pow,show q*z^n*q⁻¹ = p*((p⁻¹*q)*z^n*(p⁻¹*q)⁻¹)*p⁻¹ by group]

theorem Inside.skew (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty) (hc : C.Nonempty) :
    ∃ p ∈ P, ∃ q ∈ P, ¬ Along P z p ∧ ¬ Along P z q ∧
      ∀ n : ℕ, 0 < n → (p⁻¹*q)*z^n*(p⁻¹*q)⁻¹ ∉ powerGroup z := by
  obtain ⟨p,l,q,r,sp,sq,out⟩ := hit.noncommuting h2 hz hp hc
  by_cases first : ∀ n : ℕ, 0 < n → (p⁻¹*q)*z^n*(p⁻¹*q)⁻¹ ∉ powerGroup z
  · exact ⟨p,l,q,r,sp,sq,first⟩
  push Not at first
  obtain ⟨n,hn,h⟩ := first
  refine ⟨q,r,p,l,sq,sp,?_⟩
  intro m hm g
  have ne : p*z*p⁻¹ ≠ 1 := fun e => hz (mul_left_cancel
    (show p*z = p*1 by rw [mul_one];exact mul_inv_eq_one.mp e))
  exact out (mutual_commutes h2 ne hn hm (transfer_ray h) (transfer_ray g))

theorem Inside.infinite_index (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty) (hc : C.Nonempty) :
    ∃ p ∈ P, ∃ q ∈ P, ∀ V : Finset G, ∃ k : ℕ, k ≤ #V ∧
      ¬ covered (powerGroup z) V ((p⁻¹*q)*z^k) := by
  obtain ⟨p,l,q,r,_,_,escape⟩ := hit.skew h2 hz hp hc
  exact ⟨p,l,q,r,ray_escapes escape⟩

#print axioms uniform_exponent
#print axioms Inside.noncommuting
#print axioms transfer_ray
#print axioms Inside.skew
#print axioms Inside.infinite_index

end Kourovka.«20.12»

/-!
## After two paddings every active prefix is interior

Start with at most two possible boundary prefixes, both through
one row. If a boundary prefix survives two steps, following predecessors
forces an inverse pair of shifts. Applying the inverse yields a third
boundary prefix.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P S : Finset G} {a p q r z i j : G}

/-- Under forward stability a two-element family, each of whose members
has a predecessor, cannot survive the second padding. -/
theorem inside_after_two (h2 : HasUniqueNProd 2 G) (h1 : (1 : G) ∈ S)
    (stable : ∀ v ∈ P, ∀ c ∈ C, EdgePair z P C v c → ∀ x ∈ S, x*v ∈ P)
    (back : ∀ v ∈ P, ∀ c ∈ C, EdgePair z P C v c → ∃ x ∈ S, x ≠ 1 ∧ x⁻¹*v ∈ P)
    (two : ∀ v ∈ P, ∀ c ∈ C, EdgePair z P C v c → v = q ∨ v = r) :
    Inside (S^2*P) C z := by
  intro v hv c hc u
  by_contra out
  have full : EdgePair z (S^2*P) C v c := ⟨u,out⟩
  obtain ⟨vp,ev⟩ := edge_stays h1 stable 2 hv hc full
  have rest : ∀ w ∈ P, v ≠ w → EdgePair z P C w c →
      ∀ t ∈ P, w ≠ t → EdgePair z P C t c → t = v := by
    intro w hw vw ew t ht wt et
    have l := two _ vp _ hc ev
    have m := two _ hw _ hc ew
    have n := two _ ht _ hc et
    grind only
  have drop (x : G) (hx : x ∈ S) (w : G) (e : x*w = v) :
      EdgePair z (S*P) C w c := by
    have f := full
    rw [pow_two,mul_assoc,← e] at f
    exact EdgePair.drop hx f
  have sub : P ⊆ S*P := fun w hw => mem_mul.mpr ⟨1,h1,w,hw,one_mul _⟩
  obtain ⟨x,hx,x1,wP⟩ := back _ vp _ hc ev
  let w := x⁻¹*v
  have vw : v ≠ w := by
    intro e
    have xeq : x*v = v := (congrArg (x*·) e).trans (mul_inv_cancel_left x v)
    exact x1 (mul_right_cancel (xeq.trans (one_mul _).symm))
  have ew1 := drop x hx w (mul_inv_cancel_left x v)
  have ew := ew1.restrict sub
  obtain ⟨y,hy,y1,tp⟩ := back w wP _ hc ew
  have et : EdgePair z P C (y⁻¹*w) c :=
    EdgePair.drop hy (by rw [mul_inv_cancel_left]; exact ew1)
  have wt : w ≠ y⁻¹*w := fun e => y1 (mul_right_cancel (show y*w = 1*w by
    rw [one_mul];exact (congrArg (y*·) e).trans (mul_inv_cancel_left y w)))
  have tv := rest w wP vw ew _ tp wt et
  have yx : y = x⁻¹ := mul_right_cancel (show y*v = x⁻¹*v from
    (congrArg (y*·) tv.symm).trans (mul_inv_cancel_left y w))
  have xp := stable _ vp _ hc ev x hx
  have ex := (drop y hy (x*v) (by rw [yx,inv_mul_cancel_left])).restrict sub
  have wx : w ≠ x*v := by
    intro e
    have xx : x⁻¹ = x := mul_right_cancel e
    exact nontrivial_square h2 x1 (by simpa only [xx] using inv_mul_cancel x)
  have eq := rest w wP vw ew _ xp wx ex
  exact x1 (mul_right_cancel (eq.trans (one_mul _).symm))

def rowShifts (A : Finset G) (a : G) := A.image (fun b => b*a⁻¹)

theorem id_shift (ha : a ∈ A) : (1 : G) ∈ rowShifts A a :=
  mem_image.mpr ⟨a,ha,mul_inv_cancel _⟩

theorem row_two_pads (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ha : a ∈ A)
    (via : ∀ v ∈ A*B, ∀ c ∈ C, EdgePair z (A*B) C v c → a ∈ rowSet A B v)
    (two : ∀ v ∈ A*B, ∀ c ∈ C, EdgePair z (A*B) C v c → v = q ∨ v = r) :
    Inside ((rowShifts A a)^2*(A*B)) C z := by
  apply inside_after_two h2 (id_shift ha) _ _ two
  · intro v hv c hc u t ht
    obtain ⟨_,b,hb,rfl⟩ := mem_rowSet.mp (via _ hv _ hc u)
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    rw [mul_assoc,inv_mul_cancel_left]
    exact mul_mem_mul hw hb
  · intro v hv c hc u
    obtain ⟨_,b,hb,rfl⟩ := mem_rowSet.mp (via _ hv _ hc u)
    obtain ⟨w,hw,k,hk,aw,e⟩ := (multiple_left bad hv hc u.1).other
    refine ⟨w*a⁻¹,mem_image.mpr ⟨w,hw,rfl⟩,fun eq => aw (mul_inv_eq_one.mp eq).symm,?_⟩
    rw [← e,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
    exact mul_mem_mul ha hk

#print axioms inside_after_two
#print axioms id_shift
#print axioms row_two_pads

theorem Marking.two_pads (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ip : Interior (A*B) z p) :
    ∃ a ∈ A, Inside ((rowShifts A a)^2*(A*B)) C z := by
  obtain ⟨a,ha,via⟩ := d.pivot h2 bad ca cb hc
  have ne {v c : G} (h : EdgePair z (A*B) C v c) : v ≠ p := fun e => h.2 (e.symm ▸ ip)
  have hit : ∀ v ∈ A*B, ∀ c ∈ C, EdgePair z (A*B) C v c → a ∈ rowSet A B v :=
    fun v hv _ hh h => via _ (multiple_left bad hv hh h.1) (ne h)
  refine ⟨a,rowSet_subset ha,?_⟩
  by_cases extra : ∃ r, Multiple A B r ∧ r ≠ p ∧ r ≠ q
  · obtain ⟨r,hr,rp,rq⟩ := extra
    apply row_two_pads (q := q) (r := r) h2 bad (rowSet_subset ha) hit
    intro v hv c hh h
    exact or_iff_not_imp_left.mpr fun vq =>
      d.unique_extra h2 bad ca cb hc (multiple_left bad hv hh h.1) (ne h) vq hr rp rq
  · apply row_two_pads (q := q) (r := q) h2 bad (rowSet_subset ha) hit
    intro v hv c hh h
    left
    by_contra vq
    exact extra ⟨v,multiple_left bad hv hh h.1,ne h,vq⟩

#print axioms Marking.two_pads

end Kourovka.«20.12»

/-!
## Infinite index for each marked ratio

No assumption that the middle group commensurates the ratio.
The witness is the difference of two elements of a bounded product.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P : Finset G} {p q z a b i j : G} {H : Subgroup G}

/-- For use in any subgroup containing both of the first factors. -/
theorem pad_mem (left : ∀ g ∈ A, g ∈ H) (right : ∀ g ∈ B, g ∈ H)
    (ha : a ∈ A) : ∀ g ∈ (rowShifts A a)^2*(A*B), g ∈ H := by
  have sub : ∀ g ∈ rowShifts A a, g ∈ H := by
    intro g hg
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    exact H.mul_mem (left b hb) (H.inv_mem (left a ha))
  intro g hg
  rw [pow_two] at hg
  obtain ⟨t,ht,w,hw,rfl⟩ := mem_mul.mp hg
  obtain ⟨l,hl,r,hr,rfl⟩ := mem_mul.mp ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hw
  exact H.mul_mem (H.mul_mem (sub _ hl) (sub _ hr)) (H.mul_mem (left _ hx) (right _ hy))

theorem Marking.skew (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ip : Interior (A*B) z p) (hz : z ≠ 1) :
    ∃ a ∈ A, ∃ v ∈ (rowShifts A a)^2*(A*B), ∃ w ∈ (rowShifts A a)^2*(A*B),
      ∀ n : ℕ, 0 < n → (v⁻¹*w)*z^n*(v⁻¹*w)⁻¹ ∉ powerGroup z := by
  obtain ⟨a,ha,hit⟩ := d.two_pads h2 bad ca cb hc ip
  have ne : ((rowShifts A a)^2*(A*B)).Nonempty :=
    (show ((rowShifts A a)^2).Nonempty from ⟨1,keep_one (id_shift ha) 2⟩).mul ⟨p,d.first.1⟩
  obtain ⟨v,hv,w,hw,_,_,out⟩ := hit.skew h2 hz ne hc
  exact ⟨a,ha,v,hv,w,hw,out⟩

/-- The cyclic commensurator misses an infinite ray of distinct right
cosets inside H, including when the two marked letter pairs differ. -/
theorem Marking.infinite_index (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j)
    (left : ∀ g ∈ A, g ∈ H) (right : ∀ g ∈ B, g ∈ H) :
    ∃ u ∈ H, ∀ V : Finset G, ∃ k : ℕ, k ≤ #V ∧ u*(i⁻¹*j)^k ∈ H ∧
      ¬ covered (powerGroup (i⁻¹*j)) V (u*(i⁻¹*j)^k) := by
  have hz : i⁻¹*j ≠ 1 := fun e => ij (inv_mul_eq_one.mp e)
  obtain ⟨a,ha,v,hv,w,hw,esc⟩ := d.skew h2 bad ca cb hc (pi.interior pj) hz
  have sub := pad_mem left right ha
  have vu := H.mul_mem (H.inv_mem (sub v hv)) (sub w hw)
  refine ⟨_,vu,fun V => ?_⟩
  obtain ⟨k,hk,out⟩ := ray_escapes esc V
  exact ⟨k,hk,H.mul_mem vu (H.pow_mem (H.mul_mem (H.inv_mem (right i pi.1)) (right j pj.1)) k),out⟩

/-- All finite covers by right cosets fail, even with arbitrary
representatives in the ambient group and no index bound. -/
theorem Marking.no_cover (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j)
    (left : ∀ g ∈ A, g ∈ H) (right : ∀ g ∈ B, g ∈ H)
    (V : Finset G) : ¬ ∀ g ∈ H, covered (powerGroup (i⁻¹*j)) V g := by
  intro cov
  obtain ⟨_,_,ray⟩ := d.infinite_index h2 bad ca cb hc pi pj ij left right
  obtain ⟨k,_,hg,out⟩ := ray V
  exact out (cov _ hg)

#print axioms pad_mem
#print axioms Marking.skew
#print axioms Marking.infinite_index
#print axioms Marking.no_cover

end Kourovka.«20.12»

/-!
## Counting the progressions lost on deletion

For a finite family of shifts, count the occupied cyclic left cosets,
retaining the choice of shift. Each coset has an exit. Deleting an
isolated point empties at least one coset.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {P C X Y S : Finset G} {x y s z : G}

def progression (s x : G) : Set G := {y | ∃ n : ℤ, x*s^n = y}

omit [DecidableEq G] in
theorem progression_mem (s x : G) : x ∈ progression s x :=
  ⟨0,by simp⟩

omit [DecidableEq G] in
theorem progression_next (s x : G) : progression s (x*s) = progression s x := by
  ext y
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨1+k,by rw [zpow_add,zpow_one,mul_assoc]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k-1,by rw [mul_assoc,show s*s^(k-1) = s^(1+(k-1)) by rw [zpow_add,zpow_one],show (1 : ℤ)+(k-1) = k by omega]⟩

noncomputable def occupied (S X : Finset G) : Finset (G × Set G) := by
  classical
  exact (S ×ˢ X).image fun t => (t.1,progression t.1 t.2)

theorem mem_occupied {t : G × Set G} :
    t ∈ occupied S X ↔ t.1 ∈ S ∧ ∃ x ∈ X, progression t.1 x = t.2 := by
  classical
  unfold occupied
  constructor
  · intro h
    obtain ⟨⟨s,x⟩,ht,rfl⟩ := mem_image.mp h
    exact ⟨(mem_product.mp ht).1,x,(mem_product.mp ht).2,rfl⟩
  · rintro ⟨hs,x,hx,e⟩
    exact mem_image.mpr ⟨(t.1,x),mk_mem_product hs hx,by simp [e]⟩

theorem occupied_exit (h2 : HasUniqueNProd 2 G) (ne : (1 : G) ∉ S) :
    #(occupied S X) ≤ #S * #((X*S) \ X) := by
  classical
  have sub : occupied S X ⊆ occupied S ((X*S) \ X) := by
    intro t ht
    obtain ⟨hs,x,hx,e⟩ := mem_occupied.mp ht
    let F := X.filter (fun y => progression t.1 y = t.2)
    have nf : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    have ns : t.1 ≠ 1 := fun eq => ne (eq ▸ hs)
    obtain ⟨y,hy,out⟩ := shift_exit h2 ns nf
    obtain ⟨h,g⟩ := mem_filter.mp hy
    have k := (progression_next t.1 y).trans g
    exact mem_occupied.mpr ⟨hs,y*t.1,mem_sdiff.mpr ⟨mul_mem_mul h hs,
      fun r => out (mem_filter.mpr ⟨r,k⟩)⟩,k⟩
  apply le_trans (card_le_card sub)
  unfold occupied
  exact le_trans card_image_le (by rw [card_product])

def Isolates (S : Finset G) : Prop :=
  ∀ X : Finset G, X.Nonempty → ∃ x ∈ X, ∃ s ∈ S, ∀ n : ℤ, x*s^n ∈ X → n = 0

theorem Isolates.count (h : Isolates S) (hx : X.Nonempty) :
    #X + #S ≤ #(occupied S X) + 1 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨x,hx,s,hs,iso⟩ := h X hx
    have le := card_erase_add_one hx
    rcases (X.erase x).eq_empty_or_nonempty with emp|rem
    · rw [emp,card_empty] at le
      have b : #S ≤ #(occupied S X) := by
        apply card_le_card_of_injOn (fun t => (t,progression t x))
        · exact fun _ ht => mem_occupied.mpr ⟨ht,x,hx,rfl⟩
        · exact fun _ _ _ _ e => congrArg Prod.fst e
      omega
    · have old := ih _ (erase_ssubset hx) rem
      have lt : occupied S (X.erase x) ⊂ occupied S X := by
        constructor
        · intro t ht
          obtain ⟨u,y,hy,e⟩ := mem_occupied.mp ht
          exact mem_occupied.mpr ⟨u,y,(mem_erase.mp hy).2,e⟩
        intro sub
        have k : (s,progression s x) ∈ occupied S X := mem_occupied.mpr ⟨hs,x,hx,rfl⟩
        obtain ⟨_,y,hy,e⟩ := mem_occupied.mp (sub k)
        change progression s y = progression s x at e
        have yp : y ∈ progression s x := by rw [← e]; exact progression_mem _ _
        obtain ⟨n,hn⟩ := yp
        have zero := iso n (by rw [hn];exact (mem_erase.mp hy).2)
        rw [zero,zpow_zero,mul_one] at hn
        exact (mem_erase.mp hy).1 hn.symm
      have := card_lt_card lt
      omega

theorem Isolates.expansion (h : Isolates S) (h2 : HasUniqueNProd 2 G)
    (ne : (1 : G) ∉ S) (hx : X.Nonempty) : #X + #S ≤ #S * #((X*S) \ X) + 1 :=
  le_trans (h.count hx) (Nat.add_le_add_right (occupied_exit h2 ne) 1)

#print axioms progression_mem
#print axioms progression_next
#print axioms mem_occupied
#print axioms occupied_exit
#print axioms Isolates.count
#print axioms Isolates.expansion

end Kourovka.«20.12»

/-!
## Nonamenability from the conjugates of a single power

An explicit finite set inside the normal closure has a uniform
expansion bound. The Følner conclusion refers to the subgroup itself.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {P C X S : Finset G} {z : G} {m : ℕ} {N : Subgroup G}

theorem Isolates.strong (h : Isolates S) (h2 : HasUniqueNProd 2 G)
    (ne : (1 : G) ∉ S) (hx : X.Nonempty) :
    (#S+1)*#X ≤ #S * #(X * insert 1 S) := by
  have b := h.expansion h2 ne hx
  obtain ⟨_,_,s,hs,_⟩ := h _ hx
  have pos := card_pos.mpr (show S.Nonempty from ⟨s,hs⟩)
  have u : X * insert 1 S = ((X*S) \ X) ∪ X := by
    rw [show insert (1 : G) S = ({1} : Finset G) ∪ S by simp,mul_union,
      show X*({1} : Finset G) = X from mul_one X,sdiff_union_self_eq_union,union_comm]
  rw [u,card_union_of_disjoint sdiff_disjoint,Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

/-- Lift a finite test in a subgroup and invert its Følner set. -/
theorem right_sample (amen : LeftFoelner N) (sub : ∀ s ∈ S, s ∈ N) (r : ℕ) :
    ∃ X : Finset G, X.Nonempty ∧ (∀ x ∈ X, x ∈ N) ∧ r * #(X*S) < (r+1) * #X := by
  classical
  let K : Finset N := (S⁻¹).subtype (· ∈ N)
  have eq : K.image N.subtype = S⁻¹ := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
      exact mem_subtype.mp hg
    · intro hx
      obtain ⟨s,hs,rfl⟩ := mem_inv.mp hx
      exact mem_image.mpr ⟨⟨s⁻¹,N.inv_mem (sub s hs)⟩,mem_subtype.mpr (inv_mem_inv hs),rfl⟩
  obtain ⟨T,ht,b⟩ := amen K r
  have inj : Function.Injective N.subtype := N.subtype_injective
  rw [← card_image_of_injective (K*T) inj,← card_image_of_injective T inj,
    image_mul,eq] at b
  refine ⟨(T.image N.subtype)⁻¹,(ht.image _).inv,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_inv.mp hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact N.inv_mem a.property
  rwa [← card_inv ((T.image N.subtype)⁻¹*S),mul_inv_rev,inv_inv,card_inv]

theorem Isolates.nonamenable (h : Isolates S) (h2 : HasUniqueNProd 2 G)
    (ne : (1 : G) ∉ S) (sub : ∀ s ∈ S, s ∈ N) : ¬ LeftFoelner N := by
  intro amen
  have keep : ∀ s ∈ insert 1 S, s ∈ N := by
    intro s hs
    rcases mem_insert.mp hs with rfl|u
    · exact N.one_mem
    · exact sub s u
  obtain ⟨X,hx,_,lt⟩ := right_sample amen keep #S
  exact Nat.not_lt_of_ge (h.strong h2 ne hx) lt

#print axioms Isolates.strong
#print axioms right_sample
#print axioms Isolates.nonamenable

/-- All conjugates of a fixed power contributed by short progressions. -/
noncomputable def turns (P : Finset G) (z : G) (m : ℕ) : Finset G := by
  classical
  exact (P.filter fun p => ¬ Along P z p).image (fun p => p*z^m*p⁻¹)

theorem mem_turns {s : G} :
    s ∈ turns P z m ↔ ∃ p ∈ P, ¬ Along P z p ∧ p*z^m*p⁻¹ = s := by
  classical
  simp only [turns,mem_image,mem_filter,and_assoc]

theorem turns_out (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hm : 0 < m) :
    (1 : G) ∉ turns P z m := by
  intro h
  obtain ⟨p,_,_,e⟩ := mem_turns.mp h
  exact positive_power_ne h2 hz hm
    (mul_left_cancel ((mul_inv_eq_one.mp e).trans (mul_one _).symm))

theorem Inside.isolates (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty)
    (hc : C.Nonempty) (hm : 2 ≤ m) : Isolates (turns P z m) := by
  intro X hx
  obtain ⟨x,hx',p,hp',out⟩ := short_translate h2 hz hp hc hit hx
  have step : StepAt (p*z^m*p⁻¹) z p :=
    ⟨m,hm,.inl (inv_mul_cancel_right _ _)⟩
  refine ⟨x,hx',_,mem_turns.mpr ⟨p,hp',fun h => out (h.left hx'),rfl⟩,?_⟩
  intro n hn
  by_contra ne
  exact out (step.along hp' ne hn)

theorem Inside.nonamenable (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty)
    (hc : C.Nonempty) (hm : 0 < m)
    (sub : ∀ p ∈ P, ¬ Along P z p → p*z^m*p⁻¹ ∈ N) :
    ¬ LeftFoelner N := by
  have iso := hit.isolates h2 hz hp hc (show 2 ≤ m*2 by omega)
  apply iso.nonamenable h2 (turns_out h2 hz (by omega))
  intro s hs
  obtain ⟨p,hp,short,rfl⟩ := mem_turns.mp hs
  simpa only [conj_pow,pow_mul] using N.pow_mem (sub p hp short) 2

#print axioms mem_turns
#print axioms turns_out
#print axioms Inside.isolates
#print axioms Inside.nonamenable

end Kourovka.«20.12»

/-!
## Normal subgroups and marked letters

For every positive power of every marked ratio, the normal closure
in the subgroup generated by the first two factors is nonamenable.
The obstruction already lives on a bounded collection of conjugates.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {P A B C : Finset G} {z p q i j : G} {m : ℕ} {N H : Subgroup G}

theorem turns_card (P : Finset G) (z : G) (m : ℕ) : #(turns P z m) ≤ #P := by
  classical
  unfold turns
  exact le_trans card_image_le (card_le_card (filter_subset _ _))

/-- A uniform bound independent of the last factor and the exponent.
The numerical constant uses only the original cell counts. -/
theorem Marking.isolates (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j) (hm : 2 ≤ m) :
    ∃ a ∈ A, ∃ S : Finset G, #S ≤ 192 ∧ (1 : G) ∉ S ∧ Isolates S ∧
      ∀ s ∈ S, ∃ v ∈ (rowShifts A a)^2*(A*B), v*(i⁻¹*j)^m*v⁻¹ = s := by
  obtain ⟨a,ha,hit⟩ := d.two_pads h2 bad ca cb hc (pi.interior pj)
  have hz : i⁻¹*j ≠ 1 := fun e => ij (inv_mul_eq_one.mp e)
  let W := (rowShifts A a)^2*(A*B)
  have ne : W.Nonempty :=
    (show ((rowShifts A a)^2).Nonempty from ⟨1,keep_one (id_shift ha) 2⟩).mul ⟨p,d.first.1⟩
  have size : #W ≤ 192 := by
    have r : #(rowShifts A a) ≤ 4 := le_trans card_image_le ca.le
    have t : #((rowShifts A a)^2) ≤ 4^2 :=
      le_trans card_pow_le (Nat.pow_le_pow_left r _)
    exact le_trans card_mul_le (Nat.mul_le_mul t (le_trans card_mul_le (Nat.mul_le_mul ca.le cb.le)))
  refine ⟨a,ha,turns W (i⁻¹*j) m,le_trans (turns_card _ _ _) size,
    turns_out h2 hz (by omega),hit.isolates h2 hz ne hc hm,?_⟩
  intro s hs
  obtain ⟨v,hv,_,e⟩ := mem_turns.mp hs
  exact ⟨v,hv,e⟩

theorem Marking.power_nonamenable (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j) (hm : 0 < m)
    (left : ∀ g ∈ A, g ∈ H) (right : ∀ g ∈ B, g ∈ H)
    (incl : ∀ v ∈ H, v*(i⁻¹*j)^m*v⁻¹ ∈ N) :
    ¬ LeftFoelner N := by
  obtain ⟨a,ha,S,_,out,iso,rep⟩ := d.isolates h2 bad ca cb hc pi pj ij
    (show 2 ≤ m*2 by omega)
  apply iso.nonamenable h2 out
  intro s hs
  obtain ⟨v,hv,rfl⟩ := rep s hs
  simpa only [conj_pow,pow_mul] using N.pow_mem (incl v (pad_mem left right ha _ hv)) 2

theorem Marking.normal_quotient (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (pi : Uses A B p i) (pj : Uses A B p j) (ij : i ≠ j) (hm : 0 < m)
    (left : ∀ g ∈ A, g ∈ H) (right : ∀ g ∈ B, g ∈ H)
    (norm : ∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) (amen : LeftFoelner N) :
    (i⁻¹*j)^m ∉ N := by
  intro h
  exact d.power_nonamenable h2 bad ca cb hc pi pj ij hm left right
    (fun v hv => norm v hv _ h) amen

/-- With two middle letters no extra padding is needed. -/
theorem binary_power_nonamenable (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (cb : #B ≤ 2) (hc : C.Nonempty)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) (hm : 0 < m)
    (incl : ∀ v ∈ A*B, v*(i⁻¹*j)^m*v⁻¹ ∈ N) : ¬ LeftFoelner N := by
  have hz : i⁻¹*j ≠ 1 := fun e => ij (inv_mul_eq_one.mp e)
  exact (binary_inside bad cb hi hj).nonamenable h2 hz (ha.mul ⟨i,hi⟩) hc hm
    (fun v hv _ => incl v hv)

#print axioms turns_card
#print axioms Marking.isolates
#print axioms Marking.power_nonamenable
#print axioms Marking.normal_quotient
#print axioms binary_power_nonamenable

end Kourovka.«20.12»
