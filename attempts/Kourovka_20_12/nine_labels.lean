/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import action_cycles
public import word_separation

@[expose] public section

/-!
## A prescribed gap on the far side of the cut

Endpoint interpolation still permits a fixed right gap on the
whole product. This can exclude a prescribed last factor while
forcing a short progression in the prefix.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X P C : Finset G} {z t : G}

def EitherInside (P C : Finset G) (z t : G) : Prop :=
  ∀ p ∈ P, ∀ c ∈ C, UniqueMul P C p c → Interior P z p ∨ Interior (P*C) t (p*c)

theorem run_output_gap (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (ht : t ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (h : ∀ p ∈ P, Along P z p) :
    ∃ p ∈ P, ∃ c ∈ C, UniqueMul P C p c ∧ ¬ Interior P z p ∧ ¬ Interior (P*C) t (p*c) := by
  obtain ⟨p,ip,c,ic,u,g,_,r⟩ := run_double_gap h2 hz hz ht hp hc h
  exact ⟨p,ip,c,ic,u,g,r⟩

theorem EitherInside.left (hit : EitherInside P C z t) (X : Finset G) :
    EitherInside (X*P) C z t := by
  intro g hg c hc u
  obtain ⟨x,hx,p,hp,rfl⟩ := mem_mul.mp hg
  rcases hit p hp c hc (drop_multiplier hx u) with h|h
  · exact Or.inl (h.left hx)
  · right
    rw [mul_assoc,mul_assoc]
    exact h.left hx

theorem EitherInside.short (hit : EitherInside P C z t)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (ht : t ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) (hx : X.Nonempty) :
    ∃ x ∈ X, ∃ p ∈ P, ¬ Along (X*P) z (x*p) := by
  by_contra! all
  have long : ∀ g ∈ X*P, Along (X*P) z g := by
    intro g hg
    obtain ⟨x,hx',p,hp',rfl⟩ := mem_mul.mp hg
    exact all x hx' p hp'
  obtain ⟨p,mem,c,ch,u,edge,gap⟩ := run_output_gap h2 hz ht (hx.mul hp) hc long
  exact ((hit.left X) p mem c ch u).elim edge gap

theorem EitherInside.turn_list (hit : EitherInside P C z t)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (ht : t ≠ 1)
    (hp : P.Nonempty) (hc : C.Nonempty) : TurnList P z := by
  intro m hm X hx
  obtain ⟨x,hx',p,hp',out⟩ := hit.short h2 hz ht hp hc hx
  have step : StepAt (p*z^m*p⁻¹) z p :=
    ⟨m,hm,.inl (inv_mul_cancel_right _ _)⟩
  refine ⟨x,hx',_,mem_image_of_mem _ hp',?_⟩
  intro n hn
  by_contra ne
  exact out (step.along hp' ne hn)

#print axioms run_output_gap
#print axioms EitherInside.left
#print axioms EitherInside.short
#print axioms EitherInside.turn_list

end Kourovka.«20.12»

/-!
## Extracting a middle direction at the suffix cut

Use any direction that excludes the other available row on the
left of the entire product. The chosen row then supplies all its
required letters, independently of the number of suffixes.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {a b i j k m t s : G} {H : Subgroup G}

theorem required_inside (v : Required A B C a i) (w : Required A B C a j)
    (ht : t ∈ B*C) (u : UniqueMul A (B*C) a t) :
    Interior (B*C)⁻¹ (j*i⁻¹) t⁻¹ := by
  obtain ⟨c,hc,e⟩ := v.2 t ht u
  obtain ⟨d,hd,g⟩ := w.2 t ht u
  constructor
  · rw [← g,show (j*d)⁻¹*(j*i⁻¹) = (i*d)⁻¹ by group]
    exact inv_mem_inv (mul_mem_mul v.1 hd)
  · rw [← e,show (i*c)⁻¹*(j*i⁻¹)⁻¹ = (j*c)⁻¹ by group]
    exact inv_mem_inv (mul_mem_mul w.1 hc)

theorem suffix_alternative (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (v : Required A B C a i) (w : Required A B C a j)
    (hit : ∀ r ∈ B*C, UniqueMul A (B*C) b r →
      s*(b*r) ∈ A*(B*C) ∧ s⁻¹*(b*r) ∈ A*(B*C)) :
    EitherInside (B*C)⁻¹ A⁻¹ (j*i⁻¹) s := by
  intro g hg f hf uniq
  obtain ⟨t,ht,rfl⟩ := mem_inv.mp hg
  obtain ⟨z,hz,rfl⟩ := mem_inv.mp hf
  have u : UniqueMul A (B*C) z t := by
    intro r d hr hd e
    have p := uniq (inv_mem_inv hd) (inv_mem_inv hr)
      (by rw [← mul_inv_rev,← mul_inv_rev,e])
    exact ⟨inv_injective p.2,inv_injective p.1⟩
  rcases only z ⟨hz,t,ht,u⟩ with rfl|rfl
  · exact Or.inl (required_inside v w ht u)
  · right
    obtain ⟨l,r⟩ := hit t ht u
    unfold Interior
    rw [← mul_inv_rev,← mul_inv_rev]
    constructor
    · simpa only [mul_inv_rev,inv_inv] using inv_mem_inv r
    · simpa only [mul_inv_rev] using inv_mem_inv l

theorem suffix_turns (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (cb : #B = 3) (hc : C.Nonempty) (ha : a ∈ A) (hb : b ∈ A)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hk : k ∈ B) (hm : m ∈ B)
    (ra : Multiple A B (a*k)) (rb : Multiple A B (b*m))
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    TurnList (((B*C)⁻¹).image (· * j)) (i⁻¹*j) := by
  have v := collision_required bad cb ha hk ra hi ik
  have w := collision_required bad cb ha hk ra hj jk
  obtain ⟨s,hs,other⟩ := row_direction bad cb hb hm rb
  have nz : j*i⁻¹ ≠ 1 := fun e => ij (mul_inv_eq_one.mp e).symm
  have turn := (suffix_alternative only v w other).turn_list h2 nz hs
    ((show B.Nonempty from ⟨i,hi⟩).mul hc).inv (show A.Nonempty from ⟨a,ha⟩).inv
  simpa only [show j⁻¹*(j*i⁻¹)*j = i⁻¹*j by group] using turn.change j

theorem suffix_local (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (cb : #B = 3) (hc : C.Nonempty) (ha : a ∈ A) (hb : b ∈ A)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hk : k ∈ B) (hm : m ∈ B)
    (ra : Multiple A B (a*k)) (rb : Multiple A B (b*m))
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ratios : ∀ g ∈ B, ∀ h ∈ B, g⁻¹*h ∈ H) (last : ∀ g ∈ C, g ∈ H) :
    LocalTurns H (i⁻¹*j) := by
  refine ⟨_,?_,suffix_turns h2 bad cb hc ha hb only hk hm ra rb hi hj ij ik jk⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp ht
  obtain ⟨d,hd,c,ch,rfl⟩ := mem_mul.mp hv
  rw [mul_inv_rev,mul_assoc]
  exact H.mul_mem (H.inv_mem (last _ ch)) (ratios _ hd _ hj)

#print axioms required_inside
#print axioms suffix_alternative
#print axioms suffix_turns
#print axioms suffix_local

end Kourovka.«20.12»

/-!
## All three middle directions when there is a third double

At either central row the marked letter must be the third one
unless one of the two cuts already supplies the desired direction.
With that letter fixed at both rows use the ratio of the marks.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {a b e p q r i j k l m : G} {H : Subgroup G}

theorem LocalTurns.conjugate (h : LocalTurns H i) (hj : j ∈ H) :
    LocalTurns H (j⁻¹*i*j) := by
  obtain ⟨L,sub,h⟩ := h
  refine ⟨_,?_,h.change j⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact H.mul_mem (sub _ hx) hj

theorem LocalTurns.inverse (h : LocalTurns H i) : LocalTurns H i⁻¹ := by
  obtain ⟨L,sub,h⟩ := h
  obtain ⟨K,_,p,f⟩ := (show SmallTurns H i (#L) from ⟨L,le_rfl,sub,h⟩).inv
  exact ⟨K,p,f⟩

omit [Group G] [DecidableEq G] in
theorem rest_pair (cb : #B = 3) (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hl : l ∈ B) (hm : m ∈ B) (lm : l ≠ m) (lk : l ≠ k) (mk : m ≠ k) :
    (l = i ∧ m = j) ∨ (l = j ∧ m = i) := by
  classical
  have names := name_three cb hi hj hk ij ik jk
  rw [names,mem_insert,mem_insert,mem_singleton] at hl hm
  grind only

theorem Marking.row_multiple (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (ca : #A = 4) (ha : a ∈ A) : ∃ i ∈ B, Multiple A B (a*i) := by
  rw [← d.partition ca] at ha
  rcases mem_union.mp ha with h|h
  · obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp h
    exact ⟨_,hi,e.symm ▸ d.first.multiple bad⟩
  · obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp h
    exact ⟨_,hi,e.symm ▸ d.second.multiple bad⟩

theorem Marking.leaf_axis (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (va : Available A B C a) (ra : Multiple A B (a*k))
    (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ratios : ∀ g ∈ B, ∀ h ∈ B, g⁻¹*h ∈ H) (last : ∀ g ∈ C, g ∈ H) :
    LocalTurns H (i⁻¹*j) := by
  obtain ⟨v,w,vw,vv,vw'⟩ := two_available h2 bad ca cb hc
  have other : ∃ b, Available A B C b ∧ a ≠ b := by
    by_cases av : a = v
    · exact ⟨_,vw',by rwa [av]⟩
    · exact ⟨_,vv,av⟩
  obtain ⟨b,vb,ab⟩ := other
  obtain ⟨m,hm,rb⟩ := d.row_multiple bad ca vb.1
  exact suffix_local h2 bad cb hc va.1 vb.1 (d.extra_available bad ca cb mr rp rq va vb ab)
    hk hm ra rb hi hj ij ik jk ratios last

#print axioms LocalTurns.conjugate
#print axioms LocalTurns.inverse
#print axioms rest_pair
#print axioms Marking.row_multiple
#print axioms Marking.leaf_axis

theorem Marking.center_axis (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (bp : b ∈ rowSet A B p) (br : b ∈ rowSet A B r)
    (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ratios : ∀ g ∈ B, ∀ h ∈ B, g⁻¹*h ∈ H) (last : ∀ g ∈ C, g ∈ H) :
    b*k = p ∨ LocalTurns H (i⁻¹*j) := by
  obtain ⟨a,ba,pa⟩ := pair_from_member d.left bp
  have ap : a ∈ rowSet A B p := by simp [pa]
  obtain ⟨ha,l,hl,al⟩ := mem_rowSet.mp ap
  obtain ⟨hb,m,hm,bm⟩ := mem_rowSet.mp bp
  have lm : l ≠ m := by
    rintro rfl
    exact ba (mul_right_cancel (bm.trans al.symm))
  by_cases mk : m = k
  · exact Or.inl (by rwa [← mk])
  right
  by_cases lk : l = k
  · subst l
    have va := d.available_off_extra h2 bad ca cb hc mr rp rq ha
      (fun ar => rp (one_intersection h2 bad cb hc ba br ar bp ap))
    exact d.leaf_axis h2 bad ca cb hc mr rp rq va (al.symm ▸ d.first.multiple bad)
      hi hj hk ij ik jk ratios last
  have pair : Uses A B p i ∧ Uses A B p j := by
    have vl : Uses A B p l := ⟨hl,a,ha,al⟩
    have vm : Uses A B p m := ⟨hm,b,hb,bm⟩
    rcases rest_pair cb hi hj hk ij ik jk hl hm lm lk mk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨vl,vm⟩
    · exact ⟨vm,vl⟩
  have sub := ratios i hi
  have shift := d.induced_shift h2 bad ca cb hc mr rp rq sub
  obtain ⟨L,_,mem,turn⟩ := d.eight_turns h2 bad ca cb hc pair.1 pair.2 ij sub shift
  exact ⟨L,mem,turn⟩

theorem Marking.three_axes (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ratios : ∀ g ∈ B, ∀ h ∈ B, g⁻¹*h ∈ H) (last : ∀ g ∈ C, g ∈ H) :
    LocalTurns H ((i⁻¹*j)^2) := by
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb hi hj ij
  obtain ⟨b,bp,br⟩ := d.symm.crosses h2 bad ca cb hc mr rq
  obtain ⟨e,eq,er⟩ := d.crosses h2 bad ca cb hc mr rp
  rcases d.center_axis h2 bad ca cb hc mr rp rq bp br hi hj hk ij ki.symm kj.symm
      ratios last with bk|axis
  case inr => exact axis.power 2 (by decide)
  rcases d.symm.center_axis h2 bad ca cb hc mr rq rp eq er hi hj hk ij ki.symm kj.symm
      ratios last with ek|axis
  case inr => exact axis.power 2 (by decide)
  obtain ⟨_,l,hl,bl⟩ := mem_rowSet.mp br
  obtain ⟨_,m,hm,em⟩ := mem_rowSet.mp er
  have be : b ≠ e := fun h => disjoint_left.mp d.disjoint bp (h.symm ▸ eq)
  have lm : l ≠ m := by
    rintro rfl
    exact be (mul_right_cancel (bl.trans em.symm))
  have lk : l ≠ k := by rintro rfl;exact rp (bl.symm.trans bk)
  have mk : m ≠ k := by rintro rfl;exact rq (em.symm.trans ek)
  have shift := d.induced_shift h2 bad ca cb hc mr rp rq (ratios i hi)
  have turn := (d.relative_square h2 bad ca cb hc ratios shift).conjugate (ratios _ hk _ hl)
  have e1 : p⁻¹*q = k⁻¹*l*m⁻¹*k := by
    rw [← bk,← ek,show e = b*l*m⁻¹ by rw [bl,← em,mul_inv_cancel_right]]
    group
  have e2 : (k⁻¹*l)⁻¹*(p⁻¹*q)^2*(k⁻¹*l) = (m⁻¹*l)^2 := by
    rw [e1,pow_two,pow_two]
    group
  rw [e2] at turn
  rcases rest_pair cb hi hj hk ij ki.symm kj.symm hl hm lm lk mk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [← inv_pow,mul_inv_rev,inv_inv] using turn.inverse
  · exact turn

#print axioms Marking.center_axis
#print axioms Marking.three_axes

end Kourovka.«20.12»

/-!
## Localizing the suffix argument to the middle subgroup

Choose a nonempty coset of the last set and translate it into the
subgroup. Badness persists there. The first grid still has three
different repeated labels, regardless of the new active pairs.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {p q r u v i j : G} {H : Subgroup G}

theorem Marking.prefix_subgroup (d : Marking A B C p q)
    (ca : #A = 4) (ratios : ∀ g ∈ B, ∀ h ∈ B, g⁻¹*h ∈ H) (shift : p⁻¹*q ∈ H) :
    ∀ w ∈ A*B, p⁻¹*w ∈ H := by
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hw
  rw [← d.partition ca] at ha
  rcases mem_union.mp ha with h|h
  · obtain ⟨_,t,ht,e⟩ := mem_rowSet.mp h
    rw [← e,show (a*t)⁻¹*(a*b) = t⁻¹*b by group]
    exact ratios _ ht _ hb
  · obtain ⟨_,t,ht,e⟩ := mem_rowSet.mp h
    rw [show p⁻¹*(a*b) = (p⁻¹*q)*(t⁻¹*b) by rw [← e];group]
    exact H.mul_mem shift (ratios _ ht _ hb)

theorem last_restriction (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (sub : ∀ w ∈ A*B, p⁻¹*w ∈ H) :
    ∃ F : Finset G, F.Nonempty ∧ (∀ f ∈ F, f ∈ H) ∧ ¬ Triple A B F := by
  classical
  obtain ⟨c,hc⟩ := hc
  let Y := move 1 c C
  have moved : ¬ Triple A B Y := by
    simpa [move,Y] using move_bad bad 1 1 1 c
  have one : (1 : G) ∈ Y := mem_move.mpr ⟨c,hc,by simp⟩
  refine ⟨Y.filter (· ∈ H),⟨1,mem_filter.mpr ⟨one,H.one_mem⟩⟩,
    fun _ h => (mem_filter.mp h).2,?_⟩
  rintro ⟨a,aa,b,bb,z,zz,un⟩
  obtain ⟨hz,mem⟩ := mem_filter.mp zz
  apply moved
  refine ⟨a,aa,b,bb,z,hz,?_⟩
  intro v hv w hw t ht e
  have k := H.mul_mem (H.inv_mem (sub _ (mul_mem_mul hv hw)))
    (H.mul_mem (sub _ (mul_mem_mul aa bb)) mem)
  rw [mul_assoc p⁻¹ (a*b) z,← e,← mul_assoc p⁻¹ (v*w) t,inv_mul_cancel_left] at k
  exact un _ hv _ hw _ (mem_filter.mpr ⟨ht,k⟩) e

theorem third_multiple (mp : Multiple A B p) (mq : Multiple A B q) (mr : Multiple A B r)
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (u v : G) :
    ∃ w, Multiple A B w ∧ w ≠ u ∧ w ≠ v := by
  by_cases p' : p ≠ u ∧ p ≠ v
  · exact ⟨_,mp,p'⟩
  by_cases q' : q ≠ u ∧ q ≠ v
  · exact ⟨_,mq,q'⟩
  exact ⟨_,mr,by grind only⟩

theorem Marking.cross_turns (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ratios : ∀ g ∈ B, ∀ h ∈ B, g⁻¹*h ∈ H) :
    LocalTurns H ((i⁻¹*j)^2) := by
  have shift := d.induced_shift h2 bad ca cb hc mr rp rq (ratios i hi)
  obtain ⟨F,hf,last,fail⟩ := last_restriction bad hc (d.prefix_subgroup ca ratios shift)
  obtain ⟨a,b,e⟩ := marking_exists h2 fail ca cb hf
  obtain ⟨w,mw,wa,wb⟩ := third_multiple (d.first.multiple bad) (d.second.multiple bad)
    mr d.ne rp rq a b
  exact e.three_axes h2 fail ca cb hf mw wa wb hi hj ij ratios last

#print axioms Marking.prefix_subgroup
#print axioms last_restriction
#print axioms third_multiple
#print axioms Marking.cross_turns

end Kourovka.«20.12»

/-!
## Commensurator tests for every letter pair
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G]
variable {A B C : Finset G} {p q r i j k : G} {π : G →* D}

theorem Marking.cross_beyond (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (letters : B = {i,j,k}) (ij : i ≠ j)
    (amen : LeftFoelner π.ker) :
    Beyond (π (i⁻¹*j)) (π (i⁻¹*k)) := by
  classical
  intro h
  let M := powerGroup (π (i⁻¹*j))
  let H := M.comap π
  have sub (a : G) (ha : a ∈ B) : i⁻¹*a ∈ H := by
    rw [letters,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · rw [inv_mul_cancel];exact H.one_mem
    · exact powerGroup_self _
    · exact h
  have all (a : G) (ha : a ∈ B) (b : G) (hb : b ∈ B) : a⁻¹*b ∈ H := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      H.mul_mem (H.inv_mem (sub _ ha)) (sub _ hb)
  have turn := d.cross_turns h2 bad ca cb hc mr rp rq (by simp [letters] : i ∈ B)
    (by simp [letters] : j ∈ B) ij all
  have ne := positive_power_ne h2 (show i⁻¹*j ≠ 1 from fun e => ij (inv_mul_eq_one.mp e))
    (show 0 < 2 by decide)
  obtain ⟨w,hw,no⟩ := turn.escapes_commensurator h2 ne amen
  apply no
  rw [map_pow]
  exact power_base (show π w ∈ M from hw) _

omit [Group G] in
theorem three_distinct (cb : #B = 3) (letters : B = {i,j,k}) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have small (a b : G) : #({a,b} : Finset G) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  rw [letters] at cb
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [insert_idem] at cb
    have := small i k
    omega
  · rintro rfl
    rw [insert_comm,insert_eq_of_mem (mem_singleton_self i)] at cb
    have := small j i
    omega
  · rintro rfl
    rw [insert_eq_of_mem (mem_singleton_self j)] at cb
    have := small i j
    omega

theorem Marking.all_beyond (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (letters : B = {i,j,k}) (amen : LeftFoelner π.ker) :
    Beyond (π (i⁻¹*j)) (π (i⁻¹*k)) ∧
    Beyond (π (i⁻¹*k)) (π (i⁻¹*j)) ∧
    Beyond ((π (i⁻¹*j))⁻¹ * π (i⁻¹*k)) (π (i⁻¹*k)) := by
  obtain ⟨ij,ik,jk⟩ := three_distinct cb letters
  have e : B = {i,k,j} := by rw [letters];ext a;simp only [mem_insert,mem_singleton];tauto
  have l : B = {j,k,i} := by rw [letters];ext a;simp only [mem_insert,mem_singleton];tauto
  refine ⟨d.cross_beyond h2 bad ca cb hc mr rp rq letters ij amen,
    d.cross_beyond h2 bad ca cb hc mr rp rq e ik amen,?_⟩
  have f := (d.cross_beyond h2 bad ca cb hc mr rp rq l jk amen).shear.flip
  rw [← map_inv,← map_mul,show (i⁻¹*j)⁻¹*(i⁻¹*k) = j⁻¹*k by group]
  rw [← map_inv,← map_mul,← map_inv,show ((j⁻¹*k)⁻¹*(j⁻¹*i))⁻¹ = i⁻¹*k by group] at f
  exact f

omit [DecidableEq G] in
theorem avoid_short {u : Alphabet} (f : Alphabet →* D)
    (one : Beyond (f wx) (f wy)) (two : Beyond (f wy) (f wx))
    (three : Beyond ((f wx)⁻¹*f wy) (f wy)) (shift : (f u)^2 ≠ 1) :
    Avoids f (shortList u) := by
  have v : Beyond (f (wx⁻¹*wy)) (f wy) := by rw [map_mul,map_inv];exact three
  unfold shortList
  refine ((Avoids.join ?_ (firstList_ok f one)).join (secondList_ok f two)).join
    (diagonalList_ok f v)
  simp only [Avoids,List.forall_mem_cons,map_mul,map_inv,map_pow]
  exact ⟨shift,three.infinite (by decide),three.flip.twice (by decide) 1,by simp⟩

#print axioms Marking.cross_beyond
#print axioms three_distinct
#print axioms Marking.all_beyond
#print axioms avoid_short

end Kourovka.«20.12»

/-!
## All nine prefixes survive a homomorphism with amenable kernel

The kernel checks the complete pair table in the free group. If a
pair were identified in the target, the rotated word would be one of
the excluded relators, even if the target contains torsion.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C : Finset G} {p q r i j k t : G} {π : G →* D} {z : Alphabet}

theorem Multiple.translate (mr : Multiple A B r) (a b : G) :
    Multiple (move a b A) (move b 1 B) (a*r) := by
  obtain ⟨x,hx,y,hy,v,hv,w,hw,xv,e,g⟩ := mr
  refine ⟨_,mem_move.mpr ⟨_,hx,rfl⟩,_,mem_move.mpr ⟨_,hy,rfl⟩,
    _,mem_move.mpr ⟨_,hv,rfl⟩,_,mem_move.mpr ⟨_,hw,rfl⟩,?_,?_,?_⟩
  · intro t
    exact xv (mul_left_cancel (mul_right_cancel t))
  · rw [← e];group
  · rw [← g];group

theorem protected_grid (d : Marking A B C 1 p)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (r1 : r ≠ 1) (rp : r ≠ p)
    (f : Alphabet →* G) (hx : f wx ≠ 1) (hz : f z ≠ 1)
    (ea : (alphabetA z wu).image f = A) (eb : alphabetB.image f = B)
    (eu : f wu = p) (ez : z ∈ alphabetB)
    (one : Beyond (π (f wx)) (π (f wy))) (two : Beyond (π (f wy)) (π (f wx)))
    (three : Beyond ((π (f wx))⁻¹*π (f wy)) (π (f wy))) (shift : (π p)^2 ≠ 1)
    (table : ∀ s t, s ∈ halfGrid wx → t ∈ halfGrid z → s ≠ 1 → t ≠ 1 →
      Protected z (s*t⁻¹)) :
    #((A*B).image π) = 9 := by
  obtain ⟨h,g⟩ := marked_rows d f hx hz ea eb eu ez
  obtain ⟨s,hs,sn,e⟩ := half_intersection f eb h (d.symm.crosses h2 bad ca cb hc mr rp) r1
  obtain ⟨t,ht,tn,a⟩ := half_intersection f eb g (d.crosses h2 bad ca cb hc mr r1) rp
  rw [one_mul] at e
  have hu : f (s*t⁻¹) = p := by rw [map_mul,map_inv,e,← a,mul_inv_cancel_right]
  have er : (alphabetA z (s*t⁻¹)).image f = A := by
    rw [← ea]
    simp [alphabetA,hu,eu]
  have size := card_image_le (s := alphabetA z (s*t⁻¹)) (f := f)
  rw [er,ca] at size
  have avoid : Avoids (π.comp f) (shortList (s*t⁻¹)) :=
    avoid_short _ one two three (by rw [MonoidHom.comp_apply,hu];exact shift)
  have count := (table s t hs ht sn tn).count size avoid
  rw [show (sheet z (s*t⁻¹)).image (π.comp f) = (A*B).image π by
    rw [← er,← eb,← image_mul,image_image];rfl] at count
  exact count

#print axioms Multiple.translate
#print axioms protected_grid

theorem Marking.image_table (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (ep : LettersAt A B p i j) (eq : LettersAt A B q i t)
    (letters : B = {i,j,k}) (choice : z = wx ∧ t = j ∨ z = wy ∧ t = k)
    (amen : LeftFoelner π.ker)
    (table : ∀ s t, s ∈ halfGrid wx → t ∈ halfGrid z → s ≠ 1 → t ≠ 1 →
      Protected z (s*t⁻¹)) :
    #((A*B).image π) = 9 := by
  obtain ⟨f,fx,fy,fu,_⟩ := alphabet_lift (H := ⊤) (x := i⁻¹*j) (y := i⁻¹*k) (u := p⁻¹*q)
    (Subgroup.mem_top _) (Subgroup.mem_top _) (Subgroup.mem_top _)
  have fz : f z = i⁻¹*t := by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have ez : z ∈ alphabetB := by
    rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [alphabetB]
  have hx : f wx ≠ 1 := by rw [fx]; exact fun e => ep.ne (inv_mul_eq_one.mp e)
  have hz : f z ≠ 1 := by rw [fz]; exact fun e => eq.ne (inv_mul_eq_one.mp e)
  have ea : (alphabetA z wu).image f = move p⁻¹ i⁻¹ A := by
    rw [d.relative_rows ca ep eq]
    simp only [alphabetA,image_insert,image_singleton,map_one,map_inv,map_mul,fx,fz,fu]
  have eb : alphabetB.image f = move i⁻¹ 1 B := by simp [alphabetB,move,letters,fx,fy]
  have norm := d.move_to p⁻¹ i⁻¹ 1 1
  simp only [inv_one,mul_one,inv_mul_cancel] at norm
  obtain ⟨one,two,three⟩ := d.all_beyond h2 bad ca cb hc mr rp rq letters amen
  rw [← image_move_card π p⁻¹ 1 (A*B),← move_mul p⁻¹ i⁻¹ 1 A B]
  exact protected_grid norm h2 (move_bad bad _ _ _ _) (by rw [move_card,ca]) (by rw [move_card,cb])
    (hc.image _) (mr.translate _ _) (fun e => rp (inv_mul_eq_one.mp e).symm)
    (fun e => rq (mul_left_cancel e)) f hx hz ea eb fu ez
    (by rwa [fx,fy]) (by rwa [fx,fy]) (by rwa [fx,fy])
    (d.relative_infinite h2 bad ca cb hc amen (by decide)) table

theorem Marking.image_nine (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (amen : LeftFoelner π.ker) :
    #((A*B).image π) = 9 := by
  obtain ⟨i,j,k,t,letters,ep,eq,choice⟩ := d.frame cb
  rcases choice with h|h
  · exact d.image_table h2 bad ca cb hc mr rp rq ep eq letters
      (.inl ⟨rfl,h⟩) amen protected_x
  · exact d.image_table h2 bad ca cb hc mr rp rq ep eq letters
      (.inr ⟨rfl,h⟩) amen protected_y

#print axioms Marking.image_table
#print axioms Marking.image_nine

theorem identity_amenable (G : Type*) [Group G] [DecidableEq G] :
    LeftFoelner (MonoidHom.id G).ker := by
  intro K n
  refine ⟨{1},singleton_nonempty _,?_⟩
  have one (x : (MonoidHom.id G).ker) : x = 1 := by
    apply Subtype.ext
    exact MonoidHom.mem_ker.mp x.property
  have h : #(K * {1}) ≤ 1 := card_le_one.mpr fun x _ y _ => (one x).trans (one y).symm
  have k := Nat.mul_le_mul_left n h
  rw [card_singleton]
  omega

theorem Marking.prefix_injective (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (mr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (amen : LeftFoelner π.ker) :
    Set.InjOn π (A*B : Finset G) := by
  have n : #(A*B) = 9 := by
    simpa using d.image_nine h2 bad ca cb hc mr rp rq (identity_amenable G)
  exact card_image_iff.mp ((d.image_nine h2 bad ca cb hc mr rp rq amen).trans n.symm)

#print axioms identity_amenable
#print axioms Marking.prefix_injective

end Kourovka.«20.12»
