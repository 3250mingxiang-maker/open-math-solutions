/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import pad_checks
public import nine_labels
public import outside_actions
public import free_pairing

@[expose] public section

/-!
## Isolation on the opposite side of an interior cut

Given an interior direction in P, complete progressions on the other
side. Uniqueness of the interpolated triple forbids both neighbors in P.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {P C X A B L : Finset G} {p q z a i j : G} {m : ℕ}

theorem Inside.opposite_short (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty)
    (hc : C.Nonempty) (hx : X.Nonempty) :
    ∃ x ∈ X, ∃ w ∈ C⁻¹, ¬ Along (X*C⁻¹) z (x*w) := by
  by_contra! long
  have all : ∀ v ∈ X*C⁻¹, Along (X*C⁻¹) z v := by
    intro v hv
    obtain ⟨x,xx,w,hw,rfl⟩ := mem_mul.mp hv
    exact long _ xx _ hw
  obtain ⟨D,cover,place⟩ := place_all (Subset.refl _) all
  obtain ⟨s,hs⟩ := hx.mul hc.inv
  obtain ⟨t,ht,_⟩ := (place s hs).hit
  obtain ⟨d,hd,b,hb,e,he,uniq⟩ := cover.triple h2 hz ⟨t,ht⟩ hp.inv
  have db : UniqueMul D {1,z} d b := by
    intro r l hr hl eq
    have f := uniq _ hr _ hl _ he (by rw [eq])
    exact ⟨f.1,f.2.1⟩
  obtain ⟨x,xx,w,hw,ex⟩ := mem_mul.mp (cover.boundary hz hd hb db).1
  obtain ⟨p,pp,rfl⟩ := mem_inv.mp he
  obtain ⟨c,cc,rfl⟩ := mem_inv.mp hw
  have u : UniqueMul P C p c := by
    intro a v ha hv eq
    obtain ⟨r,hr,l,hl,eqr⟩ := (place _ (mul_mem_mul xx (inv_mem_inv hv))).hit
    have h : r*l*a⁻¹ = d*b*p⁻¹ := by
      rw [eqr,← ex,mul_assoc,mul_assoc,← mul_inv_rev,← mul_inv_rev,eq]
    obtain ⟨f,g,h'⟩ := uniq _ hr _ hl _ (inv_mem_inv ha) h
    exact ⟨inv_injective h',inv_injective (mul_left_cancel (eqr.symm.trans
      (by rw [f,g];exact ex.symm)))⟩
  obtain ⟨l,r⟩ := hit p pp c cc u
  rcases mem_insert.mp hb with b1|bz
  · rw [b1] at uniq
    exact hz (uniq _ hd _ (show z ∈ ({1,z} : Finset G) by simp) _
      (inv_mem_inv l) (by group)).2.1
  rw [mem_singleton.mp bz] at uniq
  exact hz (uniq _ hd _ (show (1 : G) ∈ ({1,z} : Finset G) by simp) _
    (inv_mem_inv r) (by group)).2.1.symm

theorem Inside.opposite_isolates (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty)
    (hc : C.Nonempty) (hm : 2 ≤ m) : Isolates (turns C⁻¹ z m) := by
  intro X hx
  obtain ⟨x,hx',p,hp',out⟩ := hit.opposite_short h2 hz hp hc hx
  have step : StepAt (p*z^m*p⁻¹) z p := ⟨m,hm,.inl (inv_mul_cancel_right _ _)⟩
  refine ⟨x,hx',_,mem_turns.mpr ⟨p,hp',fun h => out (h.left hx'),rfl⟩,?_⟩
  intro n hn
  by_contra ne
  exact out (step.along hp' ne hn)

theorem Inside.opposite_turns (hit : Inside P C z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (hp : P.Nonempty)
    (hc : C.Nonempty) : ∃ L ⊆ C⁻¹, (∀ w ∈ L, ¬ Along C⁻¹ z w) ∧ TurnList L z := by
  classical
  refine ⟨(C⁻¹).filter fun p => ¬ Along C⁻¹ z p,filter_subset _ _,
    fun _ h => (mem_filter.mp h).2,?_⟩
  exact fun _ hm => hit.opposite_isolates h2 hz hp hc hm

theorem Marking.last_turns (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ip : Interior (A*B) z p) (hz : z ≠ 1) :
    ∃ L ⊆ C⁻¹, (∀ w ∈ L, ¬ Along C⁻¹ z w) ∧ TurnList L z := by
  obtain ⟨a,ha,hit⟩ := d.two_pads h2 bad ca cb hc ip
  exact hit.opposite_turns h2 hz
    ((show ((rowShifts A a)^2).Nonempty from ⟨1,keep_one (id_shift ha) 2⟩).mul ⟨p,d.first.1⟩) hc

theorem last_turns_of_row (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : a ∈ A) (hb : B.Nonempty) (hc : C.Nonempty) (ij : i ≠ j)
    (via : ∀ p, Active A B C p → a ∉ rowSet A B p → Uses A B p i ∧ Uses A B p j) :
    ∃ L ⊆ C⁻¹, (∀ w ∈ L, ¬ Along C⁻¹ (i⁻¹*j) w) ∧ TurnList L (i⁻¹*j) := by
  have hit := row_pads_letters h2 bad ha via
  apply hit.opposite_turns h2 (fun e => ij (inv_mul_eq_one.mp e)) _ hc
  exact (show ((rowShifts A a)^(#B*#B)).Nonempty from ⟨1,keep_one (id_shift ha) _⟩).mul
    ((show A.Nonempty from ⟨_,ha⟩).mul hb)

#print axioms Inside.opposite_short
#print axioms Inside.opposite_isolates
#print axioms Inside.opposite_turns
#print axioms Marking.last_turns
#print axioms last_turns_of_row

end Kourovka.«20.12»

/-!
## An infinite ray from two specified conjugating elements

An edge on a commensurator walk provides two members of the given
finite list. Their quotient works for all powers in the image.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G]
variable {L P C A B : Finset G} {z p q i j : G} {π : G →* D} {H J : Subgroup G}

theorem TurnList.skew_image (t : TurnList L z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (amen : LeftFoelner π.ker) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ n : ℕ, 0 < n →
      π (a⁻¹*b)*(π z)^n*(π (a⁻¹*b))⁻¹ ∉ powerGroup (π z) := by
  classical
  obtain ⟨m,hm,_,w,_,step⟩ :=
    (t 2 le_rfl).coset_walk h2 (conjugates_out h2 hz (by decide)) amen
  obtain ⟨h0,out⟩ := step 0 (by omega)
  have h1 := (step 1 (by omega)).1
  obtain ⟨x,hx,ex⟩ := mem_image.mp h0
  obtain ⟨y,hy,ey⟩ := mem_image.mp h1
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  refine ⟨a,ha,b,hb,fun n hn h => out ⟨n,hn,?_⟩⟩
  change w 1 ^ n ∈ powerGroup (w 0)
  rw [← ey,← ex]
  simp only [map_mul,map_inv,map_pow] at h ⊢
  apply transfer_ray
  have c := power_base ((powerGroup (π z)).pow_mem h 2) 2
  rw [conj_pow,← pow_mul,Nat.mul_comm n 2,pow_mul] at c
  exact c

theorem TurnList.no_finite_cover (t : TurnList L z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (amen : LeftFoelner π.ker)
    (sub : ∀ a ∈ L, a ∈ H) (zh : z ∈ H)
    (inM : ∀ g ∈ J, π g ∈ powerGroup (π z))
    (V : Finset G) (cov : ∀ g ∈ H, covered J V g) : False := by
  classical
  obtain ⟨a,ha,b,hb,e⟩ := t.skew_image h2 hz amen
  obtain ⟨k,_,out⟩ := ray_escapes e (V.image π)
  obtain ⟨v,hv,r⟩ := cov _ (H.mul_mem (H.mul_mem (H.inv_mem (sub _ ha)) (sub _ hb))
    (H.pow_mem zh k))
  exact out ⟨π v,mem_image_of_mem _ hv,by simpa only [map_mul,map_inv,map_pow] using inM _ r⟩

theorem Marking.last_ray (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ip : Interior (A*B) z p) (hz : z ≠ 1) (amen : LeftFoelner π.ker) :
    ∃ c ∈ C, ∃ e ∈ C, ¬ Along C⁻¹ z c⁻¹ ∧ ¬ Along C⁻¹ z e⁻¹ ∧
      ∀ n : ℕ, 0 < n → π (c*e⁻¹)*(π z)^n*(π (c*e⁻¹))⁻¹ ∉ powerGroup (π z) := by
  obtain ⟨L,sub,short,t⟩ := d.last_turns h2 bad ca cb hc ip hz
  obtain ⟨a,ha,b,hb,r⟩ := t.skew_image h2 hz amen
  obtain ⟨c,hc',rfl⟩ := mem_inv.mp (sub ha)
  obtain ⟨e,he,rfl⟩ := mem_inv.mp (sub hb)
  rw [inv_inv] at r
  exact ⟨c,hc',e,he,short _ ha,short _ hb,r⟩

theorem Marking.first_ray (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ip : Interior (A*B) z p) (hz : z ≠ 1) (amen : LeftFoelner π.ker)
    (ra : ∀ a ∈ A, a ∈ H) (rb : ∀ b ∈ B, b ∈ H) :
    ∃ g ∈ H, ∀ n : ℕ, 0 < n → π g*(π z)^n*(π g)⁻¹ ∉ powerGroup (π z) := by
  obtain ⟨a,ha,hit⟩ := d.two_pads h2 bad ca cb hc ip
  have np := (show ((rowShifts A a)^2).Nonempty from ⟨1,keep_one (id_shift ha) 2⟩).mul
    (show (A*B).Nonempty from ⟨p,d.first.1⟩)
  obtain ⟨L,sub,t⟩ := hit.short_list h2 hz np hc
  obtain ⟨v,hv,w,hw,r⟩ := t.skew_image h2 hz amen
  have inc := pad_mem ra rb ha
  exact ⟨_,H.mul_mem (H.inv_mem (inc _ (sub hv))) (inc _ (sub hw)),r⟩

#print axioms TurnList.skew_image
#print axioms TurnList.no_finite_cover
#print axioms Marking.last_ray
#print axioms Marking.first_ray

end Kourovka.«20.12»

/-!
## All power transports excluded at both marked generators in case 85
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {J H : Subgroup G}
variable {x y u v w z p q : G} {π : G →* D} {V : Finset G}

def extendBy (J : Subgroup G) (u : G) := Subgroup.closure ((J : Set G) ∪ {u})

theorem extends_sub (J : Subgroup G) (u : G) : J ≤ extendBy J u :=
  fun _ h => Subgroup.subset_closure (.inl h)

theorem extends_gen (J : Subgroup G) (u : G) : u ∈ extendBy J u :=
  Subgroup.subset_closure (.inr (by simp))

theorem covered_extend (idx : u ∈ J ∨ DoubleStep J u) :
    ∃ V : Finset G, ∀ a ∈ extendBy J u, covered J V a := by
  classical
  refine ⟨{1,u},?_⟩
  intro a ha
  have step : a ∈ J ∨ a*u⁻¹ ∈ J := by
    rcases idx with mem|d
    · have sub : extendBy J u ≤ J := (Subgroup.closure_le J).mpr (by
        rw [Set.union_subset_iff]
        exact ⟨fun _ h => h,Set.singleton_subset_iff.mpr mem⟩)
      exact .inl (sub ha)
    exact d.cover _ ha
  rcases step with h|h
  · exact ⟨1,by simp,by simpa using h⟩
  exact ⟨u,by simp,h⟩

variable [DecidableEq G] {A B C : Finset G}

theorem Marking.forbids_cover (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ip : Interior (A*B) z p) (hz : z ≠ 1) (amen : LeftFoelner π.ker)
    (ra : ∀ a ∈ A, a ∈ H) (rb : ∀ b ∈ B, b ∈ H) (zh : z ∈ H)
    (inM : ∀ g ∈ J, π g ∈ powerGroup (π z))
    (cov : ∀ g ∈ H, covered J V g) : False := by
  classical
  obtain ⟨g,hg,ray⟩ := d.first_ray h2 bad ca cb hc ip hz amen ra rb
  obtain ⟨k,_,out⟩ := ray_escapes ray (V.image π)
  obtain ⟨a,ha,r⟩ := cov _ (H.mul_mem hg (H.pow_mem zh k))
  exact out ⟨π a,mem_image_of_mem _ ha,by simpa only [map_mul,map_inv,map_pow] using inM _ r⟩

theorem MixedRows.beyond (d : MixedRows x y u C)
    (marks : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u)
    (idx : u ∈ middleGroup x y ∨ DoubleStep (middleGroup x y) u)
    (amen : LeftFoelner π.ker) : Beyond (π x) (π y) ∧ Beyond (π y) (π x) := by
  let J := middleGroup x y
  let H := extendBy J u
  have hx : x ∈ H := extends_sub J u (middle_x x y)
  have hy : y ∈ H := extends_sub J u (middle_y x y)
  have hu : u ∈ H := extends_gen J u
  have ra : ∀ a ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G), a ∈ H := by
    simp [hu,H.inv_mem hx,H.mul_mem hu (H.inv_mem hy)]
  have rb : ∀ b ∈ ({1,x,y} : Finset G), b ∈ H := by simp [hx,hy]
  obtain ⟨V,cov⟩ := covered_extend idx
  constructor
  · intro e
    have sub : J ≤ (powerGroup (π x)).comap π := middle_le (powerGroup_self _) e
    have a : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 1 := ⟨by simp,1,by simp,by simp⟩
    have b : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 x := ⟨by simp,x⁻¹,by simp,by simp⟩
    apply marks.forbids_cover d.up d.bad d.full d.size d.last _ d.grid.xne amen ra rb
      hx (fun _ h => sub h) cov
    simpa using a.interior b
  intro e
  have sub : J ≤ (powerGroup (π y)).comap π := middle_le e (powerGroup_self _)
  have a : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} u 1 := ⟨by simp,u,by simp,by simp⟩
  have b : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} u y := ⟨by simp,u*y⁻¹,by simp,by simp⟩
  apply marks.symm.forbids_cover d.up d.bad d.full d.size d.last _ d.grid.yne amen ra rb
    hy (fun _ h => sub h) cov
  simpa using a.interior b

theorem beyond_85_image (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (amen : LeftFoelner π.ker) : Beyond (π x) (π y) ∧ Beyond (π y) (π x) :=
  (show MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} from
    ⟨h2,g.bad,g.middle,by simp⟩).beyond g.left (index_85 h2 g) amen

theorem beyond_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Beyond x y ∧ Beyond y x :=
  beyond_85_image h2 g (identity_amenable G)

#print axioms extends_sub
#print axioms extends_gen
#print axioms covered_extend
#print axioms Marking.forbids_cover
#print axioms MixedRows.beyond
#print axioms beyond_85_image
#print axioms beyond_85

end Kourovka.«20.12»

/-!
## All exceptional suffix collisions pass through a common column

Two disjoint sets of columns already take part in collisions of letters i,j.
At most one more column fits into the crowded part of each of the pairs
i,k and j,k. There is no size assumption on the first factor in the
combinatorial implication.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C U V : Finset G} {p q t r i j k a b : G}

theorem Marking.joint_spare (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3)
    (hc : C.Nonempty) (hi : Uses A B p i) (hj : Uses A B p j) :
    #(Crowded B C i ∪ Crowded B C j) + 2 ≤ #C := by
  have pin := d.survives h2 bad ca cb hc (show (1 : Finset G).Nonempty from ⟨1,mem_singleton_self _⟩)
  rw [mul_one] at pin
  obtain ⟨r,hr,s,hs,rs,u,v⟩ := pin
  have off {x : G} (hx : Uses A B p x) : Disjoint (Crowded B C x) {r,s} := by
    apply disjoint_left.mpr
    intro z hz h
    rcases mem_insert.mp h with e|e
    · rw [e] at hz
      exact (mem_crowded.mp hz).2 (hx.free_cell u)
    rw [mem_singleton.mp e] at hz
    exact (mem_crowded.mp hz).2 (hx.free_cell v)
  have sub (x : G) : Crowded B C x ⊆ C := fun _ h => (mem_crowded.mp h).1
  have le := card_le_card (union_subset (union_subset (sub i) (sub j))
    (show ({r,s} : Finset G) ⊆ C by rw [insert_subset_iff,singleton_subset_iff];exact ⟨hr,hs⟩))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨off hi,off hj⟩),
    show #({r,s} : Finset G) = 2 by simp [rs]] at le
  exact le

omit [DecidableEq G] in
theorem crowded_of_eq (hb : b ∈ C) (ha : a ∈ C) (hj : j ∈ B) (ij : i ≠ j)
    (e : i*a = j*b) : a ∈ Crowded B C i :=
  mem_crowded.mpr ⟨ha,fun h => ij (h hj hb e.symm).1.symm⟩

structure CollisionLimit (B C : Finset G) (i j k : G) (U : Finset G) : Prop where
  hi : i ∈ B
  hj : j ∈ B
  hk : k ∈ B
  ij : i ≠ j
  ik : i ≠ k
  pairs : ∀ a ∈ U, a ∈ C ∧ ∃ b ∈ C, i*a = j*b
  bound : #(Crowded B C i ∪ Crowded B C k) ≤ #U + 1

def ExceptionalPair (B C : Finset G) (i j k t : G) : Prop :=
  j ∉ rowSet B C t ∧ ∃ a ∈ C, ∃ b ∈ C, i*a = t ∧ k*b = t

theorem CollisionLimit.tight (d : CollisionLimit B C i j k U)
    (miss : j ∉ rowSet B C t) (ha : a ∈ C) (hb : b ∈ C) (e : i*a = t) (f : k*b = t) :
    a ∉ U ∧ b ∈ U ∧ b ∈ Crowded B C k ∧ Crowded B C i ∪ Crowded B C k = insert a U := by
  have ia := crowded_of_eq hb ha d.hk d.ik (e.trans f.symm)
  have kb := crowded_of_eq ha hb d.hi d.ik.symm (f.trans e.symm)
  have au : a ∉ U := by
    intro h
    obtain ⟨_,c,hc,g⟩ := d.pairs a h
    exact miss (mem_rowSet.mpr ⟨d.hj,c,hc,g.symm.trans e⟩)
  have sub : insert a U ⊆ Crowded B C i ∪ Crowded B C k := by
    apply insert_subset (mem_union_left _ ia)
    intro c hc
    obtain ⟨h,b,hb,g⟩ := d.pairs c hc
    exact mem_union_left _ (crowded_of_eq hb h d.hj d.ij g)
  have eq := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem au];exact d.bound)
  refine ⟨au,?_,kb,eq.symm⟩
  have ba : b ≠ a := by
    rintro rfl
    exact d.ik (mul_right_cancel (e.trans f.symm))
  exact (mem_insert.mp (eq.symm ▸ mem_union_right (Crowded B C i) kb)).resolve_left ba

theorem CollisionLimit.center (d : CollisionLimit B C i j k U)
    (h : CollisionLimit B C j i k V) (sep : Disjoint U V) (first : ExceptionalPair B C i j k r) :
    ∃ b ∈ C, ∀ t, ExceptionalPair B C i j k t ∨ ExceptionalPair B C j i k t → Uses B C t b := by
  obtain ⟨miss,a,ha,b,hb,e,f⟩ := first
  obtain ⟨_,bu,bk,eq⟩ := d.tight miss ha hb e f
  refine ⟨b,hb,fun t z => ?_⟩
  rcases z with ⟨ne,c,hc,g,hg,l,r⟩|⟨ne,c,hc,g,hg,l,r⟩
  · obtain ⟨cu,_,_,_⟩ := d.tight ne hc hg l r
    have inC := crowded_of_eq hg hc d.hk d.ik (l.trans r.symm)
    have ht : c ∈ insert a U := by rw [← eq]; exact mem_union_left _ inC
    rw [(mem_insert.mp ht).resolve_right cu,e] at l
    exact ⟨hb,k,d.hk,f.trans l⟩
  obtain ⟨_,_,_,g'⟩ := h.tight ne hc hg l r
  have ht : b ∈ insert c V := by rw [← g'];exact mem_union_right _ bk
  exact ⟨hb,j,d.hj,by rw [(mem_insert.mp ht).resolve_right (disjoint_left.mp sep bu)];exact l⟩

theorem exceptional_orientation (letters : B = {i,j,k}) (rep : Multiple B C t)
    (miss : j ∉ rowSet B C t) : ExceptionalPair B C i j k t := by
  obtain ⟨r,hr,a,ha,s,hs,b,hb,ne,e,f⟩ := rep
  have rn : r ≠ j := fun h => miss (h ▸ mem_rowSet.mpr ⟨hr,a,ha,e⟩)
  have sn : s ≠ j := fun h => miss (h ▸ mem_rowSet.mpr ⟨hs,b,hb,f⟩)
  simp only [letters,mem_insert,mem_singleton] at hr hs
  refine ⟨miss,?_⟩
  have h : (r = i ∧ s = k) ∨ (r = k ∧ s = i) := by grind only
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,ha,b,hb,e,f⟩
  exact ⟨b,hb,a,ha,f,e⟩

theorem CollisionLimit.star (d : CollisionLimit B C i j k U)
    (h : CollisionLimit B C j i k V) (sep : Disjoint U V) (letters : B = {i,j,k})
    (hc : C.Nonempty) :
    ∃ b ∈ C, ∀ t, Multiple B C t → ¬ Uses B C t b → i ∈ rowSet B C t ∧ j ∈ rowSet B C t := by
  have pivot : ∃ b ∈ C, ∀ t, ExceptionalPair B C i j k t ∨ ExceptionalPair B C j i k t →
      Uses B C t b := by
    by_cases l : ∃ t, ExceptionalPair B C i j k t
    · exact d.center h sep l.choose_spec
    by_cases r : ∃ t, ExceptionalPair B C j i k t
    · obtain ⟨b,hb,v⟩ := h.center d sep.symm r.choose_spec
      exact ⟨b,hb,fun t e => v _ e.symm⟩
    exact ⟨hc.choose,hc.choose_spec,fun t z => (z.elim (fun e => l ⟨t,e⟩) (fun e => r ⟨t,e⟩)).elim⟩
  obtain ⟨b,hb,v⟩ := pivot
  have flip : B = {j,i,k} := by rw [letters,insert_comm]
  exact ⟨b,hb,fun t ht out =>
    ⟨by_contra fun no => out (v t (.inr (exceptional_orientation flip ht no))),
      by_contra fun no => out (v t (.inl (exceptional_orientation letters ht no)))⟩⟩

#print axioms Marking.joint_spare
#print axioms crowded_of_eq
#print axioms CollisionLimit.tight
#print axioms CollisionLimit.center
#print axioms exceptional_orientation
#print axioms CollisionLimit.star

end Kourovka.«20.12»

/-!
## A third direction from paired suffixes in 85
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {A B C U V : Finset G}
variable {x y u v w s t i j k p q a b c : G}

def SuffixStar (B C : Finset G) (i j : G) : Prop :=
  ∃ b ∈ C, ∀ t, Multiple B C t → ¬ Uses B C t b → i ∈ rowSet B C t ∧ j ∈ rowSet B C t

theorem Multiple.reversed (h : Multiple C⁻¹ B⁻¹ t) : Multiple B C t⁻¹ := by
  obtain ⟨s,hs,i,hi,r,hr,j,hj,d,e,f⟩ := h
  obtain ⟨a,ha,rfl⟩ := mem_inv.mp hs
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hr
  obtain ⟨k,hk,rfl⟩ := mem_inv.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_inv.mp hj
  have ne : k ≠ l := by
    rintro rfl
    exact d (mul_right_cancel (e.trans f.symm))
  exact ⟨k,hk,a,ha,l,hl,b,hb,ne,by rw [← e];group,by rw [← f];group⟩

theorem Uses.reversed (h : Uses B C t⁻¹ a) : a⁻¹ ∈ rowSet C⁻¹ B⁻¹ t := by
  obtain ⟨ha,i,hi,e⟩ := h
  exact mem_rowSet.mpr ⟨inv_mem_inv ha,_,inv_mem_inv hi,by rw [← mul_inv_rev,e,inv_inv]⟩

theorem row_reversed (h : i ∈ rowSet B C t⁻¹) : Uses C⁻¹ B⁻¹ t i⁻¹ := by
  obtain ⟨hi,c,hc,e⟩ := mem_rowSet.mp h
  exact ⟨inv_mem_inv hi,_,inv_mem_inv hc,by rw [← mul_inv_rev,e,inv_inv]⟩

theorem SuffixStar.first_turns (h : SuffixStar B C i j)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ha : A.Nonempty)
    (hb : B.Nonempty) (ij : i ≠ j) :
    ∃ L ⊆ A, (∀ w ∈ L, ¬ Along A (i*j⁻¹) w) ∧ TurnList L (i*j⁻¹) := by
  obtain ⟨b,hb',hit⟩ := h
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun u => bad (reverse_triple u)
  have ne : i⁻¹ ≠ j⁻¹ := fun e => ij (inv_injective e)
  have via : ∀ v, Active C⁻¹ B⁻¹ A⁻¹ v → b⁻¹ ∉ rowSet C⁻¹ B⁻¹ v →
      Uses C⁻¹ B⁻¹ v i⁻¹ ∧ Uses C⁻¹ B⁻¹ v j⁻¹ := by
    intro v hv out
    obtain ⟨l,r⟩ := hit _ (hv.multiple rev).reversed (fun h => out h.reversed)
    exact ⟨row_reversed l,row_reversed r⟩
  simpa only [inv_inv] using last_turns_of_row h2 rev (inv_mem_inv hb') hb.inv ha.inv ne via

omit [Group G] in
theorem five_disjoint_pairs (size : #C = 5) (eq : C = insert w (U ∪ V))
    (lu : #U ≤ 2) (lv : #V ≤ 2) :
    #U = 2 ∧ #V = 2 ∧ Disjoint U V ∧ w ∉ U ∪ V := by
  rw [eq] at size
  have a := card_insert_le w (U ∪ V)
  have b := card_union_le U V
  refine ⟨by omega,by omega,card_union_eq_card_add_card.mp (by omega),?_⟩
  intro h
  rw [insert_eq_of_mem h] at size
  omega

theorem pair_sizes_85 (cc : #({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G) = 5) :
    #({1,v} : Finset G) = 2 ∧ #({y⁻¹*x,y⁻¹*x*v} : Finset G) = 2 ∧
      Disjoint ({1,v} : Finset G) {y⁻¹*x,y⁻¹*x*v} ∧
      w ∉ ({1,v} : Finset G) ∪ {y⁻¹*x,y⁻¹*x*v} := by
  exact five_disjoint_pairs cc (by ext a;simp only [mem_insert,mem_union,mem_singleton];tauto)
    ((card_insert_le _ _).trans (by simp)) ((card_insert_le _ _).trans (by simp))

theorem star_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    SuffixStar {1,x,y} {1,y⁻¹*x,v,y⁻¹*x*v,w} x y := by
  let A : Finset G := {1,x⁻¹,u,u*y⁻¹}
  let B : Finset G := {1,x,y}
  let C : Finset G := {1,y⁻¹*x,v,y⁻¹*x*v,w}
  have hc : C.Nonempty := by simp [C]
  obtain ⟨l,r,sep,_⟩ := pair_sizes_85 g.cols
  obtain ⟨nx,ny,xy⟩ := three_distinct g.middle rfl
  have ex : Uses A B 1 x := ⟨by simp [B],x⁻¹,by simp [A],by simp⟩
  have fx : Uses A B 1 1 := ⟨by simp [B],1,by simp [A],by simp⟩
  have ey : Uses A B u y := ⟨by simp [B],u*y⁻¹,by simp [A],by simp⟩
  have fy : Uses A B u 1 := ⟨by simp [B],u,by simp [A],by simp⟩
  have hx : CollisionLimit B C x y 1 {1,v} := by
    refine ⟨by simp [B],by simp [B],by simp [B],xy,nx.symm,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with e|e
      · rw [e]; exact ⟨by simp [C],y⁻¹*x,by simp [C],by group⟩
      rw [mem_singleton.mp e]
      exact ⟨by simp [C],y⁻¹*x*v,by simp [C],by group⟩
    have le := g.left.joint_spare h2 g.bad g.rows g.middle hc ex fx
    rw [g.cols] at le
    rw [l]
    exact Nat.le_of_add_le_add_right le
  have hy : CollisionLimit B C y x 1 {y⁻¹*x,y⁻¹*x*v} := by
    refine ⟨by simp [B],by simp [B],by simp [B],xy.symm,ny.symm,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with e|e
      · rw [e]; exact ⟨by simp [C],1,by simp [C],by group⟩
      rw [mem_singleton.mp e]
      exact ⟨by simp [C],v,by simp [C],by group⟩
    have le := g.left.symm.joint_spare h2 g.bad g.rows g.middle hc ey fy
    rw [g.cols] at le
    rw [r]
    exact Nat.le_of_add_le_add_right le
  exact hx.star hy sep (by ext a;simp only [B,mem_insert,mem_singleton];tauto) hc

variable {D : Type*} [Group D] {π : G →* D}

theorem diagonal_85_image (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (amen : LeftFoelner π.ker) : Beyond ((π y)⁻¹*π x) (π y) := by
  let J := middleGroup x y
  let H := extendBy J u
  have hx : x ∈ H := extends_sub J u (middle_x x y)
  have hy : y ∈ H := extends_sub J u (middle_y x y)
  have hu : u ∈ H := extends_gen J u
  have ra : ∀ a ∈ ({1,x⁻¹,u,u*y⁻¹} : Finset G), a ∈ H := by
    simp [hu,H.inv_mem hx,H.mul_mem hu (H.inv_mem hy)]
  have xy := (three_distinct g.middle rfl).2.2
  obtain ⟨L,sub,_,t⟩ := (star_85 h2 g).first_turns h2 g.bad (by simp) (by simp) xy
  have turn := t.change x
  rw [show x⁻¹*(x*y⁻¹)*x = y⁻¹*x by group] at turn
  obtain ⟨V,cov⟩ := covered_extend (index_85 h2 g)
  let M := powerGroup (π (y⁻¹*x))
  intro m
  have m' : π y ∈ M := by simpa only [M,map_mul,map_inv] using m
  have n : π x ∈ M := by
    simpa only [map_mul,map_inv,mul_inv_cancel_left] using M.mul_mem m' (powerGroup_self (π (y⁻¹*x)))
  have le : J ≤ M.comap π := middle_le n m'
  apply turn.no_finite_cover h2 (fun e => xy (inv_mul_eq_one.mp e).symm) amen _
    (H.mul_mem (H.inv_mem hy) hx) (fun _ h => le h) V cov
  intro a ha
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  exact H.mul_mem (ra _ (sub hr)) hx

theorem all_beyond_85_image (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (amen : LeftFoelner π.ker) :
    Beyond (π x) (π y) ∧ Beyond (π y) (π x) ∧ Beyond ((π x)⁻¹*π y) (π y) := by
  obtain ⟨l,r⟩ := beyond_85_image h2 g amen
  have h := (diagonal_85_image h2 g amen).off_inv
  rw [mul_inv_rev,inv_inv] at h
  exact ⟨l,r,h⟩

theorem all_beyond_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Beyond x y ∧ Beyond y x ∧ Beyond (x⁻¹*y) y :=
  all_beyond_85_image h2 g (identity_amenable G)

#print axioms Multiple.reversed
#print axioms Uses.reversed
#print axioms row_reversed
#print axioms SuffixStar.first_turns
#print axioms five_disjoint_pairs
#print axioms pair_sizes_85
#print axioms star_85
#print axioms diagonal_85_image
#print axioms all_beyond_85_image
#print axioms all_beyond_85

end Kourovka.«20.12»
