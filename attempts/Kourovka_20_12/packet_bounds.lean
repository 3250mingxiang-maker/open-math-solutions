/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fitted_grids
public import short_relations

@[expose] public section

/-!
## Building consistent labels along a contact tree
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C V W : Finset G} {T : Finset (G × D)} {f g h m : G → D}
variable {x y a b c i j k : G} {p q : D} {r s n : ℕ}

structure TwoWay (T : Finset (G × D)) : Prop where
  unit : 1 ∈ T
  flip : ∀ z ∈ T, z⁻¹ ∈ T

/-- Differences of labels along paths in a tree on W cost at most |W|-1. -/
structure PathLabels (T : Finset (G × D)) (W : Finset G) (h : G → D) : Prop where
  ne : W.Nonempty
  pairs : ∀ i ∈ W, ∀ j ∈ W, (i*j⁻¹,h i*(h j)⁻¹) ∈ T^(#W-1)

theorem PathLabels.start (T : Finset (G × D)) (a : G) :
    PathLabels T {a} (fun _ => 1) := by
  refine ⟨by simp,?_⟩
  intro i hi j hj
  rw [mem_singleton.mp hi,mem_singleton.mp hj,mul_inv_cancel,mul_inv_cancel,
    card_singleton,Nat.sub_self,pow_zero,mem_one]
  rfl

theorem PathLabels.grow (d : PathLabels T W h) (sym : TwoWay T) (ha : a ∉ W)
    (hb : b ∈ W) (link : (a*b⁻¹,p) ∈ T) :
    PathLabels T (insert a W) (Function.update h a (p*h b)) := by
  refine ⟨by simp,?_⟩
  intro i hi j hj
  have pos := card_pos.mpr d.ne
  rw [card_insert_of_notMem ha,Nat.add_sub_cancel]
  have e (t : G) (ht : t ∈ W) : Function.update h a (p*h b) t = h t :=
    Function.update_of_ne (show t ≠ a from fun z => ha (z ▸ ht)) _ _
  rcases mem_insert.mp hi with l|l <;> rcases mem_insert.mp hj with r|r
  · rw [l,r,mul_inv_cancel,mul_inv_cancel]
    exact keep_one sym.unit _
  · rw [l,e j r,Function.update_self]
    have k := mul_mem_mul link (d.pairs _ hb _ r)
    change (a*b⁻¹*(b*j⁻¹),p*(h b*(h j)⁻¹)) ∈ T*T^(#W-1) at k
    rwa [← mul_assoc,inv_mul_cancel_right,← mul_assoc,← pow_succ',
      Nat.sub_add_cancel pos] at k
  · rw [r,e i l,Function.update_self]
    have k := mul_mem_mul (d.pairs _ l _ hb) (sym.flip _ link)
    change (i*b⁻¹*(a*b⁻¹)⁻¹,h i*(h b)⁻¹*p⁻¹) ∈ T^(#W-1)*T at k
    rw [mul_inv_rev]
    rwa [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right,
      mul_assoc (h i),← pow_succ,Nat.sub_add_cancel pos] at k
  rw [e i l,e j r]
  exact pow_subset_pow_right sym.unit (Nat.sub_le _ _) (d.pairs i l j r)

/-- On a maximal such set, any available step from the set stays inside it. -/
structure LabelComponent (T : Finset (G × D)) (V W : Finset G) (h : G → D) : Prop
    extends PathLabels T W h where
  sub : W ⊆ V
  closed : ∀ a ∈ V, ∀ b ∈ W, ∀ p : D, (a*b⁻¹,p) ∈ T → a ∈ W

theorem TwoWay.component (sym : TwoWay T) (hv : V.Nonempty) :
    ∃ W h, LabelComponent T V W h := by
  classical
  let K := V.powerset.filter fun W => ∃ h, PathLabels T W h
  have ne : K.Nonempty := by
    obtain ⟨a,ha⟩ := hv
    exact ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),
      _,PathLabels.start _ _⟩⟩
  obtain ⟨W,hw,max⟩ := K.exists_max_image card ne
  obtain ⟨sub,h,d⟩ := mem_filter.mp hw
  have le := mem_powerset.mp sub
  refine ⟨W,h,d,le,?_⟩
  intro a ha b hb p step
  by_contra out
  have ok : insert a W ∈ K := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha le),_,d.grow sym out hb step⟩
  have := max _ ok
  rw [card_insert_of_notMem out] at this
  omega

#print axioms PathLabels.start
#print axioms PathLabels.grow
#print axioms TwoWay.component

end Kourovka.«20.12»

/-!
## The cost of closing one contact along the tree
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C V W : Finset G} {T : Finset (G × D)} {f g h m : G → D}
variable {x y a b c i j k : G} {p q : D} {r s n : ℕ}

theorem LabelComponent.matching (d : LabelComponent T V W h)
    (loops : ReadsLoops T (#V)) (sym : TwoWay T)
    (hi : i ∈ W) (hj : j ∈ W) (edge : (i*j⁻¹,p⁻¹*q) ∈ T) :
    p*h i = q*h j := by
  have pos := card_pos.mpr d.ne
  have e := mul_mem_mul edge (d.pairs _ hj _ hi)
  change (i*j⁻¹*(j*i⁻¹),p⁻¹*q*(h j*(h i)⁻¹)) ∈ T*T^(#W-1) at e
  rw [← mul_assoc,inv_mul_cancel_right,mul_inv_cancel,← pow_succ',
    Nat.sub_add_cancel pos] at e
  have r := loops.mono sym.unit (card_le_card d.sub) _ e
  rw [mul_assoc,← mul_assoc q,inv_mul_eq_one] at r
  rw [r,inv_mul_cancel_right]

variable {base : G → G}

/-- A contact with prescribed first two labels and known offsets of the
last labels. The remaining unknown is one label per packet base. -/
def TransferSteps (A B C : Finset G) (base : G → G) (f g m : G → D)
    (T : Finset (G × D)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, i*j*k = a*b*c →
    (base k*(base c)⁻¹,(f i*g j*m k)⁻¹*(f a*g b*m c)) ∈ T

theorem TransferSteps.restrict (d : TransferSteps A B C base f g m T)
    (l : LabelComponent T (C.image base) W h) (bad : ¬ Triple A B C) :
    ¬ Triple A B (C.filter fun c => base c ∈ W) := by
  rintro ⟨a,ha,b,hb,c,hc,one⟩
  obtain ⟨cc,wc⟩ := mem_filter.mp hc
  apply bad
  refine ⟨a,ha,b,hb,c,cc,?_⟩
  intro i hi j hj k hk e
  have step := d _ ha _ hb _ cc _ hi _ hj _ hk e
  have mem := l.closed _ (mem_image_of_mem _ hk) _ wc _ step
  exact one _ hi _ hj _ (mem_filter.mpr ⟨hk,mem⟩) e

theorem TransferSteps.label (d : TransferSteps A B C base f g m T)
    (l : LabelComponent T (C.image base) W h) (sym : TwoWay T)
    (loops : ReadsLoops T #(C.image base)) :
    GridMap A B (C.filter fun c => base c ∈ W) f g (fun k => m k*h (base k)) := by
  intro a ha b hb c hc i hi j hj k hk e
  obtain ⟨cc,wc⟩ := mem_filter.mp hc
  obtain ⟨ck,wk⟩ := mem_filter.mp hk
  have step := d _ ha _ hb _ cc _ hi _ hj _ ck e
  rw [← mul_assoc,← mul_assoc (f a*g b)]
  exact l.matching loops sym wk wc step

theorem TransferSteps.flat (d : TransferSteps A B C base f g m T) (sym : TwoWay T)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ca : #A = 4)
    (cb : #B = 3) (hc : C.Nonempty) (h3 : HasUniqueNProd 3 D)
    (loops : ReadsLoops T #(C.image base)) : FlatOn A f ∧ FlatOn B g := by
  obtain ⟨W,h,l⟩ := sym.component (hc.image base)
  obtain ⟨a,ha⟩ := l.ne
  obtain ⟨c,cc,rfl⟩ := mem_image.mp (l.sub ha)
  exact (d.label l sym loops).three h2 (d.restrict l bad) ca cb
    ⟨c,mem_filter.mpr ⟨cc,ha⟩⟩ h3

#print axioms LabelComponent.matching
#print axioms TransferSteps.restrict
#print axioms TransferSteps.label
#print axioms TransferSteps.flat

end Kourovka.«20.12»

/-!
## Covering column packets with prescribed offsets
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C V W : Finset G} {T : Finset (G × D)} {f g h m : G → D}
variable {x y a b c i j k : G} {p q : D} {r s n : ℕ}

variable {L M R : Finset (G × D)} {base : G → G}

/-- A table of possible ratios of prefix labels including column offsets. -/
def contactSteps (L M R : Finset (G × D)) : Finset (G × D) :=
  (L*M*R)⁻¹ * (L*M*R)

theorem contactStep (l : (a,p) ∈ L*M*R) (r : (b,q) ∈ L*M*R) :
    (a⁻¹*b,p⁻¹*q) ∈ contactSteps L M R := mul_mem_mul (inv_mem_inv l) r

theorem steps_two_way (l : L.Nonempty) (m : M.Nonempty) (r : R.Nonempty) :
    TwoWay (contactSteps L M R) := by
  constructor
  · obtain ⟨t,ht⟩ := (l.mul m).mul r
    have z := mul_mem_mul (inv_mem_inv ht) ht
    rwa [inv_mul_cancel] at z
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp hz
  obtain ⟨k,hk,rfl⟩ := mem_inv.mp hi
  rw [mul_inv_rev,inv_inv]
  exact mul_mem_mul (inv_mem_inv hj) hk

theorem packet_steps (l : ∀ i ∈ A, (i,f i) ∈ L) (r : ∀ j ∈ B, (j,g j) ∈ M)
    (col : ∀ k ∈ C, (k*(base k)⁻¹,m k) ∈ R) :
    TransferSteps A B C base f g m (contactSteps L M R) := by
  intro a ha b hb c hc i hi j hj k hk e
  have h (t : G) (ht : t ∈ A) (v : G) (hv : v ∈ B) (s : G) (hs : s ∈ C) :
      (t*v*(s*(base s)⁻¹),f t*g v*m s) ∈ L*M*R :=
    mul_mem_mul (mul_mem_mul (l _ ht) (r _ hv)) (col _ hs)
  have z := contactStep (h _ hi _ hj _ hk) (h _ ha _ hb _ hc)
  rwa [← mul_assoc (i*j),← mul_assoc (a*b),e,mul_inv_rev,inv_inv,
    mul_assoc (base k),inv_mul_cancel_left] at z

def Supports (A : Finset G) (L : Finset (G × D)) : Prop := ∀ i ∈ A, ∃ p, (i,p) ∈ L

omit [Group G] [DecidableEq D] in
theorem Supports.choose (d : Supports A L) : ∃ f : G → D, ∀ i ∈ A, (i,f i) ∈ L := by
  classical
  let f (i : G) := if h : i ∈ A then (d i h).choose else ((1 : D))
  exact ⟨f,fun i hi => by simp only [f,dite_eq_left hi]; exact (d i hi).choose_spec⟩

omit [DecidableEq D] in
/-- The offset is determined by a column and its chosen packet base. -/
theorem choose_offsets (col : C ⊆ V*W) (s : Supports V R) :
    ∃ base : G → G, ∃ m : G → D, C.image base ⊆ W ∧
      ∀ k ∈ C, (k*(base k)⁻¹,m k) ∈ R := by
  classical
  have h (k : G) (hk : k ∈ C) : ∃ t ∈ W, ∃ p, (k*t⁻¹,p) ∈ R := by
    obtain ⟨z,hz,t,ht,rfl⟩ := mem_mul.mp (col hk)
    exact ⟨t,ht,by rw [mul_inv_cancel_right]; exact s _ hz⟩
  let base (k : G) := if a : k ∈ C then (h k a).choose else 1
  have good (k : G) (a : k ∈ C) : base k ∈ W ∧ ∃ p, (k*(base k)⁻¹,p) ∈ R := by
    simp only [base,dite_eq_left a]
    exact (h k a).choose_spec
  let m (k : G) := if a : k ∈ C then (good k a).2.choose else 1
  refine ⟨base,m,?_,?_⟩
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact (good k hk).1
  intro k hk
  simp only [m,dite_eq_left hk]
  exact (good k hk).2.choose_spec

#print axioms contactStep
#print axioms steps_two_way
#print axioms packet_steps
#print axioms Supports.choose
#print axioms choose_offsets

end Kourovka.«20.12»

/-!
## A loop test with one step per column packet
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C V W : Finset G} {T : Finset (G × D)} {f g h m : G → D}
variable {x y a b c i j k : G} {p q : D} {r s n : ℕ}

variable {L M R : Finset (G × D)} {base : G → G}

theorem contact_unique (sym : TwoWay (contactSteps L M R))
    (loops : ReadsLoops (contactSteps L M R) n) (pos : 1 ≤ n)
    (hp : (a,p) ∈ L*M*R) (hq : (a,q) ∈ L*M*R) : p = q := by
  have s := contactStep hp hq
  rw [inv_mul_cancel] at s
  have e := loops.mono sym.unit pos
  unfold ReadsLoops at e
  rw [pow_one] at e
  exact inv_mul_eq_one.mp (e _ s)

theorem packet_test (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ca : #A = 4)
    (cb : #B = 3) (hc : C.Nonempty) (ha : 1 ∈ A) (hb : 1 ∈ B)
    (col : C ⊆ V*W) (l : LabelSet A L) (m : LabelSet B M) (r : LabelSet V R)
    (h3 : HasUniqueNProd 3 D) (loops : ReadsLoops (contactSteps L M R) #W) :
    (∀ a ∈ A, ∀ p : D, (a,p) ∈ L → p = 1) ∧ (∀ b ∈ B, ∀ q : D, (b,q) ∈ M → q = 1) := by
  have sym := steps_two_way ⟨_,l.unit⟩ ⟨_,m.unit⟩ ⟨_,r.unit⟩
  obtain ⟨base,w,sub,off⟩ := choose_offsets col r.cover
  obtain ⟨f,hf⟩ := Supports.choose l.cover
  obtain ⟨g,hg⟩ := Supports.choose m.cover
  have d := packet_steps hf hg off
  have pos := (card_pos.mpr (hc.image base)).trans_le (card_le_card sub)
  obtain ⟨a,b⟩ := d.flat sym h2 bad ca cb hc h3 (loops.mono sym.unit (card_le_card sub))
  have left : L ⊆ L*M*R := by
    intro z hz
    simpa only [mul_one] using mul_mem_mul (mul_mem_mul hz m.unit) r.unit
  have right : M ⊆ L*M*R := by
    intro z hz
    simpa only [one_mul,mul_one] using mul_mem_mul (mul_mem_mul l.unit hz) r.unit
  have f1 : f 1 = 1 := contact_unique sym loops pos (left (hf _ ha)) (left l.unit)
  have g1 : g 1 = 1 := contact_unique sym loops pos (right (hg _ hb)) (right m.unit)
  constructor
  · intro i hi p hp
    exact (contact_unique sym loops pos (left hp) (left (hf _ hi))).trans ((a _ hi _ ha).trans f1)
  intro j hj q hq
  exact (contact_unique sym loops pos (right hq) (right (hg _ hj))).trans ((b _ hj _ hb).trans g1)

theorem packets_obstruction (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (ha : 1 ∈ A) (hb : 1 ∈ B)
    (col : C ⊆ V*W) (l : LabelSet A L) (m : LabelSet B M) (r : LabelSet V R)
    (h3 : HasUniqueNProd 3 D)
    (ne : (a ∈ A ∧ (a,p) ∈ L) ∨ (a ∈ B ∧ (a,p) ∈ M)) (hp : p ≠ 1) :
    ∃ t : D, ((1 : G),t) ∈ contactSteps L M R ^ #W ∧ t ≠ 1 := by
  by_contra! no
  obtain ⟨x,y⟩ := packet_test h2 bad ca cb hc ha hb col l m r h3 no
  exact hp (ne.elim (fun h => x a h.1 _ h.2) (fun h => y a h.1 _ h.2))

theorem prefix_obstruction (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (ha : 1 ∈ A) (hb : 1 ∈ B)
    (l : LabelSet A L) (m : LabelSet B M) (h3 : HasUniqueNProd 3 D)
    (ne : (a ∈ A ∧ (a,p) ∈ L) ∨ (a ∈ B ∧ (a,p) ∈ M)) (hp : p ≠ 1) :
    ∃ t : D, ((1 : G),t) ∈ ((L*M)⁻¹*(L*M)) ^ #C ∧ t ≠ 1 := by
  have one : LabelSet (1 : Finset G) (1 : Finset (G × D)) := by
    refine ⟨mem_one.mpr rfl,?_⟩
    intro i hi
    exact ⟨1,by rw [mem_one.mp hi,mem_one];rfl⟩
  have e := packets_obstruction h2 bad ca cb hc ha hb
    (by rw [one_mul] : C ⊆ (1 : Finset G)*C) l m one h3 ne hp
  rwa [contactSteps,mul_one] at e

#print axioms contact_unique
#print axioms packet_test
#print axioms packets_obstruction
#print axioms prefix_obstruction

end Kourovka.«20.12»

/-!
## Two saved column bases for every bad four-by-three grid
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

/-- The middle factor is normalized and the two pairs of rows need only
lie in the indicated half sets. -/
structure Normal43 (A : Finset G) (x y u : G) (C : Finset G) : Prop where
  up : HasUniqueNProd 2 G
  bad : ¬ Triple A {1,x,y} C
  rows : #A = 4
  mid : #({1,x,y} : Finset G) = 3
  last : C.Nonempty
  unit : 1 ∈ A
  next : u ∈ A
  sub : A ⊆ ({1,u} : Finset G)*({1,x,y} : Finset G)⁻¹

theorem normal_43 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ P x y u, Normal43 P x y u C := by
  obtain ⟨p,q,h⟩ := marking_exists h2 bad ca cb hc
  obtain ⟨i,j,k,t,e,l,r,_⟩ := h.frame cb
  have one : move i⁻¹ 1 B = {1,i⁻¹*j,i⁻¹*k} := by
    simp [move,e,image_insert,image_singleton]
  have no := move_bad bad p⁻¹ i⁻¹ 1 1
  rw [one,show move 1 1 C = C by simp [move]] at no
  refine ⟨_,_,_,p⁻¹*q,h2,no,(move_card _ _ _).trans ca,
    (one.symm ▸ (move_card i⁻¹ 1 B).trans cb),hc,?_,?_,?_⟩
  · rw [h.relative_rows ca l r]
    simp
  · rw [h.relative_rows ca l r]
    simp
  have parts (z : G) (hz : z ∈ A) : ∃ d ∈ ({p,q} : Finset G), z ∈ rowSet A B d := by
    rw [← h.partition ca] at hz
    rcases mem_union.mp hz with f|f
    · exact ⟨p,by simp,f⟩
    exact ⟨q,by simp,f⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_move.mp hz
  obtain ⟨d,hd,r⟩ := parts a ha
  obtain ⟨_,b,hb,f⟩ := mem_rowSet.mp r
  have left : p⁻¹*d ∈ ({1,p⁻¹*q} : Finset G) := by
    rcases mem_insert.mp hd with w|w
    · simp [w]
    simp [mem_singleton.mp w]
  have right : i⁻¹*b ∈ ({1,i⁻¹*j,i⁻¹*k} : Finset G) := by
    rw [← one]
    exact mem_move.mpr ⟨b,hb,by simp⟩
  have m := mul_mem_mul left (inv_mem_inv right)
  rw [← f,mul_inv_rev,inv_inv] at m
  convert m using 1
  group

theorem Normal43.packets (d : Normal43 A x y u C) :
    ∃ i ∈ ({1,x,y} : Finset G), ∃ W : Finset G, #W = #C-2 ∧
      C ⊆ ({i⁻¹} : Finset G)*{1,x,y}*W := by
  obtain ⟨p,q,h⟩ := (both_disjoint d.up d.bad d.rows d.mid d.last).2
  have m : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ A⁻¹ p q :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  obtain ⟨i,j,k,t,_,l,r,_⟩ := m.frame (by rw [card_inv,d.mid])
  obtain ⟨a,ha,ea⟩ := l.left
  obtain ⟨b,hb,eb⟩ := l.right
  obtain ⟨c,hc,ec⟩ := r.left
  obtain ⟨v,hv,ev⟩ := r.right
  have sep (s : G) (hs : s ∈ C⁻¹) (o : G) (ho : o ∈ ({1,x,y} : Finset G)⁻¹) (f : s*o = p)
      (z : G) (hz : z ∈ C⁻¹) (y' : G) (hy : y' ∈ ({1,x,y} : Finset G)⁻¹) (g : z*y' = q) :
      s ≠ z := by
    intro eq
    subst z
    exact disjoint_left.mp m.disjoint (mem_rowSet.mpr ⟨hs,o,ho,f⟩) (mem_rowSet.mpr ⟨hz,y',hy,g⟩)
  have ac := sep _ ha _ l.first ea _ hc _ r.first ec
  have av := sep _ ha _ l.first ea _ hv _ r.second ev
  have bc := sep _ hb _ l.second eb _ hc _ r.first ec
  have ab : a ≠ b := fun w => l.ne (mul_left_cancel ((w ▸ ea : b*i = p).trans eb.symm))
  have cv : c ≠ v := fun w => r.ne (mul_left_cancel ((w ▸ ec : v*i = q).trans ev.symm))
  let W := (C.erase a⁻¹).erase c⁻¹
  have aa := mem_inv'.mp ha
  have cc := mem_inv'.mp hc
  have mi := mem_inv'.mp l.first
  refine ⟨i⁻¹,mi,W,?_,?_⟩
  · have hca : c⁻¹ ∈ C.erase a⁻¹ := mem_erase.mpr ⟨by simpa using ac.symm,cc⟩
    unfold W
    rw [card_erase_of_mem hca,card_erase_of_mem aa]
    omega
  have wb : b⁻¹ ∈ W := mem_erase.mpr ⟨by simpa using bc,mem_erase.mpr
    ⟨by simpa using ab.symm,mem_inv'.mp hb⟩⟩
  have wv : v⁻¹ ∈ W := mem_erase.mpr ⟨by simpa using cv.symm,mem_erase.mpr
    ⟨by simpa using av.symm,mem_inv'.mp hv⟩⟩
  rw [inv_inv]
  intro s hs
  by_cases e : s = a⁻¹
  · have h := mul_mem_mul (mul_mem_mul (mem_singleton_self i) (mem_inv'.mp l.second)) wb
    rw [mul_assoc i j⁻¹ b⁻¹,← mul_inv_rev,eb,← ea,mul_inv_rev,mul_inv_cancel_left,← e] at h
    exact h
  by_cases f : s = c⁻¹
  · have h := mul_mem_mul (mul_mem_mul (mem_singleton_self i) (mem_inv'.mp r.second)) wv
    rw [mul_assoc i t⁻¹ v⁻¹,← mul_inv_rev,ev,← ec,mul_inv_rev,mul_inv_cancel_left,← f] at h
    exact h
  have h : s ∈ W := mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hs⟩⟩
  simpa using mul_mem_mul (mul_mem_mul (mem_singleton_self i) mi) h

#print axioms normal_43
#print axioms Normal43.packets

end Kourovka.«20.12»

/-!
## Three generators for any four-by-three grid
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C V W : Finset G} {T : Finset (G × D)} {f g h m : G → D}
variable {x y a b c i j k : G} {p q : D} {r s n : ℕ}

variable {L M R : Finset (G × D)} {base : G → G}

variable {u : G} {t d : D}

/-- Possible entries in a column with its packet base removed. -/
def packetWords (x y u i : G) : Finset G :=
  ({1,u} : Finset G)*({1,x,y} : Finset G)⁻¹*{1,x,y}*({i⁻¹}*{1,x,y})

def packetRatios (x y u i : G) : Finset G :=
  (packetWords x y u i)⁻¹ * packetWords x y u i

def PacketRel (x y u i : G) (p q t d : D) (n : ℕ) (z : D) : Prop :=
  ((1 : G),z) ∈ packetRatios (x,p) (y,q) (u,t) (i,d) ^ n

theorem three_labels (x y : G) (p q : D) :
    LabelSet {1,x,y} {1,(x,p),(y,q)} := by
  refine ⟨by simp,?_⟩
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with f|f|f <;> rw [f]
  · exact ⟨1,mem_insert_self _ _⟩
  · exact ⟨p,by simp⟩
  exact ⟨q,by simp⟩

theorem row_labels (l : LabelSet B M) (u : G) (t : D)
    (sub : A ⊆ ({1,u} : Finset G)*B⁻¹) :
    LabelSet A (({1,(u,t)} : Finset (G × D))*M⁻¹) := by
  refine ⟨?_,?_⟩
  · have unit := mul_mem_mul (by simp : (1 : G × D) ∈ ({1,(u,t)} : Finset (G × D)))
      (inv_mem_inv l.unit)
    simpa using unit
  intro a ha
  obtain ⟨v,hv,z,hz,rfl⟩ := mem_mul.mp (sub ha)
  obtain ⟨j,hj,rfl⟩ := mem_inv.mp hz
  obtain ⟨q,hq⟩ := l.cover _ hj
  have s : ∃ d : D, (v,d) ∈ ({1,(u,t)} : Finset (G × D)) := by
    rcases mem_insert.mp hv with e|e
    · rw [e]
      exact ⟨1,mem_insert_self _ _⟩
    rw [mem_singleton.mp e]
    exact ⟨t,by simp⟩
  obtain ⟨d,hd⟩ := s
  exact ⟨d*q⁻¹,mul_mem_mul hd (inv_mem_inv hq)⟩

theorem offset_labels (l : LabelSet B M) (hi : (i,d) ∈ M) :
    LabelSet (({i⁻¹} : Finset G)*B) (({(i,d)⁻¹} : Finset (G × D))*M) := by
  refine ⟨?_,?_⟩
  · have m := mul_mem_mul (mem_singleton_self (i,d)⁻¹) hi
    simpa only [inv_mul_cancel] using m
  intro a ha
  obtain ⟨z,hz,j,hj,rfl⟩ := mem_mul.mp ha
  rw [mem_singleton.mp hz]
  obtain ⟨t,ht⟩ := l.cover _ hj
  exact ⟨d⁻¹*t,mul_mem_mul (mem_singleton_self (i,d)⁻¹) ht⟩

theorem Normal43.relation (l : Normal43 A x y u C)
    (col : C ⊆ ({i⁻¹} : Finset G)*{1,x,y}*W)
    (hi : (i,d) ∈ ({1,(x,p),(y,q)} : Finset (G × D))) (h3 : HasUniqueNProd 3 D)
    (ne : p ≠ 1 ∨ q ≠ 1 ∨ t ≠ 1) :
    ∃ z : D, PacketRel x y u i p q t d #W z ∧ z ≠ 1 := by
  have m := three_labels x y p q
  have r := row_labels m u t l.sub
  have off := offset_labels m hi
  by_contra! no
  obtain ⟨one,two⟩ := packet_test l.up l.bad l.rows l.mid l.last l.unit (by simp)
    col r m off h3 no
  rcases ne with h|h|h
  · exact h (two x (by simp) p (by simp))
  · exact h (two y (by simp) q (by simp))
  have hit := mul_mem_mul (by simp : (u,t) ∈ ({1,(u,t)} : Finset (G × D)))
    (inv_mem_inv m.unit)
  simp only [inv_one,mul_one] at hit
  exact h (one _ l.next t hit)

#print axioms three_labels
#print axioms row_labels
#print axioms offset_labels
#print axioms Normal43.relation

end Kourovka.«20.12»

/-!
## Quotients and substitutions in the three-generator test
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C V W : Finset G} {T : Finset (G × D)} {f g h m : G → D}
variable {x y a b c i j k : G} {p q : D} {r s n : ℕ}

variable {L M R : Finset (G × D)} {base : G → G}

variable {u : G} {t d : D} {E : Type*} [Group E] [DecidableEq E]

theorem packet_image (π : G →* D) (x y u i : G) :
    (packetRatios x y u i).image π = packetRatios (π x) (π y) (π u) (π i) := by
  simp only [packetRatios,packetWords,image_mul π,image_inv π,image_insert,image_singleton,
    map_one,map_inv]

theorem pull_packet {z : E} (π : D →* E)
    (h : PacketRel x y u i (π p) (π q) (π t) (π d) n z) (ne : z ≠ 1) :
    ∃ s : D, PacketRel x y u i p q t d n s ∧ π s ≠ 1 := by
  let F : G × D →* G × E := (MonoidHom.id G).prodMap π
  have e : (packetRatios (x,p) (y,q) (u,t) (i,d) ^ n).image F =
      packetRatios (x,π p) (y,π q) (u,π t) (i,π d) ^ n := by
    rw [image_pow F,packet_image]
    rfl
  unfold PacketRel at h
  rw [← e] at h
  obtain ⟨⟨a,b⟩,k,r⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,π b) = (1,z) from r)
  exact ⟨b,k,ne⟩

theorem Normal43.detect (l : Normal43 A x y u C)
    (col : C ⊆ ({i⁻¹} : Finset G)*{1,x,y}*W)
    (hi : (i,d) ∈ ({1,(x,p),(y,q)} : Finset (G × D)))
    (h3 : HasUniqueNProd 3 E) (π : D →* E) (ne : π p ≠ 1 ∨ π q ≠ 1 ∨ π t ≠ 1) :
    ∃ s : D, PacketRel x y u i p q t d #W s ∧ π s ≠ 1 := by
  have j : (i,π d) ∈ ({1,(x,π p),(y,π q)} : Finset (G × E)) := by
    let F : G × D →* G × E := (MonoidHom.id G).prodMap π
    have h := mem_image_of_mem F hi
    rw [image_insert,image_insert,image_singleton,map_one] at h
    exact h
  obtain ⟨s,e,k⟩ := l.relation col j h3 ne
  exact pull_packet π e k

theorem packet_closed {H : Subgroup G} (hx : x ∈ H) (hy : y ∈ H) (hu : u ∈ H)
    (hi : i ∈ H) (h : a ∈ packetRatios x y u i ^ n) : a ∈ H := by
  have join {X Y : Finset G} (l : ∀ s ∈ X, s ∈ H) (r : ∀ s ∈ Y, s ∈ H) :
      ∀ s ∈ X*Y, s ∈ H := by
    intro s hs
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp hs
    exact H.mul_mem (l _ hb) (r _ hc)
  have flip {X : Finset G} (l : ∀ s ∈ X, s ∈ H) : ∀ s ∈ X⁻¹, s ∈ H := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := mem_inv.mp hs
    exact H.inv_mem (l _ hb)
  have b : ∀ s ∈ ({1,x,y} : Finset G), s ∈ H := by simp [hx,hy]
  have w : ∀ s ∈ packetWords x y u i, s ∈ H :=
    join (join (join (by simp [hu]) (flip b)) b) (join (by simp [H.inv_mem hi]) b)
  induction n generalizing a with
  | zero =>
    simp at h
    rw [h]
    exact H.one_mem
  | succ n ih =>
    rw [pow_succ] at h
    exact join (fun _ k => ih k) (join (flip w) w) a h

omit [DecidableEq E] in
theorem PacketRel.transfer {z : D} (h : PacketRel x y u i p q t d n z)
    {H : Subgroup G} (π : H →* E) (σ : D →* E) (hx : x ∈ H) (hy : y ∈ H) (hu : u ∈ H)
    (ex : π ⟨x,hx⟩ = σ p) (ey : π ⟨y,hy⟩ = σ q) (eu : π ⟨u,hu⟩ = σ t)
    (hi : (i,d) ∈ ({1,(x,p),(y,q)} : Finset (G × D))) : σ z = 1 := by
  have s : (x,p) ∈ matchedSubgroup π σ := ⟨hx,ex⟩
  have v : (y,q) ∈ matchedSubgroup π σ := ⟨hy,ey⟩
  have l : (u,t) ∈ matchedSubgroup π σ := ⟨hu,eu⟩
  have a : (i,d) ∈ matchedSubgroup π σ := by
    rcases mem_insert.mp hi with k|k
    · rw [k];exact (matchedSubgroup π σ).one_mem
    rcases mem_insert.mp k with g|g
    · rwa [g]
    rwa [mem_singleton.mp g]
  unfold PacketRel at h
  obtain ⟨_,e⟩ := packet_closed s v l a h
  change π 1 = σ z at e
  exact e.symm.trans (map_one π)

#print axioms packet_image
#print axioms pull_packet
#print axioms Normal43.detect
#print axioms packet_closed
#print axioms PacketRel.transfer

end Kourovka.«20.12»
