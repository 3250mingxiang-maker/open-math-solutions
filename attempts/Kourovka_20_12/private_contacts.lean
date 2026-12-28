/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import free_pairing
public import return_counts
public import outside72

@[expose] public section

/-!
## Sparse intersections forced by private rows

Use the inverses of the common outputs as the multipliers. A private
side deletes a whole output and at least one input used nowhere else.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C L R D T : Finset G} {p q x t : G}

/-- Every finite family has a multiplier private on one entire side. -/
def PrivateBlock (A L R : Finset G) : Prop :=
  ∀ X : Finset G, X.Nonempty → ∃ x ∈ X,
    (∀ a ∈ L, UniqueMul X A x a) ∨ (∀ a ∈ R, UniqueMul X A x a)

theorem ActiveIn.private_block (hf : ActiveIn (A*B) C {p,q}) (h2 : HasUniqueNProd 2 G)
    (mp : Multiple A B p) (hc : C.Nonempty)
    (few : ∀ c d, CommonLast (A*B) C p q c → CommonLast (A*B) C p q d → c = d)
    (left : L ⊆ rowSet A B p) (right : R ⊆ rowSet A B q) :
    PrivateBlock A L R := by
  intro X hx
  obtain ⟨g,hg,c,hc',un,ct⟩ := single_source h2 mp hc hf few hx
  obtain ⟨z,hz,v,hv,e⟩ := mem_mul.mp hg
  have h := hf _ hv _ hc' (drop_multiplier hz (by rwa [e]))
  simp only [mem_insert,mem_singleton] at h
  refine ⟨z,hz,?_⟩
  rcases h with rfl|rfl
  · exact .inl fun a ha => private_row hz hv e ct (left ha)
  exact .inr fun a ha => private_row hz hv e ct (right ha)

theorem private_leaf (hx : x ∈ D⁻¹) (hit : D ⊆ L*T)
    (priv : ∀ a ∈ L, UniqueMul D⁻¹ A x a) :
    ∃ t ∈ T, ∀ d ∈ D, ∀ b ∈ A, b*t = d → d = x⁻¹ := by
  obtain ⟨a,ha,t,ht,e⟩ := mem_mul.mp (hit (show x⁻¹ ∈ D by simpa using inv_mem_inv hx))
  refine ⟨t,ht,?_⟩
  rintro d hd b hb rfl
  have k : (b*t)⁻¹*b = x*a := by
    rw [show x = (a*t)⁻¹ by rw [e,inv_inv]]
    group
  have g := (priv _ ha (inv_mem_inv hd) hb k).1
  rw [← g,inv_inv]

theorem drop_leaf (sub : L ⊆ A) (hit : D ⊆ L*T)
    (leaf : ∀ d ∈ D, ∀ b ∈ A, b*t = d → d = x) :
    D.erase x ⊆ L*(T.erase t) := by
  intro d hd
  obtain ⟨n,h⟩ := mem_erase.mp hd
  obtain ⟨a,ha,v,hv,e⟩ := mem_mul.mp (hit h)
  exact mem_mul.mpr ⟨a,ha,v,mem_erase.mpr ⟨fun f => n (leaf d h a (sub ha) (f ▸ e)),hv⟩,e⟩

theorem PrivateBlock.bound (pr : PrivateBlock A L R) (l : L ⊆ A) (r : R ⊆ A)
    (sep : Disjoint L R) (ht : T.Nonempty) (left : D ⊆ L*T) (right : D ⊆ R*T) :
    #D < #T := by
  induction D using Finset.strongInductionOn generalizing T with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h|ne
    · rw [h,card_empty];exact card_pos.mpr ht
    obtain ⟨x,hx,side⟩ := pr D⁻¹ ne.inv
    have inD : x⁻¹ ∈ D := by simpa using inv_mem_inv hx
    have h : ∃ t ∈ T, ∀ d ∈ D, ∀ b ∈ A, b*t = d → d = x⁻¹ :=
      side.elim (private_leaf hx left) (private_leaf hx right)
    obtain ⟨t,hT,leaf⟩ := h
    have other : (T.erase t).Nonempty := by
      obtain ⟨a,ha,s,hs,e⟩ := mem_mul.mp (left inD)
      obtain ⟨b,hb,w,hw,f⟩ := mem_mul.mp (right inD)
      by_cases st : s = t
      · refine ⟨w,mem_erase.mpr ⟨?_,hw⟩⟩
        intro wt
        have ab : a = b := mul_right_cancel (e.trans (by rw [st,← wt];exact f.symm))
        exact disjoint_left.mp sep ha (ab.symm ▸ hb)
      exact ⟨s,mem_erase.mpr ⟨st,hs⟩⟩
    have low := ih _ (erase_ssubset inD) other (drop_leaf l left leaf) (drop_leaf r right leaf)
    rw [card_erase_of_mem inD,card_erase_of_mem hT] at low
    omega

theorem PrivateBlock.contacts (pr : PrivateBlock A L R) (l : L ⊆ A) (r : R ⊆ A)
    (sep : Disjoint L R) (ht : T.Nonempty) :
    #(L*T ∩ (R*T)) < #T := pr.bound l r sep ht inter_subset_left inter_subset_right

#print axioms ActiveIn.private_block
#print axioms private_leaf
#print axioms drop_leaf
#print axioms PrivateBlock.bound
#print axioms PrivateBlock.contacts

end Kourovka.«20.12»

/-!
## Comparing single products with suffix support
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {L A B R C V E S : Finset G} {J : Subgroup G} {v p : G}

/-- There are at least as many single triple products as distinct suffixes. -/
def EnoughSingles (L B C : Finset G) : Prop :=
  ∃ S : Finset G, #(B*C) ≤ #S ∧ ∀ p ∈ S, SingleAt L B C p

theorem enough_of_exceptions (one : ∀ p ∈ L*B*C, p ∉ E → SingleAt L B C p)
    (bound : #(B*C) + #E ≤ #(L*B*C)) : EnoughSingles L B C := by
  refine ⟨(L*B*C) \ E,?_,fun _ h => one _ (mem_sdiff.mp h).1 (mem_sdiff.mp h).2⟩
  have sub : L*B*C ⊆ (L*B*C) \ E ∪ E := by
    intro z hz
    by_cases e : z ∈ E
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,e⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem SingleAt.both (s : SingleAt L B C p) (bad : ¬ Triple A B C)
    (eq : A = L ∪ R) : p ∈ L*(B*C) ∩ (R*(B*C)) := by
  rw [← mul_assoc,← mul_assoc]
  refine mem_inter.mpr ⟨s.mem,?_⟩
  obtain ⟨a,ha,b,hb,c,hc,rfl,one⟩ := s
  by_contra k
  apply bad
  rw [eq]
  refine ⟨a,mem_union_left _ ha,b,hb,c,hc,?_⟩
  intro i hi j hj z hz e
  rcases mem_union.mp hi with il|ir
  · exact one i il j hj z hz e
  exact (k (by rw [← e];exact mul_mem_mul (mul_mem_mul ir hj) hz)).elim

theorem PrivateBlock.singles (pr : PrivateBlock A L R) (bad : ¬ Triple A B C)
    (eq : A = L ∪ R) (sep : Disjoint L R) (hb : B.Nonempty) (hc : C.Nonempty)
    (all : ∀ p ∈ S, SingleAt L B C p) : #S < #(B*C) := by
  exact pr.bound (by rw [eq];exact subset_union_left) (by rw [eq];exact subset_union_right)
    sep (hb.mul hc) (fun _ h => (mem_inter.mp ((all _ h).both bad eq)).1)
    (fun _ h => (mem_inter.mp ((all _ h).both bad eq)).2)

theorem EnoughSingles.triple (h : EnoughSingles L B C) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) (hb : B.Nonempty) (hc : C.Nonempty) :
    Triple A B C := by
  obtain ⟨S,le,one⟩ := h
  exact by_contra fun bad => (pr.singles bad eq sep hb hc one).not_ge le

theorem EnoughSingles.shift (h : EnoughSingles L B C) (v : G) :
    EnoughSingles L B (band C v) := by
  obtain ⟨S,le,one⟩ := h
  refine ⟨band S v,by rwa [mul_band,card_band,card_band],?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_band.mp hp
  exact (one q hq).band _

theorem ApartColumns.products (sep : ApartColumns J C V) (sub : ∀ p ∈ L*B, p ∈ J) :
    Disjoint (L*B*C) (L*B*V) := by
  apply disjoint_left.mpr
  intro g h k
  obtain ⟨a,ha,c,hc,rfl⟩ := mem_mul.mp h
  obtain ⟨b,hb,t,ht,e⟩ := mem_mul.mp k
  apply sep c hc t ht
  rw [show t*c⁻¹ = b⁻¹*a by rw [show a = b*t*c⁻¹ by rw [e,mul_inv_cancel_right]];group]
  exact J.mul_mem (J.inv_mem (sub _ hb)) (sub _ ha)

theorem EnoughSingles.separate (h : EnoughSingles L B C) (k : EnoughSingles L B V)
    (dis : Disjoint (L*B*C) (L*B*V)) : EnoughSingles L B (C ∪ V) := by
  obtain ⟨S,le,one⟩ := h
  obtain ⟨T,lt,two⟩ := k
  have sep := disjoint_left.mp dis
  have d : Disjoint S T := disjoint_left.mpr fun _ hs ht => sep (one _ hs).mem (two _ ht).mem
  refine ⟨S ∪ T,?_,?_⟩
  · rw [mul_union,card_union_of_disjoint d]
    exact (card_union_le _ _).trans (Nat.add_le_add le lt)
  intro g hg
  rcases mem_union.mp hg with hs|ht
  · apply (one _ hs).extend subset_union_left
    intro a ha c hc e
    exact (mem_union.mp hc).resolve_right fun hv => sep (one _ hs).mem
      (by rw [← e];exact mul_mem_mul ha hv)
  apply (two _ ht).extend subset_union_right
  intro a ha c hc e
  exact (mem_union.mp hc).resolve_left fun hv => sep (by rw [← e];exact mul_mem_mul ha hv)
    (two _ ht).mem

theorem EnoughSingles.columns (sub : ∀ p ∈ L*B, p ∈ J)
    (hc : C.Nonempty) (all : ∀ v ∈ C, EnoughSingles L B (column J C v)) :
    EnoughSingles L B C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨c,hc⟩ := hc
    let P := column J C c
    let R := C \ P
    have p : P ⊆ C := column_subset
    have eq : P ∪ R = C := union_sdiff_of_subset p
    have d := all _ hc
    change EnoughSingles L B P at d
    rcases R.eq_empty_or_nonempty with e|ne
    · rw [e,union_empty] at eq
      exact eq ▸ d
    have lt : R ⊂ C :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hc)).2 (column_center J hc)⟩
    have f := ih R lt ne (fun v hv => by
      rw [column_disjoint hv]
      exact all v (mem_sdiff.mp hv).1)
    have sep : ApartColumns J P R := fun a ha v hv k => (mem_sdiff.mp hv).2
      (column_link ha (mem_column.mpr ⟨(mem_sdiff.mp hv).1,k⟩))
    rw [← eq]
    exact d.separate f (sep.products sub)

#print axioms enough_of_exceptions
#print axioms SingleAt.both
#print axioms PrivateBlock.singles
#print axioms EnoughSingles.triple
#print axioms EnoughSingles.shift
#print axioms ApartColumns.products
#print axioms EnoughSingles.separate
#print axioms EnoughSingles.columns

end Kourovka.«20.12»

/-!
## Local proportions for an ordinary pair
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y v h i : G} {B L : Finset G}

omit [DecidableEq G] in
theorem StraightGrid.shear (d : StraightGrid x y) : StraightGrid x⁻¹ (x⁻¹*y) := by
  refine ⟨d.up,?_⟩
  rintro z ⟨hx,hy⟩
  have e : x ∈ Subgroup.zpowers z := by simpa using (Subgroup.zpowers z).inv_mem hx
  exact d.not_cyclic z ⟨e,by simpa using (Subgroup.zpowers z).mul_mem e hy⟩

omit [DecidableEq G] in
theorem StraightGrid.exchange (d : StraightGrid x y) : StraightGrid y x :=
  ⟨d.up,fun z h => d.not_cyclic z h.symm⟩

theorem StraightGrid.only (d : StraightGrid x y) (p : G)
    (h : Multiple {1,x⁻¹} {1,x,y} p) : p = 1 :=
  small_block (up_inv_ne d.up d.xne) d.off_axis h

theorem two_suffix_count (key : h ∈ B) (hit : h*i ∈ B) (n : #B ≤ 3) :
    #(B*{1,i}) ≤ 5 := by
  let D := band B i
  have eq : B*{1,i} = B ∪ D := by
    ext z
    simp only [mem_mul,mem_insert,mem_singleton,mem_union,D,mem_band]
    constructor
    · rintro ⟨a,ha,k,e|e,f⟩
      · left; rwa [← f,e,mul_one]
      exact .inr ⟨a,ha,e ▸ f⟩
    rintro (k|⟨a,ha,e⟩)
    · exact ⟨_,k,1,.inl rfl,mul_one _⟩
    exact ⟨a,ha,i,.inr rfl,e⟩
  have pos : 0 < #(B ∩ D) := card_pos.mpr
    ⟨_,mem_inter.mpr ⟨hit,mem_band.mpr ⟨_,key,rfl⟩⟩⟩
  have count := card_union_add_card_inter B D
  have size : #D = #B := card_band _ _
  rw [eq]
  omega

theorem StraightGrid.sole_enough (d : StraightGrid x y)
    (size : #({1,x,y} : Finset G) ≤ 3) (v : G) :
    EnoughSingles {1,x⁻¹} {1,x,y} {v} := by
  apply enough_of_exceptions (E := {v})
  · intro p hp off
    exact single_at_last d.only hp off fun _ _ _ ha _ _ _ hb _ _ =>
      (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm
  have mul (D : Finset G) : D*{v} = band D v := by
    ext p
    simp only [mem_mul,mem_band,mem_singleton,exists_eq_left]
  rw [five_grid,mul,mul,card_band,card_band,d.five_count,card_singleton]
  omega

theorem StraightGrid.pair_enough (d : StraightGrid x y) (ord : y^2 ≠ x^2)
    (w : L*B = fiveGrid x y) (one : ∀ p, Multiple L B p → p = 1)
    (suffix : #(B*{1,y⁻¹}) ≤ 5) : EnoughSingles L B {1,y⁻¹} := by
  have sep := d.ordinary ord
  apply enough_of_exceptions (E := {1,x⁻¹,y⁻¹})
  · exact fun _ hp off => plain_pair_single sep w one hp off
  have le : #({1,x⁻¹,y⁻¹} : Finset G) ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  rw [w,grid_pair_eq,d.pair_count sep]
  omega

theorem StraightGrid.second_enough (d : StraightGrid x y)
    (ord : (x⁻¹*y)^2 ≠ (x⁻¹)^2) (size : #({1,x,y} : Finset G) ≤ 3) (v : G) :
    EnoughSingles {1,x⁻¹} {1,x,y} {v,y⁻¹*x*v} := by
  have suffix : #(({1,x,y} : Finset G)*{1,(x⁻¹*y)⁻¹}) ≤ 5 :=
    two_suffix_count (h := y) (by simp) (by simp) size
  have k := d.shear.pair_enough ord ((five_grid x y).trans (grid_flip x y)) d.only suffix
  simpa only [band,image_insert,image_singleton,one_mul,mul_inv_rev,inv_inv] using k.shift v

#print axioms StraightGrid.shear
#print axioms StraightGrid.exchange
#print axioms StraightGrid.only
#print axioms two_suffix_count
#print axioms StraightGrid.sole_enough
#print axioms StraightGrid.pair_enough
#print axioms StraightGrid.second_enough

end Kourovka.«20.12»

/-!
## The two different row ratios of 85
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v c w : G} {C : Finset G} {J : Subgroup G}

structure MixedRows (x y u : G) (C : Finset G) : Prop where
  up : HasUniqueNProd 2 G
  bad : ¬ Triple {1,x⁻¹,u,u*y⁻¹} {1,x,y} C
  size : #({1,x,y} : Finset G) = 3
  last : C.Nonempty

/-- Apart from at most one last entry, each entry belongs to an x,y collision. -/
def PairedEnds (x y : G) (C : Finset G) : Prop :=
  ∃ w : G, ∀ c ∈ C, c = w ∨ ∃ a ∈ C, ∃ b ∈ C, x*a = y*b ∧ (c = a ∨ c = b)

omit [DecidableEq G] in
theorem PairedEnds.swap (h : PairedEnds x y C) : PairedEnds y x C := by
  obtain ⟨w,k⟩ := h
  refine ⟨w,fun c hc => ?_⟩
  rcases k c hc with e|⟨a,ha,b,hb,f,g⟩
  · exact .inl e
  exact .inr ⟨b,hb,a,ha,f.symm,g.symm⟩

theorem paired_85 (x y v w : G) : PairedEnds x y {1,y⁻¹*x,v,y⁻¹*x*v,w} := by
  refine ⟨w,?_⟩
  intro c hc
  simp only [mem_insert,mem_singleton] at hc
  rcases hc with e|e|e|e|e
  · exact .inr ⟨1,by simp,y⁻¹*x,by simp,by simp,.inl e⟩
  · exact .inr ⟨1,by simp,y⁻¹*x,by simp,by simp,.inr e⟩
  · exact .inr ⟨v,by simp,y⁻¹*x*v,by simp,by group,.inl e⟩
  · exact .inr ⟨v,by simp,y⁻¹*x*v,by simp,by group,.inr e⟩
  exact .inl e

theorem MixedRows.grid (d : MixedRows x y u C) : StraightGrid x y :=
  ⟨d.up, noncyclic_three d.up d.bad (by simp) d.size d.last⟩

theorem MixedRows.swap (d : MixedRows x y u C) : MixedRows y x u⁻¹ C := by
  have h := move_bad d.bad u⁻¹ 1 1 1
  have eq : move u⁻¹ 1 ({1,x⁻¹,u,u*y⁻¹} : Finset G) = {1,y⁻¹,u⁻¹,u⁻¹*x⁻¹} := by
    ext a
    simp [move,image_insert,image_singleton]
    tauto
  have flip : ({1,x,y} : Finset G) = {1,y,x} := by ext z; simp [or_comm]
  rw [eq,show move 1 1 ({1,x,y} : Finset G) = {1,y,x} by simp [move,flip],
    show move 1 1 C = C by simp [move]] at h
  exact ⟨d.up,h,by rw [← flip,d.size],d.last⟩

theorem MixedRows.live (d : MixedRows x y u C) (hx : x ∈ J) (hy : y ∈ J) (out : u ∉ J) :
    ActiveIn (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C {1,u} := by
  apply block_active d.bad out (L := {1,x⁻¹}) (M := {1,y⁻¹})
    (by simp [J.inv_mem hx]) (by simp [J.inv_mem hy]) (by simp [hx,hy]) _ d.grid.only
  · have flip : ({1,x,y} : Finset G) = {1,y,x} := by ext z; simp [or_comm]
    rw [flip]
    exact d.grid.exchange.only
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with e|e|e|e <;> subst i
  · left;simp
  · left;simp
  · exact .inr ⟨1,by simp,(mul_one _).symm⟩
  exact .inr ⟨y⁻¹,by simp,rfl⟩

theorem MixedRows.few (d : MixedRows x y u C) (ends : PairedEnds x y C) :
    ∀ a b, CommonLast (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C 1 u a →
      CommonLast (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C 1 u b → a = b := by
  obtain ⟨w,cover⟩ := ends
  have ne : x ≠ y := fun h => d.grid.off_axis (h ▸ Subgroup.mem_zpowers x)
  have ux : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 x := ⟨by simp,x⁻¹,by simp,by simp⟩
  have uy : Uses {1,x⁻¹,u,u*y⁻¹} {1,x,y} u y := ⟨by simp,u*y⁻¹,by simp,by simp⟩
  have lone (t : G) (h : CommonLast (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C 1 u t) :
      t = w := by
    rcases cover t h.1 with e|⟨a,ha,b,hb,f,e|e⟩
    · exact e
    · subst t
      exact (ne (ux.free_cell h.2.1 (by simp : y ∈ ({1,x,y} : Finset G)) hb f.symm).1.symm).elim
    subst t
    exact (ne (uy.free_cell h.2.2 (by simp : x ∈ ({1,x,y} : Finset G)) ha f).1).elim
  exact fun a b ha hb => (lone a ha).trans (lone b hb).symm

theorem MixedRows.private_block (d : MixedRows x y u C) (ends : PairedEnds x y C)
    (hf : ActiveIn (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C {1,u}) :
    PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹} := by
  have mp : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} 1 :=
    ⟨1,by simp,1,by simp,x⁻¹,by simp,x,by simp,(inv_ne_one.mpr d.grid.xne).symm,by simp,by simp⟩
  apply hf.private_block d.up mp d.last (d.few ends)
  · intro a ha
    apply mem_rowSet.mpr
    rcases mem_insert.mp ha with h|h
    · subst a; exact ⟨by simp,1,by simp,by simp⟩
    rw [mem_singleton.mp h];exact ⟨by simp,x,by simp,by simp⟩
  intro a ha
  apply mem_rowSet.mpr
  rcases mem_insert.mp ha with h|h
  · subst a;exact ⟨by simp,1,by simp,by simp⟩
  rw [mem_singleton.mp h];exact ⟨by simp,y,by simp,by simp⟩

#print axioms PairedEnds.swap
#print axioms paired_85
#print axioms MixedRows.grid
#print axioms MixedRows.swap
#print axioms MixedRows.live
#print axioms MixedRows.few
#print axioms MixedRows.private_block

end Kourovka.«20.12»

/-!
## An obstruction for any number of paired columns in the mixed case
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u : G} {C V : Finset G} {J : Subgroup G}

theorem StraightGrid.one_ordinary (d : StraightGrid x y) :
    (x⁻¹*y)^2 ≠ (x⁻¹)^2 ∨ (y⁻¹*x)^2 ≠ (y⁻¹)^2 := by
  by_contra! both
  have dy : (y⁻¹*x)^2 = x^2 := by
    simpa only [← inv_pow,mul_inv_rev,inv_inv] using congrArg Inv.inv both.1
  have e : y^2 = (x^2)⁻¹ := by
    rw [← dy,both.2,inv_pow,inv_inv]
  have inv : x*y*x⁻¹ = y⁻¹ := by
    rw [show x*y*x⁻¹ = x^2*(x⁻¹*y)^2*y⁻¹ by rw [pow_two,pow_two];group,both.1]
    group
  apply up_inv_ne d.up (positive_power_ne d.up d.yne (show 0 < 2 by decide))
  calc
    _ = x*y^2*x⁻¹ := by rw [← inv_pow,← inv,pow_two,pow_two];group
    _ = y^2 := by rw [e];group

/-- The last block is a singleton or a pair along the indicated middle ratio. -/
def RatioBlock (x y : G) (V : Finset G) : Prop :=
  ∃ v : G, V = {v} ∨ V = {v,y⁻¹*x*v}

theorem RatioBlock.swap (h : RatioBlock x y V) : RatioBlock y x V := by
  obtain ⟨v,e|e⟩ := h
  · exact ⟨_,.inl e⟩
  exact ⟨y⁻¹*x*v,.inr (by rw [e,show x⁻¹*y*(y⁻¹*x*v) = v by group,pair_comm])⟩

theorem RatioBlock.small (h : RatioBlock x y V) : #V ≤ 2 := by
  obtain ⟨v,e|e⟩ := h
  · rw [e];simp
  rw [e];exact (card_insert_le _ _).trans (by simp)

theorem MixedRows.parts (x y u : G) :
    ({1,x⁻¹,u,u*y⁻¹} : Finset G) = {1,x⁻¹} ∪ {u,u*y⁻¹} := by
  ext t
  simp only [mem_insert,mem_singleton,mem_union]
  tauto

theorem MixedRows.full (d : MixedRows x y u C) : #({1,x⁻¹,u,u*y⁻¹} : Finset G) = 4 :=
  (full_grid d.up d.bad (by simp) (by simp) d.last
    ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)) d.size.le).1

theorem MixedRows.disjoint (d : MixedRows x y u C) :
    Disjoint ({1,x⁻¹} : Finset G) {u,u*y⁻¹} := by
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  have k := card_union_add_card_inter ({1,x⁻¹} : Finset G) {u,u*y⁻¹}
  rw [← MixedRows.parts,d.full] at k
  have l : #({1,x⁻¹} : Finset G) ≤ 2 := (card_insert_le _ _).trans (by simp)
  have r : #({u,u*y⁻¹} : Finset G) ≤ 2 := (card_insert_le _ _).trans (by simp)
  omega

theorem MixedRows.out (d : MixedRows x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (light : ∀ c ∈ C, #(column J C c) ≤ 3) : u ∉ J := by
  intro hu
  obtain ⟨c,hc⟩ := d.last
  have b := bad_column d.bad J (by simp [J.inv_mem hx,hu,J.mul_mem hu (J.inv_mem hy)])
    (by simp [hx,hy]) c
  have n := (full_grid d.up b (by simp) (by simp) ⟨_,column_center J hc⟩ d.full.le d.size.le).2.2
  have f := light c hc
  omega

theorem MixedRows.too_many (d : MixedRows x y u C) (ends : PairedEnds x y C)
    (h : ActiveIn (({1,x⁻¹,u,u*y⁻¹} : Finset G)*{1,x,y}) C {1,u})
    (all : EnoughSingles {1,x⁻¹} {1,x,y} C) : False :=
  d.bad (all.triple (d.private_block ends h) (MixedRows.parts _ _ _) d.disjoint (by simp) d.last)

theorem MixedRows.no_ordinary (d : MixedRows x y u C) (ends : PairedEnds x y C)
    (hx : x ∈ J) (hy : y ∈ J) (all : ∀ c ∈ C, RatioBlock x y (column J C c))
    (ord : (x⁻¹*y)^2 ≠ (x⁻¹)^2) : False := by
  have hu := d.out hx hy fun c hc => (all c hc).small.trans (by decide)
  apply d.too_many ends (d.live hx hy hu)
  apply EnoughSingles.columns (five_grid_mem hx hy) d.last
  intro c hc
  obtain ⟨v,e|e⟩ := all c hc
  · rw [e];exact d.grid.sole_enough d.size.le v
  rw [e]; exact d.grid.second_enough ord d.size.le v

theorem MixedRows.no_paired (d : MixedRows x y u C) (ends : PairedEnds x y C)
    (hx : x ∈ J) (hy : y ∈ J) (all : ∀ c ∈ C, RatioBlock x y (column J C c)) : False := by
  rcases d.grid.one_ordinary with ord|ord
  · exact d.no_ordinary ends hx hy all ord
  exact d.swap.no_ordinary ends.swap hy hx (fun c hc => (all c hc).swap) ord

#print axioms StraightGrid.one_ordinary
#print axioms RatioBlock.swap
#print axioms RatioBlock.small
#print axioms MixedRows.parts
#print axioms MixedRows.full
#print axioms MixedRows.disjoint
#print axioms MixedRows.out
#print axioms MixedRows.too_many
#print axioms MixedRows.no_ordinary
#print axioms MixedRows.no_paired

end Kourovka.«20.12»

/-!
## The three distinct cosets of 85 need too many contacts
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v a b w : G} {C P Q : Finset G} {J : Subgroup G}

theorem same_second (x y a : G) : SameColumn (middleGroup x y) {a,y⁻¹*x*a} :=
  Paired.same (a := a) (.inr rfl)

theorem ratio_blocks (p : SameColumn J P) (q : SameColumn J Q)
    (eq : C = P ∪ (Q ∪ {w})) (ha : a ∈ P) (hb : b ∈ Q)
    (ab : position J a ≠ position J b) (aw : position J a ≠ position J w)
    (bw : position J b ≠ position J w) (hp : RatioBlock x y P) (hq : RatioBlock x y Q) :
    ∀ c ∈ C, RatioBlock x y (column J C c) := by
  have sep := p.away q ha hb ab
  have r := SameColumn.single J w
  have pw := p.away r ha (by simp) aw
  have qw := q.away r hb (by simp) bw
  intro c hc
  rw [eq,mem_union,mem_union] at hc
  rcases hc with h|h|h
  · rwa [p.is_column (sep.union_right pw) eq h]
  · rwa [q.is_column (sep.symm.union_right qw) (by rw [eq,union_left_comm]) h]
  rw [r.is_column (pw.symm.union_right qw.symm) (by rw [eq,← union_assoc,union_comm]) h]
  exact ⟨_,.inl rfl⟩

theorem shape_85 (x y v w : G) :
    ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G) = {1,y⁻¹*x*1} ∪ ({v,y⁻¹*x*v} ∪ {w}) := by
  ext c
  simp only [mem_union,mem_insert,mem_singleton,mul_one]
  tauto

theorem MixedRows.merge85 (d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w}) :
    position (middleGroup x y) 1 = position (middleGroup x y) v ∨
    position (middleGroup x y) 1 = position (middleGroup x y) w ∨
    position (middleGroup x y) v = position (middleGroup x y) w := by
  by_contra! diff
  exact d.no_paired (paired_85 _ _ _ _) (middle_x x y) (middle_y x y)
    (ratio_blocks (same_second _ _ 1) (same_second _ _ v) (shape_85 _ _ _ _)
      (by simp) (by simp) diff.1 diff.2.1 diff.2.2 ⟨1,.inr rfl⟩ ⟨v,.inr rfl⟩)

theorem merger_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    v ∈ middleGroup x y ∨ w ∈ middleGroup x y ∨ v*w⁻¹ ∈ middleGroup x y := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  simpa [position_eq] using d.merge85

#print axioms same_second
#print axioms ratio_blocks
#print axioms shape_85
#print axioms MixedRows.merge85
#print axioms merger_85

end Kourovka.«20.12»
