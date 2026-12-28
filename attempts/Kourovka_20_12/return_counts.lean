/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import column_bounds
public import repeated_layers

@[expose] public section

/-!
## Unequal demands between two opposite pieces
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B L C V Y S : Finset G} {x y u p q d c : G} {J : Subgroup G}

def Across (L B C V : Finset G) (u : G) : Prop :=
  ∀ p, SingleAt L B C p → u⁻¹*p ∈ L*B*V ∧ u*p ∈ L*B*V

theorem SingleAt.mem (h : SingleAt L B C p) : p ∈ L*B*C := by
  obtain ⟨a,ha,b,hb,c,hc,rfl,_⟩ := h
  exact mul_mem_mul (mul_mem_mul ha hb) hc

theorem SingleAt.unpad (h : SingleAt L B (C*Y) (p*q)) (hp : p ∈ L*B*C) (hq : q ∈ Y) :
    SingleAt L B C p := by
  obtain ⟨v,hv,c,hc,rfl⟩ := mem_mul.mp hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hv
  obtain ⟨i,_,j,_,k,_,_,one⟩ := h
  refine ⟨a,ha,b,hb,c,hc,rfl,?_⟩
  intro r hr s hs t ht e
  obtain ⟨er,es,et⟩ := one r hr s hs _ (mul_mem_mul ht hq) (by rw [← mul_assoc (r*s),e])
  obtain ⟨ea,eb,ec⟩ := one a ha b hb _ (mul_mem_mul hc hq) (mul_assoc _ _ _).symm
  exact ⟨er.trans ea.symm,es.trans eb.symm,mul_right_cancel (et.trans ec.symm)⟩

omit [DecidableEq G] in
theorem Triple.at_output (h : Triple L B C) : ∃ p, SingleAt L B C p := by
  obtain ⟨a,ha,b,hb,c,hc,one⟩ := h
  exact ⟨_,a,ha,b,hb,c,hc,rfl,one⟩

theorem sole_gap (h2 : HasUniqueNProd 2 G) (hl : L.Nonempty) (hb : B.Nonempty)
    (hc : C.Nonempty) (comm : CommutingSet L)
    (sole : ∀ p, SingleAt L B C p → p = d)
    (ne : x ≠ 1) : d*x ∉ L*B*C ∨ d*x⁻¹ ∉ L*B*C := by
  by_contra! both
  let Y : Finset G := {1,x}
  have neY : Y.Nonempty := by simp [Y]
  obtain ⟨g,hg⟩ := (commutative_left h2 hl hb (hc.mul neY) comm).at_output
  have gm := hg.mem
  rw [← mul_assoc] at gm
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp gm
  have e := sole p (hg.unpad hp hq)
  subst p
  simp only [Y,mem_insert,mem_singleton] at hq
  rcases hq with hq|hq <;> subst q
  · have f : SingleAt L B (C*Y) (d*x⁻¹*x) := by rwa [inv_mul_cancel_right,← mul_one d]
    have out := sole _ (f.unpad both.2 (by simp [Y]))
    exact ne (inv_eq_one.mp (mul_left_cancel (out.trans (mul_one d).symm)))
  have f : SingleAt L B (C*Y) (d*x*1) := by rwa [mul_one]
  have out := sole _ (f.unpad both.1 (by simp [Y]))
  exact ne (mul_left_cancel (out.trans (mul_one d).symm))

theorem Across.fits (h : Across L B C V u) (single : SingleAt L B C p) :
    u⁻¹*p ∈ returns (u^2) (L*B*V) := by
  obtain ⟨back,fwd⟩ := h p single
  exact mem_returns.mpr ⟨back,by rw [pow_two,mul_assoc u,mul_inv_cancel_left];exact fwd⟩

theorem Across.count (h : Across L B C V u) (all : ∀ p ∈ S, SingleAt L B C p) :
    #S ≤ #(returns (u^2) (L*B*V)) :=
  card_le_card_of_injOn (u⁻¹*·) (fun p hp => h.fits (all p hp))
    (fun _ _ _ _ e => mul_left_cancel e)

theorem Across.sole (h : Across L B C V u) (one : #(returns (u^2) (L*B*V)) ≤ 1)
    (p0 : SingleAt L B C p) : ∀ q, SingleAt L B C q → q = p :=
  fun _ hq => mul_left_cancel (card_le_one.mp one _ (h.fits hq) _ (h.fits p0))

def SameColumn (J : Subgroup G) (C : Finset G) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a*b⁻¹ ∈ J

def ApartColumns (J : Subgroup G) (C V : Finset G) : Prop :=
  ∀ c ∈ C, ∀ v ∈ V, v*c⁻¹ ∉ J

omit [DecidableEq G] in
theorem SameColumn.single (J : Subgroup G) (c : G) : SameColumn J {c} := by
  simp [SameColumn]

omit [DecidableEq G] in
theorem SameColumn.column (J : Subgroup G) (C : Finset G) (v : G) :
    SameColumn J (column J C v) := by
  intro a ha b hb
  simpa only [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] using
    J.mul_mem (mem_column.mp ha).2 (J.inv_mem (mem_column.mp hb).2)

omit [DecidableEq G] in
theorem ApartColumns.symm (sep : ApartColumns J C V) : ApartColumns J V C := by
  intro a ha b hb e
  exact sep b hb a ha (by simpa only [mul_inv_rev,inv_inv] using J.inv_mem e)

theorem SameColumn.mul (h : SameColumn J C) (sub : ∀ a ∈ A, a ∈ J) :
    SameColumn J (A*C) := by
  intro a ha b hb
  obtain ⟨i,hi,c,hc,rfl⟩ := mem_mul.mp ha
  obtain ⟨j,hj,d,hd,rfl⟩ := mem_mul.mp hb
  rw [mul_inv_rev,← mul_assoc (i*c),mul_assoc i c]
  exact J.mul_mem (J.mul_mem (sub _ hi) (h c hc d hd)) (J.inv_mem (sub _ hj))

theorem Across.of_columns (bad : ¬ Triple (({1,u} : Finset G)*L) B (C ∪ V))
    (stay : ∀ a ∈ L*B, a ∈ J) (sep : u ∉ J)
    (h : SameColumn J C) (apart : ApartColumns J C V) : Across L B C V u := by
  intro p hp
  obtain ⟨b,hb,c,hc,e⟩ := mem_mul.mp hp.mem
  have ext : SingleAt L B (C ∪ V) p := by
    apply hp.extend subset_union_left
    intro a ha v hv f
    apply (mem_union.mp hv).resolve_right
    intro k
    apply apart c hc v k
    rw [show v*c⁻¹ = a⁻¹*b by
      rw [show b = a*v*c⁻¹ by rw [f,←e,mul_inv_cancel_right]];group]
    exact J.mul_mem (J.inv_mem (stay _ ha)) (stay _ hb)
  obtain ⟨back,fwd⟩ := ext.neighbors bad
  rw [mul_union] at back fwd
  have same := h.mul stay
  refine ⟨(mem_union.mp back).resolve_left (fun k => sep ?_),
    (mem_union.mp fwd).resolve_left (fun k => sep ?_)⟩
  · simpa only [mul_inv_cancel_right,inv_inv] using J.inv_mem (same _ k _ hp.mem)
  · simpa only [mul_inv_cancel_right] using same _ k _ hp.mem

#print axioms SingleAt.mem
#print axioms SingleAt.unpad
#print axioms Triple.at_output
#print axioms sole_gap
#print axioms Across.fits
#print axioms Across.count
#print axioms Across.sole
#print axioms SameColumn.single
#print axioms SameColumn.column
#print axioms ApartColumns.symm
#print axioms SameColumn.mul
#print axioms Across.of_columns

end Kourovka.«20.12»

/-!
## Two required returns across an opposite block
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {x y u c v d : G} {B C L V : Finset G}

def Flanked (L B V : Finset G) : Prop :=
  ∀ a ∈ L*B*V, SingleAt L B V a ∨
    ∃ r : G, r ≠ 1 ∧ SingleAt L B V (a*r) ∧ SingleAt L B V (a*r⁻¹)

theorem Across.flanks (a : Across L B C V u) (b : Across L B V C u)
    (h2 : HasUniqueNProd 2 G) (ne : u ≠ 1) (fr : Flanked L B V) (s : SingleAt L B C d) :
    ∃ r : G, r ≠ 1 ∧ d*r ∈ L*B*C ∧ d*r⁻¹ ∈ L*B*C := by
  obtain ⟨left,right⟩ := a d s
  rcases fr _ left with one|⟨r,n,p,q⟩
  case inr =>
    refine ⟨r,n,?_,?_⟩
    · simpa only [← mul_assoc,mul_inv_cancel,one_mul] using (b _ p).2
    · simpa only [← mul_assoc,mul_inv_cancel,one_mul] using (b _ q).2
  rcases fr _ right with two|⟨r,n,p,q⟩
  case inr =>
    refine ⟨r,n,?_,?_⟩
    · simpa only [← mul_assoc,inv_mul_cancel,one_mul] using (b _ p).1
    · simpa only [← mul_assoc,inv_mul_cancel,one_mul] using (b _ q).1
  let r := (u⁻¹*d)⁻¹*(u*d)
  have nr : r ≠ 1 := fun e => up_inv_ne h2 ne (mul_right_cancel (inv_mul_eq_one.mp e))
  refine ⟨r,nr,?_,?_⟩
  · rw [show d*r = u*(u*d) by dsimp [r];group]
    exact (b _ two).2
  rw [show d*r⁻¹ = u⁻¹*(u⁻¹*d) by dsimp [r];group]
  exact (b _ one).1

theorem Across.two_returns (a : Across L B C V u) (b : Across L B V C u)
    (h2 : HasUniqueNProd 2 G) (ne : u ≠ 1) (fr : Flanked L B V)
    (hl : L.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (comm : CommutingSet L) :
    2 ≤ #(returns (u^2) (L*B*V)) := by
  obtain ⟨d,s⟩ := (commutative_left h2 hl hb hc comm).at_output
  obtain ⟨r,n,p,q⟩ := a.flanks b h2 ne fr s
  by_contra! low
  exact (sole_gap h2 hl hb hc comm (a.sole (by omega) s) n).elim (fun k => k p) (fun k => k q)

theorem comm_pair (x : G) : CommutingSet ({1,x} : Finset G) := by
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    first | exact Commute.one_left _ | exact Commute.one_right _ | exact Commute.refl _

theorem TwoLayers.single_cell (d : TwoLayers x y u C) (c : G)
    (h : v ∈ fiveGrid x y) (n : v ≠ 1) : SingleAt {1,x⁻¹} {1,x,y} {c} (v*c) := by
  apply single_at_last d.only
  · exact mul_mem_mul (by rw [five_grid];exact h) (by simp)
  · exact fun k => n (mul_right_cancel ((mem_singleton.mp k).trans (one_mul c).symm))
  exact fun _ _ _ ha _ _ _ hb _ _ => (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm

theorem TwoLayers.flanked (d : TwoLayers x y u C) (c : G) :
    Flanked {1,x⁻¹} {1,x,y} {c} := by
  intro a ha
  rw [five_grid] at ha
  obtain ⟨v,hv,k,hk,rfl⟩ := mem_mul.mp ha
  have eq := mem_singleton.mp hk
  subst c
  by_cases ev : v = 1
  · subst v
    rw [one_mul]
    right
    refine ⟨k⁻¹*x*k,?_,?_,?_⟩
    · intro e
      exact d.xne (by rw [show x = k*(k⁻¹*x*k)*k⁻¹ by group,e];group)
    · rw [show k*(k⁻¹*x*k) = x*k by group]
      exact d.single_cell _ (by simp [fiveGrid]) d.xne
    rw [show k*(k⁻¹*x*k)⁻¹ = x⁻¹*k by group]
    exact d.single_cell _ (by simp [fiveGrid]) (inv_ne_one.mpr d.xne)
  exact .inl (d.single_cell _ hv ev)

theorem TwoLayers.no_opposite_single (d : TwoLayers x y u C) (hy : Beyond x y)
    (a : Across {1,x⁻¹} {1,x,y} V {c} u)
    (b : Across {1,x⁻¹} {1,x,y} {c} V u) (hv : V.Nonempty) : False := by
  have k := a.two_returns b d.up d.une (d.flanked c) (by simp) (by simp) hv (comm_pair _)
  have eq : ({1,x⁻¹} : Finset G)*{1,x,y}*{c} = band (fiveGrid x y) c := by
    rw [five_grid]
    ext p
    simp only [mem_mul,mem_band,mem_singleton,exists_eq_left]
  rw [eq,band_returns] at k
  have le := five_returns d.up hy (d.avoid (show 0 < 2 by decide))
  omega

#print axioms Across.flanks
#print axioms Across.two_returns
#print axioms comm_pair
#print axioms TwoLayers.single_cell
#print axioms TwoLayers.flanked
#print axioms TwoLayers.no_opposite_single

end Kourovka.«20.12»

/-!
## Two occupied cosets and a singleton
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v : G} {C P V : Finset G} {J : Subgroup G}

theorem SameColumn.is_column (h : SameColumn J P) (sep : ApartColumns J P V)
    (eq : C = P ∪ V) (hv : v ∈ P) : Kourovka.«20.12».column J C v = P := by
  ext a
  rw [mem_column,eq,mem_union]
  exact ⟨fun k => k.1.resolve_right (fun g => sep _ hv _ g k.2),fun a => ⟨.inl a,h _ a _ hv⟩⟩

theorem TwoLayers.two_blocks (d : TwoLayers x y u C) (hx : x ∈ J) (hy : y ∈ J)
    (p : SameColumn J P) (q : SameColumn J V) (eq : C = P ∪ V)
    (sep : ApartColumns J P V) (hp : P.Nonempty) (small : #P ≤ 3) :
    u ∉ J ∧ Across {1,x⁻¹} {1,x,y} P V u ∧ Across {1,x⁻¹} {1,x,y} V P u := by
  have out : u ∉ J := by
    intro ju
    obtain ⟨a,ha⟩ := hp
    have h := bad_column d.bad J (by simp [J.inv_mem hx,ju,J.mul_mem ju (J.inv_mem hx)])
      (by simp [hx,hy]) a
    rw [p.is_column sep eq ha] at h
    have n := (full_grid d.up h (by simp) (by simp) ⟨_,ha⟩ d.full.le d.size.le).2.2
    omega
  have h := d.split
  rw [eq] at h
  refine ⟨out,Across.of_columns h (five_grid_mem hx hy) out p sep,?_⟩
  rw [union_comm] at h
  exact Across.of_columns h (five_grid_mem hx hy) out q sep.symm

theorem TwoLayers.skew (d : TwoLayers x y u C) (hy : y ∈ powerGroup x)
    (sep : u ∉ middleGroup x y) {n : ℕ} (hn : 0 < n) :
    u*x^n*u⁻¹ ∉ middleGroup x y := by
  have g := d.marks (middle_x x y) (middle_y x y) sep
  obtain ⟨m,_,thin⟩ := g.repeated_power_thin d.up d.bad d.full d.size d.last
    (i := 1) (j := x)
    ⟨by simp,1,by simp,by simp⟩ ⟨by simp,x⁻¹,by simp,by simp⟩ d.xne.symm
    ⟨by simp,u,by simp,by simp⟩ ⟨by simp,u*x⁻¹,by simp,by simp⟩
    (by simp [powerGroup_self x,hy])
  have off := axes_outside thin hn
  simp only [inv_one,one_mul] at off
  exact fun e => off (middle_le (powerGroup_self x) hy e)

theorem TwoLayers.no_lone (d : TwoLayers x y u C)
    (eq : C = {v} ∪ V) (other : SameColumn (middleGroup x y) V)
    (sep : ApartColumns (middleGroup x y) {v} V) (hv : V.Nonempty) : False := by
  have xj := middle_x x y
  have yj := middle_y x y
  obtain ⟨out,a,b⟩ := d.two_blocks xj yj (SameColumn.single _ _) other eq sep
    (by simp) (by simp)
  apply d.no_opposite_single _ b a hv
  intro hy
  apply d.skew hy out (show 0 < 1 by decide)
  have ny : y ≠ 1 := fun e => d.off_axis (e.symm ▸ (Subgroup.zpowers x).one_mem)
  have nv : x⁻¹*y ≠ 1 := fun e => d.off_axis ((inv_mul_eq_one.mp e) ▸ Subgroup.mem_zpowers x)
  have h := (other.mul (five_grid_mem xj yj)) _
    (a _ (d.single_cell v (by simp [fiveGrid]) ny)).2 _
    (a _ (d.single_cell v (by simp [fiveGrid]) nv)).2
  rw [pow_one,show u*x*u⁻¹ = u*(y*v)*(u*(x⁻¹*y*v))⁻¹ by group]
  exact h

#print axioms SameColumn.is_column
#print axioms TwoLayers.two_blocks
#print axioms TwoLayers.skew
#print axioms TwoLayers.no_lone

end Kourovka.«20.12»

/-!
## How many unique labels one additional last entry can remove
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u p q a b v w : G} {C : Finset G}

def losses (x y a b : G) : Finset G := band (fourOuter x y) a ∩ band (fiveGrid x y) b

def Leads (x y a b : G) : Prop := b = y*a ∨ b = x⁻¹*y*a

theorem four_sub (x y : G) : fourOuter x y ⊆ fiveGrid x y := fun _ h => mem_insert_of_mem h

theorem TwoLayers.outer_ne (d : TwoLayers x y u C) (h : v ∈ fourOuter x y) : v ≠ 1 := by
  have cnt := d.five_count
  change #(insert 1 (fourOuter x y)) = 5 at cnt
  rintro rfl
  rw [insert_eq_of_mem h,d.four_card] at cnt
  contradiction

theorem TwoLayers.axis_edge (d : TwoLayers x y u C)
    (hp : p ∈ fourOuter x y) (hq : q ∈ fourOuter x y) (e : x*q = p) :
    p = y ∧ q = x⁻¹*y := by
  let M := Subgroup.zpowers x
  have hx : x ∈ M := Subgroup.mem_zpowers x
  have out (s : G) (hs : s ∈ M) : s*y ∉ M := by
    intro k
    exact d.off_axis (by simpa using M.mul_mem (M.inv_mem hs) k)
  have n := d.outer_ne hp
  simp only [fourOuter,mem_insert,mem_singleton] at hp hq
  rcases hq with h|h|h|h <;> subst q
  · exfalso
    rw [← e] at hp
    rcases hp with k|k|k|k
    · exact d.xne (mul_left_cancel (k.trans (mul_one _).symm))
    · apply positive_power_ne d.up d.xne (show 0 < 3 by decide)
      rw [pow_succ,pow_two,k,inv_mul_cancel]
    · exact d.off_axis (k ▸ M.mul_mem hx hx)
    exact out _ (M.inv_mem hx) (k ▸ M.mul_mem hx hx)
  · exact (n (e.symm.trans (mul_inv_cancel _))).elim
  · exfalso
    rw [← e] at hp
    rcases hp with k|k|k|k
    · exact out _ hx (by rw [k];exact hx)
    · exact out _ hx (by rw [k];exact M.inv_mem hx)
    · exact d.xne (mul_right_cancel (k.trans (one_mul _).symm))
    exact up_inv_ne d.up d.xne (mul_right_cancel k).symm
  rw [mul_inv_cancel_left] at e
  exact ⟨e.symm,rfl⟩

theorem TwoLayers.band_edge (d : TwoLayers x y u C)
    (hp : p ∈ band (fiveGrid x y) a) (hq : q ∈ band (fiveGrid x y) a)
    (np : p ≠ a) (nq : q ≠ a) (e : x*q = p) :
    p = y*a ∧ q = x⁻¹*y*a := by
  obtain ⟨i,hi,rfl⟩ := mem_band.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_band.mp hq
  have out (s : G) (h : s ∈ fiveGrid x y) (off : s*a ≠ a) : s ∈ fourOuter x y :=
    (mem_insert.mp h).resolve_left (fun eq => off (by rw [eq,one_mul]))
  rw [← mul_assoc x] at e
  obtain ⟨ei,ej⟩ := d.axis_edge (out i hi np) (out j hj nq) (mul_right_cancel e)
  exact ⟨by rw [ei],by rw [ej]⟩

theorem TwoLayers.shared_edge (d : TwoLayers x y u C) (hy : Beyond x y)
    (ha : p ∈ band (fiveGrid x y) a) (hb : p ∈ band (fiveGrid x y) b)
    (ka : q ∈ band (fiveGrid x y) a) (kb : q ∈ band (fiveGrid x y) b)
    (ab : a ≠ b) (ne : p ≠ q) : x*q = p ∨ x*p = q := by
  by_contra! miss
  let t := p*q⁻¹
  have e : t*q = p := inv_mul_cancel_right _ _
  have h : AvoidStep x t :=
    ⟨fun h => ne (mul_inv_eq_one.mp h),fun h => miss.1 (h ▸ e),
      fun h => miss.2 (by rw [h] at e;rw [← e,mul_inv_cancel_left])⟩
  have both (v : G) (hp : p ∈ band (fiveGrid x y) v) (hq : q ∈ band (fiveGrid x y) v) :
      q*v⁻¹ ∈ returns t (fiveGrid x y) := by
    obtain ⟨i,hi,f⟩ := mem_band.mp hp
    obtain ⟨j,hj,g⟩ := mem_band.mp hq
    exact mem_returns.mpr ⟨by rw [← g,mul_inv_cancel_right];exact hj,
      by rw [← mul_assoc,e,← f,mul_inv_cancel_right];exact hi⟩
  exact ab (inv_injective (mul_left_cancel
    (card_le_one.mp (five_returns d.up hy h) _ (both a ha ka) _ (both b hb kb))))

theorem TwoLayers.lost_pair (d : TwoLayers x y u C) (hy : Beyond x y)
    (ab : a ≠ b) (hv : v ∈ losses x y a b) (hw : w ∈ losses x y a b) (ne : v ≠ w) :
    Leads x y a b ∧ (v = y*a ∨ v = x⁻¹*y*a) := by
  have inside (p : G) (h : p ∈ losses x y a b) :
      p ∈ band (fiveGrid x y) a ∧ p ≠ a ∧ p ∈ band (fiveGrid x y) b := by
    obtain ⟨f,g⟩ := mem_inter.mp h
    obtain ⟨i,hi,rfl⟩ := mem_band.mp f
    exact ⟨mem_band.mpr ⟨_,four_sub x y hi,rfl⟩,
      fun e => d.outer_ne hi (mul_right_cancel (e.trans (one_mul a).symm)),g⟩
  have order (p q : G) (hp : p ∈ losses x y a b) (hq : q ∈ losses x y a b)
      (e : x*q = p) : Leads x y a b ∧ p = y*a ∧ q = x⁻¹*y*a := by
    obtain ⟨pa,na,pb⟩ := inside _ hp
    obtain ⟨qa,nb,qb⟩ := inside _ hq
    obtain ⟨l,r⟩ := d.band_edge pa qa na nb e
    refine ⟨?_,l,r⟩
    by_contra no
    have f := d.band_edge pb qb (fun h => no (.inl (h.symm.trans l)))
      (fun h => no (.inr (h.symm.trans r))) e
    exact ab (mul_left_cancel (l.symm.trans f.1))
  obtain ⟨va,_,vb⟩ := inside _ hv
  obtain ⟨wa,_,wb⟩ := inside _ hw
  rcases d.shared_edge hy va vb wa wb ab ne with e|e
  · obtain ⟨l,f,_⟩ := order _ _ hv hw e
    exact ⟨l,.inl f⟩
  obtain ⟨l,_,g⟩ := order _ _ hw hv e
  exact ⟨l,.inr g⟩

theorem TwoLayers.loss_bound (d : TwoLayers x y u C) (hy : Beyond x y) (ab : a ≠ b) :
    #(losses x y a b) ≤ 1 ∨ (#(losses x y a b) ≤ 2 ∧ Leads x y a b) := by
  by_cases h : #(losses x y a b) ≤ 1
  · exact .inl h
  have e := mt card_le_one.mpr h
  push Not at e
  obtain ⟨v,hv,w,hw,ne⟩ := e
  have main := d.lost_pair hy ab hv hw ne
  have sub : losses x y a b ⊆ {y*a,x⁻¹*y*a} := by
    intro p hp
    simp only [mem_insert,mem_singleton]
    by_cases eq : p = v
    · exact eq.symm ▸ main.2
    exact (d.lost_pair hy ab hp hv eq).2
  exact .inr ⟨(card_le_card sub).trans ((card_insert_le _ _).trans (by simp)),main.1⟩

#print axioms four_sub
#print axioms TwoLayers.outer_ne
#print axioms TwoLayers.axis_edge
#print axioms TwoLayers.band_edge
#print axioms TwoLayers.shared_edge
#print axioms TwoLayers.lost_pair
#print axioms TwoLayers.loss_bound

end Kourovka.«20.12»

/-!
## At most eight directed losses among three last entries
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {C : Finset G} {x y u a b c z w : G}

def UnitStep (z a b : G) : Prop := b = z*a ∨ a = z*b

omit [DecidableEq G] in
theorem UnitStep.rev (h : UnitStep z a b) : UnitStep z b a := h.symm

omit [DecidableEq G] in
theorem UnitStep.orbit (h : UnitStep z a b) : b*a⁻¹ ∈ Subgroup.zpowers z := by
  rcases h with e|e
  · rw [e,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  rw [e,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  exact (Subgroup.zpowers z).inv_mem (Subgroup.mem_zpowers _)

omit [DecidableEq G] in
theorem UnitStep.extract (h : UnitStep w a b) (k : b*a⁻¹ ∈ Subgroup.zpowers z) :
    w ∈ Subgroup.zpowers z := by
  rcases h with e|e
  · rwa [e,mul_inv_cancel_right] at k
  rw [e,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul] at k
  simpa using (Subgroup.zpowers z).inv_mem k

theorem triangle_of_steps (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (ab : UnitStep z a b) (bc : UnitStep z b c) (ca : UnitStep w c a) :
    w ∈ Subgroup.zpowers z ∧ w ≠ z := by
  have first := ca.extract (z := z) (by
    simpa only [← mul_assoc,inv_mul_cancel_right] using
      (Subgroup.zpowers z).mul_mem ab.rev.orbit bc.rev.orbit)
  refine ⟨first,?_⟩
  intro wz
  subst w
  have loop {g : G} (e : g = z*g) : False := hz (mul_right_cancel (e.symm.trans (one_mul _).symm))
  have cycle {g : G} (e : g = z*(z*(z*g))) : False := by
    have h : z^3*g = g := by rw [pow_succ,pow_two,mul_assoc (z*z),mul_assoc];exact e.symm
    exact positive_power_ne h2 hz (by decide : 0 < 3) (mul_right_cancel (h.trans (one_mul _).symm))
  rcases ab with e|e <;> rcases bc with f|f <;> rcases ca with k|k
  · exact cycle (k.trans (by rw [← e,← f]))
  · exact loop ((f.symm.trans k) ▸ e)
  · have h := mul_left_cancel (e.symm.trans f)
    exact loop (by rw [← h] at k;exact k)
  · have h := mul_left_cancel (e.symm.trans f)
    exact loop (by rw [h] at k;exact k)
  · have h := mul_left_cancel (e.symm.trans k)
    exact loop (by rw [h] at f;exact f)
  · have h := mul_left_cancel (f.symm.trans k)
    exact loop (by rw [h] at e;exact e)
  · have h := mul_left_cancel (e.symm.trans k)
    exact loop (by rw [h] at f;exact f)
  · exact cycle (e.trans (by rw [← k,← f]))

theorem TwoLayers.not_joint (d : TwoLayers x y u C) (z : G) :
    ¬ (y ∈ Subgroup.zpowers z ∧ x⁻¹*y ∈ Subgroup.zpowers z) := by
  rintro ⟨h,k⟩
  exact d.not_cyclic z ⟨by simpa [mul_assoc] using
    (Subgroup.zpowers z).mul_mem h ((Subgroup.zpowers z).inv_mem k),h⟩

theorem TwoLayers.not_both (d : TwoLayers x y u C) (h : Leads x y a b) (k : Leads x y b a) :
    False := by
  have n (r : G) (e : b = r*a) (f : a = r*b) (hr : r ∈ fourOuter x y) : False := by
    apply up_inv_ne d.up (d.outer_ne hr)
    apply mul_right_cancel (b := b)
    rw [← f,e,inv_mul_cancel_left]
  rcases h with h|h <;> rcases k with k|k
  · exact n _ h k (by simp [fourOuter])
  · exact d.not_joint y ⟨Subgroup.mem_zpowers _,(UnitStep.extract (.inl k)
      (UnitStep.orbit (.inr h)))⟩
  · exact d.not_joint y ⟨Subgroup.mem_zpowers _,(UnitStep.extract (.inl h)
      (UnitStep.orbit (.inr k)))⟩
  exact n _ h k (by simp [fourOuter])

omit [DecidableEq G] in
theorem lead_step (h : Leads x y a b ∨ Leads x y b a) :
    UnitStep y a b ∨ UnitStep (x⁻¹*y) a b := by
  unfold Leads at h
  unfold UnitStep
  tauto

theorem TwoLayers.no_triangle (d : TwoLayers x y u C)
    (ab : Leads x y a b ∨ Leads x y b a)
    (bc : Leads x y b c ∨ Leads x y c b)
    (ca : Leads x y c a ∨ Leads x y a c) : False := by
  have no1 {r s t z : G} (h : UnitStep y r s) (i : UnitStep y s t)
      (j : UnitStep z t r) (z0 : z = y ∨ z = x⁻¹*y) : False := by
    obtain ⟨m,n⟩ := triangle_of_steps d.up (d.outer_ne (by simp [fourOuter])) h i j
    rcases z0 with e|e
    · exact n e
    exact d.not_joint y ⟨Subgroup.mem_zpowers _,e ▸ m⟩
  have no2 {r s t z : G} (h : UnitStep (x⁻¹*y) r s) (i : UnitStep (x⁻¹*y) s t)
      (j : UnitStep z t r) (z0 : z = y ∨ z = x⁻¹*y) : False := by
    obtain ⟨m,n⟩ := triangle_of_steps d.up (d.outer_ne (by simp [fourOuter])) h i j
    rcases z0 with e|e
    · exact d.not_joint (x⁻¹*y) ⟨e ▸ m,Subgroup.mem_zpowers _⟩
    exact n e
  rcases lead_step ab with e|e <;> rcases lead_step bc with f|f <;> rcases lead_step ca with g|g
  · exact no1 e f g (.inl rfl)
  · exact no1 e f g (.inr rfl)
  · exact no1 g e f (.inr rfl)
  · exact no2 f g e (.inl rfl)
  · exact no1 f g e (.inr rfl)
  · exact no2 g e f (.inl rfl)
  · exact no2 e f g (.inl rfl)
  · exact no2 e f g (.inr rfl)

theorem TwoLayers.loss_sum (d : TwoLayers x y u C) (hy : Beyond x y)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    #(losses x y a b) + #(losses x y a c) +
    #(losses x y b a) + #(losses x y b c) +
    #(losses x y c a) + #(losses x y c b) ≤ 8 := by
  have k (v w : G) (ne : v ≠ w) :
      #(losses x y v w) + #(losses x y w v) ≤ 3 ∧
      (2 < #(losses x y v w) + #(losses x y w v) → Leads x y v w ∨ Leads x y w v) := by
    rcases d.loss_bound hy ne with f|⟨f,p⟩ <;> rcases d.loss_bound hy ne.symm with g|⟨g,q⟩
    · exact ⟨by omega,fun _ => by omega⟩
    · exact ⟨by omega,fun _ => .inr q⟩
    · exact ⟨by omega,fun _ => .inl p⟩
    exact (d.not_both p q).elim
  obtain ⟨f,h⟩ := k a b ab
  obtain ⟨g,i⟩ := k b c bc
  obtain ⟨j,l⟩ := k c a ca
  by_contra! bad
  exact d.no_triangle (h (by omega)) (i (by omega)) (l (by omega))

#print axioms UnitStep.rev
#print axioms UnitStep.orbit
#print axioms UnitStep.extract
#print axioms triangle_of_steps
#print axioms TwoLayers.not_joint
#print axioms TwoLayers.not_both
#print axioms lead_step
#print axioms TwoLayers.no_triangle
#print axioms TwoLayers.loss_sum

end Kourovka.«20.12»

/-!
## At least four unique local outputs with three last entries
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {C V : Finset G}
variable {x y u p a b c : G}

def kept (x y a b c : G) : Finset G :=
  band (fourOuter x y) a \ (losses x y a b ∪ losses x y a c)

theorem kept_swap (x y a b c : G) : kept x y a b c = kept x y a c b := by
  rw [kept,kept,union_comm]

theorem TwoLayers.kept_count (d : TwoLayers x y u C) (a b c : G) :
    4 ≤ #(kept x y a b c) + #(losses x y a b) + #(losses x y a c) := by
  have sub : band (fourOuter x y) a ⊆ kept x y a b c ∪ (losses x y a b ∪ losses x y a c) := by
    intro p hp
    by_cases h : p ∈ losses x y a b ∪ losses x y a c
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have le := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl (card_union_le _ _)))
  rwa [card_band,d.four_card,← add_assoc] at le

theorem kept_away (h : p ∈ kept x y a b c) : p ∉ band (fiveGrid x y) b := by
  intro k
  obtain ⟨ha,no⟩ := mem_sdiff.mp h
  exact no (mem_union_left _ (mem_inter.mpr ⟨ha,k⟩))

theorem kept_disjoint (x y a b c : G) :
    Disjoint (kept x y a b c) (kept x y b a c) := by
  apply disjoint_left.mpr
  intro p h k
  exact kept_away h (image_subset_image (four_sub x y) (mem_sdiff.mp k).1)

theorem TwoLayers.kept_single (d : TwoLayers x y u C) (hp : p ∈ kept x y a b c) :
    SingleAt {1,x⁻¹} {1,x,y} {a,b,c} p := by
  have f := kept_away hp
  have g := kept_away (show p ∈ kept x y a c b by rwa [kept_swap])
  obtain ⟨i,hi,rfl⟩ := mem_band.mp (mem_sdiff.mp hp).1
  apply (d.single_cell a (four_sub x y hi) (d.outer_ne hi)).extend (by simp)
  rw [five_grid]
  intro v hv w hw e
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with h|h|h
  · exact mem_singleton.mpr h
  · exact (f (mem_band.mpr ⟨_,hv,h ▸ e⟩)).elim
  exact (g (mem_band.mpr ⟨_,hv,h ▸ e⟩)).elim

theorem TwoLayers.three_last (d : TwoLayers x y u C) (hy : Beyond x y)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    ∃ S : Finset G, 4 ≤ #S ∧ ∀ p ∈ S, SingleAt {1,x⁻¹} {1,x,y} {a,b,c} p := by
  let P := kept x y a b c
  let Q := kept x y b a c
  let R := kept x y c a b
  have pq : Disjoint P Q := kept_disjoint x y a b c
  have pr : Disjoint P R := by
    dsimp [P,R]
    rw [kept_swap x y a]
    exact kept_disjoint x y a c b
  have qr : Disjoint Q R := by
    dsimp [Q,R]
    rw [kept_swap x y b,kept_swap x y c]
    exact kept_disjoint x y b c a
  refine ⟨P ∪ Q ∪ R,?_,?_⟩
  · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨pr,qr⟩),card_union_of_disjoint pq]
    have first := d.kept_count a b c
    have second := d.kept_count b a c
    have third := d.kept_count c a b
    have cap := d.loss_sum hy ab bc ca
    dsimp only [P,Q,R]
    omega
  intro p hp
  rcases mem_union.mp hp with h|h
  · rcases mem_union.mp h with f|f
    · exact d.kept_single f
    rw [insert_comm a b]
    exact d.kept_single f
  have eq : ({a,b,c} : Finset G) = {c,a,b} := by rw [pair_comm b c,insert_comm a c]
  rw [eq]
  exact d.kept_single h

theorem TwoLayers.four_to_three (d : TwoLayers x y u C) (hy : Beyond x y)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (cross : Across {1,x⁻¹} {1,x,y} {a,b,c} V u) :
    4 ≤ #(returns (u^2) (fiveGrid x y*V)) := by
  obtain ⟨S,le,one⟩ := d.three_last hy ab bc ca
  rw [← five_grid]
  exact le.trans (cross.count one)

#print axioms kept_swap
#print axioms TwoLayers.kept_count
#print axioms kept_away
#print axioms kept_disjoint
#print axioms TwoLayers.kept_single
#print axioms TwoLayers.three_last
#print axioms TwoLayers.four_to_three

end Kourovka.«20.12»

/-!
## The sole possible extra overlap in the paired column
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {C : Finset G} {x y u a b p : G}

theorem TwoLayers.other_off (d : TwoLayers x y u C) : x ∉ Subgroup.zpowers y :=
  fun h => d.not_cyclic y ⟨h,Subgroup.mem_zpowers y⟩

theorem TwoLayers.yne (d : TwoLayers x y u C) : y ≠ 1 :=
  d.outer_ne (by simp [fourOuter])

theorem TwoLayers.tilt_ne (d : TwoLayers x y u C) : x⁻¹*y ≠ 1 :=
  d.outer_ne (by simp [fourOuter])

theorem StraightGrid.extra_overlap (d : StraightGrid x y) (ha : a ∈ ({1,x⁻¹} : Finset G))
    (hb : b ∈ axisThree x) (e : a*y = b*y⁻¹) :
    a = x⁻¹ ∧ b = x ∧ y^2 = x^2 := by
  have one : y^2 ≠ 1 := positive_power_ne d.up d.yne (by decide)
  have xx : y^2 ≠ x := fun k => d.other_off
    (k ▸ (Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) 2)
  have inv : y^2 ≠ x⁻¹ := by
    intro k
    apply d.other_off
    have h := (Subgroup.zpowers y).inv_mem
      ((Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) 2)
    rwa [k,inv_inv] at h
  have eq : y^2 = a⁻¹*b := by
    rw [show b = a*y*y by rw [e,inv_mul_cancel_right],←mul_assoc,inv_mul_cancel_left,pow_two]
  simp only [axisThree,mem_insert,mem_singleton] at ha hb
  rcases ha with h|h <;> subst a
  · rw [inv_one,one_mul] at eq
    rcases hb with f|f|f
    · exact (one (eq.trans f)).elim
    · exact (xx (eq.trans f)).elim
    · exact (inv (eq.trans f)).elim
  rw [inv_inv] at eq
  rcases hb with f|f|f <;> subst b
  · exact (xx (eq.trans (mul_one _))).elim
  · exact ⟨rfl,rfl,eq.trans (pow_two _).symm⟩
  exact (one (eq.trans (mul_inv_cancel _))).elim

theorem StraightGrid.ordinary (d : StraightGrid x y) (ord : y^2 ≠ x^2) :
    Disjoint (fiveGrid x y) (band (axisThree x) y⁻¹) := by
  apply disjoint_left.mpr
  intro v h g
  rw [five_bands] at h
  rcases mem_union.mp h with s|s
  · have no : y⁻¹ ∉ Subgroup.zpowers x :=
      fun e => d.off_axis (by simpa using (Subgroup.zpowers x).inv_mem e)
    exact off_band (axis_sub x) no v g (axis_sub x _ s)
  obtain ⟨a,ha,ea⟩ := mem_band.mp s
  obtain ⟨b,hb,eb⟩ := mem_band.mp g
  exact ord (d.extra_overlap ha hb (ea.trans eb.symm)).2.2

theorem TwoLayers.extra_overlap (d : TwoLayers x y u C) (ha : a ∈ ({1,x⁻¹} : Finset G))
    (hb : b ∈ axisThree x) (e : a*y = b*y⁻¹) :
    a = x⁻¹ ∧ b = x ∧ y^2 = x^2 := d.straight.extra_overlap ha hb e

theorem TwoLayers.two_copies (d : TwoLayers x y u C)
    (h : p ∈ fiveGrid x y) (k : p ∈ band (fiveGrid x y) y⁻¹) :
    p ∈ ({1,x⁻¹} : Finset G) ∨ (p = x⁻¹*y ∧ p = x*y⁻¹ ∧ y^2 = x^2) := by
  rw [grid_last] at k
  rw [five_bands] at h
  rcases mem_union.mp k with g|g
  · rcases mem_union.mp h with s|s
    · have no : y⁻¹ ∉ Subgroup.zpowers x :=
        fun e => d.off_axis (by simpa using (Subgroup.zpowers x).inv_mem e)
      exact (off_band (axis_sub x) no p g (axis_sub x _ s)).elim
    obtain ⟨a,ha,ea⟩ := mem_band.mp s
    obtain ⟨b,hb,eb⟩ := mem_band.mp g
    obtain ⟨f,i,z⟩ := d.extra_overlap ha hb (ea.trans eb.symm)
    exact .inr ⟨by rw [←ea,f],by rw [←eb,i],z⟩
  exact .inl g

def pairSingles (x y : G) : Finset G := {x,y,x⁻¹*y⁻¹}

theorem TwoLayers.core_left (d : TwoLayers x y u C) (h : p ∈ ({x,y} : Finset G)) :
    p ∈ fiveGrid x y ∧ p ≠ 1 ∧ p ∉ band (fiveGrid x y) y⁻¹ := by
  have a : p ∈ fourOuter x y := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h <;> rw [h] <;> simp [fourOuter]
  refine ⟨four_sub _ _ a,d.outer_ne a,?_⟩
  intro k
  have px : p ≠ x⁻¹ := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h
    · rw [h];exact (up_inv_ne d.up d.xne).symm
    rw [h]
    exact fun e => d.off_axis (by rw [e]; exact (Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers x))
  rcases d.two_copies (four_sub _ _ a) k with e|⟨e,_,_⟩
  · exact (mem_insert.mp e).elim (d.outer_ne a) (fun j => px (mem_singleton.mp j))
  simp only [mem_insert,mem_singleton] at h
  rcases h with h|h
  · rw [h] at e
    exact d.off_axis (by rw [← eq_inv_mul_iff_mul_eq.mp e]
                         exact (Subgroup.zpowers x).mul_mem (Subgroup.mem_zpowers x)
                           (Subgroup.mem_zpowers x))
  rw [h] at e
  exact inv_ne_one.mpr d.xne (mul_right_cancel (e.symm.trans (one_mul _).symm))

theorem TwoLayers.core_right (d : TwoLayers x y u C) :
    x⁻¹*y⁻¹ ∉ fiveGrid x y := by
  intro k
  have h : x⁻¹*y⁻¹ ∈ band (fiveGrid x y) y⁻¹ :=
    mem_band.mpr ⟨_,by simp [fiveGrid],rfl⟩
  rcases d.two_copies k h with f|⟨_,e,_⟩
  · simp only [mem_insert,mem_singleton] at f
    rcases f with e|e
    · apply d.off_axis
      have p : y = x⁻¹ := (mul_inv_eq_one.mp e).symm
      rw [p]
      exact (Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers x)
    exact inv_ne_one.mpr d.yne (mul_left_cancel (e.trans (mul_one _).symm))
  exact up_inv_ne d.up d.xne (mul_right_cancel e)

theorem TwoLayers.left_free (d : TwoLayers x y u C) (h : p ∈ fourOuter x y)
    (off : p ∉ band (fiveGrid x y) y⁻¹) :
    SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} p := by
  have one := d.single_cell 1 (four_sub x y h) (d.outer_ne h)
  rw [mul_one] at one
  apply one.extend (by simp)
  rw [five_grid]
  intro q hq v hv e
  rcases mem_insert.mp hv with g|g
  · exact mem_singleton.mpr g
  rw [mem_singleton.mp g] at e
  exact (off (mem_band.mpr ⟨_,hq,e⟩)).elim

theorem TwoLayers.right_free (d : TwoLayers x y u C) (h : p ∈ fourOuter x y)
    (off : p*y⁻¹ ∉ fiveGrid x y) :
    SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} (p*y⁻¹) := by
  apply (d.single_cell y⁻¹ (four_sub x y h) (d.outer_ne h)).extend (by simp)
  rw [five_grid]
  intro q hq v hv e
  rcases mem_insert.mp hv with g|g
  · rw [g,mul_one] at e
    exact (off (e ▸ hq)).elim
  exact g

theorem TwoLayers.core (d : TwoLayers x y u C) (h : p ∈ pairSingles x y) :
    SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} p := by
  simp only [pairSingles,mem_insert,mem_singleton] at h
  rcases h with h|h|h <;> subst p
  · exact d.left_free (by simp [fourOuter]) (d.core_left (by simp)).2.2
  · exact d.left_free (by simp [fourOuter]) (d.core_left (by simp)).2.2
  exact d.right_free (by simp [fourOuter]) d.core_right

theorem TwoLayers.rest (d : TwoLayers x y u C) (ordinary : y^2 ≠ x^2) :
    SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} (x⁻¹*y) ∧
    SingleAt {1,x⁻¹} {1,x,y} {1,y⁻¹} (x*y⁻¹) := by
  constructor
  · apply d.left_free (by simp [fourOuter])
    intro h
    rcases d.two_copies (by simp [fiveGrid]) h with f|⟨_,_,e⟩
    · rcases mem_insert.mp f with e|e
      · exact d.tilt_ne e
      exact d.yne (mul_left_cancel ((mem_singleton.mp e).trans (mul_one _).symm))
    exact ordinary e
  apply d.right_free (by simp [fourOuter])
  intro h
  rcases d.two_copies h (mem_band.mpr ⟨_,by simp [fiveGrid],rfl⟩) with f|⟨_,_,e⟩
  · rcases mem_insert.mp f with e|e
    · exact d.off_axis ((mul_inv_eq_one.mp e) ▸ Subgroup.mem_zpowers x)
    have eq : y⁻¹ = x⁻¹*x⁻¹ := by
      calc
        y⁻¹ = x⁻¹*(x*y⁻¹) := (inv_mul_cancel_left _ _).symm
        _ = _ := by rw [mem_singleton.mp e]
    apply d.off_axis
    have k := (Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers x)
    simpa only [← eq,inv_inv] using (Subgroup.zpowers x).inv_mem ((Subgroup.zpowers x).mul_mem k k)
  exact ordinary e

#print axioms TwoLayers.other_off
#print axioms TwoLayers.yne
#print axioms TwoLayers.tilt_ne
#print axioms StraightGrid.extra_overlap
#print axioms StraightGrid.ordinary
#print axioms TwoLayers.extra_overlap
#print axioms TwoLayers.two_copies
#print axioms TwoLayers.core_left
#print axioms TwoLayers.core_right
#print axioms TwoLayers.left_free
#print axioms TwoLayers.right_free
#print axioms TwoLayers.core
#print axioms TwoLayers.rest

end Kourovka.«20.12»
