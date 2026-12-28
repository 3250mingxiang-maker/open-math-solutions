/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import active_growth

@[expose] public section

/-!
## Free generators from paired rows

If each finite collection of translates has a member with one entire
side private, both sides may be paired by any bijection. Prescribing
increments on the resulting edges then has no consistency obstruction.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D ι : Type*} [Group G] [DecidableEq G] [Group D]
variable {L R : ι → G} {A B C X : Finset G} {x p q : G}

def Label (L R : ι → G) (t : ι → D) (X : Finset G) (f : G → D) :=
  ∀ x ∈ X, ∀ i, f (x*R i) = f (x*L i) * t i

def RowPairing (A : Finset G) (L R : ι → G) : Prop :=
  Function.Injective L ∧ Function.Injective R ∧
  (∀ i, L i ∈ A) ∧ (∀ i, R i ∈ A) ∧ ∀ i j, L i ≠ R j

omit [Group G] [DecidableEq G] in
theorem RowPairing.swap (d : RowPairing A L R) : RowPairing A R L :=
  ⟨d.2.1,d.1,d.2.2.2.1,d.2.2.1,fun i j => (d.2.2.2.2 j i).symm⟩

omit [DecidableEq G] in
theorem Label.swap {f : G → D} {t : ι → D} (h : Label L R t X f) : Label R L t⁻¹ X f := by
  intro x hx i
  rw [h x hx,Pi.inv_apply,mul_inv_cancel_right]

theorem Label.extend {f : G → D} {t : ι → D} (d : RowPairing A L R)
    (h : Label L R t (X.erase x) f) (pr : ∀ i, UniqueMul X A x (L i)) :
    ∃ g, Label L R t X g := by
  classical
  let g (z : G) : D := if e : ∃ i, x*L i = z then
      f (x*R e.choose) * (t e.choose)⁻¹ else f z
  have keep (y : G) (hy : y ∈ X.erase x) (a : G) (ha : a ∈ A) :
      g (y*a) = f (y*a) := by
    apply dite_eq_right
    rintro ⟨i,e⟩
    exact (mem_erase.mp hy).1 (pr i (mem_erase.mp hy).2 ha e.symm).1
  refine ⟨g,?_⟩
  intro y hy i
  by_cases yx : y = x
  · subst y
    have yes : ∃ j, x*L j = x*L i := ⟨i,rfl⟩
    have no : ¬ ∃ j, x*L j = x*R i := by
      rintro ⟨j,e⟩
      exact d.2.2.2.2 j i (mul_left_cancel e)
    have eq : yes.choose = i := d.1 (mul_left_cancel yes.choose_spec)
    unfold g
    rw [dite_eq_right no,dite_eq_left yes,eq,inv_mul_cancel_right]
  · have old := mem_erase.mpr ⟨yx,hy⟩
    rw [keep y old _ (d.2.2.2.1 i),keep y old _ (d.2.2.1 i),h y old]

def PrivateSide (A X : Finset G) (L R : ι → G) : Prop :=
  ∃ x ∈ X, (∀ i, UniqueMul X A x (L i)) ∨ (∀ i, UniqueMul X A x (R i))

theorem RowPairing.label (d : RowPairing A L R)
    (step : ∀ X : Finset G, X.Nonempty → PrivateSide A X L R)
    (t : ι → D) (X : Finset G) : ∃ f, Label L R t X f := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 1,by simp [Label]⟩
    obtain ⟨x,hx,side⟩ := step X ne
    obtain ⟨f,h⟩ := ih _ (erase_ssubset hx)
    rcases side with left|right
    · exact h.extend d left
    · obtain ⟨g,hg⟩ := h.swap.extend d.swap right
      exact ⟨g,by simpa only [inv_inv] using hg.swap⟩

def ratios (L R : ι → G) (i : ι) := (L i)⁻¹ * R i

/-- A word only uses finitely many translated edges, even though the
labeling is not fixed in advance. -/
theorem label_word (L R : ι → G) (w : FreeGroup ι) (g : G) :
    ∃ X : Finset G, ∀ f : G → FreeGroup ι, Label L R FreeGroup.of X f →
      f (g * FreeGroup.lift (ratios L R) w) = f g * w := by
  induction w generalizing g with
  | one => exact ⟨∅,by simp⟩
  | of i =>
    refine ⟨{g*(L i)⁻¹},?_⟩
    intro f h
    have e := h _ (mem_singleton_self _) i
    rw [inv_mul_cancel_right] at e
    rwa [FreeGroup.lift_apply_of,ratios,← mul_assoc]
  | inv_of i _ =>
    refine ⟨{g*(R i)⁻¹},?_⟩
    intro f h
    have e := h _ (mem_singleton_self _) i
    rw [inv_mul_cancel_right] at e
    rw [map_inv,FreeGroup.lift_apply_of,ratios,mul_inv_rev,inv_inv,← mul_assoc,e,
      mul_inv_cancel_right]
  | mul a b ha hb =>
    obtain ⟨X,left⟩ := ha g
    obtain ⟨Y,right⟩ := hb (g*FreeGroup.lift (ratios L R) a)
    refine ⟨X ∪ Y,?_⟩
    intro f h
    rw [map_mul,← mul_assoc,right f (fun x hx => h x (mem_union_right _ hx)),
      left f (fun x hx => h x (mem_union_left _ hx)),mul_assoc]

theorem RowPairing.free (d : RowPairing A L R)
    (step : ∀ X : Finset G, X.Nonempty → PrivateSide A X L R) :
    Function.Injective (FreeGroup.lift (ratios L R)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  obtain ⟨X,hw'⟩ := label_word L R w 1
  obtain ⟨f,h⟩ := d.label step FreeGroup.of X
  have e := hw' f h
  rw [hw,mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

#print axioms RowPairing.swap
#print axioms Label.swap
#print axioms Label.extend
#print axioms RowPairing.label
#print axioms label_word
#print axioms RowPairing.free

theorem private_side (h2 : HasUniqueNProd 2 G) (mp : Multiple A B p)
    (hc : C.Nonempty) (hf : ActiveIn (A*B) C {p,q})
    (few : ∀ c d, CommonLast (A*B) C p q c → CommonLast (A*B) C p q d → c = d)
    (left : ∀ i, L i ∈ rowSet A B p) (right : ∀ i, R i ∈ rowSet A B q)
    (hx : X.Nonempty) : PrivateSide A X L R := by
  obtain ⟨g,hg,c,hc',un,ct⟩ := single_source h2 mp hc hf few hx
  obtain ⟨x,hx',t,ht,e⟩ := mem_mul.mp hg
  have h := hf _ ht _ hc' (drop_multiplier hx' (by rwa [e]))
  simp only [mem_insert,mem_singleton] at h
  refine ⟨x,hx',?_⟩
  rcases h with rfl|rfl
  · exact .inl fun i => private_row hx' ht e ct (left i)
  · exact .inr fun i => private_row hx' ht e ct (right i)

/-- Pair any equally sized subfamilies of the two disjoint sets of
rows. There is no restriction on which row is paired with which. -/
theorem ActiveIn.free_pairing (hf : ActiveIn (A*B) C {p,q}) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hc : C.Nonempty) (mp : Multiple A B p)
    (few : ∀ c d, CommonLast (A*B) C p q c → CommonLast (A*B) C p q d → c = d)
    (left : ∀ i, L i ∈ rowSet A B p) (right : ∀ i, R i ∈ rowSet A B q)
    (inj : Function.Injective L) (inj' : Function.Injective R) :
    Function.Injective (FreeGroup.lift (ratios L R)) := by
  have hb : B.Nonempty := by
    obtain ⟨_,_,b,hb,_⟩ := mp
    exact ⟨b,hb⟩
  have sep := hf.disjoint h2 bad hb hc
  have d : RowPairing A L R := ⟨inj,inj',fun i => rowSet_subset (left i),
    fun i => rowSet_subset (right i),fun i j e => disjoint_left.mp sep (left i)
      (by rw [e]; exact right j)⟩
  exact d.free (fun _ => private_side h2 mp hc hf few left right)

#print axioms private_side
#print axioms ActiveIn.free_pairing

end Kourovka.«20.12»

/-!
## Free generators when two rows are available

Unlike the two-active-prefix criterion, this argument allows an
additional repeated prefix to be active.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G ι : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a b i j k u v x p q t : G} {L R : ι → G}

/-- The only possible first coordinates at the second cut are a,b.
The sets of their possible second coordinates are disjoint. -/
structure SplitRows (A B C : Finset G) (a b : G) : Prop where
  left : a ∈ A
  right : b ∈ A
  only : ∀ z, Available A B C z → z = a ∨ z = b
  apart : ∀ t ∈ B*C, UniqueMul A (B*C) a t → UniqueMul A (B*C) b t → False

/-- Every unique pair in this row must use the designated letter. -/
def Required (A B C : Finset G) (a i : G) : Prop :=
  i ∈ B ∧ ∀ t ∈ B*C, UniqueMul A (B*C) a t → ∃ c ∈ C, i*c = t

theorem SplitRows.swap (d : SplitRows A B C a b) : SplitRows A B C b a :=
  ⟨d.right,d.left,fun z h => (d.only z h).symm,fun t h l r => d.apart t h r l⟩

theorem SplitRows.private (d : SplitRows A B C a b)
    (hx : x ∈ X) (ht : t ∈ B*C) (un : UniqueMul (X*A) (B*C) (x*a) t)
    (use : Required A B C a i) : UniqueMul X (A*B) x (a*i) := by
  have ua := drop_multiplier hx un
  obtain ⟨c,hc,e⟩ := use.2 t ht ua
  intro y p hy hp eq
  obtain ⟨z,hz,k,hk,rfl⟩ := mem_mul.mp hp
  have yz : y*z = x*a := (un (mul_mem_mul hy hz) (mul_mem_mul hk hc) (by
    rw [← mul_assoc,mul_assoc y,eq,← mul_assoc x,mul_assoc (x*a),e])).1
  have uz : UniqueMul A (B*C) z t := drop_multiplier hy (by rwa [yz])
  rcases d.only z ⟨hz,t,ht,uz⟩ with rfl|rfl
  · have yx := mul_right_cancel yz
    exact ⟨yx,mul_left_cancel (by rw [yx] at eq; exact eq : x*(z*k) = x*(z*i))⟩
  · exact (d.apart t ht ua uz).elim

theorem SplitRows.private_side (d : SplitRows A B C a b) (h2 : HasUniqueNProd 2 G)
    (hb : B.Nonempty) (hc : C.Nonempty)
    (left : ∀ i, Required A B C a (L i)) (right : ∀ i, Required A B C b (R i))
    (hx : X.Nonempty) : PrivateSide (A*B) X (fun i => a*L i) (fun i => b*R i) := by
  obtain ⟨z,hz,t,ht,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty
    (hx.mul (show A.Nonempty from ⟨a,d.left⟩)) (hb.mul hc)
  obtain ⟨x,h,a',ha,rfl⟩ := mem_mul.mp hz
  refine ⟨x,h,?_⟩
  rcases d.only a' ⟨ha,t,ht,drop_multiplier h un⟩ with e|e
  · subst a'
    exact .inl fun i => d.private h ht un (left i)
  · subst a'
    exact .inr fun i => d.swap.private h ht un (right i)

theorem SplitRows.free (d : SplitRows A B C a b) (h2 : HasUniqueNProd 2 G)
    (hb : B.Nonempty) (hc : C.Nonempty) (va : Available A B C a) (ab : a ≠ b)
    (left : ∀ i, Required A B C a (L i)) (right : ∀ i, Required A B C b (R i))
    (inj : Function.Injective L) (inj' : Function.Injective R) :
    Function.Injective (FreeGroup.lift (ratios (fun i => a*L i) (fun i => b*R i))) := by
  have data : RowPairing (A*B) (fun i => a*L i) (fun i => b*R i) := by
    refine ⟨fun _ _ h => inj (mul_left_cancel h),fun _ _ h => inj' (mul_left_cancel h),
      fun i => mul_mem_mul d.left (left i).1,fun i => mul_mem_mul d.right (right i).1,?_⟩
    intro i j e
    change a*L i = b*R j at e
    obtain ⟨_,t,ht,un⟩ := va
    obtain ⟨c,cc,f⟩ := (left i).2 t ht un
    exact ab (un d.right (mul_mem_mul (right j).1 cc)
      (by rw [← mul_assoc,← e,mul_assoc,f])).1.symm
  exact data.free fun _ hx => d.private_side h2 hb hc left right hx

#print axioms SplitRows.swap
#print axioms SplitRows.private
#print axioms SplitRows.private_side
#print axioms SplitRows.free

theorem collision_required (bad : ¬ Triple A B C) (cb : #B = 3)
    (ha : a ∈ A) (hi : i ∈ B) (rep : Multiple A B (a*i))
    (hj : j ∈ B) (ji : j ≠ i) : Required A B C a j := by
  refine ⟨hj,?_⟩
  intro t ht un
  obtain ⟨v,hv,c,hc,w,hw,f,hf,vw,e,g,ov,ow⟩ := two_columns bad ha ht un
  by_cases vj : v = j
  · exact ⟨c,hc,by rwa [← vj]⟩
  by_cases wj : w = j
  · exact ⟨f,hf,by rwa [← wj]⟩
  exact (vw (one_remaining cb hj hi ji hv hw vj (fun e => ov (e.symm ▸ rep)) wj
    (fun e => ow (e.symm ▸ rep)))).elim

/-- A doubled cell in row a prevents this letter from occurring in any
lift of the suffix of a unique pair with a. -/
theorem collision_excluded (rep : Multiple A B (a*i))
    (u : UniqueMul A (B*C) a t) {c : G} (hc : c ∈ C) (e : i*c = t) : False := by
  obtain ⟨z,hz,k,hk,ne,f⟩ := rep.other
  exact ne (u hz (mul_mem_mul hk hc) (by rw [← mul_assoc,f,mul_assoc,e])).1.symm

theorem split_of_collisions (bad : ¬ Triple A B C) (cb : #B = 3)
    (ha : a ∈ A) (hb : b ∈ A) (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ra : Multiple A B (a*i)) (rb : Multiple A B (b*j)) : SplitRows A B C a b := by
  refine ⟨ha,hb,only,?_⟩
  intro t ht u v
  obtain ⟨c,hc,e⟩ := (collision_required bad cb ha hi ra hj ij.symm).2 t ht u
  exact collision_excluded rb v hc e

theorem Marking.extra_available {r : G} (d : Marking A B C p q)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3)
    (hr : Multiple A B r) (rp : r ≠ p) (rq : r ≠ q)
    (va : Available A B C a) (vb : Available A B C b) (ab : a ≠ b) :
    ∀ z, Available A B C z → z = a ∨ z = b := by
  intro z vz
  by_contra! ne
  apply d.extra_outside bad ca cb hr rp rq vz
  rw [d.extra_rows bad ca cb hr rp rq va vb ab]
  exact mem_erase.mpr ⟨ne.2,mem_erase.mpr ⟨ne.1,vz.1⟩⟩

/-- Each of the two pairings of unused letters generates freely, for
any size of C, if the two available rows hit different letters. -/
theorem free_outlets (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (cb : #B = 3) (hc : C.Nonempty)
    (va : Available A B C a) (vb : Available A B C b) (ab : a ≠ b)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ra : Multiple A B (a*i)) (rb : Multiple A B (b*j))
    (left : ∀ s, L s ∈ B ∧ L s ≠ i) (right : ∀ s, R s ∈ B ∧ R s ≠ j)
    (inj : Function.Injective L) (inj' : Function.Injective R) :
    Function.Injective (FreeGroup.lift (ratios (fun s => a*L s) (fun s => b*R s))) := by
  have d := split_of_collisions bad cb va.1 vb.1 only hi hj ij ra rb
  exact d.free h2 ⟨i,hi⟩ hc va ab
    (fun s => collision_required bad cb va.1 hi ra (left s).1 (left s).2)
    (fun s => collision_required bad cb vb.1 hj rb (right s).1 (right s).2) inj inj'

#print axioms collision_required
#print axioms collision_excluded
#print axioms split_of_collisions
#print axioms Marking.extra_available
#print axioms free_outlets

end Kourovka.«20.12»

/-!
## Counting the last entries at one middle letter

When only two rows are available, different collision letters require
four distinct colliding cells in the third letter. A left marked label
using the third letter requires two further, noncolliding cells.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {a b i j k p q t c : G}

theorem suffix_neighbors (bad : ¬ Triple A B C)
    (ha : a ∈ A) (ht : t ∈ B*C) (u : UniqueMul A (B*C) a t) :
    ∃ s : G, s ≠ 1 ∧ a*t*s ∈ A*(B*C) ∧ a*t*s⁻¹ ∈ A*(B*C) := by
  obtain ⟨i,hi,d,hd,j,hj,e,he,ij,l,r,_⟩ := two_columns bad ha ht u
  let s := d⁻¹*e
  have ne : s ≠ 1 := by
    intro eq
    have de : d = e := inv_mul_eq_one.mp eq
    subst d
    exact ij (mul_right_cancel (l.trans r.symm))
  refine ⟨s,ne,?_,?_⟩
  · rw [← l, mul_assoc a,mul_assoc i,show d*s = e by unfold s; group]
    exact mul_mem_mul ha (mul_mem_mul hi he)
  · rw [← r,mul_assoc a,mul_assoc j,show e*s⁻¹ = d by unfold s; group]
    exact mul_mem_mul ha (mul_mem_mul hj hd)

/-- Exclude b by a left direction and the first output by a right
direction. Both conditions are enforced on a single new pair. -/
theorem two_suffixes (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (cb : #B = 3)
    (va : Available A B C a) (hb : b ∈ A)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hj : j ∈ B) (rb : Multiple A B (b*j)) :
    ∃ t ∈ B*C, ∃ s ∈ B*C, t ≠ s ∧ UniqueMul A (B*C) a t ∧ UniqueMul A (B*C) a s := by
  obtain ⟨ha,t,ht,u⟩ := va
  obtain ⟨r,nr,hr,hr'⟩ := suffix_neighbors bad ha ht u
  obtain ⟨l,nl,alt⟩ := row_direction bad cb hb hj rb
  obtain ⟨z,hz,s,hs,v,left,right⟩ := directional_unique h2 ⟨a,ha⟩ ⟨t,ht⟩ nl nr
  have za : z = a := by
    rcases only _ ⟨hz,s,hs,v⟩ with h|h
    · exact h
    · subst z
      exact (left.elim (· (alt _ hs v).1) (· (alt _ hs v).2)).elim
  subst z
  refine ⟨t,ht,s,hs,?_,u,v⟩
  rintro rfl
  exact right.elim (· hr) (· hr')

noncomputable def Crowded (B C : Finset G) (k : G) : Finset G := by
  classical
  exact C.filter (fun c => ¬ UniqueMul B C k c)

omit [DecidableEq G] in
theorem mem_crowded : c ∈ Crowded B C k ↔ c ∈ C ∧ ¬ UniqueMul B C k c := by
  classical
  exact mem_filter

theorem Required.pair (use : Required A B C a k)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (cb : #B = 3)
    (va : Available A B C a) (hb : b ∈ A)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hj : j ∈ B) (rb : Multiple A B (b*j)) :
    ∃ U : Finset G, #U = 2 ∧ U ⊆ Crowded B C k ∧
      ∀ c ∈ U, UniqueMul A (B*C) a (k*c) := by
  obtain ⟨s,hs,t,ht,ne,us,ut⟩ := two_suffixes h2 bad cb va hb only hj rb
  obtain ⟨d,hd,rfl⟩ := use.2 _ hs us
  obtain ⟨e,he,rfl⟩ := use.2 _ ht ut
  have de : d ≠ e := fun h => ne (by rw [h])
  refine ⟨{d,e},by simp [de],?_,?_⟩
  · intro c h
    have hc : c ∈ C ∧ UniqueMul A (B*C) a (k*c) := by
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact ⟨hd,us⟩
      · exact ⟨he,ut⟩
    refine mem_crowded.mpr ⟨hc.1,?_⟩
    intro u
    apply bad
    refine ⟨a,va.1,k,use.1,c,hc.1,?_⟩
    intro v hv w hw f hf eq
    rw [mul_assoc,mul_assoc] at eq
    obtain ⟨l,r⟩ := hc.2 hv (mul_mem_mul hw hf) eq
    exact ⟨l,u hw hf r⟩
  · intro c h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact us
    · exact ut

theorem four_crowded (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (cb : #B = 3)
    (va : Available A B C a) (vb : Available A B C b)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ra : Multiple A B (a*i)) (rb : Multiple A B (b*j))
    (hk : k ∈ B) (ki : k ≠ i) (kj : k ≠ j) : 4 ≤ #(Crowded B C k) := by
  have split := split_of_collisions bad cb va.1 vb.1 only hi hj ij ra rb
  obtain ⟨U,cu,su,u⟩ := (collision_required bad cb va.1 hi ra hk ki).pair
    h2 bad cb va vb.1 only hj rb
  obtain ⟨V,cv,sv,v⟩ := (collision_required bad cb vb.1 hj rb hk kj).pair
    h2 bad cb vb va.1 split.swap.only hi ra
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro c h g
    exact split.apart _ (mul_mem_mul hk (mem_crowded.mp (su h)).1) (u c h) (v c g)
  have le := card_le_card (union_subset su sv)
  rwa [card_union_of_disjoint dis,cu,cv] at le

#print axioms suffix_neighbors
#print axioms two_suffixes
#print axioms mem_crowded
#print axioms Required.pair
#print axioms four_crowded

theorem Uses.free_cell (use : Uses A B p k) (u : UniqueMul (A*B) C p c) :
    UniqueMul B C k c := by
  obtain ⟨_,a,ha,rfl⟩ := use
  intro l d hl hd e
  obtain ⟨h,g⟩ := u (mul_mem_mul ha hl) hd (by rw [mul_assoc,e,mul_assoc])
  exact ⟨mul_left_cancel h,g⟩

/-- If a marked left label uses k, there are at least two columns
outside the crowded part of the k-line in BC. -/
theorem Marking.spare (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (use : Uses A B p k) :
    #(Crowded B C k) + 2 ≤ #C := by
  have pin := d.survives h2 bad ca cb hc (show (1 : Finset G).Nonempty from ⟨1,mem_singleton_self _⟩)
  rw [mul_one] at pin
  obtain ⟨r,hr,s,hs,rs,u,v⟩ := pin
  have out : Disjoint (Crowded B C k) {r,s} := by
    apply disjoint_left.mpr
    intro c h g
    have no := (mem_crowded.mp h).2
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl
    · exact no (use.free_cell u)
    · exact no (use.free_cell v)
  have inc : Crowded B C k ∪ {r,s} ⊆ C := union_subset
    (fun _ h => (mem_crowded.mp h).1) (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hr,hs⟩)
  have le := card_le_card inc
  rw [card_union_of_disjoint out,show #({r,s} : Finset G) = 2 by simp [rs]] at le
  exact le

theorem Marking.six_if_split (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (va : Available A B C a) (vb : Available A B C b)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ra : Multiple A B (a*i)) (rb : Multiple A B (b*j))
    (hk : k ∈ B) (ki : k ≠ i) (kj : k ≠ j)
    (use : Uses A B p k ∨ Uses A B q k) : 6 ≤ #C := by
  have le := four_crowded h2 bad cb va vb only hi hj ij ra rb hk ki kj
  rcases use with h|h
  · have u := d.spare h2 bad ca cb hc h
    omega
  · have u := d.symm.spare h2 bad ca cb hc h
    omega

/-- With distinct omissions, every letter is used at one or both left
labels. No enumeration of the possible third edge is needed. -/
theorem Marking.mixed_split {h l : G} (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (op : Omitted A B p h) (oq : Omitted A B q l) (diff : h ≠ l)
    (va : Available A B C a) (vb : Available A B C b)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (ra : Multiple A B (a*i)) (rb : Multiple A B (b*j)) : 6 ≤ #C := by
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb hi hj ij
  apply d.six_if_split h2 bad ca cb hc va vb only hi hj ij ra rb hk ki kj
  by_cases eq : k = h
  · exact .inr ⟨hk,(oq.2 _ hk).mpr (eq ▸ diff)⟩
  · exact .inl ⟨hk,(op.2 _ hk).mpr eq⟩

#print axioms Uses.free_cell
#print axioms Marking.spare
#print axioms Marking.six_if_split
#print axioms Marking.mixed_split

end Kourovka.«20.12»
