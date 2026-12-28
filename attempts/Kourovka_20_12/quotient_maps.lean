/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import free_pairing

@[expose] public section

/-!
## Both end sets have at least six rows if the middle has two

Each double gives a direction that works at every other double sharing
one of its two rows. Each available row also has a fixed direction.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G} {a b i j p q t : G}

omit [Group G] [DecidableEq G] in
theorem exhaust_two (cb : #B ≤ 2) (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) :
    ∀ k ∈ B, k = i ∨ k = j := by
  classical
  have eq : ({i,j} : Finset G) = B :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,singleton_subset_iff,hi,hj])
      (by simpa [ij] using cb)
  simpa only [← eq,mem_insert,mem_singleton] using
    (show ∀ k ∈ B, k ∈ B from fun _ h => h)

theorem Available.two_letters (v : Available A B C a) (bad : ¬ Triple A B C)
    (cb : #B ≤ 2) (ht : t ∈ B*C) (un : UniqueMul A (B*C) a t) :
    ∀ k ∈ B, (∃ c ∈ C, k*c = t) ∧ ¬ Multiple A B (a*k) := by
  obtain ⟨i,hi,d,hd,j,hj,e,he,ij,l,r,oi,oj⟩ := two_columns bad v.1 ht un
  intro k hk
  rcases exhaust_two cb hi hj ij k hk with rfl|rfl
  · exact ⟨⟨d,hd,l⟩,oi⟩
  · exact ⟨⟨e,he,r⟩,oj⟩

theorem Available.misses (v : Available A B C a) (bad : ¬ Triple A B C)
    (cb : #B ≤ 2) (mp : Multiple A B p) : a ∉ rowSet A B p := by
  intro h
  obtain ⟨_,k,hk,rfl⟩ := mem_rowSet.mp h
  obtain ⟨t,ht,un⟩ := v.2
  exact (v.two_letters bad cb ht un k hk).2 mp

theorem two_empty_rows (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 2) :
    ∃ a b, a ≠ b ∧ Available A B C a ∧ Available A B C b := by
  obtain ⟨a,h,t,ht,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty ha (hb.mul hc)
  have va : Available A B C a := ⟨h,t,ht,un⟩
  obtain ⟨i,hi,_,_,j,hj,_,_,ij,_⟩ := two_columns bad h ht un
  let s := a*j*i⁻¹*a⁻¹
  have e : s*(a*i) = a*j := by unfold s; group
  have f : s⁻¹*(a*j) = a*i := by rw [← e,inv_mul_cancel_left]
  have ne : s ≠ 1 := fun eq => ij (mul_left_cancel (by rw [eq,one_mul] at e; exact e))
  obtain ⟨b,k,r,hr,u,gap,_⟩ := directional_unique h2 ha (hb.mul hc) ne ne
  refine ⟨a,b,?_,va,k,r,hr,u⟩
  rintro rfl
  obtain ⟨c,cc,l⟩ := (va.two_letters bad cb hr u _ hi).1
  obtain ⟨d,dc,g⟩ := (va.two_letters bad cb hr u _ hj).1
  rcases gap with out|out
  · apply out
    rw [← l,← mul_assoc a,← mul_assoc s,e,mul_assoc]
    exact mul_mem_mul h (mul_mem_mul hj cc)
  · apply out
    rw [← g,← mul_assoc a,← mul_assoc s⁻¹,f,mul_assoc]
    exact mul_mem_mul h (mul_mem_mul hi dc)

def axis (a i j : G) := a*j*i⁻¹*a⁻¹

omit [DecidableEq G] in
theorem axis_swap (a i j : G) : axis a j i = (axis a i j)⁻¹ := by
  unfold axis
  group

omit [DecidableEq G] in
theorem axis_eq (h : a*i = b*j) : axis a i j = axis b i j := by
  have eq : b = a*i*j⁻¹ := by rw [h,mul_inv_cancel_right]
  rw [eq]
  unfold axis
  group

theorem both_on_axis (cb : #B ≤ 2) (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (mp : Multiple A B p) (ha : a ∈ rowSet A B p) : ¬ Gap (A*B) (axis a i j) p := by
  have go {v w : G} (hv : v ∈ B) (hw : w ∈ B) (ne : v ≠ w) (e : a*v = p) :
      axis a v w*p ∈ A*B ∧ (axis a v w)⁻¹*p ∈ A*B := by
    rw [← e] at mp ⊢
    obtain ⟨z,hz,k,hk,az,eq⟩ := mp.other
    have kw := (exhaust_two cb hv hw ne _ hk).resolve_left (fun l =>
      az (mul_right_cancel (by rw [l] at eq; exact eq.symm)))
    subst k
    have h : axis a v w*(a*v) = a*w := by unfold axis; group
    have h' : (axis a v w)⁻¹*(a*v) = z*v := by
      rw [← eq,axis_eq eq.symm]
      unfold axis
      group
    rw [h,h']
    exact ⟨mul_mem_mul (rowSet_subset ha) hw,mul_mem_mul hz hv⟩
  obtain ⟨_,k,hk,e⟩ := mem_rowSet.mp ha
  rcases exhaust_two cb hi hj ij _ hk with rfl|rfl
  · have h := go hi hj ij e
    exact fun gap => gap.elim (· h.1) (· h.2)
  · have h := go hj hi ij.symm e
    rw [axis_swap,inv_inv] at h
    exact fun gap => gap.elim (· h.2) (· h.1)

#print axioms exhaust_two
#print axioms Available.two_letters
#print axioms Available.misses
#print axioms two_empty_rows
#print axioms axis_swap
#print axioms axis_eq
#print axioms both_on_axis

theorem binary_disjoint (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 2) :
    ∃ p q, Active A B C p ∧ Active A B C q ∧ Disjoint (rowSet A B p) (rowSet A B q) := by
  obtain ⟨p,hp,c,hc',u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (ha.mul hb) hc
  obtain ⟨a,aa,i,hi,b,bb,j,hj,ab,e,f⟩ := multiple_left bad hp hc' u
  have eq := e.trans f.symm
  have ij : i ≠ j := fun l => ab (mul_right_cancel (by rwa [l] at eq))
  have dir : axis a i j ≠ 1 := by
    intro h
    have w : axis a i j * (a*i) = a*j := by unfold axis; group
    exact ij (mul_left_cancel (by rwa [h,one_mul] at w))
  obtain ⟨q,hq,d,hd,v,miss⟩ := left_gap h2 (ha.mul hb) hc dir
  have mq := multiple_left bad hq hd v
  refine ⟨p,q,⟨hp,c,hc',u⟩,⟨hq,d,hd,v⟩,disjoint_left.mpr ?_⟩
  intro z hz hq'
  obtain ⟨_,k,hk,g⟩ := mem_rowSet.mp hz
  have ax : axis z i j = axis a i j := by
    rcases exhaust_two cb hi hj ij _ hk with h|h
    · subst k
      rw [mul_right_cancel (g.trans e.symm)]
    · subst k
      rw [mul_right_cancel (g.trans f.symm),axis_eq eq]
  rw [← ax] at miss
  exact both_on_axis cb hi hj ij mq hq' miss

theorem binary_six (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 2) : 6 ≤ #A := by
  obtain ⟨p,q,hp,hq,d⟩ := binary_disjoint h2 bad ha hb hc cb
  obtain ⟨a,b,ab,va,vb⟩ := two_empty_rows h2 bad ha hb hc cb
  have mp := hp.multiple bad
  have mq := hq.multiple bad
  let F := rowSet A B p ∪ rowSet A B q
  have dis : Disjoint F {a,b} := by
    apply disjoint_left.mpr
    intro z hz h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact (mem_union.mp hz).elim (va.misses bad cb mp) (va.misses bad cb mq)
    · exact (mem_union.mp hz).elim (vb.misses bad cb mp) (vb.misses bad cb mq)
  have inc : F ∪ {a,b} ⊆ A := union_subset (union_subset rowSet_subset rowSet_subset)
    (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨va.1,vb.1⟩)
  have le := card_le_card inc
  rw [card_union_of_disjoint dis,show #({a,b} : Finset G) = 2 by simp [ab],
    show #F = #(rowSet A B p) + #(rowSet A B q) from card_union_of_disjoint d] at le
  have := mp.row_card
  have _ := mq.row_card
  omega

theorem binary_ends (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 2) :
    6 ≤ #A ∧ 6 ≤ #C := by
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun u => bad (reverse_triple u)
  have le := binary_six h2 rev hc.inv hb.inv ha.inv (by simpa using cb)
  exact ⟨binary_six h2 bad ha hb hc cb,by simpa using le⟩

#print axioms binary_disjoint
#print axioms binary_six
#print axioms binary_ends

end Kourovka.«20.12»

/-!
## Homomorphic images of a four-by-three obstruction

A homomorphism that detects any difference in the first two sets
preserves badness, with no hypothesis on the image group. In a UP image
both of the first two sets then retain their cardinalities.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {A B C : Finset G}

theorem outer_three (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) : 3 ≤ #A := by
  by_contra! le
  obtain ⟨a,aa⟩ := ha
  have comm : ∀ i ∈ A, ∀ j ∈ A, Commute (a⁻¹*i) (a⁻¹*j) := by
    intro i hi j hj
    by_cases ai : a = i
    · subst i; simp
    rcases exhaust_two (show #A ≤ 2 by omega) aa hi ai j hj with h|h
    · subst j; simp
    · subst j; exact Commute.refl _
  exact no_abelian_cover h2 ⟨a,aa⟩ hb hc (Subset.refl _) comm
    (fun _ hp _ hd u => multiple_left bad hp hd u)

/-- All that remains for a bad grid of at most four by three. -/
theorem full_grid (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (ca : #A ≤ 4) (cb : #B ≤ 3) : #A = 4 ∧ #B = 3 ∧ 4 ≤ #C := by
  have low {X Y : Finset G} (bad' : ¬ Triple X Y C) (hx : X.Nonempty)
      (hy : Y.Nonempty) (small : #Y ≤ 3) : 4 ≤ #X := by
    have := outer_three h2 bad' hx hy hc
    by_contra! no
    have large := middle_four h2 bad' (by omega) hy hc
    omega
  have l := low bad ha hb cb
  have rr : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun u => bad (reverse_triple u)
  have r := outer_three h2 rr hc.inv hb.inv ha.inv
  rw [card_inv] at r
  have r' : 4 ≤ #C := by
    by_contra! no
    have large := middle_four h2 rr (by rw [card_inv];omega) hb.inv ha.inv
    rw [card_inv] at large
    omega
  have m : 3 ≤ #B := by
    by_contra! no
    have := binary_six h2 bad ha hb hc (by omega)
    omega
  exact ⟨by omega,by omega,r'⟩

def part (f : G →* D) (A : Finset G) (s : D) := A.filter fun a => f a = s

omit [DecidableEq G] in
theorem part_subset (f : G →* D) (A : Finset G) (s : D) : part f A s ⊆ A :=
  filter_subset _ _

omit [DecidableEq G] in
theorem part_nonempty {f : G →* D} {s : D} (hs : s ∈ A.image f) :
    (part f A s).Nonempty := by
  obtain ⟨a,ha,e⟩ := mem_image.mp hs
  exact ⟨a,mem_filter.mpr ⟨ha,e⟩⟩

omit [DecidableEq G] in
theorem part_all {f : G →* D} {s : D} (eq : #(part f A s) = #A) :
    #(A.image f) ≤ 1 := by
  have full := eq_of_subset_of_card_le (part_subset f A s) eq.ge
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  rw [← full] at hx hy
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

omit [DecidableEq G] in
theorem bad_part (bad : ¬ Triple A B C) (f : G →* D)
    (hit : Triple (A.image f) (B.image f) (C.image f)) :
    ∃ p ∈ A.image f, ∃ q ∈ B.image f, ∃ r ∈ C.image f,
      ¬ Triple (part f A p) (part f B q) (part f C r) := by
  obtain ⟨p,hp,q,hq,r,hr,u⟩ := hit
  refine ⟨p,hp,q,hq,r,hr,?_⟩
  rintro ⟨a,ha,b,hb,c,hc,v⟩
  obtain ⟨aa,ea⟩ := mem_filter.mp ha
  obtain ⟨bb,eb⟩ := mem_filter.mp hb
  obtain ⟨cc,ec⟩ := mem_filter.mp hc
  apply bad
  refine ⟨a,aa,b,bb,c,cc,?_⟩
  intro i hi j hj k hk e
  have h := congrArg f e
  simp only [map_mul,ea,eb,ec] at h
  obtain ⟨ei,ej,ek⟩ := u _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)
    _ (mem_image_of_mem _ hk) h
  exact v _ (mem_filter.mpr ⟨hi,ei⟩) _ (mem_filter.mpr ⟨hj,ej⟩)
    _ (mem_filter.mpr ⟨hk,ek⟩) e

#print axioms outer_three
#print axioms full_grid
#print axioms part_subset
#print axioms part_nonempty
#print axioms part_all
#print axioms bad_part

/-- Any image that detects a difference in A or B still gives a bad
triple. The target group is arbitrary. -/
theorem bad_image (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (f : G →* D)
    (detect : 1 < #(A.image f) ∨ 1 < #(B.image f)) :
    ¬ Triple (A.image f) (B.image f) (C.image f) := by
  intro hit
  obtain ⟨p,hp,q,hq,r,hr,no⟩ := bad_part bad f hit
  have smallA := card_le_card (part_subset f A p)
  have smallB := card_le_card (part_subset f B q)
  obtain ⟨e,t,_⟩ := full_grid h2 no (part_nonempty hp) (part_nonempty hq) (part_nonempty hr)
    (by omega) (by omega)
  exact detect.elim (fun h => (not_le.mpr h) (part_all (e.trans ca.symm)))
    (fun h => (not_le.mpr h) (part_all (t.trans cb.symm)))

theorem up_image (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (f : G →* D)
    (up : HasUniqueNProd 2 D) (detect : 1 < #(A.image f) ∨ 1 < #(B.image f)) :
    #(A.image f) = 4 ∧ #(B.image f) = 3 ∧ 4 ≤ #(C.image f) := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  exact full_grid up (bad_image h2 bad ca cb f detect) (ha.image f) (hb.image f) (hc.image f)
    (card_image_le.trans ca.le) (card_image_le.trans cb.le)

/-- Every homomorphism into a three-fold unique-product group has
singleton images on both of the first factors. -/
theorem collapse_image (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) (f : G →* D)
    (up : HasUniqueNProd 3 D) : #(A.image f) = 1 ∧ #(B.image f) = 1 := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  have weak : ¬ (1 < #(A.image f) ∨ 1 < #(B.image f)) := fun det =>
    bad_image h2 bad ca cb f det (triple_of_three up (ha.image _) (hb.image _) (hc.image _))
  have a := card_pos.mpr (ha.image f)
  have b := card_pos.mpr (hb.image f)
  omega

#print axioms bad_image
#print axioms up_image
#print axioms collapse_image

end Kourovka.«20.12»

/-!
## Pairing with independent choices of endpoint

Each pair has a private end at the chosen multiplier. The choice of
end is allowed to depend on the pair as well as on the multiplier.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D ι : Type*} [Group G] [DecidableEq G] [Group D]
variable {L R : ι → G} {A B C X : Finset G} {x p q : G}

def orient (b : ι → Bool) (L R : ι → G) (i : ι) := if b i then L i else R i

def oriented (b : ι → Bool) (t : ι → D) (i : ι) := if b i then t i else (t i)⁻¹

omit [Group G] [DecidableEq G] in
theorem RowPairing.reorient (d : RowPairing A L R) (b : ι → Bool) :
    RowPairing A (orient b L R) (orient b R L) := by
  obtain ⟨inj,inj',left,right,sep⟩ := d
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j e
    unfold orient at e
    split at e <;> split at e
    · exact inj e
    · exact (sep _ _ e).elim
    · exact (sep _ _ e.symm).elim
    · exact inj' e
  · intro i j e
    unfold orient at e
    split at e <;> split at e
    · exact inj' e
    · exact (sep _ _ e.symm).elim
    · exact (sep _ _ e).elim
    · exact inj e
  · intro i
    unfold orient
    split <;> first | exact left i | exact right i
  · intro i
    unfold orient
    split <;> first | exact left i | exact right i
  · intro i j e
    unfold orient at e
    split at e <;> split at e
    · exact sep _ _ e
    · rename_i bi bj
      exact bj (inj e ▸ bi)
    · rename_i bi bj
      exact bi (inj' e ▸ bj)
    · exact sep _ _ e.symm

omit [DecidableEq G] in
theorem Label.orient_iff (b : ι → Bool) (t : ι → D) (f : G → D) :
    Label (orient b L R) (orient b R L) (oriented b t) X f ↔ Label L R t X f := by
  constructor
  · intro h x hx i
    have hi := h x hx i
    cases e : b i
    · simp only [orient,oriented,e,Bool.false_eq_true,↓reduceIte] at hi
      rw [hi,inv_mul_cancel_right]
    · simpa only [orient,oriented,e,↓reduceIte] using hi
  · intro h x hx i
    cases e : b i <;> simp [orient,oriented,e,h x hx i]

def PrivatePairs (A X : Finset G) (L R : ι → G) : Prop :=
  ∃ x ∈ X, ∀ i, UniqueMul X A x (L i) ∨ UniqueMul X A x (R i)

theorem RowPairing.label_pairs (d : RowPairing A L R)
    (step : ∀ X : Finset G, X.Nonempty → PrivatePairs A X L R)
    (t : ι → D) (X : Finset G) : ∃ f, Label L R t X f := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 1,by simp [Label]⟩
    obtain ⟨x,hx,either⟩ := step X ne
    obtain ⟨f,h⟩ := ih _ (erase_ssubset hx)
    let b (i : ι) := decide (UniqueMul X A x (L i))
    have good : ∀ i, UniqueMul X A x (orient b L R i) := by
      intro i
      by_cases pr : UniqueMul X A x (L i)
      · simp [orient,b,pr]
      · simpa [orient,b,pr] using (either i).resolve_left pr
    obtain ⟨g,hg⟩ := ((Label.orient_iff b t f).mpr h).extend (d.reorient b) good
    exact ⟨g,(Label.orient_iff b t g).mp hg⟩

theorem RowPairing.free_pairs (d : RowPairing A L R)
    (step : ∀ X : Finset G, X.Nonempty → PrivatePairs A X L R) :
    Function.Injective (FreeGroup.lift (ratios L R)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  obtain ⟨X,hw'⟩ := label_word L R w 1
  obtain ⟨f,h⟩ := d.label_pairs step FreeGroup.of X
  have e := hw' f h
  rw [hw,mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

#print axioms RowPairing.reorient
#print axioms Label.orient_iff
#print axioms RowPairing.label_pairs
#print axioms RowPairing.free_pairs

/-- Each active prefix has at least one row of every pair. -/
def HitsRows (A B C : Finset G) (L R : ι → G) : Prop :=
  ∀ p, Active A B C p → ∀ i, L i ∈ rowSet A B p ∨ R i ∈ rowSet A B p

theorem HitsRows.private_pairs (d : HitsRows A B C L R) (ok : Triple X (A*B) C) :
    PrivatePairs A X L R := by
  obtain ⟨x,hx,p,hp,c,hc,u⟩ := ok
  have act : Active A B C p := by
    refine ⟨hp,c,hc,?_⟩
    intro v z hv hz eq
    exact (u x hx v hv z hz (by rw [mul_assoc,mul_assoc,eq])).2
  have allRows (a : G) (ha : a ∈ rowSet A B p) : UniqueMul X A x a := by
    obtain ⟨_,b,hb,e⟩ := mem_rowSet.mp ha
    intro y z hy hz f
    have yx := (u y hy (z*b) (mul_mem_mul hz hb) c hc (by
      rw [← mul_assoc y z b,f,mul_assoc x a b,e])).1
    exact ⟨yx,mul_left_cancel (by rwa [yx] at f : x*z = x*a)⟩
  exact ⟨x,hx,fun i => (d p act i).imp (allRows _) (allRows _)⟩

theorem HitsRows.free (d : HitsRows A B C L R) (pair : RowPairing A L R)
    (ok : ∀ X : Finset G, X.Nonempty → Triple X (A*B) C) :
    Function.Injective (FreeGroup.lift (ratios L R)) :=
  pair.free_pairs (fun Y hy => d.private_pairs (ok Y hy))

/-- Two disjoint pairs hitting every repeated prefix, even when the
first collision graph has an extra edge. -/
theorem Marking.pairs (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ L R : Bool → G, RowPairing A L R ∧ HitsRows A B C L R := by
  obtain ⟨a,ap,viaA⟩ := d.symm.pivot h2 bad ca cb hc
  obtain ⟨b,bq,viaB⟩ := d.pivot h2 bad ca cb hc
  obtain ⟨z,az,ep⟩ := pair_from_member d.left ap
  obtain ⟨w,bw,eq⟩ := pair_from_member d.right bq
  let L : Bool → G := fun i => if i then z else a
  let R : Bool → G := fun i => if i then b else w
  have left (i : Bool) : L i ∈ rowSet A B p := by cases i <;> simp [ep,L]
  have right (i : Bool) : R i ∈ rowSet A B q := by cases i <;> simp [eq,R]
  refine ⟨L,R,⟨?_,?_,fun i => rowSet_subset (left i),fun i => rowSet_subset (right i),?_⟩,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [L,az,az.symm]
  · intro i j
    cases i <;> cases j <;> simp [R,bw,bw.symm]
  · intro i j e
    exact disjoint_left.mp d.disjoint (left i) (e.symm ▸ right j)
  · intro r hr i
    by_cases rp : r = p
    · exact .inl (by rw [rp]; exact left i)
    by_cases rq : r = q
    · exact .inr (by rw [rq]; exact right i)
    cases i
    · exact .inl (viaA r (hr.multiple bad) rq)
    · exact .inr (viaB r (hr.multiple bad) rp)

/-- The ambient group contains a free subgroup of rank two. -/
def HasFreePair (G : Type*) [Group G] := ∃ t : Bool → G, Function.Injective (FreeGroup.lift t)

theorem free_of_left_triples (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ok : ∀ X : Finset G, X.Nonempty → Triple X (A*B) C) : HasFreePair G := by
  obtain ⟨p,q,d⟩ := marking_exists h2 bad ca cb hc
  obtain ⟨L,R,pair,hit⟩ := d.pairs h2 bad ca cb hc
  exact ⟨_,hit.free pair ok⟩

#print axioms HitsRows.private_pairs
#print axioms HitsRows.free
#print axioms Marking.pairs
#print axioms free_of_left_triples

end Kourovka.«20.12»
