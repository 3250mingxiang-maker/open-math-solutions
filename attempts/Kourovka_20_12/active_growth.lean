/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import marked_grids
public import translated_paths
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

/-!
## Expansion of the first factor alone

Deleting all multipliers at a grouped unique label removes a whole
set of points indexed by the incident middle letters.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X P E F T : Finset G} {p q i j c g x a b : G}

def incident (A B E : Finset G) : Finset G :=
  B.filter fun b => ∃ a ∈ A, a*b ∈ E

def source (X P : Finset G) (g : G) : Finset G :=
  P.filter fun p => g*p⁻¹ ∈ X

theorem mem_source : p ∈ source X P g ↔ p ∈ P ∧ g*p⁻¹ ∈ X := mem_filter

theorem source_nonempty (hg : g ∈ X*P) : (source X P g).Nonempty := by
  obtain ⟨x,hx,p,hp,rfl⟩ := mem_mul.mp hg
  exact ⟨p,mem_source.mpr ⟨hp,by rwa [mul_inv_cancel_right]⟩⟩

theorem source_unique (un : UniqueMul (X*P) C g c) (hp : p ∈ source X P g) :
    UniqueMul P C p c := by
  have hx := (mem_source.mp hp).2
  exact drop_multiplier hx (by rwa [inv_mul_cancel_right])

theorem source_subset (hf : ActiveIn P C F) (hc : c ∈ C) (un : UniqueMul (X*P) C g c) :
    source X P g ⊆ F := fun _ hp => hf _ (mem_source.mp hp).1 _ hc (source_unique un hp)

theorem source_delete (X A B : Finset G) (g : G) :
    ∃ T ⊆ X, #T = #(source X (A*B) g) ∧
      #(incident A B (source X (A*B) g)) ≤ #((X*A) \ ((X \ T)*A)) := by
  let E := source X (A*B) g
  let f := fun t : G => g*t⁻¹
  let T := E.image f
  have inj : Function.Injective f := fun _ _ h => inv_injective (mul_left_cancel h)
  have sub : T ⊆ X := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact (mem_source.mp hp).2
  refine ⟨T,sub,card_image_of_injective _ inj,?_⟩
  rw [← card_image_of_injective (incident A B (source X (A*B) g)) inj]
  apply card_le_card
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  obtain ⟨h,⟨a,ha,hab⟩⟩ := mem_filter.mp hb
  have hxa : f (a*b) ∈ X := (mem_source.mp hab).2
  refine mem_sdiff.mpr ⟨mem_mul.mpr ⟨_,hxa,a,ha,by unfold f; group⟩,?_⟩
  intro hz
  obtain ⟨y,hy,t,ht,eq⟩ := mem_mul.mp hz
  obtain ⟨yx,out⟩ := mem_sdiff.mp hy
  have yt : f (t*b) = y := by
    unfold f at eq ⊢
    rw [mul_inv_rev,← mul_assoc,← eq,mul_inv_cancel_right]
  have htb : t*b ∈ E :=
    mem_source.mpr ⟨mul_mem_mul ht h,show f (t*b) ∈ X by rwa [yt]⟩
  exact out (mem_image.mpr ⟨_,htb,yt⟩)

#print axioms mem_source
#print axioms source_nonempty
#print axioms source_unique
#print axioms source_subset
#print axioms source_delete

/-- The additive lower bound follows by deleting one unique row at a time. -/
theorem first_sum_bound (h2 : HasUniqueNProd 2 G) (ha : A.Nonempty) (hx : X.Nonempty) :
    #X + #A ≤ #(X*A) + 1 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨x,hx',a,ha',un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty hx ha
    have eq := card_erase_add_one hx'
    have sub : X.erase x * A ⊆ X*A := mul_subset_mul (erase_subset _ _) (Subset.refl _)
    have lt : #(X.erase x * A) < #(X*A) := by
      apply card_lt_card
      refine ⟨sub,?_⟩
      intro h
      obtain ⟨y,hy,b,hb,e⟩ := mem_mul.mp (h (mul_mem_mul hx' ha'))
      exact (mem_erase.mp hy).1 (un (mem_erase.mp hy).2 hb e).1
    rcases (X.erase x).eq_empty_or_nonempty with emp | rem
    · rw [emp,card_empty] at eq
      have base : #A ≤ #(X*A) := card_le_card_mul_left hx
      omega
    · have step := ih _ (erase_ssubset hx') rem
      omega

/-- General quantitative deletion lemma. The second inequality in the
step hypothesis handles the very last nonempty batch. -/
theorem incidence_growth (h2 : HasUniqueNProd 2 G) (ha : A.Nonempty)
    (m n bonus : ℕ)
    (step : ∀ Y : Finset G, Y.Nonempty → ∃ g ∈ Y*(A*B),
      let E := source Y (A*B) g
      m * #E ≤ n * #(incident A B E) ∧
      m * #E + bonus + n ≤ n * (#E + #A))
    (hx : X.Nonempty) : m * #X + bonus ≤ n * #(X*A) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨g,hg,good,last⟩ := step X hx
    obtain ⟨T,sub,ct,bound⟩ := source_delete X A B g
    have ne : T.Nonempty := card_pos.mp (by rw [ct]; exact card_pos.mpr (source_nonempty hg))
    have sz := card_sdiff_add_card_eq_card sub
    rcases (X \ T).eq_empty_or_nonempty with emp | rem
    · rw [emp,card_empty,zero_add] at sz
      rw [← ct,sz] at last
      have endpt := Nat.mul_le_mul_left n (first_sum_bound h2 ha hx)
      rw [Nat.mul_add n _ 1,Nat.mul_one] at endpt
      omega
    · have old := ih _ (sdiff_ssubset sub ne) rem
      have loss := good.trans (Nat.mul_le_mul_left n bound)
      have prod : (X \ T)*A ⊆ X*A := mul_subset_mul sdiff_subset (Subset.refl _)
      rw [← sz,Nat.mul_add,ct,← card_sdiff_add_card_eq_card prod,Nat.mul_add]
      omega

#print axioms first_sum_bound
#print axioms incidence_growth

theorem incident_two (mp : Multiple A B p) (hp : p ∈ E) :
    2 ≤ #(incident A B E) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ac,e,f⟩ := mp
  have bd : b ≠ d := by
    intro eq
    subst b
    exact ac (mul_right_cancel (e.trans f.symm))
  have sub : ({b,d} : Finset G) ⊆ incident A B E := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hb,a,ha,e.symm ▸ hp⟩,mem_filter.mpr ⟨hd,c,hc,f.symm ▸ hp⟩⟩
  simpa [bd] using card_le_card sub

theorem incident_both (op : Omitted A B p i) (oq : Omitted A B q j)
    (ij : i ≠ j) (hp : p ∈ E) (hq : q ∈ E) : incident A B E = B := by
  refine Subset.antisymm (filter_subset _ _) ?_
  intro b hb
  apply mem_filter.mpr
  refine ⟨hb,?_⟩
  by_cases bi : b = i
  · obtain ⟨a,ha,e⟩ := (oq.2 b hb).mpr (bi ▸ ij)
    exact ⟨a,ha,e.symm ▸ hq⟩
  · obtain ⟨a,ha,e⟩ := (op.2 b hb).mpr bi
    exact ⟨a,ha,e.symm ▸ hp⟩

omit [Group G] in
theorem binary_subset (sub : E ⊆ ({p,q} : Finset G)) : #E ≤ 1 ∨ (#E = 2 ∧ E = {p,q}) := by
  have upper : #({p,q} : Finset G) ≤ 2 := by
    by_cases e : p = q <;> simp [e]
  by_cases h : #E ≤ 1
  · exact .inl h
  · have sz := card_le_card sub
    exact .inr ⟨by omega,eq_of_subset_of_card_le sub (by omega)⟩

/-- Different omissions give at least 3/2 expansion of A alone
for any last factor, if there are no further active prefixes. -/
theorem mixed_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (hf : ActiveIn (A*B) C {p,q}) (op : Omitted A B p i) (oq : Omitted A B q j)
    (ij : i ≠ j) (hx : X.Nonempty) : 3 * #X + 4 ≤ 2 * #(X*A) := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  apply incidence_growth (B := B) h2 ha 3 2 4 _ hx
  intro Y hy
  obtain ⟨g,hg,c,hc',un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (hy.mul (ha.mul hb)) hc
  refine ⟨g,hg,?_⟩
  obtain ⟨t,ht⟩ := source_nonempty hg
  have hit := incident_two (multiple_left bad (mem_source.mp ht).1 hc' (source_unique un ht)) ht
  dsimp only
  rcases binary_subset (source_subset hf hc' un) with h|⟨ct,eq⟩
  · omega
  · have full := incident_both (E := source Y (A*B) g) op oq ij (by simp [eq]) (by simp [eq])
    rw [full,cb,ca,ct]
    decide

#print axioms incident_two
#print axioms incident_both
#print axioms binary_subset
#print axioms mixed_growth

/-- No repeated product in BC uses the last entry c. -/
def FreeLast (B C : Finset G) (c : G) : Prop :=
  c ∈ C ∧ ∀ t, Multiple C⁻¹ B⁻¹ t → c⁻¹ ∉ rowSet C⁻¹ B⁻¹ t

def CommonLast (P C : Finset G) (p q c : G) : Prop :=
  c ∈ C ∧ UniqueMul P C p c ∧ UniqueMul P C q c

theorem common_is_free (op : Omitted A B p i) (oq : Omitted A B q j)
    (ij : i ≠ j) (h : CommonLast (A*B) C p q c) : FreeLast B C c := by
  refine ⟨h.1,?_⟩
  intro t mt ct
  have u := op.restrict h.1 h.2.1 t mt ct
  have v := oq.restrict h.1 h.2.2 t mt ct
  exact ij (inv_injective (mul_left_cancel (u.trans v.symm)))

theorem source_pair {t : G} (hp : p ∈ source X (A*B) g) (ht : p*c*t ∈ A*B*C) :
    g*c*t ∈ X*(A*B)*C := by
  have x := (mem_source.mp hp).2
  have h := mul_mem_mul x ht
  rw [← mul_assoc X (A*B) C,← mul_assoc (g*p⁻¹) (p*c) t,← mul_assoc (g*p⁻¹) p c,
    inv_mul_cancel_right] at h
  exact h

/-- If there is at most one common last entry, some padded unique pair
has only one possible initial multiplier in X. -/
theorem single_source (h2 : HasUniqueNProd 2 G) (mp : Multiple A B p)
    (hc : C.Nonempty) (hf : ActiveIn (A*B) C {p,q})
    (few : ∀ c d, CommonLast (A*B) C p q c → CommonLast (A*B) C p q d → c = d)
    (hx : X.Nonempty) :
    ∃ g ∈ X*(A*B), ∃ c ∈ C, UniqueMul (X*(A*B)) C g c ∧ #(source X (A*B) g) = 1 := by
  have hp : p ∈ A*B := by
    obtain ⟨a,ha,b,hb,_,_,_,_,_,e,_⟩ := mp
    exact mem_mul.mpr ⟨a,ha,b,hb,e⟩
  have hX := hx.mul (show (A*B).Nonempty from ⟨p,hp⟩)
  by_contra no
  have both {g c : G} (hg : g ∈ X*(A*B)) (hc' : c ∈ C) (u : UniqueMul (X*(A*B)) C g c) :
      p ∈ source X (A*B) g ∧ CommonLast (A*B) C p q c := by
    rcases binary_subset (source_subset hf hc' u) with sm | ⟨_,eq⟩
    · have pos := card_pos.mpr (source_nonempty hg)
      exact (no ⟨g,hg,c,hc',u,by omega⟩).elim
    · have h : p ∈ source X (A*B) g := by simp [eq]
      exact ⟨h,hc',source_unique u h,source_unique u (by simp [eq])⟩
  obtain ⟨g,hg,c,hc',u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty hX hc
  obtain ⟨t,ne,hr,hl⟩ := active_neighbors mp hc'
  obtain ⟨z,hz,d,hd,v,_,gap⟩ := directional_unique h2 hX hc ne ne
  obtain ⟨pz,hit⟩ := both hz hd v
  have cd := few c d (both hg hc' u).2 hit
  subst d
  exact gap.elim (· (source_pair pz hr)) (· (source_pair pz hl))

#print axioms common_is_free
#print axioms source_pair
#print axioms single_source

/-- A prefix with a single source provides a whole group of unique
products, all with the same multiplier from X. -/
theorem private_row (hx : x ∈ X) (hp : p ∈ A*B) (eq : x*p = g)
    (size : #(source X (A*B) g) = 1) (ha : a ∈ rowSet A B p) :
    UniqueMul X A x a := by
  have pg : p ∈ source X (A*B) g :=
    mem_source.mpr ⟨hp,by rw [← eq,mul_inv_cancel_right]; exact hx⟩
  obtain ⟨_,b,hb,e⟩ := mem_rowSet.mp ha
  intro y v hy hv f
  have vg : v*b ∈ source X (A*B) g := by
    apply mem_source.mpr
    refine ⟨mul_mem_mul hv hb,?_⟩
    rw [← eq,← e,← mul_assoc,← f,mul_assoc y,mul_inv_cancel_right]
    exact hy
  have h := card_le_one.mp size.le _ vg _ pg
  have va := mul_right_cancel (h.trans e.symm)
  exact ⟨mul_right_cancel (by rw [va] at f; exact f : y*a = x*a),va⟩

/-- Two different unique outputs in X,A with the same x ∈ X. -/
def TwoPrivate (X A : Finset G) : Prop :=
  ∃ x ∈ X, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ UniqueMul X A x a ∧ UniqueMul X A x b

theorem double_private (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (mp : Multiple A B p) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {p,q})
    (few : ∀ c d, CommonLast (A*B) C p q c → CommonLast (A*B) C p q d → c = d)
    (hx : X.Nonempty) : TwoPrivate X A := by
  obtain ⟨g,hg,c,hc',un,ct⟩ := single_source h2 mp hc hf few hx
  obtain ⟨x,hx',t,ht,e⟩ := mem_mul.mp hg
  have h : UniqueMul (A*B) C t c := drop_multiplier hx' (by rwa [e])
  obtain ⟨a,ha,i,hi,b,hb,j,hj,ab,f,k⟩ := multiple_left bad ht hc' h
  exact ⟨x,hx',a,ha,b,hb,ab,private_row hx' ht e ct (mem_rowSet.mpr ⟨ha,i,hi,f⟩),
    private_row hx' ht e ct (mem_rowSet.mpr ⟨hb,j,hj,k⟩)⟩

theorem private_growth (step : ∀ Y : Finset G, Y.Nonempty → TwoPrivate Y A)
    (hx : X.Nonempty) : 2 * #X + #A ≤ #(X*A) + 2 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨x,h,a,ha,b,hb,ab,ua,ub⟩ := step X hx
    have size := card_erase_add_one h
    rcases (X.erase x).eq_empty_or_nonempty with emp|rem
    · rw [emp,card_empty] at size
      have bound : #A ≤ #(X*A) := card_le_card_mul_left hx
      omega
    · have old := ih _ (erase_ssubset h) rem
      have lose {i : G} (hi : i ∈ A) (u : UniqueMul X A x i) :
          x*i ∈ (X*A) \ (X.erase x * A) := by
        apply mem_sdiff.mpr
        refine ⟨mul_mem_mul h hi,?_⟩
        intro too
        obtain ⟨y,hy,t,ht,e⟩ := mem_mul.mp too
        exact (mem_erase.mp hy).1 (u (mem_erase.mp hy).2 ht e).1
      have sub : ({x*a,x*b} : Finset G) ⊆ (X*A) \ (X.erase x * A) := by
        rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨lose ha ua,lose hb ub⟩
      have lower := card_le_card sub
      have ne : x*a ≠ x*b := fun e => ab (mul_left_cancel e)
      simp only [card_insert_of_notMem (show x*a ∉ ({x*b} : Finset G) by simpa using ne),
        card_singleton] at lower
      have parts := card_sdiff_add_card_eq_card
        (show X.erase x * A ⊆ X*A from mul_subset_mul (erase_subset _ _) (Subset.refl _))
      omega

/-- The stronger expansion bound holds whenever at most one last entry
is free from collisions in BC. The two omissions have to differ. -/
theorem Marking.free_growth (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {p,q})
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j)
    (few : ∀ c e, FreeLast B C c → FreeLast B C e → c = e)
    (hx : X.Nonempty) : TwoPrivate X A ∧ 2 * #X + 2 ≤ #(X*A) := by
  have step : ∀ Y : Finset G, Y.Nonempty → TwoPrivate Y A :=
    fun _ hy => double_private h2 bad (d.first.multiple bad) hc hf
      (fun c e h k => few c e (common_is_free op oq ij h) (common_is_free op oq ij k)) hy
  have bound := private_growth step hx
  exact ⟨step _ hx,by omega⟩

#print axioms private_row
#print axioms double_private
#print axioms private_growth
#print axioms Marking.free_growth

end Kourovka.«20.12»

/-!
## A connected middle graph implies expansion of A

This argument applies to any middle size. It permits cycles, repeated
letter pairs and additional active prefixes. All inequalities are integral.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X D E : Finset G} {x a b c d i j k p q : G}

theorem private_first (hx : x ∈ X) (un : UniqueMul X (A*B*C) x d)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (e : a*b*c = d) :
    x*a ∈ (X*A) \ (X.erase x * A) := by
  refine mem_sdiff.mpr ⟨mul_mem_mul hx ha,?_⟩
  intro h
  obtain ⟨y,hy,t,ht,eq⟩ := mem_mul.mp h
  have f : y*(t*b*c) = x*d := by
    rw [← mul_assoc y,← mul_assoc y,eq,mul_assoc x,mul_assoc x,e]
  exact (mem_erase.mp hy).1
    (un (mem_erase.mp hy).2 (mul_mem_mul (mul_mem_mul ht hb) hc) f).1

theorem private_second (hx : x ∈ X) (un : UniqueMul X (A*B*C) x d)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (e : a*b*c = d) :
    x*(a*b) ∈ (X*(A*B)) \ (X.erase x * (A*B)) := by
  refine mem_sdiff.mpr ⟨mul_mem_mul hx (mul_mem_mul ha hb),?_⟩
  intro h
  obtain ⟨y,hy,t,ht,eq⟩ := mem_mul.mp h
  have f : y*(t*c) = x*d := by rw [← mul_assoc,eq,mul_assoc x,e]
  exact (mem_erase.mp hy).1 (un (mem_erase.mp hy).2 (mul_mem_mul ht hc) f).1

omit [Group G] [DecidableEq G] in
theorem loss_sum (ha : a ∈ D) (hb : b ∈ E) (hi : i ∈ D) (hj : j ∈ E)
    (ne : a ≠ i ∨ b ≠ j) : 3 ≤ #D + #E := by
  have hd := card_pos.mpr (show D.Nonempty from ⟨a,ha⟩)
  have he := card_pos.mpr (show E.Nonempty from ⟨b,hb⟩)
  rcases ne with t|t
  · have h : ¬ #D ≤ 1 := fun e => t (card_le_one.mp e _ ha _ hi)
    omega
  · have h : ¬ #E ≤ 1 := fun e => t (card_le_one.mp e _ hb _ hj)
    omega

theorem three_losses (bad : ¬ Triple A B C) (hx : x ∈ X) (hd : d ∈ A*B*C)
    (un : UniqueMul X (A*B*C) x d) :
    3 ≤ #((X*A) \ (X.erase x * A)) + #((X*(A*B)) \ (X.erase x * (A*B))) := by
  obtain ⟨p,hp,c,hc,rfl⟩ := mem_mul.mp hd
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
  have more : ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, i*j*k = a*b*c ∧ (a ≠ i ∨ a*b ≠ i*j) := by
    by_contra no
    apply bad
    refine ⟨a,ha,b,hb,c,hc,?_⟩
    intro i hi j hj k hk eq
    have h : ¬ (a ≠ i ∨ a*b ≠ i*j) := fun v => no ⟨i,hi,j,hj,k,hk,eq,v⟩
    push Not at h
    obtain ⟨rfl,e⟩ := h
    exact ⟨rfl,mul_left_cancel e.symm,mul_left_cancel (by rwa [← e] at eq : a*b*k = a*b*c)⟩
  obtain ⟨i,hi,j,hj,k,hk,e,ne⟩ := more
  apply loss_sum (private_first hx un ha hb hc rfl) (private_second hx un ha hb hc rfl)
    (private_first hx un hi hj hk e) (private_second hx un hi hj hk e)
  exact ne.imp (fun h eq => h (mul_left_cancel eq)) (fun h eq => h (mul_left_cancel eq))

/-- The two layers in the three-factor packing inequality, retaining
the whole contribution of the last row. -/
theorem triple_packing (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hx : X.Nonempty) :
    3 * #X + #A + #(A*B) ≤ #(X*A) + #(X*(A*B)) + 3 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨x,h,d,hd,u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty hx ((ha.mul hb).mul hc)
    have sx := card_erase_add_one h
    rcases (X.erase x).eq_empty_or_nonempty with emp|rem
    · rw [emp,card_empty] at sx
      obtain ⟨t,eq⟩ := card_eq_one.mp (show #X = 1 by omega)
      rw [eq,card_singleton,card_singleton_mul,card_singleton_mul]
      omega
    · have old := ih _ (erase_ssubset h) rem
      have loss := three_losses bad h hd u
      have first := card_sdiff_add_card_eq_card
        (show X.erase x * A ⊆ X*A from mul_subset_mul (erase_subset _ _) (Subset.refl _))
      have last := card_sdiff_add_card_eq_card
        (show X.erase x * (A*B) ⊆ X*(A*B) from mul_subset_mul (erase_subset _ _) (Subset.refl _))
      omega

#print axioms private_first
#print axioms private_second
#print axioms loss_sum
#print axioms three_losses
#print axioms triple_packing

/-- A construction of a connected letter graph. Each additional
letter has at least one edge to an earlier one. -/
inductive LinkedLetters (A : Finset G) : Finset G → Prop where
  | single (i : G) : LinkedLetters A {i}
  | add {D : Finset G} {i j a b : G} (connected : LinkedLetters A D)
      (new : i ∉ D) (old : j ∈ D) (ha : a ∈ A) (hb : b ∈ A) (edge : a*i = b*j) :
      LinkedLetters A (insert i D)

/-- The newly adjoined translate overlaps the preceding union in
at least |X| points, by right cancellation in the group. -/
theorem letter_step (X : Finset G) (hj : j ∈ B) (ha : a ∈ A) (hb : b ∈ A)
    (edge : a*i = b*j) :
    #((X*A) * insert i B) + #X ≤ #((X*A)*B) + #(X*A) := by
  let Y := X*A
  have incl : X * ({a*i} : Finset G) ⊆ (Y * {i}) ∩ (Y * B) := by
    intro w hw
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_mul.mp hw
    obtain rfl := mem_singleton.mp ht
    apply mem_inter.mpr
    constructor
    · rw [← mul_assoc]
      exact mul_mem_mul (mul_mem_mul hx ha) (mem_singleton_self _)
    · rw [edge,← mul_assoc]
      exact mul_mem_mul (mul_mem_mul hx hb) hj
  have lower := card_le_card incl
  rw [card_mul_singleton] at lower
  have total := card_union_add_card_inter (Y * {i}) (Y * B)
  rw [card_mul_singleton] at total
  change #(Y * insert i B) + #X ≤ #(Y*B) + #Y
  rw [← singleton_union,mul_union]
  omega

theorem LinkedLetters.overlap (h : LinkedLetters A B) (X : Finset G) :
    #((X*A)*B) + #B * #X ≤ #B * #(X*A) + #X := by
  induction h with
  | single i => simp [card_mul_singleton]
  | @add D i j a b _ new old ha hb edge ih =>
    have step := letter_step X old ha hb edge
    rw [card_insert_of_notMem new,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    omega

/-- An expansion bound depending only on A, for every middle size.
No condition on the other collisions is needed. -/
theorem connected_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (connected : LinkedLetters A B)
    (hx : X.Nonempty) :
    (#B + 2) * #X + #A + #(A*B) ≤ (#B + 1) * #(X*A) + 3 := by
  have lower := triple_packing h2 bad ha hb hc hx
  have upper := connected.overlap X
  rw [← mul_assoc] at lower
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

/-- Two different omissions imply connectivity, even if other
labels occur with multiplicity three. -/
theorem connected_of_omissions (cb : #B = 3)
    (op : Omitted A B p i) (oq : Omitted A B q j) (ij : i ≠ j) : LinkedLetters A B := by
  obtain ⟨k,hk,ki,kj⟩ := third_letter cb op.1 oq.1 ij
  obtain ⟨a,ha,e⟩ := (op.2 j oq.1).mpr ij.symm
  obtain ⟨b,hb,f⟩ := (op.2 k hk).mpr ki
  obtain ⟨c,hc,g⟩ := (oq.2 i op.1).mpr ij
  obtain ⟨d,hd,h⟩ := (oq.2 k hk).mpr kj
  have step : LinkedLetters A {j,k} := LinkedLetters.add (.single k)
    (by simpa using kj.symm) (mem_singleton_self k) ha hb (e.trans f.symm)
  rw [name_three cb op.1 oq.1 hk ij ki.symm kj.symm]
  exact LinkedLetters.add step (by simp [ij,ki.symm])
    (show k ∈ ({j,k} : Finset G) by simp) hc hd (g.trans h.symm)

#print axioms letter_step
#print axioms LinkedLetters.overlap
#print axioms connected_growth
#print axioms connected_of_omissions

end Kourovka.«20.12»

/-!
## Two freely generating conjugates

A pair of active sites with specified inactive neighbors forces a free
subgroup. An edge joins two translates, and at a change of generator
we insert one intermediate copy. No cyclic reduction is needed.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P X Y : Finset G} {u x y g h k : G}

def other (i : Bool × Bool) := (i.1, !i.2)

def port (u x y g : G) (i : Bool × Bool) :=
  g * site u i.1 * (if i.2 then x else y)

/-- The first coordinate chooses one of two conjugates. -/
def conjugates (u x y : G) (i : Bool) :=
  site u i * (x*u*y⁻¹) * (site u i)⁻¹

/-- The two endpoints 1,u belong to P. The other eight specified
products do not belong to the set of possible active prefixes. -/
structure Neighbors (P : Finset G) (u x y : G) : Prop where
  one : 1 ∈ P
  last : u ∈ P
  firstX : x ∈ P \ {1,u}
  firstY : y ∈ P \ {1,u}
  firstInv : x⁻¹ ∈ P \ {1,u}
  firstOther : x⁻¹*y ∈ P \ {1,u}
  lastX : u*x ∈ P \ {1,u}
  lastY : u*y ∈ P \ {1,u}
  lastInv : u*y⁻¹ ∈ P \ {1,u}
  lastOther : u*y⁻¹*x ∈ P \ {1,u}

variable {i j s t : Bool × Bool}

theorem Neighbors.at_port (d : Neighbors P u x y) (g : G) (i : Bool × Bool) :
    port u x y g i ∈ ({g} : Finset G)*(P \ {1,u}) := by
  rw [port,mul_assoc]
  apply mul_mem_mul (mem_singleton_self _)
  rcases i with ⟨_|_,_|_⟩ <;> simp only [site, Bool.false_eq_true, ↓reduceIte, one_mul]
  · exact d.firstY
  · exact d.firstX
  · exact d.lastY
  · exact d.lastX

theorem Neighbors.bridge (d : Neighbors P u x y) (g : G) {a b : Bool} (ne : a ≠ b) :
    Ends P {1,u} {g} (g*site u a) (g*site u b) := by
  cases a <;> cases b
  · exact (ne rfl).elim
  · exact single_link d.one d.last g
  · exact (single_link d.one d.last g).swap
  · exact (ne rfl).elim

/-- Besides its outer endpoint, an edge covers the base of the same
site and its other port. The latter permits two successive equal letters. -/
structure Segment (P : Finset G) (u x y : G) (X : Finset G)
    (g h : G) (i j : Bool × Bool) : Prop where
  ends : Ends P {1,u} X (port u x y g i) (port u x y h j)
  lbase : g*site u i.1 ∈ X*(P \ {1,u})
  lport : port u x y g (other i) ∈ X*(P \ {1,u})
  rbase : h*site u j.1 ∈ X*(P \ {1,u})
  rport : port u x y h (other j) ∈ X*(P \ {1,u})

theorem Segment.swap (a : Segment P u x y X g h i j) :
    Segment P u x y X h g j i :=
  ⟨a.ends.swap,a.rbase,a.rport,a.lbase,a.lport⟩

theorem Neighbors.positive (d : Neighbors P u x y) (g : G) (a : Bool) :
    ∃ X, Segment P u x y X g (g*conjugates u x y a) (a,true) (a,false) := by
  let z := g * site u a * x
  have mem (r : G) (hr : r ∈ P \ {1,u}) : z*r ∈ ({z} : Finset G)*(P \ {1,u}) :=
    mul_mem_mul (mem_singleton_self z) hr
  refine ⟨{z},?_,?_,?_,?_,?_⟩
  · have eq : port u x y (g*conjugates u x y a) (a,false) = z*u := by
      simp only [port,conjugates,z,Bool.false_eq_true,↓reduceIte]
      group
    rw [eq]
    simpa only [port,↓reduceIte,z,mul_one] using single_link d.one d.last z
  · simpa only [z,mul_inv_cancel_right] using mem _ d.firstInv
  · simpa [port,other,z,← mul_assoc] using mem _ d.firstOther
  · convert mem _ d.lastInv using 1
    dsimp only [conjugates,z]
    group
  · convert mem _ d.lastOther using 1
    simp only [port,other,conjugates,z, Bool.not_false,↓reduceIte]
    group

theorem Neighbors.letter (d : Neighbors P u x y) (g : G) (i : Bool × Bool) :
    ∃ X, Segment P u x y X g (g*FreeGroup.lift (conjugates u x y) (FreeGroup.mk [i]))
      i (other i) := by
  rcases i with ⟨a,_|_⟩
  · rw [FreeGroup.mk_eq_inv_of, map_inv, FreeGroup.lift_apply_of]
    obtain ⟨X,h⟩ := d.positive (g*(conjugates u x y a)⁻¹) a
    rw [inv_mul_cancel_right] at h
    exact ⟨X,h.swap⟩
  · rw [FreeGroup.mk_eq_of, FreeGroup.lift_apply_of]
    exact d.positive g a

#print axioms Neighbors.at_port
#print axioms Neighbors.bridge
#print axioms Segment.swap
#print axioms Neighbors.positive
#print axioms Neighbors.letter

theorem Segment.join (a : Segment P u x y X g h i j) (b : Segment P u x y Y h k s t)
    (d : Neighbors P u x y) (ne : j ≠ s) :
    ∃ Z, Segment P u x y Z g k i t := by
  suffices ∃ Z, X ⊆ Z ∧ Y ⊆ Z ∧ Ends P {1,u} Z (port u x y g i) (port u x y k t) by
    obtain ⟨Z,sub,sub',ends⟩ := this
    have l : X*(P \ {1,u}) ⊆ Z*(P \ {1,u}) := mul_subset_mul sub (Subset.refl _)
    have r : Y*(P \ {1,u}) ⊆ Z*(P \ {1,u}) := mul_subset_mul sub' (Subset.refl _)
    exact ⟨Z,ends,l a.lbase,l a.lport,r b.rbase,r b.rport⟩
  by_cases eq : j.1 = s.1
  · have opp : other s = j ∧ other j = s := by
      rcases j with ⟨j,_|_⟩ <;> rcases s with ⟨s,_|_⟩ <;> simp_all [other]
    exact ⟨X ∪ Y,subset_union_left,subset_union_right,a.ends.join b.ends
      (by rw [← opp.1]; exact b.lport) (by rw [← opp.2]; exact a.rport)⟩
  · have e := a.ends.join (d.bridge h eq) (d.at_port h j) a.rbase
    refine ⟨X ∪ {h} ∪ Y,Subset.trans subset_union_left subset_union_left,subset_union_right,
      e.join b.ends b.lbase ?_⟩
    rw [union_mul]
    exact mem_union_right _ (d.at_port h s)

theorem Segment.no_loop (a : Segment (A*B) u x y X g g i j)
    (d : Neighbors (A*B) u x y)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {1,u}) : False := by
  by_cases eq : j.1 = i.1
  · obtain ⟨ne,out,_⟩ := a.ends.force hf h2 bad hb hc
    have diff : i ≠ j := fun e => ne (by rw [e])
    have opp : other j = i := by
      rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;> simp_all [other]
    exact out (opp ▸ a.rport)
  · have e := a.ends.join (d.bridge g eq) (d.at_port g j) a.rbase
    apply (e.force hf h2 bad hb hc).2.1
    rw [union_mul]
    exact mem_union_right _ (d.at_port g i)

theorem Neighbors.word (d : Neighbors P u x y) (g : G) (i : Bool × Bool)
    (w : List (Bool × Bool)) (hr : FreeGroup.IsReduced (i::w)) :
    ∃ X j, Segment P u x y X g (g*FreeGroup.lift (conjugates u x y)
      (FreeGroup.mk (i::w))) i j := by
  induction w generalizing g i with
  | nil =>
    obtain ⟨X,e⟩ := d.letter g i
    exact ⟨X,other i,e⟩
  | cons s w ih =>
    obtain ⟨red,tail⟩ := FreeGroup.isReduced_cons_cons.mp hr
    have ne : other i ≠ s := by
      intro eq
      subst s
      have := red rfl
      change i.2 = (!i.2) at this
      generalize i.2 = b at this
      cases b <;> contradiction
    obtain ⟨X,a⟩ := d.letter g i
    let f := FreeGroup.lift (conjugates u x y)
    obtain ⟨Y,j,b⟩ := ih (g*f (FreeGroup.mk [i])) s tail
    obtain ⟨Z,e⟩ := a.join b d ne
    refine ⟨Z,j,?_⟩
    rw [mul_assoc,← map_mul,FreeGroup.mul_mk] at e
    exact e

theorem Neighbors.free (d : Neighbors (A*B) u x y)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {1,u}) :
    Function.Injective (FreeGroup.lift (conjugates u x y)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  have red := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w)] at hw ⊢
  cases e : w.toWord with
  | nil => rfl
  | cons i t =>
    rw [e] at hw red
    obtain ⟨X,j,a⟩ := d.word 1 i t red
    rw [hw,mul_one] at a
    exact (a.no_loop d h2 bad hb hc hf).elim

#print axioms Segment.join
#print axioms Segment.no_loop
#print axioms Neighbors.word
#print axioms Neighbors.free

end Kourovka.«20.12»

/-!
## A free subgroup from two active labels

Suppose there are just two active labels. One common middle letter
and two distinct further letters in their lifts suffice. This version
places no upper bound on any of the three cardinalities.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P F : Finset G} {i j k a b p q r u : G}

/-- Possible middle letters of lifts of p. -/
def Uses (A B : Finset G) (p k : G) : Prop :=
  k ∈ B ∧ ∃ a ∈ A, a*k = p

theorem ActiveIn.disjoint (hf : ActiveIn (A*B) C {p,q}) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty) :
    Disjoint (rowSet A B p) (rowSet A B q) := by
  apply disjoint_left.mpr
  intro a ha ka
  obtain ⟨z,⟨hz,c,cc,un⟩,out⟩ := active_avoiding h2 bad hb hc (mem_rowSet.mp ha).1
  have sel := hf _ hz _ cc un
  simp only [mem_insert,mem_singleton] at sel
  rcases sel with rfl|rfl
  · exact out ha
  · exact out ka

theorem Uses.off (use : Uses A B p k) (hj : j ∈ B) (ne : j ≠ k)
    (sep : Disjoint (rowSet A B p) (rowSet A B q)) :
    p*k⁻¹*j ∈ (A*B) \ {p,q} := by
  obtain ⟨hk,a,ha,rfl⟩ := use
  rw [mul_inv_cancel_right]
  apply mem_sdiff.mpr
  refine ⟨mul_mem_mul ha hj,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (e|e)
  · exact ne (mul_left_cancel e)
  · exact disjoint_left.mp sep (mem_rowSet.mpr ⟨ha,k,hk,rfl⟩) (mem_rowSet.mpr ⟨ha,j,hj,e⟩)

theorem ActiveIn.left_move (hf : ActiveIn P C {p,q}) (a : G) :
    ActiveIn (move a 1 P) C {a*p,a*q} := by
  intro t ht c hc u
  obtain ⟨z,hz,rfl⟩ := mem_move.mp ht
  rw [inv_one,mul_one] at u ⊢
  have un : UniqueMul P C z c := by
    intro v d hv hd e
    have av : a*v ∈ move a 1 P := mem_move.mpr ⟨v,hv,by simp⟩
    obtain ⟨e',f⟩ := u av hd (by rw [mul_assoc,e,mul_assoc])
    exact ⟨mul_left_cancel e',f⟩
  have sel := hf _ hz _ hc un
  simpa using sel

/-- Translate p to 1 and q to p⁻¹q. Every specified neighbor comes
from changing just the middle letter, keeping a marked row fixed. -/
theorem two_neighbors (pk : Uses A B p k) (pj : Uses A B p j)
    (qk : Uses A B q k) (qi : Uses A B q i)
    (ki : k ≠ i) (kj : k ≠ j) (ij : i ≠ j)
    (sep : Disjoint (rowSet A B p) (rowSet A B q)) :
    Neighbors (move p⁻¹ 1 (A*B)) (p⁻¹*q) (k⁻¹*j) (k⁻¹*i) := by
  have enter {v : G} (use : Uses A B v k) :
      p⁻¹*v ∈ move p⁻¹ 1 (A*B) := by
    obtain ⟨hk,a,ha,rfl⟩ := use
    exact mem_move.mpr ⟨_,mul_mem_mul ha hk,by simp⟩
  have hit {v w : G} (hv : v ∈ (A*B) \ {p,q}) (e : p⁻¹*v = w) :
      w ∈ move p⁻¹ 1 (A*B) \ {1,p⁻¹*q} := by
    subst w
    obtain ⟨hv,ne⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨mem_move.mpr ⟨v,hv,by simp⟩,?_⟩
    simp only [mem_insert,mem_singleton] at ne ⊢
    rintro (h|h)
    · exact ne (.inl (by simpa using congrArg (p * ·) h))
    · exact ne (.inr (mul_left_cancel h))
  have rev {v : G} (hv : v ∈ (A*B) \ {q,p}) : v ∈ (A*B) \ {p,q} := by
    rwa [pair_comm]
  exact ⟨by simpa using enter pk,enter qk,
    hit (pk.off pj.1 kj.symm sep) (by group),hit (pk.off qi.1 ki.symm sep) (by group),
    hit (pj.off pk.1 kj sep) (by group),hit (pj.off qi.1 ij sep) (by group),
    hit (rev (qk.off pj.1 kj.symm sep.symm)) (by group),
    hit (rev (qk.off qi.1 ki.symm sep.symm)) (by group),
    hit (rev (qi.off pk.1 ki sep.symm)) (by group),
    hit (rev (qi.off pj.1 ij.symm sep.symm)) (by group)⟩

theorem ActiveIn.free (hf : ActiveIn (A*B) C {p,q}) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (pk : Uses A B p k) (pj : Uses A B p j) (qk : Uses A B q k) (qi : Uses A B q i)
    (ki : k ≠ i) (kj : k ≠ j) (ij : i ≠ j) :
    Function.Injective (FreeGroup.lift (conjugates (p⁻¹*q) (k⁻¹*j) (k⁻¹*i))) := by
  have hb : B.Nonempty := ⟨k,pk.1⟩
  have d := two_neighbors pk pj qk qi ki kj ij (hf.disjoint h2 bad hb hc)
  have h := hf.left_move p⁻¹
  have b := move_bad bad p⁻¹ 1 1 1
  have id (U : Finset G) : move 1 1 U = U := by ext z; simp [mem_move]
  rw [id,id] at b
  rw [inv_mul_cancel] at h
  have eq : move p⁻¹ 1 A * B = move p⁻¹ 1 (A*B) := by
    simpa only [id] using move_mul p⁻¹ 1 1 A B
  rw [← eq] at h d
  exact d.free h2 b hb hc h

#print axioms ActiveIn.disjoint
#print axioms Uses.off
#print axioms ActiveIn.left_move
#print axioms two_neighbors
#print axioms ActiveIn.free

/-- When the marked pairs are separated by the middle subgroup, every
repetition is marked, including repetitions at inactive prefixes. -/
theorem Marking.separated (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    {J : Subgroup G} (mid : ∀ b ∈ B, ∀ c ∈ B, b⁻¹*c ∈ J)
    (out : p⁻¹*q ∉ J) (rep : Multiple A B r) : r = p ∨ r = q := by
  by_contra! both
  obtain ⟨a,ap,ar⟩ := d.symm.crosses h2 bad ca cb hc rep both.2
  obtain ⟨b,bq,br⟩ := d.crosses h2 bad ca cb hc rep both.1
  obtain ⟨_,s,hs,e⟩ := mem_rowSet.mp ap
  obtain ⟨_,t,ht,f⟩ := mem_rowSet.mp ar
  obtain ⟨_,v,hv,g⟩ := mem_rowSet.mp br
  obtain ⟨_,w,hw,h⟩ := mem_rowSet.mp bq
  apply out
  have eq : p⁻¹*q = (s⁻¹*t)*(v⁻¹*w) := by
    calc
      p⁻¹*q = (p⁻¹*r)*(r⁻¹*q) := by group
      _ = (s⁻¹*t)*(v⁻¹*w) := congrArg₂ (· * ·) (by rw [← e,← f]; group) (by rw [← g,← h]; group)
  rw [eq]
  exact J.mul_mem (mid s hs t ht) (mid v hv w hw)

theorem Marking.active_separated (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    {J : Subgroup G} (mid : ∀ b ∈ B, ∀ c ∈ B, b⁻¹*c ∈ J)
    (out : p⁻¹*q ∉ J) : ActiveIn (A*B) C {p,q} := by
  intro r hr c h u
  simpa only [mem_insert,mem_singleton] using
    d.separated h2 bad ca cb hc mid out (multiple_left bad hr h u)

theorem mixed_free (hf : ActiveIn (A*B) C {p,q}) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (op : Omitted A B p i) (oq : Omitted A B q j)
    (ij : i ≠ j) (hk : k ∈ B) (ki : k ≠ i) (kj : k ≠ j) :
    Function.Injective (FreeGroup.lift (conjugates (p⁻¹*q) (k⁻¹*j) (k⁻¹*i))) :=
  hf.free h2 bad hc ⟨hk,(op.2 _ hk).mpr ki⟩ ⟨oq.1,(op.2 _ oq.1).mpr ij.symm⟩
    ⟨hk,(oq.2 _ hk).mpr kj⟩ ⟨op.1,(oq.2 _ op.1).mpr ij⟩ ki kj ij

theorem Marking.mixed_separated (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    {J : Subgroup G} (mid : ∀ b ∈ B, ∀ c ∈ B, b⁻¹*c ∈ J)
    (out : p⁻¹*q ∉ J) (op : Omitted A B p i) (oq : Omitted A B q j)
    (ij : i ≠ j) (hk : k ∈ B) (ki : k ≠ i) (kj : k ≠ j) :
    Function.Injective (FreeGroup.lift (conjugates (p⁻¹*q) (k⁻¹*j) (k⁻¹*i))) :=
  mixed_free (d.active_separated h2 bad ca cb hc mid out) h2 bad hc op oq ij hk ki kj

#print axioms Marking.separated
#print axioms Marking.active_separated
#print axioms mixed_free
#print axioms Marking.mixed_separated

end Kourovka.«20.12»
