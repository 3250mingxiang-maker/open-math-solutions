/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import round2

/-!
# Kourovka 20.12. Contacts across cosets

All products have the same order as in HasUniqueNProd. The subgroup need
not be normal and its index need not be finite. A set of representatives
is needed only for the finitely many right cosets meeting the last factor.
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {A B C L V S : Finset G} {H : Subgroup G} {u v d e : G}

/-- A uniquely represented product when the first factor is restricted to
L and the last factor to the right coset H v. -/
def SingleIn (H : Subgroup G) (L B C : Finset G) (v d : G) : Prop :=
  ∃ a ∈ L, ∃ b ∈ B, ∃ c ∈ C, c * v⁻¹ ∈ H ∧ a*b*c = d ∧
    ∀ i ∈ L, ∀ j ∈ B, ∀ k ∈ C, k * v⁻¹ ∈ H → i*j*k = d → i = a ∧ j = b ∧ k = c

/-- An unrestricted number of points in a commuting first piece is allowed. -/
theorem slice_single (h2 : HasUniqueNProd 2 G) (hL : L.Nonempty) (hB : B.Nonempty)
    (hc : ∀ a ∈ L, ∀ b ∈ L, a*b = b*a)
    (hv : v ∈ C) (H : Subgroup G) : ∃ d, SingleIn H L B C v d := by
  classical
  let T := C.filter fun c => c * v⁻¹ ∈ H
  have ht : T.Nonempty := ⟨v, mem_filter.mpr ⟨hv, by simp⟩⟩
  let F : Fin 3 → Finset G := ![L,B,T]
  have hF : ∀ i, (F i).Nonempty := by
    intro i
    fin_cases i
    · exact hL
    · exact hB
    · exact ht
  obtain ⟨d,a,⟨ha,hd⟩,hu⟩ := abelian_coset_front (n := 1) h2 h2 F hF 1 (by
    intro i hi j hj
    simpa only [inv_one, one_mul] using hc i hi j hj)
  obtain ⟨hC,hV⟩ := mem_filter.mp (show a 2 ∈ T from ha 2)
  refine ⟨d, a 0, ha 0, a 1, ha 1, a 2, hC, hV, ?_, ?_⟩
  · simpa [List.ofFn_succ, mul_assoc] using hd
  intro i hi j hj k hk hkv he
  have heq : (![i,j,k] : Fin 3 → G) = a := by
    apply hu
    refine ⟨?_, ?_⟩
    · intro l
      fin_cases l
      · exact hi
      · exact hj
      · exact (show k ∈ T from mem_filter.mpr ⟨hk,hkv⟩)
    · simpa [List.ofFn_succ, mul_assoc] using he
  exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩

/-- In a bad triple all local singletons must be met from the other piece.
Neither commutativity nor the unique product property is used here. -/
theorem contact_exit (bad : ¬ Triple A B C) (hsub : L ⊆ A)
    (hl : ∀ a ∈ L, a ∈ H) (hb : ∀ b ∈ B, b ∈ H)
    (ha : ∀ a ∈ A, a ∈ L ∨ u⁻¹ * a ∈ H) (hu : u ∉ H)
    (hs : SingleIn H L B C v d) :
    d*v⁻¹ ∈ H ∧ ∃ h ∈ H, ∃ c ∈ C, c*v⁻¹ ∉ H ∧ d = u*h*c := by
  obtain ⟨a, hla, b, hbb, c, hcc, hcv, rfl, single⟩ := hs
  have hd : a*b*c*v⁻¹ ∈ H := by
    rw [mul_assoc]
    exact H.mul_mem (H.mul_mem (hl a hla) (hb b hbb)) hcv
  refine ⟨hd, ?_⟩
  by_contra h
  apply bad
  refine ⟨a,hsub hla,b,hbb,c,hcc,?_⟩
  intro i hi j hj k hk he
  rcases ha i hi with hil | hiu
  · apply single i hil j hj k hk _ he
    have t := H.mul_mem (H.inv_mem (H.mul_mem (hl i hil) (hb j hj))) hd
    rw [← he, mul_assoc (i*j), inv_mul_cancel_left] at t
    exact t
  · let t := u⁻¹*i*j
    have ht : t ∈ H := H.mul_mem hiu (hb j hj)
    have hm : a*b*c = u*t*k := by rw [← he]; unfold t; group
    exfalso
    apply h
    refine ⟨t,ht,k,hk,?_,hm⟩
    intro hkv
    apply hu
    have hm' : a*b*c*v⁻¹ = u*(t*(k*v⁻¹)) := by rw [hm]; group
    rw [hm'] at hd
    simpa only [mul_inv_cancel_right] using
      H.mul_mem hd (H.inv_mem (H.mul_mem ht hkv))

/-- Contact with a fixed opposite coset is measured by the conjugate
subgroup. The reverse implication also holds. -/
theorem contact_iff {h k c f : G} (hh : h ∈ H) (hk : k ∈ H)
    (hd : d = u*h*c) (he : e = u*k*f) :
    c*f⁻¹ ∈ H ↔ u⁻¹*(d*e⁻¹)*u ∈ H := by
  rw [hd,he]
  have eq : u⁻¹*(u*h*c*(u*k*f)⁻¹)*u = h*(c*f⁻¹)*k⁻¹ := by group
  rw [eq]
  constructor
  · intro t
    exact H.mul_mem (H.mul_mem hh t) (H.inv_mem hk)
  · intro t
    have h' := H.mul_mem (H.inv_mem hh) (H.mul_mem t hk)
    rwa [inv_mul_cancel_right, inv_mul_cancel_left] at h'

/-- Pairwise separated local singleton products require distinct *other*
cosets, even if V is merely a cover and may contain redundant names. -/
theorem contact_count (bad : ¬ Triple A B C) (hsub : L ⊆ A)
    (hl : ∀ a ∈ L, a ∈ H) (hb : ∀ b ∈ B, b ∈ H)
    (ha : ∀ a ∈ A, a ∈ L ∨ u⁻¹*a ∈ H) (hu : u ∉ H)
    (cover : ∀ c ∈ C, ∃ w ∈ V, c*w⁻¹ ∈ H) (hv : v ∈ V)
    (hs : ∀ z ∈ S, SingleIn H L B C v z)
    (sep : ∀ z ∈ S, ∀ t ∈ S, u⁻¹*(z*t⁻¹)*u ∈ H → z = t) :
    #S + 1 ≤ #V := by
  classical
  have exists_w : ∀ z ∈ S, ∃ w ∈ V.erase v, ∃ h ∈ H, z = u*h*w := by
    intro z hz
    obtain ⟨_, h, hh, c, hc, hcv, he⟩ := contact_exit bad hsub hl hb ha hu (hs z hz)
    obtain ⟨w, hw, hcw⟩ := cover c hc
    refine ⟨w, mem_erase.mpr ⟨?_,hw⟩, h*(c*w⁻¹), H.mul_mem hh hcw, ?_⟩
    · rintro rfl
      exact hcv hcw
    · rw [he]; group
  choose! f hf rest using exists_w
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    obtain ⟨a,hx',ex⟩ := rest x hx
    obtain ⟨b,hy',ey⟩ := rest y hy
    apply sep x hx y hy
    apply (contact_iff hx' hy' ex ey).mp
    simp [he]
  have hcard := card_le_card_of_injOn f (fun x => hf x) hi
  rw [← card_erase_add_one hv]
  exact Nat.add_le_add_right hcard _

/-- H u H, written so that the noncommuting factors are explicit. -/
def bridge (H : Subgroup G) (u : G) : Set G :=
  {t | ∃ h ∈ H, ∃ k ∈ H, t = h*u*k}

/-- Every vertex of a finite directed graph has a successor. If its edge
multipliers lie in D, a bounded nonempty product in D equals 1. -/
theorem positive_walk {D : Set G} (hne : V.Nonempty)
    (step : ∀ x ∈ V, ∃ y ∈ V, x*y⁻¹ ∈ D) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ #V ∧ (1 : G) ∈ D ^ n := by
  classical
  choose! f hf hs using step
  obtain ⟨r,hr⟩ := hne
  let b := fun n : ℕ => f^[n] r
  have next : ∀ i, b (i+1) = f (b i) := fun i => Function.iterate_succ_apply' _ _ _
  have good : ∀ i, b i ∈ V := by
    intro i
    induction i with
    | zero => exact hr
    | succ i ih => rw [next]; exact hf _ ih
  have multi (i n : ℕ) : b i * (b (i+n))⁻¹ ∈ D ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Nat.add_assoc]
      have h : b (i+n) * (b (i+n+1))⁻¹ ∈ D := by rw [next]; exact hs _ (good _)
      convert Set.mul_mem_mul ih h using 1
      group
  have hlt : #V < #(range (#V + 1)) := by simp
  obtain ⟨i, hi, j, hj, hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := b) hlt (fun k _ => good k)
  rw [mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · refine ⟨j-i, by omega, by omega, ?_⟩
    simpa only [Nat.add_sub_of_le h.le, e, mul_inv_cancel] using multi i (j-i)
  · refine ⟨i-j, by omega, by omega, ?_⟩
    simpa only [Nat.add_sub_of_le h.le, e, mul_inv_cancel] using multi j (i-j)

/-- A bound in terms of the number of occupied cosets, for arbitrary
finite sizes and an arbitrary subgroup. -/
theorem bounded_bridge (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hsub : L ⊆ A) (hl : ∀ a ∈ L, a ∈ H) (hb : ∀ b ∈ B, b ∈ H)
    (ha : ∀ a ∈ A, a ∈ L ∨ u⁻¹*a ∈ H) (hu : u ∉ H)
    (hL : L.Nonempty) (hB : B.Nonempty) (hc : ∀ a ∈ L, ∀ b ∈ L, a*b = b*a)
    (cover : ∀ c ∈ C, ∃ w ∈ V, c*w⁻¹ ∈ H) (hv : V ⊆ C) (hne : V.Nonempty) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ #V ∧ (1 : G) ∈ bridge H u ^ n := by
  have step : ∀ x ∈ V, ∃ y ∈ V, x*y⁻¹ ∈ bridge H u := by
    intro x hx
    obtain ⟨z,hz⟩ := slice_single h2 hL hB hc (hv hx) H
    obtain ⟨h1,h,hh,c,hcc,_,he⟩ := contact_exit bad hsub hl hb ha hu hz
    obtain ⟨w,hw,hcw⟩ := cover c hcc
    refine ⟨w,hw, (z*x⁻¹)⁻¹, H.inv_mem h1, h*(c*w⁻¹), H.mul_mem hh hcw, ?_⟩
    rw [he]; group
  obtain ⟨n,hn,hbnd,rel⟩ := positive_walk hne step
  refine ⟨n,?_,hbnd,rel⟩
  by_contra! hsmall
  have : n = 1 := by omega
  rw [this, pow_one] at rel
  obtain ⟨a,hA,b,hB',e⟩ := rel
  apply hu
  have eq : u = a⁻¹*1*b⁻¹ := by rw [e]; group
  exact eq.symm ▸ H.mul_mem (H.mul_mem (H.inv_mem hA) H.one_mem) (H.inv_mem hB')

#print axioms slice_single
#print axioms contact_exit
#print axioms contact_iff
#print axioms contact_count
#print axioms positive_walk
#print axioms bounded_bridge
section Action

variable {Ω : Type*} {a b : Equiv.Perm Ω} {o : Ω} {F T : Finset Ω}

/-- Right multiplication by b⁻¹a when a and b are represented by permutations. -/
def turn (a b : Equiv.Perm Ω) (x : Ω) := a (b.symm x)

/-- Two occupied sites for each of the two shapes in (16). The condition
on movement follows if a and b generate a transitive nontrivial action. -/
structure Sites (a b : Equiv.Perm Ω) (o : Ω) (F T : Finset Ω) : Prop where
  move : a o ≠ o ∨ b o ≠ o
  sizeF : #F = 2
  sizeT : #T = 2
  p : a o ∈ F
  q : a.symm o ∈ F
  r : b o ∈ F
  s : b (a.symm o) ∈ F
  tq : a.symm o ∈ T
  tr : b o ∈ T
  ts : b (a.symm o) ∈ T
  tp : turn a b (a o) ∈ T
  tu : turn a b (a.symm o) ∈ T

def ClosedPair (a b : Equiv.Perm Ω) (F : Finset Ω) : Prop :=
  ∀ i ∈ F, a i ∈ F ∧ b i ∈ F

theorem pair_members {i j : Ω} (hf : #F = 2) (hi : i ∈ F) (hj : j ∈ F)
    (hne : i ≠ j) {z : Ω} (hz : z ∈ F) : z = i ∨ z = j := by
  classical
  have sub : ({i,j} : Finset Ω) ⊆ F := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hi
    · exact (mem_singleton.mp h).symm ▸ hj
  have eq := eq_of_subset_of_card_le sub (by simp [hne,hf])
  simpa only [← eq, mem_insert, mem_singleton] using hz

theorem sites_classification (h : Sites a b o F T) :
    F = T ∧ (ClosedPair a b F ∨
      ((a o = o ∧ o ∈ F ∧ b o ≠ o ∧ b.symm o ≠ b o) ∨
       (o ∉ F ∧ a o = a.symm o ∧ a o = b o ∧ ∃ x ∈ F, turn a b x ∉ F)) ∧
      turn a b (turn a b (a o)) ≠ b.symm (b.symm (a o))) := by
  have same {i j : Ω} (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j)
      (ti : i ∈ T) (tj : j ∈ T) : F = T := by
    apply eq_of_subset_of_card_le _ (by rw [h.sizeT,h.sizeF])
    intro z hz
    rcases pair_members h.sizeF hi hj hne hz with rfl | rfl <;> assumption
  by_cases ho : a o = o
  · have qo : a.symm o = o := a.injective (by rw [a.apply_symm_apply,ho])
    have rn : b o ≠ o := h.move.resolve_left (not_not.mpr ho)
    have of' : o ∈ F := ho ▸ h.p
    have ot : o ∈ T := qo ▸ h.tq
    have ft := same of' h.r rn.symm ot h.tr
    refine ⟨ft,?_⟩
    have ct : turn a b o ∈ T := by simpa only [ho] using h.tp
    have co : turn a b o = b o := by
      apply (pair_members h.sizeT ot h.tr rn.symm ct).resolve_left
      intro ce
      have ee : b.symm o = o := a.injective (ce.trans ho.symm)
      exact rn (by simpa using (congrArg b ee).symm)
    have cr : turn a b (b o) = o := by simp [turn,ho]
    by_cases hr : b.symm o = b o
    · left
      have ar : a (b o) = b o := (congrArg a hr).symm.trans co
      have br : b (b o) = o := by rw [← hr, b.apply_symm_apply]
      intro i hi
      rcases pair_members h.sizeF of' h.r rn.symm hi with rfl | rfl
      · exact ⟨h.p,h.r⟩
      · rw [ar,br]
        exact ⟨h.r,of'⟩
    · right
      refine ⟨Or.inl ⟨ho,of',rn,hr⟩,?_⟩
      rw [ho,co,cr]
      intro he
      exact hr (by simpa using (congrArg b he).symm)
  · have qn : a.symm o ≠ o := fun e =>
      ho (by simpa using (congrArg a e).symm)
    have rs : b o ≠ b (a.symm o) := b.injective.ne qn.symm
    have ft := same h.r h.s rs h.tr h.ts
    refine ⟨ft,?_⟩
    have rsc := fun {z : Ω} (hz : z ∈ F) => pair_members h.sizeF h.r h.s rs hz
    have crt : turn a b (b o) = a o := by simp [turn]
    have cst : turn a b (b (a.symm o)) = o := by simp [turn]
    have pq : a o = a.symm o := by
      by_contra hpq
      have no : o ∉ T := by
        rw [← ft]
        intro hm
        exact (pair_members h.sizeF h.p h.q hpq hm).elim (Ne.symm ho) qn.symm
      rcases rsc h.p with hp | hp
      · rcases rsc h.q with hq | hq
        · exact hpq (hp.trans hq.symm)
        · apply no
          exact (congrArg (turn a b) hq |>.trans cst) ▸ h.tu
      · apply no
        exact (congrArg (turn a b) hp |>.trans cst) ▸ h.tp
    have apo : a (a o) = o := by rw [pq,a.apply_symm_apply]
    have hpF : turn a b (a o) ∈ F := ft.symm ▸ h.tp
    have closed (oo : o ∈ F) : ClosedPair a b F := by
      intro i hi
      rcases pair_members h.sizeF oo h.p (Ne.symm ho) hi with rfl | rfl
      · exact ⟨h.p,h.r⟩
      · rw [apo,pq]
        exact ⟨oo,h.s⟩
    by_cases oo : o ∈ F
    · exact Or.inl (closed oo)
    right
    have pr : a o = b o := by
      apply (rsc h.p).resolve_right
      intro ps
      rw [ps, cst] at hpF
      exact oo hpF
    refine ⟨Or.inr ⟨oo,pq,pr,_,h.s, by rwa [cst]⟩,?_⟩
    have cp : turn a b (a o) = a o := by rw [pr,crt,pr]
    rw [cp,cp,pr]
    simp only [Equiv.symm_apply_apply]
    intro hh
    have br : b (b o) = o := by rw [hh, b.apply_symm_apply]
    apply oo
    have hh' : b (a.symm o) = o := by rw [← pq,pr,br]
    exact hh' ▸ h.s

theorem square_sites_closed (h : Sites a b o F T)
    (hex : ∀ i, turn a b (turn a b i) = b.symm (b.symm i)) :
    ClosedPair a b F :=
  (sites_classification h).2.resolve_right (fun hn => hn.2 (hex _))

/-- In the ordinary case both rows are required, with the second pair
translated on the right by b⁻¹a. No bound on the ambient orbit is used. -/
theorem both_sites_closed {o' : Ω} {T' : Finset Ω}
    (h : Sites a b o F T) (h' : Sites b a o' F T')
    (move : ∀ i ∈ T', turn a b i ∈ T) :
    ClosedPair a b F := by
  obtain ⟨ft,hc⟩ := sites_classification h
  obtain ⟨ft',hc'⟩ := sites_classification h'
  have stable : ∀ i ∈ F, turn a b i ∈ F := by
    intro i hi
    rw [ft]
    exact move i (ft' ▸ hi)
  have back : ∀ i ∈ F, turn b a i ∈ F := by
    classical
    let f := turn a b
    have hf : Function.Injective f := a.injective.comp b.symm.injective
    have eq : F.image f = F := eq_of_subset_of_card_le
      (by intro i hi; obtain ⟨x,hx,rfl⟩ := mem_image.mp hi; exact stable x hx)
      (by rw [card_image_of_injective _ hf])
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (eq.symm ▸ hi : i ∈ F.image f)
    simpa [f,turn]
  rcases hc with ok | nope
  · exact ok
  rcases hc' with ok | nope'
  · exact fun i hi => (ok i hi).symm
  obtain ⟨_,of',ne,_⟩ := nope.1.resolve_right (by
    rintro ⟨_,_,_,i,hi,out⟩
    exact out (stable i hi))
  obtain ⟨fix,of2,_⟩ := nope'.1.resolve_right (by
    rintro ⟨_,_,_,i,hi,out⟩
    exact out (back i hi))
  rcases pair_members h.sizeF of' h.r ne.symm of2 with e | e
  · exact (ne (by rwa [← e])).elim
  · exact (ne (e.symm.trans (b.injective (fix.trans e)))).elim


/-- Mixed shape 72. In the ordinary case it suffices to use four of
the five singleton sites in the extra column. The square exception
requires the equation only at the marked point. -/
theorem mixed_sites_closed (h : Sites a b o F T)
    (extra : a (a o) = b (b o) ∨ ∃ R : Finset Ω, #R = 2 ∧
      a o ∈ R ∧ b o ∈ R ∧ b (a.symm o) ∈ R ∧ b.symm (a o) ∈ R) :
    ClosedPair a b F := by
  refine (sites_classification h).2.resolve_right ?_
  rintro ⟨(⟨ho,_,hn,hb⟩|⟨ho,hp,hr,_⟩),_⟩
  · rcases extra with square | ⟨R,hR,p,r,_,t⟩
    · apply hb
      apply b.injective
      rw [b.apply_symm_apply,← square,ho,ho]
    · rw [ho] at p t
      apply hb
      apply (pair_members hR p r hn.symm t).resolve_left
      intro e
      exact hn (by simpa using (congrArg b e).symm)
  · have ne : b o ≠ b (a.symm o) := by
      apply b.injective.ne
      intro e
      exact ho (e.symm ▸ h.q)
    rcases extra with square | ⟨R,hR,_,r,s,t⟩
    · apply ho
      have e : b (a.symm o) = o := by
        rw [← hp,hr,← square,hp,a.apply_symm_apply]
      exact e ▸ h.s
    · rw [hr,b.symm_apply_apply] at t
      apply ho
      rcases pair_members hR r s ne t with e | e
      · exact e.symm ▸ h.r
      · exact e.symm ▸ h.s

/-- A closed, nonempty finite subset in a transitive permutation action
is the whole space. Transitivity is expressed by the absence of proper
nonempty invariant subsets. No finiteness of the action is assumed. -/
theorem ClosedPair.full (h : ClosedPair a b F) (ne : F.Nonempty)
    (trans : ∀ Z : Set Ω, Z.Nonempty →
      (∀ x, a x ∈ Z ↔ x ∈ Z) → (∀ x, b x ∈ Z ↔ x ∈ Z) → Z = Set.univ) :
    ∀ x : Ω, x ∈ F := by
  classical
  have invariant (g : Equiv.Perm Ω) (hg : ∀ x ∈ F, g x ∈ F) :
      ∀ x, g x ∈ F ↔ x ∈ F := by
    have eq : F.image g = F := eq_of_subset_of_card_le
      (by intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact hg x hx)
      (by rw [card_image_of_injective _ g.injective])
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,e⟩ := mem_image.mp (eq.symm ▸ hx : g x ∈ F.image g)
      exact g.injective e ▸ hy
    exact hg x
  have eq := trans F (by exact ne)
    (invariant a (fun i hi => (h i hi).1)) (invariant b (fun i hi => (h i hi).2))
  intro x
  exact (show x ∈ (F : Set Ω) by rw [eq]; trivial)


#print axioms pair_members
#print axioms sites_classification
#print axioms square_sites_closed
#print axioms both_sites_closed
#print axioms mixed_sites_closed
#print axioms ClosedPair.full

end Action

section Incidence

variable [DecidableEq G]

/-- All the unique pairs at the grouped cut. Their products are distinct. -/
noncomputable def grouped (A B C : Finset G) : Finset (G × G) := by
  classical
  exact ((A*B) ×ˢ C).filter fun t => UniqueMul (A*B) C t.1 t.2

theorem mem_grouped {p c : G} :
    (p,c) ∈ grouped A B C ↔ p ∈ A*B ∧ c ∈ C ∧ UniqueMul (A*B) C p c := by
  classical
  simp [grouped, and_assoc]

/-- Two lifts of a single active label give both neighbors in a single
nontrivial right direction, including when the group is noncommutative. -/
theorem active_neighbors {p c : G} (h : Multiple A B p) (hc : c ∈ C) :
    ∃ t : G, t ≠ 1 ∧ p*c*t ∈ A*B*C ∧ p*c*t⁻¹ ∈ A*B*C := by
  obtain ⟨a,ha,b,hb,i,hi,j,hj,ne,e,f⟩ := h
  let t := c⁻¹*b⁻¹*j*c
  have pr : p*c*t = a*j*c := by rw [← e]; unfold t; group
  have pl : p*c*t⁻¹ = i*b*c := by rw [← f]; unfold t; group
  refine ⟨t,?_,pr.symm ▸ mul_mem_mul (mul_mem_mul ha hj) hc,
    pl.symm ▸ mul_mem_mul (mul_mem_mul hi hb) hc⟩
  intro he
  rw [he,mul_one,← f] at pr
  exact ne (mul_right_cancel (mul_right_cancel pr.symm))

def avoids (B : Finset G) (z : G) (t : G × G) : Prop :=
  ∀ b ∈ B, z*b ≠ t.1

/-- The right gap excludes an entire grouped output, in addition to
all the outputs using the specified row. -/
theorem two_avoiding (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) {z : G} (hz : z ∈ A) :
    ∃ x ∈ grouped A B C, ∃ y ∈ grouped A B C, x ≠ y ∧ avoids B z x ∧ avoids B z y := by
  obtain ⟨p,hp,c,hc',hu,ho⟩ := avoid_row h2 bad hb hc hz
  obtain ⟨t,ht,hr,hl⟩ := active_neighbors (multiple_left bad hp hc' hu) hc'
  obtain ⟨q,hq,d,hd,hv,he,miss⟩ := avoid_row_right h2 bad hb hc hz ht
  refine ⟨(p,c),mem_grouped.mpr ⟨hp,hc',hu⟩,(q,d),mem_grouped.mpr ⟨hq,hd,hv⟩,?_,ho,he⟩
  rintro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact miss.elim (· hr) (· hl)

/-- A double count valid for every size of every factor. -/
theorem grouped_bound (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) :
    #A * 2 ≤ #(grouped A B C) * (#A - 2) := by
  classical
  apply Finset.card_mul_le_card_mul (avoids B)
  · intro z hz
    obtain ⟨i,hi,j,hj,hne,fi,fj⟩ := two_avoiding h2 bad hb hc hz
    have sub : {i,j} ⊆ (grouped A B C).bipartiteAbove (avoids B) z := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_bipartiteAbove]
      exact ⟨⟨hi,fi⟩,hj,fj⟩
    simpa [hne] using card_le_card sub
  · rintro ⟨p,c⟩ hx
    obtain ⟨hp,hc',hu⟩ := mem_grouped.mp hx
    obtain ⟨a,ha,b,hb',i,hi,j,hj,ne,e,f⟩ := multiple_left bad hp hc' hu
    have sub : A.bipartiteBelow (avoids B) (p,c) ⊆ A \ {a,i} := by
      intro z hz
      obtain ⟨hza,hzout⟩ := (mem_bipartiteBelow (avoids B)).mp hz
      refine mem_sdiff.mpr ⟨hza,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact hzout _ hb' e
      · exact hzout _ hj f
    have incl : {a,i} ⊆ A := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hi⟩
    simpa [card_sdiff_of_subset incl,ne] using card_le_card sub

#print axioms mem_grouped
#print axioms active_neighbors
#print axioms two_avoiding
#print axioms grouped_bound

end Incidence

-- Complete the dependency audit for the auxiliary lemmas from earlier rounds.
#print axioms down_one
#print axioms split_prod
#print axioms pre_next
#print axioms split_collision
#print axioms splice_prod
#print axioms splice_valid
#print axioms mem_values
#print axioms mem_slots
#print axioms slots_mono
#print axioms private_slot
#print axioms many_private_slots
#print axioms slots_card
#print axioms slots_card_le
#print axioms mem_reach
#print axioms reach_down
#print axioms reach_child
#print axioms comm_pow_mem
#print axioms expand_prod
#print axioms expand_inj
#print axioms commuting_front_pair
#print axioms shift_exit
#print axioms Multiple.other
#print axioms left_gap
#print axioms multiple_left
#print axioms drop_multiplier
#print axioms keep_one
#print axioms bad_right_pad
#print axioms other_two
#print axioms two_columns


section Saturation

/-- The union of the right H-cosets represented by V. -/
def covered (H : Subgroup G) (V : Finset G) (g : G) : Prop :=
  ∃ v ∈ V, g*v⁻¹ ∈ H

/-- A finite nonempty set of represented cosets closed under all forward
steps already contains an orbit of the subgroup. The double coset is not
assumed symmetric. -/
theorem closed_cover (h1 : (1 : G) ∈ V)
    (step : ∀ g, covered H V g → covered H V (u⁻¹*g)) :
    ∀ g ∈ Subgroup.closure ((H : Set G) ∪ {u}), covered H V g := by
  have start (v : G) (hv : v ∈ V) : covered H V v := ⟨v,hv,by simp⟩
  have stay : ∀ h ∈ H, ∀ g, covered H V g → covered H V (h*g) := by
    rintro h hh g ⟨w,hw,hg⟩
    exact ⟨w,hw,by rw [mul_assoc]; exact H.mul_mem hh hg⟩
  have back : ∀ n : ℕ, ∀ t ∈ bridge H u ^ n, ∀ g, covered H V g → covered H V (t⁻¹*g) := by
    intro n
    induction n with
    | zero =>
      intro t ht g hg
      have he : t = 1 := by simpa using ht
      simpa [he] using hg
    | succ n ih =>
      rw [pow_succ]
      rintro t ⟨s,hs,_,⟨a,ha,b,hb,rfl⟩,rfl⟩ g hg
      have h := stay _ (H.inv_mem hb) _ (step _ (stay _ (H.inv_mem ha) _ (ih s hs g hg)))
      simpa only [mul_inv_rev, mul_assoc] using h
  have walk : ∀ v ∈ V, ∃ w ∈ V, v*w⁻¹ ∈ bridge H u := by
    intro v hv
    obtain ⟨w,hw,he⟩ := step _ (start _ hv)
    refine ⟨w,hw,1,H.one_mem,_,he,?_⟩
    group
  obtain ⟨n,hn,_,e⟩ := positive_walk ⟨_,h1⟩ walk
  have forward : ∀ g, covered H V g → covered H V (u*g) := by
    intro g hg
    obtain _|n := n
    · omega
    rw [pow_succ'] at e
    obtain ⟨_,⟨a,ha,b,hb,rfl⟩,t,ht,eq⟩ := e
    have eu : u = a⁻¹*t⁻¹*b⁻¹ := by
      have hu : a*u*b = t⁻¹ := eq_inv_of_mul_eq_one_left eq
      rw [← hu]
      group
    have hg' := stay _ (H.inv_mem ha) _ (back n t ht _ (stay _ (H.inv_mem hb) _ hg))
    simpa only [eu, mul_assoc] using hg'
  intro g hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact start _ h1
  | mul_left x hx y _ hy =>
    rcases hx with hx | hx
    · exact stay _ hx _ hy
    · rw [Set.mem_singleton_iff.mp hx]; exact forward _ hy
  | inv_mul_cancel x hx y _ hy =>
    rcases hx with hx | hx
    · exact stay _ (H.inv_mem hx) _ hy
    · rw [Set.mem_singleton_iff.mp hx]; exact step _ hy

/-- If every stabilizer coset at each vertex is represented by a local
singleton, then the subgroup generated by H and u is covered by V.
This is a finite-index criterion for any number of columns. -/
theorem saturated_cover (bad : ¬ Triple A B C) (hsub : L ⊆ A)
    (hl : ∀ a ∈ L, a ∈ H) (hb : ∀ b ∈ B, b ∈ H)
    (ha : ∀ a ∈ A, a ∈ L ∨ u⁻¹*a ∈ H) (hu : u ∉ H)
    (cover : ∀ c ∈ C, covered H V c) (h1 : (1 : G) ∈ V)
    (full : ∀ v ∈ V, ∀ g, g*v⁻¹ ∈ H →
      ∃ z, SingleIn H L B C v z ∧ u⁻¹*(g*z⁻¹)*u ∈ H) :
    ∀ g ∈ Subgroup.closure ((H : Set G) ∪ {u}), covered H V g := by
  apply closed_cover h1
  rintro g ⟨v,hv,hg⟩
  obtain ⟨z,hz,he⟩ := full v hv g hg
  obtain ⟨_,h,hh,c,hc,_,e⟩ := contact_exit bad hsub hl hb ha hu hz
  obtain ⟨w,hw,hw'⟩ := cover c hc
  refine ⟨w,hw,?_⟩
  have h' := H.mul_mem (H.mul_mem he hh) hw'
  rw [e] at h'
  convert h' using 1
  group

#print axioms closed_cover
#print axioms saturated_cover

end Saturation

end Kourovka.«20.12»
