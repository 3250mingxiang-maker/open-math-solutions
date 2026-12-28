/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import contact_union

/-!
# Kourovka 20.12. Peeling with one exceptional output
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

omit [DecidableEq G] in
theorem private_of_unshared (h : ¬ SharedAt A L V a) :
    ∀ l ∈ L, UniqueMul V A a l := by
  intro l hl b i hb hi e
  have f : b = a := by
    by_contra n
    exact h ⟨l,hl,b,hb,n,i,hi,e.symm⟩
  exact ⟨f,mul_left_cancel (f ▸ e : a*i = a*l)⟩

/-- If there are no private left sides, two distinct right sides must be private. -/
theorem PrivateBlock.alternative (pr : PrivateBlock A L R)
    (sub : R ⊆ A) (hi : i ∈ R) (hj : j ∈ R) (ij : i ≠ j) (ne : V.Nonempty) (a : G) :
    (∃ x ∈ V, ∀ l ∈ L, UniqueMul V A x l) ∨
    (∃ x ∈ V, x ≠ a ∧ ∀ r ∈ R, UniqueMul V A x r) := by
  by_contra! k
  obtain ⟨x,hx,h⟩ := pr V ne
  have f : ∀ y ∈ V, SharedAt A L V y := by
    intro y hy
    by_contra n
    obtain ⟨l,hl,g⟩ := k.1 y hy
    exact g (private_of_unshared n l hl)
  have g := h.resolve_left (f x hx).conflict
  have e : x = a := by
    by_contra n
    obtain ⟨r,hr,d⟩ := k.2 x hx n
    exact d (g r hr)
  apply pr.two_last sub hi hj ij hx f
  intro y hy
  by_cases sy : y = x
  · exact .inl sy
  right
  by_contra n
  obtain ⟨r,hr,d⟩ := k.2 y hy (by rwa [← e])
  exact d (private_of_unshared n r hr)

theorem PrivateBlock.exception_leaf (pr : PrivateBlock A L R)
    (sub : R ⊆ A) (hi : i ∈ R) (hj : j ∈ R) (ij : i ≠ j) (ne : D.Nonempty)
    (left : D ⊆ L*T) (right : ∀ z ∈ D, z = p ∨ z ∈ R*T) :
    ∃ z ∈ D, ∃ t ∈ T, ∀ d ∈ D, ∀ b ∈ A, b*t = d → d = z := by
  obtain h|h := pr.alternative sub hi hj ij ne.inv p⁻¹
  · obtain ⟨x,hx,h⟩ := h
    exact ⟨x⁻¹,by simpa using inv_mem_inv hx,private_leaf hx left h⟩
  obtain ⟨x,hx,n,h⟩ := h
  have hz : x⁻¹ ∈ D := by simpa using inv_mem_inv hx
  have np : x⁻¹ ≠ p := fun e => n (by rw [← e,inv_inv])
  obtain ⟨r,hr,t,ht,e⟩ := mem_mul.mp ((right _ hz).resolve_left np)
  refine ⟨x⁻¹,hz,t,ht,?_⟩
  rintro d hd b hb rfl
  have k : (b*t)⁻¹*b = x*r := by
    rw [show x = (r*t)⁻¹ by rw [e,inv_inv]]
    group
  have g := (h r hr (inv_mem_inv hd) hb k).1
  rw [← g,inv_inv]

omit [DecidableEq G] in
theorem Multiple.other_input (h : Multiple A T z) (t : G) :
    ∃ s ∈ T, s ≠ t := by
  obtain ⟨i,_,a,ha,j,_,b,hb,n,f,g⟩ := h
  by_cases e : a = t
  · exact ⟨b,hb,fun k => n (mul_right_cancel (show i*t = j*t by rw [e] at f;rw [k] at g;exact f.trans g.symm))⟩
  exact ⟨a,ha,e⟩


theorem PrivateBlock.one_more (pr : PrivateBlock A L R)
    (hl : L ⊆ A) (hr : R ⊆ A) (hi : i ∈ R) (hj : j ∈ R) (ij : i ≠ j)
    (ne : T.Nonempty) (left : D ⊆ L*T) (right : ∀ z ∈ D, z = p ∨ z ∈ R*T)
    (mult : ∀ z ∈ D, Multiple A T z) : #D < #T := by
  induction D using Finset.strongInductionOn generalizing T with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with e|h
    · rw [e,card_empty];exact card_pos.mpr ne
    obtain ⟨z,hz,t,ht,f⟩ := pr.exception_leaf hr hi hj ij h left right
    have keep : ∀ d ∈ D.erase z, ∀ b ∈ A, ∀ c ∈ T, b*c = d → c ∈ T.erase t := by
      intro d hd b hb c hc e
      refine mem_erase.mpr ⟨?_,hc⟩
      rintro rfl
      exact (mem_erase.mp hd).1 (f d (mem_erase.mp hd).2 b hb e)
    have other : (T.erase t).Nonempty := by
      obtain ⟨s,hs,n⟩ := (mult z hz).other_input t
      exact ⟨s,mem_erase.mpr ⟨n,hs⟩⟩
    have g : ∀ d ∈ D.erase z, d = p ∨ d ∈ R*T.erase t := by
      intro d hd
      rcases right _ (mem_erase.mp hd).2 with e|m
      · exact .inl e
      obtain ⟨b,hb,c,hc,e⟩ := mem_mul.mp m
      exact .inr (mem_mul.mpr ⟨b,hb,c,keep d hd b (hr hb) c hc e,e⟩)
    have k : ∀ d ∈ D.erase z, Multiple A (T.erase t) d := by
      intro d hd
      obtain ⟨b,hb,c,hc,j,hj,s,hs,n,e,w⟩ := mult d (mem_erase.mp hd).2
      exact ⟨b,hb,c,keep _ hd _ hb _ hc e,j,hj,s,keep _ hd _ hj _ hs w,n,e,w⟩
    have a := ih _ (erase_ssubset hz) other (drop_leaf hl left f) g k
    rw [card_erase_of_mem hz,card_erase_of_mem ht] at a
    omega

theorem CommonOutputs.repeated (d : CommonOutputs L R T D)
    (hl : L ⊆ A) (hr : R ⊆ A) (sep : Disjoint L R) (hz : z ∈ D) : Multiple A T z := by
  obtain ⟨a,ha,c,hc,e⟩ := mem_mul.mp (d.left hz)
  obtain ⟨b,hb,s,hs,g⟩ := mem_mul.mp (d.right hz)
  exact ⟨a,hl ha,c,hc,b,hr hb,s,hs,fun h => disjoint_left.mp sep ha (h.symm ▸ hb),e,g⟩

theorem CommonOutputs.extra (d : CommonOutputs L R T D) (pr : PrivateBlock A L R)
    (eq : A = L ∪ R) (sep : Disjoint L R) (hi : i ∈ R) (hj : j ∈ R) (ij : i ≠ j)
    (mult : Multiple A T p) (mem : p ∈ L*T) (miss : p ∉ D) : #D + 1 < #T := by
  have hl : L ⊆ A := by rw [eq];exact subset_union_left
  have hr : R ⊆ A := by rw [eq];exact subset_union_right
  obtain ⟨_,_,t,ht,_⟩ := mem_mul.mp mem
  rw [← card_insert_of_notMem miss]
  apply pr.one_more (p := p) hl hr hi hj ij ⟨t,ht⟩ (insert_subset_iff.mpr ⟨mem,d.left⟩)
  · intro z hz
    exact (mem_insert.mp hz).imp_right (fun m => d.right m)
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact mult
  exact d.repeated hl hr sep h

#print axioms private_of_unshared
#print axioms PrivateBlock.alternative
#print axioms PrivateBlock.exception_leaf
#print axioms Multiple.other_input
#print axioms PrivateBlock.one_more
#print axioms CommonOutputs.repeated
#print axioms CommonOutputs.extra

end Kourovka.«20.12»
