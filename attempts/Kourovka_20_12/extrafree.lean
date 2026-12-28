/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import free_pairing
public import positive_paths

@[expose] public section

/-!
## Labeling edges with individual private endpoints
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D ι α : Type*} [Group G] [DecidableEq G] [Group D]
variable {P Q : α → G} {E : Finset α} {t : α → D} {f : G → D}
variable {l r : ι → G}

def LeafAt (P Q : α → G) (E : Finset α) : Prop :=
  ∃ e ∈ E, (∀ a ∈ E, P a = P e → a = e) ∧ ∀ a ∈ E, Q a ≠ P e

def EdgeLabels (P Q : α → G) (E : Finset α) (t : α → D) (f : G → D) : Prop :=
  ∀ a ∈ E, f (Q a) = f (P a) * t a

omit [Group G] [DecidableEq G] in
theorem EdgeLabels.swap (h : EdgeLabels P Q E t f) : EdgeLabels Q P E t⁻¹ f := by
  intro a ha
  rw [h a ha,Pi.inv_apply,mul_inv_cancel_right]

omit [Group G] in
theorem LeafAt.extend (h : LeafAt P Q E)
    (prev : ∀ F : Finset α, F ⊂ E → ∃ g, EdgeLabels P Q F t g) :
    ∃ g, EdgeLabels P Q E t g := by
  classical
  obtain ⟨e,he,one,out⟩ := h
  obtain ⟨f,hf⟩ := prev _ (erase_ssubset he)
  let g (a : G) := if a = P e then f (Q e)*(t e)⁻¹ else f a
  refine ⟨g,?_⟩
  intro a ha
  rw [show g (Q a) = f (Q a) from ite_eq_right (out a ha)]
  by_cases ae : a = e
  · subst a; simp [g]
  have n : P a ≠ P e := fun k => ae (one a ha k)
  rw [show g (P a) = f (P a) from ite_eq_right n,hf a (mem_erase.mpr ⟨ae,ha⟩)]

omit [Group G] in
theorem edge_labeling
    (leaf : ∀ F : Finset α, F.Nonempty → LeafAt P Q F ∨ LeafAt Q P F)
    (E : Finset α) (t : α → D) : ∃ g, EdgeLabels P Q E t g := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with e|ne
    · exact ⟨fun _ => 1,by simp [e,EdgeLabels]⟩
    rcases leaf E ne with left|right
    · exact left.extend ih
    have prev : ∀ F : Finset α, F ⊂ E → ∃ g, EdgeLabels Q P F t⁻¹ g := by
      intro F sub
      obtain ⟨f,hf⟩ := ih F sub
      exact ⟨f,hf.swap⟩
    obtain ⟨g,hg⟩ := right.extend prev
    exact ⟨g,by simpa only [inv_inv] using hg.swap⟩

def pointOf (l : ι → G) (e : G × ι) := e.1*l e.2

theorem free_of_leaves [Finite ι]
    (leaf : ∀ E : Finset (G × ι), E.Nonempty →
      LeafAt (pointOf l) (pointOf r) E ∨ LeafAt (pointOf r) (pointOf l) E) :
    Function.Injective (FreeGroup.lift (ratios l r)) := by
  classical
  let := Fintype.ofFinite ι
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  obtain ⟨X,test⟩ := label_word l r w 1
  obtain ⟨f,h⟩ := edge_labeling leaf (X ×ˢ Finset.univ) (fun e => FreeGroup.of e.2)
  have eq := test f (fun x hx i => h (x,i) (mem_product.mpr ⟨hx,mem_univ _⟩))
  rw [hw,mul_one] at eq
  exact mul_left_cancel (eq.symm.trans (mul_one _).symm)

#print axioms EdgeLabels.swap
#print axioms LeafAt.extend
#print axioms edge_labeling

#print axioms free_of_leaves

end Kourovka.«20.12»

/-!
## Independent words between matched pairs of rows
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D ι α : Type*} [Group G] [DecidableEq G] [Group D]
variable {P Q : α → G} {E : Finset α} {t : α → D} {f : G → D}
variable {l r : ι → G}
variable {A L R : Finset G} {x u y v w : G}

theorem path_leaf {V : α → Finset G} {p q s b : α → G}
    (pr : ∀ i ∈ L, UniqueMul (E.biUnion V) A x i)
    (hx : x ∈ E.biUnion V)
    (paths : ∀ e, OpenPath A L R (V e) (p e) (q e))
    (sl : ∀ e, s e ∈ L) (br : ∀ e, b e ∈ R)
    (inj : ∀ a c, p a = p c → s a = s c → a = c)
    (lsub : L ⊆ A) (rsub : R ⊆ A) (sep : Disjoint L R)
    (pe : ∀ a, P a = p a*s a) (qe : ∀ a, Q a = q a*b a) :
    LeafAt P Q E := by
  obtain ⟨e,he,k⟩ := mem_biUnion.mp hx
  have sub (a : α) (ha : a ∈ E) : V a ⊆ E.biUnion V :=
    fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩
  have start : x = p e := ((paths e).2.2.1 x k).resolve_right fun c =>
    (c.extend (sub e he)).conflict pr
  subst x
  refine ⟨e,he,?_,?_⟩
  · intro a ha eq
    rw [pe,pe] at eq
    obtain ⟨u,v⟩ := pr _ (sl e) (sub a ha (paths a).1) (lsub (sl a)) eq
    exact inj a e u v
  intro a ha eq
  rw [qe,pe] at eq
  have v := (pr _ (sl e) (sub a ha (paths a).2.1) (rsub (br a)) eq).2
  exact disjoint_left.mp sep (sl e) (by rw [← v]; exact br a)

/-- Every matched pair can use its own positive word. No relation
between their lengths or their intermediate choices is assumed. -/
theorem PrivateBlock.independent (pr : PrivateBlock A L R)
    (lsub : L ⊆ A) (rsub : R ⊆ A) (sep : Disjoint L R)
    (cl : ∀ i, l i ∈ L) (cr : ∀ i, r i ∈ R)
    (il : Function.Injective l) (ir : Function.Injective r)
    {h : ι → G} (pos : ∀ i, ∃ n : ℕ, h i ∈ (R*L⁻¹)^n) :
    Function.Injective (FreeGroup.lift (fun i => (l i)⁻¹*h i*r i)) := by
  classical
  let b (i : ι) := h i*r i
  have eq : (fun i => (l i)⁻¹*h i*r i) = ratios l b := by
    funext i
    exact mul_assoc _ _ _
  rw [eq]
  have : Finite ι := Finite.of_injective (fun i => (⟨l i,cl i⟩ : ↥L))
    (fun _ _ e => il (congrArg Subtype.val e))
  apply free_of_leaves
  intro E he
  let p (e : G × ι) := e.1
  let q (e : G × ι) := e.1*h e.2
  have paths (e : G × ι) : ∃ V, OpenPath A L R V (p e) (q e) := by
    obtain ⟨n,hn⟩ := pos e.2
    exact exists_open_path lsub rsub sep hn _
  choose V path using paths
  obtain ⟨a,ha⟩ := he
  have ne : (E.biUnion V).Nonempty := ⟨_,mem_biUnion.mpr ⟨a,ha,(path a).1⟩⟩
  obtain ⟨x,hx,k⟩ := pr _ ne
  have pe (e : G × ι) : pointOf l e = p e*l e.2 := rfl
  have qe (e : G × ι) : pointOf b e = q e*r e.2 := (mul_assoc _ _ _).symm
  have lp (c d : G × ι) (u : p c = p d) (v : l c.2 = l d.2) : c = d :=
    Prod.ext u (il v)
  have rq (c d : G × ι) (u : q c = q d) (v : r c.2 = r d.2) : c = d := by
    refine Prod.ext ?_ (ir v)
    unfold q at u
    rw [ir v] at u
    exact mul_right_cancel u
  rcases k with k|k
  · exact .inl (path_leaf k hx path (fun e => cl e.2) (fun e => cr e.2) lp
      lsub rsub sep pe qe)
  exact .inr (path_leaf k hx (fun e => (path e).swap) (fun e => cr e.2)
    (fun e => cl e.2) rq rsub lsub sep.symm qe pe)

#print axioms path_leaf
#print axioms PrivateBlock.independent

end Kourovka.«20.12»

/-!
## Free pairs for all independent choices of positive words in grid 85
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

def mixedSteps (x y u : G) : Finset G := {u,u*y⁻¹} * ({1,x⁻¹} : Finset G)⁻¹

theorem mixedSteps_form (x y u : G) :
    mixedSteps x y u = {u,u*x,u*y⁻¹,u*y⁻¹*x} := by
  ext t
  simp only [mixedSteps,mem_mul,mem_inv,mem_insert,mem_singleton]
  constructor
  · rintro ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> simp
  rintro (h|h|h|h) <;> subst t
  · exact ⟨u,.inl rfl,1,⟨1,.inl rfl,by simp⟩,mul_one u⟩
  · exact ⟨u,.inl rfl,x,⟨x⁻¹,.inr rfl,by simp⟩,rfl⟩
  · exact ⟨u*y⁻¹,.inr rfl,1,⟨1,.inl rfl,by simp⟩,mul_one _⟩
  exact ⟨u*y⁻¹,.inr rfl,x,⟨x⁻¹,.inr rfl,by simp⟩,rfl⟩

theorem MixedRows.word_pairs (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    {h : Bool → G} (pos : ∀ i, ∃ n : ℕ, h i ∈ mixedSteps x y u ^ n) (s : Bool) :
    Function.Injective (FreeGroup.lift (fun i => pairedRatios (h i*u) x y s i)) := by
  let f (i : Bool) := (i != s)
  have inj : Function.Injective f := by
    intro i j
    cases s <;> cases i <;> cases j <;> simp [f]
  have eq : (fun i => pairedRatios (h i*u) x y s i) =
      (fun i => (endRows 1 x i)⁻¹*h i*endRows u y (f i)) := by
    funext i
    cases i <;> cases s <;> simp [pairedRatios,endRows,f,mul_assoc]
  rw [eq]
  obtain ⟨nx,ny,_⟩ := three_distinct d.size rfl
  rw [MixedRows.parts] at pr
  apply pr.independent (l := endRows 1 x) (r := endRows u y ∘ f)
    subset_union_left subset_union_right d.disjoint _ _
    (endRows_inj nx.symm _) ((endRows_inj ny.symm _).comp inj) pos
  · intro i;cases i <;> simp [endRows]
  intro i
  simp only [Function.comp_apply,endRows]
  split <;> simp

theorem word_pairs_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    {h : Bool → G} (pos : ∀ i, ∃ n : ℕ, h i ∈ mixedSteps x y u ^ n) (s : Bool) :
    Function.Injective (FreeGroup.lift (fun i => pairedRatios (h i*u) x y s i)) := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  exact d.word_pairs (d.five_private g.left g.cols.le (paired_85 _ _ _ _)) pos s

#print axioms mixedSteps_form
#print axioms MixedRows.word_pairs
#print axioms word_pairs_85

end Kourovka.«20.12»

/-!
## Independent exponents at a third mixed prefix
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

/-- Select the two displayed elements as a pair of generators. -/
def freeTwo (p q : G) := Function.Injective (FreeGroup.lift (fun i : Bool => if i then q else p))

omit [DecidableEq G] in
theorem freeTwo.of_pair {f : Bool → G}
    (inj : Function.Injective (FreeGroup.lift f)) (l : f false = p) (r : f true = q) :
    freeTwo p q := by
  have e : (fun i : Bool => if i then q else p) = f := by
    funext i; cases i <;> simp [l,r]
  rwa [freeTwo,e]

theorem mixed_powers_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (m n : ℕ) :
    freeTwo (u^(m+1)) (x*u^(n+1)*y⁻¹) ∧ freeTwo (u^(m+1)*y⁻¹) (x*u^(n+1)) := by
  let h (i : Bool) := u ^ (if i then n else m)
  have pos : ∀ i, ∃ k : ℕ, h i ∈ mixedSteps x y u ^ k :=
    fun i => ⟨_,pow_mem_pow (show u ∈ mixedSteps x y u by rw [mixedSteps_form];simp)⟩
  constructor
  · apply freeTwo.of_pair (word_pairs_85 h2 g pos false) <;> simp [h,pairedRatios,pow_succ,mul_assoc]
  apply freeTwo.of_pair (word_pairs_85 h2 g pos true) <;> simp [h,pairedRatios,pow_succ,mul_assoc]

theorem square_powers_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (e : a = x⁻¹*y) (sq : u = a^2) (m n : ℕ) :
    freeTwo (a^(m+2)) (x*a^(n+1)*x⁻¹) ∧ freeTwo (a^(m+1)*x⁻¹) (x*a^(n+2)) := by
  have eq : u*y⁻¹ = a*x⁻¹ := by rw [sq,pow_two,e];group
  have mem : a ∈ mixedSteps x y u := by rw [mixedSteps_form,eq,inv_mul_cancel_right];simp
  let h (i : Bool) := a ^ (if i then n else m)
  have pos : ∀ i, ∃ k : ℕ, h i ∈ mixedSteps x y u ^ k := fun i => ⟨_,pow_mem_pow mem⟩
  have old (s : Bool) := word_pairs_85 h2 g pos s
  have side (i : ℕ) : a^i*u*y⁻¹ = a^(i+1)*x⁻¹ := by rw [mul_assoc,eq,pow_succ,mul_assoc]
  have other (i : ℕ) : a^i*u = a^(i+2) := by rw [sq,pow_add]
  constructor
  · apply freeTwo.of_pair (old false)
    · simp [h,pairedRatios,other]
    change x*(a^n*u*y⁻¹) = _
    rw [side,mul_assoc]
  apply freeTwo.of_pair (old true)
  · change 1*(a^m*u*y⁻¹) = _
    rw [side,one_mul]
  simp [h,pairedRatios,other]

#print axioms freeTwo.of_pair
#print axioms mixed_powers_85
#print axioms square_powers_85

end Kourovka.«20.12»
