/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import support_quotient

@[expose] public section

/-!
## Testing binary unique products in a quotient from upstairs
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n : ℕ}
variable {N M : Subgroup G} {C : Set (Subgroup G)} {A B S : Finset G} {a b : G}

def UniqueMod (N : Subgroup G) : Prop :=
  ∀ A B : Finset G, A.Nonempty → B.Nonempty →
    ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, (x*y)⁻¹*(a*b) ∈ N →
      x⁻¹*a ∈ N ∧ y⁻¹*b ∈ N

theorem in_kernel_pair (f : G →* D) : a⁻¹*b ∈ f.ker ↔ f a = f b := by
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]

theorem uniqueMod_ker (f : G →* D) (h : HasUniqueNProd 2 D) : UniqueMod f.ker := by
  classical
  intro A B ha hb
  obtain ⟨u,hu,v,hv,one⟩ := (two_iff.mp h).uniqueMul_of_nonempty (ha.image f) (hb.image f)
  obtain ⟨a,ma,rfl⟩ := mem_image.mp hu
  obtain ⟨b,mb,rfl⟩ := mem_image.mp hv
  refine ⟨a,ma,b,mb,?_⟩
  intro x hx y hy eq
  rw [in_kernel_pair,map_mul,map_mul] at eq
  rw [in_kernel_pair,in_kernel_pair]
  exact one (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) eq

theorem uniqueMod_bot (h : HasUniqueNProd 2 G) : UniqueMod (⊥ : Subgroup G) := by
  simpa using uniqueMod_ker (MonoidHom.id G) h

theorem UniqueMod.quotient [N.Normal] (h : UniqueMod N) : HasUniqueNProd 2 (G ⧸ N) := by
  classical
  choose s sec using (QuotientGroup.mk_surjective (s := N))
  apply two_iff.mpr
  constructor
  intro A B ha hb
  obtain ⟨u,hu,v,hv,r⟩ := h _ _ (ha.image s) (hb.image s)
  obtain ⟨a,ma,rfl⟩ := mem_image.mp hu
  obtain ⟨b,mb,rfl⟩ := mem_image.mp hv
  refine ⟨a,ma,b,mb,?_⟩
  intro x y hx hy eq
  have t : (s x*s y)⁻¹*(s a*s b) ∈ N := by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,sec,sec,sec,sec,eq]
  obtain ⟨p,q⟩ := r _ (mem_image_of_mem s hx) _ (mem_image_of_mem s hy) t
  exact ⟨by simpa only [sec] using (QuotientGroup.eq.mpr p : (↑(s x) : G ⧸ N) = ↑(s a)),
    by simpa only [sec] using (QuotientGroup.eq.mpr q : (↑(s y) : G ⧸ N) = ↑(s b))⟩

theorem uniqueMod_iff [N.Normal] : UniqueMod N ↔ HasUniqueNProd 2 (G ⧸ N) := by
  refine ⟨fun h => h.quotient,fun h => ?_⟩
  simpa only [QuotientGroup.ker_mk'] using uniqueMod_ker (QuotientGroup.mk' N) h

#print axioms in_kernel_pair
#print axioms uniqueMod_ker
#print axioms uniqueMod_bot
#print axioms UniqueMod.quotient
#print axioms uniqueMod_iff

end Kourovka.«20.12»

/-!
## Directed limits and maximal proper kernels
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n : ℕ}
variable {N M : Subgroup G} {C : Set (Subgroup G)} {A B S : Finset G} {a b : G}

theorem capture_relations (ne : C.Nonempty) (dir : DirectedOn (· ≤ ·) C) (S : Finset G) :
    ∃ N ∈ C, ∀ s ∈ S, s ∈ sSup C → s ∈ N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨N,hN⟩ := ne
    exact ⟨N,hN,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨N,hN,r⟩ := ih
    by_cases hx : x ∈ sSup C
    · obtain ⟨M,hM,g⟩ := (Subgroup.mem_sSup_of_directedOn ne dir).mp hx
      obtain ⟨K,hK,u,v⟩ := dir N hN M hM
      refine ⟨K,hK,?_⟩
      intro s hs e
      rcases mem_insert.mp hs with rfl|h
      · exact v g
      exact u (r s h e)
    refine ⟨N,hN,?_⟩
    intro s hs e
    rcases mem_insert.mp hs with rfl|h
    · exact False.elim (hx e)
    exact r s h e

theorem uniqueMod_sSup (ne : C.Nonempty) (dir : DirectedOn (· ≤ ·) C)
    (all : ∀ N ∈ C, UniqueMod N) : UniqueMod (sSup C) := by
  classical
  intro A B ha hb
  obtain ⟨N,hN,r⟩ := capture_relations ne dir ((A*B)⁻¹*(A*B))
  obtain ⟨a,ma,b,mb,u⟩ := all N hN A B ha hb
  refine ⟨a,ma,b,mb,?_⟩
  intro x hx y hy e
  have hit := mul_mem_mul (inv_mem_inv (mul_mem_mul hx hy)) (mul_mem_mul ma mb)
  obtain ⟨l,q⟩ := u x hx y hy (r _ hit e)
  have le : N ≤ sSup C := le_sSup hN
  exact ⟨le l,le q⟩

theorem proper_sSup [Group.FG G] (ne : C.Nonempty) (dir : DirectedOn (· ≤ ·) C)
    (all : ∀ N ∈ C, N ≠ ⊤) : sSup C ≠ ⊤ := by
  obtain ⟨_,S,_,e⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  obtain ⟨N,hN,r⟩ := capture_relations ne dir S
  intro top
  have sub : Subgroup.closure (S : Set G) ≤ N :=
    (Subgroup.closure_le N).mpr (fun s hs => r s hs (by rw [top];exact Subgroup.mem_top _))
  exact all N hN (top_unique (e ▸ sub))

def GoodKernel (N : Subgroup G) : Prop := N.Normal ∧ N ≠ ⊤ ∧ UniqueMod N

theorem GoodKernel.directed [Group.FG G] (ne : C.Nonempty) (dir : DirectedOn (· ≤ ·) C)
    (all : ∀ N ∈ C, GoodKernel N) : GoodKernel (sSup C) :=
  ⟨Subgroup.sSup_normal C (fun N hN => (all N hN).1),
    proper_sSup ne dir (fun N hN => (all N hN).2.1),
    uniqueMod_sSup ne dir (fun N hN => (all N hN).2.2)⟩

/-- There is a maximal kernel that preserves nontriviality and binary UP. -/
theorem maximal_up_kernel [Group.FG G] [Nontrivial G] (h2 : HasUniqueNProd 2 G) :
    ∃ N : Subgroup G, Maximal GoodKernel N := by
  let S := {N : Subgroup G | GoodKernel N}
  have start : (⊥ : Subgroup G) ∈ S := ⟨inferInstance,bot_ne_top,uniqueMod_bot h2⟩
  obtain ⟨N,_,hN⟩ := zorn_le_nonempty₀ S (fun C hs ch z hz =>
    ⟨sSup C,GoodKernel.directed ⟨z,hz⟩ ch.directedOn (fun _ k => hs k),
      fun _ hc => le_sSup hc⟩) ⊥ start
  exact ⟨N,hN⟩

#print axioms capture_relations
#print axioms uniqueMod_sSup
#print axioms proper_sSup
#print axioms GoodKernel.directed
#print axioms maximal_up_kernel

end Kourovka.«20.12»

/-!
## Every nontrivial homomorphism into a UP group is injective in a maximal quotient
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n : ℕ}
variable {N M : Subgroup G} {C : Set (Subgroup G)} {A B S : Finset G} {a b : G}

/-- A nontrivial UP group with no proper nontrivial UP quotient. -/
structure NoProperUP (G : Type*) [Group G] : Prop where
  nt : Nontrivial G
  up : HasUniqueNProd 2 G
  stop : ∀ N : Subgroup G, GoodKernel N → N = ⊥

theorem proper_ker (f : G →* D) (h : ∃ x, f x ≠ 1) : f.ker ≠ ⊤ := by
  obtain ⟨x,hx⟩ := h
  intro e
  exact hx (MonoidHom.mem_ker.mp (show x ∈ f.ker by rw [e];exact Subgroup.mem_top _))

theorem NoProperUP.map (h : NoProperUP G) (f : G →* D) (p : HasUniqueNProd 2 D)
    (nz : ∃ x, f x ≠ 1) : Function.Injective f :=
  (MonoidHom.ker_eq_bot_iff f).mp
    (h.stop f.ker ⟨inferInstance,proper_ker f nz,uniqueMod_ker f p⟩)

theorem maximal_injective [N.Normal] (h : Maximal GoodKernel N)
    (f : (G ⧸ N) →* D) (p : HasUniqueNProd 2 D) (nz : ∃ x, f x ≠ 1) :
    Function.Injective f := by
  let q := QuotientGroup.mk' N
  let m := f.comp q
  obtain ⟨x,hx⟩ := nz
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N x
  have good : GoodKernel m.ker :=
    ⟨inferInstance,proper_ker m ⟨a,hx⟩,uniqueMod_ker m p⟩
  have le : N ≤ m.ker := by
    intro g hg
    have eq : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [MonoidHom.mem_ker]
    change f (q g) = 1
    rw [eq,map_one]
  have back : m.ker ≤ N := h.2 good le
  intro b c e
  obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective N c
  exact QuotientGroup.eq.mpr (back ((in_kernel_pair m).mpr (show m s = m t from e)))

theorem maximal_quotient [N.Normal] (h : Maximal GoodKernel N) : NoProperUP (G ⧸ N) := by
  refine ⟨QuotientGroup.nontrivial_iff.mpr h.1.2.1,h.1.2.2.quotient,?_⟩
  intro M g
  let _ := g.1
  have nz : ∃ x, QuotientGroup.mk' M x ≠ 1 := by
    by_contra! all
    apply g.2.1
    exact top_unique (fun s _ => (QuotientGroup.eq_one_iff s).mp (all s))
  have inj := maximal_injective h (QuotientGroup.mk' M) g.2.2.quotient nz
  simpa only [QuotientGroup.ker_mk'] using (MonoidHom.ker_eq_bot_iff _).mpr inj

#print axioms proper_ker
#print axioms NoProperUP.map
#print axioms maximal_injective
#print axioms maximal_quotient

end Kourovka.«20.12»

/-!
## A reduction of the unrestricted question to finitely generated groups
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] {n k : ℕ}
variable {A B : Fin n → Finset G} {a b : Fin n → G} {g t : G}

/-- A failure at a fixed arity persists in a quotient of a finitely generated
subgroup which is still UP and has no proper nontrivial UP quotient. -/
theorem failure_to_maximal (h2 : HasUniqueNProd 2 G) (bad : ¬ HasUniqueNProd n G) :
    ∃ H : Subgroup G, Group.FG H ∧ ∃ N : Subgroup H, ∃ _ : N.Normal,
      NoProperUP (H ⧸ N) ∧ ¬ HasUniqueNProd n (H ⧸ N) := by
  classical
  obtain ⟨A,m,one⟩ := normalized_failure bad
  let _ := tupleGroup_fg A
  let _ := m.bad.support_nontrivial
  obtain ⟨N,hN⟩ := maximal_up_kernel (h2.subgroup (tupleGroup A))
  let _ := hN.1.1
  exact ⟨tupleGroup A,inferInstance,N,inferInstance,maximal_quotient hN,
    m.minimal.quotient_failure one N hN.1.2.1⟩

theorem fixed_arity_reduction (n : ℕ) (hn : 2 ≤ n) :
    (∀ (G : Type) (_ : Group G), HasUniqueNProd n G ↔ HasUniqueNProd 2 G) ↔
    (∀ (G : Type) (_ : Group G), Group.FG G → NoProperUP G → HasUniqueNProd n G) := by
  constructor
  · intro h G inst _ m
    exact (h G inst).mpr m.up
  intro h G inst
  refine ⟨down hn,fun h2 => ?_⟩
  by_contra bad
  obtain ⟨H,fg,N,normal,m,failure⟩ := failure_to_maximal h2 bad
  exact failure (h (H ⧸ N) inferInstance inferInstance m)

/-- The exact question on the left, with the same arity threshold on the right. -/
theorem maximal_reduction :
    (∀ (G : Type) (_ : Group G) (n : ℕ), 2 ≤ n → (HasUniqueNProd n G ↔ HasUniqueNProd 2 G)) ↔
    (∀ (G : Type) (_ : Group G), Group.FG G → NoProperUP G →
      ∀ n : ℕ, 2 ≤ n → HasUniqueNProd n G) := by
  constructor
  · intro h G inst _ m n hn
    exact (h G inst n hn).mpr m.up
  intro h G inst n hn
  exact (fixed_arity_reduction n hn).mpr (fun K i fg m => h K i fg m n hn) G inst

#print axioms failure_to_maximal
#print axioms fixed_arity_reduction
#print axioms maximal_reduction

end Kourovka.«20.12»
