/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import round3

@[expose] public section

/-!
## Finite paths of translated prefix sets

If only two prefix labels can occur at a unique grouped output, a chain
of translated copies forces both of its unpaired endpoints to stay active.
The final theorem excludes a whole semigroup of possible return words.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P F X Y : Finset G} {l m n r u w : G}

/-- In X P an element outside the two endpoints has some representation
using a label of P outside F. The endpoints need not be different by definition. -/
structure Ends (P F X : Finset G) (l r : G) : Prop where
  left : l ∈ X * P
  right : r ∈ X * P
  bound : ∀ z ∈ X * P, z ∉ X * (P \ F) → z = l ∨ z = r

theorem Ends.swap (h : Ends P F X l r) : Ends P F X r l :=
  ⟨h.right, h.left, fun z hz out => (h.bound z hz out).symm⟩

theorem single_link {p q : G} (hp : p ∈ P) (hq : q ∈ P) (x : G) :
    Ends P {p,q} {x} (x*p) (x*q) := by
  refine ⟨mul_mem_mul (mem_singleton_self x) hp, mul_mem_mul (mem_singleton_self x) hq, ?_⟩
  intro z hz out
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_mul.mp hz
  obtain rfl := mem_singleton.mp hi
  have h : a ∈ ({p,q} : Finset G) := by
    by_contra hn
    exact out (mul_mem_mul hi (mem_sdiff.mpr ⟨ha,hn⟩))
  rcases mem_insert.mp h with e | e
  · exact .inl (congrArg _ e)
  · exact .inr (congrArg _ (mem_singleton.mp e))

/-- The two inside endpoints are covered from the opposite pieces.
The pieces may overlap and the number of previous links is unrestricted. -/
theorem Ends.join (h : Ends P F X l m) (g : Ends P F Y n r)
    (hm : m ∈ Y*(P \ F)) (hn : n ∈ X*(P \ F)) :
    Ends P F (X ∪ Y) l r := by
  refine ⟨?_,?_,?_⟩
  · rw [union_mul]
    exact mem_union_left _ h.left
  · rw [union_mul]
    exact mem_union_right _ g.right
  · intro z hz out
    rw [union_mul, mem_union] at hz out
    rcases hz with hx | hy
    · rcases h.bound _ hx (fun v => out (.inl v)) with e | rfl
      · exact .inl e
      · exact (out (.inr hm)).elim
    · rcases g.bound _ hy (fun v => out (.inr v)) with rfl | e
      · exact (out (.inl hn)).elim
      · exact .inr e

/-- Arbitrary left padding preserves the absence of a unique triple. -/
theorem bad_left_pad (bad : ¬ Triple A B C) (X : Finset G) : ¬ Triple (X*A) B C := by
  rintro ⟨l,hl,b,hb,c,hc,hu⟩
  obtain ⟨x,hx,a,ha,rfl⟩ := mem_mul.mp hl
  apply bad
  refine ⟨a,ha,b,hb,c,hc,?_⟩
  intro i hi j hj k hk e
  obtain ⟨ei,ej,ek⟩ := hu (x*i) (mul_mem_mul hx hi) j hj k hk
    (by rw [mul_assoc x, mul_assoc x, e, mul_assoc x, mul_assoc x])
  exact ⟨mul_left_cancel ei,ej,ek⟩

/-- Every unpadded active label belongs to the indicated list F. -/
def ActiveIn (P C F : Finset G) : Prop :=
  ∀ p ∈ P, ∀ c ∈ C, UniqueMul P C p c → p ∈ F

theorem unmasked {p c : G} (hf : ActiveIn P C F) (hc : c ∈ C)
    (hu : UniqueMul (X*P) C p c) : p ∉ X * (P \ F) := by
  intro h
  obtain ⟨x,hx,q,hq,rfl⟩ := mem_mul.mp h
  obtain ⟨hp,out⟩ := mem_sdiff.mp hq
  exact out (hf _ hp _ hc (drop_multiplier hx hu))

/-- An opposite endpoint can be excluded by avoiding any one of its rows.
In fact each endpoint must support two different last entries. -/
theorem Ends.force (h : Ends (A*B) F X l r) (hf : ActiveIn (A*B) C F)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty) :
    l ≠ r ∧ l ∉ X * ((A*B) \ F) ∧
      ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧ UniqueMul (X*(A*B)) C l c ∧ UniqueMul (X*(A*B)) C l d := by
  have hr := h.right
  rw [← mul_assoc] at hr
  obtain ⟨a,ha,b,hb',e⟩ := mem_mul.mp hr
  obtain ⟨⟨p,c⟩,hp,⟨q,d⟩,hq,ne,op,oq⟩ := two_avoiding h2 (bad_left_pad bad X) hb hc ha
  have sel : ∀ t ∈ grouped (X*A) B C, avoids B a t →
      t.1 = l ∧ t.1 ≠ r ∧ t.1 ∉ X * ((A*B) \ F) ∧
      t.2 ∈ C ∧ UniqueMul (X*(A*B)) C t.1 t.2 := by
    rintro ⟨y,z⟩ hy out
    obtain ⟨hY,hZ,hu⟩ := mem_grouped.mp hy
    rw [mul_assoc] at hY hu
    have hn : y ≠ r := fun eq => out _ hb' (e.trans eq.symm)
    have hny := unmasked hf hZ hu
    exact ⟨(h.bound _ hY hny).resolve_right hn,hn,hny,hZ,hu⟩
  obtain ⟨ep,nr,no,hc',up⟩ := sel (p,c) hp op
  obtain ⟨eq,_,_,hd,uq⟩ := sel (q,d) hq oq
  change p = l at ep
  change q = l at eq
  subst p q
  exact ⟨nr,no,c,hc',d,hd,fun e => ne (by rw [e]),up,uq⟩

/-- The admissible steps are those s outside the two active labels for
which s⁻¹u is also outside them but still in P. -/
def links (P : Finset G) (u : G) : Set G :=
  {s | s ∈ P \ {1,u} ∧ s⁻¹*u ∈ P \ {1,u}}

theorem link_power (hp : 1 ∈ P) (hu : u ∈ P) {k : ℕ} (hw : w ∈ links P u ^ k) :
    ∃ X : Finset G, 1 ∈ X ∧ w ∈ X ∧ Ends P {1,u} X 1 (w*u) ∧
      (0 < k → w ∈ X * (P \ {1,u})) := by
  induction k generalizing w with
  | zero =>
    have he : w = 1 := by simpa using hw
    subst w
    exact ⟨{1},mem_singleton_self _,mem_singleton_self _,by
      simpa using single_link hp hu 1, by simp⟩
  | succ k ih =>
    rw [pow_succ] at hw
    obtain ⟨p,hp',s,hs,rfl⟩ := hw
    obtain ⟨X,h1,hx,hend,_⟩ := ih hp'
    have t : Ends P {1,u} {p*s} (p*s) (p*s*u) := by
      simpa only [mul_one] using single_link hp hu (p*s)
    have inside : p*u ∈ ({p*s} : Finset G) * (P \ {1,u}) :=
      mem_mul.mpr ⟨p*s,mem_singleton_self _,s⁻¹*u,hs.2,by group⟩
    have right : p*s ∈ X * (P \ {1,u}) := mul_mem_mul hx hs.1
    refine ⟨X ∪ {p*s},mem_union_left _ h1,mem_union_right _ (mem_singleton_self _),
      hend.join t inside right,?_⟩
    intro _
    rw [union_mul]
    exact mem_union_left _ right

/-- No positive return, no terminal collision, and two forbidden regions
for the entire semigroup, without an assumption on the size of C. -/
theorem no_link_return (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {1,u})
    (hp : 1 ∈ A*B) (hu : u ∈ A*B) {k : ℕ} (hk : 0 < k) (hw : w ∈ links (A*B) u ^ k) :
    w ≠ 1 ∧ w*u ≠ 1 ∧ w⁻¹ ∉ (A*B) \ {1,u} ∧ w*u ∉ (A*B) \ {1,u} := by
  obtain ⟨X,h1,hx,hend,hw'⟩ := link_power hp hu hw
  obtain ⟨ne,out,_⟩ := hend.force hf h2 bad hb hc
  obtain ⟨_,out',_⟩ := hend.swap.force hf h2 bad hb hc
  refine ⟨fun e => out (e ▸ hw' hk), ne.symm, fun h => out ?_, fun h => out' ?_⟩
  · simpa using mul_mem_mul hx h
  · simpa using mul_mem_mul h1 h

#print axioms Ends.swap
#print axioms single_link
#print axioms Ends.join
#print axioms bad_left_pad
#print axioms unmasked
#print axioms Ends.force
#print axioms link_power
#print axioms no_link_return

section Alternating

variable {x a b c d : G}

/-- A single right multiplication by a letter or its inverse. -/
def SignedStep (x a b : G) : Prop := b = a*x ∨ b = a*x⁻¹

omit [DecidableEq G] in
theorem SignedStep.reverse (h : SignedStep x a b) : SignedStep x b a := by
  rcases h with rfl | rfl
  · exact .inr (mul_inv_cancel_right _ _).symm
  · exact .inl (inv_mul_cancel_right _ _).symm

/-- Nonempty alternating paths, starting and ending with a signed u-step. -/
inductive AltPath (u x a : G) : G → Prop where
  | first {b : G} (h : SignedStep u a b) : AltPath u x a b
  | extend {b c d : G} (h : AltPath u x a b) (f : SignedStep x b c)
      (g : SignedStep u c d) : AltPath u x a d

theorem SignedStep.link (h : SignedStep u a b) (hp : 1 ∈ P) (hu : u ∈ P) :
    ∃ X : Finset G, Ends P {1,u} X a b ∧ a ∈ X * {1,u} ∧ b ∈ X * {1,u} := by
  have aux (z : G) : ∃ X : Finset G, Ends P {1,u} X z (z*u) ∧
      z ∈ X * {1,u} ∧ (z*u) ∈ X * {1,u} := by
    refine ⟨{z},by simpa only [mul_one] using single_link hp hu z,?_,?_⟩
    · exact mem_mul.mpr ⟨z,by simp,1,by simp,mul_one z⟩
    · exact mem_mul.mpr ⟨z,by simp,u,by simp,rfl⟩
  rcases h with rfl|e
  · exact aux a
  · have v : a = b*u := by rw [e, inv_mul_cancel_right]
    obtain ⟨X,he,h1,h2⟩ := aux b
    rw [v]
    exact ⟨X,he.swap,h2,h1⟩

theorem SignedStep.inside (h : SignedStep x a b) (ha : a ∈ X*F)
    (side : ∀ f ∈ F, f*x ∈ P \ F ∧ f*x⁻¹ ∈ P \ F) :
    b ∈ X * (P \ F) := by
  obtain ⟨g,hg,f,hf,rfl⟩ := mem_mul.mp ha
  rcases h with rfl|rfl
  · rw [mul_assoc]; exact mul_mem_mul hg (side _ hf).1
  · rw [mul_assoc]; exact mul_mem_mul hg (side _ hf).2

theorem AltPath.ends (h : AltPath u x a b) (hp : 1 ∈ P) (hu : u ∈ P)
    (side : ∀ f ∈ ({1,u} : Finset G), f*x ∈ P \ {1,u} ∧ f*x⁻¹ ∈ P \ {1,u}) :
    ∃ X : Finset G, Ends P {1,u} X a b ∧ a ∈ X * {1,u} ∧ b ∈ X * {1,u} := by
  induction h with
  | first h => exact h.link hp hu
  | extend _ f g ih =>
    obtain ⟨X,hx,hl,hm⟩ := ih
    obtain ⟨Y,hy,hn,hr⟩ := g.link hp hu
    refine ⟨X ∪ Y,hx.join hy (f.reverse.inside hn side) (f.inside hm side),?_,?_⟩
    · rw [union_mul]; exact mem_union_left _ hl
    · rw [union_mul]; exact mem_union_right _ hr

/-- For two possible active labels sharing both indicated shifts, no signed
alternating path can close, even if it has one extra x-step at the end. -/
theorem no_alternating (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {1,u})
    (hp : 1 ∈ A*B) (hu : u ∈ A*B)
    (side : ∀ f ∈ ({1,u} : Finset G),
      f*x ∈ (A*B) \ {1,u} ∧ f*x⁻¹ ∈ (A*B) \ {1,u})
    (h : AltPath u x a b) : a ≠ b ∧ ¬ SignedStep x b a := by
  obtain ⟨X,hx,_,hr⟩ := h.ends hp hu side
  obtain ⟨ne,out,_⟩ := hx.force hf h2 bad hb hc
  exact ⟨ne,fun e => out (e.inside hr side)⟩

#print axioms SignedStep.reverse
#print axioms SignedStep.link
#print axioms SignedStep.inside
#print axioms AltPath.ends
#print axioms no_alternating

end Alternating

section Blocks

variable {J : Subgroup G} {L M : Finset G} {x y p a b : G}

/-- The small grid of each row block in cases 72 and 85 has just one
possible repeated product. -/
theorem small_block (hx : x⁻¹ ≠ x) (hy : y ∉ Subgroup.zpowers x)
    (h : Multiple {1,x⁻¹} {1,x,y} p) : p = 1 := by
  have nx : x ≠ 1 := by
    intro e
    exact hx (by rw [e,inv_one])
  have nz := Subgroup.mem_zpowers x
  have one : ∀ s ∈ ({1,x,y} : Finset G), ∀ t ∈ ({1,x,y} : Finset G),
      s = x⁻¹*t → s = 1 := by
    intro s hs t ht he
    simp only [mem_insert,mem_singleton] at hs ht
    rcases hs with hs|hs|hs <;> rw [hs] at he ⊢
    · rcases ht with ht|ht|ht <;> rw [ht] at he
      · rw [mul_one] at he
        exact (hx he.symm).elim
      · simpa using he
      · apply (hy _).elim
        rw [← eq_inv_mul_iff_mul_eq.mp he]
        exact (Subgroup.zpowers x).mul_mem nz nz
    · rcases ht with ht|ht|ht <;> rw [ht] at he
      · apply (hy _).elim
        rw [he,mul_one]
        exact (Subgroup.zpowers x).inv_mem nz
      · simpa using he
      · apply (nx _).elim
        have : 1*y = x⁻¹*y := by rw [one_mul]; exact he
        exact inv_eq_one.mp (mul_right_cancel this).symm
  obtain ⟨a,ha,s,hs,b,hb,t,ht,ne,e,f⟩ := h
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (ne rfl).elim
  · rw [one_mul] at e
    exact e.symm.trans (one s hs t ht (e.trans f.symm))
  · rw [one_mul] at f
    exact f.symm.trans (one t ht s hs (f.trans e.symm))
  · exact (ne rfl).elim

/-- Separating the two halves of the prefix set suffices. -/
theorem block_active_of_sep (bad : ¬ Triple A B C)
    (sep : ∀ i ∈ L, ∀ j ∈ M, ∀ s ∈ B, ∀ t ∈ B, i*s ≠ u*j*t)
    (ha : ∀ a ∈ A, a ∈ L ∨ ∃ m ∈ M, a = u*m)
    (one : ∀ p, Multiple L B p → p = 1) (two : ∀ p, Multiple M B p → p = 1) :
    ActiveIn (A*B) C {1,u} := by
  intro p hp c hc hpc
  obtain ⟨a,hA,s,hs,b,hB,t,ht,ne,e,f⟩ := multiple_left bad hp hc hpc
  rcases ha a hA with h | ⟨i,hi,rfl⟩ <;> rcases ha b hB with k | ⟨j,hj,rfl⟩
  · exact mem_insert.mpr (.inl (one p ⟨a,h,s,hs,b,k,t,ht,ne,e,f⟩))
  · exact (sep a h j hj s hs t ht (e.trans f.symm)).elim
  · exact (sep b k i hi t ht s hs (f.trans e.symm)).elim
  · rw [mul_assoc] at e f
    have eq := two (i*s) ⟨i,hi,s,hs,j,hj,t,ht,fun h => ne (by rw [h]),rfl,
      mul_left_cancel (f.trans e.symm)⟩
    rw [eq,mul_one] at e
    exact mem_insert_of_mem (mem_singleton.mpr e.symm)

/-- Separate cosets and one allowed repeat in each block leave only
two candidates at the grouped cut. -/
theorem block_active (bad : ¬ Triple A B C) (hu : u ∉ J)
    (hl : ∀ a ∈ L, a ∈ J) (hm : ∀ a ∈ M, a ∈ J) (hb : ∀ b ∈ B, b ∈ J)
    (ha : ∀ a ∈ A, a ∈ L ∨ ∃ m ∈ M, a = u*m)
    (one : ∀ p, Multiple L B p → p = 1) (two : ∀ p, Multiple M B p → p = 1) :
    ActiveIn (A*B) C {1,u} := by
  have sep : ∀ i ∈ L, ∀ j ∈ M, ∀ s ∈ B, ∀ t ∈ B, i*s ≠ u*j*t := by
    intro i hi j hj s hs t ht he
    apply hu
    have h := J.mul_mem (J.mul_mem (hl i hi) (hb s hs))
      (J.inv_mem (J.mul_mem (hm j hj) (hb t ht)))
    rw [he, mul_assoc u, mul_inv_cancel_right] at h
    exact h
  exact block_active_of_sep bad sep ha one two

/-- A size-independent application to the repeated left ratio in case 72.
The assumptions concern only the first two sets and a separating subgroup. -/
theorem separated_72 (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple {1,x⁻¹,u,u*x⁻¹} {1,x,y} C) (hc : C.Nonempty)
    (hx : x⁻¹ ≠ x) (hy : y ∉ Subgroup.zpowers x)
    (xJ : x ∈ J) (yJ : y ∈ J) (hu : u ∉ J) (alt : AltPath u x a b) :
    a ≠ b ∧ ¬ SignedStep x b a := by
  let L : Finset G := {1,x⁻¹}
  let A : Finset G := {1,x⁻¹,u,u*x⁻¹}
  let B : Finset G := {1,x,y}
  have hl : ∀ i ∈ L, i ∈ J := by simp [L,J.inv_mem xJ]
  have hb : ∀ j ∈ B, j ∈ J := by simp [B,xJ,yJ]
  have ha : ∀ i ∈ A, i ∈ L ∨ ∃ m ∈ L, i = u*m := by
    intro i hi
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with hi|hi|hi|hi <;> subst i
    · left; simp [L]
    · left; simp [L]
    · exact .inr ⟨1,by simp [L],(mul_one u).symm⟩
    · exact .inr ⟨x⁻¹,by simp [L],rfl⟩
  have one : ∀ p, Multiple L B p → p = 1 := fun _ h => small_block hx hy h
  have hf : ActiveIn (A*B) C {1,u} := block_active bad hu hl hl hb ha one one
  have hb1 : 1 ∈ B := by simp [B]
  have basic (v : G) (hv : v ∈ A) : v ∈ A*B :=
    mem_mul.mpr ⟨v,hv,1,hb1,mul_one _⟩
  have nx : x ≠ 1 := fun e => hx (by rw [e,inv_one])
  apply no_alternating h2 bad ⟨1,hb1⟩ hc hf (basic _ (by simp [A])) (basic _ (by simp [A])) _ alt
  intro v hv
  have outside (t : G) (ht : t ∈ J) (ht1 : t ≠ 1) : v*t ∉ ({1,u} : Finset G) := by
    simp only [mem_insert,mem_singleton] at hv ⊢
    rcases hv with hv|hv <;> subst v
    · rw [one_mul]
      exact fun h => h.elim ht1 (fun e => hu (e ▸ ht))
    · rintro (e|e)
      · exact hu ((eq_inv_of_mul_eq_one_left e).symm ▸ J.inv_mem ht)
      · exact ht1 (mul_left_cancel (e.trans (mul_one u).symm))
  have hV : v ∈ A ∧ v*x⁻¹ ∈ A := by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with hv|hv <;> subst v <;> simp [A]
  exact ⟨mem_sdiff.mpr ⟨mul_mem_mul hV.1 (by simp),outside x xJ nx⟩,
    mem_sdiff.mpr ⟨basic _ hV.2,outside _ (J.inv_mem xJ) (inv_ne_one.mpr nx)⟩⟩

#print axioms small_block
#print axioms block_active_of_sep
#print axioms block_active
#print axioms separated_72

/-- The mixed left ratios give a three-element set of steps, with no
positive return for any finite last factor. -/
theorem separated_85 (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple {1,x⁻¹,u,u*y⁻¹} {1,x,y} C) (hc : C.Nonempty)
    (hx : x⁻¹ ≠ x) (hy : y⁻¹ ≠ y)
    (hyx : y ∉ Subgroup.zpowers x) (hxy : x ∉ Subgroup.zpowers y)
    (xJ : x ∈ J) (yJ : y ∈ J) (hu : u ∉ J) {k : ℕ} (hk : 0 < k)
    (hw : w ∈ ({u*x,u*y⁻¹,u*y⁻¹*x} : Set G) ^ k) :
    w ≠ 1 ∧ w*u ≠ 1 := by
  let L : Finset G := {1,x⁻¹}
  let M : Finset G := {1,y⁻¹}
  let A : Finset G := {1,x⁻¹,u,u*y⁻¹}
  let B : Finset G := {1,x,y}
  have hl : ∀ i ∈ L, i ∈ J := by simp [L,J.inv_mem xJ]
  have hm : ∀ i ∈ M, i ∈ J := by simp [M,J.inv_mem yJ]
  have hb : ∀ j ∈ B, j ∈ J := by simp [B,xJ,yJ]
  have ha : ∀ i ∈ A, i ∈ L ∨ ∃ m ∈ M, i = u*m := by
    intro i hi
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with hi|hi|hi|hi <;> subst i
    · left; simp [L]
    · left; simp [L]
    · exact .inr ⟨1,by simp [M],(mul_one u).symm⟩
    · exact .inr ⟨y⁻¹,by simp [M],rfl⟩
  have one : ∀ p, Multiple L B p → p = 1 := fun _ h => small_block hx hyx h
  have two : ∀ p, Multiple M B p → p = 1 := by
    intro p h
    have eq : B = {1,y,x} := by
      ext z
      simp [B,or_comm]
    rw [eq] at h
    exact small_block hy hxy h
  have hf : ActiveIn (A*B) C {1,u} := block_active bad hu hl hm hb ha one two
  have hb1 : 1 ∈ B := by simp [B]
  have basic (v : G) (hv : v ∈ A) : v ∈ A*B :=
    mem_mul.mpr ⟨v,hv,1,hb1,mul_one _⟩
  have nx : x ≠ 1 := fun e => hx (by rw [e,inv_one])
  have ny : y ≠ 1 := fun e => hy (by rw [e,inv_one])
  have ok (s : G) (hs : s ∈ J) (ne : s ≠ 1) (h0 : s⁻¹ ∈ A*B) (h1 : u*s ∈ A*B) :
      u*s ∈ links (A*B) u := by
    constructor
    · refine mem_sdiff.mpr ⟨h1,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (e|e)
      · exact hu ((eq_inv_of_mul_eq_one_left e).symm ▸ J.inv_mem hs)
      · exact ne (mul_left_cancel (e.trans (mul_one u).symm))
    · rw [mul_inv_rev,inv_mul_cancel_right]
      refine mem_sdiff.mpr ⟨h0,?_⟩
      simp only [mem_insert,mem_singleton]
      exact fun h => h.elim (inv_ne_one.mpr ne) (fun e => hu (e ▸ J.inv_mem hs))
  have incl : ({u*x,u*y⁻¹,u*y⁻¹*x} : Set G) ⊆ links (A*B) u := by
    intro t ht
    rcases ht with ht|ht|ht
    · rw [ht]
      exact ok _ xJ nx (basic _ (by simp [A])) (mul_mem_mul (by simp [A]) (by simp [B]))
    · rw [ht]
      apply ok _ (J.inv_mem yJ) (inv_ne_one.mpr ny) _ (basic _ (by simp [A]))
      rw [inv_inv]
      exact mem_mul.mpr ⟨1,by simp [A],y,by simp [B],one_mul _⟩
    · rw [Set.mem_singleton_iff.mp ht, mul_assoc]
      apply ok _ (J.mul_mem (J.inv_mem yJ) xJ)
      · intro e
        exact hxy ((inv_mul_eq_one.mp e) ▸ Subgroup.mem_zpowers y)
      · rw [mul_inv_rev,inv_inv]
        exact mul_mem_mul (by simp [A]) (by simp [B])
      · rw [← mul_assoc]
        exact mul_mem_mul (by simp [A]) (by simp [B])
  have h := no_link_return h2 bad ⟨1,hb1⟩ hc hf (basic _ (by simp [A]))
    (basic _ (by simp [A])) hk (Set.pow_subset_pow_left incl hw)
  exact ⟨h.1,h.2.1⟩

#print axioms separated_85

end Blocks

end Kourovka.«20.12»

/-!
## Growth along chains of translates

Joining two sets of translates forces two output elements on each side
that do not occur at all on the other side. This works for any possible
active set, including more than two active labels, provided that only
two possible endpoints remain in each piece.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P F X Y : Finset G} {l m n r u v : G}

/-- Under the two joining conditions, the outer endpoint of the first
piece cannot occur as a prefix in the second. Its two unique products
also have no representation from the second piece. -/
theorem Ends.private_pair (h : Ends (A*B) F X l m) (g : Ends (A*B) F Y n r)
    (hm : m ∈ Y*((A*B) \ F)) (hn : n ∈ X*((A*B) \ F))
    (hf : ActiveIn (A*B) C F) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty) :
    l ∉ Y*(A*B) ∧ ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧
      l*c ∉ Y*((A*B)*C) ∧ l*d ∉ Y*((A*B)*C) := by
  obtain ⟨ne,out,c,cc,d,dc,cd,hu,hv⟩ := (h.join g hm hn).force hf h2 bad hb hc
  rw [union_mul,mem_union] at out
  have sep : l ∉ Y*(A*B) := by
    intro hl
    rcases g.bound _ hl (fun e => out (.inr e)) with e|e
    · exact out (.inl (e.symm ▸ hn))
    · exact ne e
  have no (z : G) (uniq : UniqueMul ((X ∪ Y)*(A*B)) C l z) :
      l*z ∉ Y*((A*B)*C) := by
    rw [← mul_assoc]
    intro hx
    obtain ⟨p,hp,q,hq,eq⟩ := mem_mul.mp hx
    have hy : p ∈ (X ∪ Y)*(A*B) := by
      rw [union_mul]; exact mem_union_right _ hp
    exact sep ((uniq hy hq eq).1 ▸ hp)
  exact ⟨sep,c,cc,d,dc,cd,no c hu,no d hv⟩

/-- A new piece contributes at least two new products, regardless of
the number of other contacts. -/
theorem Ends.growth (h : Ends (A*B) F X l m) (g : Ends (A*B) F Y n r)
    (hm : m ∈ Y*((A*B) \ F)) (hn : n ∈ X*((A*B) \ F))
    (hf : ActiveIn (A*B) C F) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty) :
    #(Y*((A*B)*C)) + 2 ≤ #((X ∪ Y)*((A*B)*C)) := by
  obtain ⟨_,c,hc',d,hd,ne,pc,pd⟩ := h.private_pair g hm hn hf h2 bad hb hc
  let D := (A*B)*C
  have eps (z : G) (hz : z ∈ C) : l*z ∈ X*D := by
    unfold D
    rw [← mul_assoc]
    exact mul_mem_mul h.left hz
  have nc : l*c ∉ insert (l*d) (Y*D) := by
    intro he
    exact (mem_insert.mp he).elim (fun e => ne (mul_left_cancel e)) pc
  have sz : #(insert (l*c) (insert (l*d) (Y*D))) = #(Y*D) + 2 := by
    rw [card_insert_of_notMem nc,card_insert_of_notMem pd]
  rw [← sz, union_mul]
  apply card_le_card
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact mem_union_left _ (eps _ hc')
  rcases mem_insert.mp ht with rfl|ht
  · exact mem_union_left _ (eps _ hd)
  exact mem_union_right _ ht

/-- A nonempty list of left translates. The new inside endpoints must
already be covered by the other piece's translates of P \ F. -/
inductive Chain (P F : Finset G) : List G → G → G → Prop where
  | one {z l r : G} (edge : Ends P F {z} l r) : Chain P F [z] l r
  | step {z l m n r : G} {ys : List G} (edge : Ends P F {z} l m)
      (tail : Chain P F ys n r) (hm : m ∈ ys.toFinset * (P \ F))
      (hn : n ∈ ({z} : Finset G) * (P \ F)) : Chain P F (z::ys) l r

variable {xs : List G}

theorem Chain.ends (h : Chain P F xs l r) : Ends P F xs.toFinset l r := by
  induction h with
  | one edge => simpa using edge
  | step edge _ hm hn ih => simpa using edge.join ih hm hn

theorem Chain.growth (h : Chain (A*B) F xs l r)
    (hf : ActiveIn (A*B) C F) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (hb : B.Nonempty) (hc : C.Nonempty) :
    xs.Nodup ∧ #((A*B)*C) + 2 * xs.length ≤ #(xs.toFinset*((A*B)*C)) + 2 := by
  induction h with
  | one edge => simp
  | @step z l m n r ys edge tail hm hn ih =>
    have sep := (edge.private_pair tail.ends hm hn hf h2 bad hb hc).1
    have delta := edge.growth tail.ends hm hn hf h2 bad hb hc
    have fresh : z ∉ ys := by
      intro hz
      obtain ⟨a,ha,p,hp,eq⟩ := mem_mul.mp edge.left
      have e : a = z := mem_singleton.mp ha
      subst a
      exact sep (mem_mul.mpr ⟨z,List.mem_toFinset.mpr hz,p,hp,eq⟩)
    refine ⟨List.nodup_cons.mpr ⟨fresh,ih.1⟩,?_⟩
    simp only [singleton_union] at delta
    rw [List.toFinset_cons, List.length_cons]
    omega

#print axioms Ends.private_pair
#print axioms Ends.growth
#print axioms Chain.ends
#print axioms Chain.growth

section Positive

/-- Successive prefix products of a list of steps, starting at g. -/
def track (g : G) : List G → List G
  | [] => [g]
  | t::ts => g :: track (g*t) ts

omit [DecidableEq G] in
theorem track_length (g : G) (ts : List G) : (track g ts).length = ts.length+1 := by
  induction ts generalizing g with
  | nil => rfl
  | cons t ts ih => simp [track,ih]

theorem chain_of_links (h1 : 1 ∈ P) (hu : u ∈ P) (g : G) (ts : List G)
    (ok : ∀ s ∈ ts, s ∈ links P u) :
    Chain P {1,u} (track g ts) g (g*ts.prod*u) := by
  induction ts generalizing g with
  | nil =>
    simp only [track,List.prod_nil,mul_one]
    exact Chain.one (by simpa using single_link h1 hu g)
  | cons t ts ih =>
    have ht := ok t (by simp)
    have hin : g*t ∈ (track (g*t) ts).toFinset :=
      List.mem_toFinset.mpr (by cases ts <;> simp [track])
    rw [track,List.prod_cons,← mul_assoc]
    apply Chain.step (m := g*u) (n := g*t)
    · simpa using single_link h1 hu g
    · exact ih _ (fun s hs => ok s (List.mem_cons_of_mem t hs))
    · exact mem_mul.mpr ⟨g*t,hin,t⁻¹*u,ht.2,by group⟩
    · exact mul_mem_mul (mem_singleton_self g) ht.1

theorem track_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {1,u})
    (h1 : 1 ∈ A*B) (hu : u ∈ A*B) (g : G) (ts : List G)
    (ok : ∀ s ∈ ts, s ∈ links (A*B) u) :
    (track g ts).Nodup ∧ #((A*B)*C) + 2*ts.length ≤ #((track g ts).toFinset*((A*B)*C)) := by
  obtain ⟨nd,h⟩ := (chain_of_links h1 hu g ts ok).growth hf h2 bad hb hc
  rw [track_length] at h
  exact ⟨nd, by omega⟩

#print axioms track_length
#print axioms chain_of_links
#print axioms track_growth

end Positive

section Routes

/-- False denotes the endpoint 1 and true denotes u. -/
def site (u : G) (i : Bool) : G := if i then u else 1

/-- Follow a signed u-step, cross to the next copy by multiplying by s,
and repeat. The choices Q i at the two sites can be quite different. -/
inductive Route (u : G) (Q : Bool → Finset G) :
    List G → Bool → G → Bool → G → Prop where
  | last (z : G) (i : Bool) :
      Route u Q [z] i (z*site u i) (!i) (z*site u (!i))
  | step {z n r s : G} {ys : List G} {i j k : Bool}
      (tail : Route u Q ys j n k r) (hs : s ∈ Q (!i)) (ht : s⁻¹ ∈ Q j)
      (eq : z*site u (!i)*s = n) : Route u Q (z::ys) i (z*site u i) k r

variable {Q : Bool → Finset G} {i j : Bool}

theorem Route.contacts (path : Route u Q xs i l j r) (h1 : 1 ∈ P) (hu : u ∈ P)
    (good : ∀ k, ∀ t ∈ Q k, site u k*t ∈ P \ {1,u}) :
    Chain P {1,u} xs l r ∧
      (∀ t ∈ Q i, l*t ∈ xs.toFinset*(P \ {1,u})) ∧
      (∀ t ∈ Q j, r*t ∈ xs.toFinset*(P \ {1,u})) := by
  have step (z : G) (k : Bool) :
      Ends P {1,u} {z} (z*site u k) (z*site u (!k)) := by
    cases k
    · exact single_link h1 hu z
    · exact (single_link h1 hu z).swap
  have cover (z : G) (k : Bool) (t : G) (ht : t ∈ Q k) :
      z*site u k*t ∈ ({z} : Finset G)*(P \ {1,u}) := by
    rw [mul_assoc]
    exact mul_mem_mul (mem_singleton_self _) (good k t ht)
  induction path with
  | last z k =>
    exact ⟨Chain.one (step z k),by simpa using cover z k,by simpa using cover z (!k)⟩
  | @step z n r s ys i j k _ hs ht eq ih =>
    obtain ⟨h,hl,hr⟩ := ih
    have inside : n ∈ ({z} : Finset G)*(P \ {1,u}) := eq ▸ cover z (!i) s hs
    have back := hl _ ht
    rw [← eq, mul_inv_cancel_right] at back
    refine ⟨Chain.step (step z i) h back inside,?_,?_⟩
    · intro t ht'
      rw [List.toFinset_cons,← singleton_union,union_mul]
      exact mem_union_left _ (cover z i t ht')
    · intro t ht'
      rw [List.toFinset_cons,← singleton_union,union_mul]
      exact mem_union_right _ (hr _ ht')

theorem Route.obstruction (path : Route u Q xs i l j r)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hb : B.Nonempty) (hc : C.Nonempty) (hf : ActiveIn (A*B) C {1,u})
    (h1 : 1 ∈ A*B) (hu : u ∈ A*B)
    (good : ∀ k, ∀ t ∈ Q k, site u k*t ∈ (A*B) \ {1,u}) :
    l ≠ r ∧ (∀ t ∈ Q i, l*t ≠ r) ∧ (∀ t ∈ Q j, r*t ≠ l) ∧
    xs.Nodup ∧ #((A*B)*C) + 2*xs.length ≤ #(xs.toFinset*((A*B)*C)) + 2 := by
  obtain ⟨ch,first,last⟩ := path.contacts h1 hu good
  obtain ⟨ne,hn,_⟩ := ch.ends.force hf h2 bad hb hc
  obtain ⟨_,hn',_⟩ := ch.ends.swap.force hf h2 bad hb hc
  exact ⟨ne,fun t ht e => hn' (e ▸ first _ ht),fun t ht e => hn (e ▸ last _ ht),
    ch.growth hf h2 bad hb hc⟩

#print axioms Route.contacts
#print axioms Route.obstruction

end Routes

section Separated

variable {L M : Finset G} {J : Subgroup G} {i j : Bool}

def exits (L M B : Finset G) (i : Bool) := ((if i then M else L)*B) \ {1}

/-- For separated blocks with a unique possible repetition in either
grid, a connector can use any nonidentity label on the corresponding
side whose inverse is available on the next side. -/
theorem Route.separated (path : Route u (exits L M B) xs i l j r)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (hl : ∀ a ∈ L, a ∈ J) (hm : ∀ a ∈ M, a ∈ J) (hb : ∀ b ∈ B, b ∈ J)
    (ha : ∀ a ∈ A, a ∈ L ∨ ∃ m ∈ M, a = u*m)
    (incl : L ⊆ A) (incl' : ∀ m ∈ M, u*m ∈ A)
    (h1 : 1 ∈ L) (h1' : 1 ∈ M) (hb1 : 1 ∈ B) (hc : C.Nonempty)
    (hu : u ∉ J)
    (one : ∀ p, Multiple L B p → p = 1) (two : ∀ p, Multiple M B p → p = 1) :
    l ≠ r ∧ (∀ t ∈ exits L M B i, l*t ≠ r) ∧ (∀ t ∈ exits L M B j, r*t ≠ l) ∧
    xs.Nodup ∧ #((A*B)*C) + 2*xs.length ≤ #(xs.toFinset*((A*B)*C)) + 2 := by
  have hf := block_active bad hu hl hm hb ha one two
  have lift (a : G) (ha' : a ∈ A) : a ∈ A*B :=
    mem_mul.mpr ⟨a,ha',1,hb1,mul_one _⟩
  have au : u ∈ A := by simpa using incl' 1 h1'
  apply path.obstruction h2 bad ⟨1,hb1⟩ hc hf (lift _ (incl h1)) (lift _ au)
  intro k t ht
  obtain ⟨hp,ne⟩ := mem_sdiff.mp ht
  have nt : t ≠ 1 := fun e => ne (mem_singleton.mpr e)
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_mul.mp hp
  cases k
  · rw [show site u false = 1 from rfl, one_mul]
    refine mem_sdiff.mpr ⟨mul_mem_mul (incl ha') hb', ?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (e|e)
    · exact nt e
    · exact hu (e ▸ J.mul_mem (hl _ ha') (hb _ hb'))
  · rw [show site u true = u from rfl, ← mul_assoc]
    refine mem_sdiff.mpr ⟨mul_mem_mul (incl' _ ha') hb', ?_⟩
    rw [mul_assoc]
    simp only [mem_insert,mem_singleton]
    rintro (e|e)
    · apply hu
      rw [eq_inv_of_mul_eq_one_left e]
      exact J.inv_mem (J.mul_mem (hm _ ha') (hb _ hb'))
    · exact nt (mul_left_cancel (e.trans (mul_one _).symm))

/-- If the inverse of at least one entry in each distinct middle pair
belongs to L, the two ends of a path through equal blocks have disjoint
right translates by the inverses of B. -/
theorem separated_ends (ne : l ≠ r)
    (left : ∀ t ∈ exits L L B i, l*t ≠ r)
    (right : ∀ t ∈ exits L L B j, r*t ≠ l)
    (cover : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → b⁻¹ ∈ L ∨ c⁻¹ ∈ L) :
    ∀ b ∈ B, ∀ c ∈ B, l*b⁻¹ ≠ r*c⁻¹ := by
  intro b hb c hc eq
  have different : b ≠ c := by
    intro e
    subst c
    exact ne (mul_right_cancel eq)
  have option {a d : G} (k : Bool) (ha : a⁻¹ ∈ L) (hd : d ∈ B) (n : a ≠ d) :
      a⁻¹*d ∈ exits L L B k := by
    simp only [exits,ite_self,mem_sdiff,mem_singleton]
    exact ⟨mul_mem_mul ha hd,fun e => n (inv_mul_eq_one.mp e)⟩
  rcases cover b hb c hc different with h | h
  · exact left _ (option i h hc different) (by rw [← mul_assoc,eq,inv_mul_cancel_right])
  · exact right _ (option j h hb different.symm) (by rw [← mul_assoc,← eq,inv_mul_cancel_right])

#print axioms Route.separated
#print axioms separated_ends

end Separated

end Kourovka.«20.12»

/-!
## Several commuting directions at once

Products with two commuting outer factors supply simultaneous left and
right gaps. Directions on opposite sides do not have to commute.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {A B C P Q X Y S T L : Finset G}

def CommutingSet (X : Finset G) : Prop := ∀ a ∈ X, ∀ b ∈ X, Commute a b

/-- Products of the two-point sets {1,s} give every member a neighbor
along every specified generator. No independence assumption on S. -/
theorem commuting_box (hc : CommutingSet S) :
    ∃ X : Finset G, X.Nonempty ∧ CommutingSet X ∧
      (∀ x ∈ X, ∀ t : G, (∀ s ∈ S, Commute s t) → Commute x t) ∧
      ∀ x ∈ X, ∀ s ∈ S, x*s ∈ X ∨ x*s⁻¹ ∈ X := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{1},singleton_nonempty _,?_,?_,?_⟩ <;> simp [CommutingSet,Commute]
  | @insert a S _ ih =>
    have sub : S ⊆ insert a S := subset_insert _ _
    obtain ⟨X,hx,hcX,central,step⟩ := ih fun s hs t ht => hc s (sub hs) t (sub ht)
    have ca : ∀ x ∈ X, Commute x a :=
      fun x h => central x h a (fun s hs => hc s (sub hs) a (mem_insert_self _ _))
    let Z := X ∪ X.image (a * ·)
    have parts {z : G} (hz : z ∈ Z) : ∃ x ∈ X, z = x ∨ z = a*x := by
      rcases mem_union.mp hz with h | h
      · exact ⟨z,h,.inl rfl⟩
      obtain ⟨x,hx',e⟩ := mem_image.mp h
      exact ⟨x,hx',.inr e.symm⟩
    have base (x : G) (h : x ∈ X) : x ∈ Z := mem_union_left _ h
    have shifted (x : G) (h : x ∈ X) : a*x ∈ Z :=
      mem_union_right _ (mem_image_of_mem _ h)
    refine ⟨Z,hx.mono (by exact fun x h => base x h),?_,?_,?_⟩
    · intro x h y k
      obtain ⟨i,hi,rfl|rfl⟩ := parts h <;> obtain ⟨j,hj,rfl|rfl⟩ := parts k
      · exact hcX _ hi _ hj
      · exact (ca _ hi).mul_right (hcX _ hi _ hj)
      · exact (ca _ hj).symm.mul_left (hcX _ hi _ hj)
      · exact ((Commute.refl a).mul_right (ca j hj).symm).mul_left
          ((ca i hi).mul_right (hcX i hi j hj))
    · intro x h t ht
      obtain ⟨i,hi,hx'⟩ := parts h
      have hit := central i hi t (fun s hs => ht s (sub hs))
      rcases hx' with rfl|rfl
      · exact hit
      · exact (ht a (mem_insert_self _ _)).mul_left hit
    · intro x h s hs
      obtain ⟨i,hi,he⟩ := parts h
      rcases mem_insert.mp hs with rfl | hs
      · rcases he with rfl|rfl
        · exact .inl (by rw [(ca _ hi).eq]; exact shifted _ hi)
        · exact .inr (by rw [← (ca i hi).eq,mul_inv_cancel_right]; exact base _ hi)
      rcases he with rfl|rfl
      · exact (step _ hi s hs).imp (base _) (base _)
      · rw [mul_assoc,mul_assoc]
        exact (step i hi s hs).imp (shifted _) (shifted _)

omit [DecidableEq G] in
theorem commutative_left (h2 : HasUniqueNProd 2 G) (hx : X.Nonempty)
    (hp : P.Nonempty) (hq : Q.Nonempty) (comm : CommutingSet X) :
    Triple X P Q := by
  obtain ⟨q,hq'⟩ := hq
  obtain ⟨_,x,hx',p,hp',r,hr,_,rfl,uniq⟩ :=
    slice_single h2 hx hp (fun a ha b hb => (comm a ha b hb).eq) hq' ⊤
  exact ⟨x,hx',p,hp',r,hr,fun i hi j hj k hk => uniq i hi j hj k hk (by simp)⟩

theorem reverse_triple (t : Triple C⁻¹ B⁻¹ A⁻¹) : Triple A B C := by
  obtain ⟨a,ha,b,hb,c,hc,u⟩ := t
  obtain ⟨r,hr,rfl⟩ := mem_inv.mp ha
  obtain ⟨s,hs,rfl⟩ := mem_inv.mp hb
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp hc
  refine ⟨v,hv,s,hs,r,hr,?_⟩
  intro i hi j hj k hk eq
  have einv := congrArg Inv.inv eq
  rw [mul_inv_rev,mul_inv_rev,mul_inv_rev,mul_inv_rev,← mul_assoc,← mul_assoc] at einv
  obtain ⟨ek,ej,ei⟩ := u _ (inv_mem_inv hk) _ (inv_mem_inv hj) _ (inv_mem_inv hi) einv
  exact ⟨inv_injective ei,inv_injective ej,inv_injective ek⟩

theorem commutative_right (h2 : HasUniqueNProd 2 G) (hp : P.Nonempty)
    (hq : Q.Nonempty) (hy : Y.Nonempty) (comm : CommutingSet Y) :
    Triple P Q Y := by
  apply reverse_triple
  apply commutative_left h2 hy.inv hq.inv hp.inv
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_inv.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hj
  exact (comm a ha b hb).inv_left.inv_right

#print axioms commuting_box
#print axioms commutative_left
#print axioms reverse_triple
#print axioms commutative_right

/-- Two internally commuting outer factors can be put on different
sides of an arbitrary pair of finite sets in a binary UP group. -/
theorem two_sided_padding (h2 : HasUniqueNProd 2 G)
    (hx : X.Nonempty) (hp : P.Nonempty) (hq : Q.Nonempty) (hy : Y.Nonempty)
    (cx : CommutingSet X) (cy : CommutingSet Y) :
    ∃ x ∈ X, ∃ p ∈ P, ∃ q ∈ Q, ∃ y ∈ Y,
      ∀ a ∈ X, ∀ b ∈ P, ∀ c ∈ Q, ∀ d ∈ Y,
        a*b*c*d = x*p*q*y → a = x ∧ b = p ∧ c = q ∧ d = y := by
  let R := P*Q*Y
  let U (r : G) : Prop := ∃ p ∈ P, ∃ q ∈ Q, ∃ y ∈ Y, p*q*y = r ∧
    ∀ b ∈ P, ∀ c ∈ Q, ∀ d ∈ Y, b*c*d = r → b = p ∧ c = q ∧ d = y
  let k := #R
  obtain ⟨l,hl,q,hq',y,hy',single⟩ := commutative_right h2
    ((show (X^k).Nonempty from hx.pow).mul hp) hq hy cy
  let g := l*q*y
  have nonempty : (reach X R k g).Nonempty := by
    obtain ⟨u,hu,p,hp',e⟩ := mem_mul.mp hl
    refine ⟨p*q*y,mem_reach.mpr ⟨mul_mem_mul (mul_mem_mul hp' hq') hy',u,hu,?_⟩⟩
    rw [← mul_assoc,← mul_assoc,e]
  have all : ∀ r ∈ reach X R k g, U r := by
    intro r hr
    obtain ⟨hr',u,hu,h⟩ := mem_reach.mp hr
    have lift : ∀ b ∈ P, ∀ c ∈ Q, ∀ d ∈ Y, b*c*d = r → u*b = l ∧ c = q ∧ d = y := by
      intro b hb c hc d hd e
      exact single _ (mul_mem_mul hu hb) c hc d hd (by rw [mul_assoc u, mul_assoc u,e,h])
    obtain ⟨s,hs,t,ht,f⟩ := mem_mul.mp hr'
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hs
    obtain ⟨e,eb,et⟩ := lift a ha b hb t ht f
    refine ⟨a,ha,b,hb,t,ht,f,?_⟩
    intro v hv w hw z hz eq
    obtain ⟨a',b',t'⟩ := lift v hv w hw z hz eq
    exact ⟨mul_left_cancel (a'.trans e.symm),b'.trans eb.symm,t'.trans et.symm⟩
  have good : ∃ x ∈ X, ∃ r ∈ R, U r ∧ UniqueMul X R x r := by
    by_contra no
    have bound := reach_growth h2 (U := U) (fun a ha b hb => (cx a ha b hb).eq)
      (fun a ha r hr hu hm => no ⟨a,ha,r,hr,hu,hm⟩) nonempty all
    exact (Nat.not_lt_of_ge (card_le_card (filter_subset _ _))) bound
  obtain ⟨x,hx',r,_,⟨p,hp',s,hs,t,ht,eq,un⟩,pair⟩ := good
  refine ⟨x,hx',p,hp',s,hs,t,ht,?_⟩
  intro a ha b hb c hc d hd e
  have he : a*(b*c*d) = x*r := by
    rw [← mul_assoc,← mul_assoc,e,← eq,← mul_assoc,← mul_assoc]
  obtain ⟨ex,er⟩ := pair ha (mul_mem_mul (mul_mem_mul hb hc) hd) he
  exact ⟨ex,un b hb c hc d hd er⟩

/-- A simultaneous gap at one unique output for every prescribed
nonidentity left and right direction, commuting separately on each side. -/
theorem commuting_gaps (h2 : HasUniqueNProd 2 G) (hp : P.Nonempty) (hq : Q.Nonempty)
    (hs : CommutingSet S) (ht : CommutingSet T) :
    ∃ p ∈ P, ∃ q ∈ Q, UniqueMul P Q p q ∧
      (∀ s ∈ S, s ≠ 1 → Gap (P*Q) s (p*q)) ∧
      (∀ t ∈ T, t ≠ 1 → (p*q)*t ∉ P*Q ∨ (p*q)*t⁻¹ ∉ P*Q) := by
  obtain ⟨X,hx,cx,_,sx⟩ := commuting_box hs
  obtain ⟨Y,hy,cy,center,ty⟩ := commuting_box ht
  obtain ⟨x,hx',p,hp',q,hq',y,hy',uniq⟩ := two_sided_padding h2 hx hp hq hy cx cy
  have lift {a b c d : G} (ha : a ∈ X) (hb : b ∈ P) (hc : c ∈ Q) (hd : d ∈ Y)
      (e : a*(b*c)*d = x*(p*q)*y) : a = x ∧ b = p ∧ c = q ∧ d = y :=
    uniq a ha b hb c hc d hd (by rwa [mul_assoc a, mul_assoc x])
  have left {s : G} (ne : s ≠ 1) (inside : x*s ∈ X) : s⁻¹*(p*q) ∉ P*Q := by
    intro he
    obtain ⟨b,hb,c,hc,e⟩ := mem_mul.mp he
    have f := lift inside hb hc hy' (by rw [e,mul_assoc x,mul_inv_cancel_left])
    exact ne (mul_left_cancel (f.1.trans (mul_one x).symm))
  have right {t : G} (ne : t ≠ 1) (inside : t*y ∈ Y) : (p*q)*t⁻¹ ∉ P*Q := by
    intro he
    obtain ⟨b,hb,c,hc,e⟩ := mem_mul.mp he
    have f := lift hx' hb hc inside (by rw [e]; group)
    exact ne (mul_right_cancel (f.2.2.2.trans (one_mul y).symm))
  refine ⟨p,hp',q,hq',?_,?_,?_⟩
  · intro a b ha hb e
    obtain ⟨_,i,j,_⟩ := lift hx' ha hb hy' (by rw [e])
    exact ⟨i,j⟩
  · intro s h ne
    rcases sx x hx' s h with h'|h'
    · exact .inr (left ne h')
    · exact .inl (by simpa using left (inv_ne_one.mpr ne) h')
  · intro t h ne
    have com := center y hy' t (fun a ha => ht a ha t h)
    rcases ty y hy' t h with h'|h'
    · exact .inr (right ne (com.eq ▸ h'))
    · have hy'' : t⁻¹*y ∈ Y := com.inv_right.eq ▸ h'
      exact .inl (by simpa using right (inv_ne_one.mpr ne) hy'')

#print axioms two_sided_padding
#print axioms commuting_gaps

/-- Every active prefix has two distinct lifts in the indicated rows. -/
def DoubleCover (A B C L : Finset G) : Prop :=
  ∀ p ∈ A*B, ∀ c ∈ C, UniqueMul (A*B) C p c → Multiple L B p

/-- Left differences within one abelian coset commute. -/
theorem coset_directions {z : G}
    (comm : ∀ i ∈ L, ∀ j ∈ L, Commute (z⁻¹*i) (z⁻¹*j)) :
    CommutingSet (L*L⁻¹) := by
  intro s hs t ht
  obtain ⟨a,ha,b',hb',rfl⟩ := mem_mul.mp hs
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hb'
  obtain ⟨c,hc,d',hd',rfl⟩ := mem_mul.mp ht
  obtain ⟨d,hd,rfl⟩ := mem_inv.mp hd'
  have aux (i : G) (hi : i ∈ L) :
      Commute (z⁻¹*i) ((z⁻¹*c)*(z⁻¹*d)⁻¹) :=
    (comm i hi c hc).mul_right (comm i hi d hd).inv_right
  have h := ((aux a ha).mul_left (aux b hb).inv_left).eq
  show (a*b⁻¹)*(c*d⁻¹) = (c*d⁻¹)*(a*b⁻¹)
  convert congrArg (fun t => z*t*z⁻¹) h using 1 <;> group

/-- A commuting subfamily of rows cannot supply two lifts of every
active prefix. Other rows may also contribute to those same prefixes. -/
theorem no_abelian_cover (h2 : HasUniqueNProd 2 G) (ha : A.Nonempty)
    (hb : B.Nonempty) (hc : C.Nonempty) (sub : L ⊆ A) {z : G}
    (comm : ∀ i ∈ L, ∀ j ∈ L, Commute (z⁻¹*i) (z⁻¹*j)) :
    ¬ DoubleCover A B C L := by
  intro cov
  obtain ⟨p,hp,c,hm,un,left,_⟩ := commuting_gaps h2 (ha.mul hb) hc (coset_directions comm)
    (show CommutingSet (∅ : Finset G) by simp [CommutingSet])
  obtain ⟨i,hi,b,bB,j,hj,d,dB,ne,h,k⟩ := cov p hp c hm un
  have s : j*i⁻¹ ∈ L*L⁻¹ := mul_mem_mul hj (inv_mem_inv hi)
  have nz : j*i⁻¹ ≠ 1 := fun e => ne (mul_inv_eq_one.mp e).symm
  rcases left _ s nz with out|out
  · apply out
    rw [← h,← mul_assoc, mul_assoc j, inv_mul_cancel_left]
    exact mul_mem_mul (mul_mem_mul (sub hj) bB) hm
  · apply out
    rw [← k,mul_inv_rev,inv_inv,← mul_assoc, mul_assoc i, inv_mul_cancel_left]
    exact mul_mem_mul (mul_mem_mul (sub hi) dB) hm

#print axioms coset_directions
#print axioms no_abelian_cover

end Kourovka.«20.12»
