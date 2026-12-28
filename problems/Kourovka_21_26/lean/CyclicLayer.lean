import Matched

/-!
# Arbitrary powers of A5 over cyclic minimal 2-intersections

In this setting the lift allows literal minimal subgroups at every prime.
Cyclicity of the 2-minima passes to the extension, so the argument iterates.
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

/- ## Two inner cells with trivial outer stabilizers -/

section TwoLetters

open SylowPower

def letterTwo (t : Bool) : AltFive :=
  if t then MulAut.conjNormal ((Equiv.swap 0 1) : SymFive) markerChange else markerChange

set_option maxHeartbeats 1800000 in
theorem letter_free (t : Bool) : freeCell sylowEight (letterTwo t).val := by
  have test : ∀ (e : Bool) (a b : Klein × Bool),
      (∀ i : Five, (realize a * (letterTwo e).val) i = ((letterTwo e).val * realize b) i) →
      ∀ i : Five, realize a i = i := by decide
  apply (eq_bot_iff_forall _).mpr
  rintro p ⟨hp,q,hq,he⟩
  obtain ⟨a,rfl⟩ := centralizer_cases (mem_centralizer_singleton_iff.mp hp)
  obtain ⟨b,rfl⟩ := centralizer_cases (mem_centralizer_singleton_iff.mp hq)
  apply Equiv.Perm.ext
  apply test t a b
  exact Equiv.Perm.ext_iff.mp (mul_inv_eq_iff_eq_mul.mp
    (show (letterTwo t).val * realize b * (letterTwo t).val⁻¹ = realize a from he)).symm

set_option maxHeartbeats 1600000 in
theorem letter_apart {p q : SymFive} {s t : Bool} (hp : p ∈ insertFour.range.map AltFive.subtype)
    (hq : q ∈ Eight) (he : p * (letterTwo s).val = (letterTwo t).val * q) : s = t := by
  have test : ∀ (i j : Bool) (a : Klein) (b : Klein × Bool),
      (∀ x : Five, (invol a * (letterTwo i).val) x = ((letterTwo j).val * realize b) x) →
      i = j := by decide
  obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := centralizer_cases (mem_centralizer_singleton_iff.mp hq)
  exact test s t a b (Equiv.Perm.ext_iff.mp he)

theorem inner_free {t : AltFive} (hf : freeCell sylowEight t.val) :
    freeCell baseSylow t := by
  apply (eq_bot_iff_forall _).mpr
  rintro x ⟨hx,y,hy,he⟩
  have h {z : AltFive} (hz : z ∈ baseSylow.toSubgroup) : z.val ∈ sylowEight.toSubgroup := by
    obtain ⟨u,rfl⟩ : z ∈ insertFour.range := hz
    exact invol_mem _
  exact Subtype.ext ((eq_bot_iff_forall _).mp hf x.val
    ⟨h hx,y.val,h hy,congrArg Subtype.val he⟩)

theorem move_free {s t : AltFive} (hs : freeCell sylowEight s.val)
    (h : sameCell baseSylow s t) : freeCell sylowEight t.val := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨x,rfl⟩ : a ∈ insertFour.range := ha
  obtain ⟨y,rfl⟩ : b ∈ insertFour.range := hb
  have he : invol y • sylowEight = sylowEight :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer (invol_mem y))
  change freeCell sylowEight (invol x * s.val * invol y)
  rw [freeCell,mul_smul,he]
  exact freeCell_translate sylowEight hs (le_normalizer (invol_mem _))

end TwoLetters

/- ## A common projection on the two-cell words -/

section LetterTrace

open SylowPower
variable {G Q I : Type} [Group G] [Group Q] {f : G →* Q}
  {J : Subgroup Q} {P : Sylow 2 G} {e : (I → AltFive) ≃* f.ker} {w : G → I → SymFive}

theorem chain_two [Finite Q] [IsCyclic J] (hp : IsPGroup 2 J)
    {A B : Subgroup Q} (ha : A ≤ J) (hb : B ≤ J) : A ≤ B ∨ B ≤ A := by
  let X := A.subgroupOf J
  let Y := B.subgroupOf J
  obtain ⟨a,he⟩ := (hp.to_subgroup X).exists_card_eq
  obtain ⟨b,hf⟩ := (hp.to_subgroup Y).exists_card_eq
  rcases le_total a b with h|h
  · have hs : X ≤ Y := IsCyclic.subgroup_le_iff_card_dvd.mpr (by
      rw [he,hf]
      exact pow_dvd_pow 2 h)
    exact Or.inl fun x hx => hs (show (⟨x,ha hx⟩ : J) ∈ X from hx)
  have hs : Y ≤ X := IsCyclic.subgroup_le_iff_card_dvd.mpr (by
    rw [hf,he]
    exact pow_dvd_pow 2 h)
  exact Or.inr fun x hx => hs (show (⟨x,hb hx⟩ : J) ∈ Y from hx)

def wordImage (e : (I → AltFive) ≃* f.ker) (P : Sylow 2 G) (J : Subgroup Q)
    (t : I → AltFive) :=
  (hit P P (productMap e t) ⊓ J.comap f).map f

theorem least_word [Finite Q] [IsCyclic J] (e : (I → AltFive) ≃* f.ker)
    (P : Sylow 2 G) (hp : IsPGroup 2 J) :
    ∃ d : I → Bool, ∀ c : I → Bool, wordImage e P J (letterTwo ∘ d) ≤
      wordImage e P J (letterTwo ∘ c) := by
  let F (c : I → Bool) := wordImage e P J (letterTwo ∘ c)
  have hle (c) : F c ≤ J := by
    rintro _ ⟨g,hg,rfl⟩
    exact hg.2
  obtain ⟨M,-,hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ Set.range F)
    (F (fun _ => false)) ⟨_,rfl⟩
  obtain ⟨d,rfl⟩ := hm.1
  exact ⟨d,fun c => (chain_two hp (hle d) (hle c)).elim id (hm.2 ⟨c,rfl⟩)⟩

theorem word_preserved (hh : (productFour e).range ≤ P.toSubgroup)
    {a b : I → AltFive} (hs : ∀ i, sameCell baseSylow (a i) (b i)) :
    wordImage e P J b ≤ wordImage e P J a := by
  obtain ⟨u,hu,hk,he⟩ := product_cell e P hh hs
  rintro _ ⟨x,hx,rfl⟩
  have hm := hx.1
  rw [he] at hm
  obtain ⟨z,hz,rfl⟩ := (hit_mul_iff P P hu).mp hm
  have hz' : f (u*z*u⁻¹) = f z := by
    rw [map_mul,map_mul,map_inv,show f u = 1 from hk,one_mul,inv_one,mul_one]
  exact ⟨z,⟨hz,show f z ∈ J from hz' ▸ (show f (u*z*u⁻¹) ∈ J from hx.2)⟩,hz'.symm⟩

variable [DecidableEq I] [MulAction G I]
  (h : frame_rule (MonoidHom.id G) f.ker e w)
  (hw : ∀ g ∈ P.toSubgroup, ∀ i : I, w g i ∈ Eight)

include h hw

theorem coefficient_comparison {g : G} {t : I → AltFive}
    (hg : g ∈ hit P P (productMap e t)) (i : I) :
    ∃ b ∈ Eight, w g i * (t i).val = (t (g • i)).val * b := by
  have H (x) (hx : x ∈ P.toSubgroup) (j : I) :
      (1 : SymFive)⁻¹ * w x j * 1 ∈ sylowEight.toSubgroup := by
    rw [inv_one,one_mul,mul_one]
    exact hw x hx j
  obtain ⟨b,hb,he⟩ := common_equation h P sylowEight (fun _ => 1) H hg i
  exact ⟨b,hb,by simpa [SylowPower.gauge] using he⟩

theorem flat_coefficient {g : G}
    (hg : g ∈ hit P P (productMap e (fun _ => letterTwo false))) (i : I) : w g i = 1 := by
  obtain ⟨b,hb,he⟩ := coefficient_comparison h hw hg i
  exact (freeCell_equation sylowEight (letter_free false) (hw g hg.1 i) hb he).1

omit hw in
theorem lift_permutation {x y : G} (he : f x = f y) (i : I) :
    x • i = y • i ∧ ∃ a : AltFive, w x i = a.val * w y i := by
  have hxy : x*y⁻¹ ∈ f.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  rw [← productMap_range e] at hxy
  obtain ⟨u,hu⟩ := hxy
  rw [show x = productMap e u * y from (eq_mul_inv_iff_mul_eq.mp hu).symm,
    mul_smul,frame_mul h,(frame_inside h u _).1,(frame_inside h u _).2]
  exact ⟨rfl,_,rfl⟩

/-- A common projection across all binary words acts trivially on the
positions. Compare a constant word with one altered at a single place. -/
theorem projection_fixes {g : G} (hc : ∀ d : I → Bool,
    f g ∈ wordImage e P J (letterTwo ∘ d)) (i : I) : g • i = i := by
  obtain ⟨z,hz,he⟩ := hc fun _ => false
  have hwz := flat_coefficient h hw hz.1 i
  let d := fun j : I => decide (j=i)
  obtain ⟨x,hx,hxg⟩ := hc d
  obtain ⟨a,ha⟩ := (lift_permutation h (hxg.trans he.symm) i).2
  rw [hwz,mul_one] at ha
  have hev : w x i ∈ AltFive := ha.symm ▸ a.property
  obtain ⟨s,hs⟩ := even_eight (hw x hx.1.1 i) hev
  have hmem : w x i ∈ insertFour.range.map AltFive.subtype := ⟨_,⟨s,rfl⟩,hs⟩
  obtain ⟨b,hb,hbe⟩ := coefficient_comparison h hw hx.1 i
  have hd : d i = d (x • i) := letter_apart hmem hb hbe
  rw [(lift_permutation h hxg i).1] at hd
  simpa [d] using hd.symm

theorem choose_letters [Finite Q] [Finite I] (hp : IsPGroup 2 J)
    (hc : Subsingleton I ∨ IsCyclic J)
    (hh : (productFour e).range ≤ P.toSubgroup) :
    ∃ v : I → AltFive, (∀ i, freeCell baseSylow (v i)) ∧
      ∀ t : I → AltFive, (∀ i, sameCell baseSylow (v i) (t i)) →
        ∀ g ∈ hit P P (productMap e t), f g ∈ J → ∀ u : I → AltFive, Commute g (productMap e u) := by
  have choice : ∃ d : I → Bool, Subsingleton I ∨
      ∀ c : I → Bool, wordImage e P J (letterTwo ∘ d) ≤ wordImage e P J (letterTwo ∘ c) := by
    rcases hc with hs|hs
    · exact ⟨fun _ => false,Or.inl hs⟩
    obtain ⟨d,hd⟩ := least_word e P hp
    exact ⟨d,Or.inr hd⟩
  obtain ⟨d,hd⟩ := choice
  refine ⟨letterTwo ∘ d,fun i => inner_free (letter_free _),?_⟩
  intro t ht g hg hj
  have fix (i : I) : g • i = i := by
    rcases hd with hs|hs
    · exact Subsingleton.elim _ _
    exact projection_fixes h hw (fun c => hs c (word_preserved hh ht ⟨g,⟨hg,hj⟩,rfl⟩)) i
  refine frame_centralizes h fix fun i => ?_
  obtain ⟨b,hb,he⟩ := coefficient_comparison h hw hg i
  rw [fix i] at he
  exact (freeCell_equation sylowEight (move_free (letter_free _) (ht i)) (hw g hg.1 i) hb he).1

end LetterTrace

/- ## Literal prescription across alternating powers with cyclic 2-shadows -/

section CyclicStep

open SylowPower
variable {G Q I ι : Type} [Group G] [Group Q] {f : G →* Q}
  {pr : ι → ℕ} {p : ℕ}

def cyclicAtTwo (Q : Type) [Group Q] :=
  ∀ P R : Sylow 2 Q, ∀ M, Minimal (· ∈ Set.range (hit P R)) M → IsCyclic M

theorem cyclic_sylows (h : ∀ P : Sylow 2 Q, IsCyclic P.toSubgroup) : cyclicAtTwo Q := by
  intro P R M hm
  obtain ⟨x,rfl⟩ := hm.1
  have : IsCyclic P.toSubgroup := h P
  exact Subgroup.isCyclic_of_le (show hit P R x ≤ P.toSubgroup from inf_le_left)

theorem cyclic_active (h : IsCyclic (active 2 Q)) : cyclicAtTwo Q := by
  intro P R M hm
  exact Subgroup.isCyclic_of_le (minimal_le_active P R hm)

theorem centered_word (e : (I → AltFive) ≃* f.ker) (P R : Sylow p G)
    {x : G} {k : I → AltFive}
    (hk : ∀ t, hit P R (productMap e t * x) =
      hit P P (productMap e (t*k)) ⊓ (shadow f P R x).comap f)
    (t : I → AltFive)
    (ht : ∀ g ∈ hit P P (productMap e (t*k)), f g ∈ shadow f P R x →
      ∀ u, Commute g (productMap e u)) (b : f.ker) :
    hit P R (productMap e t * x) ≤ hit P R (b.val * x) := by
  obtain ⟨r,rfl⟩ := e.surjective b
  change _ ≤ hit P R (productMap e r * x)
  rw [hk,hk]
  intro g hg
  have hc := ht g hg.1 hg.2 (r*k)
  refine ⟨⟨hg.1.1,g,hg.1.1,?_⟩,hg.2⟩
  change productMap e (r*k) * g * (productMap e (r*k))⁻¹ = g
  rw [← hc.eq,mul_inv_cancel_right]

variable [Finite G] [Finite I] [∀ i, Fact (pr i).Prime]

theorem cyclic_shadow (hf : Function.Surjective f) (h : cyclicAtTwo Q)
    (P R : Sylow 2 G) (x : G)
    (hm : Minimal (· ∈ Set.range (shadow f P R)) (shadow f P R x)) :
    IsCyclic (shadow f P R x) := by
  apply h (P.mapSurjective hf) (R.mapSurjective hf)
  refine ⟨⟨_,(shadow_eq_hit f hf _ _ x).symm⟩,?_⟩
  rintro _ ⟨q,rfl⟩ hq
  obtain ⟨v,rfl⟩ := hf q
  rw [← shadow_eq_hit] at hq ⊢
  exact hm.2 ⟨v,rfl⟩ hq

theorem cyclic_five_step (hf : Function.Surjective f) (iso : (I → AltFive) ≃* f.ker)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) (ho : OddComm pr Q)
    (hc : Subsingleton I ∨ cyclicAtTwo Q) : exactStep f (prependTwo pr) := by
  classical
  have : Finite Q := Finite.of_surjective f hf
  intro P R x hx b
  let T : Sylow 2 G := P none
  let S : Sylow 2 G := R none
  obtain ⟨_,e,w,h,hw⟩ := normalized_coordinates (MonoidHom.id G) f.ker iso _ T.isPGroup
  have hh := four_contained h T _ (Subgroup.map_id _) hw
  have hp : IsPGroup 2 (shadow f T S x) := (T.isPGroup.map f).to_inf_left
  obtain ⟨v,hv,h2⟩ := choose_letters h hw hp
    (hc.imp_right (fun ht => cyclic_shadow hf ht T S x (hx none))) hh
  obtain ⟨m,hm⟩ := aligned_word f T S x e
  let X (i : ι) : Sylow (pr i) G := P (some i)
  let Y (i : ι) : Sylow (pr i) G := R (some i)
  choose k hk using fun j => aligned_word f (X j) (Y j) x e
  obtain ⟨t,hc',ht⟩ := regular_coordinates h hi hn (regular_palette hi hn) ho X
    (fun j => m⁻¹ * k j) v hv
  let z := t*m⁻¹
  refine ⟨e z,fun i => ?_⟩
  cases i with
  | none =>
    apply centered_word e T S hm z _ (b none)
    rw [show z*m=t from inv_mul_cancel_right _ _]
    exact h2 t hc'
  | some j =>
    apply centered_word e (X j) (Y j) (hk j) z _ (b (some j))
    intro g hg hq
    exact ht j g (by rw [← mul_assoc]; exact hg)
      (shadow_active hf (X j) (Y j) x (hx (some j)) hq)

theorem central_two (hf : Function.Surjective f) (iso : (I → AltFive) ≃* f.ker)
    (hc : Subsingleton I ∨ cyclicAtTwo Q) :
    active 2 G ≤ centralizer (f.ker : Set G) := by
  classical
  have : Finite Q := Finite.of_surjective _ hf
  apply normalClosure_le_normal
  rintro g ⟨P,R,M,hm,hg⟩
  obtain ⟨x,rfl⟩ := hm.1
  obtain ⟨y,hy,-,hyx⟩ := minimal_shadow_lift f P R x
  obtain ⟨_,e,w,h,hw⟩ := normalized_coordinates (MonoidHom.id G) f.ker iso _ P.isPGroup
  have hh := four_contained h P _ (Subgroup.map_id _) hw
  have hp : IsPGroup 2 (shadow f P R y) := (P.isPGroup.map f).to_inf_left
  obtain ⟨v,-,h2⟩ := choose_letters h hw hp
    (hc.imp_right (fun ht => cyclic_shadow hf ht P R y hy)) hh
  obtain ⟨m,hk⟩ := aligned_word f P R y e
  let t := v*m⁻¹
  have ht : ∀ z ∈ hit P P (productMap e (t*m)), f z ∈ shadow f P R y →
      ∀ u, Commute z (productMap e u) := by
    rw [show t*m=v from inv_mul_cancel_right _ _]
    exact h2 v (fun i => ⟨1,one_mem _,1,one_mem _,by rw [one_mul,mul_one]⟩)
  have hle := centered_word e P R hk t ht 1
  rw [Subgroup.coe_one,one_mul] at hle
  have hmem := hm.2 ⟨_,rfl⟩ (hle.trans hyx) hg
  rw [hk] at hmem
  apply mem_centralizer_iff.mpr
  intro z hz
  rw [← productMap_range e] at hz
  obtain ⟨u,rfl⟩ := hz
  exact (ht g hmem.1 hmem.2 u).symm.eq

theorem central_every [Fact p.Prime] (hf : Function.Surjective f)
    (iso : (I → AltFive) ≃* f.ker) (hc : Subsingleton I ∨ cyclicAtTwo Q) :
    active p G ≤ centralizer (f.ker : Set G) := by
  by_cases he : p = 2
  · subst p
    exact central_two hf iso hc
  exact five_active he iso

theorem commute_every (hf : Function.Surjective f) (iso : (I → AltFive) ≃* f.ker)
    (hc : Subsingleton I ∨ cyclicAtTwo Q) (ho : OddComm pr Q) : OddComm pr G := by
  intro i j hij x hx y hy
  have hx' := central_every (p:=pr i) hf iso hc hx
  have hy' := central_every (p:=pr j) hf iso hc hy
  have h := ho hij _ (map_active_le f hf ⟨x,hx,rfl⟩) _ (map_active_le f hf ⟨y,hy,rfl⟩)
  apply mul_inv_eq_one.mp
  apply five_center iso
  · rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,h.eq,mul_inv_cancel]
  exact mul_mem (mul_mem hx' hy') (inv_mem (mul_mem hy' hx'))

theorem cyclic_pass (hf : Function.Surjective f) (e : (I → AltFive) ≃* f.ker)
    (hc : cyclicAtTwo Q) : cyclicAtTwo G := by
  intro P R M hm
  obtain ⟨x,rfl⟩ := hm.1
  obtain ⟨B,hb,hle,-⟩ := project_minimal f hf P R hm
  have : IsCyclic B := hc _ _ B hb
  let g := (f.comp (hit P R x).subtype).codRestrict B
    (fun z => hle ⟨z.val,z.property,rfl⟩)
  apply isCyclic_of_injective g
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine (eq_bot_iff_forall _).mpr fun z hz => Subtype.ext ?_
  apply five_center e
  · exact congrArg Subtype.val (show g z = 1 from hz)
  exact central_two hf e (Or.inr hc) (minimal_le_active P R hm z.property)

end CyclicStep

/- ## Iterating the exact alternating step -/

section FiveChain

open SylowPower
variable {G Q I ι : Type} [Group G] [Group Q] {f : G →* Q}
  {pr : ι → ℕ} {p : ℕ}

/-- A composite of epimorphisms with kernels finite direct powers of
the alternating group of degree five. -/
inductive alternatingOver (Q : Type) [Group Q] : ∀ {H : Type} [Group H], (H →* Q) → Prop
  | base : alternatingOver Q (MonoidHom.id Q)
  | step {H K I : Type} [Group H] [Group K] [Finite I] {u : K →* Q}
      (g : H →* K) (hg : Function.Surjective g)
      (e : (I → AltFive) ≃* g.ker) (h : alternatingOver Q u) :
        alternatingOver Q (u.comp g)

theorem tower_surjective (h : alternatingOver Q f) : Function.Surjective f := by
  induction h with
  | base => exact Function.surjective_id
  | step g hg _ _ ih => exact ih.comp hg

theorem one_five [Finite I] (hf : Function.Surjective f) (e : (I → AltFive) ≃* f.ker) :
    alternatingOver Q f := by
  simpa only [MonoidHom.id_comp] using
    (alternatingOver.step f hf e (.base (Q:=Q)))

theorem commute_restrict (h : OddComm (prependTwo pr) G) : OddComm pr G :=
  fun i j hij => h (i:= some i) (j:= some j) (fun h => hij (Option.some.inj h))

theorem tower_cyclic [hG : Finite G] (h : alternatingOver Q f) (hc : cyclicAtTwo Q) :
    cyclicAtTwo G := by
  revert hG
  induction h with
  | base => intro _; exact hc
  | step g hg e _ ih => intro _; exact cyclic_pass hg e (@ih (Finite.of_surjective g hg))

variable [∀ i, Fact (pr i).Prime]

theorem tower_commuting [hG : Finite G] (h : alternatingOver Q f) (hc : cyclicAtTwo Q)
    (ho : OddComm pr Q) : OddComm pr G := by
  revert hG
  induction h with
  | base => intro _; exact ho
  | step g hg e h ih =>
    intro _
    have := Finite.of_surjective g hg
    exact commute_every hg e (Or.inr (tower_cyclic h hc)) (@ih this)

theorem tower_exact [hG : Finite G] (h : alternatingOver Q f) (hc : cyclicAtTwo Q)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) (ho : OddComm pr Q)
    {W : Set Q} (ht : relativeExact Q (prependTwo pr) W) :
    relativeExact G (prependTwo pr) (f ⁻¹' W) := by
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  revert hG
  induction h with
  | base => intro _; exact ht
  | step g hg e h ih =>
    intro _
    have hfin := Finite.of_surjective g hg
    have H := relative_step (f:=g) hg (@ih hfin) (cyclic_five_step hg e hi hn
      (tower_commuting h hc ho) (Or.inr (tower_cyclic h hc)))
    exact H

theorem nilpotent_actives [Finite Q] [Group.IsNilpotent Q] (hi : Function.Injective pr) :
    OddComm pr Q := by
  apply commute_cores hi
  intro i
  let P : Sylow (pr i) Q := default
  apply core_iff.mpr
  refine ⟨P,P,?_⟩
  rw [hit,one_smul,inf_idem]
  infer_instance

theorem nilpotent_literal [Finite Q] [Group.IsNilpotent Q] :
    relativeExact Q pr ({1} : Set Q) := by
  intro P R t
  refine ⟨1,rfl,fun i => ?_⟩
  let := Sylow.unique_of_normal (P i) inferInstance
  rw [hit,hit,Subsingleton.elim ((1:Q) • R i) (t i • R i)]

theorem nilpotent_five_chain [Finite G] [Group.IsNilpotent Q]
    (h : alternatingOver Q f) (hc : ∀ P : Sylow 2 Q, IsCyclic P.toSubgroup)
    (hi : Function.Injective pr) (hn : ∀ i, pr i ≠ 2) :
    OddComm (prependTwo pr) G ∧ relativeExact G (prependTwo pr) (f.ker : Set G) := by
  have : Finite Q := Finite.of_surjective _ (tower_surjective h)
  have : ∀ i, Fact (prependTwo pr i).Prime := prepend_primes
  exact ⟨tower_commuting h (cyclic_sylows hc) (nilpotent_actives (prepend_injective hi hn)),
    tower_exact h (cyclic_sylows hc) hi hn (nilpotent_actives hi) nilpotent_literal⟩

end FiveChain

end SylowAssembly

#print axioms SylowAssembly.letter_free
#print axioms SylowAssembly.letter_apart
#print axioms SylowAssembly.inner_free
#print axioms SylowAssembly.move_free
#print axioms SylowAssembly.chain_two
#print axioms SylowAssembly.least_word
#print axioms SylowAssembly.word_preserved
#print axioms SylowAssembly.coefficient_comparison
#print axioms SylowAssembly.flat_coefficient
#print axioms SylowAssembly.lift_permutation
#print axioms SylowAssembly.projection_fixes
#print axioms SylowAssembly.choose_letters
#print axioms SylowAssembly.cyclic_sylows
#print axioms SylowAssembly.cyclic_active
#print axioms SylowAssembly.centered_word
#print axioms SylowAssembly.cyclic_shadow
#print axioms SylowAssembly.cyclic_five_step
#print axioms SylowAssembly.central_two
#print axioms SylowAssembly.central_every
#print axioms SylowAssembly.commute_every
#print axioms SylowAssembly.cyclic_pass
#print axioms SylowAssembly.tower_surjective
#print axioms SylowAssembly.one_five
#print axioms SylowAssembly.commute_restrict
#print axioms SylowAssembly.tower_cyclic
#print axioms SylowAssembly.tower_commuting
#print axioms SylowAssembly.tower_exact
#print axioms SylowAssembly.nilpotent_actives
#print axioms SylowAssembly.nilpotent_literal
#print axioms SylowAssembly.nilpotent_five_chain
