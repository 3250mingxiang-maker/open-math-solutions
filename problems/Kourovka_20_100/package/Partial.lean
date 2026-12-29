import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
Results toward Kourovka 20.100.

Theorems `identity_or_infinite`, `shared_divisor`, and `spare_arbitrary` hold in
arbitrary groups. Theorem `prime_reduction` reduces the conjecture to `PrimeBlocks`,
which is a hypothesis of that theorem. The last section proves the sufficient
permanent criterion used in the accompanying computations.

The switching argument is adapted from Di and Peng, arXiv:2612.26628, Lemma 2.
The finite cyclic subgroup partition is also used by Ma, arXiv:2611.13582.
-/

namespace Kourovka.«20.100».Partial

section Ordered

variable {G : Type*} [Group G]

/-- Strict comparison by a common positive power. -/
def Below (x y : G) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ i < j ∧ x ^ j = y ^ i

lemma below_trans {x y z : G} (h : Below x y) (h' : Below y z) : Below x z := by
  obtain ⟨i, j, hi, hij, hxy⟩ := h
  obtain ⟨k, l, hk, hkl, hyz⟩ := h'
  refine ⟨k*i, j*l, Nat.mul_pos hk hi, ?_, ?_⟩
  · rw [Nat.mul_comm k i]
    exact Nat.mul_lt_mul_of_lt_of_lt hij hkl
  · rw [pow_mul, hxy, pow_right_comm, hyz, pow_mul]

lemma below_irrefl {x : G} (hx : orderOf x = 0) : ¬ Below x x := by
  rintro ⟨i, j, _, hij, e⟩
  exact hij.ne ((pow_inj_iff_of_orderOf_eq_zero hx).mp e).symm

open scoped Classical in
noncomputable def rank (A : Finset G) (x : G) := (A.filter (fun y => Below y x)).card

lemma rank_lt (A : Finset G) {x y : G} (hx : x ∈ A) (ho : orderOf x = 0)
    (h : Below x y) : rank A x < rank A y := by
  classical
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hzA, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzA, below_trans hzx h⟩
  · intro hs
    exact below_irrefl ho (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hx,h⟩))).2

/-- A finite set of infinite-order elements and possibly the identity admits
any strictly increasing list of positive exponents. -/
theorem infinite_order_list (n : ℕ) (A : Finset G) (hc : A.card = n)
    (ho : ∀ x ∈ A, x = 1 ∨ orderOf x = 0)
    (d : Fin n → ℕ) (hd : StrictMono d) (hp : ∀ i, 0 < d i) :
    ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      Function.Injective fun i => a i ^ d i := by
  classical
  let e : Fin n ≃ (↥A) := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hc)).symm
  let r : Fin n → ℕ := fun i => rank A (e i)
  let a : Fin n → G := fun i => e (Tuple.sort r i)
  have ha : Function.Injective a :=
    Subtype.val_injective.comp (e.injective.comp (Tuple.sort r).injective)
  have hm (i : Fin n) : a i ∈ A := (e (Tuple.sort r i)).property
  have hlt (i j : Fin n) (hij : i < j) : a i ^ d i ≠ a j ^ d j := by
    intro he
    rcases ho (a j) (hm j) with hj | hj
    · rw [hj, one_pow] at he
      rcases ho (a i) (hm i) with hi | hi
      · exact hij.ne (ha (hi.trans hj.symm))
      · exact orderOf_eq_zero_iff'.mp hi (d i) (hp i) he
    · have h : Below (a j) (a i) := ⟨d i, d j, hp i, hd hij, he.symm⟩
      exact (rank_lt A (hm j) hj h).not_ge (Tuple.monotone_sort r hij.le)
  refine ⟨a, ha, hm, ?_⟩
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => hlt j i h he.symm)
    (le_of_not_gt fun h => hlt i j h he)

theorem torsion_free_case (G : Type) [Group G] (hG : ∀ x : G, x ≠ 1 → orderOf x = 0)
    (n : ℕ) (A : Finset G) (hc : A.card = n) :
    ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      Function.Injective fun i => a i ^ (i.val + 1) := by
  exact infinite_order_list n A hc (fun x _ => or_iff_not_imp_left.mpr (hG x))
    (fun i => i.val + 1) (fun _ _ h => Nat.succ_lt_succ h) (fun _ => Nat.succ_pos _)

end Ordered

#print axioms infinite_order_list
#print axioms torsion_free_case

end Kourovka.«20.100».Partial

/-!
A multiplicative form of the spare-position argument of Di and Peng,
arXiv:2612.26628, Lemma 2. Reachability replaces explicit path enumeration.
-/

namespace Kourovka.«20.100».Partial

open Relation

variable {ι H : Type*}

private lemma cut {S : Finset ι} {p : ι → H} (q : ι → H)
    (ip : Set.InjOn p S) {s t : H} (hs : ∀ i ∈ S, p i ≠ s)
    (ht : ∀ i ∈ S, p i ≠ t) (hst : s ≠ t) :
    ∃ P : H → Prop, P s ∧ ¬P t ∧
      (∀ i ∈ S, P (p i) ↔ P (q i)) ∧ (∀ u, P u → u = s ∨ ∃ i ∈ S, p i = u) := by
  let R : H → H → Prop := fun u v => ∃ i ∈ S, p i = u ∧ q i = v
  let P := fun u => ReflTransGen R u s
  have step (u) (hu : P u) : u = s ∨ ∃ i ∈ S, p i = u ∧ P (q i) := by
    rcases hu.cases_head with he | ⟨v, ⟨i, hi, hpi, hqi⟩, hv⟩
    · exact Or.inl he
    · exact Or.inr ⟨i, hi, hpi, hqi.symm ▸ hv⟩
  refine ⟨P, .refl, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i,hi,he,_⟩ := (step t h).resolve_left hst.symm
    exact ht i hi he
  · intro i hi
    constructor
    · intro h
      obtain ⟨j,hj,he,hq⟩ := (step _ h).resolve_left (hs i hi)
      exact ip hj hi he ▸ hq
    · intro h
      exact ReflTransGen.head (show R (p i) (q i) from ⟨i,hi,rfl,rfl⟩) h
  · intro u hu
    exact (step u hu).imp_right fun ⟨i,hi,hpi,_⟩ => ⟨i,hi,hpi⟩

lemma flip_inj {S : Finset ι} {p q : ι → H} (P : H → Prop) [DecidablePred P]
    (ip : Set.InjOn p S) (iq : Set.InjOn q S)
    (hP : ∀ i ∈ S, P (p i) ↔ P (q i)) :
    Set.InjOn (fun i => if P (p i) then q i else p i) (↑S) := by
  intro i hi j hj h
  dsimp at h
  split_ifs at h with h1 h2 h3
  · exact iq hi hj h
  · exact (h2 (h ▸ (hP i hi).mp h1)).elim
  · exact (h1 (h.symm ▸ (hP j hj).mp h3)).elim
  · exact ip hi hj h

variable [CommGroup H]

private lemma reflect {S : Finset ι} {I : Finset H} (a : ι → H)
    {p : ι → H} (hp : ∀ i ∈ S, p i ∈ I) (ip : Set.InjOn p S)
    (iy : Set.InjOn (fun i => p i * a i) (↑S))
    {s t : H} (hsI : s ∈ I) (hs : ∀ i ∈ S, p i ≠ s)
    (ht : ∀ i ∈ S, p i ≠ t) (hst : s ≠ t) (z : H) :
    ∃ f : ι → H, (∀ i ∈ S, f i ∈ I) ∧ Set.InjOn f S ∧
      Set.InjOn (fun i => f i * a i) (↑S) ∧
      (∀ i ∈ S, f i ≠ t) ∧ (∀ i ∈ S, f i * a i ≠ z) := by
  classical
  let c := s * z
  let q : ι → H := fun i => c / (p i * a i)
  have iq : Set.InjOn q S := by
    intro i hi j hj he
    exact iy hi hj (div_right_inj.mp he)
  obtain ⟨P, hPs, hPt, hP, hcut⟩ := cut q ip hs ht hst
  let f : ι → H := fun i => if P (p i) then q i else p i
  let g : ι → H := fun i => if P (q i) then p i else q i
  have ig : Set.InjOn g S := flip_inj P iq ip (fun i hi => (hP i hi).symm)
  have hfg (i) (hi : i ∈ S) : c / (f i * a i) = g i := by
    dsimp [f,g]
    rw [hP i hi]
    split_ifs
    · simp [q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    · rfl
  refine ⟨f, ?_, flip_inj P ip iq hP, ?_, ?_, ?_⟩
  · intro i hi
    dsimp [f]
    split_ifs with he
    · rcases hcut _ ((hP i hi).mp he) with h | ⟨j,hj,h⟩
      · exact h.symm ▸ hsI
      · exact h ▸ hp j hj
    · exact hp i hi
  · intro i hi j hj he
    apply ig hi hj
    rw [← hfg i hi, ← hfg j hj, show f i * a i = f j * a j from he]
  · intro i hi
    dsimp [f]
    split_ifs with h
    · exact fun e => hPt (e ▸ (hP i hi).mp h)
    · exact ht i hi
  · intro i hi he
    have h : g i = s := by rw [← hfg i hi, he, show c = s * z from rfl, mul_div_cancel_right]
    dsimp [g] at h
    split_ifs at h with hq
    · exact hs i hi h
    · exact hq (h.symm ▸ hPs)

/-- With at least one spare position, arbitrary labels can be assigned with distinct
products. The ambient commutative group can be infinite, and labels may repeat. -/
theorem spare_position (S : Finset ι) (I : Finset H) (a : ι → H) (h : S.card < I.card) :
    ∃ p : ι → H, (∀ i ∈ S, p i ∈ I) ∧ Set.InjOn p S ∧
      Set.InjOn (fun i => p i * a i) (↑S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert x S hx ih =>
    rw [Finset.card_insert_of_notMem hx] at h
    obtain ⟨p, hp, ip, iy⟩ := ih (by omega)
    have hsub : S.image p ⊆ I := Finset.image_subset_iff.mpr hp
    have htwo : 1 < (I \ S.image p).card := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn ip]
      omega
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp htwo
    simp only [Finset.mem_sdiff, Finset.mem_image, not_exists, not_and] at hs ht
    obtain ⟨f,hf,ifn,ifo,hft,hfz⟩ :=
      reflect a hp ip iy hs.1 hs.2 ht.2 hst (t * a x)
    let w : ι → H := Function.update f x t
    have wx : w x = t := Function.update_self ..
    have wo (i) (hi : i ∈ S) : w i = f i :=
      Function.update_of_ne (show i ≠ x from fun he => hx (he ▸ hi)) ..
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact wx.symm ▸ ht.1
      · exact (wo i hi).symm ▸ hf i hi
    · rw [Finset.coe_insert, Set.injOn_insert (show x ∉ (↑S : Set ι) from hx)]
      constructor
      · intro i hi j hj he
        rw [wo i hi, wo j hj] at he
        exact ifn hi hj he
      · rintro ⟨i,hi,he⟩
        rw [wo i hi, wx] at he
        exact hft i hi he
    · rw [Finset.coe_insert, Set.injOn_insert (show x ∉ (↑S : Set ι) from hx)]
      constructor
      · intro i hi j hj he
        dsimp at he
        rw [wo i hi, wo j hj] at he
        exact ifo hi hj he
      · rintro ⟨i,hi,he⟩
        dsimp at he
        rw [wo i hi, wx] at he
        exact hfz i hi he

#print axioms spare_position

section Lift

variable {F P W : Type*}

/-- If all projected products agree only trivially off x, a second label in
the same projection fiber allows one to repair the only possible collision. -/
private lemma repair (b : P → H) (a : F → H) (op : P → F → W) (A : Finset F)
    (p : F → P) {x y : F} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (heq : a x = a y)
    (hi : Set.InjOn (fun i => b (p i)) (↑A)) (hxy : op (p x) x ≠ op (p x) y)
    (hp : ∀ i ∈ A, ∀ j ∈ A, ∀ u ∈ A, ∀ v ∈ A, op (p i) u = op (p j) v →
      b (p i) * a u = b (p j) * a v)
    (hg : ∀ i ∈ A, i ≠ x → ∀ j ∈ A, j ≠ x →
      b (p i) * a i = b (p j) * a j → i = j) :
    ∃ e : Equiv.Perm F, (∀ i ∈ A, e i ∈ A) ∧ (∀ i, e (e i) = i) ∧
      Set.InjOn (fun i => op (p i) (e i)) (↑A) := by
  classical
  have finish (e : Equiv.Perm F) (he : ∀ i, a (e i) = a i)
      (hm : ∀ i ∈ A, e i ∈ A) (hsep : ∀ i ∈ A, i ≠ x → op (p i) (e i) ≠ op (p x) (e x)) :
      Set.InjOn (fun i => op (p i) (e i)) (↑A) := by
    intro i hia j hja h
    by_cases hi' : i = x
    · subst i
      exact (by_contra fun hne' => hsep j hja (Ne.symm hne') h.symm)
    by_cases hj' : j = x
    · subst j
      exact (hsep i hia hi' h).elim
    apply hg i hia hi' j hja hj'
    simpa only [he] using hp i hia j hja _ (hm i hia) _ (hm j hja) h
  by_cases hsep : ∀ i ∈ A, i ≠ x → op (p i) i ≠ op (p x) x
  · exact ⟨Equiv.refl F, fun _ h => h, fun _ => rfl, finish _ (fun _ => rfl) (fun _ h => h) hsep⟩
  push Not at hsep
  obtain ⟨j,hj,hjx,hc⟩ := hsep
  let e := Equiv.swap x y
  have hm (i) (hia : i ∈ A) : e i ∈ A := by
    rw [show e = Equiv.swap x y from rfl, Equiv.swap_apply_def]
    split_ifs <;> assumption
  have he (i) : a (e i) = a i := by
    by_cases hix : i = x
    · subst i
      simpa [e] using heq.symm
    by_cases hiy : i = y
    · subst i
      simpa [e] using heq
    rw [show e = Equiv.swap x y from rfl, Equiv.swap_apply_of_ne_of_ne hix hiy]
  refine ⟨e, hm, Equiv.swap_apply_self x y, finish _ he hm ?_⟩
  intro i hia hix hbad
  have hjp := hp j hj x hx j hj x hx hc
  have hip : b (p i) * a i = b (p x) * a x := by
    simpa only [he] using hp i hia x hx _ (hm i hia) _ (hm x hx) hbad
  have hiy : i ≠ y := by
    intro h
    rw [h, ← heq] at hip
    exact hne (hi hx hy (mul_right_cancel hip).symm)
  have hij := hg i hia hix j hj hjx (hip.trans hjp.symm)
  rw [show e = Equiv.swap x y from rfl, Equiv.swap_apply_of_ne_of_ne hix hiy,
    Equiv.swap_apply_left, hij, hc] at hbad
  exact hxy hbad

/-- A product model can overestimate collisions. If two labels coincide in the
model but have different actual outputs at each position, we can pair them all. -/
theorem model_pairing [Nonempty P] (b : P → H) (a : F → H) (op : P → F → W)
    (A : Finset F) (I : Finset P) (hc : A.card = I.card)
    (hi : Set.InjOn b I) {x y : F} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (heq : a x = a y) (hxy : ∀ i ∈ I, op i x ≠ op i y)
    (hproj : ∀ i ∈ I, ∀ j ∈ I, ∀ u ∈ A, ∀ v ∈ A, op i u = op j v →
      b i * a u = b j * a v) :
    ∃ f : F → P, (∀ i ∈ A, f i ∈ I) ∧ Set.InjOn f A ∧
        Set.InjOn (fun i => op (f i) i) (↑A) := by
  classical
  let S := A.erase x
  have hs : S.card < I.card := hc ▸ (show S.card < A.card from Finset.card_erase_lt_of_mem hx)
  have hs' : S.card < (I.image b).card := by rwa [Finset.card_image_of_injOn hi]
  obtain ⟨v,hv,iv,ig⟩ := spare_position S (I.image b) a hs'
  have repr (i) (h : i ∈ S) : ∃ u ∈ I, b u = v i := Finset.mem_image.mp (hv i h)
  choose! w hw hwv using repr
  have hsmall : (S.image w).card < I.card := Finset.card_image_le.trans_lt hs
  obtain ⟨t,ht,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  let p := Function.update w x t
  have px : p x = t := Function.update_self ..
  have po (i) (h : i ≠ x) : p i = w i := Function.update_of_ne h ..
  have pm (i) (h : i ∈ A) : p i ∈ I := by
    by_cases hix : i = x
    · rwa [hix, px]
    · rw [po _ hix]
      exact hw i (Finset.mem_erase.mpr ⟨hix,h⟩)
  have pv (i) (h : i ∈ S) : b (p i) = v i := by
    rw [po _ (Finset.mem_erase.mp h).1, hwv i h]
  have ip : Set.InjOn p A := by
    have hu : (↑A : Set F) = insert x (↑S : Set F) := by
      rw [← Finset.coe_insert, Finset.insert_erase hx]
    rw [hu, Set.injOn_insert (show x ∉ (↑S : Set F) from Finset.notMem_erase _ _)]
    constructor
    · intro i hia j hja h
      exact iv hia hja ((pv i hia).symm.trans ((congrArg b h).trans (pv j hja)))
    · rintro ⟨i,hi',h⟩
      rw [px, po i (Finset.mem_erase.mp hi').1] at h
      exact hout (Finset.mem_image.mpr ⟨i,hi',h⟩)
  have ipπ : Set.InjOn (fun i => b (p i)) (↑A) := by
    intro i hia j hja h
    exact ip hia hja (hi (pm i hia) (pm j hja) h)
  have hg : ∀ i ∈ A, i ≠ x → ∀ j ∈ A, j ≠ x →
      b (p i) * a i = b (p j) * a j → i = j := by
    intro i hia hix j hja hjx h
    have his : i ∈ S := Finset.mem_erase.mpr ⟨hix,hia⟩
    have hjs : j ∈ S := Finset.mem_erase.mpr ⟨hjx,hja⟩
    rw [pv i his, pv j hjs] at h
    exact ig his hjs h
  obtain ⟨e,em,ee,ei⟩ := repair b a op A p hx hy hne heq ipπ (hxy _ (pm x hx))
    (fun i h j h' => hproj _ (pm i h) _ (pm j h')) hg
  refine ⟨fun i => p (e i), fun i h => pm _ (em i h), ?_, ?_⟩
  · intro i hia j hja h
    exact e.injective (ip (em i hia) (em j hja) h)
  · intro i hia j hja h
    apply e.injective
    apply ei (em i hia) (em j hja)
    simpa only [ee] using h

/-- For two sets of equal size in an abelian group, if a homomorphism separates
the positions and identifies two labels, a full distinct-product pairing exists. -/
theorem repeated_projection [CommGroup F] (π : F →* H) (A I : Finset F)
    (hc : A.card = I.card) (hi : Set.InjOn π I) {x y : F} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (heq : π x = π y) :
    ∃ f : F → F, (∀ i ∈ A, f i ∈ I) ∧ Set.InjOn f A ∧
        Set.InjOn (fun i => f i * i) (↑A) := by
  refine model_pairing π π (· * ·) A I hc hi hx hy hne heq
    (fun _ _ he => hne (mul_left_cancel he)) ?_
  intro i _ j _ u _ v _ he
  simpa only [map_mul] using congrArg π he

#print axioms model_pairing
#print axioms repeated_projection

end Lift

end Kourovka.«20.100».Partial

namespace Kourovka.«20.100».Partial

section Blocks

variable {G : Type*} [Group G] {n : ℕ}

def Same (x y : G) : Prop := ∃ r s : ℕ, x ^ r = y ∧ y ^ s = x

lemma Same.refl (x : G) : Same x x := ⟨1, 1, pow_one x, pow_one x⟩

lemma Same.symm {x y : G} (h : Same x y) : Same y x := by
  obtain ⟨r,s,e,f⟩ := h
  exact ⟨s,r,f,e⟩

lemma Same.trans {x y z : G} (h : Same x y) (h' : Same y z) : Same x z := by
  obtain ⟨r,s,e,f⟩ := h
  obtain ⟨u,v,a,b⟩ := h'
  exact ⟨r*u,v*s,by rw [pow_mul,e,a],by rw [pow_mul,b,f]⟩

lemma Same.ord {x y : G} (h : Same x y) : orderOf x = orderOf y := by
  obtain ⟨r,s,e,f⟩ := h
  have h₁ := orderOf_pow_dvd (x := x) r
  have h₂ := orderOf_pow_dvd (x := y) s
  rw [e] at h₁
  rw [f] at h₂
  exact Nat.dvd_antisymm h₂ h₁

lemma Same.unit {x y : G} (h : Same x y) :
    ∃ r : ℕ, x ^ r = y ∧ Nat.Coprime r (orderOf x) := by
  obtain ⟨r,s,e,f⟩ := h
  refine ⟨r,e,Nat.coprime_of_mul_modEq_one s ?_⟩
  exact pow_eq_pow_iff_modEq.mp (show x ^ (r*s) = x ^ 1 by rw [pow_mul,e,f,pow_one])

lemma allowed_coprime (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    {x : G} (hx : orderOf x ≠ 0) {i : ℕ} (hi : 0 < i ∧ i ≤ n) :
    i.Coprime (orderOf x) := by
  by_contra h
  obtain ⟨p,hp,hpi,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  apply hG (x ^ (orderOf x / p))
  rw [orderOf_pow_orderOf_div hx hpx]
  exact ⟨hp.two_le, (Nat.le_of_dvd hi.1 hpi).trans (hi.2.trans (Nat.le_succ _))⟩

lemma same_pow (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    {x : G} (hx : orderOf x ≠ 0) {i : ℕ} (hi : 0 < i ∧ i ≤ n) : Same x (x ^ i) := by
  obtain ⟨j,he⟩ := exists_pow_eq_self_of_coprime (allowed_coprime hG hx hi)
  exact ⟨i,j,rfl,he⟩

lemma same_of_collision (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    {x y : G} (hx : orderOf x ≠ 0) {i j : ℕ}
    (hi : 0 < i ∧ i ≤ n) (hj : 0 < j ∧ j ≤ n) (he : x ^ i = y ^ j) : Same x y := by
  have hy : orderOf y ≠ 0 := by
    intro hy
    apply orderOf_eq_zero_iff'.mp hy (j * orderOf x) (Nat.mul_pos hj.1 (Nat.pos_of_ne_zero hx))
    rw [pow_mul, ← he, pow_right_comm, pow_orderOf_eq_one, one_pow]
  have h := same_pow hG hx hi
  rw [he] at h
  exact h.trans (same_pow hG hy hj).symm

def Assigned (S : Finset G) (I : Finset ℕ) (p : G → ℕ) : Prop :=
  (∀ x ∈ S, p x ∈ I) ∧ Set.InjOn p S ∧ Set.InjOn (fun x => x ^ p x) (↑S)

theorem spare_block (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    {x : G} (hx : 2 ≤ orderOf x) (S : Finset G) (hs : ∀ y ∈ S, Same x y)
    (I : Finset ℕ) (hi : ∀ i ∈ I, 0 < i ∧ i ≤ n) (hc : S.card < I.card) :
    ∃ p, Assigned S I p := by
  classical
  have hb : n < orderOf x := by have := hG x; omega
  have cop (i) (h : i ∈ I) := allowed_coprime hG (x := x) (by omega) (hi i h)
  let u : ℕ → (ZMod (orderOf x))ˣ := fun i =>
    if h : i ∈ I then ZMod.unitOfCoprime i (cop i h) else 1
  have hu (i) (h : i ∈ I) : (u i : ZMod (orderOf x)) = i := by simp [u,h]
  have iu : Set.InjOn u I := by
    intro i hia j hja he
    have e : (i : ZMod (orderOf x)) = j := by rw [← hu i hia, ← hu j hja, he]
    have H := (ZMod.natCast_eq_natCast_iff' ..).mp e
    rwa [Nat.mod_eq_of_lt ((hi i hia).2.trans_lt hb),
      Nat.mod_eq_of_lt ((hi j hja).2.trans_lt hb)] at H
  choose! r hr hr' using (fun y hy => (hs y hy).unit)
  let a : G → (ZMod (orderOf x))ˣ := fun y =>
    if h : y ∈ S then ZMod.unitOfCoprime (r y) (hr' y h) else 1
  have ha (y) (h : y ∈ S) : (a y : ZMod (orderOf x)) = r y := by simp [a,h]
  have hl : S.card < (I.image u).card := by rwa [Finset.card_image_of_injOn iu]
  obtain ⟨v,hv,iv,io⟩ := spare_position S (I.image u) a hl
  choose! p hp hep using (fun y hy => Finset.mem_image.mp (hv y hy))
  refine ⟨p,hp,?_,?_⟩
  · intro y hy z hz he
    exact iv hy hz ((hep y hy).symm.trans ((congrArg u he).trans (hep z hz)))
  · intro y hy z hz he
    change y ^ p y = z ^ p z at he
    have ee : x ^ (r y * p y) = x ^ (r z * p z) := by
      rw [pow_mul, pow_mul, hr y hy, hr z hz, he]
    have hzmod := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_eq_pow_iff_modEq.mp ee)
    apply io hy hz
    apply Units.ext
    change ((v y * a y : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)) = ↑(v z * a z)
    rw [← hep y hy, ← hep z hz, Units.val_mul, Units.val_mul, hu _ (hp y hy),
      hu _ (hp z hz), ha _ hy, ha _ hz, mul_comm, mul_comm _ (r z : ZMod (orderOf x))]
    simpa only [Nat.cast_mul] using hzmod

private lemma assigned_infinite (S : Finset G) (I : Finset ℕ) (hc : S.card = I.card)
    (hi : ∀ i ∈ I, 0 < i) (h : ∀ x ∈ S, x = 1 ∨ orderOf x = 0) :
    ∃ p, Assigned S I p := by
  classical
  let d := I.orderEmbOfFin hc.symm
  have hd (i) : d i ∈ I := I.orderEmbOfFin_mem hc.symm i
  obtain ⟨a,ia,ma,io⟩ := infinite_order_list S.card S rfl h d d.strictMono (fun i => hi _ (hd i))
  have sur := Finset.surjOn_of_injOn_of_card_le (s := Finset.univ) (t := S)
    a (fun i _ => ma i) ia.injOn (by simp)
  have aux (x) (hx : x ∈ S) : ∃ i, a i = x := by
    obtain ⟨i,_,hix⟩ := sur hx
    exact ⟨i,hix⟩
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]
    exact ⟨fun _ => 0, by simp [Assigned]⟩
  let _ : Nonempty (Fin S.card) := ⟨⟨0,Nat.pos_of_ne_zero h0⟩⟩
  choose! b hb using aux
  refine ⟨fun x => d (b x),fun _ _ => hd _,?_,?_⟩
  · intro x hx y hy he
    exact (hb x hx).symm.trans ((congrArg a (d.injective he)).trans (hb y hy))
  · intro x hx y hy he
    have e : a (b x) ^ d (b x) = a (b y) ^ d (b y) := by rw [hb x hx,hb y hy]; exact he
    exact (hb x hx).symm.trans ((congrArg a (io e)).trans (hb y hy))

private lemma combine (S T : Finset G) (I : Finset ℕ) (f g : G → ℕ)
    [DecidableEq G] (hf : Assigned T I f) (hg : Assigned (S \ T) (I \ T.image f) g)
    (sep : ∀ x ∈ T, ∀ y ∈ S \ T, x ^ f x ≠ y ^ g y) :
    ∃ p, Assigned S I p := by
  classical
  have diff (x) (hx : x ∈ T) (y) (hy : y ∈ S \ T) : f x ≠ g y := by
    intro he
    exact (Finset.mem_sdiff.mp (hg.1 y hy)).2 (Finset.mem_image.mpr ⟨x,hx,he⟩)
  let p := fun x => if x ∈ T then f x else g x
  refine ⟨p,?_,?_,?_⟩
  · intro x hx
    dsimp [p]
    split_ifs with h
    · exact hf.1 x h
    · exact (Finset.mem_sdiff.mp (hg.1 x (Finset.mem_sdiff.mpr ⟨hx,h⟩))).1
  · intro x hx y hy he
    dsimp [p] at he
    split_ifs at he with hxt hyt hyt
    · exact hf.2.1 hxt hyt he
    · exact (diff x hxt y (Finset.mem_sdiff.mpr ⟨hy,hyt⟩) he).elim
    · exact (diff y hyt x (Finset.mem_sdiff.mpr ⟨hx,hxt⟩) he.symm).elim
    · exact hg.2.1 (Finset.mem_sdiff.mpr ⟨hx,hxt⟩) (Finset.mem_sdiff.mpr ⟨hy,hyt⟩) he
  · intro x hx y hy he
    dsimp [p] at he
    split_ifs at he with hxt hyt hyt
    · exact hf.2.2 hxt hyt he
    · exact (sep x hxt y (Finset.mem_sdiff.mpr ⟨hy,hyt⟩) he).elim
    · exact (sep y hyt x (Finset.mem_sdiff.mpr ⟨hx,hxt⟩) he.symm).elim
    · exact hg.2.2 (Finset.mem_sdiff.mpr ⟨hx,hxt⟩) (Finset.mem_sdiff.mpr ⟨hy,hyt⟩) he

/-- Keep a member of order zero or one until the last step, so that each
nontrivial finite cyclic subgroup can use one spare exponent. -/
theorem assigned_with_free (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    (S : Finset G) (I : Finset ℕ) (hi : ∀ i ∈ I, 0 < i ∧ i ≤ n)
    (hc : S.card = I.card) (hfree : ∃ w ∈ S, orderOf w ≤ 1) :
    ∃ p, Assigned S I p := by
  classical
  induction S using Finset.strongInductionOn generalizing I with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, 2 ≤ orderOf x
    · obtain ⟨x,hx,hox⟩ := h
      obtain ⟨w,hw,how⟩ := hfree
      let T := S.filter (Same x)
      have hsub : T ⊆ S := Finset.filter_subset _ _
      have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx,Same.refl x⟩
      have hT (y) (hy : y ∈ T) : Same x y := (Finset.mem_filter.mp hy).2
      have hwT : w ∉ T := by
        intro hwt
        have := (hT w hwt).ord
        omega
      have hsmall : T.card < I.card := by
        rw [← hc]
        exact Finset.card_lt_card ⟨hsub, fun hs => hwT (hs hw)⟩
      obtain ⟨f,hf⟩ := spare_block hG hox T hT I hi hsmall
      let J := I \ T.image f
      have hj (i) (hij : i ∈ J) := hi i (Finset.mem_sdiff.mp hij).1
      have hrec : S \ T ⊂ S := by
        refine ⟨Finset.sdiff_subset, fun hh => ?_⟩
        exact (Finset.mem_sdiff.mp (hh hx)).2 hxT
      have hcard : (S \ T).card = J.card := by
        have hfi : T.image f ⊆ I := Finset.image_subset_iff.mpr hf.1
        dsimp [J]
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset hfi,
          Finset.card_image_of_injOn hf.2.1, hc]
      obtain ⟨g,hg⟩ := ih _ hrec J hj hcard ⟨w,Finset.mem_sdiff.mpr ⟨hw,hwT⟩,how⟩
      refine combine S T I f g hf hg ?_
      intro y hy z hz he
      have hy0 : orderOf y ≠ 0 := by rw [← (hT y hy).ord]; omega
      have hsame := same_of_collision hG hy0 (hi _ (hf.1 y hy)) (hj _ (hg.1 z hz)) he
      exact (Finset.mem_sdiff.mp hz).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, (hT y hy).trans hsame⟩)
    · apply assigned_infinite S I hc (fun i h => (hi i h).1)
      intro x hx
      have ho : ¬ 2 ≤ orderOf x := fun e => h ⟨x,hx,e⟩
      rw [← orderOf_eq_one_iff]
      omega

private lemma listing (A : Finset G) (hc : A.card = n)
    (h : ∃ f, Assigned A (Finset.Icc 1 n) f) :
    ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      Function.Injective fun i => a i ^ (i.val + 1) := by
  classical
  let I := Finset.Icc 1 n
  have hcard : A.card = I.card := by simp [I, Nat.card_Icc, hc]
  obtain ⟨f,hf,ifn,io⟩ := h
  have sur := Finset.surjOn_of_injOn_of_card_le (s := A) (t := I)
    f (fun x h => hf x h) ifn hcard.ge
  have ex (i : Fin n) : ∃ x ∈ A, f x = i.val + 1 := by
    exact sur (show i.val + 1 ∈ I from Finset.mem_Icc.mpr ⟨by omega,i.isLt⟩)
  choose a ma ea using ex
  refine ⟨a, ?_, ma, ?_⟩
  · intro i j he
    have e := (ea i).symm.trans ((congrArg f he).trans (ea j))
    exact Fin.ext (Nat.succ.inj e)
  · intro i j he
    have e : a i ^ f (a i) = a j ^ f (a j) := by rw [ea,ea]; exact he
    have h := io (ma i) (ma j) e
    exact Fin.ext (Nat.succ.inj ((ea i).symm.trans ((congrArg f h).trans (ea j))))

/-- The original conclusion whenever A contains the identity or an infinite-order
element. Other members of A may be arbitrary finite-order elements. -/
theorem identity_or_infinite (G : Type) [Group G] (n : ℕ)
    (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    (A : Finset G) (hc : A.card = n)
    (hfree : ∃ w ∈ A, w = 1 ∨ orderOf w = 0) :
    ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      Function.Injective fun i => a i ^ (i.val + 1) := by
  obtain ⟨w,hwa,hw⟩ := hfree
  rw [← orderOf_eq_one_iff] at hw
  exact listing A hc (assigned_with_free hG A _ (fun _ h => Finset.mem_Icc.mp h)
    (by simp [Nat.card_Icc,hc]) ⟨w,hwa,by omega⟩)

/-- An extra available exponent suffices even across different cyclic subgroups. -/
theorem spare_arbitrary (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    (S : Finset G) (I : Finset ℕ) (hi : ∀ i ∈ I, 0 < i ∧ i ≤ n)
    (hc : S.card < I.card) : ∃ p, Assigned S I p := by
  classical
  let U := insert (1 : G) S
  have hsub : S ⊆ U := Finset.subset_insert _ _
  have hle : U.card ≤ I.card := (Finset.card_insert_le _ _).trans hc
  obtain ⟨J,hj,hcard⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨p,hp,ip,io⟩ := assigned_with_free hG U J (fun i h => hi i (hj h)) hcard.symm
    ⟨1,Finset.mem_insert_self _ _,by simp⟩
  exact ⟨p,fun x hx => hj (hp x (hsub hx)), ip.mono (Finset.coe_subset.mpr hsub),
    io.mono (Finset.coe_subset.mpr hsub)⟩

private theorem last_blocks (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    (A B : Finset G) (hc : A.card = n) (hsub : B ⊆ A) (hb : B.Nonempty)
    (hfin : ∀ x ∈ B, orderOf x ≠ 0)
    (hcl : ∀ x ∈ B, ∀ y ∈ A, Same x y → y ∈ B)
    (hsolve : ∀ J : Finset ℕ, (∀ i ∈ J, 0 < i ∧ i ≤ n) → B.card = J.card →
      (∀ i, 0 < i → i < B.card → i ∈ J) → ∃ p, Assigned B J p) :
    ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      Function.Injective fun i => a i ^ (i.val + 1) := by
  classical
  let T := A \ B
  let I := Finset.Icc 1 n
  have ht : T ⊆ A := Finset.sdiff_subset
  have hi : ∀ i ∈ I, 0 < i ∧ i ≤ n := fun _ h => Finset.mem_Icc.mp h
  have hI : I.card = A.card := by simp [I,Nat.card_Icc,hc]
  have kb : 0 < B.card := Finset.card_pos.mpr hb
  have kn : B.card ≤ n := (Finset.card_le_card hsub).trans_eq hc
  let U := Finset.Icc B.card n
  have hu (i) (h : i ∈ U) : 0 < i ∧ i ≤ n :=
    ⟨kb.trans_le (Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2⟩
  have hlt : T.card < U.card := by
    dsimp [T,U]
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc,hc]
    omega
  obtain ⟨f,hfu⟩ := spare_arbitrary hG T U hu hlt
  have hf : Assigned T I f := ⟨fun i h => Finset.mem_Icc.mpr (hu _ (hfu.1 i h)),hfu.2⟩
  let J := I \ T.image f
  have hj (i) (hij : i ∈ J) := hi i (Finset.mem_sdiff.mp hij).1
  have hB : A \ T = B := by
    ext x
    simp only [T,Finset.mem_sdiff]
    have hx : x ∈ B → x ∈ A := fun h => hsub h
    tauto
  have hcard : B.card = J.card := by
    have hfi : T.image f ⊆ I := Finset.image_subset_iff.mpr hf.1
    dsimp [J]
    rw [Finset.card_sdiff_of_subset hfi, Finset.card_image_of_injOn hf.2.1,
      hI, ← Finset.card_sdiff_of_subset ht, hB]
  have hpre (i) (hi' : 0 < i) (hlt' : i < B.card) : i ∈ J := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi',hlt'.le.trans kn⟩,?_⟩
    intro him
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp him
    exact hlt'.not_ge (Finset.mem_Icc.mp (hfu.1 z hz)).1
  obtain ⟨g,hg⟩ := hsolve J hj hcard hpre
  apply listing A hc
  have hg' : Assigned (A \ T) J g := hB.symm ▸ hg
  refine combine A T I f g hf hg' ?_
  intro y hy x hx he
  have hxB : x ∈ B := hB ▸ hx
  have h := same_of_collision hG (hfin x hxB) (hj _ (hg.1 x hxB)) (hi _ (hf.1 y hy)) he.symm
  exact (Finset.mem_sdiff.mp hy).2 (hcl x hxB y (ht hy) h)

lemma allowed_power_ne (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    {x y : G} (hx : orderOf x ≠ 0) (hne : x ≠ y) {i : ℕ} (hi : 0 < i ∧ i ≤ n) :
    x ^ i ≠ y ^ i := by
  intro he
  have ho := (same_of_collision hG hx hi hi he).ord
  obtain ⟨j,hj⟩ := exists_pow_eq_self_of_coprime (allowed_coprime hG hx hi)
  have hmod : i * j ≡ 1 [MOD orderOf x] :=
    pow_eq_pow_iff_modEq.mp (by rw [pow_mul,hj,pow_one])
  rw [ho] at hmod
  have hy : y ^ (i*j) = y ^ 1 := pow_eq_pow_iff_modEq.mpr hmod
  rw [pow_mul,← he,hj,pow_one] at hy
  exact hne hy

/-- Normalize the two generators to the same unit modulo a common divisor.
This always works in different cyclic subgroups. Within a single subgroup the
second alternative is the exact congruence required for this normalization. -/
theorem shared_divisor (G : Type) [Group G] (n : ℕ)
    (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    (A : Finset G) (hc : A.card = n) {x y : G} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (hx0 : orderOf x ≠ 0) (hy0 : orderOf y ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) (dx : d ∣ orderOf x) (dy : d ∣ orderOf y)
    (hrel : ¬ Same x y ∨ ∃ k : ℕ, x ^ k = y ∧ k ≡ 1 [MOD d]) :
    ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      Function.Injective fun i => a i ^ (i.val + 1) := by
  classical
  have hd' : n < d := by
    have h := hG (x ^ (orderOf x / d))
    rw [orderOf_pow_orderOf_div hx0 dx] at h
    omega
  let B := A.filter fun z => Same x z ∨ Same y z
  have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx,Or.inl (Same.refl _)⟩
  have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hy,Or.inr (Same.refl _)⟩
  let base := fun z => if Same x z then x else y
  have hb (z) (hz : z ∈ B) : Same (base z) z := by
    dsimp [base]
    split_ifs with h
    · exact h
    · exact (Finset.mem_filter.mp hz).2.resolve_left h
  have db (z) : d ∣ orderOf (base z) := by
    dsimp [base]
    split_ifs <;> assumption
  have hfin (z) (hz : z ∈ B) : orderOf z ≠ 0 := by
    rw [← (hb z hz).ord]
    dsimp [base]
    split_ifs <;> assumption
  have hcl (u) (hu : u ∈ B) (v) (hv : v ∈ A) (h : Same u v) : v ∈ B :=
    Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hu).2.imp
      (fun h' => h'.trans h) (fun h' => h'.trans h)⟩
  choose! r hr hcop using (fun z hz => (hb z hz).unit)
  let a : G → (ZMod d)ˣ := fun z =>
    if h : z ∈ B then ZMod.unitOfCoprime (r z) ((hcop z h).of_dvd_right (db z)) else 1
  have ha (z) (h : z ∈ B) : (a z : ZMod d) = r z := by simp [a,h]
  have hmx : r x ≡ 1 [MOD d] := by
    have hx' := hr x hxB
    rw [show base x = x from ite_eq_left (Same.refl x)] at hx'
    exact Nat.ModEq.of_dvd dx (pow_eq_pow_iff_modEq.mp (show x ^ r x = x ^ 1 by rwa [pow_one]))
  have hmy : r y ≡ 1 [MOD d] := by
    have hy' := hr y hyB
    by_cases h : Same x y
    · obtain ⟨k,hk,hm⟩ := hrel.resolve_left (not_not.mpr h)
      rw [show base y = x from ite_eq_left h] at hy'
      exact (Nat.ModEq.of_dvd dx (pow_eq_pow_iff_modEq.mp (hy'.trans hk.symm))).trans hm
    · rw [show base y = y from ite_eq_right h] at hy'
      exact Nat.ModEq.of_dvd dy (pow_eq_pow_iff_modEq.mp (show y ^ r y = y ^ 1 by rwa [pow_one]))
  have haeq : a x = a y := by
    apply Units.ext
    rw [ha x hxB, ha y hyB]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (hmx.trans hmy.symm)
  refine last_blocks hG A B hc (Finset.filter_subset _ _) ⟨x,hxB⟩ hfin hcl ?_
  intro J hj hcard _
  let b : ℕ → (ZMod d)ˣ := fun i =>
    if h : i ∈ J then ZMod.unitOfCoprime i ((allowed_coprime hG hx0 (hj i h)).of_dvd_right dx)
    else 1
  have hbv (i) (h : i ∈ J) : (b i : ZMod d) = i := by simp [b,h]
  have ib : Set.InjOn b J := by
    intro i hi j hj' he
    have ee : (i : ZMod d) = j := by rw [← hbv i hi, ← hbv j hj', he]
    have h := (ZMod.natCast_eq_natCast_iff' ..).mp ee
    rwa [Nat.mod_eq_of_lt ((hj i hi).2.trans_lt hd'),
      Nat.mod_eq_of_lt ((hj j hj').2.trans_lt hd')] at h
  refine model_pairing b a (fun i u => u ^ i) B J hcard ib hxB hyB hne haeq
    (fun i hi => allowed_power_ne hG hx0 hne (hj i hi)) ?_
  intro i hi j hj' u hu v hv he
  have hs := same_of_collision hG (hfin u hu) (hj i hi) (hj j hj') he
  have hbuv : base u = base v := by
    have hiff : Same x u ↔ Same x v := ⟨fun h => h.trans hs, fun h => h.trans hs.symm⟩
    simp only [base,hiff]
  have hp : base u ^ (r u * i) = base u ^ (r v * j) := by
    rw [pow_mul,hr u hu,hbuv,pow_mul,hr v hv]
    exact he
  have hmod := (pow_eq_pow_iff_modEq.mp hp).of_dvd (db u)
  have ez := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,hbv _ hi,hbv _ hj',ha _ hu,ha _ hv,
    mul_comm,mul_comm _ (r v : ZMod d)]
  simpa only [Nat.cast_mul] using ez

/-- A purely prime-field problem. J consists of 1 through k-1 and one
additional exponent. The size k is either n itself or at most n/2. -/
def PrimeBlocks (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → n + 1 < p →
    ∀ (X : Finset (ZMod p)ˣ) (J : Finset ℕ), X.Nonempty →
      (X.card = n ∨ 2 * X.card ≤ n) → X.card = J.card →
      (∀ i ∈ J, 0 < i ∧ i ≤ n) → (∀ i, 0 < i → i < X.card → i ∈ J) →
      ∃ f : (ZMod p)ˣ → ℕ, (∀ z ∈ X, f z ∈ J) ∧ Set.InjOn f X ∧
        Set.InjOn (fun z : (ZMod p)ˣ => (f z : ZMod p) * (z : ZMod p)) (↑X)

private lemma prime_block (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    (hprime : PrimeBlocks n) {x : G} (hx : 2 ≤ orderOf x) (B : Finset G)
    (hb : B.Nonempty) (hB : ∀ z ∈ B, Same x z) (hsize : B.card = n ∨ 2 * B.card ≤ n)
    (J : Finset ℕ) (hj : ∀ i ∈ J, 0 < i ∧ i ≤ n) (hcard : B.card = J.card)
    (hpre : ∀ i, 0 < i → i < B.card → i ∈ J) : ∃ f, Assigned B J f := by
  classical
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show orderOf x ≠ 1 by omega)
  have hx0 : orderOf x ≠ 0 := by omega
  have hp' : n + 1 < p := by
    have h := hG (x ^ (orderOf x / p))
    rw [orderOf_pow_orderOf_div hx0 hd] at h
    exact lt_of_not_ge fun hle => h ⟨hp.two_le,hle⟩
  choose! r hr hcop using (fun z hz => (hB z hz).unit)
  let a : G → (ZMod p)ˣ := fun z =>
    if h : z ∈ B then ZMod.unitOfCoprime (r z) ((hcop z h).of_dvd_right hd) else 1
  have ha (z) (h : z ∈ B) : (a z : ZMod p) = r z := by simp [a,h]
  have key (i j : ℕ) (u) (hu : u ∈ B) (v) (hv : v ∈ B) (he : u ^ i = v ^ j) :
      (i : ZMod p) * (a u : ZMod p) = (j : ZMod p) * (a v : ZMod p) := by
    have hpow : x ^ (r u * i) = x ^ (r v * j) := by
      rw [pow_mul, pow_mul, hr u hu, hr v hv, he]
    have hmod := (pow_eq_pow_iff_modEq.mp hpow).of_dvd hd
    have ez := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rw [ha u hu, ha v hv, mul_comm, mul_comm _ (r v : ZMod p)]
    simpa only [Nat.cast_mul] using ez
  by_cases ia : Set.InjOn a B
  · have hca : (B.image a).card = B.card := Finset.card_image_of_injOn ia
    obtain ⟨f,hf,ifn,io⟩ := hprime p hp hp' (B.image a) J (hb.image a)
      (by rwa [hca]) (hca.trans hcard) hj (by rwa [hca])
    have him (u) (hu : u ∈ B) : a u ∈ B.image a := Finset.mem_image_of_mem a hu
    refine ⟨fun u => f (a u),fun u hu => hf _ (him u hu),?_,?_⟩
    · intro u hu v hv he
      exact ia hu hv (ifn (him u hu) (him v hv) he)
    · intro u hu v hv he
      exact ia hu hv (io (him u hu) (him v hv) (key _ _ u hu v hv he))
  · have hdbl : ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ a u = a v := by
      by_contra! h
      exact ia fun u hu v hv he => by_contra fun hn => h u hu v hv hn he
    obtain ⟨u,hu,v,hv,huv,he⟩ := hdbl
    let b : ℕ → (ZMod p)ˣ := fun i =>
      if h : i ∈ J then ZMod.unitOfCoprime i ((allowed_coprime hG hx0 (hj i h)).of_dvd_right hd)
      else 1
    have hbv (i) (h : i ∈ J) : (b i : ZMod p) = i := by simp [b,h]
    have ib : Set.InjOn b J := by
      intro i hi j hj' he
      have ee : (i : ZMod p) = j := by rw [← hbv i hi, ← hbv j hj', he]
      have h := (ZMod.natCast_eq_natCast_iff' ..).mp ee
      have hip : i < p := by have := hj i hi; omega
      have hjp : j < p := by have := hj j hj'; omega
      rwa [Nat.mod_eq_of_lt hip, Nat.mod_eq_of_lt hjp] at h
    have hu0 : orderOf u ≠ 0 := (hB u hu).ord ▸ hx0
    refine model_pairing b a (fun i z => z ^ i) B J hcard ib hu hv huv he
      (fun i hi => allowed_power_ne hG hu0 huv (hj i hi)) ?_
    intro i hi j hj' s hs t ht h
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,hbv _ hi,hbv _ hj']
    exact key i j s hs t ht h

/-- Conditional reduction only. No assertion that PrimeBlocks holds in general. -/
theorem prime_reduction (n : ℕ) (hprime : PrimeBlocks n)
    (G : Type) [Group G] (hn : 0 < n)
    (hG : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1))
    (A : Finset G) (hc : A.card = n) :
    ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      Function.Injective fun i => a i ^ (i.val + 1) := by
  classical
  by_cases hw : ∃ w ∈ A, w = 1 ∨ orderOf w = 0
  · exact identity_or_infinite G n hG A hc hw
  have hfin (z) (hz : z ∈ A) : 2 ≤ orderOf z := by
    have h : ¬(z = 1 ∨ orderOf z = 0) := fun he => hw ⟨z,hz,he⟩
    rw [← orderOf_eq_one_iff] at h
    omega
  let C := fun z => A.filter (Same z)
  have sub (z) : C z ⊆ A := Finset.filter_subset _ _
  have mem (z) (hz : z ∈ A) : z ∈ C z := Finset.mem_filter.mpr ⟨hz, Same.refl _⟩
  have ne : A.Nonempty := Finset.card_pos.mp (hc.symm ▸ hn)
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image A (fun z => (C z).card) ne
  have hB (z) (hz : z ∈ C x) : Same x z := (Finset.mem_filter.mp hz).2
  have hsize : (C x).card = n ∨ 2 * (C x).card ≤ n := by
    by_cases h : A ⊆ C x
    · exact Or.inl ((congrArg Finset.card (Finset.Subset.antisymm (sub _) h)).trans hc)
    obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp h
    have hd : Disjoint (C x) (C y) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz hz'
      have hyz : Same y z := (Finset.mem_filter.mp hz').2
      exact hy' (Finset.mem_filter.mpr ⟨hy,(hB z hz).trans hyz.symm⟩)
    have hle := Finset.card_le_card (Finset.union_subset (sub x) (sub y))
    rw [Finset.card_union_of_disjoint hd,hc] at hle
    have hxy : (C x).card ≤ (C y).card := hmin y hy
    exact Or.inr (by omega)
  refine last_blocks hG A (C x) hc (sub x) ⟨x,mem x hx⟩ ?_ ?_
    (prime_block hG hprime (hfin x hx) _ ⟨x,mem x hx⟩ hB hsize)
  · intro z hz
    have := hfin z (sub x hz)
    omega
  · intro u hu v hv huv
    exact Finset.mem_filter.mpr ⟨hv,(hB u hu).trans huv⟩

end Blocks

#print axioms spare_block
#print axioms identity_or_infinite
#print axioms spare_arbitrary
#print axioms shared_divisor
#print axioms prime_reduction

section Polynomial

open Matrix

variable {K : Type*} [CommRing K] {k : ℕ}

/-- A determinant-permanent identity over any commutative ring. -/
theorem sum_pairing_dets (a b : Fin k → K) :
    (∑ σ : Equiv.Perm (Fin k), (vandermonde fun i => a i * b (σ i)).det) =
      (vandermonde a).det * (vandermonde b).permanent := by
  classical
  simp only [det_apply', vandermonde_apply, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [← mul_assoc, ← Finset.mul_sum]
  have he : (∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, b (σ (τ i)) ^ i.val) =
      (vandermonde b).permanent :=
    (Group.mulRight_bijective τ).sum_comp fun ρ => ∏ i : Fin k, b (ρ i) ^ i.val
  rw [he]

variable [IsDomain K]

lemma pairing_of_permanent_ne_zero (a b : Fin k → K) (ha : Function.Injective a)
    (hb : (vandermonde b).permanent ≠ 0) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i * b (σ i)) := by
  classical
  by_contra! h
  have hzero (σ : Equiv.Perm (Fin k)) : (vandermonde fun i => a i * b (σ i)).det = 0 :=
    by_contra fun hn => h σ (det_vandermonde_ne_zero_iff.mp hn)
  have e := sum_pairing_dets a b
  rw [Finset.sum_eq_zero (fun i _ => hzero i)] at e
  exact (mul_ne_zero (det_vandermonde_ne_zero_iff.mpr ha) hb) e.symm

/-- Criterion used in the integer and polynomial sieves. No injectivity of the
q-th power map on the labels is required. -/
theorem power_sieve (a b : Fin k → Kˣ) (ha : Function.Injective a) (q : ℕ)
    (hb : Function.Injective (fun i => b i ^ q))
    (hp : (vandermonde fun i => (b i : K) ^ q).permanent ≠ 0) :
    ∃ f : Fin k → Fin k, Function.Injective f ∧
      Function.Injective (fun i => b (f i) * a i) := by
  classical
  by_cases hinj : Function.Injective (fun i => a i ^ q)
  · have hi : Function.Injective fun i => (a i : K) ^ q := by
      intro i j h
      apply hinj
      exact Units.ext (by simpa using h)
    obtain ⟨σ,hσ⟩ := pairing_of_permanent_ne_zero _ _ hi hp
    refine ⟨σ,σ.injective,?_⟩
    intro i j h
    apply hσ
    have e := congrArg (fun z : Kˣ => (z : K) ^ q) h
    simpa only [Units.val_mul, mul_pow, mul_comm] using e
  · obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hinj
    let _ : Nonempty (Fin k) := ⟨x⟩
    have hproj : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)),
        ∀ u ∈ (Finset.univ : Finset (Fin k)), ∀ v ∈ (Finset.univ : Finset (Fin k)),
        b i * a u = b j * a v → b i ^ q * a u ^ q = b j ^ q * a v ^ q := by
      intro i _ j _ u _ v _ h
      rw [← mul_pow, ← mul_pow, h]
    obtain ⟨f,_,hf,ho⟩ := model_pairing (fun i => b i ^ q) (fun i => a i ^ q)
      (fun i z => b i * a z) Finset.univ Finset.univ rfl hb.injOn (Finset.mem_univ x)
      (Finset.mem_univ y) hne he (fun _ _ h => hne (ha (mul_left_cancel h))) hproj
    exact ⟨f, fun _ _ => hf (Finset.mem_univ _) (Finset.mem_univ _),
      fun _ _ => ho (Finset.mem_univ _) (Finset.mem_univ _)⟩

#print axioms sum_pairing_dets
#print axioms power_sieve

end Polynomial

end Kourovka.«20.100».Partial
