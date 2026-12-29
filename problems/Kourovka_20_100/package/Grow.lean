import Partial

/-! Preservation of all old products during spare-position insertion.
The path predicate is the one in Partial.lean with the additional conclusion
used to track products. The injectivity argument is imported from there. -/

namespace Kourovka.«20.100».Grow
open Relation Partial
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

variable [CommGroup H]

lemma reflect_keep {S : Finset ι} {I : Finset H} (a : ι → H)
    {p : ι → H} (hp : ∀ i ∈ S, p i ∈ I) (ip : Set.InjOn p S)
    (iy : Set.InjOn (fun i => p i * a i) (↑S))
    {s t : H} (hsI : s ∈ I) (hs : ∀ i ∈ S, p i ≠ s)
    (ht : ∀ i ∈ S, p i ≠ t) (hst : s ≠ t) (z : H) :
    ∃ f : ι → H, (∀ i ∈ S, f i ∈ I) ∧ Set.InjOn f S ∧
      Set.InjOn (fun i => f i * a i) (↑S) ∧
      (∀ i ∈ S, f i ≠ t) ∧ (∀ i ∈ S, f i * a i ≠ z) ∧
      (∀ i ∈ S, p i * a i = z ∨ ∃ j ∈ S, f j * a j = p i * a i) := by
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
  refine ⟨f, ?_, flip_inj P ip iq hP, ?_, ?_, ?_, ?_⟩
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


  · intro i hi
    by_cases step : P (p i)
    · have hq : P (q i) := (hP i hi).mp step
      rcases hcut _ hq with he | ⟨j,hj,he⟩
      · left
        change c / (p i * a i) = s at he
        apply (div_right_inj (a := c)).mp
        rw [he, show c = s * z from rfl, mul_div_cancel_right]
      · right
        refine ⟨j,hj,?_⟩
        apply (div_right_inj (a := c)).mp
        rw [hfg j hj]
        change g j = q i
        have hpj : P (p j) := he.symm ▸ hq
        exact (ite_eq_left ((hP j hj).mp hpj)).trans he
    · exact Or.inr ⟨i, hi, by simp [f,step]⟩

/-- Add the specified label while keeping every formerly used product. -/
theorem insert_keep [DecidableEq ι] {S : Finset ι} {I : Finset H} (a : ι → H)
    {p : ι → H} (hp : ∀ i ∈ S, p i ∈ I) (ip : Set.InjOn p S)
    (iy : Set.InjOn (fun i => p i * a i) (↑S)) {x : ι} (hx : x ∉ S)
    (h : S.card + 1 < I.card) :
    ∃ w : ι → H, (∀ i ∈ insert x S, w i ∈ I) ∧ Set.InjOn w (↑(insert x S)) ∧
      Set.InjOn (fun i => w i * a i) (↑(insert x S)) ∧
      (∀ i ∈ S, ∃ j ∈ insert x S, w j * a j = p i * a i) := by
  classical
  have hsub : S.image p ⊆ I := Finset.image_subset_iff.mpr hp
  have htwo : 1 < (I \ S.image p).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn ip]
    omega
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp htwo
  simp only [Finset.mem_sdiff, Finset.mem_image, not_exists, not_and] at hs ht
  obtain ⟨f,hf,ifn,ifo,hft,hfz,keep⟩ :=
    reflect_keep a hp ip iy hs.1 hs.2 ht.2 hst (t * a x)
  let w : ι → H := Function.update f x t
  have wx : w x = t := Function.update_self ..
  have wo (i) (hi : i ∈ S) : w i = f i :=
    Function.update_of_ne (show i ≠ x from fun he => hx (he ▸ hi)) ..
  refine ⟨w, ?_, ?_, ?_, ?_⟩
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

  · intro i hi
    rcases keep i hi with he | ⟨j,hj,he⟩
    · exact ⟨x, Finset.mem_insert_self .., by rw [wx,he]⟩
    · exact ⟨j, Finset.mem_insert_of_mem hj, by rw [wo j hj,he]⟩

/-- Extension to a prescribed larger label set with at least one spare slot. -/
theorem extend_keep {S T : Finset ι} {I : Finset H} (a : ι → H)
    {p : ι → H} (hp : ∀ i ∈ S, p i ∈ I) (ip : Set.InjOn p S)
    (iy : Set.InjOn (fun i => p i * a i) (↑S)) (sub : S ⊆ T)
    (h : T.card < I.card) :
    ∃ w : ι → H, (∀ i ∈ T, w i ∈ I) ∧ Set.InjOn w T ∧
      Set.InjOn (fun i => w i * a i) (↑T) ∧
      (∀ i ∈ S, ∃ j ∈ T, w j * a j = p i * a i) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases eq : S = T
    · subst T
      exact ⟨p,hp,ip,iy,fun i hi => ⟨i,hi,rfl⟩⟩
    obtain ⟨x,hx,hxs⟩ := Finset.exists_of_ssubset
      (show S ⊂ T from ⟨sub,fun h' => eq (Finset.Subset.antisymm sub h')⟩)
    have sb : S ⊆ T.erase x := fun y hy => Finset.mem_erase.mpr
      ⟨fun e => hxs (e ▸ hy), sub hy⟩
    have hh : (T.erase x).card + 1 < I.card := by
      rwa [Finset.card_erase_add_one hx]
    obtain ⟨w,hw,iw,iwp,old⟩ := ih (T.erase x) (Finset.erase_ssubset hx) sb (by omega)
    obtain ⟨v,hv,iv,ivp,more⟩ := insert_keep a hw iw iwp (Finset.notMem_erase x T) hh
    rw [Finset.insert_erase hx] at hv iv ivp more
    refine ⟨v,hv,iv,ivp,?_⟩
    intro i hi
    obtain ⟨j,hj,he⟩ := old i hi
    obtain ⟨k,hk,he'⟩ := more j hj
    exact ⟨k,hk,he'.trans he⟩

/-- Each color gives a partial injection from reachable vertices to new ones.
An average lower bound on their domain sizes gives one expansion step. -/
theorem grow_one {V C : Type*} [DecidableEq V] (S : Finset V) (F : Finset C)
    (A : C → Finset V) (dest : C → V → V)
    (inj : ∀ c ∈ F, Set.InjOn (dest c) (↑(A c)))
    (out : ∀ c ∈ F, ∀ v ∈ A c, dest c v ∉ S)
    (p q : ℕ) (mass : F.card * (p * S.card) < ∑ c ∈ F, q * (A c).card) :
    ∃ c ∈ F, (q + p) * S.card < q * (S ∪ (A c).image (dest c)).card := by
  classical
  have ex : ∃ c ∈ F, p * S.card < q * (A c).card := by
    by_contra! bad
    apply mass.not_ge
    simpa using Finset.sum_le_sum bad
  obtain ⟨c,hc,h⟩ := ex
  have hd : Disjoint S ((A c).image (dest c)) := by
    rw [Finset.disjoint_left]
    intro v hv hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact out c hc x hx hv
  refine ⟨c,hc,?_⟩
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn (inj c hc),
    Nat.add_mul, Nat.mul_add]
  exact Nat.add_lt_add_left h _

#print axioms reflect_keep
#print axioms insert_keep
#print axioms extend_keep
#print axioms grow_one
end Kourovka.«20.100».Grow
