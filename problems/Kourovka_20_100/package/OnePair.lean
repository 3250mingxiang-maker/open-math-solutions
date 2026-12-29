import Partial

/-!
A quotient with exactly one doubled position.
Normalize the doubled position and one doubled label to have image 1.
The residual labels can repeat in the quotient, but none has image 1.
-/
namespace Kourovka.«20.100».OnePair
open Relation Kourovka.«20.100».Partial

variable {ι Q : Type*} [CommGroup Q] {S : Finset ι} {I : Finset Q}

def Good (S : Finset ι) (I : Finset Q) (a p : ι → Q) : Prop :=
  (∀ i ∈ S, p i ∈ I) ∧ Set.InjOn p S ∧ Set.InjOn (fun i => p i * a i) (↑S)

/-- Move a hole s by removing a used output z. Any fixed point of the
reflection retains its original position. -/
theorem move (a p : ι → Q) (hp : Good S I a p) {s z : Q} (hsI : s ∈ I)
    (hs : ∀ i ∈ S, p i ≠ s) (hz : ∃ i ∈ S, p i * a i = z) :
    ∃ f, Good S I a f ∧ (∃ i ∈ S, f i = s) ∧ (∀ i ∈ S, f i * a i ≠ z) ∧
      (∀ i ∈ S, s*z / (p i * a i) = p i → f i = p i) := by
  classical
  obtain ⟨hmem,ip,iy⟩ := hp
  let c := s*z
  let q : ι → Q := fun i => c / (p i * a i)
  have iq : Set.InjOn q S := by
    intro i hi j hj he
    exact iy hi hj (div_right_inj.mp he)
  let R : Q → Q → Prop := fun u v => ∃ i ∈ S, p i = u ∧ q i = v
  let P := fun u => ReflTransGen R u s
  have step (u) (hu : P u) : u = s ∨ ∃ i ∈ S, p i = u ∧ P (q i) := by
    rcases hu.cases_head with he | ⟨v, ⟨i, hi, hpi, hqi⟩, hv⟩
    · exact Or.inl he
    · exact Or.inr ⟨i,hi,hpi,hqi.symm ▸ hv⟩
  have hP (i) (hi : i ∈ S) : P (p i) ↔ P (q i) := by
    constructor
    · intro h
      obtain ⟨j,hj,he,hq⟩ := (step _ h).resolve_left (hs i hi)
      exact ip hj hi he ▸ hq
    · exact fun h => ReflTransGen.head (show R (p i) (q i) from ⟨i,hi,rfl,rfl⟩) h
  let f : ι → Q := fun i => if P (p i) then q i else p i
  let g : ι → Q := fun i => if P (q i) then p i else q i
  have ig : Set.InjOn g S := flip_inj P iq ip (fun i hi => (hP i hi).symm)
  have hfg (i) (hi : i ∈ S) : c / (f i * a i) = g i := by
    dsimp [f,g]
    rw [hP i hi]
    split_ifs
    · simp [q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    · rfl
  refine ⟨f,⟨?_,flip_inj P ip iq hP,?_⟩,?_,?_,?_⟩
  · intro i hi
    dsimp [f]
    split_ifs with h
    · rcases step _ ((hP i hi).mp h) with h | ⟨j,hj,h,_⟩
      · exact h.symm ▸ hsI
      · exact h ▸ hmem j hj
    · exact hmem i hi
  · intro i hi j hj he
    apply ig hi hj
    rw [← hfg i hi, ← hfg j hj, show f i * a i = f j * a j from he]
  · obtain ⟨i,hi,he⟩ := hz
    have hq : q i = s := by simp [q,c,he]
    have hr : P (q i) := hq.symm ▸ (show P s from .refl)
    exact ⟨i,hi,by simp [f,(hP i hi).mpr hr,hq]⟩
  · intro i hi he
    have h : g i = s := by rw [← hfg i hi, he, show c = s*z from rfl, mul_div_cancel_right]
    dsimp [g] at h
    split_ifs at h with hq
    · exact hs i hi h
    · exact hq (h.symm ▸ (show P s from .refl))
  · intro i _ he
    have he' : q i = p i := he
    simp [f,he']

lemma hole (a p : ι → Q) (hp : Good S I a p) (hc : S.card < I.card) :
    ∃ h ∈ I, ∀ i ∈ S, p i ≠ h := by
  classical
  have hl : (S.image p).card < I.card := by rwa [Finset.card_image_of_injOn hp.2.1]
  obtain ⟨h,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  exact ⟨h,hi,fun i hsi he => hn (Finset.mem_image.mpr ⟨i,hsi,he⟩)⟩

/-- The only dangerous alignment would have the residual label at 1
equal to the hole and a residual output equal to 1. -/
theorem residual (a : ι → Q) (hne : S.Nonempty) (h1 : (1:Q) ∈ I)
    (hc : S.card < I.card) :
    ∃ (p : ι → Q) (h : Q), Good S I a p ∧ h ∈ I ∧ h ≠ 1 ∧
      (∀ i ∈ S, p i ≠ h) ∧ (∃ i ∈ S, p i = 1) ∧
      (∀ i ∈ S, p i = 1 → a i = h → ∀ j ∈ S, p j * a j ≠ 1) := by
  classical
  have start : ∃ p, Good S I a p ∧ ∃ i ∈ S, p i = 1 := by
    obtain ⟨p,hp,ip,iy⟩ := spare_position S I a hc
    have good : Good S I a p := ⟨hp,ip,iy⟩
    by_cases used : ∃ i ∈ S, p i = 1
    · exact ⟨p,good,used⟩
    push Not at used
    obtain ⟨i,hi⟩ := hne
    obtain ⟨f,hf,hf1,_⟩ := move a p good h1 used ⟨i,hi,rfl⟩
    exact ⟨f,hf,hf1⟩
  obtain ⟨p,hp,hp1⟩ := start
  obtain ⟨h,hi,hh⟩ := hole a p hp hc
  have hn : h ≠ 1 := by
    obtain ⟨i,hsi,he⟩ := hp1
    exact fun e => hh i hsi (he.trans e.symm)
  by_cases ok : ∀ i ∈ S, p i = 1 → a i = h → ∀ j ∈ S, p j * a j ≠ 1
  · exact ⟨p,h,hp,hi,hn,hh,hp1,ok⟩
  push Not at ok
  obtain ⟨i,hsi,he,ha,j,hsj,hj⟩ := ok
  obtain ⟨f,hf,_,hnz,hfix⟩ := move a p hp hi hh ⟨j,hsj,hj⟩
  have hf1 : f i = 1 := (hfix i hsi (by simp [he,ha])).trans he
  obtain ⟨t,ht,ht'⟩ := hole a f hf hc
  exact ⟨f,t,hf,ht,fun e => ht' i hsi (hf1.trans e.symm),ht',⟨i,hsi,hf1⟩,
    fun _ _ _ _ => hnz⟩


variable {H : Type*} [CommGroup H]

/-- Two different choices in one fiber cannot both be used by a list
whose projection is injective. -/
lemma choose_pair (φ : H →* Q) (f : ι → H) (hf : Set.InjOn (fun i => φ (f i)) (↑S))
    (x y b : H) (he : φ x = φ y) (hne : x ≠ y) :
    ∃ c d, ((c = x ∧ d = y) ∨ (c = y ∧ d = x)) ∧ (∀ i ∈ S, f i ≠ b*c) := by
  classical
  by_cases hx : ∀ i ∈ S, f i ≠ b*x
  · exact ⟨x,y,Or.inl ⟨rfl,rfl⟩,hx⟩
  push Not at hx
  obtain ⟨i,hi,hi'⟩ := hx
  refine ⟨y,x,Or.inr ⟨rfl,rfl⟩,?_⟩
  intro j hj hj'
  have e : i = j := hf hi hj (by simp [hi',hj',he])
  subst j
  exact hne (mul_left_cancel (hi'.symm.trans hj'))

/-- The labels are a on S, together with x,y. Positions over I consist of
one b(q) for every q except 1, together with u,v over 1. The witness p
assigns the residual labels to distinct projected positions other than h.
The two orderings c,d and w,z give the individual lifts to use at h and 1. -/
theorem lift_one_pair [DecidableEq Q] (φ : H →* Q) (a : ι → H) (b : Q → H)
    (x y u v : H) (hxy : x ≠ y) (huv : u ≠ v)
    (hx : φ x = 1) (hy : φ y = 1) (hu : φ u = 1) (hv : φ v = 1)
    (ha : ∀ i ∈ S, φ (a i) ≠ 1) (hb : ∀ q ∈ I, q ≠ 1 → φ (b q) = q)
    (hne : S.Nonempty) (h1 : (1:Q) ∈ I) (hc : S.card + 1 = I.card) :
    ∃ (p : ι → Q) (h : Q) (c d w z : H),
      Good S I (fun i => φ (a i)) p ∧ h ∈ I ∧ h ≠ 1 ∧
      (∀ i ∈ S, p i ≠ h) ∧ (∃ i ∈ S, p i = 1) ∧
      ((c = x ∧ d = y) ∨ (c = y ∧ d = x)) ∧
      ((w = u ∧ z = v) ∨ (w = v ∧ z = u)) ∧
      let out := fun i => (if p i = 1 then w else b (p i)) * a i
      Set.InjOn out (↑S) ∧ b h * c ≠ z * d ∧
        (∀ i ∈ S, out i ≠ b h * c ∧ out i ≠ z * d) := by
  classical
  obtain ⟨p,h,hp,hi,hn,hole,used,ok⟩ :=
    residual (fun i => φ (a i)) hne h1 (by omega)
  let F := fun (w : H) (i : ι) => (if p i = 1 then w else b (p i)) * a i
  have proj (w : H) (hw : φ w = 1) (i) (hi' : i ∈ S) :
      φ (F w i) = p i * φ (a i) := by
    by_cases e : p i = 1
    · simp [F,e,hw]
    · simp [F,e,hb _ (hp.1 i hi') e]
  have inj (w : H) (hw : φ w = 1) : Set.InjOn (fun i => φ (F w i)) (↑S) := by
    intro i hsi j hsj e
    exact hp.2.2 hsi hsj ((proj w hw i hsi).symm.trans (e.trans (proj w hw j hsj)))
  obtain ⟨c,d,cd,avoid⟩ := choose_pair φ (F u) (inj u hu) x y (b h) (hx.trans hy.symm) hxy
  have hcd : φ c = 1 ∧ φ d = 1 := by
    rcases cd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  have ph : φ (b h * c) = h := by simp [hb h hi hn,hcd.1]
  have finish (w z : H) (hw : φ w = 1) (hz : φ z = 1) :
      Set.InjOn (F w) (↑S) ∧ b h * c ≠ z * d := by
    refine ⟨fun i hsi j hsj e => inj w hw hsi hsj (congrArg φ e),?_⟩
    intro e
    exact hn (ph.symm.trans (by rw [e,map_mul,hz,hcd.2,one_mul]))
  by_cases safe : ∀ i ∈ S, F u i ≠ v * d
  · exact ⟨p,h,c,d,u,v,hp,hi,hn,hole,used,cd,Or.inl ⟨rfl,rfl⟩,
      (finish u v hu hv).1,(finish u v hu hv).2,fun i hsi => ⟨avoid i hsi,safe i hsi⟩⟩
  push Not at safe
  obtain ⟨j,hsj,ej⟩ := safe
  have out1 : p j * φ (a j) = 1 :=
    (proj u hu j hsj).symm.trans (by rw [ej,map_mul,hv,hcd.2,one_mul])
  have off : p j ≠ 1 := fun e => ha j hsj (by simpa [e] using out1)
  refine ⟨p,h,c,d,v,u,hp,hi,hn,hole,used,cd,Or.inr ⟨rfl,rfl⟩,
    (finish v u hv hu).1,(finish v u hv hu).2,?_⟩
  intro i hsi
  constructor
  · intro e
    by_cases ei : p i = 1
    · have eq : φ (a i) = h := by
        have ht := (proj v hv i hsi).symm.trans ((congrArg φ e).trans ph)
        simpa [ei] using ht
      exact ok i hsi ei eq j hsj out1
    · exact avoid i hsi (by simpa [F,ei] using e)
  · intro e
    have out2 : p i * φ (a i) = 1 :=
      (proj v hv i hsi).symm.trans (by rw [show F v i = u * d from e,map_mul,hu,hcd.2,one_mul])
    have ij : i = j := hp.2.2 hsi hsj (out2.trans out1.symm)
    subst i
    have ee : F u j = u * d := by simpa [F,off] using e
    exact huv (mul_right_cancel (ee.symm.trans ej))

#print axioms move
#print axioms residual
#print axioms lift_one_pair
end Kourovka.«20.100».OnePair

