/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relative_turns
public import coset_growth
public import pad_checks

@[expose] public section

/-!
## Only the two boundary sites need to be paired

The other active sites can be arbitrary interior points. A surviving
boundary yields a single source, since the two sites supply opposite
neighbors.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {X P C A B : Finset G} {z p q i g c v : G} {H : Subgroup G} {n : ℕ}

theorem TurnList.power {L : Finset G} (l : TurnList L v) (n : ℕ) (hn : 0 < n) :
    TurnList L (v^n) := by
  intro k hk
  have h := l (n*k) (le_trans hk (Nat.le_mul_of_pos_left _ hn))
  simpa only [pow_mul] using h

theorem LocalTurns.power {H : Subgroup G} (l : LocalTurns H v)
    (n : ℕ) (hn : 0 < n) : LocalTurns H (v^n) := by
  obtain ⟨L,sub,h⟩ := l
  exact ⟨L,sub,h.power _ hn⟩

#print axioms TurnList.power
#print axioms LocalTurns.power

structure EdgeSites (P C : Finset G) (z p q : G) : Prop where
  two : ∀ v ∈ P, ∀ c ∈ C, EdgePair z P C v c → v = p ∨ v = q
  first : p*z ∈ P
  last : q*z⁻¹ ∈ P

theorem EdgeSites.single (d : EdgeSites P C z p q)
    (hg : g ∈ X*P) (hc : c ∈ C) (e : EdgePair z (X*P) C g c) :
    #(source X P g) = 1 := by
  have sub : source X P g ⊆ ({p,q} : Finset G) := by
    intro v hv
    obtain ⟨vp,mem⟩ := mem_source.mp hv
    have u : EdgePair z P C v c :=
      EdgePair.drop mem (by rw [inv_mul_cancel_right];exact e)
    simpa only [mem_insert,mem_singleton] using d.two _ vp c hc u
  rcases binary_subset sub with le|⟨_,eq⟩
  · have l := card_pos.mpr (source_nonempty hg)
    omega
  have hp : p ∈ source X P g := by simp [eq]
  have hq : q ∈ source X P g := by simp [eq]
  exact False.elim (e.2 ⟨source_step hp d.first,source_step hq d.last⟩)

theorem EdgeSites.pairs (d : EdgeSites (A*B) C z p q)
    {L R : Bool → G} (left : ∀ j, L j ∈ rowSet A B p) (right : ∀ j, R j ∈ rowSet A B q)
    (no : ¬ Inside (X*(A*B)) C z) : PrivatePairs A X L R := by
  unfold Inside at no
  push Not at no
  obtain ⟨g,hg,c,hc,u,miss⟩ := no
  have e : EdgePair z (X*(A*B)) C g c := ⟨u,miss⟩
  have size := d.single hg hc e
  obtain ⟨x,hx,v,hv,eq⟩ := mem_mul.mp hg
  have h : EdgePair z (A*B) C v c := EdgePair.drop hx (by rw [eq];exact e)
  refine ⟨x,hx,?_⟩
  intro j
  rcases d.two _ hv c hc h with rfl|rfl
  · exact Or.inl (private_row hx hv eq size (left j))
  · exact Or.inr (private_row hx hv eq size (right j))

#print axioms EdgeSites.single
#print axioms EdgeSites.pairs

theorem shifts_in (left : ∀ a ∈ A, a ∈ H) {a : G} (ha : a ∈ A) :
    ∀ x ∈ (rowShifts A a)^2, x ∈ H := by
  have sub : ∀ x ∈ rowShifts A a, x ∈ H := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact H.mul_mem (left b hb) (H.inv_mem (left _ ha))
  rw [pow_two]
  intro x hx
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp hx
  exact H.mul_mem (sub _ hb) (sub _ hc)

theorem EdgeSites.turns (d : EdgeSites (A*B) C z p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (mp : Multiple A B p) (mq : Multiple A B q) (hz : z ≠ 1) (step : p⁻¹*q = z^n)
    (hn : 0 < n) (pi : Uses A B p i) (qi : Uses A B q i)
    (left : ∀ g ∈ A, g ∈ H) (mid : ∀ g ∈ B, g ∈ H) : LocalTurns H (z^n) := by
  obtain ⟨a,ha,_⟩ := pi.2
  by_cases hit : ∃ X : Finset G, X.Nonempty ∧ (∀ x ∈ X, x ∈ H) ∧ Inside (X*(A*B)) C z
  · obtain ⟨X,hx,sub,inside⟩ := hit
    exact (inside.local_turns h2 hz hx ⟨a,ha⟩ ⟨i,pi.1⟩ hc sub left mid).power n hn
  have sep : Disjoint (rowSet A B p) (rowSet A B q) := by
    apply disjoint_left.mpr
    intro b hp hq
    have hb := rowSet_subset hp
    have inside := row_two_pads h2 bad hb (z := z) (fun v hv c h u => by
      rcases d.two v hv c h u with rfl|rfl
      · exact hp
      · exact hq) d.two
    exact hit ⟨_,⟨1,keep_one (id_shift hb) _⟩,shifts_in left hb,inside⟩
  obtain ⟨L,R,pair,l,r,e⟩ := paired_sites sep mp mq pi qi
  have inj := pair.local_free left (fun X hx sub => d.pairs l r (fun y => hit ⟨X,hx,sub,y⟩))
  have turns := (free_turns _ inj).change i
  rw [← step,e]
  refine ⟨_,?_,turns⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  apply H.mul_mem _ (mid _ pi.1)
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact H.one_mem
  · exact H.mul_mem (H.inv_mem (left _ (pair.2.2.1 true))) (left _ (pair.2.2.2.1 true))

#print axioms shifts_in
#print axioms EdgeSites.turns

end Kourovka.«20.12»

/-!
## Reducing the third site to a progression

After evaluation the tested word equalities cover each unwanted
candidate by a translate of an inactive label. The cardinality test
is needed for the unpadded grid alone.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {P X E : Finset Alphabet} {u : Alphabet} {C : Finset G}

def SquarePad (P E X : Finset Alphabet) (u : Alphabet) : Prop :=
  #P ≤ 9 ∧ (1 : Alphabet) ∈ X ∧ u ∈ X ∧ E ⊆ P ∧
    ∀ g ∈ X*E, g ∈ ({1,u,u*u} : Finset Alphabet) ∨ g ∈ X*(P \ E)

instance (P E X : Finset Alphabet) (u : Alphabet) : Decidable (SquarePad P E X u) := by
  unfold SquarePad
  infer_instance

theorem SquarePad.live (test : SquarePad P E X u) (f : Alphabet →* G)
    (size : 9 ≤ #(P.image f)) (live : ActiveIn (P.image f) C (E.image f)) :
    ActiveIn (X.image f * P.image f) C {1,f u,f u*f u} := by
  obtain ⟨cnt,_,_,sub,all⟩ := test
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := P)) (le_trans cnt size))
  intro g hg c hc un
  obtain ⟨a,ha,v,hv,rfl⟩ := mem_mul.mp hg
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (live v hv c hc (drop_multiplier (mem_image_of_mem f hx) un))
  rcases all _ (mul_mem_mul hx hw) with core|off
  · rw [← map_mul]
    simpa only [image_insert,image_singleton,map_mul,map_one] using mem_image_of_mem f core
  obtain ⟨y,hy,t,ht,e⟩ := mem_mul.mp off
  rw [← map_mul,← e,map_mul] at un
  obtain ⟨tp,out⟩ := mem_sdiff.mp ht
  obtain ⟨s,hs,eq⟩ := mem_image.mp
    (live _ (mem_image_of_mem f tp) _ hc (drop_multiplier (mem_image_of_mem f hy) un))
  exact False.elim (out ((inj (sub hs) tp eq) ▸ hs))

#print axioms SquarePad.live

def SquarePlan (z u r : Alphabet) : Prop :=
  #(alphabetA z u) < 4 ∨ u = r*r ∨ ∃ X, SquarePad (sheet z u) {1,u,r} X u

set_option maxHeartbeats 24000000 in
theorem square_x (s t : Alphabet) (hs : s ∈ halfGrid wx) (ht : t ∈ halfGrid wx)
    (sn : s ≠ 1) (tn : t ≠ 1) : SquarePlan wx (s*t⁻¹) s := by
  rw [half_x] at hs
  rw [half_x] at ht
  simp only [mem_insert,mem_singleton,sn,tn,false_or] at hs ht
  rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wx*wy⁻¹}, by decide +kernel⟩)
  · exact .inr (.inl (by decide +kernel))
  · exact .inr (.inr ⟨{1,wx*wy⁻¹*wx}, by decide +kernel⟩)
  · exact .inr (.inr ⟨{1,wy*wx⁻¹}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wy*wx}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inl (by decide +kernel))
  · exact .inr (.inr ⟨{1,wx⁻¹*wy⁻¹}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wx⁻¹*wy⁻¹*wx}, by decide +kernel⟩)
  · exact .inr (.inr ⟨{1,wx⁻¹*wy*wx⁻¹}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wx⁻¹*wy*wx}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)

set_option maxHeartbeats 24000000 in
theorem square_y (s t : Alphabet) (hs : s ∈ halfGrid wx) (ht : t ∈ halfGrid wy)
    (sn : s ≠ 1) (tn : t ≠ 1) : SquarePlan wy (s*t⁻¹) s := by
  rw [half_x] at hs
  rw [half_y] at ht
  simp only [mem_insert,mem_singleton,sn,tn,false_or] at hs ht
  rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wx*wy⁻¹}, by decide +kernel⟩)
  · exact .inr (.inr ⟨{1,wx*wy,wx⁻¹}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wy*wx⁻¹}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inl (by decide +kernel))
  · exact .inr (.inr ⟨{1,wy*wx⁻¹*wy,wy*wx⁻¹}, by decide +kernel⟩)
  · exact .inr (.inl (by decide +kernel))
  · exact .inr (.inr ⟨{1,wx⁻¹*wy⁻¹,wx⁻¹*wy⁻¹*wx⁻¹*wy⁻¹*wx}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wx⁻¹*wx⁻¹*wy,wx⁻¹*wx⁻¹*wy*wx,wx}, by decide +kernel⟩)
  · exact .inr (.inr ⟨{1,wx⁻¹*wy*wx⁻¹,wx⁻¹*wy*wx⁻¹*wy⁻¹*wx}, by decide +kernel⟩)
  · exact .inl (by decide +kernel)
  · exact .inr (.inr ⟨{1,wx⁻¹*wy*wy,wx⁻¹*wy*wy*wx⁻¹*wy*wx,wx⁻¹*wy*wx}, by decide +kernel⟩)
  · exact .inr (.inl (by decide +kernel))

#print axioms square_x
#print axioms square_y

end Kourovka.«20.12»

/-!
## From a three-term progression to powers
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C P X : Finset G} {x p i v u : G} {H : Subgroup G}

theorem Multiple.pad (d : Multiple A B p) (hx : x ∈ X) :
    Multiple (X*A) B (x*p) := by
  obtain ⟨a,ha,b,hb,c,hc,g,hg,ac,e,f⟩ := d
  exact ⟨_,mul_mem_mul hx ha,b,hb,_,mul_mem_mul hx hc,g,hg,fun h => ac (mul_left_cancel h),
    by rw [mul_assoc,e],by rw [mul_assoc,f]⟩

theorem Uses.pad (d : Uses A B p i) (hx : x ∈ X) :
    Uses (X*A) B (x*p) i := by
  obtain ⟨hi,a,ha,e⟩ := d
  exact ⟨hi,_,mul_mem_mul hx ha,by rw [mul_assoc,e]⟩

theorem ActiveIn.sites (d : ActiveIn P C {1,v,v*v}) (one : (1 : G) ∈ P)
    (mid : v ∈ P) (last : v*v ∈ P) : EdgeSites P C v 1 (v*v) := by
  refine ⟨?_,by rwa [one_mul],by rwa [mul_inv_cancel_right]⟩
  intro w hw c hc e
  have h := d w hw c hc e.1
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact False.elim (e.2 ⟨last,by rwa [mul_inv_cancel]⟩)
  · exact Or.inr rfl

theorem ActiveIn.progression (d : ActiveIn (A*B) C {1,v,v*v})
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (mp : Multiple A B 1) (mq : Multiple A B (v*v)) (hv : v ≠ 1)
    (pi : Uses A B 1 i) (qi : Uses A B (v*v) i) (mem : v ∈ A*B)
    (left : ∀ g ∈ A, g ∈ H) (mid : ∀ g ∈ B, g ∈ H) : LocalTurns H (v*v) := by
  have pair (w : G) (h : Uses A B w i) : w ∈ A*B := by
    obtain ⟨hi,a,ha,e⟩ := h
    exact mem_mul.mpr ⟨_,ha,_,hi,e⟩
  have h := d.sites (pair _ pi) mem (pair _ qi)
  simpa only [pow_two] using h.turns h2 bad hc mp mq hv
    (show (1:G)⁻¹*(v*v) = v^2 by simp [pow_two]) (by decide) pi qi left mid

theorem ActiveIn.padded_square (d : ActiveIn (X*(A*B)) C {1,u,u*u})
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty)
    (mp : Multiple A B 1) (mq : Multiple A B u) (hu : u ≠ 1)
    (pi : Uses A B 1 i) (qi : Uses A B u i) (one : (1:G) ∈ X) (ux : u ∈ X)
    (pad : ∀ g ∈ X, g ∈ H) (left : ∀ g ∈ A, g ∈ H) (mid : ∀ g ∈ B, g ∈ H) :
    LocalTurns H (u^2) := by
  rw [← mul_assoc] at d
  rw [pow_two]
  apply d.progression h2 (bad_left_pad bad X) hc
    (by simpa only [one_mul] using mp.pad one) (mq.pad ux) hu
    (by simpa only [one_mul] using pi.pad one) (qi.pad ux) _ _ mid
  · obtain ⟨hi,a,ha,e⟩ := pi.pad ux
    exact mem_mul.mpr ⟨_,ha,i,hi,e.trans (mul_one _)⟩
  · intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hw
    exact H.mul_mem (pad a ha) (left b hb)

#print axioms Multiple.pad
#print axioms Uses.pad
#print axioms ActiveIn.sites
#print axioms ActiveIn.progression
#print axioms ActiveIn.padded_square

theorem SquarePlan.apply {z r t : Alphabet} (plan : SquarePlan z t r)
    (f : Alphabet →* G) (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (hc : C.Nonempty) (ea : (alphabetA z t).image f = A)
    (eb : alphabetB.image f = B) (size : 9 ≤ #(A*B))
    (live : ActiveIn (A*B) C {1,f t,f r}) (sub : ∀ w, f w ∈ H)
    (mp : Multiple A B 1) (mq : Multiple A B (f t)) (hu : f t ≠ 1)
    (pi : Uses A B 1 i) (qi : Uses A B (f t) i) (mem : f r ∈ A*B) :
    LocalTurns H ((f t)^2) := by
  have left : ∀ a ∈ A, a ∈ H := by
    rw [← ea]
    intro a ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    exact sub _
  have mid : ∀ b ∈ B, b ∈ H := by
    rw [← eb]
    intro b hb
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    exact sub _
  rcases plan with lt|e|⟨X,test⟩
  · have h := card_image_le (s := alphabetA z t) (f := f)
    rw [ea,ca] at h
    exact False.elim (lt.not_ge h)
  · have eq : f t = f r * f r := by rw [e,map_mul]
    have ne : f r ≠ 1 := fun g => hu (by rw [eq,g,one_mul])
    rw [eq] at mq qi live ⊢
    rw [show ({1,f r*f r,f r} : Finset G) = {1,f r,f r*f r} by
      ext w;simp only [mem_insert,mem_singleton];tauto] at live
    exact (live.progression h2 bad hc mp mq ne pi qi mem left mid).power 2 (by decide)
  · have eq : (sheet z t).image f = A*B := by rw [sheet,image_mul,ea,eb]
    have h := test.live f (by rwa [eq]) (C := C) (by
      simpa only [eq,image_insert,image_singleton,map_one] using live)
    rw [eq] at h
    have one : (1:G) ∈ X.image f := by simpa only [map_one] using mem_image_of_mem f test.2.1
    apply h.padded_square h2 bad hc mp mq hu pi qi one (mem_image_of_mem f test.2.2.1) _ left mid
    intro g hg
    obtain ⟨w,_,rfl⟩ := mem_image.mp hg
    exact sub _

#print axioms SquarePlan.apply

end Kourovka.«20.12»

/-!
## Two projected steps cannot give expansion

The projected interval argument works even for elements of finite order
in the target. It only uses the strict increase forced by expansion.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G D : Type*} [Group G] [Group D] [DecidableEq G] [DecidableEq D]
variable {K : Finset G} {b : ℕ} {a z : G} {π : G →* D}

omit [DecidableEq G] [DecidableEq D] in
theorem hom_fibers (π : G →* D) : RightCosets π.ker π := by
  intro g h
  simp only [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]

def initialPowers (a : G) (n : ℕ) : Finset G := (range (n+1)).image (fun j => a^j)

theorem initialPowers.le (a : G) (n : ℕ) (π : G →* D) :
    #((initialPowers a (n+1)).image π) ≤ #((initialPowers a n).image π) + 1 := by
  unfold initialPowers
  rw [range_add_one, image_insert, image_insert]
  exact card_insert_le _ _

theorem initialPowers.next (two : ∀ s ∈ K, π s = 1 ∨ π s = π a) (n : ℕ) :
    (initialPowers a n * K).image π ⊆ (initialPowers a (n+1)).image π := by
  intro d hd
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  obtain ⟨v,hv,s,hs,rfl⟩ := mem_mul.mp hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  rw [mem_range] at hj
  rw [map_mul]
  rcases two s hs with eq|eq
  · rw [eq,mul_one]
    exact mem_image_of_mem _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  · rw [eq,← map_mul,← pow_succ]
    exact mem_image_of_mem _ (mem_image.mpr ⟨j+1,mem_range.mpr (by omega),rfl⟩)

theorem hom_three_steps (growth : ∀ T : Finset G, T.Nonempty →
    (b+1)*#T ≤ b*#(T*K)) (amen : LeftFoelner π.ker) (a : G) :
    ¬ ∀ s ∈ K, π s = 1 ∨ π s = π a := by
  intro two
  let c (n : ℕ) := #((initialPowers a n).image π)
  have inc (n : ℕ) : b*c n + c n ≤ b*c (n+1) := by
    have d := (hom_fibers π).project amen growth (initialPowers a n)
    rw [Nat.add_mul,one_mul] at d
    exact le_trans d (Nat.mul_le_mul_left _ (card_le_card (initialPowers.next two n)))
  have lo (n : ℕ) : n < c n := by
    induction n with
    | zero =>
      exact card_pos.mpr ⟨π (a^0),mem_image_of_mem _
        (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)⟩
    | succ n ih =>
      by_contra! small
      have le := Nat.mul_le_mul_left b (show c (n+1) ≤ c n by omega)
      have h := inc n
      omega
  have hi := Nat.mul_le_mul_left b (show c (b+1) ≤ c b + 1 from initialPowers.le a b π)
  rw [Nat.mul_add,mul_one] at hi
  have gt := lo b
  have le := inc b
  omega

#print axioms hom_fibers
#print axioms initialPowers.le
#print axioms initialPowers.next
#print axioms hom_three_steps

theorem TurnList.moved {L : Finset G} (l : TurnList L z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (amen : LeftFoelner π.ker) (m : ℕ) (hm : 0 < m) :
    ∃ w ∈ L, ¬ Commute (π w) (π (z^m)) := by
  let S := L.image (fun w => w*z^(m*2)*w⁻¹)
  have iso : Isolates S := l _ (by omega)
  have growth : ∀ T : Finset G, T.Nonempty →
      (#S+1)*#T ≤ #S*#(T*insert 1 S) :=
    fun _ ht => iso.strong h2 (conjugates_out h2 hz (by omega)) ht
  by_contra! fixed
  apply hom_three_steps growth amen (z^(m*2))
  intro s hs
  rcases mem_insert.mp hs with rfl|ss
  · exact Or.inl (map_one _)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ss
  have eq : Commute (π w) (π (z^(m*2))) := by
    rw [pow_mul,map_pow]
    exact (fixed w hw).pow_right _
  right
  rw [map_mul,map_inv,map_mul,eq.eq,mul_inv_cancel_right]

theorem LocalTurns.moved {H : Subgroup G} (l : LocalTurns H z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1)
    (amen : LeftFoelner π.ker) (m : ℕ) (hm : 0 < m) :
    ∃ w ∈ H, ¬ Commute (π w) (π (z^m)) := by
  obtain ⟨L,sub,h⟩ := l
  obtain ⟨w,hw,ne⟩ := h.moved h2 hz amen m hm
  exact ⟨w,sub _ hw,ne⟩

#print axioms TurnList.moved
#print axioms LocalTurns.moved

end Kourovka.«20.12»

/-!
## Short relators from a third prefix

Each entry in the two tables is checked in the group language. A
projected equality would force a short commutator of marked powers to
vanish. The square of the third ratio needs its own argument.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D : Type*} [Group D]

theorem noncommutator {a b : D} (h : ¬ Commute a b) (eq : a*b*a⁻¹*b⁻¹ = 1) : False := by
  apply h
  change a*b = b*a
  calc
    _ = (a*b*a⁻¹*b⁻¹)*(b*a) := by group
    _ = _ := by rw [eq,one_mul]

theorem one_relator {a b w r : D} (h : ¬ Commute a b) (eq : w = r) (c : D)
    (check : a*b*a⁻¹*b⁻¹ = c*(w*r⁻¹)*c⁻¹) : False := by
  apply noncommutator h
  rw [check,eq]
  group

theorem two_relators {a b w r : D} (h : ¬ Commute a b) (eq : w = r) (c d : D)
    (check : a*b*a⁻¹*b⁻¹ = c*(w*r⁻¹)*c⁻¹*(d*(r*w⁻¹)*d⁻¹)) : False := by
  apply noncommutator h
  rw [check,eq]
  group

#print axioms noncommutator
#print axioms one_relator
#print axioms two_relators

def repeatCross (s t u : D) : Prop :=
    u = s⁻¹*t⁻¹ ∨
    u = s⁻¹*s⁻¹ ∨
    u = s⁻¹*t⁻¹*s⁻¹ ∨
    u = t*s ∨
    u = t*s⁻¹ ∨
    u = s*s ∨
    u = s*t⁻¹ ∨
    u = s*t⁻¹*s⁻¹ ∨
    u = s*t*s ∨
    u = s*t*s⁻¹

def repeatMeets (s u : D) : Prop :=
  u = 1 ∨ u = s ∨ u = s⁻¹

set_option maxHeartbeats 8000000 in
theorem repeat_visible {s t u : D}
    (e1 : ¬ Commute s t) (e2 : ¬ Commute (s^2) t)
    (e3 : ¬ Commute (s^3) t)
    (cross : repeatCross s t u) : ¬ repeatMeets s u := by
  rw [pow_two] at e2
  rw [pow_succ,pow_two] at e3
  intro h
  rcases cross with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases h with eq|eq|eq
    · exact two_relators e1 eq.symm (s) (1) (by group)
    · exact two_relators e3 eq.symm (s*s) (s⁻¹) (by group)
    · exact two_relators e1 eq.symm (s*s) (s) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e2 eq.symm (s*s) (t) (by group; norm_num [pow_succ,mul_assoc])
    · exact two_relators e3 eq.symm (s*s) (t) (by group; norm_num [pow_succ,mul_assoc])
    · exact two_relators e1 eq.symm (s*s) (t) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e3 eq.symm (s*s) (s⁻¹) (by group)
    · exact two_relators e1 eq (s*t) (s⁻¹) (by group)
    · exact two_relators e1 eq.symm (s) (1) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e2 eq (s*s) (t) (by group; norm_num [pow_succ,mul_assoc])
    · exact two_relators e1 eq (s*s) (t) (by group)
    · exact two_relators e3 eq (s*s) (t) (by group; norm_num [pow_succ,mul_assoc])
  · rcases h with eq|eq|eq
    · exact two_relators e1 eq.symm (s) (1) (by group)
    · exact two_relators e3 eq.symm (s*s) (s⁻¹) (by group)
    · exact two_relators e1 eq.symm (s*s) (s) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e3 eq.symm (s*s) (s⁻¹) (by group)
    · exact two_relators e1 eq (s⁻¹*s⁻¹) (t) (by group)
    · exact two_relators e1 eq.symm (s) (1) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e3 eq (s*s) (s⁻¹) (by group)
    · exact two_relators e3 eq (s*s) (s⁻¹) (by group)
    · exact two_relators e3 eq (s*s) (s⁻¹) (by group)
  · rcases h with eq|eq|eq
    · exact two_relators e3 eq (s*s) (s⁻¹) (by group)
    · exact two_relators e3 eq (s*s) (s⁻¹) (by group)
    · exact two_relators e3 eq (s*s) (s⁻¹) (by group)

#print axioms repeat_visible

def mixedCross (s t u : D) (last : Prop) : Prop :=
    u = s⁻¹*t⁻¹ ∨
    u = s⁻¹*t ∨
    u = t*s ∨
    u = t*t ∨
    u = t*s*t ∨
    u = s*s ∨
    u = s*t⁻¹ ∨
    u = s*s*t ∨
    u = s*t*s ∨
    u = s*t*t ∨
    (u = s*t*s*t ∧ last)

def mixedMeets (s u : D) (t : D) : Prop :=
  u = 1 ∨ u = s ∨ u = t ∨ u = s*t

set_option maxHeartbeats 8000000 in
theorem mixed_visible {s t u : D}
    (e1 : ¬ Commute s t) (e2 : ¬ Commute (s^2) t)
    (e3 : ¬ Commute s (t^2))
    (cross : mixedCross s t u (u ≠ 1)) : ¬ mixedMeets s u t := by
  rw [pow_two] at e2 e3
  intro h
  rcases cross with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨rfl,endpt⟩
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq.symm (s) (1) (by group)
    · exact two_relators e1 eq (s*t) (1) (by group)
    · exact two_relators e3 eq.symm (s) (1) (by group)
    · exact two_relators e3 eq (s*t*t) (1) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq (s*s) (s) (by group)
    · exact two_relators e1 eq (s*s) (s) (by group)
    · exact two_relators e1 eq.symm (s*s) (t) (by group)
    · exact two_relators e2 eq.symm (s*s) (t) (by group; norm_num [pow_succ,mul_assoc])
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (t⁻¹) (1) (by group)
    · exact one_relator e1 eq.symm (1) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e3 eq (s) (1) (by group)
    · exact two_relators e3 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq (t⁻¹) (1) (by group)
    · exact two_relators e2 eq (s*t⁻¹) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
    · exact two_relators e1 eq (s) (1) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e2 eq (s*s) (t) (by group; norm_num [pow_succ,mul_assoc])
    · exact two_relators e1 eq (s*s) (t) (by group)
    · exact two_relators e1 eq.symm (s) (1) (by group)
    · exact two_relators e3 eq.symm (s*t*s⁻¹) (s⁻¹) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq.symm (s) (1) (by group)
    · exact two_relators e1 eq (t*s⁻¹) (t) (by group)
    · exact two_relators e3 eq.symm (s) (1) (by group)
    · exact two_relators e3 eq (t⁻¹*s⁻¹) (t*t) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq (s*t) (t) (by group)
    · exact two_relators e1 eq.symm (s⁻¹*s⁻¹) (t) (by group)
    · exact two_relators e2 eq (s*s) (t) (by group; norm_num [pow_succ,mul_assoc])
    · exact two_relators e1 eq (s*s) (t) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq.symm (s*t) (1) (by group)
    · exact two_relators e1 eq (s*t) (s⁻¹) (by group)
    · exact two_relators e3 eq.symm (s*t) (1) (by group)
    · exact two_relators e1 eq (t⁻¹*s⁻¹) (s⁻¹) (by group)
  · rcases h with eq|eq|eq|eq
    · exact two_relators e1 eq.symm (s*t*s⁻¹) (1) (by group)
    · exact two_relators e3 eq.symm (t⁻¹*s⁻¹) (t*t) (by group)
    · exact two_relators e1 eq (s*t) (s⁻¹) (by group)
    · exact two_relators e1 eq.symm (t*s⁻¹) (t) (by group)
  · rcases h with eq|eq|eq|eq
    · exact endpt eq
    · exact two_relators e1 eq (t⁻¹*s⁻¹) (s⁻¹) (by group)
    · exact two_relators e1 eq.symm (s*t) (1) (by group)
    · exact two_relators e1 eq (s*t) (s⁻¹) (by group)

#print axioms mixed_visible

end Kourovka.«20.12»

/-!
## The possible values of the relative translation

Multiply one noncentral entry of the first half by the inverse of
one noncentral entry of the second. Values identifying rows are
discarded in the original group before mapping to another group.
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {D G : Type*} [Group D] [Group G] [DecidableEq D]

def CrossAt (s t u z r : D) : Prop :=
  ∃ a ∈ ({s⁻¹,t,s,s*t} : Finset D), ∃ b ∈ ({s⁻¹,t,z⁻¹,z⁻¹*r} : Finset D), u = a*b⁻¹

set_option maxHeartbeats 2000000 in
theorem repeat_list {s t u : D} (cross : CrossAt s t u (s⁻¹) (t))
    (apart : ¬ repeatMeets s u) : repeatCross s t u := by
  obtain ⟨a,ha,b,hb,e⟩ := cross
  simp only [mem_insert,mem_singleton,inv_inv] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> rw [e]
  · exfalso; apply apart; rw [e]; left; group
  · left; group
  · right; left; group
  · right; right; left; group
  · right; right; right; left; group
  · exfalso; apply apart; rw [e]; left; group
  · right; right; right; right; left; group
  · exfalso; apply apart; rw [e]; right; right; group
  · right; right; right; right; right; left; group
  · right; right; right; right; right; right; left; group
  · exfalso; apply apart; rw [e]; left; group
  · right; right; right; right; right; right; right; left; group
  · right; right; right; right; right; right; right; right; left; group
  · exfalso; apply apart; rw [e]; right; left; group
  · right; right; right; right; right; right; right; right; right; group
  · exfalso; apply apart; rw [e]; left; group

#print axioms repeat_list

set_option maxHeartbeats 2000000 in
theorem mixed_list {s t u : D} (cross : CrossAt s t u (t) (s⁻¹))
    (apart : ¬ mixedMeets s u t) : mixedCross s t u True := by
  obtain ⟨a,ha,b,hb,e⟩ := cross
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> rw [e]
  · exfalso; apply apart; rw [e]; left; group
  · left; group
  · right; left; group
  · exfalso; apply apart; rw [e]; right; right; left; group
  · right; right; left; group
  · exfalso; apply apart; rw [e]; left; group
  · right; right; right; left; group
  · right; right; right; right; left; group
  · right; right; right; right; right; left; group
  · right; right; right; right; right; right; left; group
  · exfalso; apply apart; rw [e]; right; right; right; group
  · right; right; right; right; right; right; right; left; group
  · right; right; right; right; right; right; right; right; left; group
  · exfalso; apply apart; rw [e]; right; left; group
  · right; right; right; right; right; right; right; right; right; left; group
  · right; right; right; right; right; right; right; right; right; right; exact ⟨by group,trivial⟩

#print axioms mixed_list

omit [DecidableEq D] in
theorem repeatCross.map {s t u : D} (d : repeatCross s t u) (π : D →* G) :
    repeatCross (π s) (π t) (π u) := by
  unfold repeatCross at *
  rcases d with e|e|e|e|e|e|e|e|e|e <;> simp [e]

omit [DecidableEq D] in
theorem mixedCross.map {s t u : D} (d : mixedCross s t u True) (π : D →* G)
    (exc : u = s*t*s*t → π u ≠ 1) :
    mixedCross (π s) (π t) (π u) (π u ≠ 1) := by
  unfold mixedCross at *
  rcases d with e|e|e|e|e|e|e|e|e|e|⟨e,_⟩ <;> simp [e]
  have f := exc e
  simp [e] at f
  simp [f]

#print axioms repeatCross.map
#print axioms mixedCross.map

end Kourovka.«20.12»
