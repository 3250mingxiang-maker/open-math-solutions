import FormalConjecturesUtil

/-!
# Local actions on eight coordinates and four ternary labels

The first example tests a stronger auxiliary statement. Its two groups are
concrete subgroups of permutations proved linear over ZMod 5. No ambient
group with these Sylow minima is assumed. The later ternary sections give
a large signed example and prove the sharp bounds in section 14.2 under
the four distinct Frobenius-pair hypothesis.
-/

namespace LocalObstruction

open Equiv

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev F := ZMod 5
abbrev Plane := F × F
abbrev Four := Plane × Plane
abbrev Eight := Four × Four

variable {V : Type}

def Below (A : Subgroup (Perm V)) (v u : V) : Prop :=
  ∀ g ∈ A, g v = v → g u = u

def Same (A : Subgroup (Perm V)) (v u : V) : Prop :=
  ∃ g ∈ A, g v = u

def ExponentBound (A : Subgroup (Perm V)) (n : ℕ) : Prop :=
  ∀ g ∈ A, g ^ n = 1

def Linear [AddCommMonoid V] [Module F V] (A : Subgroup (Perm V)) : Prop :=
  ∀ g ∈ A, (∀ v w, g (v+w) = g v + g w) ∧ ∀ (c : F) v, g (c • v) = c • g v

def straight (g h : Perm V) : Perm (V × V) := prodCongr g h

def crossed (g h : Perm V) : Perm (V × V) :=
  (prodComm V V).trans (prodCongr g h)

/-- A direct square, optionally extended by swapping the two factors. -/
def doubled (A : Subgroup (Perm V)) (swap : Bool) : Subgroup (Perm (V × V)) where
  carrier := {k | ∃ g ∈ A, ∃ h ∈ A, k = straight g h ∨ (swap = true ∧ k = crossed g h)}
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, Or.inl rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl | ⟨e,rfl⟩⟩ ⟨c, hc, d, hd, rfl | ⟨e',rfl⟩⟩
    · exact ⟨a*c, A.mul_mem ha hc, b*d, A.mul_mem hb hd, Or.inl rfl⟩
    · exact ⟨a*c, A.mul_mem ha hc, b*d, A.mul_mem hb hd, Or.inr ⟨e',rfl⟩⟩
    · exact ⟨a*d, A.mul_mem ha hd, b*c, A.mul_mem hb hc, Or.inr ⟨e,rfl⟩⟩
    · exact ⟨a*d, A.mul_mem ha hd, b*c, A.mul_mem hb hc, Or.inl rfl⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl | ⟨e,rfl⟩⟩
    · exact ⟨a⁻¹, A.inv_mem ha, b⁻¹, A.inv_mem hb, Or.inl rfl⟩
    · exact ⟨b⁻¹, A.inv_mem hb, a⁻¹, A.inv_mem ha, Or.inr ⟨e,rfl⟩⟩

theorem doubled_linear [AddCommMonoid V] [Module F V] {A : Subgroup (Perm V)}
    (h : Linear A) (b : Bool) : Linear (doubled A b) := by
  rintro _ ⟨a, ha, c, hc, rfl | ⟨-,rfl⟩⟩
  · exact ⟨fun v w => Prod.ext ((h a ha).1 v.1 w.1) ((h c hc).1 v.2 w.2),
           fun r v => Prod.ext ((h a ha).2 r v.1) ((h c hc).2 r v.2)⟩
  · exact ⟨fun v w => Prod.ext ((h a ha).1 v.2 w.2) ((h c hc).1 v.1 w.1),
           fun r v => Prod.ext ((h a ha).2 r v.2) ((h c hc).2 r v.1)⟩

theorem straight_pow (g h : Perm V) (n : ℕ) :
    (straight g h)^n = straight (g^n) (h^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl

theorem direct_exp {A : Subgroup (Perm V)} {n : ℕ} (h : ExponentBound A n) :
    ExponentBound (doubled A false) n := by
  rintro _ ⟨a, ha, c, hc, rfl | ⟨e,rfl⟩⟩
  · rw [straight_pow, h a ha, h c hc]; rfl
  · cases e

theorem wreath_exp {A : Subgroup (Perm V)} {n : ℕ} (h : ExponentBound A n) :
    ExponentBound (doubled A true) (2*n) := by
  intro g hg
  have hg2 : g^2 ∈ doubled A false := by
    rw [sq]
    obtain ⟨a,ha,c,hc,rfl | ⟨-,rfl⟩⟩ := hg
    · exact ⟨a*a,A.mul_mem ha ha,c*c,A.mul_mem hc hc,Or.inl rfl⟩
    · exact ⟨a*c,A.mul_mem ha hc,c*a,A.mul_mem hc ha,Or.inl rfl⟩
  rw [pow_mul]
  exact direct_exp h _ hg2

theorem prime_power {A : Subgroup (Perm V)} {p k : ℕ} (h : ExponentBound A (p^k)) :
    IsPGroup p A := by
  intro g
  refine ⟨k, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow]
  exact h g g.property

theorem components {A : Subgroup (Perm V)} {b : Bool} {v u : V × V}
    (h : Below (doubled A b) v u) : Below A v.1 u.1 ∧ Below A v.2 u.2 := by
  constructor
  · intro g hg he
    exact congrArg Prod.fst (h (straight g 1) ⟨g,hg,1,A.one_mem,Or.inl rfl⟩
      (Prod.ext he rfl))
  · intro g hg he
    exact congrArg Prod.snd (h (straight 1 g) ⟨1,A.one_mem,g,hg,Or.inl rfl⟩
      (Prod.ext rfl he))

theorem preserve_match {A : Subgroup (Perm V)} {v u : V × V}
    (h : Below (doubled A true) v u) (s : Same A v.1 v.2) : Same A u.1 u.2 := by
  obtain ⟨g,hg,he⟩ := s
  have hf : g⁻¹ v.2 = v.1 := by rw [← he]; exact g.symm_apply_apply _
  exact ⟨g,hg,congrArg Prod.snd (h (crossed g⁻¹ g)
    ⟨g⁻¹,A.inv_mem hg,g,hg,Or.inr ⟨rfl,rfl⟩⟩ (Prod.ext hf he))⟩

theorem match_pair {A : Subgroup (Perm V)} {v u : V × V} (b : Bool)
    (s : Same A v.1 u.1) (t : Same A v.2 u.2) : Same (doubled A b) v u := by
  obtain ⟨g,hg,he⟩ := s
  obtain ⟨k,hk,hf⟩ := t
  exact ⟨straight g k,⟨g,hg,k,hk,Or.inl rfl⟩,Prod.ext he hf⟩

theorem undo {A : Subgroup (Perm V)} {u v : V} {g : Perm V}
    (hg : g ∈ A) (h : Below A v (g u)) : Below A (g⁻¹ v) u := by
  intro k hk he
  have hm := h (g*k*g⁻¹) (A.mul_mem (A.mul_mem hg hk) (A.inv_mem hg))
  have : g (k (g⁻¹ v)) = v := by rw [he]; exact g.apply_symm_apply _
  have hr := hm this
  change g (k (g⁻¹ (g u))) = g u at hr
  rw [show g⁻¹ (g u) = u from g.symm_apply_apply _] at hr
  exact g.injective hr

def scales : Subgroup (Perm F) where
  carrier := {g | ∃ a : F, a ≠ 0 ∧ ∀ x, g x = a*x}
  one_mem' := ⟨1,one_ne_zero,fun x => (one_mul x).symm⟩
  mul_mem' := by
    rintro g h ⟨a,ha,f⟩ ⟨b,hb,k⟩
    exact ⟨a*b,mul_ne_zero ha hb,fun x => by rw [Perm.mul_apply, f, k, mul_assoc]⟩
  inv_mem' := by
    rintro g ⟨a,ha,f⟩
    refine ⟨a⁻¹,inv_ne_zero ha,fun x => ?_⟩
    apply g.injective
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply _, f, mul_inv_cancel_left₀ ha]

theorem scales_linear : Linear scales := by
  rintro g ⟨a,-,h⟩
  constructor
  · intro v w
    rw [h,h,h,mul_add]
  · intro c v
    change g (c*v) = c*g v
    rw [h,h,mul_left_comm]

theorem scales_exp : ExponentBound scales 4 := by
  rintro g ⟨a,ha,h⟩
  have h4 : a^4 = 1 := (show ∀ b : F, b ≠ 0 → b^4 = 1 by decide) a ha
  apply Perm.ext
  intro x
  simp only [show 4 = 3+1 from rfl, pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, h]
  calc
    _ = a^4*x := by ring
    _ = _ := by rw [h4, one_mul]

abbrev H2 := doubled scales true
abbrev H4 := doubled H2 true
abbrev H8 := doubled H4 true

theorem match_nonzero {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : Same scales x y := by
  let a := y/x
  have ha : a ≠ 0 := div_ne_zero hy hx
  exact ⟨Equiv.mulLeft₀ a ha, ⟨a,ha,fun _ => rfl⟩, div_mul_cancel₀ y hx⟩

theorem force_one {x : F} (h : Below scales x 1) : x ≠ 0 := by
  intro he
  have ht : (2:F) ≠ 0 := by decide
  have z := h (Equiv.mulLeft₀ 2 ht) ⟨2,ht,fun _ => rfl⟩ (by
    change 2*x=x
    rw [he,mul_zero])
  exact (show (2:F)*1 ≠ 1 by decide) z

theorem different : ¬Same scales 0 1 := by
  rintro ⟨g,⟨a,-,h⟩,he⟩
  rw [h,mul_zero] at he
  exact zero_ne_one he

theorem mixed {v : Plane} (h : Below H2 v (0,1)) : v.1 = 0 ∧ v.2 ≠ 0 := by
  have hv := force_one (components h).2
  exact ⟨by_contradiction fun e => different (preserve_match h (match_nonzero e hv)), hv⟩

theorem matches_mixed {v : Plane} (hv : v ≠ 0) (z : v.1 = 0 ∨ v.2 = 0)
    {w : Plane} (hw : w.1 = 0 ∧ w.2 ≠ 0) : Same H2 v w := by
  rcases z with e | e
  · have f : v.2 ≠ 0 := fun h => hv (Prod.ext e h)
    exact match_pair true ⟨1,scales.one_mem,e.trans hw.1.symm⟩ (match_nonzero f hw.2)
  · have f : v.1 ≠ 0 := fun h => hv (Prod.ext h e)
    obtain ⟨g,hg,he⟩ := match_nonzero f hw.2
    exact ⟨crossed 1 g,⟨1,scales.one_mem,g,hg,Or.inr ⟨rfl,rfl⟩⟩,
      Prod.ext (e.trans hw.1.symm) he⟩

theorem zero_fixed {T : Type} [AddCommMonoid T] [Module F T] {A : Subgroup (Perm T)}
    (h : Linear A) {g : Perm T} (hg : g ∈ A) : g 0 = 0 := by
  simpa only [zero_smul] using (h g hg).2 0 0

theorem zero_detected {T : Type} [AddCommMonoid T] [Module F T] {A : Subgroup (Perm T)}
    (h : Linear A) {g : Perm T} (hg : g ∈ A) {x : T} (hx : g x = 0) : x = 0 :=
  g.injective (hx.trans (zero_fixed h hg).symm)

def target : Eight := (((0,0),(0,1)),((1,1),(0,1)))
def Active (v : Eight) : Prop := v.1.1 ≠ 0 ∧ v.1.2 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0

theorem no_pair_match : ¬ Same H4 target.1 target.2 := by
  rintro ⟨g, ⟨a,ha,b,hb,rfl | ⟨-,rfl⟩⟩,h⟩
  · have z : a 0 = (1,1) := congrArg Prod.fst h
    rw [zero_fixed (doubled_linear scales_linear true) ha] at z
    exact (show (0:Plane) ≠ (1,1) by decide) z
  · have z : b 0 = (0,1) := congrArg Prod.snd h
    rw [zero_fixed (doubled_linear scales_linear true) hb] at z
    exact (show (0:Plane) ≠ (0,1) by decide) z

theorem no_active {v : Eight} (h : Below H8 v target) (ha : Active v) : False := by
  have a := (components h).1
  have b := (components h).2
  have c := mixed (components a).2
  have d := mixed (components b).2
  have e := force_one (components (components b).1).1
  have f := force_one (components (components b).1).2
  have q : ¬ (v.1.1.1 = 0 ∨ v.1.1.2 = 0) := by
    intro z
    obtain ⟨g,hg,he⟩ := preserve_match a (matches_mixed ha.1 z c)
    have m : g 0 = (0,1) := he
    rw [zero_fixed (doubled_linear scales_linear true) hg] at m
    exact (show (0:Plane) ≠ (0,1) by decide) m
  apply no_pair_match
  apply preserve_match h
  refine match_pair true (match_pair true ?_ ?_) (matches_mixed ha.2.1 (Or.inl c.1) d)
  · exact match_nonzero (fun z => q (Or.inl z)) e
  · exact match_nonzero (fun z => q (Or.inr z)) f

def Live (v : Four) : Prop := v.1 ≠ 0 ∧ v.2 ≠ 0

theorem live_map {A : Subgroup (Perm Plane)} (h : Linear A) {b : Bool}
    {g : Perm Four} (hg : g ∈ doubled A b) {v : Four} (hv : Live v) : Live (g v) := by
  rcases hg with ⟨a,ha,c,hc,rfl | ⟨-,rfl⟩⟩
  · exact ⟨fun z => hv.1 (zero_detected h ha z), fun z => hv.2 (zero_detected h hc z)⟩
  · exact ⟨fun z => hv.2 (zero_detected h ha z), fun z => hv.1 (zero_detected h hc z)⟩

theorem active_map {A : Subgroup (Perm Plane)} (h : Linear A) {b : Bool}
    {g : Perm Eight} (hg : g ∈ doubled (doubled A b) b)
    {v : Eight} (hv : Active v) : Active (g v) := by
  have h1 : Live v.1 := ⟨hv.1,hv.2.1⟩
  have h2 : Live v.2 := hv.2.2
  rcases hg with ⟨a,ha,c,hc,rfl | ⟨-,rfl⟩⟩
  · exact ⟨(live_map h ha h1).1,(live_map h ha h1).2,live_map h hc h2⟩
  · exact ⟨(live_map h ha h2).1,(live_map h ha h2).2,live_map h hc h1⟩

def turn : Perm Plane where
  toFun v := (-v.2, v.1-v.2)
  invFun v := (v.2-v.1,-v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

theorem turn_mul : turn*turn = turn⁻¹ := by
  apply Perm.ext
  rintro ⟨a,b⟩
  change (- (a-b), -b-(a-b)) = (b-a,-a)
  apply Prod.ext <;> dsimp <;> ring

theorem turn_inv_mul : turn⁻¹*turn⁻¹ = turn := by
  rw [← mul_inv_rev, turn_mul, inv_inv]

def rotations : Subgroup (Perm Plane) where
  carrier := {g | g=1 ∨ g=turn ∨ g=turn⁻¹}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g h (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp [turn_mul, turn_inv_mul]
  inv_mem' := by
    rintro g (rfl|rfl|rfl) <;> simp

theorem rotations_linear : Linear rotations := by
  rintro g (rfl|rfl|rfl)
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩
      change (-(b+d),a+c-(b+d)) = (-b + -d,(a-b)+(c-d))
      apply Prod.ext <;> dsimp <;> ring
    · rintro c ⟨a,b⟩
      change (-(c*b),c*a-c*b) = (c*(-b),c*(a-b))
      apply Prod.ext <;> dsimp <;> ring
  · constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩
      change (b+d-(a+c),-(a+c)) = (b-a+(d-c),-a + -c)
      apply Prod.ext <;> dsimp <;> ring
    · rintro c ⟨a,b⟩
      change (c*b-c*a,-(c*a)) = (c*(b-a),c*(-a))
      apply Prod.ext <;> dsimp <;> ring

theorem rotations_exp : ExponentBound rotations 3 := by
  have t : turn^3 = 1 := by rw [show 3=2+1 from rfl,pow_succ,sq,turn_mul,inv_mul_cancel]
  rintro g (rfl|rfl|rfl)
  · exact one_pow _
  · exact t
  · rw [inv_pow,t,inv_one]

theorem rot_live {v u : Plane} (h : Below rotations v u) (hu : u ≠ 0) : v ≠ 0 := by
  rintro rfl
  have ht : turn ∈ rotations := Or.inr (Or.inl rfl)
  have m := h turn ht (zero_fixed rotations_linear ht)
  exact hu ((show ∀ w : Plane, turn w = w → w = 0 by decide) u m)

abbrev T4 := doubled rotations false
abbrev T8 := doubled T4 false
def other : Eight := (((1,0),(1,0)),((1,0),(1,0)))

theorem below_active {v u : Eight} (h : Below T8 v u) (hu : Active u) : Active v :=
  ⟨rot_live (components (components h).1).1 hu.1,
   rot_live (components (components h).1).2 hu.2.1,
   rot_live (components (components h).2).1 hu.2.2.1,
   rot_live (components (components h).2).2 hu.2.2.2⟩

/-- The independent linear tests at 2 and 3 can be incompatible even
with arbitrary conjugation of each target inside its own acting group. -/
theorem no_common :
    ¬ ∃ (v : Eight) (g h : Perm Eight), g ∈ H8 ∧ h ∈ T8 ∧
      Below H8 v (g target) ∧ Below T8 v (h other) := by
  rintro ⟨v,g,h,hg,hh,h2,h3⟩
  have av := below_active h3 (active_map rotations_linear hh (by unfold Active; decide))
  exact no_active (undo hg h2)
    (active_map (doubled_linear scales_linear true) (H8.inv_mem hg) av)

theorem auxiliary_failure :
    Nat.card Eight = 5^8 ∧ Linear H8 ∧ Linear T8 ∧ IsPGroup 2 H8 ∧ IsPGroup 3 T8 ∧
    ¬ ∃ (v : Eight) (g h : Perm Eight), g ∈ H8 ∧ h ∈ T8 ∧
      Below H8 v (g target) ∧ Below T8 v (h other) := by
  refine ⟨?_, doubled_linear (doubled_linear (doubled_linear scales_linear true) true) true,
    doubled_linear (doubled_linear rotations_linear false) false,
    prime_power (k:=5) (wreath_exp (wreath_exp (wreath_exp scales_exp))),
    prime_power (k:=1) (direct_exp (direct_exp rotations_exp)), no_common⟩
  simp only [Eight, Four, Plane, F, Nat.card_prod, Nat.card_zmod]
  norm_num

def Fix (A : Subgroup (Perm V)) (v : V) : Set (Perm V) :=
  {g | g ∈ A ∧ g v = v}

theorem reverse_of_match [Finite V] {A : Subgroup (Perm V)} {v u : V}
    (s : Same A u v) (h : Below A v u) : Below A u v := by
  obtain ⟨g,hg,rfl⟩ := s
  have hv (c : Fix A u) : (g * c.val * g⁻¹) (g u) = g u := by
    change g (c.val (g⁻¹ (g u))) = g u
    rw [show g⁻¹ (g u) = u from g.symm_apply_apply _, c.property.2]
  have hm (c : Fix A u) : g * c.val * g⁻¹ ∈ A :=
    A.mul_mem (A.mul_mem hg c.property.1) (A.inv_mem hg)
  let f : Fix A u → Fix A u := fun c =>
    ⟨g * c.val * g⁻¹,hm c,h _ (hm c) (hv c)⟩
  have inj : Function.Injective f := by
    intro a b he
    have eq : g*a.val*g⁻¹ = g*b.val*g⁻¹ := congrArg Subtype.val he
    exact Subtype.ext (mul_left_cancel (mul_right_cancel eq))
  intro k hk he
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective inj ⟨k,hk,he⟩
  have eq : g*c.val*g⁻¹ = k := congrArg Subtype.val hc
  rw [← eq]
  exact hv c

theorem target_minimal :
    Minimal (· ∈ Set.range (Fix H8)) (Fix H8 target) := by
  refine ⟨⟨target,rfl⟩,?_⟩
  rintro _ ⟨v,rfl⟩ hs
  have h : Below H8 v target := fun g hg he => (hs ⟨hg,he⟩).2
  have c := mixed (components (components h).1).2
  have d := mixed (components (components h).2).2
  have e := force_one (components (components (components h).2).1).1
  have f := force_one (components (components (components h).2).1).2
  have z : v.1.1 = 0 := by
    by_contra h0
    exact no_active h ⟨h0,fun h1 => c.2 (congrArg Prod.snd h1),
      fun h2 => e (congrArg Prod.fst h2),fun h3 => d.2 (congrArg Prod.snd h3)⟩
  have same : Same H8 target v := by
    refine match_pair true (match_pair true ?_ ?_) (match_pair true ?_ ?_)
    · exact ⟨1,H2.one_mem,z.symm⟩
    · exact match_pair true ⟨1,scales.one_mem,c.1.symm⟩ (match_nonzero one_ne_zero c.2)
    · exact match_pair true (match_nonzero one_ne_zero e) (match_nonzero one_ne_zero f)
    · exact match_pair true ⟨1,scales.one_mem,d.1.symm⟩ (match_nonzero one_ne_zero d.2)
  exact fun _ hk => ⟨hk.1,reverse_of_match same h _ hk.1 hk.2⟩

theorem rotations_free {v : Plane} (hv : v ≠ 0) {g : Perm Plane}
    (hg : g ∈ rotations) (h : g v = v) : g = 1 := by
  have ne : turn v ≠ v := fun m =>
    hv ((show ∀ w : Plane, turn w = w → w = 0 by decide) v m)
  rcases hg with rfl|rfl|rfl
  · rfl
  · exact (ne h).elim
  · have t : turn (turn⁻¹ v) = v := turn.apply_symm_apply v
    rw [h] at t
    exact (ne t).elim

theorem free_direct {A : Subgroup (Perm V)} {v : V × V}
    (h₁ : ∀ g ∈ A, g v.1 = v.1 → g = 1)
    (h₂ : ∀ g ∈ A, g v.2 = v.2 → g = 1) :
    ∀ g ∈ doubled A false, g v = v → g = 1 := by
  rintro _ ⟨a,ha,b,hb,rfl|⟨e,-⟩⟩ h
  · rw [h₁ a ha (congrArg Prod.fst h),h₂ b hb (congrArg Prod.snd h)]
    rfl
  · cases e

theorem other_minimal :
    Minimal (· ∈ Set.range (Fix T8)) (Fix T8 other) := by
  have one : ∀ g ∈ rotations, g (1,0) = (1,0) → g = 1 :=
    fun _ hg he => rotations_free (by decide : (1,0) ≠ (0 : Plane)) hg he
  have t : ∀ g ∈ T8, g other = other → g = 1 :=
    free_direct (v := other) (free_direct one one) (free_direct one one)
  refine ⟨⟨other,rfl⟩,?_⟩
  rintro _ ⟨v,rfl⟩ - g ⟨hg,he⟩
  rw [t g hg he]
  exact ⟨T8.one_mem,rfl⟩

/- A signed permutation example of rank 128. The chain construction uses
only the actual action at the leaves and the two-child group defined above. -/

theorem same_symm {A : Subgroup (Perm V)} {v u : V} (s : Same A v u) :
    Same A u v := by
  obtain ⟨g,hg,rfl⟩ := s
  exact ⟨g⁻¹,A.inv_mem hg,g.symm_apply_apply _⟩

theorem same_trans {A : Subgroup (Perm V)} {v w u : V} (s : Same A v w)
    (t : Same A w u) : Same A v u := by
  obtain ⟨g,hg,rfl⟩ := s
  obtain ⟨k,hk,rfl⟩ := t
  exact ⟨k*g,A.mul_mem hk hg,rfl⟩

theorem match_cross {A : Subgroup (Perm V)} {v u : V × V}
    (s : Same A v.1 u.2) (t : Same A v.2 u.1) : Same (doubled A true) v u := by
  obtain ⟨g,hg,he⟩ := s
  obtain ⟨k,hk,hf⟩ := t
  exact ⟨crossed k g,⟨k,hk,g,hg,Or.inr ⟨rfl,rfl⟩⟩,Prod.ext hf he⟩

variable {n m : ℕ}

/-- A list of inequivalent types, ordered so that decreasing a point
stabilizer can only increase the index of its type. -/
def Chain (A : Subgroup (Perm V)) (f : Fin n → V) : Prop :=
  (∀ i j, Same A (f i) (f j) → i = j) ∧
  ∀ i w, Below A w (f i) → ∃ j, i ≤ j ∧ Same A w (f j)

def Pairs (d : Fin m → Fin n × Fin n) : Prop :=
  (∀ i j, (d i = d j ∨ d i = (d j).swap) → i=j) ∧
  ∀ i a b, (d i).1 ≤ a → (d i).2 ≤ b → (a=b → (d i).1 = (d i).2) →
    ∃ j, i ≤ j ∧ (d j = (a,b) ∨ d j = (b,a))

def pairsOf (f : Fin n → V) (d : Fin m → Fin n × Fin n) (i : Fin m) : V × V :=
  (f (d i).1, f (d i).2)

theorem make_chain {A : Subgroup (Perm V)} {f : Fin n → V} {d : Fin m → Fin n × Fin n}
    (ch : Chain A f) (pd : Pairs d) : Chain (doubled A true) (pairsOf f d) := by
  constructor
  · rintro i j ⟨g,⟨s,hs,t,ht,rfl|⟨-,rfl⟩⟩,eq⟩
    · apply pd.1 i j
      left
      exact Prod.ext (ch.1 _ _ ⟨s,hs,congrArg Prod.fst eq⟩)
        (ch.1 _ _ ⟨t,ht,congrArg Prod.snd eq⟩)
    · apply pd.1 i j
      right
      exact Prod.ext (ch.1 _ _ ⟨t,ht,congrArg Prod.snd eq⟩)
        (ch.1 _ _ ⟨s,hs,congrArg Prod.fst eq⟩)
  · intro i w h
    obtain ⟨a,ha,sa⟩ := ch.2 (d i).1 w.1 (components h).1
    obtain ⟨b,hb,sb⟩ := ch.2 (d i).2 w.2 (components h).2
    have he : a = b → (d i).1 = (d i).2 := by
      rintro rfl
      exact ch.1 _ _ (preserve_match h (same_trans sa (same_symm sb)))
    obtain ⟨j,hj,k⟩ := pd.2 i a b ha hb he
    refine ⟨j,hj,?_⟩
    unfold pairsOf
    rcases k with e | e
    · rw [e]
      exact match_pair true sa sb
    · rw [e]
      exact match_cross sa sb

def besideLast (k : ℕ) (i : Fin k) : Fin (k+1) × Fin (k+1) :=
  (i.castSucc, Fin.last k)

theorem last_pairs (k : ℕ) : Pairs (besideLast k) := by
  constructor
  · intro i j he
    simp only [besideLast,Prod.swap_prod_mk,Prod.mk.injEq] at he
    rcases he with h|h
    · exact Fin.ext (congrArg (fun x : Fin (k+1) => x.val) h.1)
    · exact ((ne_of_lt i.isLt) (congrArg Fin.val h.1)).elim
  · intro i a b ha hb hd
    simp only [besideLast] at ha hb hd
    have e : b = Fin.last k := Fin.ext (le_antisymm (Nat.le_of_lt_succ b.isLt) hb)
    have h : a.val < k := by
      refine lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) ?_
      intro he
      have eq := hd ((show a = Fin.last k from Fin.ext he).trans e.symm)
      exact (ne_of_lt i.isLt) (congrArg Fin.val eq)
    exact ⟨⟨a.val,h⟩,ha,Or.inl (Prod.ext (Fin.ext rfl) e.symm)⟩

theorem shorten {A : Subgroup (Perm V)} {f : Fin (n+1) → V} (ch : Chain A f) :
    Chain (doubled A true) (pairsOf f (besideLast n)) :=
  make_chain ch (last_pairs n)

abbrev Ternary := ZMod 3
def signs : Subgroup (Perm Ternary) where
  carrier := {g | g 0 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a (b 0) = 0
    exact (congrArg a hb).trans ha
  inv_mem' := by
    intro a ha
    exact a.injective ((a.apply_symm_apply 0).trans (Eq.symm ha))

def two : Fin 2 → Ternary := ![0,1]
def three : Fin 3 → Fin 2 × Fin 2 := ![(0,0),(0,1),(1,1)]
def six : Fin 6 → Fin 3 × Fin 3 := ![(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

theorem sign_chain : Chain signs two := by
  have zero : ¬ Same signs 0 1 := by
    rintro ⟨g,hg,h⟩
    exact zero_ne_one ((Eq.symm hg).trans h)
  have s : Equiv.swap (1:Ternary) 2 ∈ signs := by
    change Equiv.swap (1:Ternary) 2 0 = 0
    decide
  have lift (v : Ternary) (hv : v ≠ 0) : Same signs v 1 := by
    have : v=1 ∨ v=2 := (show ∀ w : Ternary, w≠0 → w=1 ∨ w=2 by decide) v hv
    rcases this with rfl|rfl
    · exact ⟨1,signs.one_mem,rfl⟩
    · exact ⟨_,s,by decide⟩
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (zero h).elim
    · exact (zero (same_symm h)).elim
    · rfl
  · intro i w h
    fin_cases i
    · by_cases hw : w=0
      · exact ⟨0,by decide,1,signs.one_mem,hw⟩
      · exact ⟨1,by decide,lift w hw⟩
    · have hw : w≠0 := by
        rintro rfl
        have he : Equiv.swap (1:Ternary) 2 1 = 1 := h _ s (by decide)
        exact (show Equiv.swap (1:Ternary) 2 1 ≠ 1 by decide) he
      exact ⟨1,by decide,lift w hw⟩

theorem three_pairs : Pairs three := by unfold Pairs; decide

theorem six_pairs : Pairs six := by unfold Pairs; decide

abbrev Signed4 := doubled (doubled signs true) true
abbrev Signed128 :=
  doubled (doubled (doubled (doubled (doubled Signed4 true) true) true) true) true
abbrev start := pairsOf (pairsOf two three) six
abbrev attached := pairsOf (pairsOf (pairsOf (pairsOf (pairsOf start
  (besideLast 5)) (besideLast 4)) (besideLast 3)) (besideLast 2)) (besideLast 1)

theorem single_chain : Chain Signed128 attached := by
  have c := make_chain (make_chain sign_chain three_pairs) six_pairs
  exact shorten (shorten (shorten (shorten (shorten c))))

theorem single_minimal {A : Subgroup (Perm V)} [Finite V]
    {f : Fin 1 → V} (ch : Chain A f) :
    Minimal (· ∈ Set.range (Fix A)) (Fix A (f 0)) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro _ ⟨v,rfl⟩ hs
  have h : Below A v (f 0) := fun g hg he => (hs ⟨hg,he⟩).2
  obtain ⟨i,-,s⟩ := ch.2 0 v h
  rw [Subsingleton.elim i 0] at s
  exact fun _ hk => ⟨hk.1,reverse_of_match (same_symm s) h _ hk.1 hk.2⟩

set_option synthInstance.maxSize 2048 in
/-- The signed binary-tree action on 128 ternary entries admits a minimal
point stabilizer whose specified vector has an entire zero four-subtree. -/
theorem signed_minimal_128 :
    Minimal (· ∈ Set.range (Fix Signed128)) (Fix Signed128 (attached 0)) ∧
    (attached 0).1.1.1.1.1 = ((0,0),(0,0)) :=
  ⟨single_minimal single_chain,rfl⟩

section FourLabels

/- ### The four labels from the field of size 25

On four ternary coordinates, unlike eight, each minimal stabilizer
in any subgroup of the signed binary tree group has many free words. -/

abbrev Duo := Ternary × Ternary
abbrev Quad := Duo × Duo
abbrev Signed2 := doubled signs true

theorem sign_cases {g : Perm Ternary} (hg : g ∈ signs) :
    g = 1 ∨ g = Equiv.swap (1 : Ternary) 2 := by
  change g 0 = 0 at hg
  have h₁ : g 1 ≠ 0 := fun e => one_ne_zero (g.injective (e.trans hg.symm))
  have h₂ : g 2 ≠ 0 := fun e => (by decide : (2 : Ternary) ≠ 0)
    (g.injective (e.trans hg.symm))
  have h : g 1 ≠ g 2 := g.injective.ne (by decide)
  have t : ∀ a b : Ternary, a ≠ 0 → b ≠ 0 → a ≠ b →
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  have all : ∀ x : Ternary, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases t (g 1) (g 2) h₁ h₂ h with ⟨a,b⟩|⟨a,b⟩
  · left
    apply Perm.ext
    intro x
    rcases all x with rfl|rfl|rfl
    · exact hg
    · exact a
    exact b
  right
  apply Perm.ext
  intro x
  rcases all x with rfl|rfl|rfl
  · exact hg.trans (by decide)
  · exact a.trans (by decide)
  exact b.trans (by decide)

theorem sign_product {g : Perm Ternary} (hg : g ∈ signs) (x y : Ternary) :
    g x * g y = x*y := by
  rcases sign_cases hg with rfl|rfl
  · rfl
  exact (by decide : ∀ a b : Ternary, Equiv.swap (1:Ternary) 2 a *
    Equiv.swap (1:Ternary) 2 b = a*b) x y

theorem sign_free {g : Perm Ternary} (hg : g ∈ signs) {a : Ternary}
    (ha : a ≠ 0) (h : g a = a) : g = 1 := by
  rcases sign_cases hg with e|rfl
  · exact e
  exact (ha ((by decide : ∀ x : Ternary, Equiv.swap (1:Ternary) 2 x = x → x = 0) a h)).elim

def weight (v : Duo) := v.1 * v.1 + v.2 * v.2
def tone (v w : Duo) := v.1 * w.1 + v.2 * w.2

theorem tone_invariant {g : Perm Duo} (hg : g ∈ Signed2) (v w : Duo) :
    tone (g v) (g w) = tone v w := by
  obtain ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ := hg
  · exact congrArg₂ (·+·) (sign_product ha _ _) (sign_product hb _ _)
  exact (congrArg₂ (·+·) (sign_product ha v.2 w.2) (sign_product hb v.1 w.1)).trans
    (add_comm _ _)

theorem pair_zero {g : Perm Duo} (hg : g ∈ Signed2) : g 0 = 0 := by
  obtain ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ := hg <;> exact Prod.ext ha hb

theorem different_weight {g : Perm Duo} (hg : g ∈ Signed2) {v w : Duo}
    (h : weight v ≠ weight w) : g v ≠ w :=
  fun he => h (by rw [← he]; exact (tone_invariant hg v v).symm)

def chooseOther (v : Duo) : Duo := if weight v = 1 then (1,1) else (0,1)

theorem other_ok : ∀ v : Duo, chooseOther v ≠ 0 ∧ weight (chooseOther v) ≠ weight v := by
  decide

theorem fill_zero_pair (v : Quad) :
    ∃ z : Quad, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ Below Signed4 z v := by
  obtain ⟨v,w⟩ := v
  by_cases hv : v = 0
  · subst v
    by_cases hw : w = 0
    · subst w
      refine ⟨((0,1),(0,1)),by decide,by decide,?_⟩
      rintro _ ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ _
      · exact Prod.ext (pair_zero ha) (pair_zero hb)
      exact Prod.ext (pair_zero ha) (pair_zero hb)
    refine ⟨(chooseOther w,w),(other_ok w).1,hw,?_⟩
    rintro _ ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ he
    · exact Prod.ext (pair_zero ha) (show b w = w from congrArg Prod.snd he)
    exact (different_weight hb (other_ok w).2 (congrArg Prod.snd he)).elim
  by_cases hw : w = 0
  · subst w
    refine ⟨(v,chooseOther v),hv,(other_ok v).1,?_⟩
    rintro _ ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ he
    · exact Prod.ext (show a v = v from congrArg Prod.fst he) (pair_zero hb)
    exact (different_weight ha (other_ok v).2 (congrArg Prod.fst he)).elim
  exact ⟨(v,w),hv,hw,fun _ _ => id⟩

def signBit (b : Bool) : Ternary := if b then 1 else 2

/-- Two choices per color at each pair. -/
def duoLabel (v : Duo) (c : Ternary) (b : Bool) : Duo :=
  if v.1 = 0 then (signBit b,v.2*c)
  else if v.2 = 0 then (v.1*c,signBit b)
  else (v.1 * (signBit b - c), v.2 * (-signBit b - c))

def validDuo (v w : Duo) : Prop :=
  (v.1 ≠ 0 ∨ w.1 ≠ 0) ∧ (v.2 ≠ 0 ∨ w.2 ≠ 0) ∧
      ((v.1 = 0 ↔ v.2 = 0) → v.1*w.1 ≠ v.2*w.2)

theorem duo_valid : ∀ v : Duo, v ≠ 0 → ∀ (c : Ternary) (b : Bool),
    validDuo v (duoLabel v c b) ∧ tone v (duoLabel v c b) = c := by
  unfold validDuo
  decide

theorem duo_different : ∀ v : Duo, v ≠ 0 → ∀ c : Ternary,
    duoLabel v c false ≠ duoLabel v c true := by decide

theorem duo_inj {v : Duo} (hv : v ≠ 0) {c d : Ternary} {i j : Bool}
    (he : duoLabel v c i = duoLabel v d j) : c = d ∧ i = j := by
  have hc : c = d := (duo_valid v hv c i).2.symm.trans
    ((congrArg (tone v) he).trans (duo_valid v hv d j).2)
  subst d
  refine ⟨rfl,?_⟩
  cases i <;> cases j
  · rfl
  · exact (duo_different v hv c he).elim
  · exact (duo_different v hv c he.symm).elim
  rfl

theorem duo_free {v w : Duo} (hw : validDuo v w) {g : Perm Duo}
    (hg : g ∈ Signed2) (h : g v = v) (e : g w = w) : g = 1 := by
  obtain ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ := hg
  · have ea : a = 1 := hw.1.elim
      (fun ht => sign_free ha ht (congrArg Prod.fst h))
      (fun ht => sign_free ha ht (congrArg Prod.fst e))
    have eb : b = 1 := hw.2.1.elim
      (fun ht => sign_free hb ht (congrArg Prod.snd h))
      (fun ht => sign_free hb ht (congrArg Prod.snd e))
    subst a
    subst b
    rfl
  have hv : b v.1 = v.2 := congrArg Prod.snd h
  have he : b w.1 = w.2 := congrArg Prod.snd e
  have h0 : v.1 = 0 ↔ v.2 = 0 := by
    rw [← hv, ← (show b 0 = 0 from hb),b.injective.eq_iff,show b 0 = 0 from hb]
  exact (hw.2.2 h0 ((sign_product hb v.1 w.1).symm.trans
    (congrArg₂ (·*·) hv he))).elim

abbrev Plans := Ternary × Bool × Bool × Bool

def fourLabel (v : Quad) (s : Plans) : Quad :=
  (duoLabel v.1 s.1 s.2.2.1,duoLabel v.2 (s.1 + signBit s.2.1) s.2.2.2)

theorem four_label_inj {v : Quad} (h₁ : v.1 ≠ 0) (h₂ : v.2 ≠ 0) :
    Function.Injective (fourLabel v) := by
  intro s t h
  obtain ⟨a,b,i,j⟩ := s
  obtain ⟨c,d,k,l⟩ := t
  obtain ⟨rfl,rfl⟩ := duo_inj h₁ (congrArg Prod.fst h :
    duoLabel v.1 a i = duoLabel v.1 c k)
  obtain ⟨hs,rfl⟩ := duo_inj h₂ (congrArg Prod.snd h :
    duoLabel v.2 (a + signBit b) j = duoLabel v.2 (a + signBit d) l)
  have e : b = d := (by decide : ∀ x y : Bool, signBit x = signBit y → x = y)
    b d (add_left_cancel hs)
  subst d
  rfl

theorem four_label_free {v : Quad} (h₁ : v.1 ≠ 0) (h₂ : v.2 ≠ 0) (s : Plans)
    {g : Perm Quad} (hg : g ∈ Signed4) (hv : g v = v)
    (hw : g (fourLabel v s) = fourLabel v s) : g = 1 := by
  obtain ⟨p,hp⟩ := duo_valid v.1 h₁ s.1 s.2.2.1
  obtain ⟨q,hq⟩ := duo_valid v.2 h₂ (s.1 + signBit s.2.1) s.2.2.2
  obtain ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ := hg
  · have ea := duo_free p ha (congrArg Prod.fst hv) (congrArg Prod.fst hw)
    have eb := duo_free q hb (congrArg Prod.snd hv) (congrArg Prod.snd hw)
    subst a
    subst b
    rfl
  have ea : a v.2 = v.1 := congrArg Prod.fst hv
  have ew : a (fourLabel v s).2 = (fourLabel v s).1 := congrArg Prod.fst hw
  have h := tone_invariant ha v.2 (fourLabel v s).2
  rw [ea,ew] at h
  have e : s.1 = s.1 + signBit s.2.1 := hp.symm.trans (h.trans hq)
  exact ((by decide : ∀ (c : Ternary) (t : Bool), c ≠ c + signBit t) _ _ e).elim

def companions (H : Subgroup (Perm Quad)) (z : Quad) : Set Quad :=
  {w | ∀ g ∈ H, g z = z → g w = w → g = 1}

/-- Sharp lower bound for the four-coordinate case of section 14.2
when the character space is the whole ternary space. -/
theorem twenty_four (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4) (z : Quad)
    (hm : Minimal (· ∈ Set.range (Fix H)) (Fix H z)) :
    24 ≤ Nat.card (companions H z) := by
  obtain ⟨v,h₁,h₂,hv⟩ := fill_zero_pair z
  have le : Fix H v ≤ Fix H z := fun _ hx => ⟨hx.1,hv _ (hH hx.1) hx.2⟩
  have hl : Fix H z ≤ Fix H v := hm.2 ⟨v,rfl⟩ le
  let f : Plans → companions H z := fun s =>
    ⟨fourLabel v s,fun g hg he => four_label_free h₁ h₂ s (hH hg) (hl ⟨hg,he⟩).2⟩
  have hi : Function.Injective f := fun _ _ e =>
    four_label_inj h₁ h₂ (congrArg Subtype.val e)
  have hcard : Nat.card Plans = 24 := by simp [Plans,Ternary,ZMod.card]
  exact hcard ▸ Nat.card_le_card_of_injective f hi

def ones : Quad := ((1,1),(1,1))

theorem match_one {v : Ternary} (h : Below signs v 1) : Same signs 1 v := by
  have hm : Equiv.swap (1 : Ternary) 2 ∈ signs :=
    show Equiv.swap (1 : Ternary) 2 0 = 0 from by decide
  rcases (by decide : ∀ x : Ternary, x = 0 ∨ x = 1 ∨ x = 2) v with rfl|rfl|rfl
  · exact ((by decide : Equiv.swap (1 : Ternary) 2 1 ≠ 1) (h _ hm (by decide))).elim
  · exact ⟨1,signs.one_mem,rfl⟩
  exact ⟨_,hm,by decide⟩

theorem ones_minimal :
    Minimal (· ∈ Set.range (Fix Signed4)) (Fix Signed4 ones) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro _ ⟨v,rfl⟩ h
  have hb : Below Signed4 v ones := fun g hg he => (h ⟨hg,he⟩).2
  obtain ⟨a,b⟩ := components (components hb).1
  obtain ⟨c,d⟩ := components (components hb).2
  have he : Same Signed4 ones v := match_pair true
    (match_pair true (match_one a) (match_one b))
    (match_pair true (match_one c) (match_one d))
  exact fun _ hg => ⟨hg.1,reverse_of_match he hb _ hg.1 hg.2⟩

def flipD : Perm Duo := crossed 1 1

theorem flip_mem : flipD ∈ Signed2 :=
  ⟨_,signs.one_mem,_,signs.one_mem,Or.inr ⟨rfl,rfl⟩⟩

set_option synthInstance.maxSize 2048 in
theorem ones_distinct {w : Quad} (h : w ∈ companions Signed4 ones) :
    w.1.1 ≠ w.1.2 ∧ w.2.1 ≠ w.2.2 ∧ tone (1,1) w.1 ≠ tone (1,1) w.2 := by
  have e₁ : w.1.1 ≠ w.1.2 := by
    intro e
    have ht := h (straight flipD 1) ⟨_,flip_mem,_,Signed2.one_mem,Or.inl rfl⟩
      rfl (Prod.ext (Prod.ext e.symm e) rfl)
    exact (by decide : (0 : Ternary) ≠ 1) (congrArg (fun g => (g ((1,0),(0,0))).1.1) ht)
  have e₂ : w.2.1 ≠ w.2.2 := by
    intro e
    have ht := h (straight 1 flipD) ⟨_,Signed2.one_mem,_,flip_mem,Or.inl rfl⟩
      rfl (Prod.ext rfl (Prod.ext e.symm e))
    exact (by decide : (0 : Ternary) ≠ 1) (congrArg (fun g => (g ((0,0),(1,0))).2.1) ht)
  refine ⟨e₁,e₂,?_⟩
  intro e
  have cases' : ∀ x y : Duo, x.1 ≠ x.2 → y.1 ≠ y.2 → tone (1,1) x = tone (1,1) y →
      x = y ∨ (flipD x = y ∧ flipD y = x) := by decide
  rcases cases' w.1 w.2 e₁ e₂ e with a|⟨a,b⟩
  · have ht := h (crossed 1 1) ⟨_,Signed2.one_mem,_,Signed2.one_mem,Or.inr ⟨rfl,rfl⟩⟩
      rfl (Prod.ext a.symm a)
    exact (by decide : (0 : Ternary) ≠ 1) (congrArg (fun g => (g ((1,1),(0,0))).1.1) ht)
  have ht := h (crossed flipD flipD) ⟨_,flip_mem,_,flip_mem,Or.inr ⟨rfl,rfl⟩⟩
    rfl (Prod.ext b a)
  exact (by decide : (0 : Ternary) ≠ 1) (congrArg (fun g => (g ((1,1),(0,0))).1.1) ht)

/-- Sharpness witness on the full space, with equality in the bound. -/
theorem ones_sharp : Nat.card (companions Signed4 ones) = 24 := by
  refine le_antisymm ?_ (twenty_four Signed4 le_rfl ones ones_minimal)
  let f : Plans → companions Signed4 ones :=
    fun t => ⟨fourLabel ones t,fun _ hg => four_label_free (by decide) (by decide) t hg⟩
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨e₁,e₂,e₃⟩ := ones_distinct w.property
    have E : ∀ x : Duo, x.1 ≠ x.2 → ∃ b, duoLabel (1,1) (tone (1,1) x) b = x := by decide
    have D : ∀ c d : Ternary, c ≠ d → ∃ b, c + signBit b = d := by decide
    obtain ⟨a,ha⟩ := E _ e₁
    obtain ⟨b,hb⟩ := E _ e₂
    obtain ⟨i,hi⟩ := D _ _ e₃
    refine ⟨(tone (1,1) w.val.1,i,a,b),Subtype.ext (Prod.ext ha ?_)⟩
    change duoLabel (1,1) (tone (1,1) w.val.1 + signBit i) b = w.val.2
    rw [hi,hb]
  have hcard : Nat.card Plans = 24 := by simp [Plans,Ternary,ZMod.card]
  exact hcard ▸ Nat.card_le_card_of_surjective f sur

end FourLabels

section SmallSpace

/- The proper subspaces use the odd index of a plane-line
decomposition in GL(3,3). -/

open MulAction

abbrev Trio := Duo × Ternary
abbrev AutT (M : Type) [AddCommGroup M] [Module Ternary M] := M ≃ₗ[Ternary] M

variable {M : Type} [AddCommGroup M] [Module Ternary M]

local instance finiteAutT [Finite M] : Finite (AutT M) :=
  Finite.of_injective _ LinearEquiv.coe_injective

def planeLine : AutT Duo × AutT Ternary →* AutT Trio where
  toFun t := t.1.prodCongr t.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem plane_line_inj : Function.Injective planeLine := by
  intro t r he
  refine Prod.ext (LinearEquiv.ext fun u => ?_) (LinearEquiv.ext fun a => ?_)
  · exact congrArg (fun f : AutT Trio => (f (u,0)).1) he
  exact congrArg (fun f : AutT Trio => (f (0,a)).2) he

def conjugateT [AddCommGroup V] [Module Ternary V] (e : M ≃ₗ[Ternary] V) :
    AutT M ≃* AutT V where
  toFun a := (e.symm.trans a).trans e
  invFun b := (e.trans b).trans e.symm
  left_inv a := LinearEquiv.ext fun v => by simp
  right_inv b := LinearEquiv.ext fun w => by simp
  map_mul' a b := LinearEquiv.ext fun w => by simp

theorem aut_count (M : Type) [AddCommGroup M] [Module Ternary M]
    [Module.Finite Ternary M] (n : ℕ) (hd : Module.finrank Ternary M = n) :
    Nat.card (AutT M) = ∏ i : Fin n, (3 ^ n - 3 ^ i.val : ℕ) := by
  let e : M ≃ₗ[Ternary] (Fin n → Ternary) := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd,Module.finrank_pi,Fintype.card_fin])
  rw [Nat.card_congr (conjugateT e).toEquiv, ← Nat.card_congr
    (LinearMap.GeneralLinearGroup.generalLinearEquiv Ternary (Fin n → Ternary)).toEquiv,
    ← Nat.card_congr Matrix.GeneralLinearGroup.toLin.toEquiv,Matrix.card_GL_field]
  simp [Ternary,ZMod.card]

theorem plane_line_card : Nat.card planeLine.range = 96 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective plane_line_inj).toEquiv,Nat.card_prod,
    aut_count Duo 2 (by simp [Duo,Module.finrank_prod]),
    aut_count Ternary 1 (Module.finrank_self _)]
  norm_num [Fin.prod_univ_succ]

theorem plane_line_odd : ¬2 ∣ planeLine.range.index := by
  have h := planeLine.range.index_mul_card
  rw [plane_line_card, aut_count Trio 3 (by simp [Trio,Duo,Module.finrank_prod])] at h
  norm_num [Fin.prod_univ_succ] at h
  omega

theorem move_vector [Module.Finite Ternary M] {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : AutT M, f a = b := by
  let x := LinearEquiv.toSpanNonzeroSingleton Ternary M a ha
  let y := LinearEquiv.toSpanNonzeroSingleton Ternary M b hb
  obtain ⟨f,hf⟩ := Submodule.exists_linearEquiv_restrict_eq (x.symm.trans y)
  have e := hf (x 1)
  rw [LinearEquiv.trans_apply,x.symm_apply_apply] at e
  exact ⟨f,by simpa [x,y] using e.symm⟩

theorem orbit_both {v : Duo} (hv : v ≠ 0) :
    orbit planeLine.range (v,(1 : Ternary)) =
      ({0} : Set Duo)ᶜ ×ˢ ({0} : Set Ternary)ᶜ := by
  ext ⟨w,c⟩
  rw [mem_orbit_iff]
  constructor
  · rintro ⟨⟨_,⟨a,b⟩,rfl⟩,he⟩
    change (a v,b 1) = (w,c) at he
    cases he
    exact ⟨(map_ne_zero_iff a a.injective).mpr hv,
      (map_ne_zero_iff b b.injective).mpr one_ne_zero⟩
  intro h
  obtain ⟨a,ha⟩ := move_vector hv (show w ≠ 0 from h.1)
  obtain ⟨b,hb⟩ := move_vector (one_ne_zero : (1 : Ternary) ≠ 0) (show c ≠ 0 from h.2)
  exact ⟨⟨planeLine (a,b), (a,b),rfl⟩,Prod.ext ha hb⟩

theorem stab_both {v : Duo} (hv : v ≠ 0) :
    Nat.card (stabilizer planeLine.range (v,(1 : Ternary))) = 6 := by
  have h := (stabilizer planeLine.range (v,(1 : Ternary))).index_mul_card
  rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer planeLine.range _),
    Nat.card_coe_set_eq, orbit_both hv, Set.ncard_prod, Set.ncard_compl,Set.ncard_compl,
    Set.ncard_singleton,Set.ncard_singleton,plane_line_card] at h
  have e : Nat.card Duo = 9 := by simp [Duo,Ternary,ZMod.card]
  rw [e,Nat.card_zmod] at h
  omega

theorem improve_trio (x : Trio) :
    ∃ v : Duo, v ≠ 0 ∧ ∀ t : planeLine.range, t • (v,(1 : Ternary)) = (v,1) → t • x = x := by
  have he : ∃ v : Duo, v ≠ 0 ∧ (x.1 = 0 ∨ x.1 = v) := by
    by_cases h : x.1 = 0
    · exact ⟨(0,1),by decide,Or.inl h⟩
    exact ⟨_,h,Or.inr rfl⟩
  obtain ⟨v,hv,he⟩ := he
  refine ⟨v,hv,?_⟩
  rintro ⟨_,⟨a,b⟩,rfl⟩ h
  change (a v,b 1) = (v,1) at h
  have e : b 1 = 1 := congrArg Prod.snd h
  change (a x.1,b x.2) = x
  apply Prod.ext
  · change a x.1 = x.1
    rcases he with h₁|h₁
    · rw [h₁,map_zero]
    rw [h₁]
    exact congrArg Prod.fst h
  change b x.2 = x.2
  simpa [e] using b.map_smul x.2 (1 : Ternary)

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- When the action is faithful, every stabilizer in dimension three
contains a stabilizer of order at most two. -/
theorem trio_cut [Module.Finite Ternary M] (hd : Module.finrank Ternary M = 3)
    (hG : IsPGroup 2 Γ) (ρ : Γ →* AutT M) (hi : Function.Injective ρ)
    (x : M) : ∃ y : M, ∃ K : Subgroup Γ, Nat.card K ≤ 2 ∧
      (∀ g, g ∈ K ↔ ρ g y = y) ∧ ∀ g ∈ K, ρ g x = x := by
  let e : M ≃ₗ[Ternary] Trio := LinearEquiv.ofFinrankEq _ _
    (by simp [hd,Trio,Duo,Module.finrank_prod])
  let r := (conjugateT e).toMonoidHom.comp ρ
  let := MulAction.compHom (AutT Trio ⧸ planeLine.range) r
  obtain ⟨u,hu⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card
    (AutT Trio ⧸ planeLine.range) (by rw [← Subgroup.index_eq_card]; exact plane_line_odd)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective u
  let b := e.trans a.symm
  let q := (conjugateT b).toMonoidHom.comp ρ
  have hq (g : Γ) : q g ∈ planeLine.range :=
    QuotientGroup.eq.mp (hu g).symm
  let j := q.codRestrict planeLine.range hq
  have hj : Function.Injective j := by
    intro g l he
    exact hi ((conjugateT b).injective (congrArg Subtype.val he))
  have he (v : M) (g : Γ) : j g • b v = b v ↔ ρ g v = v := by
    change b (ρ g (b.symm (b v))) = b v ↔ _
    rw [b.symm_apply_apply,b.injective.eq_iff]
  obtain ⟨v,hv,hx⟩ := improve_trio (b x)
  let K := (stabilizer planeLine.range (v,(1 : Ternary))).comap j
  have hdvd : Nat.card K ∣ 6 := by
    rw [← stab_both hv, ← Subgroup.card_map_of_injective (K := K) hj]
    exact Subgroup.card_dvd_of_le (Subgroup.map_comap_le _ _)
  refine ⟨b.symm (v,1),K,?_,?_,fun g hg => (he x g).mp (hx (j g) hg)⟩
  · obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup K)
    rw [hm] at hdvd ⊢
    have hl : m < 2 := by
      by_contra! h
      exact (by decide : ¬ (2:ℕ)^2 ∣ 6) ((Nat.pow_dvd_pow 2 h).trans hdvd)
    interval_cases m <;> decide
  intro g
  have h := he (b.symm (v,1)) g
  rw [b.apply_symm_apply] at h
  exact h

def addTrivial (ρ : Γ →* AutT M) (n : ℕ) : Γ →* AutT (M × (Fin n → Ternary)) where
  toFun g := (ρ g).prodCongr (LinearEquiv.refl _ _)
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

theorem small_cut [Module.Finite Ternary M] (hd : Module.finrank Ternary M ≤ 3)
    (hG : IsPGroup 2 Γ) (ρ : Γ →* AutT M) (hi : Function.Injective ρ)
    (x : M) : ∃ y : M, ∃ K : Subgroup Γ, Nat.card K ≤ 2 ∧
      (∀ g, g ∈ K ↔ ρ g y = y) ∧ ∀ g ∈ K, ρ g x = x := by
  let n := 3 - Module.finrank Ternary M
  have hr : Module.finrank Ternary (M × (Fin n → Ternary)) = 3 := by
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    exact Nat.add_sub_of_le hd
  have hi' : Function.Injective (addTrivial ρ n) := by
    intro g h he
    exact hi (LinearEquiv.ext fun v =>
      congrArg (fun f : AutT (M × (Fin n → Ternary)) => (f (v,0)).1) he)
  obtain ⟨y,K,hK,he,hx⟩ := trio_cut hr hG _ hi' (x,0)
  refine ⟨y.1,K,hK,fun g => ?_,fun g hg => congrArg Prod.fst (hx g hg)⟩
  exact (he g).trans ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h rfl⟩

theorem signs_exp : ExponentBound signs 2 := by
  intro g hg
  rcases sign_cases hg with rfl|rfl
  · simp
  rw [sq,Equiv.swap_mul_self]

theorem signed_group (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4) : IsPGroup 2 H :=
  prime_power (k := 3) (fun g hg => wreath_exp (wreath_exp signs_exp) g (hH hg))

theorem double_add [Add V] {A : Subgroup (Perm V)}
    (h : ∀ g ∈ A, ∀ x y, g (x+y) = g x + g y) :
    ∀ g ∈ doubled A true, ∀ x y, g (x+y) = g x + g y := by
  rintro _ ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ x y
  · exact Prod.ext (h a ha x.1 y.1) (h b hb x.2 y.2)
  exact Prod.ext (h a ha x.2 y.2) (h b hb x.1 y.1)

theorem signed_add : ∀ g ∈ Signed4, ∀ x y, g (x+y) = g x + g y := by
  apply double_add
  apply double_add
  intro g hg
  rcases sign_cases hg with rfl|rfl
  · exact fun _ _ => rfl
  decide

def signedLin (g : Perm Quad) (hg : g ∈ Signed4) : Quad →ₗ[Ternary] Quad :=
  (AddMonoidHom.mk' g (signed_add g hg)).toZModLinearMap 3

theorem proper_dim (S : Submodule Ternary Quad) (hp : S ≠ ⊤) :
    Module.finrank Ternary S ≤ 3 := by
  have h := Submodule.finrank_lt hp
  simp [Quad,Duo,Module.finrank_prod] at h
  exact Nat.le_of_lt_succ h

theorem moves_dim (g : Perm Quad) (hg : g ∈ Signed4) (n : ℕ)
    (hd : Module.finrank Ternary (LinearMap.ker (signedLin g hg - LinearMap.id)) ≤ n) :
    81 - 3^n ≤ {w : Quad | g w ≠ w}.ncard := by
  let L := LinearMap.ker (signedLin g hg - LinearMap.id)
  have hl (v : Quad) : v ∈ L ↔ g v = v := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  have he : {w : Quad | g w ≠ w} = (L : Set Quad)ᶜ := by
    ext v
    exact not_congr (hl v).symm
  have hc : 3 ^ Module.finrank Ternary L ≤ 3^n := Nat.pow_le_pow_right (by decide) hd
  rw [he, Set.ncard_compl, ← Nat.card_coe_set_eq]
  change 81 - 3^n ≤ Nat.card Quad - Nat.card L
  rw [Module.natCard_eq_pow_finrank (K := Ternary) (V := L)]
  simp [Quad,Duo,Ternary,ZMod.card] at hc ⊢
  omega

theorem moves_many (g : Perm Quad) (hg : g ∈ Signed4) (hne : g ≠ 1) :
    54 ≤ {w : Quad | g w ≠ w}.ncard := by
  refine moves_dim g hg 3 (proper_dim _ ?_)
  intro h
  apply hne
  apply Perm.ext
  intro v
  have he : v ∈ LinearMap.ker (signedLin g hg - LinearMap.id) := by rw [h]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at he
  exact he

def signedRestrict (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4)
    (S : Submodule Ternary Quad) (hs : ∀ g ∈ H, ∀ v ∈ S, g v ∈ S) : H →* AutT S where
  toFun g :=
    { toFun v := ⟨g.val v.val,hs _ g.property _ v.property⟩
      invFun v := ⟨g.val⁻¹ v.val,hs _ (H.inv_mem g.property) _ v.property⟩
      left_inv v := Subtype.ext (g.val.symm_apply_apply v.val)
      right_inv v := Subtype.ext (g.val.apply_symm_apply v.val)
      map_add' x y := Subtype.ext (signed_add _ (hH g.property) x.val y.val)
      map_smul' c v := Subtype.ext ((signedLin g.val (hH g.property)).map_smul c v.val) }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem signed_inj (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4)
    (S : Submodule Ternary Quad) (hs : ∀ g ∈ H, ∀ v ∈ S, g v ∈ S)
    (hf : ∀ g ∈ H, (∀ v ∈ S, g v = v) → g = 1) :
    Function.Injective (signedRestrict H hH S hs) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  change signedRestrict H hH S hs g = 1 at hg
  exact Subtype.ext (hf _ g.property fun v hv =>
    congrArg (fun a : AutT S => (a ⟨v,hv⟩).val) hg)

theorem unique_nonidentity (K : Subgroup Γ) (hc : Nat.card K ≤ 2)
    {g h : Γ} (hg : g ∈ K) (hh : h ∈ K) (eg : g ≠ 1) (eh : h ≠ 1) : g = h := by
  have hu : ({(1 : K)}ᶜ : Set K).ncard ≤ 1 := by
    rw [Set.ncard_compl,Set.ncard_singleton]
    omega
  exact congrArg Subtype.val ((Set.ncard_le_one (Set.toFinite _)).mp hu
    ⟨g,hg⟩ (fun e => eg (congrArg Subtype.val e)) ⟨h,hh⟩ (fun e => eh (congrArg Subtype.val e)))

theorem proper_uniform (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4)
    (S : Submodule Ternary Quad) (hs : ∀ g ∈ H, ∀ v ∈ S, g v ∈ S)
    (hf : ∀ g ∈ H, (∀ v ∈ S, g v = v) → g = 1) (hp : S ≠ ⊤) (z : S)
    (hm : Minimal (· ∈ Set.range fun v : S => Fix H v.val) (Fix H z.val)) {n : ℕ}
    (hn : n ≤ 81) (hb : ∀ g ∈ H, g ≠ 1 → n ≤ {w : Quad | g w ≠ w}.ncard) :
    n ≤ Nat.card (companions H z.val) := by
  obtain ⟨y,K,hk,he,hz⟩ := small_cut (proper_dim S hp) (signed_group H hH) _
    (signed_inj H hH S hs hf) z
  have le : Fix H y.val ≤ Fix H z.val := by
    rintro g ⟨hg,ey⟩
    exact ⟨hg,congrArg Subtype.val (hz ⟨g,hg⟩ ((he _).mpr (Subtype.ext ey)))⟩
  have hl : Fix H z.val ≤ Fix H y.val := hm.2 ⟨y,rfl⟩ le
  have hK (g : Perm Quad) (hg : g ∈ H) (eg : g z.val = z.val) : (⟨g,hg⟩ : H) ∈ K :=
    (he _).mpr (Subtype.ext (hl ⟨hg,eg⟩).2)
  rw [Nat.card_coe_set_eq]
  by_cases ha : ∃ g ∈ H, g z.val = z.val ∧ g ≠ 1
  · obtain ⟨g,hg,eg,ng⟩ := ha
    refine le_trans (hb g hg ng) (Set.ncard_mono ?_)
    intro v hv t ht et ev
    by_contra nt
    have e := unique_nonidentity K hk (hK g hg eg) (hK t ht et)
      (fun h => ng (congrArg Subtype.val h)) (fun h => nt (congrArg Subtype.val h))
    exact hv ((congrArg (fun x : H => x.val v) e).trans ev)
  push Not at ha
  have hu : Set.univ ⊆ companions H z.val := fun _ _ g hg eg _ => ha g hg eg
  refine le_trans ?_ (Set.ncard_mono hu)
  simpa [Quad,Duo,Ternary,ZMod.card] using hn

theorem proper_companions (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4)
    (S : Submodule Ternary Quad) (hs : ∀ g ∈ H, ∀ v ∈ S, g v ∈ S)
    (hf : ∀ g ∈ H, (∀ v ∈ S, g v = v) → g = 1) (hp : S ≠ ⊤) (z : S)
    (hm : Minimal (· ∈ Set.range fun v : S => Fix H v.val) (Fix H z.val)) :
    54 ≤ Nat.card (companions H z.val) :=
  proper_uniform H hH S hs hf hp z hm (by decide) (fun g hg => moves_many g (hH hg))

/-- For every faithful invariant subspace, the four-coordinate lower
bound in the degree-eight lifting argument. -/
theorem label_bound (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4)
    (S : Submodule Ternary Quad) (hs : ∀ g ∈ H, ∀ v ∈ S, g v ∈ S)
    (hf : ∀ g ∈ H, (∀ v ∈ S, g v = v) → g = 1) (z : S)
    (hm : Minimal (· ∈ Set.range fun v : S => Fix H v.val) (Fix H z.val)) :
    24 ≤ Nat.card (companions H z.val) := by
  by_cases hp : S = ⊤
  · apply twenty_four H hH z.val
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨v,rfl⟩ hv
    exact hm.2 ⟨⟨v,by rw [hp]; trivial⟩,rfl⟩ hv
  exact le_trans (by decide : 24 ≤ 54) (proper_companions H hH S hs hf hp z hm)

/- The exact condition at the four Frobenius pairs amounts to
surjectivity onto any two coordinates. -/

def entry {X : Type} (x : X × X) (i : Bool) := if i then x.2 else x.1
def slot (v : Quad) (i : Bool × Bool) : Ternary := entry (entry v i.1) i.2

def Separate (S : Submodule Ternary Quad) : Prop :=
  ∀ i j, i ≠ j → Function.Surjective (fun v : S => (slot v.val i, slot v.val j))

theorem row_two (g : Perm Duo) (hg : g ∈ Signed2) (i : Bool) :
    ∃ j, ∃ t ∈ signs, ∀ v, entry (g v) i = t (entry v j) := by
  obtain ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ := hg <;> cases i
  · exact ⟨false,a,ha,fun _ => rfl⟩
  · exact ⟨true,b,hb,fun _ => rfl⟩
  · exact ⟨true,a,ha,fun _ => rfl⟩
  exact ⟨false,b,hb,fun _ => rfl⟩

theorem row_four (g : Perm Quad) (hg : g ∈ Signed4) (i : Bool × Bool) :
    ∃ j, ∃ t ∈ signs, ∀ v, slot (g v) i = t (slot v j) := by
  obtain ⟨i,k⟩ := i
  obtain ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ := hg <;> cases i
  · obtain ⟨j,t,ht,h⟩ := row_two a ha k
    exact ⟨(false,j),t,ht,fun v => h v.1⟩
  · obtain ⟨j,t,ht,h⟩ := row_two b hb k
    exact ⟨(true,j),t,ht,fun v => h v.2⟩
  · obtain ⟨j,t,ht,h⟩ := row_two a ha k
    exact ⟨(true,j),t,ht,fun v => h v.2⟩
  obtain ⟨j,t,ht,h⟩ := row_two b hb k
  exact ⟨(false,j),t,ht,fun v => h v.1⟩

theorem faithful_on (S : Submodule Ternary Quad) (he : Separate S)
    (g : Perm Quad) (hg : g ∈ Signed4) (hf : ∀ v ∈ S, g v = v) : g = 1 := by
  have h (i : Bool × Bool) (v : Quad) : slot (g v) i = slot v i := by
    obtain ⟨j,t,ht,hr⟩ := row_four g hg i
    have hs (w : S) : slot w.val i = t (slot w.val j) := by
      rw [← hr,hf w.val w.property]
    by_cases hij : i = j
    · subst j
      obtain ⟨w,hw⟩ := he i (!i.1,i.2)
        ((by decide : ∀ u : Bool × Bool, u ≠ (!u.1,u.2)) i) (slot v i,0)
      have e : slot w.val i = slot v i := congrArg Prod.fst hw
      rw [hr,← e,← hs w]
    obtain ⟨w,hw⟩ := he i j hij (1,0)
    have e := hs w
    rw [show slot w.val i = 1 from congrArg Prod.fst hw,
        show slot w.val j = 0 from congrArg Prod.snd hw,show t 0 = 0 from ht] at e
    exact (one_ne_zero e).elim
  exact Perm.ext fun v => Prod.ext
    (Prod.ext (h (false,false) v) (h (false,true) v))
    (Prod.ext (h (true,false) v) (h (true,true) v))

def Sparse (v : Quad) := ∃ i j, i ≠ j ∧ slot v i = 0 ∧ slot v j = 0

theorem plane_sparse (S : Submodule Ternary Quad) (he : Separate S)
    (hd : Module.finrank Ternary S = 2) (v : Quad) (hv : v ∈ S) (hs : Sparse v) : v = 0 := by
  obtain ⟨i,j,hij,hi,hj⟩ := hs
  have hc : Nat.card S = Nat.card Duo := by
    rw [Module.natCard_eq_pow_finrank (K := Ternary) (V := S),hd,sq,Nat.card_prod]
  have hin := ((Nat.bijective_iff_surjective_and_card _).mpr ⟨he i j hij,hc⟩).1
  have hz : ∀ l, slot 0 l = 0 := by decide
  refine congrArg Subtype.val (hin (a₁ := ⟨v,hv⟩) (a₂ := 0) ?_)
  exact Prod.ext (hi.trans (hz _).symm) (hj.trans (hz _).symm)

theorem sparse_move (g : Perm Quad) (hg : g ∈ Signed4) (hn : g ≠ 1) :
    ∃ v : Quad, g v ≠ v ∧ Sparse (g v - v) := by
  obtain ⟨a,ha,b,hb,rfl|⟨-,rfl⟩⟩ := hg
  · have he : (∃ x, a x ≠ x) ∨ ∃ y, b y ≠ y := by
      by_contra! h
      exact hn (Perm.ext fun v => Prod.ext (h.1 v.1) (h.2 v.2))
    rcases he with ⟨x,hx⟩|⟨y,hy⟩
    · refine ⟨(x,0),fun e => hx (congrArg Prod.fst e), (true,false),(true,true),
        by decide,?_⟩
      change (b 0 - 0).1 = 0 ∧ (b 0 - 0).2 = 0
      simp [pair_zero hb]
    refine ⟨(0,y),fun e => hy (congrArg Prod.snd e), (false,false),(false,true),
        by decide,?_⟩
    change (a 0 - 0).1 = 0 ∧ (a 0 - 0).2 = 0
    simp [pair_zero ha]
  have hn' : a 0 ≠ (1,0) := by rw [pair_zero ha]; decide
  refine ⟨((1,0),0),fun h => hn' (congrArg Prod.fst h),?_⟩
  change Sparse ((a 0,b (1,0)) - ((1,0),0))
  rw [pair_zero ha]
  obtain ⟨u,hu,t,ht,rfl|⟨-,rfl⟩⟩ := hb
  · refine ⟨(false,true),(true,true),by decide,sub_zero _,?_⟩
    exact (sub_zero (t 0)).trans ht
  refine ⟨(false,true),(true,false),by decide,sub_zero _,?_⟩
  exact (sub_zero (u 0)).trans hu

theorem plane_moves (S : Submodule Ternary Quad) (he : Separate S)
    (hd : Module.finrank Ternary S = 2)
    (g : Perm Quad) (hg : g ∈ Signed4) (hs : ∀ v ∈ S, g v ∈ S) (hn : g ≠ 1) :
    72 ≤ {w : Quad | g w ≠ w}.ncard := by
  let D := signedLin g hg - LinearMap.id
  have hm : ∃ x ∈ S, g x ≠ x := by
    by_contra! h
    exact hn (faithful_on S he g hg h)
  obtain ⟨x,hx,ex⟩ := hm
  have hDx : D x ≠ 0 := sub_ne_zero.mpr ex
  have hD : Module.finrank Ternary D.range ≠ 1 := by
    intro h
    obtain ⟨v,hv,ht⟩ := sparse_move g hg hn
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one h
      (x := ⟨D x,x,rfl⟩) (fun e => hDx (congrArg Subtype.val e)) ⟨D v,v,rfl⟩
    have hmem : D v ∈ S := by
      rw [← show c • D x = D v from congrArg Subtype.val hc]
      exact S.smul_mem c (S.sub_mem (hs x hx) hx)
    exact (sub_ne_zero.mpr hv) (plane_sparse S he hd (D v) hmem ht)
  have hk : Module.finrank Ternary (LinearMap.ker D) ≤ 2 := by
    have h := D.finrank_range_add_finrank_ker
    have hp : Module.finrank Ternary (LinearMap.ker D) ≤ 3 := by
      apply proper_dim
      intro htop
      exact hDx (LinearMap.mem_ker.mp (by rw [htop]; trivial))
    have e : Module.finrank Ternary Quad = 4 := by simp [Quad,Duo,Module.finrank_prod]
    rw [e] at h
    omega
  exact moves_dim g hg 2 hk

/-- Bounds at each rank for the subspaces arising from four distinct pairs. -/
theorem four_weights (H : Subgroup (Perm Quad)) (hH : H ≤ Signed4)
    (S : Submodule Ternary Quad) (hs : ∀ g ∈ H, ∀ v ∈ S, g v ∈ S)
    (he : Separate S) (z : S)
    (hm : Minimal (· ∈ Set.range fun v : S => Fix H v.val) (Fix H z.val)) :
    24 ≤ Nat.card (companions H z.val) ∧
    (S ≠ ⊤ → 54 ≤ Nat.card (companions H z.val)) ∧
    (Module.finrank Ternary S = 2 → 72 ≤ Nat.card (companions H z.val)) := by
  have hf := fun g hg => faithful_on S he g (hH hg)
  refine ⟨label_bound H hH S hs hf z hm,
    fun hp => proper_companions H hH S hs hf hp z hm,?_⟩
  intro hd
  have hp : S ≠ ⊤ := by
    intro e
    rw [e] at hd
    simp [Quad,Duo,Module.finrank_prod] at hd
  exact proper_uniform H hH S hs hf hp z hm (by decide : 72 ≤ 81)
    (fun g hg => plane_moves S he hd g (hH hg) (hs g hg))

end SmallSpace

end LocalObstruction

#print axioms LocalObstruction.doubled_linear
#print axioms LocalObstruction.straight_pow
#print axioms LocalObstruction.direct_exp
#print axioms LocalObstruction.wreath_exp
#print axioms LocalObstruction.prime_power
#print axioms LocalObstruction.components
#print axioms LocalObstruction.preserve_match
#print axioms LocalObstruction.match_pair
#print axioms LocalObstruction.undo
#print axioms LocalObstruction.scales_linear
#print axioms LocalObstruction.scales_exp
#print axioms LocalObstruction.match_nonzero
#print axioms LocalObstruction.force_one
#print axioms LocalObstruction.different
#print axioms LocalObstruction.mixed
#print axioms LocalObstruction.matches_mixed
#print axioms LocalObstruction.zero_fixed
#print axioms LocalObstruction.zero_detected
#print axioms LocalObstruction.no_pair_match
#print axioms LocalObstruction.no_active
#print axioms LocalObstruction.live_map
#print axioms LocalObstruction.active_map
#print axioms LocalObstruction.turn_mul
#print axioms LocalObstruction.turn_inv_mul
#print axioms LocalObstruction.rotations_linear
#print axioms LocalObstruction.rotations_exp
#print axioms LocalObstruction.rot_live
#print axioms LocalObstruction.below_active
#print axioms LocalObstruction.no_common
#print axioms LocalObstruction.auxiliary_failure
#print axioms LocalObstruction.reverse_of_match
#print axioms LocalObstruction.target_minimal
#print axioms LocalObstruction.rotations_free
#print axioms LocalObstruction.free_direct
#print axioms LocalObstruction.other_minimal
#print axioms LocalObstruction.same_symm
#print axioms LocalObstruction.same_trans
#print axioms LocalObstruction.match_cross
#print axioms LocalObstruction.make_chain
#print axioms LocalObstruction.last_pairs
#print axioms LocalObstruction.shorten
#print axioms LocalObstruction.sign_chain
#print axioms LocalObstruction.three_pairs
#print axioms LocalObstruction.six_pairs
#print axioms LocalObstruction.single_chain
#print axioms LocalObstruction.single_minimal
#print axioms LocalObstruction.signed_minimal_128
#print axioms LocalObstruction.sign_cases
#print axioms LocalObstruction.sign_product
#print axioms LocalObstruction.sign_free
#print axioms LocalObstruction.tone_invariant
#print axioms LocalObstruction.pair_zero
#print axioms LocalObstruction.different_weight
#print axioms LocalObstruction.other_ok
#print axioms LocalObstruction.fill_zero_pair
#print axioms LocalObstruction.duo_valid
#print axioms LocalObstruction.duo_different
#print axioms LocalObstruction.duo_inj
#print axioms LocalObstruction.duo_free
#print axioms LocalObstruction.four_label_inj
#print axioms LocalObstruction.four_label_free
#print axioms LocalObstruction.twenty_four
#print axioms LocalObstruction.match_one
#print axioms LocalObstruction.ones_minimal
#print axioms LocalObstruction.flip_mem
#print axioms LocalObstruction.ones_distinct
#print axioms LocalObstruction.ones_sharp
#print axioms LocalObstruction.plane_line_inj
#print axioms LocalObstruction.aut_count
#print axioms LocalObstruction.plane_line_card
#print axioms LocalObstruction.plane_line_odd
#print axioms LocalObstruction.move_vector
#print axioms LocalObstruction.orbit_both
#print axioms LocalObstruction.stab_both
#print axioms LocalObstruction.improve_trio
#print axioms LocalObstruction.trio_cut
#print axioms LocalObstruction.small_cut
#print axioms LocalObstruction.signs_exp
#print axioms LocalObstruction.signed_group
#print axioms LocalObstruction.double_add
#print axioms LocalObstruction.signed_add
#print axioms LocalObstruction.proper_dim
#print axioms LocalObstruction.moves_dim
#print axioms LocalObstruction.moves_many
#print axioms LocalObstruction.signed_inj
#print axioms LocalObstruction.unique_nonidentity
#print axioms LocalObstruction.proper_uniform
#print axioms LocalObstruction.proper_companions
#print axioms LocalObstruction.label_bound
#print axioms LocalObstruction.row_two
#print axioms LocalObstruction.row_four
#print axioms LocalObstruction.faithful_on
#print axioms LocalObstruction.plane_sparse
#print axioms LocalObstruction.sparse_move
#print axioms LocalObstruction.plane_moves
#print axioms LocalObstruction.four_weights
