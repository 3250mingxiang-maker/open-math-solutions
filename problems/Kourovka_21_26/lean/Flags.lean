import FormalConjecturesUtil

/-!
# Flags and double coset incidences

A free double coset can be counted in a single transporter by following one
permutation of the flags. All the statements use left actions.
-/

namespace SylowFlags

open MulAction DoubleCoset

variable {G X : Type} [Group G] [MulAction G X]

def regular (B : Subgroup G) (g : G) : Prop :=
  B ⊓ B.map (MulAut.conj g).toMonoidHom = ⊥

def pairs (B : Subgroup G) (g : G) (x y : X) : Set (B × B) :=
  {a | (a.1 : G) • y = g • ((a.2 : G) • x)}

def hits (B : Subgroup G) (g : G) (x y : X) : Set G :=
  {a | a ∈ doubleCoset g B B ∧ a • x = y}

def positions (B : Subgroup G) (g : G) (x y : X) : Set X :=
  {z | z ∈ orbit B x ∧ g • z ∈ orbit B y}

theorem free_at (B : Subgroup G) (x : X)
    (h : Nat.Coprime (Nat.card B) (Nat.card (stabilizer G x))) :
    Function.Injective (fun b : B => (b : G) • x) := by
  intro a b ha
  change (a : G) • x = (b : G) • x at ha
  have t : (b : G)⁻¹ * (a : G) ∈ B ⊓ stabilizer G x := by
    refine ⟨B.mul_mem (B.inv_mem b.property) a.property,mem_stabilizer_iff.mpr ?_⟩
    rw [mul_smul,ha,inv_smul_smul]
  rw [disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard h), Subgroup.mem_bot] at t
  exact Subtype.ext (inv_mul_eq_one.mp t).symm

theorem unique_factors {B : Subgroup G} {g : G} (h : regular B g)
    {a b c d : B} (eq : (a : G)⁻¹*g*b = (c : G)⁻¹*g*d) :
    a = c ∧ b = d := by
  have q : (c : G)*(a : G)⁻¹ = g*((d : G)*(b : G)⁻¹)*g⁻¹ := by
    calc
      _ = (c : G)*((a : G)⁻¹*g*b)*(b : G)⁻¹*g⁻¹ := by group
      _ = _ := by rw [eq]; group
  have m : (c : G)*(a : G)⁻¹ ∈ B ⊓ B.map (MulAut.conj g).toMonoidHom := by
    exact ⟨B.mul_mem c.property (B.inv_mem a.property),_,
      B.mul_mem d.property (B.inv_mem b.property),q.symm⟩
  unfold regular at h
  rw [h, Subgroup.mem_bot] at m
  have e : c = a := Subtype.ext (mul_inv_eq_one.mp m)
  subst c
  exact ⟨rfl, Subtype.ext (mul_left_cancel eq)⟩

theorem count_pairs {B : Subgroup G} {g : G} (x y : X) (h : regular B g) :
    Nat.card (pairs B g x y) = Nat.card (hits B g x y) := by
  let F : pairs B g x y → hits B g x y := fun z =>
    ⟨(z.val.1 : G)⁻¹*g*z.val.2,mem_doubleCoset.mpr
      ⟨_,B.inv_mem z.val.1.property,_,z.val.2.property,rfl⟩,by
      rw [mul_smul,mul_smul,← z.property,inv_smul_smul]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)
  · intro a b e
    exact Subtype.ext (Prod.ext_iff.mpr (unique_factors (a:=a.val.1) (b:=a.val.2)
      (c:=b.val.1) (d:=b.val.2) h (congrArg Subtype.val e)))
  rintro ⟨z,hz,he⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_doubleCoset.mp hz
  refine ⟨⟨(⟨a⁻¹,B.inv_mem ha⟩,⟨b,hb⟩),?_⟩,Subtype.ext ?_⟩
  · change a⁻¹ • y = g • b • x
    rw [← he,mul_smul,mul_smul,inv_smul_smul]
  change (a⁻¹)⁻¹*g*b = a*g*b
  rw [inv_inv]

theorem count_positions (B : Subgroup G) (g : G) (x y : X)
    (hx : Function.Injective (fun b : B => (b : G) • x))
    (hy : Function.Injective (fun b : B => (b : G) • y)) :
    Nat.card (pairs B g x y) = Nat.card (positions B g x y) := by
  let F : pairs B g x y → positions B g x y := fun z =>
    ⟨(z.val.2 : G) • x,⟨z.val.2,rfl⟩,⟨z.val.1,z.property⟩⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)
  · intro a b e
    have r : a.val.2=b.val.2 := hx (congrArg Subtype.val e)
    refine Subtype.ext (Prod.ext (hy ?_) r)
    exact a.property.trans ((congrArg (fun t : B => g • (t : G) • x) r).trans b.property.symm)
  rintro ⟨z,⟨a,rfl⟩,⟨b,hb⟩⟩
  exact ⟨⟨(b,a),hb⟩,rfl⟩

theorem cell_count {B : Subgroup G} {g : G} (h : regular B g) (x y : X)
    (hx : Nat.Coprime (Nat.card B) (Nat.card (stabilizer G x)))
    (hy : Nat.Coprime (Nat.card B) (Nat.card (stabilizer G y))) :
    Nat.card (hits B g x y) = Nat.card (positions B g x y) := by
  rw [← count_pairs x y h]
  exact count_positions B g x y (free_at B x hx) (free_at B y hy)


variable {P N : Subgroup G} {g : G}

/-- A transporter in a normal subgroup uses matching outer components. -/
theorem split_cell [N.Normal] (hg : g ∈ N) (P : Subgroup G) {z : G} (hz : z ∈ N) :
    z ∈ doubleCoset g P P ↔ ∃ a ∈ P,
      z ∈ doubleCoset (a*g*a⁻¹) (P ⊓ N : Subgroup G) (P ⊓ N : Subgroup G) := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_doubleCoset.mp h
    have hn : a*b ∈ N := by
      have e : a*b = (a*g*a⁻¹)⁻¹ * (a*g*b) := by group
      rw [e]
      exact N.mul_mem (N.inv_mem (Subgroup.Normal.conj_mem _ hg a)) hz
    refine ⟨a,ha,mem_doubleCoset.mpr ⟨1,(P ⊓ N).one_mem,a*b,⟨P.mul_mem ha hb,hn⟩,?_⟩⟩
    group
  rintro ⟨a,ha,h⟩
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_doubleCoset.mp h
  refine mem_doubleCoset.mpr ⟨b*a,P.mul_mem hb.1 ha,a⁻¹*c,P.mul_mem (P.inv_mem ha) hc.1,?_⟩
  group

theorem restrict_regular (h : regular P g) {B : Subgroup G} (hB : B ≤ P) :
    regular B g := by
  unfold regular at *
  apply le_bot_iff.mp
  exact (inf_le_inf hB (Subgroup.map_mono hB)).trans h.le

/-- Distinct outer cosets cannot supply a common entry in a free cell. -/
theorem separate (h : regular P g) {a b : G} (ha : a ∈ P) (hb : b ∈ P)
    (hne : a*b⁻¹ ∉ N) :
    Disjoint (doubleCoset (a*g*a⁻¹) (P ⊓ N : Subgroup G) (P ⊓ N : Subgroup G))
      (doubleCoset (b*g*b⁻¹) (P ⊓ N : Subgroup G) (P ⊓ N : Subgroup G)) := by
  apply Set.disjoint_left.mpr
  intro z h1 h2
  obtain ⟨c,hc,d,hd,e₁⟩ := mem_doubleCoset.mp h1
  obtain ⟨u,hu,v,hv,e₂⟩ := mem_doubleCoset.mp h2
  have eq : ((c*a)⁻¹)⁻¹*g*(a⁻¹*d) = ((u*b)⁻¹)⁻¹*g*(b⁻¹*v) := by
    rw [inv_inv,inv_inv]
    simpa only [mul_assoc] using e₁.symm.trans e₂
  have t := unique_factors h
    (a:=⟨_,P.inv_mem (P.mul_mem hc.1 ha)⟩) (b:=⟨_,P.mul_mem (P.inv_mem ha) hd.1⟩)
    (c:=⟨_,P.inv_mem (P.mul_mem hu.1 hb)⟩) (d:=⟨_,P.mul_mem (P.inv_mem hb) hv.1⟩) eq
  have pair : c*a = u*b := inv_injective (congrArg Subtype.val t.1)
  apply hne
  have s : a*b⁻¹ = c⁻¹*u := by
    calc
      _ = c⁻¹*(c*a)*b⁻¹ := by group
      _ = _ := by rw [pair]; group
  rw [s]
  exact N.mul_mem (N.inv_mem hc.2) hu.2

/-- Test a whole outer cell by checking regularity in the kernel and
exclusion of all nonidentity outer components. -/
theorem outer_test [N.Normal] (hg : g ∈ N) :
    regular P g ↔ regular (P ⊓ N) g ∧
      ∀ a ∈ P, a ∉ N → a*g*a⁻¹ ∉ doubleCoset g (P ⊓ N : Subgroup G) (P ⊓ N : Subgroup G) := by
  constructor
  · intro h
    refine ⟨restrict_regular h inf_le_left,?_⟩
    intro a ha hn hc
    have sep := separate h ha P.one_mem (N:=N) (by simpa using hn)
    rw [one_mul, inv_one, mul_one] at sep
    exact Set.disjoint_left.mp sep (mem_doubleCoset_self _ _ _) hc
  rintro ⟨h,sep⟩
  unfold regular
  apply le_bot_iff.mp
  rintro x ⟨hx,y,hy,e⟩
  change g*y*g⁻¹ = x at e
  have eq : g*y=x*g := by rw [← e]; group
  have kn : y*x⁻¹ ∈ N := by
    have t : y*x⁻¹ = g⁻¹*(x*g*x⁻¹) := by rw [← e]; group
    rw [t]
    exact N.mul_mem (N.inv_mem hg) (Subgroup.Normal.conj_mem _ hg x)
  have xn : x ∈ N := by
    by_contra hn
    apply sep x hx hn
    refine mem_doubleCoset.mpr ⟨1,(P ⊓ N).one_mem,y*x⁻¹,⟨P.mul_mem hy (P.inv_mem hx),kn⟩,?_⟩
    rw [one_mul,← mul_assoc,eq]
  have yn : y ∈ N := by simpa using N.mul_mem kn xn
  exact h.le (show x ∈ (P ⊓ N) ⊓ (P ⊓ N).map (MulAut.conj g).toMonoidHom from
    ⟨⟨hx,xn⟩,y,⟨hy,yn⟩,e⟩)


end SylowFlags

#print axioms SylowFlags.free_at
#print axioms SylowFlags.unique_factors
#print axioms SylowFlags.count_pairs
#print axioms SylowFlags.count_positions
#print axioms SylowFlags.cell_count
#print axioms SylowFlags.split_cell
#print axioms SylowFlags.restrict_regular
#print axioms SylowFlags.separate
#print axioms SylowFlags.outer_test
