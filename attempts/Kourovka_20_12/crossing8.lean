/-
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests
/-!
A deletion bound for products shared by two sets of rows.
The set of suffixes T can be arbitrary.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
namespace CrossEight
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C D L R T X P : Finset G} {a b c d g i p q r s t x y : G}

def Few (P C : Finset G) (p q : G) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, UniqueMul P C p c → UniqueMul P C q c →
    UniqueMul P C p d → UniqueMul P C q d → c = d

def Sole (X P : Finset G) (g : G) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ r ∈ P, ∀ s ∈ P, x*r = g → y*s = g → x = y

theorem two_origins (hf : ActiveIn P C {p,q})
    (hc : c ∈ C) (un : UniqueMul (X*P) C g c) (no : ¬ Sole X P g) :
    (∃ x ∈ X, x*p = g) ∧ UniqueMul P C p c ∧ UniqueMul P C q c := by
  unfold Sole at no
  push Not at no
  obtain ⟨x,hx,y,hy,r,hr,s,hs,ex,ey,ne⟩ := no
  have u : UniqueMul P C r c := drop_multiplier hx (by rwa [ex])
  have v : UniqueMul P C s c := drop_multiplier hy (by rwa [ey])
  have nr : r ≠ s := by
    rintro rfl
    exact ne (mul_right_cancel (ex.trans ey.symm))
  have hi := hf r hr c hc u
  have hj := hf s hs c hc v
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with e|e
  · exact (nr e.symm).elim
  · exact ⟨⟨x,hx,ex⟩,u,e ▸ v⟩
  · exact ⟨⟨y,hy,e ▸ ey⟩,e ▸ v,u⟩
  · exact (nr e.symm).elim

theorem carry (hx : x ∈ X) (h : x*p = g) (v : p*c*t ∈ P*C) :
    g*c*t ∈ X*P*C := by
  rw [← h, mul_assoc x p c, mul_assoc x (p*c) t, mul_assoc X P C]
  exact mul_mem_mul hx v

theorem one_origin (up : HasUniqueNProd 2 G) (mult : Multiple A B p)
    (hc : C.Nonempty) (hf : ActiveIn (A*B) C {p,q}) (few : Few (A*B) C p q)
    (hx : X.Nonempty) :
    ∃ g ∈ X*(A*B), ∃ c ∈ C, UniqueMul (X*(A*B)) C g c ∧ Sole X (A*B) g := by
  have hp : p ∈ A*B := by
    obtain ⟨i,hi,j,hj,_,_,_,_,_,e,_⟩ := mult
    exact mem_mul.mpr ⟨i,hi,j,hj,e⟩
  have hX := hx.mul (show (A*B).Nonempty from ⟨p,hp⟩)
  by_contra h
  obtain ⟨g,hg,c,hc',u⟩ := (two_iff.mp up).uniqueMul_of_nonempty hX hc
  have v := two_origins hf hc' u (fun e => h ⟨g,hg,c,hc',u,e⟩)
  obtain ⟨t,nt,hr,hl⟩ := active_neighbors mult hc'
  obtain ⟨z,hz,d,hd,w,_,gap⟩ := directional_unique up hX hc nt nt
  obtain ⟨⟨y,hy,ey⟩,v₁,v₂⟩ := two_origins hf hd w (fun e => h ⟨z,hz,d,hd,w,e⟩)
  have cd := few c hc' d hd v.2.1 v.2.2 v₁ v₂
  subst d
  exact gap.elim (· (carry hy ey hr)) (· (carry hy ey hl))

theorem private_slot_in_rows (sole : Sole X (A*B) g)
    (hx : x ∈ X) (ha : a ∈ A) (hb : b ∈ B) (h : x*(a*b) = g)
    (hy : y ∈ X) (hi : i ∈ A) (e : x*a = y*i) : x = y := by
  apply sole x hx y hy (a*b) (mul_mem_mul ha hb) (i*b) (mul_mem_mul hi hb) h
  rw [← mul_assoc,← e,mul_assoc,h]

def Uses (A B L : Finset G) (p : G) : Prop :=
  ∀ a ∈ L, a ∈ A ∧ ∃ b ∈ B, a*b = p

theorem cross_leaf (up : HasUniqueNProd 2 G) (mult : Multiple A B p)
    (hc : C.Nonempty) (hf : ActiveIn (A*B) C {p,q}) (few : Few (A*B) C p q)
    (left : Uses A B L p) (right : Uses A B R q)
    (hd : D.Nonempty) (sub : D ⊆ (L*T) ∩ (R*T)) :
    ∃ d ∈ D, ∃ t ∈ T, (∃ a ∈ A, a*t = d) ∧
      (∀ i ∈ A, i*t ∈ D → i*t = d) := by
  have nx : D⁻¹.Nonempty := by
    obtain ⟨r,hr⟩ := hd
    exact ⟨r⁻¹,inv_mem_inv hr⟩
  obtain ⟨g,hg,c,cc,u,sole⟩ := one_origin up mult hc hf few nx
  obtain ⟨x,hx,r,hr,e⟩ := mem_mul.mp hg
  have hd' : x⁻¹ ∈ D := by simpa using inv_mem_inv hx
  have hu : UniqueMul (A*B) C r c := drop_multiplier hx (by rwa [e])
  have k := hf r hr c cc hu
  obtain ⟨l,rgt⟩ := mem_inter.mp (sub hd')
  have pick : ∃ a ∈ A, ∃ t ∈ T, a*t = x⁻¹ ∧ ∃ b ∈ B, a*b = r := by
    simp only [mem_insert,mem_singleton] at k
    rcases k with v|v
    · obtain ⟨a,ha,t,ht,f⟩ := mem_mul.mp l
      exact ⟨a,(left a ha).1,t,ht,f,v.symm ▸ (left a ha).2⟩
    · obtain ⟨a,ha,t,ht,f⟩ := mem_mul.mp rgt
      exact ⟨a,(right a ha).1,t,ht,f,v.symm ▸ (right a ha).2⟩
  obtain ⟨a,ha,t,ht,f,b,hb,ab⟩ := pick
  refine ⟨x⁻¹,hd',t,ht,⟨a,ha,f⟩,?_⟩
  intro i hi hm
  have step : x*a = (i*t)⁻¹*i := by
    calc
      _ = (a*t)⁻¹*a := by rw [f,inv_inv]
      _ = _ := by group
  have xy := private_slot_in_rows sole hx ha hb (by rwa [ab]) (inv_mem_inv hm) hi step
  rw [xy,inv_inv]

theorem erase_leaf (ls : L ⊆ A) (rs : R ⊆ A)
    (h : ∀ i ∈ A, i*t ∈ (L*T) ∩ (R*T) → i*t = d) :
    ((L*T) ∩ (R*T)).erase d ⊆ (L*T.erase t) ∩ (R*T.erase t) := by
  intro v hv
  obtain ⟨ne,hh⟩ := mem_erase.mp hv
  have pick {S : Finset G} (incl : S ⊆ A) (hv' : v ∈ S*T) : v ∈ S*T.erase t := by
    obtain ⟨i,hi,s,hs,e⟩ := mem_mul.mp hv'
    have n : s ≠ t := by
      rintro rfl
      exact ne (e ▸ h i (incl hi) (e.symm ▸ hh))
    exact mem_mul.mpr ⟨i,hi,s,mem_erase.mpr ⟨n,hs⟩,e⟩
  exact mem_inter.mpr ⟨pick ls (mem_inter.mp hh).1,pick rs (mem_inter.mp hh).2⟩

def Leaf (A T D : Finset G) : Prop :=
  ∃ d ∈ D, ∃ t ∈ T, (∃ a ∈ A, a*t = d) ∧
    (∀ i ∈ A, i*t ∈ D → i*t = d)

theorem deletion_bound (ls : L ⊆ A) (rs : R ⊆ A) (dis : Disjoint L R)
    (leaf : ∀ W : Finset G, ((L*W) ∩ (R*W)).Nonempty → Leaf A W ((L*W) ∩ (R*W)))
    (nt : T.Nonempty) : #((L*T) ∩ (R*T)) < #T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases ((L*T) ∩ (R*T)).eq_empty_or_nonempty with empty|hd
    · rw [empty,card_empty]
      exact card_pos.mpr nt
    obtain ⟨d,nd,t,ht,_,h⟩ := leaf T hd
    have small : (T.erase t).Nonempty := by
      obtain ⟨l,r⟩ := mem_inter.mp nd
      obtain ⟨a,ha,s,hs,u⟩ := mem_mul.mp l
      obtain ⟨b,hb,v,hv,k⟩ := mem_mul.mp r
      by_cases e : s = t
      · refine ⟨v,mem_erase.mpr ⟨?_,hv⟩⟩
        intro f
        rw [e] at u
        rw [f] at k
        exact disjoint_left.mp dis ha ((mul_right_cancel (k.trans u.symm)) ▸ hb)
      · exact ⟨s,mem_erase.mpr ⟨e,hs⟩⟩
    have prev := ih _ (erase_ssubset ht) small
    have sub := erase_leaf ls rs h
    have size := card_le_card sub
    have k := card_erase_add_one nd
    have l := card_erase_add_one ht
    omega

theorem cross_bound (up : HasUniqueNProd 2 G) (mult : Multiple A B p)
    (hc : C.Nonempty) (hf : ActiveIn (A*B) C {p,q}) (few : Few (A*B) C p q)
    (left : Uses A B L p) (right : Uses A B R q) (dis : Disjoint L R)
    (nt : T.Nonempty) : #((L*T) ∩ (R*T)) < #T := by
  exact deletion_bound (fun _ h => (left _ h).1) (fun _ h => (right _ h).1) dis
    (fun _ hd => cross_leaf up mult hc hf few left right hd (Subset.refl _)) nt

/- The letter b need only be exclusive for this particular partner c.
   There is no bound on the number of active labels in this version. -/
theorem exclusive_leaf (up : HasUniqueNProd 2 G) (hp : (A*B).Nonempty) (hc : C.Nonempty)
    (hd : D.Nonempty)
    (loc : ∀ d ∈ D, ∀ r ∈ A*B, ∀ c ∈ C, UniqueMul (A*B) C r c →
      ∃ a ∈ A, ∃ b ∈ B, ∃ t ∈ T, a*t = d ∧ a*b = r ∧
      ∀ i ∈ A, UniqueMul (A*B) C (i*b) c → i = a) : Leaf A T D := by
  have nx : D⁻¹.Nonempty := by
    obtain ⟨d,hd⟩ := hd
    exact ⟨d⁻¹,inv_mem_inv hd⟩
  obtain ⟨g,hg,c,hc',u⟩ := (two_iff.mp up).uniqueMul_of_nonempty (nx.mul hp) hc
  obtain ⟨x,hx,r,hr,e⟩ := mem_mul.mp hg
  have hd' : x⁻¹ ∈ D := by simpa using inv_mem_inv hx
  obtain ⟨a,ha,b,_,t,ht,atd,ab,only⟩ :=
    loc x⁻¹ hd' r hr c hc' (drop_multiplier hx (by rwa [e]))
  refine ⟨x⁻¹,hd',t,ht,⟨a,ha,atd⟩,?_⟩
  intro i hi h
  have step : (i*t)⁻¹*(i*b) = g := by
    rw [← e,← ab]
    calc
      _ = (a*t)⁻¹*(a*b) := by group
      _ = _ := by rw [atd,inv_inv]
  have v : UniqueMul (A*B) C (i*b) c :=
    drop_multiplier (inv_mem_inv h) (by rwa [step])
  rw [only i hi v,atd]

def Apart (A B : Finset G) (p q : G) : Prop :=
  ∀ a ∈ A, ∀ i ∈ A, ∀ b ∈ B, a*b = p → i*b = q → False

theorem apart_bound (up : HasUniqueNProd 2 G) (hp : (A*B).Nonempty) (hc : C.Nonempty)
    (hf : ActiveIn (A*B) C {p,q}) (apart : Apart A B p q)
    (left : Uses A B L p) (right : Uses A B R q) (dis : Disjoint L R)
    (nt : T.Nonempty) : #((L*T) ∩ (R*T)) < #T := by
  refine deletion_bound (fun _ h => (left _ h).1) (fun _ h => (right _ h).1) dis ?_ nt
  intro W hd
  apply exclusive_leaf up hp hc hd
  intro d hd' r hr c cc u
  obtain ⟨l,rgt⟩ := mem_inter.mp hd'
  have choice := hf r hr c cc u
  simp only [mem_insert,mem_singleton] at choice
  rcases choice with rfl|rfl
  · obtain ⟨a,ha,t,ht,e⟩ := mem_mul.mp l
    obtain ⟨aa,b,hb,ab⟩ := left a ha
    refine ⟨a,aa,b,hb,t,ht,e,ab,?_⟩
    intro i hi ui
    have im := hf (i*b) (mul_mem_mul hi hb) c cc ui
    simp only [mem_insert,mem_singleton] at im
    exact im.elim (fun h => mul_right_cancel (h.trans ab.symm))
      (fun h => (apart a aa i hi b hb ab h).elim)
  · obtain ⟨a,ha,t,ht,e⟩ := mem_mul.mp rgt
    obtain ⟨aa,b,hb,ab⟩ := right a ha
    refine ⟨a,aa,b,hb,t,ht,e,ab,?_⟩
    intro i hi ui
    have im := hf (i*b) (mul_mem_mul hi hb) c cc ui
    simp only [mem_insert,mem_singleton] at im
    exact im.elim (fun h => (apart i hi a aa b hb h ab).elim)
      (fun h => mul_right_cancel (h.trans ab.symm))

#print axioms deletion_bound
#print axioms exclusive_leaf
#print axioms apart_bound
#print axioms two_origins
#print axioms carry
#print axioms one_origin
#print axioms private_slot_in_rows
#print axioms cross_leaf
#print axioms erase_leaf
#print axioms cross_bound
end CrossEight
end Kourovka.«20.12»
