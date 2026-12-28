/-
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests
/-!
Two outer two-element sets. The center of a unique triple can avoid
any prescribed single value, even if the two shifts have common powers.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
variable {G : Type*} [Group G]
variable {u v x y z : G} {S : Finset G}

/-- The positive cone of the two commuting translations, excluding zero steps. -/
def March (u v x y : G) : Prop :=
  ∃ m n : ℕ, 0 < m + n ∧ u^m * x * v^n = y

theorem march_comp (h : March u v x y) (k : March u v y z) : March u v x z := by
  obtain ⟨a,b,ha,rfl⟩ := h
  obtain ⟨c,d,hc,rfl⟩ := k
  exact ⟨c+a,b+d,by omega,by simp only [pow_add,mul_assoc]⟩

theorem march_reverse (h : March u v x y) : March u⁻¹ v⁻¹ y x := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact ⟨a,b,ha,by rw [inv_pow,inv_pow]; group⟩

theorem march_loop (h : March u v x y) (k : March u v y y) : March u v x x := by
  obtain ⟨a,b,ha,rfl⟩ := h
  obtain ⟨c,d,hc,e⟩ := k
  refine ⟨c,d,hc,?_⟩
  apply mul_right_cancel (b := v^b)
  apply mul_left_cancel (a := u^a)
  calc
    _ = (u^a * u^c) * x * (v^d * v^b) := by simp only [mul_assoc]
    _ = (u^c * u^a) * x * (v^b * v^d) := by
      rw [← pow_add, ← pow_add,Nat.add_comm a c,Nat.add_comm d b,pow_add,pow_add]
    _ = _ := by simpa only [mul_assoc] using e

theorem march_exit (hx : x ∈ S) (no : ¬ March u v x x) :
    ∃ y ∈ S, (x = y ∨ March u v x y) ∧ ∀ z ∈ S, ¬ March u v y z := by
  classical
  let cone (a : G) := S.filter (fun b => a = b ∨ March u v a b)
  have here {a : G} (ha : a ∈ S) : a ∈ cone a := mem_filter.mpr ⟨ha,.inl rfl⟩
  obtain ⟨y,hy,small⟩ :=
    (cone x).exists_min_image (fun a => #(cone a)) ⟨x,here hx⟩
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  have yy : ¬ March u v y y := by
    rcases xy with rfl|p
    · exact no
    · exact fun h => no (march_loop p h)
  refine ⟨y,ys,xy,?_⟩
  intro z hz yz
  have xz : z ∈ cone x := by
    refine mem_filter.mpr ⟨hz,.inr ?_⟩
    rcases xy with rfl|p
    · exact yz
    · exact march_comp p yz
  have lt : cone z ⊂ cone y := by
    constructor
    · intro a ha
      obtain ⟨hs,w⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hs,.inr ?_⟩
      rcases w with rfl|w
      · exact yz
      · exact march_comp yz w
    · intro sub
      rcases (mem_filter.mp (sub (here ys))).2 with rfl|w
      · exact yy yz
      · exact yy (march_comp yz w)
  exact (not_lt_of_ge (small z xz)) (card_lt_card lt)

theorem march_repeat {m n : ℕ} (h : u^m * x * v^n = x) (k : ℕ) :
    u^(m*k) * x * v^(n*k) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.add_comm (m*k),pow_add,pow_add]
    calc
      _ = u^m * (u^(m*k)*x*v^(n*k)) * v^n := by simp only [mul_assoc]
      _ = x := by rw [ih,h]

theorem march_orientation (x : G)
    (hu : ∀ n : ℕ, 0 < n → u^n ≠ 1) (hv : ∀ n : ℕ, 0 < n → v^n ≠ 1) :
    (¬ March u v x x) ∨ (¬ March u v⁻¹ x x) := by
  by_cases f : March u v x x
  · right
    intro b
    obtain ⟨i,j,pos,a⟩ := f
    obtain ⟨k,l,pl,c⟩ := b
    have ip : 0 < i := by
      by_contra! q
      have iz : i = 0 := by omega
      rw [iz,pow_zero,one_mul] at a
      exact hv j (by omega) (mul_left_cancel (a.trans (mul_one x).symm))
    have lp : 0 < l := by
      by_contra! q
      have lz : l = 0 := by omega
      rw [lz,pow_zero,mul_one] at c
      exact hu k (by omega) (mul_right_cancel (c.trans (one_mul x).symm))
    have h := march_repeat a l
    have g := march_repeat c j
    rw [inv_pow,Nat.mul_comm l j] at g
    apply hu (k*j + i*l) (by have := Nat.mul_pos ip lp; omega)
    apply mul_right_cancel (b := x)
    calc
      _ = u^(k*j) * (u^(i*l) * x * v^(j*l)) * (v^(j*l))⁻¹ := by rw [pow_add]; group
      _ = 1*x := by rw [h,g,one_mul]
  · exact .inl f

def Tip (u v : G) (S : Finset G) (x : G) : Prop :=
  u*x ∉ S ∧ x*v ∉ S ∧ u*x*v ∉ S

theorem tip_from_exit (h : ∀ y ∈ S, ¬ March u v x y) : Tip u v S x :=
  ⟨fun a => h _ a ⟨1,0,by decide,by simp⟩,
   fun a => h _ a ⟨0,1,by decide,by simp⟩,
   fun a => h _ a ⟨1,1,by decide,by simp⟩⟩

theorem opposite_tips (hx : x ∈ S) (no : ¬ March u v x x) (r : G) (diff : x ≠ r) :
    ∃ y ∈ S, y ≠ r ∧ (Tip u v S y ∨ Tip u⁻¹ v⁻¹ S y) := by
  have rev : ¬ March u⁻¹ v⁻¹ x x := fun h => no (by simpa using march_reverse h)
  obtain ⟨a,ha,q,t⟩ := march_exit hx no
  by_cases ar : a = r
  · subst a
    obtain ⟨b,hb,k,d⟩ := march_exit hx rev
    refine ⟨b,hb,?_,.inr (tip_from_exit d)⟩
    intro e
    subst b
    have h := march_reverse (k.resolve_left diff)
    rw [inv_inv,inv_inv] at h
    exact no (march_comp (q.resolve_left diff) h)
  · exact ⟨a,ha,ar,.inl (tip_from_exit t)⟩

theorem spare_tip (hx : x ∈ S) (r : G) (diff : x ≠ r)
    (hu : ∀ n : ℕ, 0 < n → u^n ≠ 1) (hv : ∀ n : ℕ, 0 < n → v^n ≠ 1) :
    ∃ y ∈ S, y ≠ r ∧ ∃ s t, (s = u ∨ s = u⁻¹) ∧ (t = v ∨ t = v⁻¹) ∧ Tip s t S y := by
  rcases march_orientation x hu hv with a|a
  · obtain ⟨y,hy,ne,h|h⟩ := opposite_tips hx a r diff
    · exact ⟨y,hy,ne,u,v,.inl rfl,.inl rfl,h⟩
    · exact ⟨y,hy,ne,u⁻¹,v⁻¹,.inr rfl,.inr rfl,h⟩
  · obtain ⟨y,hy,ne,h|h⟩ := opposite_tips hx a r diff
    · exact ⟨y,hy,ne,u,v⁻¹,.inl rfl,.inr rfl,h⟩
    · rw [inv_inv] at h
      exact ⟨y,hy,ne,u⁻¹,v,.inr rfl,.inl rfl,h⟩

def IsCorner (U S V : Finset G) (y : G) : Prop :=
  ∃ a ∈ U, ∃ c ∈ V, ∀ i ∈ U, ∀ j ∈ S, ∀ k ∈ V,
    i*j*k = a*y*c → i = a ∧ j = y ∧ k = c

variable [DecidableEq G]
theorem tip_corner {a b c d : G} (h : Tip (b⁻¹*a) (c*d⁻¹) S y) :
    IsCorner {a,b} S {c,d} y := by
  refine ⟨a,by simp,c,by simp,?_⟩
  intro i hi j hj k hk e
  simp only [mem_insert,mem_singleton] at hi hk
  rcases hi with rfl|rfl <;> rcases hk with rfl|rfl
  · exact ⟨rfl,mul_left_cancel (mul_right_cancel e),rfl⟩
  · exfalso
    apply h.2.1
    have eq := mul_left_cancel (by simpa only [mul_assoc] using e :
      i*(j*k) = i*(y*c))
    rw [← mul_assoc,← eq,mul_inv_cancel_right]
    exact hj
  · exfalso
    apply h.1
    rw [mul_assoc,← mul_right_cancel e,inv_mul_cancel_left]
    exact hj
  · exfalso
    apply h.2.2
    have eq : i⁻¹*a*y*(c*k⁻¹) = j := by
      calc
        _ = i⁻¹*(a*y*c)*k⁻¹ := by group
        _ = j := by rw [← e]; group
    exact eq.symm ▸ hj

theorem spare_center (hx : x ∈ S) (r : G) (diff : x ≠ r)
    (hu : ∀ n : ℕ, 0 < n → u^n ≠ 1) (hv : ∀ n : ℕ, 0 < n → v^n ≠ 1) :
    ∃ y ∈ S, y ≠ r ∧ IsCorner {1,u} S {1,v} y := by
  obtain ⟨y,hy,hyr,s,t,hs,ht,tip⟩ := spare_tip hx r diff hu hv
  refine ⟨y,hy,hyr,?_⟩
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · rw [Finset.pair_comm 1 s,Finset.pair_comm 1 t]
    exact tip_corner (by simpa)
  · rw [Finset.pair_comm 1 s]
    exact tip_corner (by simpa)
  · rw [Finset.pair_comm 1 t]
    exact tip_corner (by simpa)
  · exact tip_corner (by simpa)

open scoped Pointwise in
theorem corner_lift {E B F U V T : Finset G}
    (sub : T ⊆ E * B * F) (inside : y ∈ T)
    (sealed : ∀ a ∈ U, ∀ c ∈ V, ∀ i ∈ U, ∀ q ∈ E * B * F, ∀ k ∈ V,
       i*q*k = a*y*c → q ∈ T)
    (unique : ∀ a ∈ E, ∀ b ∈ B, ∀ c ∈ F, a*b*c = y →
       ∀ i ∈ E, ∀ j ∈ B, ∀ k ∈ F, i*j*k = y → i = a ∧ j = b ∧ k = c)
    (out : IsCorner U T V y) : Triple (U * E) B (F * V) := by
  obtain ⟨p,hp,c,hc,pc⟩ := mem_mul.mp (sub inside)
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
  obtain ⟨l,hl,r,hr,H⟩ := out
  refine ⟨l*a,mul_mem_mul hl ha,b,hb,c*r,mul_mem_mul hc hr,?_⟩
  intro m hm j hj n hn eq
  obtain ⟨s,hs,i,hi,rfl⟩ := mem_mul.mp hm
  obtain ⟨k,hk,t,ht,rfl⟩ := mem_mul.mp hn
  have e : s*(i*j*k)*t = l*y*r := by
    rw [← pc]
    simpa only [mul_assoc] using eq
  have ht' := sealed l hl r hr s hs _ (mul_mem_mul (mul_mem_mul hi hj) hk) t ht e
  obtain ⟨es,ej,et⟩ := H s hs _ ht' t ht e
  obtain ⟨ei,e',ek⟩ := unique a ha b hb c hc pc i hi j hj k hk ej
  exact ⟨by rw [es,ei],e',by rw [ek,et]⟩

#print axioms tip_corner
#print axioms spare_center
#print axioms corner_lift

#print axioms march_comp
#print axioms march_reverse
#print axioms march_loop
#print axioms march_exit
#print axioms march_repeat
#print axioms march_orientation
#print axioms tip_from_exit
#print axioms opposite_tips
#print axioms spare_tip
end Kourovka.«20.12»
