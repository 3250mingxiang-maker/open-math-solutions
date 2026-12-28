/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import color_partition

/-!
# Kourovka 20.12. The collision graph costs at least its chromatic number
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f g : G → ℕ}

/-- Two distinct inputs meet on the same side. -/
def SideEdge (L R : Finset G) (x y : G) : Prop :=
  x ≠ y ∧ ∃ a b : G, (a ∈ L ∧ b ∈ L ∨ a ∈ R ∧ b ∈ R) ∧ a*x = b*y

theorem ContactPartition.proper (c : ContactPartition L R T D k f g)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (l : 2 ≤ #L) (r : 2 ≤ #R) (hx : x ∈ T) (hy : y ∈ T)
    (edge : SideEdge L R x y) : f x ≠ f y := by
  intro e
  obtain ⟨n,a,b,m,h⟩ := edge
  have ne : a ≠ b := fun q => n (mul_left_cancel (show b*x = b*y by rwa [q] at h))
  have s := c.tight (f x) (c.onInput _ hx)
  have i : x ∈ T.filter (fun z => f z = f x) := mem_filter.mpr ⟨hx,rfl⟩
  have j : y ∈ T.filter (fun z => f z = f x) := mem_filter.mpr ⟨hy,e.symm⟩
  rcases m with t|t
  · exact s.no_left pr eq sep r ⟨a,t.1,x,i,b,t.2,y,j,ne,h,rfl⟩
  exact s.no_right pr eq sep l ⟨a,t.1,x,i,b,t.2,y,j,ne,h,rfl⟩

theorem ContactPartition.lifts (c : ContactPartition L R T D k f g) (hz : z ∈ D) :
    (∃ a ∈ L, ∃ x ∈ T, a*x = z ∧ f x = g z) ∧
    (∃ b ∈ R, ∃ y ∈ T, b*y = z ∧ f y = g z) := by
  have s := c.tight (g z) (c.onOutput _ hz)
  have h : z ∈ D.filter (fun a => g a = g z) := mem_filter.mpr ⟨hz,rfl⟩
  have lift (U : Finset G) (m : z ∈ U * (T.filter fun x => f x = g z)) :
      ∃ a ∈ U, ∃ x ∈ T, a*x = z ∧ f x = g z := by
    obtain ⟨a,ha,x,hx,e⟩ := mem_mul.mp m
    exact ⟨a,ha,x,(mem_filter.mp hx).1,e,(mem_filter.mp hx).2⟩
  exact ⟨lift L (s.left h),lift R (s.right h)⟩

theorem ContactPartition.cell (c : ContactPartition L R T D k f g)
    (hz : z ∈ D) (e : a*x = z) (un : UniqueMul L T a x ∨ UniqueMul R T a x) :
    f x = g z := by
  obtain ⟨⟨i,hi,y,hy,d,u⟩,⟨j,hj,v,hv,h,w⟩⟩ := c.lifts hz
  rcases un with l|r
  · rw [← (l hi hy (d.trans e.symm)).2,u]
  rw [← (r hj hv (h.trans e.symm)).2,w]

theorem CommonOutputs.clique (d : CommonOutputs L R T D)
    (pr : PrivateBlock A L R) (eq : A = L ∪ R) (sep : Disjoint L R)
    (l : 2 ≤ #L) (r : 2 ≤ #R) (sub : S ⊆ T)
    (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → SideEdge L R x y) : #D + #S ≤ #T := by
  obtain ⟨f,g,c⟩ := d.partition pr eq sep
  have inj : Set.InjOn f S := by
    intro a ha b hb e
    by_contra ne
    exact c.proper pr eq sep l r (sub ha) (sub hb) (cl a ha b hb ne) e
  have h : S.image f ⊆ range (#T - #D) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (c.onInput _ (sub ha))
  have v := card_le_card h
  rw [card_range,card_image_of_injOn inj] at v
  rcases T.eq_empty_or_nonempty with m|m
  · subst T
    have z := d.left
    simp only [mul_empty,subset_empty] at z
    simp [z,subset_empty.mp sub]
  have n := d.bound pr eq sep m
  omega

#print axioms ContactPartition.proper
#print axioms ContactPartition.lifts
#print axioms ContactPartition.cell
#print axioms CommonOutputs.clique

end Kourovka.«20.12»
