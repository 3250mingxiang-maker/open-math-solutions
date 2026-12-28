/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import nine_contacts

/-!
# Kourovka 20.12. The improved contact estimate with a variable right shift
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem mul_shift_pair (T : Finset G) (v : G) :
    T*{1,v} = T ∪ band T v := by
  ext g
  rw [mem_mul,mem_union,mem_band]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rcases mem_insert.mp hb with e|e
    · exact .inl (by rwa [e,mul_one])
    exact .inr ⟨a,ha,by rw [mem_singleton.mp e]⟩
  rintro (hg|⟨a,ha,rfl⟩)
  · exact ⟨g,hg,1,by simp,mul_one _⟩
  exact ⟨a,ha,v,by simp,rfl⟩

theorem MixedRows.balanced_shift (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (hit : D ⊆ mixedContacts x y u C) (g : G) :
    let T := mixedInputs x y u C;
    2*#D + #(T ∩ band T g) + 2 ≤ 2*#T + #(D ∩ band D g) := by
  have h := d.pad_contacts pr (show ({1,g} : Finset G).Nonempty from ⟨1,by simp⟩)
    ((d.inputs.subset hit).product {1,g})
  rw [mul_shift_pair,mul_shift_pair] at h
  have a := card_union_add_card_inter D (band D g)
  have b := card_union_add_card_inter (mixedInputs x y u C) (band (mixedInputs x y u C) g)
  rw [card_band] at a b
  dsimp only
  omega

theorem Aligned.strong_shift (d : Aligned x y u v C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (hit : D ⊆ mixedContacts x y u C) :
    2*#D ≤ #(D ∩ band D v) + 16 := by
  have c := d.mixed.balanced_shift pr hit v
  obtain ⟨K,k,n⟩ := d.segment_bound
  have b := k.inter
  have h := (d.mixed.ten d.size pr).2
  dsimp only at c
  omega

theorem Aligned.strong_product (d : Aligned x y u v C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) (ne : V.Nonempty) :
    #(mixedContacts x y u C * V) + 1 < 7 * #V + 4 * (#V - #(returns v V)) := by
  obtain ⟨K,k,n⟩ := d.segment_bound
  have le := k.cost d.mixed.up (d.mixed.ten d.size pr).2 n V
  have r := returns_le v V
  have l := d.mixed.contact_margin pr ne
  omega

theorem nine_contacts_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    let C := ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G);
    let I := mixedContacts x y u C;
    #I ≤ 9 ∧ totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C ≤ 18 ∧
      2 * #I ≤ #(I ∩ band I v) + 16 ∧
      ∀ V : Finset G, V.Nonempty → #(I * V) + 1 < 7 * #V + 4 * (#V - #(returns v V)) := by
  have d := aligned_85 h2 g
  have pr := d.mixed.five_private g.left g.cols.le (paired_85 _ _ _ _)
  obtain ⟨a,b⟩ := d.mixed.nine g.cols pr
  exact ⟨(Nat.le_add_right _ _).trans a,(Nat.le_add_right _ _).trans b,
    d.strong_shift pr (Subset.refl _),fun _ => d.strong_product pr⟩

#print axioms mul_shift_pair
#print axioms MixedRows.balanced_shift
#print axioms Aligned.strong_shift
#print axioms Aligned.strong_product
#print axioms nine_contacts_85

end Kourovka.«20.12»
