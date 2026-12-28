/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import colored85

/-!
# Kourovka 20.12. Separation of the three suffix blocks at thirteen labels
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem ratio_product_five (x y a : G) :
    #(({1,x,y} : Finset G)*ratioPair x y a) ≤ 5 := by
  have sub : ({1,x,y} : Finset G)*ratioPair x y a ⊆
      {a,y⁻¹*x*a,x*a,x*(y⁻¹*x*a),y*a} := by
    intro t ht
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp ht
    simp only [ratioPair,mem_insert,mem_singleton] at hb hc
    rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl <;> simp [mul_assoc]
  refine (card_le_card sub).trans ?_
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (by simp)) 1)) 1)) 1)

theorem thirteen_split (high : 13 ≤ #((({1,x,y} : Finset G) * {1,y⁻¹*x,v,y⁻¹*x*v,w}))) :
    let B := ({1,x,y} : Finset G);
    let P := B*ratioPair x y 1;
    let Q := B*ratioPair x y v;
    let S := B*{w};
    Disjoint P Q ∧ Disjoint P S ∧ Disjoint Q S := by
  have e : ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G) =
      ratioPair x y 1 ∪ ratioPair x y v ∪ {w} := by
    ext t
    simp only [ratioPair,mul_one,mem_union,mem_insert,mem_singleton]
    tauto
  rw [e,mul_union,mul_union] at high
  let B := ({1,x,y} : Finset G)
  let P := B*ratioPair x y 1
  let Q := B*ratioPair x y v
  let S := B*{w}
  have p : #P ≤ 5 := ratio_product_five _ _ _
  have q : #Q ≤ 5 := ratio_product_five _ _ _
  have s : #S ≤ 3 := by
    refine (card_mul_le).trans ?_
    rw [card_singleton,mul_one]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  have pq := card_union_le P Q
  have both := card_union_le (P ∪ Q) S
  change 13 ≤ #(P ∪ Q ∪ S) at high
  have a : Disjoint (P ∪ Q) S := card_union_eq_card_add_card.mp (by omega)
  have k : Disjoint P Q := card_union_eq_card_add_card.mp (by omega)
  exact ⟨k,disjoint_union_left.mp a⟩

variable {f : Alphabet →* G} {U' V' : Finset Alphabet}

theorem avoid_quotients (sep : Disjoint (band (U'.image f) a) (band (V'.image f) b))
    (t : Alphabet) (eq : f t = b*a⁻¹) : t ∉ V'⁻¹ * U' := by
  intro ht
  obtain ⟨r,hr,s,hs,e⟩ := mem_mul.mp ht
  obtain ⟨i,hi,rfl⟩ := mem_inv.mp hr
  rw [← e,map_mul,map_inv] at eq
  have u : f s * a = f i * b := by
    rw [inv_mul_eq_iff_eq_mul] at eq
    rw [eq]
    group
  exact disjoint_left.mp sep (mem_band.mpr ⟨_,mem_image_of_mem _ hs,rfl⟩)
    (mem_band.mpr ⟨_,mem_image_of_mem _ hi,u.symm⟩)

def suffixPair := alphabetB * {1,wd}
def qqForbidden := suffixPair⁻¹ * suffixPair
def qsForbidden := alphabetB⁻¹ * suffixPair

theorem pair_suffix_band (f : Alphabet →* G) (a : G) :
    band (suffixPair.image f) a =
      ({1,f wx,f wy} : Finset G) * ratioPair (f wx) (f wy) a := by
  rw [suffixPair,image_mul,← mul_band]
  simp only [ratioPair,alphabetB,wd,band,image_insert,image_singleton,map_mul,map_inv,map_one,one_mul]

theorem solo_suffix_band (f : Alphabet →* G) (a : G) :
    band (alphabetB.image f) a = ({1,f wx,f wy} : Finset G)*{a} := by
  simp only [alphabetB,band,image_insert,image_singleton,map_one,one_mul]
  ext t
  simp only [mem_mul,mem_insert,mem_singleton]
  grind


theorem thirteen_avoid (f : Alphabet →* G) (high :
    13 ≤ #((({1,f wx,f wy} : Finset G) * {1,(f wy)⁻¹*f wx,v,(f wy)⁻¹*f wx*v,w}))) :
    (∀ t, f t = v → t ∉ qqForbidden) ∧
    (∀ t, f t = w → t ∉ qsForbidden) ∧
    (∀ t, f t = w*v⁻¹ → t ∉ qsForbidden) := by
  obtain ⟨a,b,c⟩ := thirteen_split high
  rw [← pair_suffix_band,← pair_suffix_band] at a
  rw [← pair_suffix_band,← solo_suffix_band] at b c
  simpa only [inv_one,mul_one,qqForbidden,qsForbidden] using
    And.intro (avoid_quotients a) (And.intro (avoid_quotients b) (avoid_quotients c))

#print axioms ratio_product_five
#print axioms thirteen_split
#print axioms avoid_quotients
#print axioms pair_suffix_band
#print axioms solo_suffix_band
#print axioms thirteen_avoid

end Kourovka.«20.12»
