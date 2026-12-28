/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import thin_words

/-!
# Kourovka 20.12. Six distinct horizontal contacts at thirteen suffix labels
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f : Alphabet →* G} {M N : Finset Alphabet} {a' : Alphabet}

theorem loss_three (L B P Q C : Finset G) :
    #(singles L B P) + #(singles L B Q) + #(singles L B C) ≤
      #(singles L B (P ∪ Q ∪ C)) + penalty L B P Q + penalty L B P C + penalty L B Q C := by
  have a := loss_union L B P (Q ∪ C)
  have b := loss_union L B Q C
  have c := penalty_add L B P Q C
  rw [union_assoc]
  omega

theorem hits_union (f : Alphabet →* G) (g : G) (apart : Disjoint M N) :
    hits f g (M ∪ N).val = hits f g M.val + hits f g N.val := by
  rw [← disjUnion_eq_union _ _ apart]
  exact hits_add f g M.val N.val

set_option maxHeartbeats 1800000 in
theorem thin_side (faith : FaithfulOn f stencil) (ha : a' = wx ∨ a' = wy)
    (high : 13 ≤ #((({1,f wx,f wy} : Finset G) * {1,(f wy)⁻¹*f wx,v,(f wy)⁻¹*f wx*v,w})))
    (low : #(singles {1,(f a')⁻¹} {1,f wx,f wy} {1,(f wy)⁻¹*f wx,v,(f wy)⁻¹*f wx*v,w}) ≤ 9) :
    3 ≤ hits f v (qqWords a').val + hits f w (qsWords a').val + hits f (w*v⁻¹) (qsWords a').val := by
  obtain ⟨g,h,i⟩ := thirteen_avoid f high
  obtain ⟨d,e⟩ := thin_tables a' ha
  have ab := (paired_chart faith ha 1).penalty_le (paired_chart faith ha v)
  have ac := (paired_chart faith ha 1).penalty_le (lone_chart faith ha w)
  have bc := (paired_chart faith ha v).penalty_le (lone_chart faith ha w)
  rw [inv_one,mul_one v] at ab
  rw [inv_one,mul_one w] at ac
  have r := ab.trans (d.bound g)
  have s := ac.trans (e.bound h)
  have t := bc.trans (e.bound i)
  let P := ratioPair (f wx) (f wy) 1
  let Q := ratioPair (f wx) (f wy) v
  have q := loss_three ({1,(f a')⁻¹} : Finset G) {1,f wx,f wy} P Q {w}
  have eq : P ∪ Q ∪ {w} = ({1,(f wy)⁻¹*f wx,v,(f wy)⁻¹*f wx*v,w} : Finset G) := by
    simp only [P,Q,ratioPair,mul_one,insert_union,singleton_union]
  rw [eq] at q
  unfold P Q ratioPair at q
  rw [(paired_counts faith ha 1).1,(paired_counts faith ha v).1,(paired_counts faith ha w).2] at q
  unfold qqWords qsWords
  omega

theorem six_contacts (faith : FaithfulOn f stencil)
    (high : 13 ≤ #((({1,f wx,f wy} : Finset G) * {1,(f wy)⁻¹*f wx,v,(f wy)⁻¹*f wx*v,w})))
    (l : #(singles {1,(f wx)⁻¹} {1,f wx,f wy} {1,(f wy)⁻¹*f wx,v,(f wy)⁻¹*f wx*v,w}) ≤ 9)
    (r : #(singles {1,(f wy)⁻¹} {1,f wx,f wy} {1,(f wy)⁻¹*f wx,v,(f wy)⁻¹*f wx*v,w}) ≤ 9) :
    6 ≤ hits f v qqList.val + hits f w qsList.val + hits f (w*v⁻¹) qsList.val := by
  have a := thin_side faith (.inl rfl) high l
  have b := thin_side faith (.inr rfl) high r
  obtain ⟨_,_,_,_,p,q,_⟩ := twice_thin_tables
  rw [qqList,qsList,hits_union f _ p,hits_union f _ q,hits_union f _ q]
  omega

#print axioms loss_three
#print axioms hits_union
#print axioms thin_side
#print axioms six_contacts

end Kourovka.«20.12»
