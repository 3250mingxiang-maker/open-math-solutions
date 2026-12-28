/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import seven_sites

/-!
# Kourovka 20.12. Concentration in the direction of the two paired columns of 85
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

open scoped Classical in
theorem projected_contacts_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    {J : Subgroup G} (hv : v ∈ J) (amen : LeftFoelner J) :
    let C := ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G);
    let T := mixedInputs x y u C;
    #(sites J T⁻¹) ≤ 7 ∧ #(sites J (mixedContacts x y u C)⁻¹) ≤ 7 ∧
    #(sites J (({1,x⁻¹} : Finset G)*T)⁻¹ ∩ sites J (({u,u*y⁻¹} : Finset G)*T)⁻¹) ≤ 7 := by
  have d := aligned_85 h2 g
  have pr := d.mixed.five_private g.left g.cols.le (paired_85 _ _ _ _)
  exact ⟨d.seven hv,d.contact_sites pr hv amen,d.cosets pr hv amen⟩

theorem seven_sites_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    #(sites (Subgroup.zpowers v)
      (mixedContacts x y u {1,y⁻¹*x,v,y⁻¹*x*v,w})⁻¹) ≤ 7 :=
  (projected_contacts_85 h2 g (Subgroup.mem_zpowers v) (cyclic_foelner h2 v)).2.1

theorem contact_growth_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (ne : V.Nonempty) :
    #(mixedContacts x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} * V) <
      7 * #V + 4 * (#V - #(returns v V)) := by
  have d := aligned_85 h2 g
  exact d.product (d.mixed.five_private g.left g.cols.le (paired_85 _ _ _ _)) ne

theorem repeated_contacts_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    let C := ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G);
    let I := mixedContacts x y u C;
    #I ≤ 10 ∧ 2*#I ≤ #(I ∩ band I v) + 17 ∧
      (20 ≤ totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C →
        singles {1,x⁻¹} {1,x,y} C = I ∧
        singles {1,x⁻¹} {1,x,y} C = (singles {1,y⁻¹} {1,x,y} C).image (u*·) ∧
        3 ≤ #(I ∩ band I v)) := by
  have d := aligned_85 h2 g
  have pr := d.mixed.five_private g.left g.cols.le (paired_85 _ _ _ _)
  obtain ⟨a,b⟩ := d.mixed.ten g.cols pr
  have f := d.shift pr (Subset.refl _)
  refine ⟨Nat.le_of_lt_succ (a.trans_le b),f,?_⟩
  intro full
  obtain ⟨e,h,k⟩ := d.mixed.twenty_equal g.cols pr full
  rw [e] at k
  rw [k] at f
  exact ⟨e,h,by omega⟩

#print axioms projected_contacts_85
#print axioms seven_sites_85
#print axioms contact_growth_85
#print axioms repeated_contacts_85

end Kourovka.«20.12»
