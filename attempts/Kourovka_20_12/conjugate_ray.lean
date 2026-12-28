/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import site_edges

/-!
# Kourovka 20.12. Conjugate powers escaping the commensurator
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {R₁ : Type*} [Group R₁] [DecidableEq R₁] {π : G →* R₁} {H : Subgroup G}

/-- When selecting an edge of the cycle of conjugates, keep the
ratio of the two origins. Every power of this conjugate escapes. -/
theorem TurnList.conjugate_ray (l : TurnList L z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (amen : LeftFoelner π.ker) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ n : ℕ, 0 < n →
      π ((a⁻¹*b)*z^n*(a⁻¹*b)⁻¹) ∉ powerGroup (π z) := by
  let S := L.image (fun v => v*z^2*v⁻¹)
  have h : ClosedWalk powerGroup (S.image π) :=
    (l 2 le_rfl).coset_walk h2 (conjugates_out h2 hz (by decide)) amen
  obtain ⟨m,hm,_,v,_,step⟩ := h
  obtain ⟨h0,e⟩ := step 0 (by omega)
  have h1 := (step 1 (by omega)).1
  obtain ⟨x,hx,hx'⟩ := mem_image.mp h0
  obtain ⟨y,hy,hy'⟩ := mem_image.mp h1
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  refine ⟨a,ha,b,hb,?_⟩
  intro n hn bad
  have p := transport_conj bad (π a) 2
  apply e
  refine ⟨n,hn,?_⟩
  change (v 1)^n ∈ powerGroup (v 0)
  rw [← hx',← hy']
  simp only [← map_pow,← map_inv,← map_mul] at p
  rw [conj_power,show a*((a⁻¹*b)*(z^n)^2*(a⁻¹*b)⁻¹)*a⁻¹ =
      b*(z^2)^n*b⁻¹ by rw [← pow_mul,Nat.mul_comm,pow_mul];group] at p
  rw [← map_pow,conj_power]
  exact p

theorem LocalTurns.conjugate_ray (l : LocalTurns H z)
    (h2 : HasUniqueNProd 2 G) (hz : z ≠ 1) (amen : LeftFoelner π.ker) :
    ∃ w ∈ H, ∀ n : ℕ, 0 < n → π (w*z^n*w⁻¹) ∉ powerGroup (π z) := by
  obtain ⟨L,sub,t⟩ := l
  obtain ⟨a,ha,b,hb,r⟩ := t.conjugate_ray h2 hz amen
  exact ⟨a⁻¹*b,H.mul_mem (H.inv_mem (sub _ ha)) (sub _ hb),r⟩

theorem Marking.commensurator_ray (d : Marking A B C p q)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (ratios : ∀ i ∈ B, ∀ j ∈ B, i⁻¹*j ∈ H) (shift : p⁻¹*q ∈ H)
    (amen : LeftFoelner π.ker) :
    ∃ w ∈ H, ∀ n : ℕ, 0 < n → π (w*(p⁻¹*q)^n*w⁻¹) ∉ powerGroup (π (p⁻¹*q)) := by
  have ne : (p⁻¹*q)^2 ≠ 1 := positive_power_ne h2 (fun e =>
    d.ne (inv_mul_eq_one.mp e)) (by decide)
  obtain ⟨w,hw,out⟩ := (d.relative_square h2 bad ca cb hc ratios shift).conjugate_ray h2 ne amen
  refine ⟨w,hw,?_⟩
  intro n hn h
  apply out n hn
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  have r := power_base ((powerGroup (π (p⁻¹*q))).pow_mem h 2) 2
  rwa [← map_pow,← map_pow,conj_power] at r

theorem TwoLayers.commensurator_ray (d : TwoLayers x y u C)
    (hx : x ∈ H) (hy : y ∈ H) (hu : u ∈ H) :
    ∃ w ∈ H, ∀ n : ℕ, 0 < n → w*u^n*w⁻¹ ∉ powerGroup u := by
  have sub : ∀ t ∈ ({1,x,y} : Finset G), t ∈ H := by simp [hx,hy]
  have out := d.marked.commensurator_ray d.up d.bad d.full d.size d.last
    (fun _ hi _ hj => H.mul_mem (H.inv_mem (sub _ hi)) (sub _ hj))
    (by simpa only [inv_one,one_mul] using hu) (identity_amenable G)
  simpa only [inv_one,one_mul,MonoidHom.id_apply] using out

#print axioms TurnList.conjugate_ray
#print axioms LocalTurns.conjugate_ray
#print axioms Marking.commensurator_ray
#print axioms TwoLayers.commensurator_ray

end Kourovka.«20.12»
