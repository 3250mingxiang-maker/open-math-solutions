/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import outside72
public import outside85

@[expose] public section

/-!
## Two parallel pairs and a singleton
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

structure Twin (x y u v w : G) (C : Finset G) : Prop where
  data : TwoLayers x y u C
  few : FewColumns x y u C {1,v,w}
  lone : column (middleGroup x y) C w = {w}
  first : column (middleGroup x y) C 1 = {1,y⁻¹}
  second : column (middleGroup x y) C v = {v,y⁻¹*v}

theorem Twin.reverse (d : Twin x y u v w C) : Twin x y u⁻¹ v w C :=
  ⟨d.data.reverse,d.few.reverse,d.lone,d.first,d.second⟩

theorem Twin.pair (d : Twin x y u v w C) (ha : a ∈ ({1,v} : Finset G)) :
    column (middleGroup x y) C a = {a,y⁻¹*a} := by
  rcases mem_insert.mp ha with rfl|h
  · simpa using d.first
  rw [mem_singleton.mp h,d.second]

theorem Twin.hy (d : Twin x y u v w C) : Beyond x y :=
  (d.data.transports_both d.few (by simp) d.lone (by simp)
    (d.pair (a := 1) (by simp))).1

theorem Twin.locate (d : Twin x y u v w C) (ht : t ∈ C) :
    column (middleGroup x y) C t = {w} ∨
    ∃ a ∈ ({1,v} : Finset G), column (middleGroup x y) C t = {a,y⁻¹*a} := by
  obtain ⟨a,ha,h⟩ := d.few.cover t ht
  rw [linked_columns h]
  by_cases e : a = w
  · exact .inl (e.symm ▸ d.lone)
  have p : a ∈ ({1,v} : Finset G) := by
    simp only [mem_insert,mem_singleton] at ha ⊢
    tauto
  exact .inr ⟨a,p,d.pair p⟩

theorem Twin.light (d : Twin x y u v w C) (t : G) (ht : t ∈ C) :
    AnchorColumn x y (column (middleGroup x y) C t) := by
  rcases d.locate ht with h|⟨b,_,h⟩
  · exact ⟨w,.inl h⟩
  exact ⟨b,.inr (.inl h)⟩

theorem Twin.hit (d : Twin x y u v w C)
    (hi : i ∈ ({1,x,y} : Finset G)) (hj : j ∈ ({1,x,y} : Finset G))
    (eq : i*a = j*(y⁻¹*a)) : i = 1 := by
  rw [← mul_assoc] at eq
  have g := mul_right_cancel eq
  by_cases h : j = y
  · rw [g,h,mul_inv_cancel]
  have mem : i ∈ fiveGrid x y := by
    simp only [fiveGrid,mem_insert,mem_singleton] at hi ⊢
    tauto
  have ax : j ∈ axisThree x := by
    simp only [axisThree,mem_insert,mem_singleton] at hj ⊢
    tauto
  exact (disjoint_left.mp (d.data.pair_disjoint d.hy) mem (mem_band.mpr ⟨_,ax,g.symm⟩)).elim

theorem Twin.same_end (d : Twin x y u v w C)
    (hi : i ∈ ({1,x,y} : Finset G)) (hj : j ∈ ({1,x,y} : Finset G))
    (ha : a ∈ C) (hb : b ∈ C) (ne : i ≠ j) (e : i*a = t) (f : j*b = t) :
    t ∈ ({1,v} : Finset G) ∧ (i = 1 ∨ j = 1) := by
  let J := middleGroup x y
  have sub : ∀ k ∈ ({1,x,y} : Finset G), k ∈ J :=
    by simp [J,middle_x,middle_y]
  have mem : b ∈ column J C a := by
    refine mem_column.mpr ⟨hb,?_⟩
    rw [show b*a⁻¹ = j⁻¹*i by calc
      _ = j⁻¹*(j*b)*a⁻¹ := by group
      _ = _ := by rw [f,← e];group]
    exact J.mul_mem (J.inv_mem (sub _ hj)) (sub _ hi)
  have mem' := column_center J ha
  have diff : a ≠ b := by rintro rfl;exact ne (mul_right_cancel (e.trans f.symm))
  change b ∈ column (middleGroup x y) C a at mem
  change a ∈ column (middleGroup x y) C a at mem'
  rcases d.locate ha with eq|⟨l,hl,eq⟩
  · rw [eq,mem_singleton] at mem mem'
    exact (diff (mem'.trans mem.symm)).elim
  simp only [eq,mem_insert,mem_singleton] at mem mem'
  rcases mem' with rfl|rfl <;> rcases mem with rfl|rfl
  · exact (diff rfl).elim
  · have k := d.hit hi hj (e.trans f.symm)
    exact ⟨by rwa [← e,k,one_mul],.inl k⟩
  · have k := d.hit hj hi (f.trans e.symm)
    exact ⟨by rwa [← f,k,one_mul],.inr k⟩
  exact (diff rfl).elim

#print axioms Twin.reverse
#print axioms Twin.pair
#print axioms Twin.hy
#print axioms Twin.locate
#print axioms Twin.light
#print axioms Twin.hit
#print axioms Twin.same_end

end Kourovka.«20.12»

/-!
## Two forced gaps for parallel pairs
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

theorem Twin.only_gaps (d : Twin x y u v w C)
    (hz : z ∈ ({1,x⁻¹,u,u*x⁻¹} : Finset G)) (ht : t ∈ ({1,x,y} : Finset G)*C)
    (h : UniqueMul {1,x⁻¹,u,u*x⁻¹} ({1,x,y}*C) z t) :
    t ∈ ({1,v} : Finset G) ∧ (z = x⁻¹ ∨ z = u*x⁻¹) := by
  obtain ⟨i,hi,a,ha,j,hj,b,hb,ne,e,f,g,l⟩ := two_columns d.data.bad hz ht h
  obtain ⟨pos,one⟩ := d.same_end hi hj ha hb ne e f
  have miss : ¬ Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} (z*1) := by
    rcases one with rfl|rfl
    · exact g
    exact l
  refine ⟨pos,?_⟩
  simp only [mem_insert,mem_singleton] at hz
  have eq : x⁻¹ ≠ 1 := inv_ne_one.mpr d.data.xne
  rcases hz with rfl|h|nu|h
  · exact (miss ⟨1,by simp,1,by simp,x⁻¹,by simp,x,by simp,eq.symm,rfl,by simp⟩).elim
  · exact .inl h
  · subst z
    have ne' : u ≠ u*x⁻¹ :=
      fun e' => eq (mul_left_cancel (e'.symm.trans (mul_one _).symm))
    exact (miss ⟨u,by simp,1,by simp,u*x⁻¹,by simp,x,by simp,ne',rfl,by simp⟩).elim
  exact .inr h

theorem Twin.guarded (d : Twin x y u v w C) :
    Guarded {1,x⁻¹,u,u*x⁻¹} ({1,x,y}*C) {1,v} (u*x⁻¹) := by
  let A : Finset G := {1,x⁻¹,u,u*x⁻¹}
  let B : Finset G := {1,x,y}
  have only (z : G) (hz : Available A B C z) : z = u*x⁻¹ ∨ z = x⁻¹ := by
    obtain ⟨k,t,ht,s⟩ := hz
    exact (d.only_gaps k ht s).2.symm
  obtain ⟨a,b,ab,ha,hb⟩ := two_available d.data.up d.data.bad d.data.full d.data.size d.data.last
  have single : Available A B C (u*x⁻¹) := by
    change Available A B C a at ha
    change Available A B C b at hb
    have h := only a ha
    have k := only b hb
    grind only
  have m : Multiple A B (x⁻¹*x) :=
    ⟨x⁻¹,by simp [A],x,by simp [B],1,by simp [A],1,by simp [B],
      inv_ne_one.mpr d.data.xne,rfl,by simp⟩
  obtain ⟨t,ht,s,hs,ne,e,f⟩ :=
    two_suffixes d.data.up d.data.bad d.data.size single (by simp) only (by simp) m
  have et := (d.only_gaps single.1 ht e).1
  have es := (d.only_gaps single.1 hs f).1
  intro q hq
  have or : q = t ∨ q = s := by
    simp only [mem_insert,mem_singleton] at et es hq
    grind only
  rcases or with rfl|rfl
  · exact e
  exact f

theorem Twin.hole (d : Twin x y u v w C) (ha : a ∈ ({1,v} : Finset G)) :
    u*x⁻¹*a ∉ fiveGrid x y * C := by
  have ne : u*x⁻¹ ∉ ({1,x⁻¹} : Finset G) := by
    have k := (middleGroup x y).inv_mem (middle_x x y)
    intro h
    have mem : u*x⁻¹ ∈ middleGroup x y := by
      rcases mem_insert.mp h with g|g
      · rw [g];exact (middleGroup x y).one_mem
      rw [mem_singleton.mp g];exact k
    exact d.few.out (by simpa using (middleGroup x y).mul_mem mem (middle_x x y))
  rw [← five_grid,mul_assoc]
  exact d.guarded.miss (by simp) ne ha

#print axioms Twin.only_gaps
#print axioms Twin.guarded
#print axioms Twin.hole

end Kourovka.«20.12»

/-!
## The two possible patterns of destinations
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {Ω : Type*} {α β : Equiv.Perm Ω} {o : Ω} {F R T : Finset Ω}

structure TwinOrbit (α β : Equiv.Perm Ω) (o : Ω) : Prop where
  straight : α o = α.symm o
  diff : α o ≠ β o
  pattern : (o ≠ α o ∧ o ≠ β o ∧ β (α.symm o) = α o ∧ β.symm (α o) = α o) ∨
            (α o = o ∧ β (α.symm o) = β o ∧ β.symm (α o) = β o)

theorem OuterSites.opened (f : OuterSites α β o F) (d : FirstSites α β o R)
    (e : FirstSites α β o T)
    (bad : ∀ P : Finset Ω, o ∈ P → ClosedPair α β P → P ⊆ F → P ⊆ R → P ⊆ T → False) :
    TwinOrbit α β o := by
  have h := f.straight (.inl d)
  have m : α (α o) = o := by rw [h,α.apply_symm_apply]
  have hi : α o ∈ F ∧ α o ∈ R ∧ α o ∈ T := ⟨f.p,d.p,e.p⟩
  have hr : β o ∈ F ∧ β o ∈ R ∧ β o ∈ T := ⟨f.r,d.r,e.r⟩
  have hs : β (α.symm o) ∈ F ∧ β (α.symm o) ∈ R ∧ β (α.symm o) ∈ T :=
    ⟨f.s,d.s,e.s⟩
  have kill (ho : o ∈ F ∧ o ∈ R ∧ o ∈ T) (k : β o = o ∨ β o = α o)
      (l : β (α.symm o) = o ∨ β (α.symm o) = α o) : False := by
    obtain ⟨P,start,pair,u1,u2,u3⟩ :=
      common_pair (a := α) (b := β) ho hi (.inr rfl) (.inl m) k
        (by rwa [← h] at l)
    exact bad P start pair u1 u2 u3
  have ne : α o ≠ β o := by
    intro same
    by_cases g : o = α o
    · have a : α.symm o = o := h.symm.trans g.symm
      exact kill (g.symm ▸ hi) (.inr same.symm) (by simp [a,same])
    have dis := β.injective.ne (show o ≠ α.symm o by rwa [← h])
    have t := d.t
    rw [same,β.symm_apply_apply] at t
    have eq := (at_most_pair d.size d.r d.s dis t).resolve_left
      (fun r => g (r.trans same.symm))
    exact kill (eq.symm ▸ hs) (.inr same.symm) (.inl eq.symm)
  refine ⟨h,ne,?_⟩
  rcases at_most_pair f.size f.p f.r ne f.s with k|k
  · have free : o ≠ α o := fun hy => ne (by rw [← k,← h,← hy])
    have fixed : β (α o) = α o := by rwa [← h] at k
    have n : o ≠ β o := fun t => kill (t.symm ▸ hr) (.inl t.symm) (.inr k)
    exact .inl ⟨free,n,k,by simpa using (congrArg β.symm fixed).symm⟩
  have z := h.trans (β.injective k)
  have away : β.symm (α o) ≠ α o := by
    intro e'
    have l := congrArg β e'
    rw [β.apply_symm_apply] at l
    exact ne (l.trans (congrArg β z))
  exact .inr ⟨z,k,(at_most_pair d.size d.p d.r ne d.t).resolve_left away⟩

theorem Twin.orbit (d : Twin x y u v w C) :
    TwinOrbit (rightPerm x) (rightPerm y) (position (middleGroup x y) u) := by
  have sq := d.hy.square (by decide : 0 < 2)
  have f := d.data.outer_sites d.few (by simp) d.lone
  have r := d.data.first_sites d.few (by simp) (d.pair (a := 1) (by simp)) sq
  have t := d.data.first_sites d.few (by simp) d.second sq
  apply f.opened r t
  intro P start pair pw p1 pv
  apply d.data.no_closed d.light (by simp) d.few.small start pair
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with h|h|h <;> subst z
  · exact p1
  · exact pv
  exact pw

def layerSite (x y u p : G) : Set G := position (middleGroup x y) (u*p)

theorem Twin.shape (d : Twin x y u v w C) :
    let f := layerSite x y u
    f x = f x⁻¹ ∧ f x ≠ f y ∧
    ((f 1 ≠ f x ∧ f 1 ≠ f y ∧ f (x⁻¹*y) = f x ∧ f (x*y⁻¹) = f x ∧ f (x⁻¹*y⁻¹) = f x) ∨
     (f x = f 1 ∧ f (x⁻¹*y) = f y ∧ f (x*y⁻¹) = f y ∧ f (x⁻¹*y⁻¹) = f y ∧ f y⁻¹ = f y)) := by
  obtain ⟨eq,ne,A|B⟩ := d.orbit
  · obtain ⟨s,t,r,l⟩ := A
    have b := (congrArg (rightPerm y).symm eq.symm).trans l
    simp only [right_position,back_position,mul_assoc] at eq ne s t r l b
    simp only [layerSite,mul_one]
    exact ⟨eq,ne,.inl ⟨s,t,r,l,b⟩⟩
  obtain ⟨s,r,l⟩ := B
  have b := (congrArg (rightPerm y).symm eq.symm).trans l
  have c := (congrArg (rightPerm y).symm s.symm).trans l
  simp only [right_position,back_position,mul_assoc] at eq ne s r l b c
  simp only [layerSite,mul_one]
  exact ⟨eq,ne,.inr ⟨s,r,l,b,c⟩⟩

theorem Twin.width (d : Twin x y u v w C) {S : Finset G} (sub : S ⊆ fiveGrid x y)
    {Z : Set G} (eq : ∀ p ∈ S, layerSite x y u p = Z) : #S ≤ 3 := by
  obtain ⟨straight,ne,pattern⟩ := d.shape
  have bound (a b c : G) (h : S ⊆ {a,b,c}) : #S ≤ 3 :=
    (card_le_card h).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1))
  have cells (p : G) (hp : p ∈ S) :
      (p = 1 ∨ p = x ∨ p = x⁻¹ ∨ p = y ∨ p = x⁻¹*y) ∧ layerSite x y u p = Z := by
    exact ⟨by simpa only [fiveGrid,mem_insert,mem_singleton] using sub hp,eq _ hp⟩
  by_cases r : layerSite x y u y = Z
  · apply bound 1 y (x⁻¹*y)
    intro p hp
    have k := cells p hp
    simp only [mem_insert,mem_singleton]
    grind only
  by_cases t : layerSite x y u 1 = Z
  · apply bound 1 x x⁻¹
    intro p hp
    have k := cells p hp
    simp only [mem_insert,mem_singleton]
    grind only
  apply bound x x⁻¹ (x⁻¹*y)
  intro p hp
  have k := cells p hp
  simp only [mem_insert,mem_singleton]
  grind only

#print axioms OuterSites.opened
#print axioms Twin.orbit
#print axioms Twin.shape
#print axioms Twin.width

end Kourovka.«20.12»

/-!
## Four mandatory contacts cannot enter the singleton
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

theorem base_grid (x y : G) : ∀ z ∈ fiveGrid x y, z ∈ middleGroup x y := by
  rw [← five_grid]
  exact five_grid_mem (middle_x x y) (middle_y x y)

theorem pair_cells (x y : G) :
    pairGrid x y = {1,x,x⁻¹,y,x⁻¹*y,y⁻¹,x*y⁻¹,x⁻¹*y⁻¹} := by
  ext a
  rw [pairGrid,grid_last]
  simp [fiveGrid,axisThree,band]
  tauto

theorem in_base_column (k : p ∈ fiveGrid x y * C)
    (pos : position (middleGroup x y) p = position (middleGroup x y) a) :
    p ∈ fiveGrid x y * column (middleGroup x y) C a := by
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_mul.mp k
  have h := position_eq.mp pos
  refine mul_mem_mul hs (mem_column.mpr ⟨ht,?_⟩)
  simpa [← mul_assoc] using
    (middleGroup x y).mul_mem ((middleGroup x y).inv_mem (base_grid x y _ hs)) h

omit [DecidableEq G] in
theorem site_at (x y u p a b : G) :
    layerSite x y u p = position (middleGroup x y) (b*a⁻¹) ↔
    position (middleGroup x y) (u*p*a) = position (middleGroup x y) b := by
  simp only [layerSite,position_eq,mul_inv_rev,inv_inv,mul_assoc]

theorem Twin.lands (d : Twin x y u v w C)
    (s : SingleAt {1,x⁻¹} {1,x,y} (column (middleGroup x y) C a) (p*a)) :
    u*p*a ∈ fiveGrid x y * C := by
  have h := (s.in_column (five_grid_mem (middle_x _ _) (middle_y _ _))).2
  rw [← five_grid,mul_assoc u]
  exact (h.neighbors d.data.split).2

theorem Twin.at_most_three (d : Twin x y u v w C) {S : Finset G}
    (sub : ∀ p ∈ S, p ∈ middleGroup x y)
    (land : ∀ p ∈ S, u*p*a ∈ fiveGrid x y * C)
    (same : ∀ p ∈ S, layerSite x y u p = position (middleGroup x y) (w*a⁻¹)) : #S ≤ 3 := by
  let f : G → G := fun p => u*p*a*w⁻¹
  have inj : Function.Injective f := by
    intro p q h
    exact mul_left_cancel (mul_right_cancel (mul_right_cancel h))
  rw [← card_image_of_injective S inj]
  apply d.reverse.width (Z := position (middleGroup x y) (a*w⁻¹))
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have hit := in_base_column (land p hp) ((site_at _ _ _ _ _ _).mp (same p hp))
    rw [d.lone] at hit
    obtain ⟨b,hb,t,ht,e⟩ := mem_mul.mp hit
    rw [mem_singleton.mp ht] at e
    unfold f
    rwa [← e,mul_inv_cancel_right]
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  unfold layerSite f
  rw [show u⁻¹*(u*p*a*w⁻¹) = p*(a*w⁻¹) by group,position_eq,mul_inv_cancel_right]
  exact sub p hp

theorem Twin.no_four (d : Twin x y u v w C) (ha : a ∈ ({1,v} : Finset G)) (j : G)
    (all : ∀ p ∈ pairGrid x y, p ∉ ({1,x⁻¹,y⁻¹,j} : Finset G) →
      layerSite x y u p = position (middleGroup x y) (w*a⁻¹)) : False := by
  let D : Finset G := {1,x⁻¹,y⁻¹,j}
  have size : #D ≤ 4 := (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)) 1)
  have b := d.data.pair_count d.hy
  have c := le_card_sdiff D (pairGrid x y)
  have n : #(pairGrid x y \ D) ≤ 3 := by
    apply d.at_most_three (a := a) _ _ (fun p hp => all p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
    · intro p hp
      have h := (mem_sdiff.mp hp).1
      rw [← grid_pair_eq] at h
      obtain ⟨z,hz,t,ht,rfl⟩ := mem_mul.mp h
      exact (middleGroup x y).mul_mem (base_grid x y _ hz)
        (by simpa using (show ∀ t ∈ ({1,y⁻¹} : Finset G), t ∈ middleGroup x y by
          simp [(middleGroup x y).inv_mem (middle_y x y)]) _ ht)
    intro p hp
    obtain ⟨m,k⟩ := mem_sdiff.mp hp
    apply d.lands
    rw [d.pair ha]
    apply single_pair_shift
    apply d.data.pair_single d.hy (five_grid x y) d.data.only
    · rwa [five_grid,grid_pair_eq]
    intro h
    apply k
    simp only [mem_insert,mem_singleton] at h ⊢
    tauto
  omega

#print axioms base_grid
#print axioms pair_cells
#print axioms in_base_column
#print axioms site_at
#print axioms Twin.lands
#print axioms Twin.at_most_three
#print axioms Twin.no_four

end Kourovka.«20.12»

/-!
## At most two labels can reach a given singleton
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

theorem Twin.to_single (d : Twin x y u v w C) (ha : a ∈ ({1,v} : Finset G)) :
    let k := position (middleGroup x y) (w*a⁻¹)
    k = layerSite x y u x ∨ k = layerSite x y u y := by
  let J := middleGroup x y
  have aw : a ≠ w := by
    intro e
    have h : y⁻¹*a ∈ column J C a := by rw [d.pair ha]; simp
    rw [e,d.lone,mem_singleton] at h
    exact inv_ne_one.mpr d.data.straight.yne (mul_right_cancel (h.trans (one_mul w).symm))
  have mem : a ∈ ({1,v,w} : Finset G) := by
    simp only [mem_insert,mem_singleton] at ha ⊢
    tauto
  have k := d.data.first_sites d.few mem (d.pair ha) (d.hy.square (by decide : 0 < 2))
  have l := k.p
  have r := k.r
  rw [right_position] at l r
  exact at_most_pair k.size l r d.shape.2.1
    (mem_destinations.mpr ⟨w,by simp,aw.symm,by simp⟩)

def SendsTo (x y u a w p : G) (C : Finset G) : Prop :=
  p ∈ pairGrid x y ∧ u*p*a ∈ fiveGrid x y * C ∧
    layerSite x y u p = position (middleGroup x y) (w*a⁻¹)

theorem Twin.limit (d : Twin x y u v w C) :
    ∃ i j : G, ∀ a ∈ ({1,v} : Finset G), ∀ p, SendsTo x y u a w p C → p = i ∨ p = j := by
  let f := layerSite x y u
  have area (p : G) (hp : p ∈ pairGrid x y) :
      p = 1 ∨ p = x ∨ p = x⁻¹ ∨ p = y ∨ p = x⁻¹*y ∨ p = y⁻¹ ∨ p = x*y⁻¹ ∨ p = x⁻¹*y⁻¹ := by
    simpa only [pair_cells,mem_insert,mem_singleton] using hp
  obtain ⟨s,ne,pattern⟩ := d.shape
  rcases pattern with A|B
  · refine ⟨y,y⁻¹,?_⟩
    intro a ha
    let k := position (middleGroup x y) (w*a⁻¹)
    have light : k = f x ∨ k = f y := d.to_single ha
    have skip : f x ≠ k := by
      intro e
      apply d.no_four ha y
      intro p hp hn
      have t := area p hp
      simp only [mem_insert,mem_singleton] at hn
      change f p = k
      change f 1 ≠ f x ∧ f 1 ≠ f y ∧ f (x⁻¹*y) = f x ∧ f (x*y⁻¹) = f x ∧
        f (x⁻¹*y⁻¹) = f x at A
      grind only
    rintro p ⟨hp,_,h⟩
    have t := area p hp
    unfold f k at *
    grind only
  refine ⟨1,x,?_⟩
  intro a ha
  let k := position (middleGroup x y) (w*a⁻¹)
  have skip : f y ≠ k := by
    intro e
    apply d.no_four ha x
    intro p hp hn
    have t := area p hp
    simp only [mem_insert,mem_singleton] at hn
    unfold f k at *
    grind only
  rintro p ⟨hp,present,h⟩
  have t := area p hp
  have no : p ≠ x⁻¹ := fun e => d.hole ha (e ▸ present)
  unfold f k at *
  grind only

theorem Twin.receive (d : Twin x y u v w C) (hp : p ∈ fourOuter x y)
    (ha : a ∈ ({1,v} : Finset G))
    (same : layerSite x y u p = position (middleGroup x y) (a*w⁻¹)) :
    SendsTo x y u⁻¹ a w (u*p*w*a⁻¹) C := by
  have hit : u*p*w ∈ fiveGrid x y * C := by
    apply d.lands
    rw [d.lone]
    exact d.data.single_cell w (four_sub _ _ hp) (d.data.outer_ne hp)
  have pos := (site_at _ _ _ _ _ _).mp same
  have eq : u⁻¹*(u*p*w*a⁻¹)*a = p*w := by group
  refine ⟨?_,?_,(site_at _ _ _ _ _ _).mpr ?_⟩
  · have columnHit := in_base_column hit pos
    rw [d.pair ha] at columnHit
    obtain ⟨b,hb,c,hc,e⟩ := mem_mul.mp columnHit
    rw [← grid_pair_eq,← e,mul_assoc]
    apply mul_mem_mul hb
    simp only [mem_insert,mem_singleton] at hc ⊢
    rcases hc with rfl|rfl
    · exact .inl (by group)
    exact .inr (by group)
  · rw [eq]
    exact mul_mem_mul (four_sub _ _ hp) (column_subset (by rw [d.lone];simp))
  rw [eq,position_eq,mul_inv_cancel_right]
  exact base_grid x y _ (four_sub _ _ hp)

theorem Twin.labels (d : Twin x y u v w C) :
    ∃ i j : G, ∀ p ∈ fourOuter x y,
      ∃ a ∈ ({1,v} : Finset G), ∀ q ∈ fourOuter x y,
        layerSite x y u q = layerSite x y u p → u*q*w*a⁻¹ = i ∨ u*q*w*a⁻¹ = j := by
  obtain ⟨i,j,h⟩ := d.reverse.limit
  refine ⟨i,j,?_⟩
  intro p hp
  have pos : layerSite x y u p ∈ destinations (middleGroup x y) {1,v,w} w := by
    apply d.data.arrive d.few.out d.few.cover
    rw [d.lone]
    exact d.data.single_cell w (four_sub _ _ hp) (d.data.outer_ne hp)
  obtain ⟨a,ha,ne,k⟩ := mem_destinations.mp pos
  have g : a ∈ ({1,v} : Finset G) := by
    simp only [mem_insert,mem_singleton] at ha ⊢
    tauto
  have s := (site_at x y u p w a).mpr (position_eq.mpr k)
  exact ⟨a,g,fun q hq e => h a g _ (d.receive hq g (e.trans s))⟩

#print axioms Twin.to_single
#print axioms Twin.limit
#print axioms Twin.receive
#print axioms Twin.labels

end Kourovka.«20.12»

/-!
## The outside-subgroup branch of case 71
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

omit [DecidableEq G] in
theorem two_label_ratio (ne : p ≠ q)
    (hp : u*p*w*a⁻¹ = i ∨ u*p*w*a⁻¹ = j)
    (hq : u*q*w*a⁻¹ = i ∨ u*q*w*a⁻¹ = j) :
    u*(p*q⁻¹)*u⁻¹ = i*j⁻¹ ∨ u*(p*q⁻¹)*u⁻¹ = j*i⁻¹ := by
  have diff : u*p*w*a⁻¹ ≠ u*q*w*a⁻¹ :=
    fun h => ne (mul_left_cancel (mul_right_cancel (mul_right_cancel h)))
  rw [show u*(p*q⁻¹)*u⁻¹ = u*p*w*a⁻¹*(u*q*w*a⁻¹)⁻¹ by group]
  rcases hp with h|h <;> rcases hq with k|k
  · exact (diff (h.trans k.symm)).elim
  · exact .inl (by rw [h,k])
  · exact .inr (by rw [h,k])
  exact (diff (h.trans k.symm)).elim

omit [DecidableEq G] in
theorem different_ratio (h2 : HasUniqueNProd 2 G) (hx : x ≠ 1)
    (a : u*x^2*u⁻¹ = i*j⁻¹ ∨ u*x^2*u⁻¹ = j*i⁻¹)
    (b : u*x*u⁻¹ = i*j⁻¹ ∨ u*x*u⁻¹ = j*i⁻¹) : False := by
  classical
  have non : u*x^2*u⁻¹ ≠ u*x*u⁻¹ := by
    intro g
    have eq : x^2 = x := mul_left_cancel (mul_right_cancel g)
    rw [pow_two] at eq
    exact hx (mul_left_cancel (eq.trans (mul_one x).symm))
  have inv : u*x^2*u⁻¹ ≠ (u*x*u⁻¹)⁻¹ := by
    intro g
    rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc] at g
    have eq : x^2 = x⁻¹ := mul_left_cancel (mul_right_cancel g)
    exact positive_power_ne h2 hx (by decide : 0 < 3) (by rw [pow_succ,eq,inv_mul_cancel])
  rcases a with h|h <;> rcases b with k|k
  · exact non (h.trans k.symm)
  · exact inv (by rw [h,k,mul_inv_rev,inv_inv])
  · exact inv (by rw [h,k,mul_inv_rev,inv_inv])
  exact non (h.trans k.symm)

theorem Twin.impossible (d : Twin x y u v w C) : False := by
  have hx := d.data.xne
  have diff := (up_inv_ne d.data.up hx).symm
  have xn : x ≠ x⁻¹*y := by
    intro e
    apply d.data.off_axis
    rw [show y = x*x by nth_rw 2 [e];group]
    exact (Subgroup.zpowers x).mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  have xn' : x⁻¹ ≠ x⁻¹*y :=
    fun e => d.data.straight.yne (mul_left_cancel (e.symm.trans (mul_one _).symm))
  have yn : y ≠ x⁻¹*y :=
    fun e => inv_ne_one.mpr hx (mul_right_cancel (e.symm.trans (one_mul _).symm))
  obtain ⟨i,j,h⟩ := d.labels
  obtain ⟨a,ha,l⟩ := h x (by simp [fourOuter])
  have lx := l x (by simp [fourOuter]) rfl
  have li := l x⁻¹ (by simp [fourOuter]) d.shape.1.symm
  have fst := two_label_ratio diff lx li
  rw [inv_inv,← pow_two] at fst
  rcases d.shape.2.2 with A|B
  · have lt := l (x⁻¹*y) (by simp [fourOuter]) A.2.2.1
    have inj : Function.Injective (fun z : G => u*z*w*a⁻¹) :=
      fun _ _ g => mul_left_cancel (mul_right_cancel (mul_right_cancel g))
    have a₁ : u*x*w*a⁻¹ ≠ u*x⁻¹*w*a⁻¹ := inj.ne diff
    have a₂ : u*x*w*a⁻¹ ≠ u*(x⁻¹*y)*w*a⁻¹ := inj.ne xn
    have a₃ : u*x⁻¹*w*a⁻¹ ≠ u*(x⁻¹*y)*w*a⁻¹ := inj.ne xn'
    grind only
  obtain ⟨b,hb,r⟩ := h y (by simp [fourOuter])
  have snd := two_label_ratio yn (r y (by simp [fourOuter]) rfl)
    (r (x⁻¹*y) (by simp [fourOuter]) B.2.1)
  rw [show y*(x⁻¹*y)⁻¹ = x by group] at snd
  exact different_ratio d.data.up hx fst snd

theorem TwoLayers.inside71 (d : TwoLayers x y u C) (size : #C = 5)
    (eq : C = {1,y⁻¹,v,y⁻¹*v,w}) : u ∈ middleGroup x y := by
  by_contra out
  have p : Paired x y 1 {1,y⁻¹} := .inl (by rw [mul_one])
  have q : Paired x y v {v,y⁻¹*v} := .inl rfl
  have shape : C = {1,y⁻¹} ∪ ({v,y⁻¹*v} ∪ {w}) := by
    rw [eq]
    ext c
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  obtain ⟨k,lone,first,second⟩ := d.outside_columns out size shape p q
  exact (show Twin x y u v w C from ⟨d,k,lone,first,second⟩).impossible

theorem inside_71 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y x 1 1 u v w) :
    u ∈ middleGroup x y := by
  unfold MarkedWords at g
  simp only [mul_one] at g
  exact (show TwoLayers x y u {1,y⁻¹,v,y⁻¹*v,w} from
    ⟨h2,g.bad,g.middle,by simp⟩).inside71 g.cols rfl

theorem no_outside_71 (h2 : HasUniqueNProd 2 G) (out : u ∉ middleGroup x y) :
    ¬ MarkedWords x y x 1 1 u v w := fun g => out (inside_71 h2 g)

#print axioms two_label_ratio
#print axioms different_ratio
#print axioms Twin.impossible
#print axioms TwoLayers.inside71
#print axioms inside_71
#print axioms no_outside_71

end Kourovka.«20.12»

/-!
## The last factor lies in the middle subgroup
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {A B : Finset G} {J : Subgroup G} {r s : G}

/-- Right cosets of an arbitrary subgroup containing both first factors
inherit badness. At most seven last entries force a single occupied coset. -/
theorem small_last_coset (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C ≤ 7)
    (ha : ∀ g ∈ A, g ∈ J) (hb : ∀ g ∈ B, g ∈ J) : SameColumn J C := by
  have four (z : G) (hz : z ∈ C) : 4 ≤ #(column J C z) :=
    (full_grid h2 (bad_column bad J ha hb z) (card_pos.mp (by omega))
      (card_pos.mp (by omega)) ⟨_,column_center J hz⟩ ca.le cb.le).2.2
  intro c hc e he
  by_contra out
  have no : c ∈ C \ column J C e :=
    mem_sdiff.mpr ⟨hc,fun v => out (mem_column.mp v).2⟩
  have lo := four c hc
  rw [← column_disjoint no] at lo
  have n := le_trans lo (card_le_card column_subset)
  rw [card_sdiff_of_subset column_subset] at n
  have m := four e he
  omega

theorem MarkedWords.xne (g : MarkedWords x y z r s u v w) : x ≠ 1 := by
  intro k
  have size := g.middle
  rw [k] at size
  have h : #({1,1,y} : Finset G) ≤ 2 := by
    rw [insert_idem]
    exact (card_insert_le _ _).trans (by simp)
  omega

structure InternalGrid (x y u v w : G) : Prop where
  row : u ∈ middleGroup x y
  second : v ∈ middleGroup x y
  last : w ∈ middleGroup x y
  expands : ¬ LeftFoelner (middleGroup x y)
  beyond : Beyond x y

theorem MarkedWords.internal (g : MarkedWords x y z r s u v w) (h2 : HasUniqueNProd 2 G)
    (hz : z ∈ middleGroup x y) (hu : u ∈ middleGroup x y) :
    InternalGrid x y u v w := by
  let J := middleGroup x y
  let A : Finset G := {1,x⁻¹,u,u*z⁻¹}
  let B : Finset G := {1,x,y}
  let C : Finset G := {1,y⁻¹*r,v,y⁻¹*s*v,w}
  have hx := middle_x x y
  have hy := middle_y x y
  have ra : ∀ a ∈ A, a ∈ J := by
    simp [A,J,hu,J.inv_mem hx,J.mul_mem hu (J.inv_mem hz)]
  have rb : ∀ b ∈ B, b ∈ J := by simp [B,J,hx,hy]
  have same : SameColumn J C :=
    small_last_coset h2 g.bad g.rows g.middle (g.cols.le.trans (by decide)) ra rb
  have all (c : G) (hc : c ∈ C) : c ∈ J := by simpa using same c hc 1 (by simp [C])
  have a : Uses A B 1 1 := ⟨by simp [B],1,by simp [A],by simp⟩
  have b : Uses A B 1 x := ⟨by simp [B],x⁻¹,by simp [A],by simp⟩
  refine ⟨hu,all v (by simp [C]),all w (by simp [C]),?_,?_⟩
  · apply g.left.power_nonamenable h2 g.bad g.rows g.middle (by simp) a b g.xne.symm
      (by decide : 0 < 1) ra rb
    intro t ht
    simpa using J.mul_mem (J.mul_mem ht hx) (J.inv_mem ht)
  intro e
  have sub : J ≤ powerGroup x := middle_le (powerGroup_self x) e
  apply g.left.forbids_cover (J := J) (V := {1}) h2 g.bad g.rows g.middle (by simp) _ g.xne
    (identity_amenable G) ra rb hx (fun _ h => sub h)
  · intro t ht
    exact ⟨1,by simp,by simpa using ht⟩
  simpa using a.interior b

theorem normal_internal_435 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    ∃ x y u v w : G, InternalGrid x y u v w ∧
      (MarkedWords x y x 1 1 u v w ∨ MarkedWords x y x 1 x u v w ∨
        MarkedWords x y y x x u v w) := by
  obtain ⟨x,y,u,v,w,h|h|h⟩ := normal_forms_435 h2 bad ca cb cc
  · exact ⟨x,y,u,v,w,h.internal h2 (middle_x _ _) (inside_71 h2 h),.inl h⟩
  · exact ⟨x,y,u,v,w,h.internal h2 (middle_x _ _) (inside_72 h2 h),.inr (.inl h)⟩
  exact ⟨x,y,u,v,w,h.internal h2 (middle_y _ _) (inside_85 h2 h),.inr (.inr h)⟩

theorem reduce_internal_435 (h2 : HasUniqueNProd 2 G)
    (case71 : ∀ x y u v w : G, InternalGrid x y u v w → ¬ MarkedWords x y x 1 1 u v w)
    (case72 : ∀ x y u v w : G, InternalGrid x y u v w → ¬ MarkedWords x y x 1 x u v w)
    (case85 : ∀ x y u v w : G, InternalGrid x y u v w → ¬ MarkedWords x y y x x u v w)
    (V : Fin 3 → Finset G) (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g := by
  apply reduce_435 h2 _ _ _ V cb ends
  · exact fun x y u v w g => case71 x y u v w (g.internal h2 (middle_x _ _) (inside_71 h2 g)) g
  · exact fun x y u v w g => case72 x y u v w (g.internal h2 (middle_x _ _) (inside_72 h2 g)) g
  exact fun x y u v w g => case85 x y u v w (g.internal h2 (middle_y _ _) (inside_85 h2 g)) g

theorem two_generator_435 (h2 : HasUniqueNProd 2 G)
    (localAmen : ∀ x y : G, LeftFoelner (middleGroup x y))
    (V : Fin 3 → Finset G) (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g :=
  reduce_internal_435 h2 (fun x y _ _ _ g _ => g.expands (localAmen x y))
    (fun x y _ _ _ g _ => g.expands (localAmen x y))
    (fun x y _ _ _ g _ => g.expands (localAmen x y)) V cb ends

#print axioms small_last_coset
#print axioms MarkedWords.xne
#print axioms MarkedWords.internal
#print axioms normal_internal_435
#print axioms reduce_internal_435
#print axioms two_generator_435

end Kourovka.«20.12»
