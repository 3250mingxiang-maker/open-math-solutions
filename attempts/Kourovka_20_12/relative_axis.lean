/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import separated_blocks
public import orbit_charges
public import action_cycles

@[expose] public section

/-!
## The small fibres when seven elements occupy four positions
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {c : G}

open scoped Classical in
omit [DecidableEq G] in
theorem position_fiber (J : Subgroup G) (C : Finset G) (c : G) :
    (C.filter (fun a => position J a = position J c)) = column J C c := by
  ext a
  rw [mem_filter,mem_column,position_eq]

omit [DecidableEq G] in
theorem missing_entry (size : #C = 7) (sz : #(sites J C) = 4)
    (small : ∀ c ∈ C, #(column J C c) ≤ 2) :
    ∃ w ∈ C, ∀ c ∈ C, position J c ≠ position J w → #(column J C c) = 2 := by
  classical
  let S := sites J C
  let N := fun Z : Set G => #(C.filter fun a => position J a = Z)
  have sum : ∑ Z ∈ S, N Z = 7 :=
    (card_eq_sum_card_fiberwise (s := C) (t := S) (f := position J) (fun _ h => at_site _ h)).symm.trans size
  obtain ⟨Z,hZ,le⟩ := exists_card_fiber_lt_of_card_lt_mul (f := position J)
    (show #C < #S * 2 by rw [size,show #S = 4 from sz];decide)
  obtain ⟨w,hw,rfl⟩ := mem_sites.mp hZ
  have low : 0 < N (position J w) :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  change N (position J w) < 2 at le
  have cut := sum_erase_add S N hZ
  have mx : ∀ z ∈ S.erase (position J w), N z ≤ 2 := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_sites.mp (mem_erase.mp hz).2
    simpa only [N,position_fiber] using small c hc
  have eq : ∑ z ∈ S.erase (position J w), N z = ∑ _z ∈ S.erase (position J w), 2 := by
    rw [sum_const,smul_eq_mul,card_erase_of_mem hZ,show #S = 4 from sz]
    omega
  refine ⟨w,hw,?_⟩
  intro c hc ne
  exact (congrArg Finset.card (position_fiber J C c).symm).trans
    ((sum_eq_sum_iff_of_le mx).mp eq _ (mem_erase.mpr ⟨ne,at_site _ hc⟩))

omit [DecidableEq G] in
theorem full_pair (size : #C = 7) (sz : #(sites J C) = 4)
    (small : ∀ c ∈ C, #(column J C c) ≤ 2) : ∃ c ∈ C, #(column J C c) = 2 := by
  classical
  obtain ⟨Z,hz,lt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := C) (t := sites J C)
    (f := position J) (fun _ h => at_site _ h) (n := 1) (by omega)
  obtain ⟨c,hc,rfl⟩ := mem_sites.mp hz
  rw [position_fiber] at lt
  exact ⟨c,hc,(small _ hc).antisymm lt⟩

theorem AnchorColumn.pair_of_two (h : AnchorColumn x y P) (sz : #P = 2) :
    ∃ a, Paired x y a P := by
  obtain ⟨a,e|e⟩ := h
  · rw [e,card_singleton] at sz
    contradiction
  exact ⟨a,e⟩

theorem AnchorColumn.shrink (h : AnchorColumn x y (column J C c)) {K : Subgroup G}
    (sub : K ≤ J) (hx : x ∈ K) (hy : y ∈ K) (hc : c ∈ C) :
    AnchorColumn x y (column K C c) := by
  have same : SameColumn K (column J C c) := by
    obtain ⟨a,e|p⟩ := h
    · rw [e];exact SameColumn.single _ _
    have l : Paired x y a (column J C c) := p
    exact fun _ h _ k => middle_le hx hy (l.same _ h _ k)
  have eq : column K C c = column J C c := by
    ext a
    exact ⟨fun ha => mem_column.mpr ⟨(mem_column.mp ha).1,sub (mem_column.mp ha).2⟩,
      fun ha => mem_column.mpr ⟨(mem_column.mp ha).1,same _ ha _ (column_center _ hc)⟩⟩
  rwa [eq]

#print axioms position_fiber
#print axioms missing_entry
#print axioms full_pair
#print axioms AnchorColumn.pair_of_two
#print axioms AnchorColumn.shrink

end Kourovka.«20.12»

/-!
## Counting demands for a colour of occupied right cosets
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G}
variable {α : Type*} [DecidableEq α] {f : Set G → α} {z' : α} {c : G}

omit [DecidableEq G] in
def colourPart (J : Subgroup G) (C : Finset G) (f : Set G → α) (k : α) : Finset G :=
  C.filter (fun p => f (position J p) = k)

omit [DecidableEq G] in
theorem same_colour_column (hc : c ∈ colourPart J C f z') :
    column J (colourPart J C f z') c = column J C c := by
  ext p
  simp only [mem_column,colourPart,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,by rw [position_eq.mpr h.2];exact (mem_filter.mp hc).2⟩,h.2⟩⟩

theorem left_colour (sub : ∀ a ∈ A, a ∈ J) (hp : p ∈ A*colourPart J C f z') :
    f (position J p) = z' := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
  rw [stable_site (sub _ ha)]
  exact (mem_filter.mp hb).2

theorem extend_colour (sub : ∀ a ∈ L*B, a ∈ J)
    (hp : SingleAt L B (colourPart J C f z') p) : SingleAt L B C p := by
  refine hp.extend (filter_subset _ _) ?_
  intro a ha c hc e
  have k := left_colour sub hp.mem
  rw [← e,stable_site (sub _ ha)] at k
  exact mem_filter.mpr ⟨hc,k⟩

theorem colour_demand (sub : ∀ a ∈ L*B, a ∈ J)
    (near : ∀ p ∈ L*B*C, u*p ∈ L*B*C ∨ u⁻¹*p ∈ L*B*C)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (off : ∀ p ∈ L*B*C, f (position J (u*p)) ≠ f (position J p))
    (eq : P = colourPart J C f z') (stat : ColumnStats J L B P u) :
    4*#P + 5*#(sites J P) ≤ #(returns u (L*B*C)) := by
  have inc : L*B*P ⊆ L*B*C := mul_subset_mul_left (eq ▸ filter_subset _ _)
  have ind : ∀ p ∈ L*B*P, u*p ∉ L*B*P := by
    intro p hp k
    apply off _ (inc hp)
    rw [eq] at hp k
    exact (left_colour sub k).trans (left_colour sub hp).symm
  have step (p : G) (hp : p ∈ singles L B P) : u⁻¹*p ∈ L*B*C ∧ u*p ∈ L*B*C := by
    rw [eq] at hp
    exact (extend_colour sub (mem_singles.mp hp)).neighbors bad
  have d := edge_demand near inc ind singles_sub step
  have a := stat.lower
  rw [stat.count] at d
  omega

theorem no_two_colours (sub : ∀ a ∈ L*B, a ∈ J)
    (near : FiveRuns u (L*B*C)) (count : #(L*B*C) = 29) (size : #C = 7)
    (bad : ¬ Triple (({1,u} : Finset G)*L) B C)
    (all : ∀ c ∈ C, ColumnStats J L B (column J C c) u)
    (f : Set G → Fin 2) (off : ∀ p ∈ L*B*C, f (position J (u*p)) ≠ f (position J p)) :
    False := by
  obtain ⟨z,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := C)
    (t := univ) (f := fun p => f (position J p)) (fun _ _ => mem_univ _) (n := 3)
    (by simp [size])
  let P := colourPart J C f z
  change 3 < #P at big
  have stat : ColumnStats J L B P u := ColumnStats.each sub (card_pos.mp (by omega)) (by
    intro c hc
    rw [same_colour_column hc]
    exact all c (mem_filter.mp hc).1)
  have dem := colour_demand sub near.near bad off (z' := z) (P := P) rfl stat
  have k := stat.size
  have e := near.exits
  have le := returns_le u (L*B*C)
  omega

#print axioms same_colour_column
#print axioms left_colour
#print axioms extend_colour
#print axioms colour_demand
#print axioms no_two_colours

end Kourovka.«20.12»

/-!
## From the return count to a four-site orbit
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G} {c : G}

/-- Seven columns, their local counts, and four distinct successive cosets. -/
structure SevenColumns (J : Subgroup G) (L B C : Finset G) (u : G) : Prop where
  up : HasUniqueNProd 2 G
  bad : ¬ Triple (({1,u} : Finset G)*L) B C
  size : #C = 7
  occupied : #(sites J C) = 4
  sub : ∀ a ∈ L*B, a ∈ J
  per : CosetPeriod J u 4
  local_stats : ∀ c ∈ C, ColumnStats J L B (column J C c) u

theorem SevenColumns.total (h : SevenColumns J L B C u) :
    #(L*B*C) = 29 ∧ FiveRuns u (L*B*C) := by
  have ne : C.Nonempty := card_pos.mp (h.size.symm ▸ (by decide : 0 < 7))
  have s := ColumnStats.each h.sub ne h.local_stats
  have count := s.count
  have low := s.lower
  have cap := s.cap 4 (by decide) h.per.last
  rw [h.size,h.occupied] at count low cap
  exact ⟨count,five_runs singles_sub (fun _ k => (mem_singles.mp k).neighbors h.bad)
    count low (by omega)⟩

theorem SevenColumns.small (h : SevenColumns J L B C u) (c : G) (hc : c ∈ C) :
    #(column J C c) ≤ 2 := by
  have b := (h.local_stats c hc).size
  rw [(SameColumn.column _ _ _).site_count ⟨_,column_center _ hc⟩] at b
  exact b

theorem SevenColumns.pair (h : SevenColumns J L B C u) (hc : c ∈ C)
    (size : #(column J C c) = 2) :
    #(returns (u^4) (L*B*column J C c)) = 3 ∧
    ∀ p ∈ L*B*C, position J c ∈ cycleSites J u 4 p := by
  have s := h.local_stats c hc
  have eq := (SameColumn.column J C c).site_count ⟨_,column_center J hc⟩
  have count := s.count
  have le := s.cap 4 (by decide) h.per.last
  rw [size,eq] at count le
  have un : u ≠ 1 := fun e => h.per.no 1 (by decide) (by decide) (by simp [e])
  have same (p : G) (hp : p ∈ L*B*column J C c) : position J p = position J c := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
    exact (stable_site (h.sub _ ha) _).trans (position_eq.mpr (mem_column.mp hb).2)
  refine h.per.visits h.total.2 (mul_subset_mul_left column_subset) same ?_ count
    (by omega) h.up un
  intro p hp k
  have pe := (stable_site h.per.last p).trans (same _ hp)
  obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp k
  rw [← e,stable_site (h.sub _ ha)] at pe
  exact mem_mul.mpr ⟨a,ha,b,mem_column.mpr ⟨hb,position_eq.mp pe⟩,e⟩

theorem SevenColumns.full_cycle (h : SevenColumns J L B C u) :
    ∃ w ∈ C, ∀ a ∈ L*B, cycleSites J u 4 (a*w) = sites J C := by
  obtain ⟨w,hw,other⟩ := missing_entry h.size h.occupied h.small
  refine ⟨w,hw,?_⟩
  intro a ha
  symm
  apply eq_of_subset_of_card_le _ (by rw [h.per.cycle_size,h.occupied])
  intro Z hz
  obtain ⟨c,hc,rfl⟩ := mem_sites.mp hz
  by_cases e : position J c = position J w
  · rw [e,← stable_site (h.sub _ ha) w]
    exact h.per.cycle_zero _
  exact (h.pair hc (other _ hc e)).2 _ (mul_mem_mul ha hw)

#print axioms SevenColumns.total
#print axioms SevenColumns.small
#print axioms SevenColumns.pair
#print axioms SevenColumns.full_cycle

end Kourovka.«20.12»

/-!
## Excluding the last seven-column arrangement
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G}

theorem SevenColumns.no_generation (h : SevenColumns J L B C u)
    (one : 1 ∈ L*B) (hx : x ∈ L*B) (gen : J ≤ middleGroup x (u^4)) : False := by
  obtain ⟨w,_,act⟩ := h.full_cycle
  have base : cycleSites J u 4 w = sites J C := by simpa only [one_mul] using act 1 one
  obtain ⟨f,d⟩ := four_action ((act x hx).trans base.symm).subset
  obtain ⟨b,off⟩ := d.colour h.per (h.sub x hx) gen w
  apply no_two_colours h.sub h.total.2 h.total.1 h.size h.bad h.local_stats b
  intro p hp
  apply off
  rw [base]
  exact sites_product h.sub (Subset.refl _) (at_site J hp)

theorem TwoLayers.seven_heavy (d : TwoLayers x y u C) (hy : Beyond x y)
    (hx : x ∈ J) (hj : y ∈ J) (small : #C ≤ 7) :
    ∃ c ∈ C, ¬ AnchorColumn x y (column J C c) := by
  by_contra! only
  let K := middleGroup x y
  have x0 := middle_x x y
  have y0 := middle_y x y
  have all (c : G) (hc : c ∈ C) : AnchorColumn x y (column K C c) :=
    (only c hc).shrink (middle_le hx hj) x0 y0 hc
  obtain ⟨size,occ⟩ := d.seven_anchors hy x0 y0 all small
  have per : CosetPeriod K u 4 :=
    ⟨by decide,(d.seven_period hy x0 y0 all small).1,fun k pos lt =>
      d.no_short_return x0 y0 hy all k pos (by omega)⟩
  have h : SevenColumns K {1,x⁻¹} {1,x,y} C u :=
    ⟨d.up,d.split,size,occ,five_grid_mem x0 y0,per,
      fun _ hc => d.column_stats hy x0 y0 (all _ hc)⟩
  obtain ⟨c,hc,two⟩ := full_pair size occ h.small
  obtain ⟨a,p⟩ := (all _ hc).pair_of_two two
  have big := (h.pair hc two).1
  rw [five_grid] at big
  have one : (1 : G) ∈ ({1,x⁻¹} : Finset G)*{1,x,y} := by rw [five_grid];simp [fiveGrid]
  have first : x ∈ ({1,x⁻¹} : Finset G)*{1,x,y} := by rw [five_grid];simp [fiveGrid]
  exact h.no_generation one first (middle_le (middle_x _ _)
    (d.pair_generate hy (by decide : 0 < 4) p (middle_x _ _) (middle_y _ _) big.ge))

#print axioms SevenColumns.no_generation
#print axioms TwoLayers.seven_heavy

end Kourovka.«20.12»

/-!
## Recognizing the two disjoint doubles from their rows
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {o : G}

theorem Marking.one_of_two (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (l : Multiple A B i) (k : Multiple A B j)
    (sep : Disjoint (rowSet A B i) (rowSet A B j)) : p = i ∨ p = j := by
  obtain ⟨z,_,f⟩ := d.pivot h2 bad ca cb hc
  by_contra! out
  exact disjoint_left.mp sep (f i l out.1.symm) (f j k out.2.symm)

theorem marking_of_cover (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (l : Multiple A B i) (k : Multiple A B j)
    (cov : A ⊆ rowSet A B i ∪ rowSet A B j) : Marking A B C i j := by
  have ct := card_union_add_card_inter (rowSet A B i) (rowSet A B j)
  rw [first_doubles h2 bad ca cb hc l,first_doubles h2 bad ca cb hc k] at ct
  have le := card_le_card cov
  have sep : Disjoint (rowSet A B i) (rowSet A B j) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨p,q,d⟩ := marking_exists h2 bad ca cb hc
  have ne := d.ne
  rcases d.one_of_two h2 bad ca cb hc l k sep with e|e <;>
    rcases d.symm.one_of_two h2 bad ca cb hc l k sep with f|f <;> subst p <;> subst q
  · exact (ne rfl).elim
  · exact d
  · exact d.symm
  exact (ne rfl).elim

theorem block_marks (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple {1,x⁻¹,u,u*z⁻¹} {1,x,y} C)
    (ca : #({1,x⁻¹,u,u*z⁻¹} : Finset G) = 4) (cb : #({1,x,y} : Finset G) = 3)
    (hc : C.Nonempty) (hx : x ≠ 1) (hz : z ≠ 1) (mem : z ∈ ({1,x,y} : Finset G)) :
    Marking {1,x⁻¹,u,u*z⁻¹} {1,x,y} C 1 u := by
  have ne : u ≠ u*z⁻¹ := fun eq => inv_ne_one.mpr hz
    (mul_left_cancel (eq.symm.trans (mul_one _).symm))
  refine marking_of_cover h2 bad ca cb hc
    ⟨1,by simp,1,by simp,x⁻¹,by simp,x,by simp,(inv_ne_one.mpr hx).symm,by simp,by simp⟩
    ⟨u,by simp,1,by simp,u*z⁻¹,by simp,z,mem,ne,by simp,inv_mul_cancel_right _ _⟩ ?_
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with e|e|e|e <;> rw [e]
  · exact mem_union_left _ (mem_rowSet.mpr ⟨by simp,1,by simp,by simp⟩)
  · exact mem_union_left _ (mem_rowSet.mpr ⟨by simp,x,by simp,by simp⟩)
  · exact mem_union_right _ (mem_rowSet.mpr ⟨by simp,1,by simp,by simp⟩)
  exact mem_union_right _ (mem_rowSet.mpr ⟨by simp,_,mem,inv_mul_cancel_right _ _⟩)

theorem TwoLayers.marked (d : TwoLayers x y u C) :
    Marking {1,x⁻¹,u,u*x⁻¹} {1,x,y} C 1 u :=
  block_marks d.up d.bad d.full d.size d.last d.xne d.xne (by simp)

theorem TwoLayers.power_out (d : TwoLayers x y u C) (hy : y ∈ powerGroup x) :
    u ∉ powerGroup x := by
  have h := d.marked.power_separated d.up d.bad d.full d.size d.last
    (i := 1) (j := x) ⟨by simp,1,by simp,by simp⟩ ⟨by simp,x⁻¹,by simp,by simp⟩
    d.xne.symm (by simp [hy,powerGroup_self])
  simpa using h

#print axioms Marking.one_of_two
#print axioms marking_of_cover
#print axioms block_marks
#print axioms TwoLayers.marked
#print axioms TwoLayers.power_out

end Kourovka.«20.12»

/-!
## The row translation cannot be commensurated by all middle ratios
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

variable {J : Subgroup G}

omit [DecidableEq G] in
theorem commensurate_zpowers (h : w ∈ powerGroup u) :
    ∃ n : ℕ, 0 < n ∧ w*u^n*w⁻¹ ∈ Subgroup.zpowers u := by
  obtain ⟨m,n,_,hn,e⟩ := mem_powerGroup.mp h
  let U := Subgroup.zpowers u
  have k : u^m ∈ U := U.pow_mem (Subgroup.mem_zpowers u) _
  refine ⟨n,by omega,?_⟩
  rcases e with e|e
  · rw [← e,mul_inv_cancel_right]
    exact k
  have eq : w*u^n*w⁻¹ = (u^m)⁻¹ := by
    calc
      _ = (w*(u^n)⁻¹*w⁻¹)⁻¹ := by group
      _ = _ := by rw [← e,mul_inv_cancel_right]
  rw [eq]
  exact U.inv_mem k

theorem LocalTurns.not_commensurate (d : LocalTurns J (u^2)) (sub : J ≤ powerGroup u) :
    False := by
  obtain ⟨L,inJ,turn⟩ := d
  have per (w : G) (hw : w ∈ L) :
      ∃ n : ℕ, 0 < n ∧ w*(u^2)^n*w⁻¹ ∈ Subgroup.zpowers u := by
    obtain ⟨n,pos,hit⟩ := commensurate_zpowers (sub (inJ w hw))
    refine ⟨n,pos,?_⟩
    rw [← pow_mul,mul_comm,pow_mul]
    simpa only [conj_pow] using (Subgroup.zpowers u).pow_mem hit 2
  obtain ⟨m,hm,all⟩ := common_period per
  apply (turn m hm).noncommuting
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact cyclic_commute (all a ha) (all b hb)

theorem Marking.translation_gap (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty) :
    ∃ i ∈ B, ∃ j ∈ B, i⁻¹*j ∉ powerGroup (p⁻¹*q) := by
  by_contra! all
  exact (d.relative_square h2 bad ca cb hc all (powerGroup_self _)).not_commensurate le_rfl

theorem TwoLayers.translation_gap (d : TwoLayers x y u C)
    (hx : x ∈ powerGroup u) (hy : y ∈ powerGroup u) : False := by
  obtain ⟨i,hi,j,hj,out⟩ := d.marked.translation_gap d.up d.bad d.full d.size d.last
  rw [inv_one,one_mul] at out
  have mem : ∀ b ∈ ({1,x,y} : Finset G), b ∈ powerGroup u := by simp [hx,hy]
  exact out ((powerGroup u).mul_mem ((powerGroup u).inv_mem (mem _ hi)) (mem _ hj))

theorem TwoLayers.no_both_periods (d : TwoLayers x y u C)
    (p : ∃ m : ℕ, 0 < m ∧ y^m ∈ Subgroup.zpowers u)
    (q : ∃ n : ℕ, 0 < n ∧ x⁻¹*y^n*(x⁻¹)⁻¹ ∈ Subgroup.zpowers u) : False := by
  obtain ⟨m,hm,a⟩ := p
  obtain ⟨n,hn,b⟩ := q
  have ne := positive_power_ne d.up d.yne hm
  have yk := cyclic_transport a a ne ((Commute.refl y).pow_right m).eq
  have t := (Subgroup.zpowers u).pow_mem b m
  have g := (Subgroup.zpowers u).pow_mem a n
  rw [← pow_mul,mul_comm,pow_mul] at g
  rw [conj_pow] at t
  have hit : x⁻¹ ∈ powerGroup u :=
    cyclic_transport g t (positive_power_ne d.up (positive_power_ne d.up d.yne hn) hm)
      (by rw [inv_mul_cancel_right])
  exact d.translation_gap (by simpa using (powerGroup u).inv_mem hit) yk

#print axioms commensurate_zpowers
#print axioms LocalTurns.not_commensurate
#print axioms Marking.translation_gap
#print axioms TwoLayers.translation_gap
#print axioms TwoLayers.no_both_periods

end Kourovka.«20.12»

/-!
## Cyclic-site growth without a hypothesis on the suffix
-/

namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {x y u v w a b i j p q z t : G} {C : Finset G}

variable {r s n : ℕ} {D P Q B A L : Finset G}

variable {m : ℕ}

attribute [local irreducible] Reach

theorem TwoLayers.no_stable_y (d : TwoLayers x y u C)
    (l : position (Subgroup.zpowers u) 1 ∈ sites (Subgroup.zpowers u) P)
    (r : position (Subgroup.zpowers u) x⁻¹ ∈ sites (Subgroup.zpowers u) P) :
    ∃ p ∈ P, position (Subgroup.zpowers u) (p*y⁻¹) ∉ sites (Subgroup.zpowers u) P := by
  by_contra! closed
  obtain ⟨m,hm,e⟩ := closed_site_period closed l
  obtain ⟨n,hn,g⟩ := closed_site_period closed r
  exact d.no_both_periods
    ⟨m,hm,by simpa only [one_mul,inv_one,mul_one,inv_pow,inv_inv] using
      (Subgroup.zpowers u).inv_mem e⟩
    ⟨n,hn,by simpa only [mul_inv_rev,inv_inv,inv_pow,mul_assoc] using
      (Subgroup.zpowers u).inv_mem g⟩

theorem TwoLayers.pair_gain (d : TwoLayers x y u C) :
    #(sites (Subgroup.zpowers u) (fiveGrid x y)) <
      #(sites (Subgroup.zpowers u) (pairGrid x y)) := by
  let W := fiveGrid x y
  obtain ⟨p,hp,out⟩ := d.no_stable_y (P := W)
    (at_site _ (by simp [W,fiveGrid])) (at_site _ (by simp [W,fiveGrid]))
  apply card_lt_card
  refine ⟨sites_mono _ subset_union_left,?_⟩
  exact fun back => out (back (at_site _ (mem_union_right _ (mem_band.mpr ⟨_,hp,rfl⟩))))

theorem TwoLayers.paired_gain (d : TwoLayers x y u C) (pair : Paired x y a P) :
    #(sites (Subgroup.zpowers u) (fiveGrid x y)) <
      #(sites (Subgroup.zpowers u) (fiveGrid x y*P)) := by
  have step (i j : G) (h : TwoLayers i j u C) :
      #(sites (Subgroup.zpowers u) (fiveGrid i j)) <
      #(sites (Subgroup.zpowers u) (fiveGrid i j*{a,j⁻¹*a})) := by
    rw [show ({a,j⁻¹*a} : Finset G) = band {1,j⁻¹} a by simp [band],
        mul_band,sites_band,grid_pair_eq]
    exact h.pair_gain
  rcases pair with e|e <;> rw [e]
  · exact step _ _ d
  rw [grid_flip]
  simpa only [mul_inv_rev,inv_inv] using step _ _ d.flip

theorem TwoLayers.axis_large (d : TwoLayers x y u C) (hit : x^2 ∈ Subgroup.zpowers u) :
    4 ≤ #(sites (Subgroup.zpowers u) (fiveGrid x y)) := by
  let U := Subgroup.zpowers u
  have hx : x ∈ powerGroup u :=
    cyclic_transport hit hit (positive_power_ne d.up d.xne (by decide))
      ((Commute.refl x).pow_right 2).eq
  have off : y ∉ powerGroup u := d.translation_gap hx
  have left : ∀ a ∈ axisThree x, a ∈ powerGroup u := by simp [axisThree,hx]
  have right : ∀ a ∈ ({1,x⁻¹} : Finset G), a ∈ powerGroup u := by simp [hx]
  have sep : ApartColumns U (axisThree x) (band {1,x⁻¹} y) := by
    intro i hi j hj t
    have l := (powerGroup u).mul_mem (cyclic_axis t) (left _ hi)
    rw [inv_mul_cancel_right] at l
    exact off_band right off _ hj l
  have ne : position U 1 ≠ position U x⁻¹ :=
    fun e => d.axis_gap.2 (by simpa using position_eq.mp e.symm)
  have sz : #(sites U {1,x⁻¹}) = 2 := by
    classical
    simp [sites,ne]
  rw [five_bands]
  have le := two_site_lower sep subset_union_left subset_union_right
  rw [sites_band,sz] at le
  exact (Nat.add_le_add d.two_axis_sites le_rfl).trans le

theorem TwoLayers.five_sites (d : TwoLayers x y u C) :
    3 ≤ #(sites (Subgroup.zpowers u) (fiveGrid x y)) := by
  by_cases h : x^2 ∈ Subgroup.zpowers u
  · exact le_trans (by decide : 3 ≤ 4) (d.axis_large h)
  rw [five_bands]
  exact (d.axis_sites h).ge.trans (card_le_card (sites_mono _ subset_union_left))

#print axioms TwoLayers.no_stable_y
#print axioms TwoLayers.pair_gain
#print axioms TwoLayers.paired_gain
#print axioms TwoLayers.axis_large
#print axioms TwoLayers.five_sites

end Kourovka.«20.12»
