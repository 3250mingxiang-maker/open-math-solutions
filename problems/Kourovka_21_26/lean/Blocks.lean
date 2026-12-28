import FormalConjecturesUtil

/-!
# Stabilizer orders and swaps of two blocks

The two projections of the subgroup preserving both blocks can be coupled.
Only the groups induced after fixing the other word enter the comparison.
A swap at each free word imposes additional constraints on those projections.
-/

namespace SylowBlocks

open MulAction

variable {G X : Type} [Group G] [MulAction G X]

abbrev first (H : Subgroup (G × G)) := H.map (MonoidHom.fst G G)

abbrev side (H : Subgroup (G × G)) := H.comap (MonoidHom.inl G G)

abbrev slice (H : Subgroup (G × G)) (x : X) :=
  H ⊓ (stabilizer G x).comap (MonoidHom.snd G G)

abbrev localGroup (H : Subgroup (G × G)) (x : X) := first (slice H x)

abbrev both (H : Subgroup (G × G)) (y x : X) :=
  slice H x ⊓ (stabilizer G y).comap (MonoidHom.fst G G)

def FreeAt (L : Subgroup G) (x : X) : Prop := ∀ g ∈ L, g • x = x → g = 1

structure Swap (H : Subgroup (G × G)) (x : X) (a : G) : Prop where
  square : (a,a) ∈ H
  fixed : a • x = x
  normalize : ∀ u v, (u,v) ∈ H → (v,a*u*a⁻¹) ∈ H

variable (H : Subgroup (G × G)) (x : X)

theorem side_le_local : side H ≤ localGroup H x := by
  intro g hg
  exact ⟨(g,1), ⟨hg,(stabilizer G x).one_mem⟩,rfl⟩

theorem local_le_first : localGroup H x ≤ first H := by
  rintro g ⟨u,hu,rfl⟩
  exact ⟨u,hu.1,rfl⟩

theorem side_conj {u g : G} (hu : u ∈ side H) (hg : g ∈ first H) :
    g * u * g⁻¹ ∈ side H := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := hg
  change (a * u * a⁻¹,1) ∈ H
  have t : (u,1) ∈ H := hu
  simpa using H.mul_mem (H.mul_mem hab t) (H.inv_mem hab)

theorem image_count {A B : Type} [Group A] [Group B] (S : Subgroup A)
    (f : A →* B) (L : Subgroup B) :
    Nat.card (S ⊓ L.comap f : Subgroup A) =
      Nat.card (S ⊓ f.ker : Subgroup A) * Nat.card (S.map f ⊓ L : Subgroup B) := by
  let T := S ⊓ L.comap f
  have he : (f.comp T.subtype).ker.map T.subtype = S ⊓ f.ker := by
    apply le_antisymm
    · rintro _ ⟨u,h,rfl⟩
      exact ⟨u.property.1,h⟩
    rintro u ⟨h,k⟩
    have hh : f u ∈ L := by rw [show f u = 1 from k]; exact L.one_mem
    exact ⟨⟨u,h,hh⟩,k,rfl⟩
  have hm : T.map f = S.map f ⊓ L := by
    apply le_antisymm
    · rintro _ ⟨u,⟨h,k⟩,rfl⟩
      exact ⟨⟨u,h,rfl⟩,k⟩
    rintro _ ⟨⟨u,h,rfl⟩,k⟩
    exact ⟨u,⟨h,k⟩,rfl⟩
  have h := Subgroup.card_ker_mul_card_range (f.comp T.subtype)
  rw [← Subgroup.card_map_of_injective (K := (f.comp T.subtype).ker)
       T.subtype_injective, he, MonoidHom.range_comp, Subgroup.subtype_range,hm] at h
  exact h.symm

/-- The multiplicative factor in a block comparison is independent of y. -/
theorem both_count (y : X) :
    Nat.card (both H y x) =
      Nat.card (slice H x ⊓ (MonoidHom.fst G G).ker : Subgroup (G × G)) *
        Nat.card (localGroup H x ⊓ stabilizer G y : Subgroup G) :=
  image_count (slice H x) (MonoidHom.fst G G) (stabilizer G y)

theorem replace_left {y z : X}
    (h : Nat.card (localGroup H x ⊓ stabilizer G y : Subgroup G) ≤
         Nat.card (localGroup H x ⊓ stabilizer G z : Subgroup G)) :
    Nat.card (both H y x) ≤ Nat.card (both H z x) := by
  rw [both_count,both_count]
  exact Nat.mul_le_mul_left _ h

variable {H x} {a : G}

theorem same_image (sw : Swap H x a) : H.map (MonoidHom.snd G G) = first H := by
  apply le_antisymm
  · rintro _ ⟨⟨u,v⟩,h,rfl⟩
    exact ⟨(v,a*u*a⁻¹),sw.normalize u v h,rfl⟩
  rintro _ ⟨⟨u,v⟩,h,rfl⟩
  refine ⟨(a⁻¹ * v * a,u),?_,rfl⟩
  have t := H.mul_mem (H.mul_mem (H.inv_mem sw.square) (sw.normalize u v h)) sw.square
  simpa [mul_assoc] using t

theorem kernel_count (H : Subgroup (G × G)) :
    Nat.card (H ⊓ (MonoidHom.snd G G).ker : Subgroup (G × G)) = Nat.card (side H) := by
  have inj : Function.Injective (MonoidHom.inl G G) :=
    fun _ _ e => congrArg Prod.fst e
  have t : (side H).map (MonoidHom.inl G G) = H ⊓ (MonoidHom.snd G G).ker := by
    apply le_antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨hu,rfl⟩
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change v = 1 at hv
    subst v
    exact ⟨u,hu,rfl⟩
  rw [← t,Subgroup.card_map_of_injective inj]

theorem free_slice (sw : Swap H x a) (hx : FreeAt (localGroup H x) x) :
    (slice H x ⊓ (MonoidHom.fst G G).ker : Subgroup (G × G)) = ⊥ := by
  apply le_bot_iff.mp
  rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,he⟩
  change u = 1 at he
  subst u
  have hd : v ∈ side H := by
    change (v,1) ∈ H
    simpa using sw.normalize 1 v hu
  have e := hx v (side_le_local H x hd) (mem_stabilizer_iff.mp hv)
  subst v
  exact Subgroup.mem_bot.mpr rfl

theorem slice_card (sw : Swap H x a) (hx : FreeAt (localGroup H x) x) :
    Nat.card (localGroup H x) =
      Nat.card (side H) * Nat.card (first H ⊓ stabilizer G x : Subgroup G) := by
  have h := image_count H (MonoidHom.snd G G) (stabilizer G x)
  rw [kernel_count,same_image sw] at h
  have e := image_count (slice H x) (MonoidHom.fst G G) ⊤
  rw [Subgroup.comap_top, inf_top_eq,inf_top_eq,free_slice sw hx,Subgroup.card_bot,one_mul] at e
  exact e.symm.trans h

theorem swap_index [Finite G] (sw : Swap H x a) (hx : FreeAt (localGroup H x) x) :
    (side H).relIndex (localGroup H x) =
      Nat.card (first H ⊓ stabilizer G x : Subgroup G) := by
  have h := (side H).relIndex_mul_card (localGroup H x)
  rw [inf_eq_left.mpr (side_le_local H x),slice_card sw hx,mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

/-- The maps in a swap are obtained by composing a fixed swap with H. -/
def Exchanged (H : Subgroup (G × G)) (x : X) (a : G) (y : X) : Prop :=
  ∃ b c : G, (b,c) ∈ H ∧ b • x = y ∧ c • (a • y) = x

theorem swap_in_orbit {y : X} (hy : Exchanged H x a y) :
    ∃ b ∈ first H, b • x = y := by
  obtain ⟨b,c,h,e,_⟩ := hy
  exact ⟨b,⟨(b,c),h,rfl⟩,e⟩

theorem regular_first [Finite G] (sw : Swap H x a)
    (hx : FreeAt (localGroup H x) x) (he : side H = localGroup H x) :
    FreeAt (first H) x := by
  have c := slice_card sw hx
  rw [he] at c
  have hz : (first H ⊓ stabilizer G x : Subgroup G) = ⊥ := by
    apply Subgroup.card_eq_one.mp
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (c.symm.trans (Nat.mul_one _).symm)
  intro g hg eg
  exact Subgroup.mem_bot.mp (hz ▸ (show g ∈ first H ⊓ stabilizer G x from ⟨hg,eg⟩))

theorem free_transport {g : G} (hg : g ∈ first H)
    (hx : FreeAt (localGroup H x) x) (he : side H = localGroup H x) :
    FreeAt (localGroup H x) (g • x) := by
  intro u hu eu
  have hd : u ∈ side H := he.symm ▸ hu
  have hh := side_conj H hd ((first H).inv_mem hg)
  have h : g⁻¹*u*(g⁻¹)⁻¹ = 1 := by
    apply hx _ (side_le_local H x hh)
    rw [inv_inv,mul_smul,mul_smul,eu,inv_smul_smul]
  simpa [mul_assoc] using congrArg (fun z : G => g*z*g⁻¹) h

theorem opposite_pairs [Finite G] (sw : Swap H x a)
    (hx : FreeAt (localGroup H x) x) (he : side H = localGroup H x)
    (hs : ∀ g ∈ first H, FreeAt (localGroup H x) (g • x) → Exchanged H x a (g • x)) :
    ∀ g ∈ first H, (g,g⁻¹) ∈ H := by
  have hf := regular_first sw hx he
  have ha : a = 1 := hf a ⟨(a,a),sw.square,rfl⟩ sw.fixed
  intro g hg
  obtain ⟨b,c,h,eb,ec⟩ := hs g hg (free_transport hg hx he)
  have hb : b ∈ first H := ⟨(b,c),h,rfl⟩
  have hc : c ∈ first H := ⟨(c,a*b*a⁻¹),sw.normalize b c h,rfl⟩
  have hbg := hf (g⁻¹*b) ((first H).mul_mem ((first H).inv_mem hg) hb)
    (by rw [mul_smul,eb,inv_smul_smul])
  have e1 : b = g := (inv_mul_eq_one.mp hbg).symm
  have hcg := hf (c*g) ((first H).mul_mem hc hg)
    (by rw [ha,one_smul] at ec; rwa [mul_smul])
  have e2 : c = g⁻¹ := eq_inv_of_mul_eq_one_left hcg
  rwa [e1,e2] at h

theorem forced_commutators [Finite G] (sw : Swap H x a)
    (hx : FreeAt (localGroup H x) x) (he : side H = localGroup H x)
    (hs : ∀ g ∈ first H, FreeAt (localGroup H x) (g • x) → Exchanged H x a (g • x)) :
    ⁅first H,first H⁆ ≤ side H := by
  have h := opposite_pairs sw hx he hs
  apply Subgroup.commutator_le.mpr
  intro g hg k hk
  have ht := H.mul_mem (H.mul_mem (h g hg) (h k hk))
      (H.inv_mem (h (k*g) ((first H).mul_mem hk hg)))
  rw [commutatorElement_def]
  change (g*k*g⁻¹*k⁻¹,(1 : G)) ∈ H
  simpa [mul_assoc] using ht

/-- A different type in the second block rules out the swap separately. -/
theorem free_pair (sw : Swap H x a) {u v : X}
    (hu : FreeAt (first H) u) (hv : FreeAt (side H) v) : both H u v = ⊥ := by
  apply le_bot_iff.mp
  rintro ⟨g,h⟩ ⟨⟨hgh,eh⟩,eg⟩
  have hg := hu g ⟨(g,h),hgh,rfl⟩ (mem_stabilizer_iff.mp eg)
  subst g
  have hd : h ∈ side H := by
    change (h,1) ∈ H
    simpa using sw.normalize 1 h hgh
  have ht := hv h hd (mem_stabilizer_iff.mp eh)
  subst h
  exact Subgroup.mem_bot.mpr rfl

end SylowBlocks

#print axioms SylowBlocks.side_le_local
#print axioms SylowBlocks.local_le_first
#print axioms SylowBlocks.side_conj
#print axioms SylowBlocks.image_count
#print axioms SylowBlocks.both_count
#print axioms SylowBlocks.replace_left
#print axioms SylowBlocks.same_image
#print axioms SylowBlocks.kernel_count
#print axioms SylowBlocks.free_slice
#print axioms SylowBlocks.slice_card
#print axioms SylowBlocks.swap_index
#print axioms SylowBlocks.swap_in_orbit
#print axioms SylowBlocks.regular_first
#print axioms SylowBlocks.free_transport
#print axioms SylowBlocks.opposite_pairs
#print axioms SylowBlocks.forced_commutators
#print axioms SylowBlocks.free_pair
