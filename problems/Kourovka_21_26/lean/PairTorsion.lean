import ActiveOrder

/-!
# Two conjugation tests on an arbitrary normal abelian odd subgroup
-/

namespace SylowAssembly

open MulAction Subgroup SylowTransfer

section PairTorsion

variable {G : Type} [Group G] [Finite G] {T : Subgroup G} [T.Normal] {m n p : ℕ}

def primaryTests (T : Subgroup G) (P : Sylow 2 G) (n : ℕ) :=
  ∃ x ∈ T, ∃ y ∈ T, x^n = 1 ∧ y^n = 1 ∧
    ∀ g ∈ P.toSubgroup, Commute g x → Commute g y →
      ∀ p : ℕ, p.Prime → p ∣ n → ∀ a ∈ T, a^p = 1 → Commute g a

def killedBy (ha : commInside T) (n : ℕ) : Subgroup G where
  carrier := {a | a ∈ T ∧ a^n = 1}
  one_mem' := ⟨T.one_mem,one_pow n⟩
  mul_mem' := fun {a b} u v => ⟨T.mul_mem u.1 v.1,by rw [(ha a u.1 b v.1).mul_pow,u.2,v.2,one_mul]⟩
  inv_mem' := fun {a} u => ⟨T.inv_mem u.1,by rw [inv_pow,u.2,inv_one]⟩

omit [Finite G] in
theorem killed_normal (ha : commInside T) (n : ℕ) : (killedBy ha n).Normal :=
  ⟨fun x hx g => ⟨Subgroup.Normal.conj_mem _ hx.1 _,by
    rw [conj_pow,hx.2,mul_one,mul_inv_cancel]⟩⟩

theorem test_single (ha : commInside T) (P : Sylow 2 G) (hp : p.Prime)
    (ho : ¬2 ∣ p) : primaryTests T P p := by
  have : Fact p.Prime := ⟨hp⟩
  let U := killedBy ha p
  have : U.Normal := killed_normal ha _
  have he : elemSection p U := ⟨fun a h b h' => ha a h.1 b h'.1,fun _ h => h.2⟩
  obtain ⟨F⟩ := module_exists he
  obtain ⟨v,w,hvw⟩ := SylowPower.linear_pair (k:=ZMod p) (by rwa [ZMod.card]) P.isPGroup
    (F.ρ.comp P.toSubgroup.subtype)
  refine ⟨_,(F.e v).property.1,_,(F.e w).property.1,(F.e v).property.2,(F.e w).property.2,?_⟩
  intro g hg h1 h2 q hq hd a hA ha'
  have h : F.ρ g = 1 := hvw ⟨g,hg⟩ ((module_fixed F g v).mpr h1) ((module_fixed F g w).mpr h2)
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd] at ha'
  obtain ⟨u,hu⟩ := F.e.surjective (⟨a,hA,ha'⟩ : U)
  rw [← show (F.e u).val = a from congrArg Subtype.val hu,← module_fixed,h]
  rfl

omit [Finite G] in
theorem separate_factors (ha : commInside T) (hc : m.Coprime n)
    {g x y : G} (hx : x ∈ T) (hy : y ∈ T) (hm : x^m = 1) (hn : y^n = 1)
    (h : Commute g (x*y)) : Commute g x ∧ Commute g y := by
  have he : g*x*g⁻¹*x⁻¹ = (g*y*g⁻¹)⁻¹*y := by
    have he' : (g*y*g⁻¹)*(g*x*g⁻¹) = y*x := by
      rw [(ha y hy x hx).eq]
      calc
        _ = g*(y*x)*g⁻¹ := by group
        _ = _ := by rw [(ha y hy x hx).eq,h.eq,mul_inv_cancel_right]
    rw [eq_inv_mul_iff_mul_eq,← mul_assoc,he',mul_inv_cancel_right]
  have h1 : (g*x*g⁻¹*x⁻¹)^m = 1 := by
    rw [(ha _ (Subgroup.Normal.conj_mem _ hx g) _ (T.inv_mem hx)).mul_pow,conj_pow,inv_pow,hm]
    group
  have h2 : (g*x*g⁻¹*x⁻¹)^n = 1 := by
    rw [he,(ha _ (T.inv_mem (Subgroup.Normal.conj_mem _ hy g)) _ hy).mul_pow,
      inv_pow,conj_pow,hn]
    group
  have h0 : g*x*g⁻¹*x⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_iff_pow_eq_one.mpr h1) (orderOf_dvd_iff_pow_eq_one.mpr h2))
  refine ⟨mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h0),?_⟩
  rw [he] at h0
  exact mul_inv_eq_iff_eq_mul.mp (inv_mul_eq_one.mp h0)

theorem joint_tests (ha : commInside T) (P : Sylow 2 G) (ho : ¬2 ∣ n) :
    primaryTests T P n := by
  revert ho
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun h => (h (dvd_zero _)).elim
  | one => exact fun _ => ⟨1,T.one_mem,1,T.one_mem,one_pow _,one_pow _,
      fun _ _ _ _ _ hp hd => (hp.not_dvd_one hd).elim⟩
  | prime_pow p n hp hn =>
    intro ho
    have hd : p ∣ p^n := dvd_pow_self _ hn.ne'
    obtain ⟨x,hx,y,hy,hx',hy',ht⟩ := test_single ha P hp (fun h => ho (h.trans hd))
    have ht' {a : G} (h : a^p = 1) : a^(p^n) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans hd)
    refine ⟨x,hx,y,hy,ht' hx',ht' hy',?_⟩
    intro g hg h1 h2 q hq hq'
    rw [Nat.prime_eq_prime_of_dvd_pow hq hp hq']
    exact ht g hg h1 h2 p hp dvd_rfl
  | coprime m n _ _ hc im iN =>
    intro ho
    obtain ⟨x,hx,y,hy,hx',hy',ht⟩ := im (fun h => ho (dvd_mul_of_dvd_left h n))
    obtain ⟨a,ha',b,hb,h1,h2,hs⟩ := iN (fun h => ho (dvd_mul_of_dvd_right h m))
    have hpow {a b : G} (ha' : a ∈ T) (hb : b ∈ T) (h : a^m = 1) (h' : b^n = 1) :
        (a*b)^(m*n) = 1 := by
      rw [(ha a ha' b hb).mul_pow,pow_mul,h,one_pow,mul_comm m n,pow_mul,h',one_pow,one_mul]
    refine ⟨x*a,T.mul_mem hx ha',y*b,T.mul_mem hy hb,hpow hx ha' hx' h1,hpow hy hb hy' h2,?_⟩
    intro g hg hX hY p hp hd
    obtain ⟨h3,h4⟩ := separate_factors ha hc hx ha' hx' h1 hX
    obtain ⟨h5,h6⟩ := separate_factors ha hc hy hb hy' h2 hY
    exact (hp.dvd_mul.mp hd).elim (ht g hg h3 h5 p hp) (hs g hg h4 h6 p hp)

omit [Finite G] in
theorem commute_from_primes {q : ℕ} [Fact q.Prime] (ha : commInside T)
    (ho : ¬q ∣ n) {g : G} (hg : g^(q^m) = 1)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∀ a ∈ T, a^p = 1 → Commute g a)
    (a : G) (ha' : a ∈ T) (hn : a^n = 1) : Commute g a := by
  revert ho h a ha' hn
  induction n using induction_on_primes with
  | zero => exact fun h => (h (dvd_zero _)).elim
  | one =>
    intro _ _ a _ h
    rw [pow_one] at h
    rw [h]
    exact Commute.one_right _
  | prime_mul p b hp ih =>
    intro ho h a ha' hn
    have h1 : Commute g (a^p) := ih (fun d => ho (dvd_mul_of_dvd_right d p))
      (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd p)) _ (T.pow_mem ha' _) (by rwa [← pow_mul])
    let z := g⁻¹ * a * g * a⁻¹
    have hz : z ∈ T := T.mul_mem
      (by simpa only [inv_inv] using Subgroup.Normal.conj_mem _ ha' g⁻¹) (inv_mem ha')
    have hz' : z^p = 1 := by
      have hv := Subgroup.Normal.conj_mem _ ha' g⁻¹
      rw [inv_inv] at hv
      rw [show z = (g⁻¹*a*g)*a⁻¹ from rfl,(ha _ hv _ (inv_mem ha')).mul_pow,inv_pow,
        show (g⁻¹*a*g)^p = g⁻¹*a^p*g by
          simpa only [inv_inv] using
            (show (g⁻¹*a*g⁻¹⁻¹)^p = g⁻¹*a^p*g⁻¹⁻¹ from conj_pow),h1.inv_left.eq]
      group
    let U := killedBy ha p
    have : U.Normal := killed_normal ha _
    have : Fact p.Prime := ⟨hp⟩
    let f := QuotientGroup.mk' U
    have hker : f.ker = U := QuotientGroup.ker_mk' U
    have ht : elemSection p f.ker := by
      rw [hker]
      exact ⟨fun a h b h' => ha a h.1 b h'.1,fun _ h => h.2⟩
    have hc : (q^m).Coprime p :=
      ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr
        (fun hd => ho (dvd_mul_of_dvd_left hd b))).pow_left m
    refine commute_of_error ht ?_ hg hc (h p hp (dvd_mul_right _ _) z hz hz')
    have he : f z = 1 := hker.ge ⟨hz,hz'⟩
    unfold z at he
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_assoc,inv_mul_eq_iff_eq_mul] at he
    exact he

theorem abelian_pair (ha : commInside T) (ho : ¬2 ∣ Nat.card T) (P : Sylow 2 G) :
    ∃ x ∈ T, ∃ y ∈ T, ∀ g ∈ P.toSubgroup, Commute g x → Commute g y →
      ∀ a ∈ T, Commute g a := by
  obtain ⟨x,hx,y,hy,-,-,ht⟩ := joint_tests ha P ho
  refine ⟨x,hx,y,hy,?_⟩
  intro g hg hx' hy' a ha'
  obtain ⟨m,hm⟩ := P.isPGroup (⟨g,hg⟩ : P.toSubgroup)
  exact commute_from_primes (m:=m) ha ho (congrArg Subtype.val hm)
    (ht g hg hx' hy') a ha' (congrArg Subtype.val (pow_card_eq_one' (x:=(⟨a,ha'⟩ : T))))

theorem abelian_favorable (ha : commInside T) (ho : ¬2 ∣ Nat.card T) : favorable T := by
  intro P R
  obtain ⟨x,hx,y,hy,h⟩ := abelian_pair ha ho P
  obtain ⟨g,hg⟩ := exists_smul_eq G R P
  have hi : hit P R (x*g) = hit P P x := by rw [hit,hit,mul_smul,hg]
  obtain ⟨M,hl,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (· ∈ Set.range (hit P R)) (hit P R (x*g)) ⟨_,rfl⟩
  obtain ⟨d,rfl⟩ := hm.1
  rw [hi] at hl
  refine ⟨d,hm,y,hy,?_⟩
  intro a ha' hay
  apply h a (hl ha').1 _ hay
  have ht : x⁻¹*a*x ∈ P.toSubgroup := (mem_conjSub (C:=P.toSubgroup)).mp (hl ha').2
  let z := (x⁻¹*a*x)*a⁻¹
  have hz : z ∈ T := by
    rw [show z = x⁻¹*(a*x*a⁻¹) by unfold z; group]
    exact T.mul_mem (T.inv_mem hx) (Subgroup.Normal.conj_mem _ hx _)
  obtain ⟨n,hn⟩ := P.isPGroup (⟨z,P.toSubgroup.mul_mem ht (P.toSubgroup.inv_mem (hl ha').1)⟩ :
    P.toSubgroup)
  have h1 : z = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left n)
    (orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val hn)) (T.orderOf_dvd_natCard hz))
  have he := mul_inv_eq_one.mp h1
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at he
  exact he

end PairTorsion

end SylowAssembly

#print axioms SylowAssembly.killed_normal
#print axioms SylowAssembly.test_single
#print axioms SylowAssembly.separate_factors
#print axioms SylowAssembly.joint_tests
#print axioms SylowAssembly.commute_from_primes
#print axioms SylowAssembly.abelian_pair
#print axioms SylowAssembly.abelian_favorable
