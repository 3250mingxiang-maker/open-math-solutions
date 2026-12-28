import FormalConjecturesUtil

/-!
# Avoiding a matching by moving one mark at a time

One value is chosen in each block. The allowed assignments need not form
a product. Every single coordinate must always have another choice, with
all other coordinates fixed. Unmatched values can be fixed by the involution.
-/

namespace SylowMarks

variable {I V : Type} {c : V → I} {m : V → V} {X : Set (I → V)} {R : Set V}

/-- Block indices with marks joined by a forbidden matching edge. -/
def Clash (m : V → V) (R : Set V) (w : I → V) (i j : I) : Prop :=
  i ≠ j ∧ w i ∈ R ∧ m (w i) = w j

/-- A conflict is being moved through a visited set of blocks.
All forbidden edges present in the assignment meet the current block. -/
structure Route (c : V → I) (m : V → V) (X : Set (I → V)) (R : Set V)
    (S : Set I) (w : I → V) (i : I) : Prop where
  legal : w ∈ X
  head : i ∈ S
  closed : ∀ j ∈ S, c (m (w j)) ∈ S
  exactMate : ∀ j ∈ S, c (m (w j)) = i → m (w j) = w i
  incident : ∀ j k, Clash m R w j k → j = i ∨ k = i

theorem initial (hm : Function.Involutive m)
    (hc : ∀ w ∈ X, ∀ i, c (w i) = i)
    (hR : Minimal (fun B : Set V => ∀ w ∈ X, ∃ i j, Clash m B w i j) R)
    (hne : X.Nonempty) :
    ∃ S w i, Route c m X R S w i := by
  classical
  obtain ⟨u,hu⟩ := hne
  obtain ⟨a,b,_,hval,_⟩ := hR.1 u hu
  have he : ¬ ∀ w ∈ X, ∃ i j, Clash m (R \ {u a}) w i j := by
    intro h
    exact (hR.2 h Set.sdiff_subset hval).2 rfl
  push Not at he
  obtain ⟨w,hw,havoid⟩ := he
  obtain ⟨i,j,hij,hi,h⟩ := hR.1 w hw
  have off (k l : I) (hk : Clash m R w k l) : w k = u a := by
    by_contra hne
    exact havoid k l ⟨hk.1, ⟨hk.2.1,hne⟩, hk.2.2⟩
  have inj : Function.Injective w := Function.LeftInverse.injective (hc w hw)
  have h' : m (w j) = w i := by rw [← h, hm (w i)]
  refine ⟨{i,j},w,i,hw,by simp,?_,?_,?_⟩
  · rintro k (rfl | hk)
    · rw [h,hc w hw]; simp
    · change k = j at hk
      rw [hk,h',hc w hw]; simp
  · rintro k (rfl | hk)
    · rw [h,hc w hw]
      exact fun e => (hij e.symm).elim
    · change k = j at hk
      exact fun _ => hk.symm ▸ h'
  · intro k l hk
    exact Or.inl (inj ((off k l hk).trans (off i j ⟨hij,hi,h⟩).symm))

/-- Any continuing conflict has to reach a fresh block. -/
theorem extend (hm : Function.Involutive m)
    (hc : ∀ w ∈ X, ∀ i, c (w i) = i)
    (change : ∀ w ∈ X, ∀ i, ∃ v ∈ X, v i ≠ w i ∧ ∀ j, j ≠ i → v j = w j)
    (hR : ∀ w ∈ X, ∃ i j, Clash m R w i j)
    {S : Set I} {w : I → V} {i : I} (old : Route c m X R S w i) :
    ∃ T, S ⊂ T ∧ ∃ v k, Route c m X R T v k := by
  obtain ⟨v,hv,hne,he⟩ := change w old.legal i
  have hit (a b : I) (h : Clash m R v a b) : a = i ∨ b = i := by
    by_cases ha : a = i
    · exact Or.inl ha
    by_cases hb : b = i
    · exact Or.inr hb
    apply old.incident
    rw [Clash, ← he a ha, ← he b hb]
    exact h
  have next : ∃ k, k ≠ i ∧ m (v i) = v k := by
    obtain ⟨a,b,h⟩ := hR v hv
    rcases hit a b h with rfl | rfl
    · exact ⟨b,h.1.symm,h.2.2⟩
    · exact ⟨a,h.1,by rw [← h.2.2,hm]⟩
  obtain ⟨k,hk,h⟩ := next
  have back : m (v k) = v i := by rw [← h, hm]
  have fresh : k ∉ S := by
    intro mem
    have b := back
    rw [he k hk] at b
    have hp := old.exactMate k mem (by rw [b,hc v hv])
    exact hne (b.symm.trans hp)
  have inj : Function.Injective v := Function.LeftInverse.injective (hc v hv)
  refine ⟨insert k S, Set.ssubset_insert fresh, v, k, hv, by simp, ?_, ?_, ?_⟩
  · intro a ha
    by_cases hi : a = i
    · rw [hi,h,hc v hv]; simp
    rcases ha with rfl | ha
    · rw [back,hc v hv]
      exact Set.mem_insert_of_mem _ old.head
    rw [he a hi]
    exact Set.mem_insert_of_mem _ (old.closed _ ha)
  · intro a ha hd
    by_cases hi : a = i
    · rw [hi,h]
    rcases ha with rfl | ha
    · rw [back,hc v hv] at hd
      exact (hk hd.symm).elim
    rw [he a hi] at hd
    exact (fresh (hd ▸ old.closed _ ha)).elim
  · intro a b hab
    rcases hit a b hab with rfl | rfl
    · exact Or.inr (inj (hab.2.2.symm.trans h))
    · exact Or.inl (inj (by rw [← hab.2.2,hm] at h; exact h))

/-- No independence across different blocks is assumed here. -/
theorem avoid [Finite I] [Finite V] (hm : Function.Involutive m)
    (hc : ∀ w ∈ X, ∀ i, c (w i) = i)
    (change : ∀ w ∈ X, ∀ i, ∃ v ∈ X, v i ≠ w i ∧ ∀ j, j ≠ i → v j = w j)
    (hne : X.Nonempty) : ∃ w ∈ X, ∀ i j, m (w i) = w j → i = j := by
  classical
  by_contra h
  push Not at h
  have hbad : ∀ w ∈ X, ∃ i j, Clash m Set.univ w i j := by
    intro w hw
    obtain ⟨i,j,he,hn⟩ := h w hw
    exact ⟨i,j,hn,Set.mem_univ _,he⟩
  obtain ⟨R,_,hR⟩ := exists_minimal_le_of_wellFoundedLT
    (fun B : Set V => ∀ w ∈ X, ∃ i j, Clash m B w i j) Set.univ hbad
  obtain ⟨S,w,i,first⟩ := initial hm hc hR hne
  obtain ⟨T,_,last⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun B : Set I => ∃ v k, Route c m X R B v k) S ⟨w,i,first⟩
  obtain ⟨v,k,r⟩ := last.1
  obtain ⟨U,hu,hU⟩ := extend hm hc change hR.1 r
  exact hu.2 (last.2 hU hu.1)

end SylowMarks

#print axioms SylowMarks.initial
#print axioms SylowMarks.extend
#print axioms SylowMarks.avoid
