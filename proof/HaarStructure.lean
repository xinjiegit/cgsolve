import StateInvariants

/-! Exact support of the complete-block Haar forest; no truncation in depth. -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical

theorem haarPairs_iff {n t : ℕ} (ij : Fin n × Fin n) :
    ij ∈ haarPairs n t ↔
      ij.1.val % (2 * 2 ^ t) = 0 ∧ ij.1.val + 2 * 2 ^ t ≤ n ∧
        ij.2.val = ij.1.val + 2 ^ t := by
  simp only [haarPairs, List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    split_ifs at hi with hb hk
    · have he := Option.some.inj hi
      subst ij
      exact ⟨hb.1, hb.2, rfl⟩
  · rintro ⟨hmod, hbound, hsecond⟩
    have hs : 0 < 2 ^ t := by positivity
    have hk : ij.1.val + 2 ^ t < n := by omega
    refine ⟨ij.1, List.mem_finRange _, ?_⟩
    simp only [hmod, hbound, and_self, ↓reduceIte, hk, ↓reduceDIte]
    congr 1
    apply Prod.ext
    · rfl
    · exact Fin.ext hsecond.symm

theorem haarPairs_order {n t : ℕ} {ij : Fin n × Fin n} (h : ij ∈ haarPairs n t) :
    ij.1 < ij.2 := by
  have hh := (haarPairs_iff ij).mp h
  change ij.1.val < ij.2.val
  rw [hh.2.2]
  have hs : 0 < 2 ^ t := by positivity
  omega

theorem haarTrace_iff {n : ℕ} (ij : Fin n × Fin n) :
    ij ∈ haarTrace n ↔ ∃ t < Nat.log2 n,
      ij.1.val % (2 * 2 ^ t) = 0 ∧ ij.1.val + 2 * 2 ^ t ≤ n ∧
        ij.2.val = ij.1.val + 2 ^ t := by
  simp only [haarTrace, List.mem_flatMap, List.mem_range, haarPairs_iff]

theorem haarTrace_order {n : ℕ} {ij : Fin n × Fin n} (h : ij ∈ haarTrace n) : ij.1 < ij.2 := by
  rcases List.mem_flatMap.mp h with ⟨t, _, ht⟩
  exact haarPairs_order ht

theorem haarPairs_root_unique {n t : ℕ} {ij kl : Fin n × Fin n}
    (hij : ij ∈ haarPairs n t) (hkl : kl ∈ haarPairs n t) (hr : ij.1 = kl.1) : ij = kl := by
  have hi := (haarPairs_iff ij).mp hij
  have hk := (haarPairs_iff kl).mp hkl
  apply Prod.ext hr
  apply Fin.ext
  rw [hi.2.2, hk.2.2, hr]

theorem haarPairs_root_ne_victim {n t : ℕ} {ij kl : Fin n × Fin n}
    (hij : ij ∈ haarPairs n t) (hkl : kl ∈ haarPairs n t) : ij.1 ≠ kl.2 := by
  have hi := (haarPairs_iff ij).mp hij
  have hk := (haarPairs_iff kl).mp hkl
  have hs : 0 < 2 ^ t := by positivity
  have hv : kl.2.val % (2 * 2 ^ t) = 2 ^ t := by
    rw [hk.2.2, Nat.add_mod, hk.1, zero_add, Nat.mod_eq_of_lt (by omega : 2 ^ t < 2 * 2 ^ t),
      Nat.mod_eq_of_lt (by omega : 2 ^ t < 2 * 2 ^ t)]
  intro he
  rw [he, hv] at hi
  omega

theorem haarPairs_disjoint {n t : ℕ} {ij kl : Fin n × Fin n}
    (hij : ij ∈ haarPairs n t) (hkl : kl ∈ haarPairs n t) (hne : ij ≠ kl) :
    ij.1 ≠ kl.1 ∧ ij.1 ≠ kl.2 ∧ ij.2 ≠ kl.1 ∧ ij.2 ≠ kl.2 := by
  have hi := (haarPairs_iff ij).mp hij
  have hk := (haarPairs_iff kl).mp hkl
  refine ⟨fun h => hne (haarPairs_root_unique hij hkl h), haarPairs_root_ne_victim hij hkl,
    Ne.symm (haarPairs_root_ne_victim hkl hij), ?_⟩
  intro hv
  have hval := congrArg Fin.val hv
  rw [hi.2.2, hk.2.2] at hval
  exact hne (haarPairs_root_unique hij hkl (Fin.ext (by omega)))

end
end StableQRReconstruction
