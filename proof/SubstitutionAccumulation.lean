import SubstitutionTrace

/-! Accumulation of the proved literal AddProduct defects along each actual
row replay, followed by the substitution-domain bound (52). -/
namespace StableQRReconstruction
noncomputable section
open scoped Classical BigOperators

theorem list_abs_mass_nonneg {α : Type*} (L : List α) (term : α → ℝ) :
    0 ≤ (L.map fun j => |term j|).sum := by
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  exact abs_nonneg _

/-- A finite recurrence calculation; its local premises are instantiated below
with the checked AddProduct theorem and the actual replay operation. -/
theorem fold_additive_error {α S : Type*} (val : S → ℝ) (P : S → Prop)
    (step : S → α → S) (term : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hkeep : ∀ z, P z → ∀ j, P (step z j))
    (hstep : ∀ z, P z → ∀ j, |val (step z j) - (val z + term j)| ≤ ε * (|val z| + |term j|))
    (L : List α) (z : S) (hz : P z) :
    |val (L.foldl step z) - (val z + (L.map term).sum)| ≤
      ((1 + ε) ^ L.length - 1) * (|val z| + (L.map fun j => |term j|).sum) := by
  induction L generalizing z with
  | nil => simp
  | cons j L ih =>
    let B := |val z| + |term j| + (L.map fun k => |term k|).sum
    let Q := (1 + ε) ^ L.length
    have hQ : 1 ≤ Q := one_le_pow₀ (by linarith)
    have hmass := list_abs_mass_nonneg L term
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have he := hstep z hz j
    have hz' := hkeep z hz j
    have htail := ih (step z j) hz'
    have hg : |val (step z j)| ≤ (1 + ε) * (|val z| + |term j|) := by
      have hh : |val (step z j)| ≤ |val (step z j) - (val z + term j)| + (|val z| + |term j|) := by
        have ht := abs_add_le (val (step z j) - (val z + term j)) (val z + term j)
        rw [sub_add_cancel] at ht
        exact ht.trans (add_le_add (le_refl _) (abs_add_le _ _))
      nlinarith only [hh, he]
    have hmass' : |val (step z j)| + (L.map fun k => |term k|).sum ≤ (1 + ε) * B := by
      have hh := mul_nonneg hε hmass
      dsimp [B]
      nlinarith only [hg, hh]
    have htail' := mul_le_mul_of_nonneg_left hmass' (show 0 ≤ Q - 1 by linarith)
    have he' : ε * (|val z| + |term j|) ≤ ε * B := by
      dsimp [B]
      nlinarith only [mul_nonneg hε hmass]
    have ht : |val (L.foldl step (step z j)) - (val z + (term j + (L.map term).sum))| ≤
        |val (L.foldl step (step z j)) - (val (step z j) + (L.map term).sum)| +
          |val (step z j) - (val z + term j)| := by
      calc
        _ = |(val (L.foldl step (step z j)) - (val (step z j) + (L.map term).sum)) +
          (val (step z j) - (val z + term j))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, pow_succ]
    change _ ≤ ((1 + ε) ^ L.length * (1 + ε) - 1) * (|val z| + (|term j| + (L.map fun j => |term j|).sum))
    change _ ≤ (Q - 1) * (|val (step z j)| + (L.map fun j => |term j|).sum) at htail
    change _ ≤ (Q * (1 + ε) - 1) * (|val z| + (|term j| + (L.map fun j => |term j|).sum))
    dsimp [B] at he' htail'
    nlinarith only [ht, htail, htail', he, he']

theorem substitution_accumulation_constant {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 12)
    (n : ℕ) (hn : 6 * (n : ℝ) * u ≤ 1) : (1 + 5 * u ^ 2) ^ n - 1 ≤ u := by
  have he : 0 ≤ 5 * u ^ 2 := by positivity
  have hb := prefix_product_bound he n
  have hp : 0 ≤ (1 + 5 * u ^ 2) ^ n := by positivity
  have hnu0 : 0 ≤ (n : ℝ) * u := by positivity
  have hc : 5 * (n : ℝ) * u * (1 + u) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 + u ≤ 13 / 12 by linarith) (show 0 ≤ 5 * (n : ℝ) * u by positivity)
    nlinarith only [h1, hn]
  have hcu := mul_le_mul_of_nonneg_right hc hu0.le
  have hden : 0 < 1 - (n : ℝ) * (5 * u ^ 2) := by
    have hh : (n : ℝ) * (5 * u ^ 2) ≤ 5 / 72 := by nlinarith only [hn, hu, hu0, hnu0, mul_le_mul_of_nonneg_right hn hu0.le]
    linarith
  have htarget : (1 - (n : ℝ) * (5 * u ^ 2)) * (1 + u) ≥ 1 := by nlinarith only [hcu]
  have hcmp := hb.trans htarget
  have hh := (mul_le_mul_iff_right₀ hden).mp hcmp
  linarith only [hh]

theorem substitution_row_accumulator (D : Input) (k : ℤ) (π : Equiv.Perm (Fin D.n)) (σ : SkipZero)
    (hcap : D.u ≤ 1 / 512) (hnu : 6 * (D.n : ℝ) * D.u ≤ 1) (i : Fin D.n) :
    let s := terminalState D k π
    let y := triangularSolve (D.q + 2) s σ
    let Z := ((substitutionFinal (D.q + 2) s σ).rhs i).value
    |Z - ((s.rhs i).value + ∑ j, substitutionTerm s y i j)| ≤
      D.u * (|(s.rhs i).value| + ∑ j, |substitutionTerm s y i j|) := by
  let p := D.q + 2
  let s := terminalState D k π
  let y := triangularSolve p s σ
  let L := (List.finRange D.n).reverse
  let z := (substitutionInitial p s).rhs i
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hs : StoredWords p s := terminal_words D k π
  have hz : PairWords p z ∧ SmallLow D.u z :=
    ⟨fastSum_words (by omega) _ _, fastSum_smallLow (by omega) (hs.2.2.1 i).1 (hs.2.2.1 i).2⟩
  have hy : ∀ j, BinaryGridWord p (y j) := (substitutionFinal_invariant (by omega) s hs σ).2
  have hh := fold_additive_error WordPair.value
    (fun z => PairWords p z ∧ SmallLow D.u z) (substitutionReplayStep p s σ y i) (substitutionTerm s y i)
    (show 0 ≤ 5 * D.u ^ 2 by positivity)
    (fun z hz j => substitutionReplayStep_invariant (by omega) s σ y i j z hz)
    (fun z hz j => substitutionReplayStep_error hp s hs σ y hy i j z hz (by change D.u ≤ 1 / 12; linarith)) L z hz
  have hsum (f : Fin D.n → ℝ) : (L.map f).sum = ∑ j, f j := by
    dsimp [L]
    rw [List.map_reverse, List.sum_reverse, ← List.sum_toFinset _ (List.nodup_finRange D.n), List.toFinset_finRange]
  have hlen : L.length = D.n := by simp [L]
  rw [hsum, hsum, hlen] at hh
  have hzv : z.value = (s.rhs i).value := final_normalization_exact (by omega) s hs i
  rw [hzv] at hh
  have hZ := congrArg WordPair.value (substitutionFinal_replay p s σ i)
  rw [← hZ] at hh
  have hc := substitution_accumulation_constant (binaryUnitRoundoff_pos (D.q + 2)) (by change D.u ≤ 1 / 12; linarith) D.n hnu
  have hm := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ |(s.rhs i).value| + ∑ j, |substitutionTerm s y i j| by positivity)
  exact hh.trans hm

end
end StableQRReconstruction
