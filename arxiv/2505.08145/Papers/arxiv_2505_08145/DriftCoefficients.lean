module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08145.MomentCoefficients

/-!
# Repaired Client-Drift Coefficients and Step-Size Condition for QMLHFL

This module defines the repaired multi-layer client-drift variance and gradient coefficients,
establishes the exact closed-form bound on `repairedRoundDriftSigmaCoeff` in terms of
`rateErrorBracket`, and characterizes `repairedStepSizeCondition` (including its unit-schedule
specialization) for `arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.driftLocalGradCoeff`, `driftLocalSigmaCoeff`,
  `repairedDriftSigmaCoeff`, `repairedDriftGradCoeff`, `repairedRoundDriftSigmaCoeff`,
  `repairedRoundDriftGradCoeff`, `rateErrorBracket`: repaired recursive client-drift variance and
  gradient coefficients together with the global post-convergence rate error bracket.
* `Papers.arxiv_2505_08145.repairedRoundDriftSigmaCoeff_le`: exact upper bound (equality) on
  `repairedRoundDriftSigmaCoeff` via `H.totalDevices * totalLocalSteps τ * rateErrorBracket H q τ`.
* `Papers.arxiv_2505_08145.repairedStepSizeCondition`,
  `repairedStepSizeCondition_unit_zero_quant_iff`: repaired global learning-rate condition and its
  reduction to `0 ≤ μ ∧ L * μ ≤ 1` when `q = 0` and `∀ n, τ n = 1`.

## Source correspondence

* Section IV (`Convergence Analysis`) and Appendix A (`Proof of Theorem 1`,
  `QMLHFL_Revised2.tex:922–1069`): `repairedDriftSigmaCoeff`,
  `repairedDriftGradCoeff`, `rateErrorBracket`, `repairedRoundDriftSigmaCoeff_le`,
  `repairedStepSizeCondition`.

## Formalization notes

* Replaces the literally false multi-step variance splitting in Appendix A Steps `(a)`–`(c)` and
  the one-round descent inequality at `QMLHFL_Revised2.tex:1053–1069`
  (`wPot_minus_bound_counterexample`) with
  the Young-split drift coefficients `repairedRoundDriftSigmaCoeff` and
  `repairedRoundDriftGradCoeff`, which recover exact unquantized unit-schedule step-size `L * μ ≤ 1`
  when `q = 0` and `∀ n, τ n = 1`.
-/

public section

namespace Papers.arxiv_2505_08145

open scoped BigOperators

universe u

/-! ### Repaired Client-Drift Coefficients and Step-Size Condition -/

section DriftCoefficients

/-- Arithmetic progression identity `∑ s : Fin m, (s : ℝ) = m * (m - 1) / 2`. -/
theorem sum_fin_val_eq_mul_pred :
    ∀ m : ℕ, ∑ s : Fin m, (s.val : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_val_eq_mul_pred (m + 1)
    simp only [Nat.add_sub_cancel] at ih
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hsub : m + 2 - 1 = m + 1 := rfl
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hm2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [hsub, hm1, hm2]; ring

/-- Local layer-`k` gradient-square drift coefficient accumulated across `s < m` partial steps at
node `u` (`0` whenever `m ≤ 1`). -/
noncomputable def driftLocalGradCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else 2 * (1 + 2 * (N : ℝ)) * (prefixSteps τ k : ℝ) *
    ∑ s : Fin m, (meanGradCoeff τ k s.val +
      repairedVarCoeff H q τ k hk u s.val / (H.deviceCount u : ℝ))

theorem driftLocalGradCoeff_def {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) :
    driftLocalGradCoeff H q τ k hk u m =
      if m ≤ 1 then 0
      else 2 * (1 + 2 * (N : ℝ)) * (prefixSteps τ k : ℝ) *
        ∑ s : Fin m, (meanGradCoeff τ k s.val +
          repairedVarCoeff H q τ k hk u s.val / (H.deviceCount u : ℝ)) := by rfl

theorem driftLocalGradCoeff_eq_zero_of_le_one {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) {m : ℕ}
    (hm : m ≤ 1) : driftLocalGradCoeff H q τ k hk u m = 0 := by
  rw [driftLocalGradCoeff_def H]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

theorem driftLocalGradCoeff_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) (k : ℕ) (hk : k < N)
    (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) : 0 ≤ driftLocalGradCoeff H q τ k hk u m := by
  rw [driftLocalGradCoeff_def]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ add_nonneg
      (meanGradCoeff_nonneg τ k s.val)
      (div_nonneg (repairedVarCoeff_nonneg H hq τ k hk u s.val) (Nat.cast_nonneg _)))

/-- Local layer-`k` noise-variance drift coefficient accumulated across `s < m` partial steps
(`0` whenever `m ≤ 1`). -/
noncomputable def driftLocalSigmaCoeff (N : ℕ) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : ℕ) (_hk : k < N) (m : ℕ) : ℝ :=
  if m ≤ 1 then 0
  else 4 * (1 + 2 * (N : ℝ)) * quantProd q k *
    ((prefixSteps τ k : ℝ) ^ 2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2))

theorem driftLocalSigmaCoeff_def (N : ℕ) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : ℕ) (hk : k < N) (m : ℕ) :
    driftLocalSigmaCoeff N q τ k hk m =
      if m ≤ 1 then 0
      else 4 * (1 + 2 * (N : ℝ)) * quantProd q k *
        ((prefixSteps τ k : ℝ) ^ 2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2)) := (rfl)

theorem driftLocalSigmaCoeff_eq_zero_of_le_one (N : ℕ) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : ℕ) (hk : k < N) {m : ℕ} (hm : m ≤ 1) : driftLocalSigmaCoeff N q τ k hk m = 0 := by
  rw [driftLocalSigmaCoeff_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

theorem driftLocalSigmaCoeff_nonneg (N : ℕ) {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ)
    (k : ℕ) (hk : k < N) (m : ℕ) : 0 ≤ driftLocalSigmaCoeff N q τ k hk m := by
  rw [driftLocalSigmaCoeff_def]
  split_ifs
  · exact le_rfl
  · have := quantProd_nonneg hq k; positivity

/-- Recursive node-wise client-drift stochastic-noise coefficient for `m ≤ τ k` steps at layer
`k < N` and node `u`. -/
noncomputable def repairedDriftSigmaCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) : (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → ℕ → ℝ
  | 0, h0, _, m => driftLocalSigmaCoeff N q τ 0 h0 m
  | k + 1, hk, u, m =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    driftLocalSigmaCoeff N q τ (k + 1) hk m +
      (m : ℝ) * ∑ v ∈ H.children k' u, repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k')

@[simp] theorem repairedDriftSigmaCoeff_zero {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (h0 : 0 < N) (i : H.Node 0) (m : ℕ) :
    repairedDriftSigmaCoeff H q τ 0 h0 i m = driftLocalSigmaCoeff N q τ 0 h0 m := by rfl

@[simp] theorem repairedDriftSigmaCoeff_succ {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) (m : ℕ) :
    repairedDriftSigmaCoeff H q τ (k + 1) hk u m =
      driftLocalSigmaCoeff N q τ (k + 1) hk m +
        (m : ℝ) * ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
          repairedDriftSigmaCoeff H q τ k (Nat.lt_of_succ_lt hk) v
            (τ ⟨k, Nat.lt_of_succ_lt hk⟩) := by rfl

theorem repairedDriftSigmaCoeff_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ),
      0 ≤ repairedDriftSigmaCoeff H q τ k hk u m := by
  intro k
  induction k with
  | zero =>
    intro h0 _ m
    exact driftLocalSigmaCoeff_nonneg N hq τ 0 h0 m
  | succ k ih =>
    intro hk u m
    rw [repairedDriftSigmaCoeff_succ H]
    refine add_nonneg (driftLocalSigmaCoeff_nonneg N hq τ (k + 1) hk m)
      (mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun v _ ↦
        ih (Nat.lt_of_succ_lt hk) v _))

theorem repairedDriftSigmaCoeff_unit_eq_zero {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) {m : ℕ}, m ≤ 1 →
      repairedDriftSigmaCoeff H q τ k hk u m = 0
  | 0, h0, _, _, hm => driftLocalSigmaCoeff_eq_zero_of_le_one N q τ 0 h0 hm
  | k + 1, hk, u, _, hm => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [repairedDriftSigmaCoeff_succ, driftLocalSigmaCoeff_eq_zero_of_le_one N q τ (k + 1) hk hm,
      zero_add]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ ↦
      repairedDriftSigmaCoeff_unit_eq_zero H q hτ k k'.isLt v (by rw [hτ k']))

/-- Recursive node-wise client-drift gradient-square coefficient for `m ≤ τ k` steps at layer
`k < N` and node `u`. -/
noncomputable def repairedDriftGradCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) : (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → ℕ → ℝ
  | 0, h0, i, m => driftLocalGradCoeff H q τ 0 h0 i m
  | k + 1, hk, u, m =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    driftLocalGradCoeff H q τ (k + 1) hk u m +
      (H.children k' u).sup' (H.children_nonempty k' u) fun v ↦
        repairedDriftGradCoeff H q τ k k'.isLt v (τ k')

@[simp] theorem repairedDriftGradCoeff_zero {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (h0 : 0 < N) (i : H.Node 0) (m : ℕ) :
    repairedDriftGradCoeff H q τ 0 h0 i m = driftLocalGradCoeff H q τ 0 h0 i m := by rfl

@[simp] theorem repairedDriftGradCoeff_succ {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) (m : ℕ) :
    repairedDriftGradCoeff H q τ (k + 1) hk u m =
      driftLocalGradCoeff H q τ (k + 1) hk u m +
        (H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u).sup'
          (H.children_nonempty ⟨k, Nat.lt_of_succ_lt hk⟩ u) fun v ↦
          repairedDriftGradCoeff H q τ k (Nat.lt_of_succ_lt hk) v
            (τ ⟨k, Nat.lt_of_succ_lt hk⟩) := by rfl

theorem repairedDriftGradCoeff_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ),
      0 ≤ repairedDriftGradCoeff H q τ k hk u m
  | 0, h0, i, m => driftLocalGradCoeff_nonneg H hq τ 0 h0 i m
  | k + 1, hk, u, m => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [repairedDriftGradCoeff_succ]
    obtain ⟨v₀, hv₀⟩ := H.children_nonempty k' u
    exact add_nonneg (driftLocalGradCoeff_nonneg H hq τ (k + 1) hk u m)
      ((repairedDriftGradCoeff_nonneg H hq τ k k'.isLt v₀ (τ k')).trans
        (Finset.le_sup' (f := fun v ↦
          repairedDriftGradCoeff H q τ k k'.isLt v (τ k')) hv₀))

theorem repairedDriftGradCoeff_unit_eq_zero {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) {m : ℕ}, m ≤ 1 →
      repairedDriftGradCoeff H q τ k hk u m = 0
  | 0, h0, i, _, hm => driftLocalGradCoeff_eq_zero_of_le_one H q τ 0 h0 i hm
  | k + 1, hk, u, _, hm => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [repairedDriftGradCoeff_succ, driftLocalGradCoeff_eq_zero_of_le_one H q τ (k + 1) hk u hm,
      zero_add]
    exact le_antisymm
      (Finset.sup'_le (H.children_nonempty k' u) _ fun v _ ↦
        (repairedDriftGradCoeff_unit_eq_zero H q hτ k k'.isLt v (m := τ k') (by rw [hτ k'])).le)
      (by obtain ⟨v₀, hv₀⟩ := H.children_nonempty k' u
          have := repairedDriftGradCoeff_unit_eq_zero H q hτ k k'.isLt v₀ (m := τ k')
            (by rw [hτ k'])
          exact this.ge.trans (Finset.le_sup' (f := fun v ↦
            repairedDriftGradCoeff H q τ k k'.isLt v (τ k')) hv₀))

/-- Top-level round drift noise coefficient summing `repairedDriftSigmaCoeff` over layer-`(N - 1)`
edge servers. -/
noncomputable def repairedRoundDriftSigmaCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (hN : 0 < N) : ℝ :=
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  ∑ u ∈ H.children kTop (topCloud H hN),
    repairedDriftSigmaCoeff H q τ kTop.val kTop.isLt u (τ kTop)

theorem repairedRoundDriftSigmaCoeff_def {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (hN : 0 < N) :
    repairedRoundDriftSigmaCoeff H q τ hN =
      ∑ u ∈ H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN),
        repairedDriftSigmaCoeff H q τ (N - 1) (Nat.sub_lt hN zero_lt_one) u
          (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

theorem repairedRoundDriftSigmaCoeff_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) (hN : 0 < N) :
    0 ≤ repairedRoundDriftSigmaCoeff H q τ hN :=
  Finset.sum_nonneg fun u _ ↦ repairedDriftSigmaCoeff_nonneg H hq τ _ _ u _

/-- Top-level round drift gradient coefficient taking the supremum of `repairedDriftGradCoeff`
over layer-`(N - 1)` edge servers. -/
noncomputable def repairedRoundDriftGradCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (hN : 0 < N) : ℝ :=
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  (H.children kTop (topCloud H hN)).sup' (H.children_nonempty kTop (topCloud H hN)) fun u ↦
    repairedDriftGradCoeff H q τ kTop.val kTop.isLt u (τ kTop)

theorem repairedRoundDriftGradCoeff_def {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (hN : 0 < N) :
    repairedRoundDriftGradCoeff H q τ hN =
      (H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)).sup'
        (H.children_nonempty ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)) fun u ↦
        repairedDriftGradCoeff H q τ (N - 1) (Nat.sub_lt hN zero_lt_one) u
          (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

theorem repairedRoundDriftGradCoeff_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) (hN : 0 < N) :
    0 ≤ repairedRoundDriftGradCoeff H q τ hN := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [repairedRoundDriftGradCoeff_def]
  obtain ⟨u₀, hu₀⟩ := H.children_nonempty kTop (topCloud H hN)
  exact (repairedDriftGradCoeff_nonneg H hq τ kTop.val kTop.isLt u₀ (τ kTop)).trans
    (Finset.le_sup' (f := fun u ↦ repairedDriftGradCoeff H q τ kTop.val kTop.isLt u (τ kTop)) hu₀)

@[simp] theorem repairedRoundDriftGradCoeff_unit_eq_zero {N : ℕ} (H : Hierarchy.{u} N)
    (q : Fin N → ℝ) {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) (hN : 0 < N) :
    repairedRoundDriftGradCoeff H q τ hN = 0 := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [repairedRoundDriftGradCoeff_def]
  exact le_antisymm
    (Finset.sup'_le (H.children_nonempty kTop (topCloud H hN)) _ fun u _ ↦
      (repairedDriftGradCoeff_unit_eq_zero H q hτ kTop.val kTop.isLt u (m := τ kTop)
        (by rw [hτ kTop])).le)
    (by obtain ⟨u₀, hu₀⟩ := H.children_nonempty kTop (topCloud H hN)
        have := repairedDriftGradCoeff_unit_eq_zero H q hτ kTop.val kTop.isLt u₀ (m := τ kTop)
          (by rw [hτ kTop])
        exact this.ge.trans (Finset.le_sup' (f := fun u ↦
          repairedDriftGradCoeff H q τ kTop.val kTop.isLt u (τ kTop)) hu₀))

/-- Post-convergence rate error bracket `∑ n, (C_n / N_tot) * (τ n - 1) * quantProd q n *
prefixSteps τ n` appearing in Theorem 1. -/
noncomputable def rateErrorBracket {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ) (τ : Fin N → ℕ) :
    ℝ :=
  ∑ n : Fin N,
    ((H.layerCard n.castSucc : ℝ) / (H.totalDevices : ℝ)) * ((τ n - 1 : ℕ) : ℝ) *
      quantProd q n.val * (prefixSteps τ n.val : ℝ)

theorem rateErrorBracket_def {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ) (τ : Fin N → ℕ) :
    rateErrorBracket H q τ =
      ∑ n : Fin N,
        ((H.layerCard n.castSucc : ℝ) / (H.totalDevices : ℝ)) * ((τ n - 1 : ℕ) : ℝ) *
          quantProd q n.val * (prefixSteps τ n.val : ℝ) := by rfl

theorem rateErrorBracket_nonneg {N : ℕ} (H : Hierarchy.{u} N) {q : Fin N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) : 0 ≤ rateErrorBracket H q τ := by
  rw [rateErrorBracket_def H]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  have hqp := quantProd_nonneg hq n.val
  positivity

@[simp] theorem rateErrorBracket_eq_zero_of_unit {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) : rateErrorBracket H q τ = 0 := by
  rw [rateErrorBracket_def H]
  exact Finset.sum_eq_zero fun n _ ↦ by
    rw [hτ n, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_mul]

private def suffixSteps {N : ℕ} (τ : Fin N → ℕ) (a b : ℕ) : ℕ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < b), τ m

private theorem suffixSteps_self {N : ℕ} (τ : Fin N → ℕ) (a : ℕ) : suffixSteps τ a a = 1 := by
  rw [suffixSteps]
  have hempty : Finset.univ.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.prod_empty]

private theorem suffixSteps_succ_right {N : ℕ} (τ : Fin N → ℕ) {n k : ℕ} (hnk : n ≤ k + 1)
    (hk : k + 1 < N) :
    suffixSteps τ n (k + 2) = τ ⟨k + 1, hk⟩ * suffixSteps τ n (k + 1) := by
  let m₀ : Fin N := ⟨k + 1, hk⟩
  have hsplit :
      Finset.univ.filter (fun m : Fin N ↦ n ≤ m.val ∧ m.val < k + 2) =
        insert m₀ (Finset.univ.filter (fun m : Fin N ↦ n ≤ m.val ∧ m.val < k + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    change n ≤ m.val ∧ m.val < k + 2 ↔ m.val = k + 1 ∨ n ≤ m.val ∧ m.val < k + 1
    omega
  have hm₀ : m₀ ∉ Finset.univ.filter (fun m : Fin N ↦ n ≤ m.val ∧ m.val < k + 1) := by
    simp [m₀]
  rw [suffixSteps, hsplit, Finset.prod_insert hm₀, suffixSteps]

private theorem prefixSteps_mul_suffixSteps_ge {N : ℕ} (τ : Fin N → ℕ) (n : Fin N) :
    prefixSteps τ (n.val + 1) * suffixSteps τ (n.val + 1) N = totalLocalSteps τ := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun m : Fin N ↦ m.val < n.val + 1))
      (Finset.univ.filter (fun m : Fin N ↦ n.val + 1 ≤ m.val ∧ m.val < N)) := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    omega
  have hunion :
      Finset.univ.filter (fun m : Fin N ↦ m.val < n.val + 1) ∪
        Finset.univ.filter (fun m : Fin N ↦ n.val + 1 ≤ m.val ∧ m.val < N) = Finset.univ := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hm := m.isLt
    omega
  rw [prefixSteps_def, suffixSteps, totalLocalSteps_def, ← Finset.prod_union hdisj, hunion]

private theorem sum_children_biUnion_univ {N : ℕ} (H : Hierarchy.{u} N) (k : Fin N)
    (f : H.Node k.castSucc → ℝ) :
    (∑ u : H.Node k.succ, ∑ v ∈ H.children k u, f v) = ∑ v : H.Node k.castSucc, f v := by
  rw [← Finset.sum_biUnion (fun u₁ _ u₂ _ hne ↦ H.disjoint_children k hne),
    H.biUnion_children_eq_univ]

private theorem sum_nodes_repairedDriftSigmaCoeff {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k < N),
      (∑ u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩,
        repairedDriftSigmaCoeff H q τ k hk u (τ ⟨k, hk⟩)) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val ≤ k),
        (suffixSteps τ (n.val + 1) (k + 1) : ℝ) * (H.layerCard n.castSucc : ℝ) *
          driftLocalSigmaCoeff N q τ n.val n.isLt (τ n)
  | 0, h0 => by
    have hfilt : Finset.univ.filter (fun n : Fin N ↦ n.val ≤ 0) = {⟨0, h0⟩} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    have hconst : ∀ u : H.Node ⟨0, Nat.lt_succ_of_lt h0⟩,
        repairedDriftSigmaCoeff H q τ 0 h0 u (τ ⟨0, h0⟩) =
          driftLocalSigmaCoeff N q τ 0 h0 (τ ⟨0, h0⟩) := fun _ ↦ rfl
    have hsum : (∑ u : H.Node ⟨0, Nat.lt_succ_of_lt h0⟩,
          repairedDriftSigmaCoeff H q τ 0 h0 u (τ ⟨0, h0⟩)) =
        (H.layerCard ⟨0, Nat.lt_succ_of_lt h0⟩ : ℝ) *
          driftLocalSigmaCoeff N q τ 0 h0 (τ ⟨0, h0⟩) := by
      rw [Finset.sum_congr rfl fun u _ ↦ hconst u, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Hierarchy.layerCard_def]
    rw [hsum, hfilt, Finset.sum_singleton, suffixSteps_self, Nat.cast_one, one_mul]
    rfl
  | k + 1, hk => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1 : Fin N := ⟨k + 1, hk⟩
    have ih := sum_nodes_repairedDriftSigmaCoeff H q τ k k'.isLt
    change (∑ v : H.Node k'.castSucc,
        repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k')) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val ≤ k),
        (suffixSteps τ (n.val + 1) (k + 1) : ℝ) * (H.layerCard n.castSucc : ℝ) *
          driftLocalSigmaCoeff N q τ n.val n.isLt (τ n) at ih
    have hsplit_u :
        (∑ u : H.Node ⟨k + 1, Nat.lt_succ_of_lt hk⟩,
          repairedDriftSigmaCoeff H q τ (k + 1) hk u (τ k1)) =
        (H.layerCard k1.castSucc : ℝ) * driftLocalSigmaCoeff N q τ (k + 1) hk (τ k1) +
          (τ k1 : ℝ) * ∑ v : H.Node k'.castSucc,
            repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k') := by
      have hbody : ∀ u : H.Node ⟨k + 1, Nat.lt_succ_of_lt hk⟩,
          repairedDriftSigmaCoeff H q τ (k + 1) hk u (τ k1) =
            driftLocalSigmaCoeff N q τ (k + 1) hk (τ k1) +
              (τ k1 : ℝ) * ∑ v ∈ H.children k' u,
                repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k') := fun u ↦ by
        rw [repairedDriftSigmaCoeff_succ]
      simp_rw [hbody, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hcard : Fintype.card (H.Node ⟨k + 1, Nat.lt_succ_of_lt hk⟩) = H.layerCard k1.castSucc :=
        rfl
      have hbi : (∑ u : H.Node ⟨k + 1, Nat.lt_succ_of_lt hk⟩,
            ∑ v ∈ H.children k' u, repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k')) =
          ∑ v : H.Node k'.castSucc, repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k') :=
        sum_children_biUnion_univ H k' _
      rw [hcard, hbi]
    have hfilt :
        Finset.univ.filter (fun n : Fin N ↦ n.val ≤ k + 1) =
          insert k1 (Finset.univ.filter (fun n : Fin N ↦ n.val ≤ k)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      change n.val ≤ k + 1 ↔ n.val = k + 1 ∨ n.val ≤ k
      omega
    have hk1_notin : k1 ∉ Finset.univ.filter (fun n : Fin N ↦ n.val ≤ k) := by simp [k1]
    rw [hsplit_u, ih, hfilt, Finset.sum_insert hk1_notin, suffixSteps_self, Nat.cast_one, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    rw [suffixSteps_succ_right τ (Nat.succ_le_succ hn) hk, Nat.cast_mul]
    dsimp only [k1]; ring

/-- Exact upper bound (equality) on `repairedRoundDriftSigmaCoeff` in terms of `H.totalDevices`,
`totalLocalSteps τ`, and `rateErrorBracket H q τ`. -/
theorem repairedRoundDriftSigmaCoeff_le {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (hN : 0 < N) :
    repairedRoundDriftSigmaCoeff H q τ hN ≤
      2 * (1 + 2 * (N : ℝ)) * (H.totalDevices : ℝ) * (totalLocalSteps τ : ℝ) *
        rateErrorBracket H q τ := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hsum_top := sum_nodes_repairedDriftSigmaCoeff H q τ kTop.val kTop.isLt
  change (∑ u : H.Node kTop.castSucc,
      repairedDriftSigmaCoeff H q τ kTop.val kTop.isLt u (τ kTop)) =
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val ≤ kTop.val),
      (suffixSteps τ (n.val + 1) (kTop.val + 1) : ℝ) * (H.layerCard n.castSucc : ℝ) *
        driftLocalSigmaCoeff N q τ n.val n.isLt (τ n) at hsum_top
  have hfilt : Finset.univ.filter (fun n : Fin N ↦ n.val ≤ N - 1) = Finset.univ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.le_pred_of_lt n.isLt
  have hsub : kTop.val + 1 = N := Nat.sub_add_cancel hN
  rw [repairedRoundDriftSigmaCoeff_def, children_topCloud]
  change (∑ u : H.Node kTop.castSucc,
    repairedDriftSigmaCoeff H q τ kTop.val kTop.isLt u (τ kTop)) ≤ _
  rw [hsum_top]
  dsimp only [kTop]
  rw [hfilt, hsub, rateErrorBracket_def, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  have htot : prefixSteps τ n.val * τ n * suffixSteps τ (n.val + 1) N = totalLocalSteps τ := by
    rw [← prefixSteps_succ τ n, prefixSteps_mul_suffixSteps_ge τ n]
  have hntot : (H.totalDevices : ℝ) ≠ 0 := H.cast_totalDevices_ne_zero
  rw [driftLocalSigmaCoeff_def]
  split_ifs with hn1
  · have hz : τ n - 1 = 0 := Nat.sub_eq_zero_of_le hn1
    rw [hz, Nat.cast_zero]; ring
  · have hcast : ((suffixSteps τ (n.val + 1) N : ℕ) : ℝ) * (prefixSteps τ n.val : ℝ) *
        (τ n : ℝ) = (totalLocalSteps τ : ℝ) := by
      have h1 : suffixSteps τ (n.val + 1) N * prefixSteps τ n.val * τ n = totalLocalSteps τ := by
        rw [← htot]; ring
      rw [← Nat.cast_mul, ← Nat.cast_mul, h1]
    calc
      (suffixSteps τ (n.val + 1) N : ℝ) * (H.layerCard n.castSucc : ℝ) *
          (4 * (1 + 2 * (N : ℝ)) * quantProd q n.val *
            ((prefixSteps τ n.val : ℝ) ^ 2 * ((τ n : ℝ) * ((τ n - 1 : ℕ) : ℝ) / 2)))
        = 2 * (1 + 2 * (N : ℝ)) * (H.layerCard n.castSucc : ℝ) * ((τ n - 1 : ℕ) : ℝ) *
            quantProd q n.val * (prefixSteps τ n.val : ℝ) *
            ((suffixSteps τ (n.val + 1) N : ℝ) * (prefixSteps τ n.val : ℝ) * (τ n : ℝ)) := by ring
      _ = 2 * (1 + 2 * (N : ℝ)) * (H.layerCard n.castSucc : ℝ) * ((τ n - 1 : ℕ) : ℝ) *
            quantProd q n.val * (prefixSteps τ n.val : ℝ) * (totalLocalSteps τ : ℝ) := by
          rw [hcast]
      _ = 2 * (1 + 2 * (N : ℝ)) * (H.totalDevices : ℝ) * (totalLocalSteps τ : ℝ) *
            (((H.layerCard n.castSucc : ℝ) / (H.totalDevices : ℝ)) * ((τ n - 1 : ℕ) : ℝ) *
              quantProd q n.val * (prefixSteps τ n.val : ℝ)) := by
          field_simp [hntot]

/-- Repaired global step-size condition guaranteeing nonpositivity of the `roundGradSq`
coefficient in `one_round_expected_descent`. -/
def repairedStepSizeCondition {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (L μ : ℝ) (hN : 0 < N) : Prop :=
  0 ≤ μ ∧
    L * μ * (totalLocalSteps τ : ℝ) +
      (L * μ / (H.totalDevices : ℝ)) * repairedCloudVarCoeff H q τ hN +
      L ^ 2 * μ ^ 2 * repairedRoundDriftGradCoeff H q τ hN ≤ 1

theorem repairedStepSizeCondition_def {N : ℕ} (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    (τ : Fin N → ℕ) (L μ : ℝ) (hN : 0 < N) :
    repairedStepSizeCondition H q τ L μ hN =
      (0 ≤ μ ∧
        L * μ * (totalLocalSteps τ : ℝ) +
          (L * μ / (H.totalDevices : ℝ)) * repairedCloudVarCoeff H q τ hN +
          L ^ 2 * μ ^ 2 * repairedRoundDriftGradCoeff H q τ hN ≤ 1) := by rfl

/-- Under unit schedule `∀ n, τ n = 1` and zero quantization `q = 0`, `repairedStepSizeCondition`
reduces to `0 ≤ μ ∧ L * μ ≤ 1`. -/
theorem repairedStepSizeCondition_unit_zero_quant_iff {N : ℕ} (H : Hierarchy.{u} N)
    {τ : Fin N → ℕ} (hτ : ∀ n, τ n = 1) (L μ : ℝ) (hN : 0 < N) :
    repairedStepSizeCondition H (fun _ ↦ 0) τ L μ hN ↔ 0 ≤ μ ∧ L * μ ≤ 1 := by
  have hunit : ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩),
      unitRepairedNodeCoeff H (fun _ ↦ 0) k hk u = 0 := by
    intro k hk u
    induction k with
    | zero =>
      let u₀ : H.Node 0 := u
      change unitRepairedNodeCoeff H (fun _ ↦ 0) 0 hk u₀ = 0
      rw [unitRepairedNodeCoeff_zero, mul_zero]
    | succ k ih =>
      let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
      rw [unitRepairedNodeCoeff_succ]
      simp only [mul_zero, zero_add, add_zero, one_mul]
      exact le_antisymm
        (Finset.sup'_le (H.children_nonempty k' u) _ fun v _ ↦ (ih k'.isLt v).le)
        (by obtain ⟨v₀, hv₀⟩ := H.children_nonempty k' u
            exact (ih k'.isLt v₀).ge.trans (Finset.le_sup' (f := fun v ↦
              unitRepairedNodeCoeff H (fun _ ↦ 0) k k'.isLt v) hv₀))
  have hcloud : repairedCloudVarCoeff H (fun _ ↦ 0) τ hN = 0 := by
    rw [repairedCloudVarCoeff_unit_eq H (fun _ ↦ 0) hτ hN]
    exact le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ (hunit _ _ u).le)
      (by obtain ⟨u₀, _⟩ := Finset.univ_nonempty (α := H.Node _)
          exact (hunit _ _ u₀).ge.trans (Finset.le_sup' _ (Finset.mem_univ u₀)))
  have htot : totalLocalSteps τ = 1 := by
    rw [totalLocalSteps_def]; exact Finset.prod_eq_one fun n _ ↦ hτ n
  rw [repairedStepSizeCondition_def, hcloud, htot, repairedRoundDriftGradCoeff_unit_eq_zero H _ hτ]
  rw [Nat.cast_one, mul_one, mul_zero, add_zero, mul_zero, add_zero]

end DriftCoefficients

end Papers.arxiv_2505_08145
