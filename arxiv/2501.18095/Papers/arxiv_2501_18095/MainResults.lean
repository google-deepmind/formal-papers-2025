module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barron Han, Danil Akhtiamov, Reza Ghane,
   Babak Hassibi, "Robust Mean Estimation With Auxiliary Samples", arXiv:2501.18095 (v2),
   https://arxiv.org/abs/2501.18095v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18095.Formulation
public import Papers.arxiv_2501_18095.MatrixOptimization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Measure-Theoretic Minimax Theorems and Large-`N` Asymptotics

This module establishes the measure-theoretic minimax mean estimation theorems on
`Measure (EuclideanSpace ℝ (Fin d))` under standard Lean axioms for Barron Han, Danil Akhtiamov,
Reza Ghane, and Babak Hassibi, *Robust Mean Estimation With Auxiliary Samples*
(`arXiv:2501.18095v2`), combining the Gelbrich Gaussian and moment reductions from
`Formulation.lean` with the matrix saddle-point and uniqueness theorems from
`MatrixOptimization.lean`.

## Main declarations

- **Unbounded worst-case risk when `A + B ≠ 1` and single-matrix infimum reductions**:
  `homoscedasticWorstCaseRisk*_eq_top_of_add_ne_one`, `worstCaseRisk*_eq_top_of_add_ne_one`,
  `homoscedasticMinimaxRisk*_eq_iInf_one_sub`, `minimaxRisk*_eq_iInf_one_sub`.
- **Homoscedastic minimax theorems, saddle-point attainment, and estimator uniqueness**:
  `isGreatest_normalizedMSE*_homoscedastic`, `homoscedasticWorstCaseRisk*_opt`,
  `homoscedasticMinimaxRisk*_eq`, `homoscedasticWorstCaseRisk*_eq_minimax_iff`.
- **Exact finite-`N` unrestricted minimax theorems, saddle points, and estimator uniqueness**:
  `isGreatest_normalizedMSE*`, `worstCaseRisk*_opt`, `minimaxRisk*_eq`,
  `minimaxRisk*_eq_optRisk*_sub_one`, `homoscedasticMinimaxRisk*_lt_minimaxRisk*`,
  `worstCaseRisk*_eq_minimax_iff`.
- **Large-`N` quantitative `O(1 / N²)` error bounds and asymptotic convergence**:
  `exactAuxPenalty_sub_homAuxPenalty_eq`, `exactOptRisk*_sub_optRisk*_le`,
  `exactOptWeight*_sub_optWeight*_pos`, `optWeight*_lt_exactOptWeight*`,
  `exactOptWeight*_sub_optWeight*_le`, `tendsto_mul_exactOptRisk*_sub_zero`,
  `tendsto_exactOptRisk*_sub_zero`, `tendsto_mul_exactOptWeight*_sub_zero`,
  `tendsto_exactOptWeight*_sub_zero`, `tendsto_mul_minimaxRisk*_toReal_sub_zero`.

## Source correspondence

- `template_isit25.tex` (`arXiv:2501.18095v2`):
  - Section II (`\label{sec:form}`, line 164) and Section IV (`\label{sec:proof}`, line 349):
    large-`N` (`N ≫ 1`) asymptotic approximation `Σ_Z ≈ Σ_X`.
  - Section III:
    closed-form minimax linear estimators and normalized MSE values.
  - Section IV (`\label{sec:proof}`, lines 292–303) and Appendices A–B:
    unboundedness for `A + B ≠ I`, reduction to `B = I - A`, and homoscedastic minimax risk.

## Formalization Notes

- Display equation (7) in `\label{thm: main}` contains an extra `\epsilon^2` factor in the
  denominator term `\epsilon^2 n N`; the exact homoscedastic minimax Frobenius risk derived in
  `\label{eq: second_obj}` is `optRiskFrobenius`.
- For finite `N ≥ 1`, unrestricted maximization over `(P, Q)` with `W₂(P, Q) ≤ ε` yields
  `exactOptRisk*` and `exactOptWeight*` (strictly exceeding `optRisk*` and `optWeight*`), while
  restricting to homoscedastic pairs `Σ_Z = Σ_X` yields `optRisk*`
  and `optWeight*`, with `O(1 / (N (N - 1)))` discrepancy as `N → ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2501_18095

/-! ### 1. Unbounded Worst-Case Risk When `A + B ≠ 1` and Reduction to `B = 1 - A` -/

private lemma momentMSE_eq_bias_add {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) (SX SZ : Matrix (Fin d) (Fin d) ℝ) :
    momentMSE n N A B μX μZ SX SZ =
      ‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
        (n : ℝ)⁻¹ * (Aᵀ * A * SX).trace + (N : ℝ)⁻¹ * (Bᵀ * B * SZ).trace := by
  rw [momentMSE_def]; ring

private lemma bias_sq_le_momentMSE_of_posSemidef {d : ℕ} (n N : ℕ)
    (A B : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    {SX : Matrix (Fin d) (Fin d) ℝ} (hSX : SX.PosSemidef) :
    ‖A.toEuclideanLin μ + B.toEuclideanLin μ - μ‖ ^ 2 ≤ momentMSE n N A B μ μ SX SX := by
  have h0 : 0 ≤ momentMSE n N A B 0 0 SX SX := momentMSE_nonneg n N A B 0 0 hSX hSX
  rw [momentMSE_def, map_zero, map_zero, add_zero, sub_zero, norm_zero, zero_pow two_ne_zero,
    add_zero] at h0
  rw [momentMSE_def]; linarith

private lemma ennreal_eq_top_of_forall_ofReal_le {x : ℝ≥0∞}
    (h : ∀ M : ℝ, ENNReal.ofReal M ≤ x) : x = ⊤ := by
  by_contra hx
  have hle := ENNReal.toReal_mono hx (h (x.toReal + 1))
  rw [ENNReal.toReal_ofReal (by positivity)] at hle; linarith

private lemma iSup_homoscedastic_moment_eq_top_of_add_ne_one {d n N : ℕ}
    {ε δ : ℝ} (hδ : 0 < δ) {Φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hS₀ : ∃ S₀ : Matrix (Fin d) (Fin d) ℝ, S₀.PosSemidef ∧ Φ S₀ = δ ^ 2)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A + B ≠ 1) :
    (⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
      (_ : ‖μX - μZ‖ ^ 2 ≤ ε ^ 2) (_ : δ ^ 2 ≤ Φ SX),
      ENNReal.ofReal (momentMSE n N A B μX μZ SX SX / Φ SX)) = ⊤ := by
  obtain ⟨S₀, hX₀, hΦ₀⟩ := hS₀
  refine ennreal_eq_top_of_forall_ofReal_le fun M ↦ ?_
  obtain ⟨μ, hμ⟩ := exists_norm_bias_sq_gt_of_add_ne_one hAB (M * δ ^ 2)
  have hmse : M * δ ^ 2 ≤ momentMSE n N A B μ μ S₀ S₀ :=
    hμ.le.trans (bias_sq_le_momentMSE_of_posSemidef n N A B μ hX₀)
  have hdiv : M ≤ momentMSE n N A B μ μ S₀ S₀ / Φ S₀ := by
    rw [hΦ₀, le_div_iff₀ (sq_pos_of_pos hδ)]; exact hmse
  have hdiff : ‖μ - μ‖ ^ 2 ≤ ε ^ 2 := by
    rw [sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg ε
  exact (ENNReal.ofReal_le_ofReal hdiv).trans <|
    le_iSup_of_le μ <| le_iSup_of_le μ <| le_iSup_of_le S₀ <|
      le_iSup_of_le hX₀ <| le_iSup_of_le hdiff <| le_iSup_of_le hΦ₀.symm.le le_rfl

private lemma exists_posSemidef_frobeniusNorm_eq {d : ℕ} (hd : 0 < d) {δ : ℝ} :
    ∃ S₀ : Matrix (Fin d) (Fin d) ℝ, S₀.PosSemidef ∧ frobeniusNorm S₀ = δ ^ 2 := by
  obtain ⟨hpsd, hnorm, -⟩ := trace_smul_one_eq_sqrt_dim_mul_frobeniusNorm hd (sq_nonneg δ)
  exact ⟨_, hpsd, by rw [frobeniusNorm_def]; exact hnorm⟩

private lemma exists_posSemidef_trace_eq {d : ℕ} (hd : 0 < d) {δ : ℝ} :
    ∃ S₀ : Matrix (Fin d) (Fin d) ℝ, S₀.PosSemidef ∧ S₀.trace = δ ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨(δ ^ 2 / d) • 1, Matrix.PosSemidef.one.smul (by positivity), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    div_mul_cancel₀ _ hd'.ne']

private lemma exists_posSemidef_spectralNorm_eq {d : ℕ} (hd : 0 < d) {δ : ℝ} :
    ∃ S₀ : Matrix (Fin d) (Fin d) ℝ, S₀.PosSemidef ∧ spectralNorm S₀ = δ ^ 2 := by
  obtain ⟨hpsd, hnorm, -, -⟩ :=
    trace_mul_smul_one_eq_trace_mul_spectralNorm hd (1 : Matrix (Fin d) (Fin d) ℝ) (sq_nonneg δ)
  exact ⟨_, hpsd, by rw [spectralNorm_def]; exact hnorm⟩

private lemma iInf₂_eq_iInf_one_sub_of_add_ne_one_eq_top {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞}
    (htop : ∀ {A B : Matrix (Fin d) (Fin d) ℝ}, A + B ≠ 1 → R A B = ⊤) :
    (⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ), R A B) =
      ⨅ A : Matrix (Fin d) (Fin d) ℝ, R A (1 - A) := by
  refine le_antisymm (iInf_mono fun A ↦ iInf_le _ (1 - A)) (le_iInf₂ fun A B ↦ ?_)
  by_cases hAB : A + B = 1
  · rw [eq_sub_of_add_eq' hAB]; exact iInf_le _ A
  · rw [htop hAB]; exact le_top

/-- When `A + B ≠ 1`, `homoscedasticWorstCaseRiskFrobenius` equals `⊤` (`∞`). -/
theorem homoscedasticWorstCaseRiskFrobenius_eq_top_of_add_ne_one {d n N : ℕ} (hd : 0 < d)
    (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A + B ≠ 1) : homoscedasticWorstCaseRiskFrobenius n N ε δ A B = ⊤ := by
  rw [homoscedasticWorstCaseRiskFrobenius_eq_iSup_moment hn hN hε δ A B]
  exact iSup_homoscedastic_moment_eq_top_of_add_ne_one hδ
    (exists_posSemidef_frobeniusNorm_eq hd) hAB

/-- When `A + B ≠ 1`, `homoscedasticWorstCaseRiskTrace` equals `⊤` (`∞`). -/
theorem homoscedasticWorstCaseRiskTrace_eq_top_of_add_ne_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A + B ≠ 1) : homoscedasticWorstCaseRiskTrace n N ε δ A B = ⊤ := by
  rw [homoscedasticWorstCaseRiskTrace_eq_iSup_moment hn hN hε δ A B]
  exact iSup_homoscedastic_moment_eq_top_of_add_ne_one hδ (exists_posSemidef_trace_eq hd) hAB

/-- When `A + B ≠ 1`, `homoscedasticWorstCaseRiskOp` equals `⊤` (`∞`). -/
theorem homoscedasticWorstCaseRiskOp_eq_top_of_add_ne_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A + B ≠ 1) : homoscedasticWorstCaseRiskOp n N ε δ A B = ⊤ := by
  rw [homoscedasticWorstCaseRiskOp_eq_iSup_moment hn hN hε δ A B]
  exact iSup_homoscedastic_moment_eq_top_of_add_ne_one hδ
    (exists_posSemidef_spectralNorm_eq hd) hAB

/-- When `A + B ≠ 1`, `worstCaseRiskFrobenius` equals `⊤` (`∞`). -/
theorem worstCaseRiskFrobenius_eq_top_of_add_ne_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A + B ≠ 1) : worstCaseRiskFrobenius n N ε δ A B = ⊤ :=
  eq_top_mono (homoscedasticWorstCaseRiskFrobenius_le_worstCaseRiskFrobenius n N ε δ A B)
    (homoscedasticWorstCaseRiskFrobenius_eq_top_of_add_ne_one hd hn hN hε hδ hAB)

/-- When `A + B ≠ 1`, `worstCaseRiskTrace` equals `⊤` (`∞`). -/
theorem worstCaseRiskTrace_eq_top_of_add_ne_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A + B ≠ 1) :
    worstCaseRiskTrace n N ε δ A B = ⊤ :=
  eq_top_mono (homoscedasticWorstCaseRiskTrace_le_worstCaseRiskTrace n N ε δ A B)
    (homoscedasticWorstCaseRiskTrace_eq_top_of_add_ne_one hd hn hN hε hδ hAB)

/-- When `A + B ≠ 1`, `worstCaseRiskOp` equals `⊤` (`∞`). -/
theorem worstCaseRiskOp_eq_top_of_add_ne_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A + B ≠ 1) :
    worstCaseRiskOp n N ε δ A B = ⊤ :=
  eq_top_mono (homoscedasticWorstCaseRiskOp_le_worstCaseRiskOp n N ε δ A B)
    (homoscedasticWorstCaseRiskOp_eq_top_of_add_ne_one hd hn hN hε hδ hAB)

/-- Reduction of `homoscedasticMinimaxRiskFrobenius` to a single-matrix infimum with `B = 1 - A`. -/
theorem homoscedasticMinimaxRiskFrobenius_eq_iInf_one_sub {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskFrobenius d n N ε δ =
      ⨅ A : Matrix (Fin d) (Fin d) ℝ, homoscedasticWorstCaseRiskFrobenius n N ε δ A (1 - A) :=
  (homoscedasticMinimaxRiskFrobenius_def d n N ε δ).trans <|
    iInf₂_eq_iInf_one_sub_of_add_ne_one_eq_top
      (homoscedasticWorstCaseRiskFrobenius_eq_top_of_add_ne_one hd hn hN hε hδ)

/-- Reduction of `homoscedasticMinimaxRiskTrace` to a single-matrix infimum with `B = 1 - A`. -/
theorem homoscedasticMinimaxRiskTrace_eq_iInf_one_sub {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskTrace d n N ε δ =
      ⨅ A : Matrix (Fin d) (Fin d) ℝ, homoscedasticWorstCaseRiskTrace n N ε δ A (1 - A) :=
  (homoscedasticMinimaxRiskTrace_def d n N ε δ).trans <|
    iInf₂_eq_iInf_one_sub_of_add_ne_one_eq_top
      (homoscedasticWorstCaseRiskTrace_eq_top_of_add_ne_one hd hn hN hε hδ)

/-- Reduction of `homoscedasticMinimaxRiskOp` to a single-matrix infimum with `B = 1 - A`. -/
theorem homoscedasticMinimaxRiskOp_eq_iInf_one_sub {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskOp d n N ε δ =
      ⨅ A : Matrix (Fin d) (Fin d) ℝ, homoscedasticWorstCaseRiskOp n N ε δ A (1 - A) :=
  (homoscedasticMinimaxRiskOp_def d n N ε δ).trans <|
    iInf₂_eq_iInf_one_sub_of_add_ne_one_eq_top
      (homoscedasticWorstCaseRiskOp_eq_top_of_add_ne_one hd hn hN hε hδ)

/-- Reduction of `minimaxRiskFrobenius` to a single-matrix infimum with `B = 1 - A`. -/
theorem minimaxRiskFrobenius_eq_iInf_one_sub {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    minimaxRiskFrobenius d n N ε δ =
      ⨅ A : Matrix (Fin d) (Fin d) ℝ, worstCaseRiskFrobenius n N ε δ A (1 - A) :=
  (minimaxRiskFrobenius_def d n N ε δ).trans <|
    iInf₂_eq_iInf_one_sub_of_add_ne_one_eq_top
      (worstCaseRiskFrobenius_eq_top_of_add_ne_one hd hn hN hε hδ)

/-- Reduction of `minimaxRiskTrace` to a single-matrix infimum with `B = 1 - A`. -/
theorem minimaxRiskTrace_eq_iInf_one_sub {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    minimaxRiskTrace d n N ε δ =
      ⨅ A : Matrix (Fin d) (Fin d) ℝ, worstCaseRiskTrace n N ε δ A (1 - A) :=
  (minimaxRiskTrace_def d n N ε δ).trans <|
    iInf₂_eq_iInf_one_sub_of_add_ne_one_eq_top
      (worstCaseRiskTrace_eq_top_of_add_ne_one hd hn hN hε hδ)

/-- Reduction of `minimaxRiskOp` to a single-matrix infimum with `B = 1 - A`. -/
theorem minimaxRiskOp_eq_iInf_one_sub {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    minimaxRiskOp d n N ε δ =
      ⨅ A : Matrix (Fin d) (Fin d) ℝ, worstCaseRiskOp n N ε δ A (1 - A) :=
  (minimaxRiskOp_def d n N ε δ).trans <|
    iInf₂_eq_iInf_one_sub_of_add_ne_one_eq_top
      (worstCaseRiskOp_eq_top_of_add_ne_one hd hn hN hε hδ)

/-! ### 2. Homoscedastic Minimax Theorems, Saddle Points, and Uniqueness -/

private lemma homoscedastic_set_eq {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ)
    {Feas : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → Prop}
    {mse : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ}
    {Φ Φ' : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hFeas : ∀ P Q, Feas P Q ↔
      (IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P)) ∧
        TauCeti.covMatrix Q = TauCeti.covMatrix P)
    (hmse : ∀ P Q, mse P Q =
      estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P))
    (hΦ : ∀ S, Φ S = Φ' S) :
    { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)), Feas P Q ∧ y = mse P Q } =
    { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
        S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ Φ' S₁ ∧
        y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) / Φ' S₁ } := by
  ext y; constructor
  · rintro ⟨P, Q, hF, rfl⟩
    obtain ⟨⟨hpair, hδP⟩, hcov⟩ := (hFeas P Q).mp hF
    have hp := isFeasiblePair_iff.mp hpair
    let _ := hp.1; let _ := hp.2.1
    have hmemP := hp.2.2.1; have hmemQ := hp.2.2.2.1
    have hSX := TauCeti.posSemidef_covMatrix P hmemP
    have hG := isFeasiblePair_multivariateGaussian_of_isFeasiblePair hpair
    rw [hcov, isFeasiblePair_multivariateGaussian_iff hε hSX hSX,
      gaussianWassersteinSq_same_cov _ _ hSX] at hG
    refine ⟨∫ x, x ∂P, ∫ z, z ∂Q, TauCeti.covMatrix P, hSX, hG, hΦ _ ▸ hδP, ?_⟩
    rw [hmse, estimatorMSE_linearEstimator_eq_momentMSE hn hN A B hmemP hmemQ, hcov,
      momentMSE_eq_bias_add, hΦ]
  · rintro ⟨μX, μZ, S₁, hX, hμ, hδ1, rfl⟩
    let P := multivariateGaussian μX S₁; let Q := multivariateGaussian μZ S₁
    have hpair : IsFeasiblePair ε P Q :=
      (isFeasiblePair_multivariateGaussian_iff hε hX hX).mpr
        ((gaussianWassersteinSq_same_cov μX μZ hX).trans_le hμ)
    have hcovP : TauCeti.covMatrix P = S₁ :=
      TauCeti.Probability.covMatrix_multivariateGaussian μX hX
    have hcovQ : TauCeti.covMatrix Q = S₁ :=
      TauCeti.Probability.covMatrix_multivariateGaussian μZ hX
    refine ⟨P, Q, (hFeas P Q).mpr ⟨⟨hpair, hcovP ▸ hΦ S₁ ▸ hδ1⟩, hcovQ.trans hcovP.symm⟩, ?_⟩
    rw [hmse, estimatorMSE_linearEstimator_eq_momentMSE hn hN A B IsGaussian.memLp_two_id
      IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian, hcovP, hcovQ, momentMSE_eq_bias_add, hΦ]

private lemma unrestricted_set_eq {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ)
    {Feas : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → Prop}
    {mse : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ}
    {Φ Φ' : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hFeas : ∀ P Q, Feas P Q ↔ IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P))
    (hmse : ∀ P Q, mse P Q =
      estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P))
    (hΦ : ∀ S, Φ S = Φ' S) :
    { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)), Feas P Q ∧ y = mse P Q } =
    { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
        S₁.PosSemidef ∧ S₂.PosSemidef ∧
        TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ Φ' S₁ ∧
        y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) / Φ' S₁ } := by
  ext y; constructor
  · rintro ⟨P, Q, hF, rfl⟩
    obtain ⟨hpair, hδP⟩ := (hFeas P Q).mp hF
    have hp := isFeasiblePair_iff.mp hpair
    let _ := hp.1; let _ := hp.2.1
    have hmemP := hp.2.2.1; have hmemQ := hp.2.2.2.1
    have hSX := TauCeti.posSemidef_covMatrix P hmemP
    have hSZ := TauCeti.posSemidef_covMatrix Q hmemQ
    have hG := (isFeasiblePair_multivariateGaussian_iff hε hSX hSZ).mp
      (isFeasiblePair_multivariateGaussian_of_isFeasiblePair hpair)
    refine ⟨∫ x, x ∂P, ∫ z, z ∂Q, TauCeti.covMatrix P, TauCeti.covMatrix Q,
      hSX, hSZ, hG, hΦ _ ▸ hδP, ?_⟩
    rw [hmse, estimatorMSE_linearEstimator_eq_momentMSE hn hN A B hmemP hmemQ,
      momentMSE_eq_bias_add, hΦ]
  · rintro ⟨μX, μZ, S₁, S₂, hX, hZ, hbw, hδ1, rfl⟩
    let P := multivariateGaussian μX S₁; let Q := multivariateGaussian μZ S₂
    have hpair : IsFeasiblePair ε P Q :=
      (isFeasiblePair_multivariateGaussian_iff hε hX hZ).mpr hbw
    have hcovP : TauCeti.covMatrix P = S₁ :=
      TauCeti.Probability.covMatrix_multivariateGaussian μX hX
    refine ⟨P, Q, (hFeas P Q).mpr ⟨hpair, hcovP ▸ hΦ S₁ ▸ hδ1⟩, ?_⟩
    rw [hmse, estimatorMSE_linearEstimator_eq_momentMSE hn hN A B IsGaussian.memLp_two_id
      IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian, hcovP,
      TauCeti.Probability.covMatrix_multivariateGaussian μZ hZ, momentMSE_eq_bias_add, hΦ]

private lemma iSup_ofReal_eq_of_isGreatest {α : Type*} {Feas : α → α → Prop}
    {mse : α → α → ℝ} {r : ℝ}
    (hg : IsGreatest { y : ℝ | ∃ P Q : α, Feas P Q ∧ y = mse P Q } r) :
    (⨆ (P : α) (Q : α) (_ : Feas P Q), ENNReal.ofReal (mse P Q)) = ENNReal.ofReal r := by
  refine le_antisymm (iSup₂_le fun P Q ↦ iSup_le fun hPQ ↦ ?_) ?_
  · exact ENNReal.ofReal_le_ofReal (hg.2 ⟨P, Q, hPQ, rfl⟩)
  · obtain ⟨P, Q, hPQ, rfl⟩ := hg.1
    exact le_iSup_of_le P <| le_iSup_of_le Q <| le_iSup_of_le hPQ le_rfl

private lemma lt_iSup_ofReal_of_exists_mem_gt {α : Type*} {Feas : α → α → Prop}
    {mse : α → α → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hgt : ∃ y ∈ { y : ℝ | ∃ P Q : α, Feas P Q ∧ y = mse P Q }, r < y) :
    ENNReal.ofReal r < ⨆ (P : α) (Q : α) (_ : Feas P Q), ENNReal.ofReal (mse P Q) := by
  obtain ⟨_, ⟨P, Q, hPQ, rfl⟩, hlt⟩ := hgt
  exact ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hlt)).mpr hlt).trans_le
    (le_iSup_of_le P <| le_iSup_of_le Q <| le_iSup_of_le hPQ le_rfl)

private lemma lt_homoscedastic_gen {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) {r : ℝ} (hr : 0 ≤ r) {A B : Matrix (Fin d) (Fin d) ℝ}
    {Feas : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → Prop}
    {mse : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ}
    {Φ Φ' : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hFeas : ∀ P Q, Feas P Q ↔
      (IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P)) ∧
        TauCeti.covMatrix Q = TauCeti.covMatrix P)
    (hmse : ∀ P Q, mse P Q =
      estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P))
    (hΦ : ∀ S, Φ S = Φ' S)
    (hex : ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ Φ' S₁ ∧
      r < (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
        (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) / Φ' S₁) :
    ENNReal.ofReal r <
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : Feas P Q), ENNReal.ofReal (mse P Q) := by
  refine lt_iSup_ofReal_of_exists_mem_gt hr ?_
  rw [homoscedastic_set_eq hn hN hε δ A B hFeas hmse hΦ]
  obtain ⟨μX, μZ, S₁, hX, hμ, hν, hgt⟩ := hex
  exact ⟨_, ⟨μX, μZ, S₁, hX, hμ, hν, rfl⟩, hgt⟩

private lemma lt_unrestricted_gen {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) {r : ℝ} (hr : 0 ≤ r) {A B : Matrix (Fin d) (Fin d) ℝ}
    {Feas : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → Prop}
    {mse : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ}
    {Φ Φ' : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hFeas : ∀ P Q, Feas P Q ↔ IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P))
    (hmse : ∀ P Q, mse P Q =
      estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P))
    (hΦ : ∀ S, Φ S = Φ' S)
    (hex : ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ Φ' S₁ ∧
      r < (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
        (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) / Φ' S₁) :
    ENNReal.ofReal r <
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : Feas P Q), ENNReal.ofReal (mse P Q) := by
  refine lt_iSup_ofReal_of_exists_mem_gt hr ?_
  rw [unrestricted_set_eq hn hN hε δ A B hFeas hmse hΦ]
  obtain ⟨μX, μZ, S₁, S₂, hX, hZ, hw, hν, hgt⟩ := hex
  exact ⟨_, ⟨μX, μZ, S₁, S₂, hX, hZ, hw, hν, rfl⟩, hgt⟩

private lemma minimax_eq_and_unique_of_opt_and_lt {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞}
    {sOpt : ℝ} {r M : ℝ≥0∞} (hMdef : M = ⨅ (A) (B), W A B) (hopt : W (sOpt • 1) (1 - sOpt • 1) = r)
    (hlt : ∀ {A B : Matrix (Fin d) (Fin d) ℝ}, (A, B) ≠ (sOpt • 1, 1 - sOpt • 1) → r < W A B) :
    M = r ∧ ∀ A B : Matrix (Fin d) (Fin d) ℝ, W A B = M ↔ A = sOpt • 1 ∧ B = 1 - A := by
  have hM : M = r := by
    rw [hMdef]
    refine le_antisymm ((iInf₂_le (sOpt • 1) (1 - sOpt • 1)).trans_eq hopt) (le_iInf₂ fun A B ↦ ?_)
    by_cases hAB : (A, B) = (sOpt • 1, 1 - sOpt • 1)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hAB; exact hopt.ge
    · exact (hlt hAB).le
  refine ⟨hM, fun A B ↦ ?_⟩
  rw [hM]
  refine ⟨fun heq ↦ ?_, fun ⟨hA, hB⟩ ↦ by rw [hB, hA, hopt]⟩
  by_contra hne
  have hAB : (A, B) ≠ (sOpt • 1, 1 - sOpt • 1) := fun h ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; exact hne ⟨rfl, rfl⟩
  exact (hlt hAB).ne' heq

/-- **Measure-level homoscedastic Frobenius saddle-point attainment** at
`A = optWeightFrobenius d n N ε δ • 1`, `B = 1 - A`. -/
theorem isGreatest_normalizedMSEFrobenius_homoscedastic {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest
      { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)),
          IsHomoscedasticFeasibleFrobenius ε δ P Q ∧
            y = normalizedMSEFrobenius n N (optWeightFrobenius d n N ε δ • 1)
              (1 - optWeightFrobenius d n N ε δ • 1) P Q }
      (optRiskFrobenius d n N ε δ) := by
  rw [homoscedastic_set_eq hn hN hε.le δ _ _
    (fun _ _ ↦ by simp only [isHomoscedasticFeasibleFrobenius_iff, isFeasibleFrobenius_iff])
    (normalizedMSEFrobenius_def n N _ _) frobeniusNorm_def]
  exact isGreatest_homoscedastic_frobenius hd hn hN hε hδ

/-- **Measure-level homoscedastic trace saddle-point attainment** at
`A = optWeightTrace n N ε δ • 1`, `B = 1 - A`. -/
theorem isGreatest_normalizedMSETrace_homoscedastic {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest
      { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)),
          IsHomoscedasticFeasibleTrace ε δ P Q ∧
            y = normalizedMSETrace n N (optWeightTrace n N ε δ • 1)
              (1 - optWeightTrace n N ε δ • 1) P Q }
      (optRiskTrace n N ε δ) := by
  rw [homoscedastic_set_eq hn hN hε.le δ _ _
    (fun _ _ ↦ by simp only [isHomoscedasticFeasibleTrace_iff, isFeasibleTrace_iff])
    (normalizedMSETrace_def n N _ _) (fun _ ↦ rfl)]
  exact isGreatest_homoscedastic_trace hd hn hN hε hδ

/-- **Measure-level homoscedastic operator-norm saddle-point attainment** at
`A = optWeightOp d n N ε δ • 1`, `B = 1 - A`. -/
theorem isGreatest_normalizedMSEOp_homoscedastic {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest
      { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)),
          IsHomoscedasticFeasibleOp ε δ P Q ∧
            y = normalizedMSEOp n N (optWeightOp d n N ε δ • 1)
              (1 - optWeightOp d n N ε δ • 1) P Q }
      (optRiskOp d n N ε δ) := by
  rw [homoscedastic_set_eq hn hN hε.le δ _ _
    (fun _ _ ↦ by simp only [isHomoscedasticFeasibleOp_iff, isFeasibleOp_iff])
    (normalizedMSEOp_def n N _ _) spectralNorm_def]
  exact isGreatest_homoscedastic_op hd hn hN hε hδ

/-- Worst-case homoscedastic Frobenius risk at the optimal linear estimator. -/
theorem homoscedasticWorstCaseRiskFrobenius_opt {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticWorstCaseRiskFrobenius (d := d) n N ε δ (optWeightFrobenius d n N ε δ • 1)
      (1 - optWeightFrobenius d n N ε δ • 1) = ENNReal.ofReal (optRiskFrobenius d n N ε δ) := by
  rw [homoscedasticWorstCaseRiskFrobenius_def]
  exact iSup_ofReal_eq_of_isGreatest
    (isGreatest_normalizedMSEFrobenius_homoscedastic hd hn hN hε hδ)

/-- Worst-case homoscedastic trace risk at the optimal linear estimator. -/
theorem homoscedasticWorstCaseRiskTrace_opt {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticWorstCaseRiskTrace (d := d) n N ε δ (optWeightTrace n N ε δ • 1)
      (1 - optWeightTrace n N ε δ • 1) = ENNReal.ofReal (optRiskTrace n N ε δ) := by
  rw [homoscedasticWorstCaseRiskTrace_def]
  exact iSup_ofReal_eq_of_isGreatest (isGreatest_normalizedMSETrace_homoscedastic hd hn hN hε hδ)

/-- Worst-case homoscedastic operator-norm risk at the optimal linear estimator. -/
theorem homoscedasticWorstCaseRiskOp_opt {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticWorstCaseRiskOp (d := d) n N ε δ (optWeightOp d n N ε δ • 1)
      (1 - optWeightOp d n N ε δ • 1) = ENNReal.ofReal (optRiskOp d n N ε δ) := by
  rw [homoscedasticWorstCaseRiskOp_def]
  exact iSup_ofReal_eq_of_isGreatest (isGreatest_normalizedMSEOp_homoscedastic hd hn hN hε hδ)

private lemma homoscedasticFrobenius_core {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskFrobenius d n N ε δ = ENNReal.ofReal (optRiskFrobenius d n N ε δ) ∧
      ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        homoscedasticWorstCaseRiskFrobenius n N ε δ A B =
          homoscedasticMinimaxRiskFrobenius d n N ε δ ↔
          A = optWeightFrobenius d n N ε δ • 1 ∧ B = 1 - A :=
  minimax_eq_and_unique_of_opt_and_lt (homoscedasticMinimaxRiskFrobenius_def d n N ε δ)
    (homoscedasticWorstCaseRiskFrobenius_opt hd hn hN hε hδ) fun {A B} hAB ↦ by
      rw [homoscedasticWorstCaseRiskFrobenius_def]
      exact lt_homoscedastic_gen hn hN hε.le δ (optRiskFrobenius_pos hd hn hN hε hδ).le
        (fun _ _ ↦ by simp only [isHomoscedasticFeasibleFrobenius_iff, isFeasibleFrobenius_iff])
        (normalizedMSEFrobenius_def n N A B) frobeniusNorm_def
        (exists_homoscedastic_pair_gt_optRiskFrobenius hd hn hN hε hδ hAB)

private lemma homoscedasticTrace_core {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskTrace d n N ε δ = ENNReal.ofReal (optRiskTrace n N ε δ) ∧
      ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        homoscedasticWorstCaseRiskTrace n N ε δ A B = homoscedasticMinimaxRiskTrace d n N ε δ ↔
          A = optWeightTrace n N ε δ • 1 ∧ B = 1 - A :=
  minimax_eq_and_unique_of_opt_and_lt (homoscedasticMinimaxRiskTrace_def d n N ε δ)
    (homoscedasticWorstCaseRiskTrace_opt hd hn hN hε hδ) fun {A B} hAB ↦ by
      rw [homoscedasticWorstCaseRiskTrace_def]
      exact lt_homoscedastic_gen hn hN hε.le δ (optRiskTrace_pos hn hN hε hδ).le
        (fun _ _ ↦ by simp only [isHomoscedasticFeasibleTrace_iff, isFeasibleTrace_iff])
        (normalizedMSETrace_def n N A B) (fun _ ↦ rfl)
        (exists_homoscedastic_pair_gt_optRiskTrace hd hn hN hε hδ hAB)

private lemma homoscedasticOp_core {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskOp d n N ε δ = ENNReal.ofReal (optRiskOp d n N ε δ) ∧
      ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        homoscedasticWorstCaseRiskOp n N ε δ A B = homoscedasticMinimaxRiskOp d n N ε δ ↔
          A = optWeightOp d n N ε δ • 1 ∧ B = 1 - A :=
  minimax_eq_and_unique_of_opt_and_lt (homoscedasticMinimaxRiskOp_def d n N ε δ)
    (homoscedasticWorstCaseRiskOp_opt hd hn hN hε hδ) fun {A B} hAB ↦ by
      rw [homoscedasticWorstCaseRiskOp_def]
      exact lt_homoscedastic_gen hn hN hε.le δ (optRiskOp_pos hd hn hN hε hδ).le
        (fun _ _ ↦ by simp only [isHomoscedasticFeasibleOp_iff, isFeasibleOp_iff])
        (normalizedMSEOp_def n N A B) spectralNorm_def
        (exists_homoscedastic_pair_gt_optRiskOp hd hn hN hε hδ hAB)

/-- **Homoscedastic minimax Frobenius risk** (`Σ_Z = Σ_X`). -/
theorem homoscedasticMinimaxRiskFrobenius_eq {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskFrobenius d n N ε δ = ENNReal.ofReal (optRiskFrobenius d n N ε δ) :=
  (homoscedasticFrobenius_core hd hn hN hε hδ).1

/-- **Homoscedastic minimax trace risk** (`Σ_Z = Σ_X`). -/
theorem homoscedasticMinimaxRiskTrace_eq {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskTrace d n N ε δ = ENNReal.ofReal (optRiskTrace n N ε δ) :=
  (homoscedasticTrace_core hd hn hN hε hδ).1

/-- **Homoscedastic minimax operator-norm risk** (`Σ_Z = Σ_X`). -/
theorem homoscedasticMinimaxRiskOp_eq {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskOp d n N ε δ = ENNReal.ofReal (optRiskOp d n N ε δ) :=
  (homoscedasticOp_core hd hn hN hε hδ).1

/-- **Uniqueness of the optimal homoscedastic Frobenius linear estimator** over all `(A, B)`. -/
theorem homoscedasticWorstCaseRiskFrobenius_eq_minimax_iff {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} :
    homoscedasticWorstCaseRiskFrobenius n N ε δ A B =
        homoscedasticMinimaxRiskFrobenius d n N ε δ ↔
      A = optWeightFrobenius d n N ε δ • 1 ∧ B = 1 - A :=
  (homoscedasticFrobenius_core hd hn hN hε hδ).2 A B

/-- **Uniqueness of the optimal homoscedastic trace linear estimator** over all `(A, B)`. -/
theorem homoscedasticWorstCaseRiskTrace_eq_minimax_iff {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} :
    homoscedasticWorstCaseRiskTrace n N ε δ A B = homoscedasticMinimaxRiskTrace d n N ε δ ↔
      A = optWeightTrace n N ε δ • 1 ∧ B = 1 - A :=
  (homoscedasticTrace_core hd hn hN hε hδ).2 A B

/-- **Uniqueness of the optimal homoscedastic operator-norm linear estimator** over all `(A, B)`. -/
theorem homoscedasticWorstCaseRiskOp_eq_minimax_iff {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} :
    homoscedasticWorstCaseRiskOp n N ε δ A B = homoscedasticMinimaxRiskOp d n N ε δ ↔
      A = optWeightOp d n N ε δ • 1 ∧ B = 1 - A :=
  (homoscedasticOp_core hd hn hN hε hδ).2 A B

/-! ### 3. Exact Finite-`N` Unrestricted Minimax Theorems, Saddle Points, and Uniqueness -/

/-- **Measure-level unrestricted Frobenius saddle-point attainment** at
`A = exactOptWeightFrobenius d n N ε δ • 1`, `B = 1 - A`. -/
theorem isGreatest_normalizedMSEFrobenius {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest
      { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)), IsFeasibleFrobenius ε δ P Q ∧
          y = normalizedMSEFrobenius n N (exactOptWeightFrobenius d n N ε δ • 1)
            (1 - exactOptWeightFrobenius d n N ε δ • 1) P Q }
      (exactOptRiskFrobenius d n N ε δ) := by
  rw [unrestricted_set_eq hn hN hε.le δ _ _ (fun _ _ ↦ isFeasibleFrobenius_iff)
    (normalizedMSEFrobenius_def n N _ _) frobeniusNorm_def]
  exact isGreatest_unrestricted_frobenius hd hn hN hε hδ

/-- **Measure-level unrestricted trace saddle-point attainment** at
`A = exactOptWeightTrace n N ε δ • 1`, `B = 1 - A`. -/
theorem isGreatest_normalizedMSETrace {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest
      { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)), IsFeasibleTrace ε δ P Q ∧
          y = normalizedMSETrace n N (exactOptWeightTrace n N ε δ • 1)
            (1 - exactOptWeightTrace n N ε δ • 1) P Q }
      (exactOptRiskTrace n N ε δ) := by
  rw [unrestricted_set_eq hn hN hε.le δ _ _ (fun _ _ ↦ isFeasibleTrace_iff)
    (normalizedMSETrace_def n N _ _) (fun _ ↦ rfl)]
  exact isGreatest_unrestricted_trace hd hn hN hε hδ

/-- **Measure-level unrestricted operator-norm saddle-point attainment** at
`A = exactOptWeightOp d n N ε δ • 1`, `B = 1 - A`. -/
theorem isGreatest_normalizedMSEOp {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest
      { y : ℝ | ∃ P Q : Measure (EuclideanSpace ℝ (Fin d)), IsFeasibleOp ε δ P Q ∧
          y = normalizedMSEOp n N (exactOptWeightOp d n N ε δ • 1)
            (1 - exactOptWeightOp d n N ε δ • 1) P Q }
      (exactOptRiskOp d n N ε δ) := by
  rw [unrestricted_set_eq hn hN hε.le δ _ _ (fun _ _ ↦ isFeasibleOp_iff)
    (normalizedMSEOp_def n N _ _) spectralNorm_def]
  exact isGreatest_unrestricted_op hd hn hN hε hδ

/-- Worst-case unrestricted Frobenius risk at the exact optimal linear estimator. -/
theorem worstCaseRiskFrobenius_opt {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    worstCaseRiskFrobenius (d := d) n N ε δ (exactOptWeightFrobenius d n N ε δ • 1)
      (1 - exactOptWeightFrobenius d n N ε δ • 1) =
      ENNReal.ofReal (exactOptRiskFrobenius d n N ε δ) :=
  (worstCaseRiskFrobenius_def n N ε δ _ _).trans <|
    iSup_ofReal_eq_of_isGreatest (isGreatest_normalizedMSEFrobenius hd hn hN hε hδ)

/-- Worst-case unrestricted trace risk at the exact optimal linear estimator. -/
theorem worstCaseRiskTrace_opt {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    worstCaseRiskTrace (d := d) n N ε δ (exactOptWeightTrace n N ε δ • 1)
      (1 - exactOptWeightTrace n N ε δ • 1) = ENNReal.ofReal (exactOptRiskTrace n N ε δ) :=
  (worstCaseRiskTrace_def n N ε δ _ _).trans <|
    iSup_ofReal_eq_of_isGreatest (isGreatest_normalizedMSETrace hd hn hN hε hδ)

/-- Worst-case unrestricted operator-norm risk at the exact optimal linear estimator. -/
theorem worstCaseRiskOp_opt {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    worstCaseRiskOp (d := d) n N ε δ (exactOptWeightOp d n N ε δ • 1)
      (1 - exactOptWeightOp d n N ε δ • 1) = ENNReal.ofReal (exactOptRiskOp d n N ε δ) :=
  (worstCaseRiskOp_def n N ε δ _ _).trans <|
    iSup_ofReal_eq_of_isGreatest (isGreatest_normalizedMSEOp hd hn hN hε hδ)

private lemma unrestrictedFrobenius_core {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    minimaxRiskFrobenius d n N ε δ = ENNReal.ofReal (exactOptRiskFrobenius d n N ε δ) ∧
      ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        worstCaseRiskFrobenius n N ε δ A B = minimaxRiskFrobenius d n N ε δ ↔
          A = exactOptWeightFrobenius d n N ε δ • 1 ∧ B = 1 - A :=
  minimax_eq_and_unique_of_opt_and_lt (minimaxRiskFrobenius_def d n N ε δ)
    (worstCaseRiskFrobenius_opt hd hn hN hε hδ) fun {A B} hAB ↦ by
      rw [worstCaseRiskFrobenius_def]
      exact lt_unrestricted_gen hn hN hε.le δ (exactOptRiskFrobenius_pos hd hn hN hε hδ).le
        (fun _ _ ↦ isFeasibleFrobenius_iff) (normalizedMSEFrobenius_def n N A B) frobeniusNorm_def
        (exists_unrestricted_pair_gt_exactOptRiskFrobenius hd hn hN hε hδ hAB)

private lemma unrestrictedTrace_core {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    minimaxRiskTrace d n N ε δ = ENNReal.ofReal (exactOptRiskTrace n N ε δ) ∧
      ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        worstCaseRiskTrace n N ε δ A B = minimaxRiskTrace d n N ε δ ↔
          A = exactOptWeightTrace n N ε δ • 1 ∧ B = 1 - A :=
  minimax_eq_and_unique_of_opt_and_lt (minimaxRiskTrace_def d n N ε δ)
    (worstCaseRiskTrace_opt hd hn hN hε hδ) fun {A B} hAB ↦ by
      rw [worstCaseRiskTrace_def]
      exact lt_unrestricted_gen hn hN hε.le δ (exactOptRiskTrace_pos hn hN hε hδ).le
        (fun _ _ ↦ isFeasibleTrace_iff) (normalizedMSETrace_def n N A B) (fun _ ↦ rfl)
        (exists_unrestricted_pair_gt_exactOptRiskTrace hd hn hN hε hδ hAB)

private lemma unrestrictedOp_core {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    minimaxRiskOp d n N ε δ = ENNReal.ofReal (exactOptRiskOp d n N ε δ) ∧
      ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        worstCaseRiskOp n N ε δ A B = minimaxRiskOp d n N ε δ ↔
          A = exactOptWeightOp d n N ε δ • 1 ∧ B = 1 - A :=
  minimax_eq_and_unique_of_opt_and_lt (minimaxRiskOp_def d n N ε δ)
    (worstCaseRiskOp_opt hd hn hN hε hδ) fun {A B} hAB ↦ by
      rw [worstCaseRiskOp_def]
      exact lt_unrestricted_gen hn hN hε.le δ (exactOptRiskOp_pos hd hn hN hε hδ).le
        (fun _ _ ↦ isFeasibleOp_iff) (normalizedMSEOp_def n N A B) spectralNorm_def
        (exists_unrestricted_pair_gt_exactOptRiskOp hd hn hN hε hδ hAB)

/-- **Exact finite-`N` unrestricted minimax Frobenius risk**. -/
theorem minimaxRiskFrobenius_eq {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    minimaxRiskFrobenius d n N ε δ = ENNReal.ofReal (exactOptRiskFrobenius d n N ε δ) :=
  (unrestrictedFrobenius_core hd hn hN hε hδ).1

/-- **Exact finite-`N` unrestricted minimax trace risk**. -/
theorem minimaxRiskTrace_eq {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    minimaxRiskTrace d n N ε δ = ENNReal.ofReal (exactOptRiskTrace n N ε δ) :=
  (unrestrictedTrace_core hd hn hN hε hδ).1

/-- **Exact finite-`N` unrestricted minimax operator-norm risk**. -/
theorem minimaxRiskOp_eq {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    minimaxRiskOp d n N ε δ = ENNReal.ofReal (exactOptRiskOp d n N ε δ) :=
  (unrestrictedOp_core hd hn hN hε hδ).1

/-- Interior-regime reduction of `minimaxRiskFrobenius` to `N - 1` auxiliary samples. -/
theorem minimaxRiskFrobenius_eq_optRiskFrobenius_sub_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 2 ≤ N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt (Real.sqrt d) * δ ≤ ((N : ℝ) - 1) * ε) :
    minimaxRiskFrobenius d n N ε δ = ENNReal.ofReal (optRiskFrobenius d n (N - 1) ε δ) := by
  rw [minimaxRiskFrobenius_eq hd hn (by omega) hε hδ,
    exactOptRiskFrobenius_eq_optRiskFrobenius_sub_one hd hn hN hε hδ hreg]

/-- Interior-regime reduction of `minimaxRiskTrace` to `N - 1` auxiliary samples. -/
theorem minimaxRiskTrace_eq_optRiskTrace_sub_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 2 ≤ N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hreg : δ ≤ ((N : ℝ) - 1) * ε) :
    minimaxRiskTrace d n N ε δ = ENNReal.ofReal (optRiskTrace n (N - 1) ε δ) := by
  rw [minimaxRiskTrace_eq hd hn (by omega) hε hδ,
    exactOptRiskTrace_eq_optRiskTrace_sub_one hn hN hε hδ hreg]

/-- Interior-regime reduction of `minimaxRiskOp` to `N - 1` auxiliary samples. -/
theorem minimaxRiskOp_eq_optRiskOp_sub_one {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 2 ≤ N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt d * δ ≤ ((N : ℝ) - 1) * ε) :
    minimaxRiskOp d n N ε δ = ENNReal.ofReal (optRiskOp d n (N - 1) ε δ) := by
  rw [minimaxRiskOp_eq hd hn (by omega) hε hδ,
    exactOptRiskOp_eq_optRiskOp_sub_one hd hn hN hε hδ hreg]

/-- Strict finite-`N` gap `homoscedasticMinimaxRiskFrobenius < minimaxRiskFrobenius`. -/
theorem homoscedasticMinimaxRiskFrobenius_lt_minimaxRiskFrobenius {d n N : ℕ} (hd : 0 < d)
    (hn : 0 < n) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskFrobenius d n N ε δ < minimaxRiskFrobenius d n N ε δ := by
  rw [homoscedasticMinimaxRiskFrobenius_eq hd hn hN hε hδ, minimaxRiskFrobenius_eq hd hn hN hε hδ,
    ENNReal.ofReal_lt_ofReal_iff (exactOptRiskFrobenius_pos hd hn hN hε hδ)]
  exact optRiskFrobenius_lt_exactOptRiskFrobenius hd hn hN hε hδ

/-- Strict finite-`N` gap `homoscedasticMinimaxRiskTrace < minimaxRiskTrace`. -/
theorem homoscedasticMinimaxRiskTrace_lt_minimaxRiskTrace {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskTrace d n N ε δ < minimaxRiskTrace d n N ε δ := by
  rw [homoscedasticMinimaxRiskTrace_eq hd hn hN hε hδ, minimaxRiskTrace_eq hd hn hN hε hδ,
    ENNReal.ofReal_lt_ofReal_iff (exactOptRiskTrace_pos hn hN hε hδ)]
  exact optRiskTrace_lt_exactOptRiskTrace hn hN hε hδ

/-- Strict finite-`N` gap `homoscedasticMinimaxRiskOp < minimaxRiskOp`. -/
theorem homoscedasticMinimaxRiskOp_lt_minimaxRiskOp {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    homoscedasticMinimaxRiskOp d n N ε δ < minimaxRiskOp d n N ε δ := by
  rw [homoscedasticMinimaxRiskOp_eq hd hn hN hε hδ, minimaxRiskOp_eq hd hn hN hε hδ,
    ENNReal.ofReal_lt_ofReal_iff (exactOptRiskOp_pos hd hn hN hε hδ)]
  exact optRiskOp_lt_exactOptRiskOp hd hn hN hε hδ

/-- **Uniqueness of the exact optimal unrestricted Frobenius linear estimator** over `(A, B)`. -/
theorem worstCaseRiskFrobenius_eq_minimax_iff {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} :
    worstCaseRiskFrobenius n N ε δ A B = minimaxRiskFrobenius d n N ε δ ↔
      A = exactOptWeightFrobenius d n N ε δ • 1 ∧ B = 1 - A :=
  (unrestrictedFrobenius_core hd hn hN hε hδ).2 A B

/-- **Uniqueness of the exact optimal unrestricted trace linear estimator** over `(A, B)`. -/
theorem worstCaseRiskTrace_eq_minimax_iff {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} :
    worstCaseRiskTrace n N ε δ A B = minimaxRiskTrace d n N ε δ ↔
      A = exactOptWeightTrace n N ε δ • 1 ∧ B = 1 - A :=
  (unrestrictedTrace_core hd hn hN hε hδ).2 A B

/-- **Uniqueness of the exact optimal unrestricted operator-norm linear estimator**
over `(A, B)`. -/
theorem worstCaseRiskOp_eq_minimax_iff {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {A B : Matrix (Fin d) (Fin d) ℝ} :
    worstCaseRiskOp n N ε δ A B = minimaxRiskOp d n N ε δ ↔
      A = exactOptWeightOp d n N ε δ • 1 ∧ B = 1 - A :=
  (unrestrictedOp_core hd hn hN hε hδ).2 A B

/-! ### 4. Large-`N` Quantitative `O(1 / N²)` Error Bounds and Asymptotic Convergence -/

private lemma harmonic_prod_sub_le {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hq : 0 < q) (hle : p₁ ≤ p₂) :
    p₂ * q / (p₂ + q) - p₁ * q / (p₁ + q) ≤ p₂ - p₁ := by
  have hden₁ : 0 < p₁ + q := add_pos hp₁ hq
  have hden₂ : 0 < p₂ + q := add_pos (hp₁.trans_le hle) hq
  have hident : p₂ * q / (p₂ + q) - p₁ * q / (p₁ + q) =
      (p₂ - p₁) * q ^ 2 / ((p₂ + q) * (p₁ + q)) := by
    field_simp [hden₁.ne', hden₂.ne']; ring
  rw [hident, div_le_iff₀ (mul_pos hden₂ hden₁)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hle)

private lemma ratio_sub_pos {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hq : 0 < q) (hlt : p₁ < p₂) :
    0 < p₂ / (p₂ + q) - p₁ / (p₁ + q) := by
  have hden₁ : 0 < p₁ + q := add_pos hp₁ hq
  have hden₂ : 0 < p₂ + q := add_pos (hp₁.trans hlt) hq
  have hident : p₂ / (p₂ + q) - p₁ / (p₁ + q) = (p₂ - p₁) * q / ((p₂ + q) * (p₁ + q)) := by
    field_simp [hden₁.ne', hden₂.ne']; ring
  rw [hident]; exact div_pos (mul_pos (sub_pos.mpr hlt) hq) (mul_pos hden₂ hden₁)

private lemma ratio_sub_le_div {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hq : 0 < q) (hle : p₁ ≤ p₂) :
    p₂ / (p₂ + q) - p₁ / (p₁ + q) ≤ (p₂ - p₁) / q := by
  have hden₁ : 0 < p₁ + q := add_pos hp₁ hq
  have hden₂ : 0 < p₂ + q := add_pos (hp₁.trans_le hle) hq
  have hident : p₂ / (p₂ + q) - p₁ / (p₁ + q) = (p₂ - p₁) * q / ((p₂ + q) * (p₁ + q)) := by
    field_simp [hden₁.ne', hden₂.ne']; ring
  rw [hident, div_le_div_iff₀ (mul_pos hden₂ hden₁) hq]
  have hq2 : q * q ≤ (p₂ + q) * (p₁ + q) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hq2 (sub_nonneg.mpr hle)]

/-- Exact interior-regime difference `exactAuxPenalty - homAuxPenalty = c / (N * (N - 1))`. -/
theorem exactAuxPenalty_sub_homAuxPenalty_eq {N : ℕ} {c ε δ : ℝ}
    (hN : 2 ≤ N) (hreg : Real.sqrt c * δ ≤ ((N : ℝ) - 1) * ε) :
    exactAuxPenalty N c ε δ - homAuxPenalty N c ε δ = c / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  rw [exactAuxPenalty_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hN, hreg⟩ h, homAuxPenalty_def]
  field_simp [(by linarith : (N : ℝ) ≠ 0), (by linarith : (N : ℝ) - 1 ≠ 0)]; ring

private lemma exactOptRiskGen_sub_hom_le {n N : ℕ} {c ε δ : ℝ}
    (hn : 0 < n) (hN : 2 ≤ N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt c * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptRiskGen n N c ε δ -
        homAuxPenalty N c ε δ * (c / n) / (homAuxPenalty N c ε δ + c / n) ≤
      c / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN0 : 0 < N := by omega
  rw [exactOptRiskGen_def, ← exactAuxPenalty_sub_homAuxPenalty_eq hN hreg]
  exact harmonic_prod_sub_le (homAuxPenalty_pos hN0 hc.le hε hδ)
    (div_pos hc (Nat.cast_pos.mpr hn)) (homAuxPenalty_lt_exactAuxPenalty hN0 hc hε hδ).le

private lemma exactOptWeightGen_sub_hom_pos {n N : ℕ} {c ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < exactOptWeightGen n N c ε δ -
      homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n) := by
  rw [exactOptWeightGen_def]
  exact ratio_sub_pos (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))
    (homAuxPenalty_lt_exactAuxPenalty hN hc hε hδ)

private lemma exactOptWeightGen_sub_hom_le {n N : ℕ} {c ε δ : ℝ}
    (hn : 0 < n) (hN : 2 ≤ N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt c * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptWeightGen n N c ε δ -
        homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n) ≤
      (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN0 : 0 < N := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [exactOptWeightGen_def]
  refine (ratio_sub_le_div (homAuxPenalty_pos hN0 hc.le hε hδ) (div_pos hc hn')
    (homAuxPenalty_lt_exactAuxPenalty hN0 hc hε hδ).le).trans_eq ?_
  rw [exactAuxPenalty_sub_homAuxPenalty_eq hN hreg]; field_simp [hc.ne', hn'.ne']

/-- Quantitative `O(1 / N²)` bound on `exactOptRiskFrobenius - optRiskFrobenius`. -/
theorem exactOptRiskFrobenius_sub_optRiskFrobenius_le {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hN : 2 ≤ N) (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt (Real.sqrt d) * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptRiskFrobenius d n N ε δ - optRiskFrobenius d n N ε δ ≤
      Real.sqrt d / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [exactOptRiskFrobenius_def, optRiskFrobenius_eq_homAuxPenalty hd hn (by omega) hε hδ]
  exact exactOptRiskGen_sub_hom_le hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ hreg

/-- Quantitative `O(1 / N²)` bound on `exactOptRiskTrace - optRiskTrace`. -/
theorem exactOptRiskTrace_sub_optRiskTrace_le {n N : ℕ} {ε δ : ℝ} (hn : 0 < n) (hN : 2 ≤ N)
    (hε : 0 < ε) (hδ : 0 < δ) (hreg : δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptRiskTrace n N ε δ - optRiskTrace n N ε δ ≤ 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [exactOptRiskTrace_def, optRiskTrace_eq_homAuxPenalty hn (by omega) hε hδ]
  exact exactOptRiskGen_sub_hom_le hn hN one_pos hε hδ (by simpa using hreg)

/-- Quantitative `O(1 / N²)` bound on `exactOptRiskOp - optRiskOp`. -/
theorem exactOptRiskOp_sub_optRiskOp_le {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hN : 2 ≤ N) (hε : 0 < ε) (hδ : 0 < δ) (hreg : Real.sqrt d * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptRiskOp d n N ε δ - optRiskOp d n N ε δ ≤ (d : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [exactOptRiskOp_def, optRiskOp_eq_homAuxPenalty hd hn (by omega) hε hδ]
  exact exactOptRiskGen_sub_hom_le hn hN (Nat.cast_pos.mpr hd) hε hδ hreg

/-- Strict positivity `0 < exactOptWeightFrobenius - optWeightFrobenius`. -/
theorem exactOptWeightFrobenius_sub_optWeightFrobenius_pos {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ := by
  rw [exactOptWeightFrobenius_def, optWeightFrobenius_eq_homAuxPenalty]
  exact exactOptWeightGen_sub_hom_pos hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ

/-- Strict inequality `optWeightFrobenius < exactOptWeightFrobenius` for positive parameters. -/
theorem optWeightFrobenius_lt_exactOptWeightFrobenius {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optWeightFrobenius d n N ε δ < exactOptWeightFrobenius d n N ε δ :=
  sub_pos.mp (exactOptWeightFrobenius_sub_optWeightFrobenius_pos hd hn hN hε hδ)

/-- Strict positivity `0 < exactOptWeightTrace - optWeightTrace`. -/
theorem exactOptWeightTrace_sub_optWeightTrace_pos {n N : ℕ} {ε δ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hε : 0 < ε) (hδ : 0 < δ) : 0 < exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ := by
  rw [exactOptWeightTrace_def, optWeightTrace_eq_homAuxPenalty]
  exact exactOptWeightGen_sub_hom_pos hn hN one_pos hε hδ

/-- Strict inequality `optWeightTrace < exactOptWeightTrace` for positive parameters. -/
theorem optWeightTrace_lt_exactOptWeightTrace {n N : ℕ} {ε δ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hε : 0 < ε) (hδ : 0 < δ) : optWeightTrace n N ε δ < exactOptWeightTrace n N ε δ :=
  sub_pos.mp (exactOptWeightTrace_sub_optWeightTrace_pos hn hN hε hδ)

/-- Strict positivity `0 < exactOptWeightOp - optWeightOp`. -/
theorem exactOptWeightOp_sub_optWeightOp_pos {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ := by
  rw [exactOptWeightOp_def, optWeightOp_eq_homAuxPenalty]
  exact exactOptWeightGen_sub_hom_pos hn hN (Nat.cast_pos.mpr hd) hε hδ

/-- Strict inequality `optWeightOp < exactOptWeightOp` for positive parameters. -/
theorem optWeightOp_lt_exactOptWeightOp {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optWeightOp d n N ε δ < exactOptWeightOp d n N ε δ :=
  sub_pos.mp (exactOptWeightOp_sub_optWeightOp_pos hd hn hN hε hδ)

/-- Quantitative `O(1 / N²)` bound on `exactOptWeightFrobenius - optWeightFrobenius`. -/
theorem exactOptWeightFrobenius_sub_optWeightFrobenius_le {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hN : 2 ≤ N) (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt (Real.sqrt d) * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ ≤
      (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [exactOptWeightFrobenius_def, optWeightFrobenius_eq_homAuxPenalty]
  exact exactOptWeightGen_sub_hom_le hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ hreg

/-- Quantitative `O(1 / N²)` bound on `exactOptWeightTrace - optWeightTrace`. -/
theorem exactOptWeightTrace_sub_optWeightTrace_le {n N : ℕ} {ε δ : ℝ} (hn : 0 < n) (hN : 2 ≤ N)
    (hε : 0 < ε) (hδ : 0 < δ) (hreg : δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ ≤ (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [exactOptWeightTrace_def, optWeightTrace_eq_homAuxPenalty]
  exact exactOptWeightGen_sub_hom_le hn hN one_pos hε hδ (by simpa using hreg)

/-- Quantitative `O(1 / N²)` bound on `exactOptWeightOp - optWeightOp`. -/
theorem exactOptWeightOp_sub_optWeightOp_le {d n N : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hN : 2 ≤ N) (hε : 0 < ε) (hδ : 0 < δ) (hreg : Real.sqrt d * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ ≤ (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [exactOptWeightOp_def, optWeightOp_eq_homAuxPenalty]
  exact exactOptWeightGen_sub_hom_le hn hN (Nat.cast_pos.mpr hd) hε hδ hreg

private lemma tendsto_mul_and_self_zero_of_eventually_le_div_mul_sub_one
    {Δ : ℕ → ℝ} {s ε δ K : ℝ} (hε : 0 < ε) (hnn : ∀ N : ℕ, 2 ≤ N → 0 ≤ Δ N)
    (hle : ∀ N : ℕ, 2 ≤ N → s * δ ≤ ((N : ℝ) - 1) * ε →
      Δ N ≤ K / ((N : ℝ) * ((N : ℝ) - 1))) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * Δ N) Filter.atTop (nhds 0) ∧
      Filter.Tendsto Δ Filter.atTop (nhds 0) := by
  have hsub_atTop : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) - 1) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun N : ℕ ↦ K / ((N : ℝ) - 1)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsub_atTop)
  let N₀ : ℕ := max 2 ⌈s * δ / ε + 1⌉₊
  have hev : ∀ N : ℕ, N₀ ≤ N → 0 ≤ (N : ℝ) * Δ N ∧ (N : ℝ) * Δ N ≤ K / ((N : ℝ) - 1) ∧
      0 ≤ Δ N ∧ Δ N ≤ (N : ℝ) * Δ N := by
    intro N hN
    have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
    have hceil : s * δ / ε + 1 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    have hreg : s * δ ≤ ((N : ℝ) - 1) * ε := (div_le_iff₀ hε).mp (by linarith)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2; linarith
    have hΔnn : 0 ≤ Δ N := hnn N hN2
    have hmul_le : (N : ℝ) * Δ N ≤ K / ((N : ℝ) - 1) :=
      (mul_le_mul_of_nonneg_left (hle N hN2 hreg) hN_pos.le).trans_eq
        (by field_simp [hN_pos.ne', hN1_pos.ne'])
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    exact ⟨mul_nonneg hN_pos.le hΔnn, hmul_le, hΔnn,
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1N hΔnn⟩
  have hmul : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * Δ N) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hev N hN).1⟩)
      (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hev N hN).2.1⟩)
  exact ⟨hmul, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hev N hN).2.2.1⟩)
    (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hev N hN).2.2.2⟩)⟩

private lemma tendsto_riskFrobenius_pair {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * (exactOptRiskFrobenius d n N ε δ - optRiskFrobenius d n N ε δ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ exactOptRiskFrobenius d n N ε δ - optRiskFrobenius d n N ε δ)
        Filter.atTop (nhds 0) :=
  tendsto_mul_and_self_zero_of_eventually_le_div_mul_sub_one hε
    (fun _ hN ↦ (sub_pos.mpr (optRiskFrobenius_lt_exactOptRiskFrobenius hd hn (by omega) hε hδ)).le)
    (fun _ hN hreg ↦ exactOptRiskFrobenius_sub_optRiskFrobenius_le hd hn hN hε hδ hreg)

private lemma tendsto_riskTrace_pair {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptRiskTrace n N ε δ - optRiskTrace n N ε δ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ exactOptRiskTrace n N ε δ - optRiskTrace n N ε δ)
        Filter.atTop (nhds 0) :=
  tendsto_mul_and_self_zero_of_eventually_le_div_mul_sub_one (s := 1) hε
    (fun _ hN ↦ (sub_pos.mpr (optRiskTrace_lt_exactOptRiskTrace hn (by omega) hε hδ)).le)
    (fun _ hN hreg ↦ exactOptRiskTrace_sub_optRiskTrace_le hn hN hε hδ (by linarith))

private lemma tendsto_riskOp_pair {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptRiskOp d n N ε δ - optRiskOp d n N ε δ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ exactOptRiskOp d n N ε δ - optRiskOp d n N ε δ)
        Filter.atTop (nhds 0) :=
  tendsto_mul_and_self_zero_of_eventually_le_div_mul_sub_one hε
    (fun _ hN ↦ (sub_pos.mpr (optRiskOp_lt_exactOptRiskOp hd hn (by omega) hε hδ)).le)
    (fun _ hN hreg ↦ exactOptRiskOp_sub_optRiskOp_le hd hn hN hε hδ hreg)

private lemma tendsto_weightFrobenius_pair {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * (exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ)
        Filter.atTop (nhds 0) :=
  tendsto_mul_and_self_zero_of_eventually_le_div_mul_sub_one hε
    (fun _ hN ↦ (exactOptWeightFrobenius_sub_optWeightFrobenius_pos hd hn (by omega) hε hδ).le)
    (fun _ hN hreg ↦ exactOptWeightFrobenius_sub_optWeightFrobenius_le hd hn hN hε hδ hreg)

private lemma tendsto_weightTrace_pair {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ)
        Filter.atTop (nhds 0) :=
  tendsto_mul_and_self_zero_of_eventually_le_div_mul_sub_one (s := 1) hε
    (fun _ hN ↦ (exactOptWeightTrace_sub_optWeightTrace_pos hn (by omega) hε hδ).le)
    (fun _ hN hreg ↦ exactOptWeightTrace_sub_optWeightTrace_le hn hN hε hδ (by linarith))

private lemma tendsto_weightOp_pair {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ)
        Filter.atTop (nhds 0) :=
  tendsto_mul_and_self_zero_of_eventually_le_div_mul_sub_one hε
    (fun _ hN ↦ (exactOptWeightOp_sub_optWeightOp_pos hd hn (by omega) hε hδ).le)
    (fun _ hN hreg ↦ exactOptWeightOp_sub_optWeightOp_le hd hn hN hε hδ hreg)

/-- As `N → ∞`, `(N : ℝ) * (exactOptRiskFrobenius d n N ε δ - optRiskFrobenius d n N ε δ) → 0`. -/
theorem tendsto_mul_exactOptRiskFrobenius_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * (exactOptRiskFrobenius d n N ε δ - optRiskFrobenius d n N ε δ))
      Filter.atTop (nhds 0) := (tendsto_riskFrobenius_pair hd hn hε hδ).1

/-- As `N → ∞`, `exactOptRiskFrobenius d n N ε δ - optRiskFrobenius d n N ε δ → 0`. -/
theorem tendsto_exactOptRiskFrobenius_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ exactOptRiskFrobenius d n N ε δ - optRiskFrobenius d n N ε δ)
      Filter.atTop (nhds 0) := (tendsto_riskFrobenius_pair hd hn hε hδ).2

/-- As `N → ∞`, `(N : ℝ) * (exactOptRiskTrace n N ε δ - optRiskTrace n N ε δ) → 0`. -/
theorem tendsto_mul_exactOptRiskTrace_sub_zero {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptRiskTrace n N ε δ - optRiskTrace n N ε δ))
      Filter.atTop (nhds 0) := (tendsto_riskTrace_pair hn hε hδ).1

/-- As `N → ∞`, `exactOptRiskTrace n N ε δ - optRiskTrace n N ε δ → 0`. -/
theorem tendsto_exactOptRiskTrace_sub_zero {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ exactOptRiskTrace n N ε δ - optRiskTrace n N ε δ)
      Filter.atTop (nhds 0) := (tendsto_riskTrace_pair hn hε hδ).2

/-- As `N → ∞`, `(N : ℝ) * (exactOptRiskOp d n N ε δ - optRiskOp d n N ε δ) → 0`. -/
theorem tendsto_mul_exactOptRiskOp_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptRiskOp d n N ε δ - optRiskOp d n N ε δ))
      Filter.atTop (nhds 0) := (tendsto_riskOp_pair hd hn hε hδ).1

/-- As `N → ∞`, `exactOptRiskOp d n N ε δ - optRiskOp d n N ε δ → 0`. -/
theorem tendsto_exactOptRiskOp_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ exactOptRiskOp d n N ε δ - optRiskOp d n N ε δ)
      Filter.atTop (nhds 0) := (tendsto_riskOp_pair hd hn hε hδ).2

/-- As `N → ∞`,
`(N : ℝ) * (exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ) → 0`. -/
theorem tendsto_mul_exactOptWeightFrobenius_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * (exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ))
      Filter.atTop (nhds 0) := (tendsto_weightFrobenius_pair hd hn hε hδ).1

/-- As `N → ∞`, `exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ → 0`. -/
theorem tendsto_exactOptWeightFrobenius_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ exactOptWeightFrobenius d n N ε δ - optWeightFrobenius d n N ε δ)
      Filter.atTop (nhds 0) := (tendsto_weightFrobenius_pair hd hn hε hδ).2

/-- As `N → ∞`, `(N : ℝ) * (exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ) → 0`. -/
theorem tendsto_mul_exactOptWeightTrace_sub_zero {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ))
      Filter.atTop (nhds 0) := (tendsto_weightTrace_pair hn hε hδ).1

/-- As `N → ∞`, `exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ → 0`. -/
theorem tendsto_exactOptWeightTrace_sub_zero {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ exactOptWeightTrace n N ε δ - optWeightTrace n N ε δ)
      Filter.atTop (nhds 0) := (tendsto_weightTrace_pair hn hε hδ).2

/-- As `N → ∞`, `(N : ℝ) * (exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ) → 0`. -/
theorem tendsto_mul_exactOptWeightOp_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ))
      Filter.atTop (nhds 0) := (tendsto_weightOp_pair hd hn hε hδ).1

/-- As `N → ∞`, `exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ → 0`. -/
theorem tendsto_exactOptWeightOp_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ exactOptWeightOp d n N ε δ - optWeightOp d n N ε δ)
      Filter.atTop (nhds 0) := (tendsto_weightOp_pair hd hn hε hδ).2

/-- Measure-level `O(1 / N²)` convergence of `minimaxRiskFrobenius` to
`homoscedasticMinimaxRiskFrobenius` as `N → ∞`. -/
theorem tendsto_mul_minimaxRiskFrobenius_toReal_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * ((minimaxRiskFrobenius d n N ε δ).toReal -
      (homoscedasticMinimaxRiskFrobenius d n N ε δ).toReal)) Filter.atTop (nhds 0) :=
  (tendsto_mul_exactOptRiskFrobenius_sub_zero hd hn hε hδ).congr' <|
    Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      dsimp only
      rw [minimaxRiskFrobenius_eq hd hn hN hε hδ,
        homoscedasticMinimaxRiskFrobenius_eq hd hn hN hε hδ,
        ENNReal.toReal_ofReal (exactOptRiskFrobenius_pos hd hn hN hε hδ).le,
        ENNReal.toReal_ofReal (optRiskFrobenius_pos hd hn hN hε hδ).le]⟩

/-- Measure-level `O(1 / N²)` convergence of `minimaxRiskTrace` to
`homoscedasticMinimaxRiskTrace` as `N → ∞`. -/
theorem tendsto_mul_minimaxRiskTrace_toReal_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * ((minimaxRiskTrace d n N ε δ).toReal -
      (homoscedasticMinimaxRiskTrace d n N ε δ).toReal)) Filter.atTop (nhds 0) :=
  (tendsto_mul_exactOptRiskTrace_sub_zero hn hε hδ).congr' <|
    Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      dsimp only
      rw [minimaxRiskTrace_eq hd hn hN hε hδ, homoscedasticMinimaxRiskTrace_eq hd hn hN hε hδ,
        ENNReal.toReal_ofReal (exactOptRiskTrace_pos hn hN hε hδ).le,
        ENNReal.toReal_ofReal (optRiskTrace_pos hn hN hε hδ).le]⟩

/-- Measure-level `O(1 / N²)` convergence of `minimaxRiskOp` to `homoscedasticMinimaxRiskOp` as
`N → ∞`. -/
theorem tendsto_mul_minimaxRiskOp_toReal_sub_zero {d n : ℕ} {ε δ : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * ((minimaxRiskOp d n N ε δ).toReal -
      (homoscedasticMinimaxRiskOp d n N ε δ).toReal)) Filter.atTop (nhds 0) :=
  (tendsto_mul_exactOptRiskOp_sub_zero hd hn hε hδ).congr' <|
    Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      dsimp only
      rw [minimaxRiskOp_eq hd hn hN hε hδ, homoscedasticMinimaxRiskOp_eq hd hn hN hε hδ,
        ENNReal.toReal_ofReal (exactOptRiskOp_pos hd hn hN hε hδ).le,
        ENNReal.toReal_ofReal (optRiskOp_pos hd hn hN hε hδ).le]⟩

end Papers.arxiv_2501_18095

end

end
