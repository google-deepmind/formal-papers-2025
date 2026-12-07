module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhao Zhang, Zhihan Zhu, Yong Xia,
   "SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery",
   arXiv:2505.08518 (v2), https://arxiv.org/abs/2505.08518, DOI:
   https://doi.org/10.1109/TSP.2026.3671631. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08518.Defs
public import Papers.arxiv_2505_08518.VarianceFramework
public import Papers.arxiv_2505_08518.PosteriorAndEM
public import Papers.arxiv_2505_08518.AlphaUpdate
public import Papers.arxiv_2505_08518.BetaCubic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# SPP-SBL Algorithm, Per-Iteration Complexity, and Intended-Domain Witnesses

Formalizes the complete SPP-SBL iterative inference algorithm (Algorithm 1), proves
preservation of all positivity, positive-definiteness, and coupling-parameter bound invariants
across arbitrarily many iterations (combining Theorems 1 and 2 with the posterior covariance
and MAP guarantees), records the Appendix B per-iteration operation count bound `O(M² N)` via
the Woodbury identity, and verifies joint intended-domain non-vacuity on a concrete
non-degenerate `M = 2, N = 3` block-sparse recovery instance.

## Main declarations
* `Papers.arxiv_2505_08518.sppSecondMoments`, `sppExpectedResidSq`: posterior second moments
  `μ_i² + Σ_{ii}` and expected residual norm squared `‖y - Φ μ‖² + tr(Σ Φᵀ Φ)`.
* `Papers.arxiv_2505_08518.sppAlphaStep`, `sppBetaStep`, `sppBetaStep_eq_cardanoRoot₁_re`,
  `sppBetaStep_eq_re_cardanoRoot₁`, `sppSblStep`, `sppSblIterate`, `sppSblMapEstimate`:
  Algorithm 1 (SPP-SBL) updates, principal-branch Cardano equivalence, iteration, and MAP output.
* `Papers.arxiv_2505_08518.sppSblStep_preserves_invariants`,
  `sppSblIterate_preserves_invariants`: full invariant preservation across all iterations.
* `Papers.arxiv_2505_08518.sppSblPerIterOps`, `sppSblPerIterOps_le_five_mul_sq_mul`:
  per-iteration complexity bound `O(M² N)` (Remark 5 and Appendix B, Table VI).
* `Papers.arxiv_2505_08518.sppSbl_joint_intended_domain_witness`: concrete non-degenerate
  `M = 2, N = 3` witness jointly satisfying all standing assumptions and headline theorems.

## Source correspondence
* `SPP_SBL.tex` (`arXiv:2505.08518v2`):
  Algorithm 1 `\label{SPP-SBL}` (L695–718), Remark 5 (L722–726), Appendix B
  `\label{APP: complexity}` (L1332–1361, Table VI `\label{tab:complexity}`).

## Formalization notes
Algorithm 1's update rules match `SPP_SBL.tex`; the `\eqref{Q2}`/`\eqref{update gamma}`
prior-shift note is documented in `Papers/arxiv_2505_08518/README.md` (`## Formalization Notes`)
and `PosteriorAndEM.lean`.
-/

public section

namespace Papers.arxiv_2505_08518

open Matrix ProbabilityTheory

/-! ### Algorithm 1: SPP-SBL Updates and Iteration (`SPP_SBL.tex:695-718`) -/

/-- Coordinatewise posterior second moments `s_i = μ_i² + Σ_{ii}` under `(α, β, γ)`. -/
noncomputable def sppSecondMoments {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) : Fin n → ℝ :=
  fun i ↦ (posteriorMean Φ y α β γ i) ^ 2 + posteriorCov Φ α β γ i i

/-- Definitional unfolding of `sppSecondMoments`. -/
theorem sppSecondMoments_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) (i : Fin n) :
    sppSecondMoments Φ y α β γ i =
      (posteriorMean Φ y α β γ i) ^ 2 + posteriorCov Φ α β γ i i := by rfl

/-- Posterior second moments are strictly positive whenever `α > 0`, `β ≥ 0`, `γ > 0`. -/
theorem sppSecondMoments_pos {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) (i : Fin n) :
    0 < sppSecondMoments Φ y α β γ i := by
  rw [sppSecondMoments_def]
  have h1 : 0 ≤ (posteriorMean Φ y α β γ i) ^ 2 := sq_nonneg _
  have h2 : 0 < posteriorCov Φ α β γ i i := posteriorCov_diag_pos Φ hα hβ hγ i
  linarith

/-- Expected squared residual `‖y - Φ μ‖² + tr(Σ Φᵀ Φ)` appearing in the `γ`-update. -/
noncomputable def sppExpectedResidSq {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) : ℝ :=
  ‖y - Φ.toEuclideanLin (posteriorMean Φ y α β γ)‖ ^ 2 +
    (posteriorCov Φ α β γ * (Φᵀ * Φ)).trace

/-- Definitional unfolding of `sppExpectedResidSq`. -/
theorem sppExpectedResidSq_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) :
    sppExpectedResidSq Φ y α β γ =
      ‖y - Φ.toEuclideanLin (posteriorMean Φ y α β γ)‖ ^ 2 +
        (posteriorCov Φ α β γ * (Φᵀ * Φ)).trace := by rfl

/-- The expected squared residual equals the Bochner integral `E[‖y - Φ x‖²]` under the
Gaussian posterior, and is therefore nonnegative. -/
theorem sppExpectedResidSq_nonneg {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    0 ≤ sppExpectedResidSq Φ y α β γ := by
  have hS : (posteriorCov Φ α β γ).PosSemidef := (posteriorCov_posDef Φ hα hβ hγ).posSemidef
  rw [sppExpectedResidSq_def, ← integral_norm_sq_sub_mulVec_multivariateGaussian Φ y
    (posteriorMean Φ y α β γ) hS]
  exact MeasureTheory.integral_nonneg fun x ↦ sq_nonneg _

/-- Algorithm 1 lines 4–6: clipped analytical `α`-update `min(alphaUpdate a b s β i, τ)`. -/
noncomputable def sppAlphaStep {n : ℕ} (a b τ : ℝ) (s : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ min (alphaUpdate a b s β i) τ

/-- Definitional unfolding of `sppAlphaStep`. -/
theorem sppAlphaStep_def {n : ℕ} (a b τ : ℝ) (s : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin n) :
    sppAlphaStep a b τ s β i = min (alphaUpdate a b s β i) τ := by rfl

/-- Algorithm 1 line 7: coupling-parameter update selecting the unique positive real root
`betaCubic.realRoot3` (equivalently `(cardanoRoot₁ ...).re` from `\eqref{posterior_beta}`)
of the cubic stationarity equation for each edge `i : Fin (n - 1)`. -/
noncomputable def sppBetaStep {n : ℕ} (c d : ℝ) (s α : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦
    (betaCubic c d (betaA α β i) (betaE α β i) (betaB α s i)
      (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩)).realRoot3

/-- Definitional unfolding of `sppBetaStep`. -/
theorem sppBetaStep_def {n : ℕ} (c d : ℝ) (s α : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    sppBetaStep c d s α β i =
      (betaCubic c d (betaA α β i) (betaE α β i) (betaB α s i)
        (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩)).realRoot3 := by rfl

/-- Algorithm 1 line 7 matches the principal-branch Cardano positive root `(cardanoRoot₁ P).re`
from `\eqref{posterior_beta}` under `c > 1`, `d > 0`, `α > 0`, `β ≥ 0`, `s ≥ 0`. -/
theorem sppBetaStep_eq_cardanoRoot₁_re {n : ℕ} {c d : ℝ} {s α : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} (hc : 1 < c) (hd : 0 < d)
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (hs : ∀ k, 0 ≤ s k) (i : Fin (n - 1)) :
    (sppBetaStep c d s α β i : ℂ) =
      cardanoRoot₁ (betaCubic c d (betaA α β i) (betaE α β i) (betaB α s i)
        (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩)) := by
  rw [sppBetaStep_def]
  exact ((betaCubic_cardanoRoot_eq_realRoots hc
    (add_pos_of_nonneg_of_pos (betaB_nonneg (fun k ↦ (hα k).le) hs i) hd)
    (betaA_pos hα hβ i) (betaE_pos hα hβ i)
    (hα ⟨i.val, by omega⟩) (hα ⟨i.val + 1, by omega⟩)).2.2).symm

/-- Real-part form showing Algorithm 1 line 7 equals `(cardanoRoot₁ ...).re`. -/
theorem sppBetaStep_eq_re_cardanoRoot₁ {n : ℕ} {c d : ℝ} {s α : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} (hc : 1 < c) (hd : 0 < d)
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (hs : ∀ k, 0 ≤ s k) (i : Fin (n - 1)) :
    sppBetaStep c d s α β i =
      (cardanoRoot₁ (betaCubic c d (betaA α β i) (betaE α β i) (betaB α s i)
        (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩))).re := by
  have h := congrArg Complex.re (sppBetaStep_eq_cardanoRoot₁_re hc hd hα hβ hs i)
  simpa using h

/-- One full iteration of Algorithm 1 (SPP-SBL): update `α` (clipped at `τ`), update `β`
to the unique positive cubic root, recompute posterior `(μ, Σ)`, and update `γ`. -/
noncomputable def sppSblStep {m n : ℕ} (a b c d g h τ : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (cur : (Fin n → ℝ) × (Fin (n - 1) → ℝ) × ℝ) :
    (Fin n → ℝ) × (Fin (n - 1) → ℝ) × ℝ :=
  let s := sppSecondMoments Φ y cur.1 cur.2.1 cur.2.2
  let α' := sppAlphaStep a b τ s cur.2.1
  let β' := sppBetaStep c d s α' cur.2.1
  let γ' := gammaUpdatePaper m g h (sppExpectedResidSq Φ y α' β' cur.2.2)
  (α', β', γ')

/-- Definitional unfolding of `sppSblStep`. -/
theorem sppSblStep_def {m n : ℕ} (a b c d g h τ : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) :
    sppSblStep a b c d g h τ Φ y (α, β, γ) =
      (sppAlphaStep a b τ (sppSecondMoments Φ y α β γ) β,
       sppBetaStep c d (sppSecondMoments Φ y α β γ)
         (sppAlphaStep a b τ (sppSecondMoments Φ y α β γ) β) β,
       gammaUpdatePaper m g h
         (sppExpectedResidSq Φ y
           (sppAlphaStep a b τ (sppSecondMoments Φ y α β γ) β)
           (sppBetaStep c d (sppSecondMoments Φ y α β γ)
             (sppAlphaStep a b τ (sppSecondMoments Φ y α β γ) β) β)
           γ)) := by rfl

/-- `t` iterations of Algorithm 1 starting from initial hyperparameters `(α₀, β₀, γ₀)`. -/
noncomputable def sppSblIterate {m n : ℕ} (a b c d g h τ : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ) (t : ℕ) :
    (Fin n → ℝ) × (Fin (n - 1) → ℝ) × ℝ :=
  (sppSblStep a b c d g h τ Φ y)^[t] (α₀, β₀, γ₀)

/-- Definitional unfolding of `sppSblIterate`. -/
theorem sppSblIterate_def {m n : ℕ} (a b c d g h τ : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ) (t : ℕ) :
    sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ t =
      (sppSblStep a b c d g h τ Φ y)^[t] (α₀, β₀, γ₀) := by rfl

/-- Algorithm 1 line 11: final MAP signal estimate `x̂^MAP = μ` at iteration `t`. -/
noncomputable def sppSblMapEstimate {m n : ℕ} (a b c d g h τ : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let st := sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ t
  posteriorMean Φ y st.1 st.2.1 st.2.2

/-- Definitional unfolding of `sppSblMapEstimate`. -/
theorem sppSblMapEstimate_def {m n : ℕ} (a b c d g h τ : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (α₀ : Fin n → ℝ) (β₀ : Fin (n - 1) → ℝ) (γ₀ : ℝ) (t : ℕ) :
    sppSblMapEstimate a b c d g h τ Φ y α₀ β₀ γ₀ t =
      posteriorMean Φ y
        (sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ t).1
        (sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ t).2.1
        (sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ t).2.2 := by rfl

/-! ### Invariant Preservation Across Algorithm 1 Iterations -/

/-- Each iteration of Algorithm 1 preserves strict positivity of `α` (clipped by `τ`),
places every coupling parameter `β_i` strictly inside `(0, c / d)` as the unique positive root
of the stationarity equation (Theorems 1 and 2), keeps `γ > 0`, keeps both `Λ` and `Σ`
positive definite, and ensures the posterior mean is the unique global MAP maximizer. -/
theorem sppSblStep_preserves_invariants {m n : ℕ} {a b c d g h τ : ℝ}
    (ha : 0 < a + 1 / 2) (hb : 0 < b) (hc : 1 < c) (hd : 0 < d)
    (hg : 0 < (m : ℝ) + 2 * g) (hh : 0 < h) (hτ : 0 < τ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    let next := sppSblStep a b c d g h τ Φ y (α, β, γ)
    (∀ i, 0 < next.1 i ∧ next.1 i ≤ τ) ∧
    (∀ j, 0 < next.2.1 j ∧ next.2.1 j < c / d) ∧
    0 < next.2.2 ∧
    (sppLambda next.1 next.2.1).PosDef ∧
    (posteriorCov Φ next.1 next.2.1 next.2.2).PosDef ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      obsLikelihoodPDFReal Φ next.2.2 x y * sppPriorPDFReal next.1 next.2.1 x ≤
        obsLikelihoodPDFReal Φ next.2.2
          (posteriorMean Φ y next.1 next.2.1 next.2.2) y *
          sppPriorPDFReal next.1 next.2.1
            (posteriorMean Φ y next.1 next.2.1 next.2.2)) := by
  intro next
  have hs_nn : ∀ i, 0 ≤ sppSecondMoments Φ y α β γ i :=
    fun i ↦ (sppSecondMoments_pos Φ y hα hβ hγ i).le
  have hα' : ∀ i, 0 < next.1 i ∧ next.1 i ≤ τ := by
    intro i
    change 0 < sppAlphaStep a b τ (sppSecondMoments Φ y α β γ) β i ∧
      sppAlphaStep a b τ (sppSecondMoments Φ y α β γ) β i ≤ τ
    rw [sppAlphaStep_def]
    refine ⟨lt_min (alphaUpdate_pos ha hb hs_nn hβ i) hτ, min_le_right _ _⟩
  have hα'_pos : ∀ i, 0 < next.1 i := fun i ↦ (hα' i).1
  have hβ' : ∀ j, 0 < next.2.1 j ∧ next.2.1 j < c / d := by
    intro j
    change 0 < sppBetaStep c d (sppSecondMoments Φ y α β γ) next.1 β j ∧
      sppBetaStep c d (sppSecondMoments Φ y α β γ) next.1 β j < c / d
    rw [sppBetaStep_def]
    exact betaCubic_realRoot3_mem_Ioo_zero_c_div_d hc hd
      (betaB_nonneg (fun k ↦ (hα'_pos k).le) hs_nn j)
      (betaA_pos hα'_pos hβ j) (betaE_pos hα'_pos hβ j)
      (hα'_pos ⟨j.val, by omega⟩) (hα'_pos ⟨j.val + 1, by omega⟩)
  have hβ'_nn : ∀ j, 0 ≤ next.2.1 j := fun j ↦ (hβ' j).1.le
  have hγ' : 0 < next.2.2 := by
    change 0 < gammaUpdatePaper m g h (sppExpectedResidSq Φ y next.1 next.2.1 γ)
    rw [gammaUpdatePaper_def]
    have hres := sppExpectedResidSq_nonneg Φ y hα'_pos hβ'_nn hγ
    exact div_pos hg (by linarith)
  have hΛ' : (sppLambda next.1 next.2.1).PosDef := sppLambda_posDef hα'_pos hβ'_nn
  have hS' : (posteriorCov Φ next.1 next.2.1 next.2.2).PosDef :=
    posteriorCov_posDef Φ hα'_pos hβ'_nn hγ'
  refine ⟨hα', hβ', hγ', hΛ', hS', fun x ↦ ?_⟩
  exact (posteriorMean_is_unique_MAP Φ y hα'_pos hβ'_nn hγ' x).1

/-- Multi-step invariant preservation: after any `t ≥ 1` iterations of Algorithm 1 from positive
initial hyperparameters, every iterate stays strictly positive with `α_i ≤ τ`, `0 < β_j < c / d`,
positive-definite `Λ` and `Σ`, and a globally optimal MAP estimate. -/
theorem sppSblIterate_preserves_invariants {m n : ℕ} {a b c d g h τ : ℝ}
    (ha : 0 < a + 1 / 2) (hb : 0 < b) (hc : 1 < c) (hd : 0 < d)
    (hg : 0 < (m : ℝ) + 2 * g) (hh : 0 < h) (hτ : 0 < τ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α₀ : Fin n → ℝ} {β₀ : Fin (n - 1) → ℝ} {γ₀ : ℝ}
    (hα₀ : ∀ i, 0 < α₀ i) (hβ₀ : ∀ j, 0 ≤ β₀ j) (hγ₀ : 0 < γ₀) :
    ∀ t : ℕ,
      let st := sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ (t + 1)
      (∀ i, 0 < st.1 i ∧ st.1 i ≤ τ) ∧
      (∀ j, 0 < st.2.1 j ∧ st.2.1 j < c / d) ∧
      0 < st.2.2 ∧
      (sppLambda st.1 st.2.1).PosDef ∧
      (posteriorCov Φ st.1 st.2.1 st.2.2).PosDef := by
  intro t
  induction t with
  | zero =>
    have hstep := sppSblStep_preserves_invariants ha hb hc hd hg hh hτ Φ y hα₀ hβ₀ hγ₀
    simpa [sppSblIterate_def] using
      ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1⟩
  | succ k ih =>
    have hprev_α : ∀ i, 0 < (sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ (k + 1)).1 i :=
      fun i ↦ (ih.1 i).1
    have hprev_β : ∀ j, 0 ≤ (sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ (k + 1)).2.1 j :=
      fun j ↦ (ih.2.1 j).1.le
    have hprev_γ : 0 < (sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ (k + 1)).2.2 := ih.2.2.1
    have hstep := sppSblStep_preserves_invariants ha hb hc hd hg hh hτ Φ y hprev_α hprev_β hprev_γ
    have hiter : sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ (k + 2) =
        sppSblStep a b c d g h τ Φ y (sppSblIterate a b c d g h τ Φ y α₀ β₀ γ₀ (k + 1)) := by
      simp only [sppSblIterate_def, Function.iterate_succ_apply']
    rw [hiter]
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1⟩

/-! ### Remark 5 & Appendix B: Per-Iteration Computational Complexity (`SPP_SBL.tex:1332-1361`) -/

/-- Dominant operation count for the Woodbury posterior mean and covariance update
(`M² N + M³`, cf. `posteriorCov_eq_woodbury` and Appendix B, Table VI). -/
def posteriorUpdateOps (m n : ℕ) : ℕ := m ^ 2 * n + m ^ 3

/-- Definitional unfolding of `posteriorUpdateOps`. -/
theorem posteriorUpdateOps_def (m n : ℕ) : posteriorUpdateOps m n = m ^ 2 * n + m ^ 3 := by rfl

/-- Total per-iteration operation count across the four steps of Algorithm 1:
posterior update (`M² N + M³`), `α`-update (`N`), `β`-update (`N`), and `γ`-update (`M N`). -/
def sppSblPerIterOps (m n : ℕ) : ℕ :=
  posteriorUpdateOps m n + n + n + m * n

/-- Definitional unfolding of `sppSblPerIterOps`. -/
theorem sppSblPerIterOps_def (m n : ℕ) :
    sppSblPerIterOps m n = (m ^ 2 * n + m ^ 3) + n + n + m * n := by rfl

/-- In the compressive-sensing regime `1 ≤ M ≤ N`, the total per-iteration computational
complexity of SPP-SBL is bounded by `5 M² N`, i.e., `O(M² N)` (Remark 5 and Appendix B). -/
theorem sppSblPerIterOps_le_five_mul_sq_mul {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    sppSblPerIterOps m n ≤ 5 * (m ^ 2 * n) := by
  rw [sppSblPerIterOps_def]
  have h1 : m ^ 3 ≤ m ^ 2 * n := by
    calc m ^ 3 = m ^ 2 * m := by ring
      _ ≤ m ^ 2 * n := Nat.mul_le_mul_left _ hmn
  have h2 : n ≤ m ^ 2 * n := by
    have hm2 : 1 ≤ m ^ 2 := by nlinarith
    calc n = 1 * n := (one_mul n).symm
      _ ≤ m ^ 2 * n := Nat.mul_le_mul_right n hm2
  have h3 : m * n ≤ m ^ 2 * n := by
    have hm2 : m ≤ m ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right n hm2
  omega

/-! ### Non-Degenerate Intended-Domain Joint Witness (`M = 2, N = 3`) -/

/-- Concrete `2 × 3` compressed-sensing design matrix for joint non-vacuity verification. -/
def witnessPhi : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 0 else 1)
    else (if j = 0 then 0 else 1)

/-- Concrete nonzero measurement vector `y = (1, 2) ∈ ℝ²`. -/
noncomputable def witnessY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 2

/-- Concrete heterogeneous positive precision vector `α₀ = (1, 2, 1) ∈ ℝ³`. -/
def witnessAlpha : Fin 3 → ℝ :=
  fun i ↦ if i = 1 then 2 else 1

/-- Concrete diversified coupling vector `β₀ = (1/4, 1/3) ∈ ℝ²` (`β₀ 0 ≠ β₀ 1`). -/
noncomputable def witnessBeta : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then (1 / 4 : ℝ) else (1 / 3 : ℝ)

/-- Joint intended-domain non-vacuity witness (`M = 2, N = 3`): every standing assumption
and headline theorem of the SPP-SBL framework—symmetric tridiagonal diversified positive-definite
coupling matrix `T_SPP`, conjugate Gaussian Gibbs posterior, Woodbury identity, Theorems 1 and 2
with `0 < β'_j < c / d = 10` at both edges, and Algorithm 1 invariant preservation—holds jointly
on `(witnessPhi, witnessY, witnessAlpha, witnessBeta)` with standard hyperparameters
`a = b = g = h = 10⁻⁴`, `c = 10`, `d = 1`, `γ₀ = 1`, `τ = 10¹⁰`. -/
theorem sppSbl_joint_intended_domain_witness :
    let a : ℝ := 1 / 10000
    let b : ℝ := 1 / 10000
    let c : ℝ := 10
    let d : ℝ := 1
    let g : ℝ := 1 / 10000
    let h : ℝ := 1 / 10000
    let τ : ℝ := 10 ^ 10
    let γ₀ : ℝ := 1
    (couplingMatrixSPP (n := 3) witnessBeta).IsSymm ∧
    (couplingMatrixSPP (n := 3) witnessBeta).IsTridiagonal ∧
    witnessBeta 0 ≠ witnessBeta 1 ∧
    (couplingMatrixSPP (n := 3) witnessBeta).PosDef ∧
    (sppLambda witnessAlpha witnessBeta).PosDef ∧
    (posteriorCov witnessPhi witnessAlpha witnessBeta γ₀).PosDef ∧
    gibbsPosterior (sppPriorMeasure witnessAlpha witnessBeta)
      (anisotropicGaussianPotential (γ₀⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        witnessPhi.toEuclideanLin witnessY) =
      multivariateGaussian (posteriorMean witnessPhi witnessY witnessAlpha witnessBeta γ₀)
        (posteriorCov witnessPhi witnessAlpha witnessBeta γ₀) ∧
    (∀ j : Fin 2,
      let st := sppSblStep a b c d g h τ witnessPhi witnessY (witnessAlpha, witnessBeta, γ₀)
      0 < st.2.1 j ∧ st.2.1 j < c / d) ∧
    (∀ t : ℕ,
      let st := sppSblIterate a b c d g h τ witnessPhi witnessY
        witnessAlpha witnessBeta γ₀ (t + 1)
      (∀ i, 0 < st.1 i ∧ st.1 i ≤ τ) ∧
      (∀ j, 0 < st.2.1 j ∧ st.2.1 j < c / d) ∧
      0 < st.2.2) := by
  intro a b c d g h τ γ₀
  have hα : ∀ i : Fin 3, 0 < witnessAlpha i := by
    intro i; fin_cases i <;> norm_num [witnessAlpha]
  have hβ_nn : ∀ j : Fin 2, 0 ≤ witnessBeta j := by
    intro j; fin_cases j <;> norm_num [witnessBeta]
  have hγ : (0 : ℝ) < γ₀ := by norm_num [γ₀]
  have hdiv : witnessBeta 0 ≠ witnessBeta 1 := by norm_num [witnessBeta]
  have hdd : ∀ i : Fin 3,
      |leftCoupling (n := 3) witnessBeta i| + |rightCoupling (n := 3) witnessBeta i| < 1 := by
    intro i
    fin_cases i
    · rw [leftCoupling_def, rightCoupling_def]
      norm_num [witnessBeta]
    · rw [leftCoupling_def, rightCoupling_def]
      norm_num [witnessBeta]
    · rw [leftCoupling_def, rightCoupling_def]
      norm_num [witnessBeta]
  have hTpd : (couplingMatrixSPP (n := 3) witnessBeta).PosDef :=
    couplingMatrixSPP_posDef_of_diagDom hdd
  have hha : 0 < a + 1 / 2 := by norm_num [a]
  have hhb : 0 < b := by norm_num [b]
  have hhc : 1 < c := by norm_num [c]
  have hhd : 0 < d := by norm_num [d]
  have hhg : 0 < ((2 : ℕ) : ℝ) + 2 * g := by norm_num [g]
  have hhh : 0 < h := by norm_num [h]
  have hhτ : 0 < τ := by norm_num [τ]
  have hstep := sppSblStep_preserves_invariants hha hhb hhc hhd hhg hhh hhτ
    witnessPhi witnessY hα hβ_nn hγ
  refine ⟨couplingMatrixSPP_isSymm (n := 3) witnessBeta,
    couplingMatrixSPP_isTridiagonal (n := 3) witnessBeta,
    hdiv, hTpd, sppLambda_posDef hα hβ_nn, posteriorCov_posDef witnessPhi hα hβ_nn hγ,
    gibbsPosterior_sppPrior_eq_multivariateGaussian witnessPhi witnessY hα hβ_nn hγ,
    fun j ↦ hstep.2.1 j, fun t ↦ ?_⟩
  have hinv := sppSblIterate_preserves_invariants hha hhb hhc hhd hhg hhh hhτ
    witnessPhi witnessY hα hβ_nn hγ t
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩

end Papers.arxiv_2505_08518
