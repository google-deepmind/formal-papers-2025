module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.Assumptions
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Mini-Batch Strong-Form RDM Estimator Variance Analysis (`arXiv:2506.20308v2`)

This module formalizes the normalized sampling density `\tilde{p}`, the mini-batch strong-form
and minimax RDM estimators, and the strong-form unbiasedness, exact variance decomposition, and
asymptotic `\mathcal{O}(1 / M)` variance bound from Appendix B (`sec_variance`) and
Eq. (21) (Section 2.3) of `arXiv:2506.20308v2` under standard Lean axioms. Minimax
variance formulas and finite-space variance counterexamples are proved in `MinimaxVariance.lean`.

## Main declarations

- `Papers.arxiv_2506_20308.normalizedWeightPdf`, `rdmLoss_eq_mul_normalizedWeightPdf`: normalized
  density `\tilde{p}(t, x) = p(t, x) / (T - h)` (Eq. (161)).
- `Papers.arxiv_2506_20308.residualCondMean`, `residualCondVar`: conditional mean `\mu(t, x)`
  and conditional variance `\sigma^2(t, x)` of the RDM residual.
- `Papers.arxiv_2506_20308.strongRdmPointEstimator`, `strongMiniBatchRdmLoss`,
  `strongRdmSampleFamily`: split-sample strong-form RDM mini-batch estimator
  (Eqs. (158)–(160)).
- `Papers.arxiv_2506_20308.minimaxSampleVec`, `minimaxMiniBatchSqEstimator`,
  `minimaxSampleFamily`: split-sample minimax Galerkin estimator (Eq. (167)).
- `Papers.arxiv_2506_20308.strongMiniBatchRdmLoss_integral_eq`,
  `strongMiniBatchRdmLoss_integral_eq_rdmLoss_div`: unbiasedness of `\hat{L}_{\mathrm{rdm}}`.
- `Papers.arxiv_2506_20308.strongMiniBatchRdmLoss_variance_eq`,
  `strongMiniBatchRdmLoss_variance_le`, `strongMiniBatchRdmLoss_variance_eq_of_mean_zero`: exact
  repaired variance formula, `\mathcal{O}(1 / M)` bound, and `\mathcal{O}(1 / (M K^2))`
  zero-mean specialization.

## Source correspondence

- Section 2.3, equation `(eq_varLrdm)` (`manuscript_r1.tex:499-504`).
- Appendix B (`sec_variance`), equations `(eq_Lrdm_mini)`–`(eq_VarLrdm_final)` and `(eq_hatL)`
  (`manuscript_r1.tex:2060-2126`).

## Formalization Notes

In `manuscript_r1.tex:2102-2112`, `(eq_Evar)` and `(eq_VarLrdm_final)` omit cross-covariance terms
`2 K^2 (K - 1) \mu(W_1)^2 \sigma^2(W_1)`; `strongMiniBatchRdmLoss_variance_eq` proves the exact
formula (see `not_eq_VarLrdm_final_literal` in `MinimaxVariance.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

/-! ### 1. Normalized Sampling Density and Mini-Batch Estimators -/

section DensityAndEstimators

/-- Normalized sampling density `\tilde{p}(t, x) = p(t, x) / (T - h)` on `[0, T - h] × ℝ^d`
(Eq. (161)). -/
noncomputable def normalizedWeightPdf {d : ℕ} (p : ℝ → Euc d → ℝ) (T h : ℝ)
    (t : ℝ) (x : Euc d) : ℝ := p t x / (T - h)

theorem normalizedWeightPdf_def {d : ℕ} (p : ℝ → Euc d → ℝ) (T h : ℝ) :
    normalizedWeightPdf p T h = fun t x ↦ p t x / (T - h) := by rfl

@[simp, grind =]
theorem normalizedWeightPdf_apply {d : ℕ} (p : ℝ → Euc d → ℝ) (T h : ℝ)
    (t : ℝ) (x : Euc d) : normalizedWeightPdf p T h t x = p t x / (T - h) := by rfl

theorem normalizedWeightPdf_nonneg {d : ℕ} {p : ℝ → Euc d → ℝ} {T h : ℝ}
    (hTh : 0 ≤ T - h) {t : ℝ} {x : Euc d} (hp : 0 ≤ p t x) :
    0 ≤ normalizedWeightPdf p T h t x := by
  rw [normalizedWeightPdf_apply]; exact div_nonneg hp hTh

theorem normalizedWeightPdf_integral_eq_one {d : ℕ} {p : ℝ → Euc d → ℝ} {T h : ℝ}
    (hTh : 0 < T - h)
    (hNorm : ∫ t in Set.Icc 0 (T - h), ∫ x : Euc d, p t x = T - h) :
    ∫ t in Set.Icc 0 (T - h), ∫ x : Euc d, normalizedWeightPdf p T h t x = 1 := by
  simp_rw [normalizedWeightPdf_apply, div_eq_mul_inv, integral_mul_const]
  rw [hNorm, mul_inv_cancel₀ hTh.ne']

/-- Probability density normalization for `\tilde{p}` (Eq. (161)). -/
theorem normalizedWeightPdf_isProbDensity {d : ℕ} {p : ℝ → Euc d → ℝ} {T h : ℝ}
    (hTh : 0 < T - h) (hp : ∀ t ∈ Set.Icc 0 (T - h), ∀ x : Euc d, 0 ≤ p t x)
    (hNorm : ∫ t in Set.Icc 0 (T - h), ∫ x : Euc d, p t x = T - h) :
    (∀ t ∈ Set.Icc 0 (T - h), ∀ x : Euc d, 0 ≤ normalizedWeightPdf p T h t x) ∧
      ∫ t in Set.Icc 0 (T - h), ∫ x : Euc d, normalizedWeightPdf p T h t x = 1 :=
  ⟨fun t ht x ↦ normalizedWeightPdf_nonneg hTh.le (hp t ht x),
    normalizedWeightPdf_integral_eq_one hTh hNorm⟩

/-- Relation between the continuous RDM loss Eq. (20) and the `\tilde{p}`-weighted
expectation. -/
theorem rdmLoss_eq_mul_normalizedWeightPdf {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (p : ℝ → Euc d → ℝ)
    (T h : ℝ) (vHat : ℝ → Euc d → ℝ) (hTh : T - h ≠ 0) :
    rdmLoss P ξ μ σ f p T h vHat =
      (T - h) * ∫ t in Set.Icc 0 (T - h), ∫ x : Euc d,
        |∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P| ^ 2 *
          normalizedWeightPdf p T h t x := by
  rw [rdmLoss_def]
  simp_rw [normalizedWeightPdf_apply, ← mul_div_assoc, div_eq_mul_inv, integral_mul_const]
  rw [mul_left_comm, mul_inv_cancel₀ hTh, mul_one]

/-- Conditional expectation `\mu(t, x) = \mathbb{E}[R(t, x, \xi; \hat{v})]` of the RDM residual
given `(t, x)`. -/
noncomputable def residualCondMean {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ)
    (vHat : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  ∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P

theorem residualCondMean_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) :
    residualCondMean P ξ μ σ f h vHat =
      fun t x ↦ ∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P := by rfl

@[simp, grind =]
theorem residualCondMean_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ)
    (vHat : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    residualCondMean P ξ μ σ f h vHat t x =
      ∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂P := by rfl

/-- Conditional variance `\sigma^2(t, x) = \mathrm{Var}(R(t, x, \xi; \hat{v}))` of the RDM
residual given `(t, x)`. -/
noncomputable def residualCondVar {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ)
    (vHat : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  Var[fun ω ↦ rdmResidual μ σ f h vHat t x (ξ ω); P]

theorem residualCondVar_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) :
    residualCondVar P ξ μ σ f h vHat =
      fun t x ↦ Var[fun ω ↦ rdmResidual μ σ f h vHat t x (ξ ω); P] := by rfl

@[simp, grind =]
theorem residualCondVar_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → Euc q) (μ : ℝ → Euc d → ℝ → Euc d)
    (σ : ℝ → Euc d → ℝ → Mat d q) (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ)
    (vHat : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    residualCondVar P ξ μ σ f h vHat t x =
      Var[fun ω ↦ rdmResidual μ σ f h vHat t x (ξ ω); P] := by rfl

/-- Split-sample point estimator `R_m^2` from Eq. (160) and Eq. (159). -/
noncomputable def strongRdmPointEstimator {Ω : Type*} {d q : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (K m : ℕ) (ω : Ω) : ℝ :=
  ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m k ω)) *
    ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m (K + k) ω))

theorem strongRdmPointEstimator_def {Ω : Type*} {d q : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (K m : ℕ) :
    strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K m = fun ω ↦
      ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m k ω)) *
        ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m (K + k) ω)) := by rfl

@[simp, grind =]
theorem strongRdmPointEstimator_apply {Ω : Type*} {d q : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (K m : ℕ) (ω : Ω) :
    strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K m ω =
      ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m k ω)) *
        ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m (K + k) ω)) := by rfl

/-- Mini-batch strong-form RDM loss estimator `\hat{L}_{\mathrm{rdm}}(\hat{v})` from
Eq. (158). -/
noncomputable def strongMiniBatchRdmLoss {Ω : Type*} {d q : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (M K : ℕ) (ω : Ω) : ℝ :=
  (1 / (M : ℝ)) * ∑ m ∈ Finset.range M,
    strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K m ω

theorem strongMiniBatchRdmLoss_def {Ω : Type*} {d q : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (M K : ℕ) :
    strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K = fun ω ↦
      (1 / (M : ℝ)) * ∑ m ∈ Finset.range M,
        strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K m ω := by rfl

@[simp, grind =]
theorem strongMiniBatchRdmLoss_apply {Ω : Type*} {d q : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (M K : ℕ) (ω : Ω) :
    strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K ω =
      (1 / (M : ℝ)) * ∑ m ∈ Finset.range M,
        strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K m ω := by rfl

/-- Combined sample family `{(t_m, x_m)}_{m < M}` and `{\xi_{m, k}}_{m < M, k < 2K}` indexed on
`Fin M ⊕ (Fin M × Fin (2 * K))` for expressing mutual independence cleanly. -/
def strongRdmSampleFamily {Ω : Type*} {d q : ℕ}
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (M K : ℕ) :
    Fin M ⊕ (Fin M × Fin (2 * K)) → Ω → (ℝ × Euc d) ⊕ Euc q
  | Sum.inl m => fun ω ↦ Sum.inl (tSamp m.1 ω, xSamp m.1 ω)
  | Sum.inr p => fun ω ↦ Sum.inr (ξSamp p.1.1 p.2.1 ω)

@[simp, grind =]
theorem strongRdmSampleFamily_inl {Ω : Type*} {d q : ℕ}
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (M K : ℕ)
    (m : Fin M) (ω : Ω) :
    strongRdmSampleFamily tSamp xSamp ξSamp M K (Sum.inl m) ω =
      Sum.inl (tSamp m.1 ω, xSamp m.1 ω) := by rfl

@[simp, grind =]
theorem strongRdmSampleFamily_inr {Ω : Type*} {d q : ℕ}
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (M K : ℕ)
    (p : Fin M × Fin (2 * K)) (ω : Ω) :
    strongRdmSampleFamily tSamp xSamp ξSamp M K (Sum.inr p) ω =
      Sum.inr (ξSamp p.1.1 p.2.1 ω) := by rfl

/-- Vector-valued minimax residual sample `U_m = R_{m, 1} \rho(t_m, x_m) \in \mathbb{R}^r`. -/
noncomputable def minimaxSampleVec {Ω : Type*} {d q r : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (m : ℕ) (ω : Ω) : Euc r :=
  rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m 0 ω) • ρ (tSamp m ω) (xSamp m ω)

theorem minimaxSampleVec_def {Ω : Type*} {d q r : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (m : ℕ) :
    minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp m = fun ω ↦
      rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m 0 ω) •
        ρ (tSamp m ω) (xSamp m ω) := by rfl

@[simp, grind =]
theorem minimaxSampleVec_apply {Ω : Type*} {d q r : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (m : ℕ) (ω : Ω) :
    minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp m ω =
      rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m 0 ω) •
        ρ (tSamp m ω) (xSamp m ω) := by rfl

/-- Split-sample minimax estimator `|\hat{L}(\hat{v}, \rho)|^2` from Eq. (167). -/
noncomputable def minimaxMiniBatchSqEstimator {Ω : Type*} {d q r : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (M K : ℕ) (ω : Ω) : ℝ :=
  inner ℝ
    ((1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K),
      minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp m ω)
    ((1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K),
      minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp (M * K + m) ω)

theorem minimaxMiniBatchSqEstimator_def {Ω : Type*} {d q r : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (M K : ℕ) :
    minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp M K = fun ω ↦
      inner ℝ
        ((1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K),
          minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp m ω)
        ((1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K),
          minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp (M * K + m) ω) := by rfl

@[simp, grind =]
theorem minimaxMiniBatchSqEstimator_apply {Ω : Type*} {d q r : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (M K : ℕ) (ω : Ω) :
    minimaxMiniBatchSqEstimator μ σ f h vHat ρ tSamp xSamp ξSamp M K ω =
      inner ℝ
        ((1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K),
          minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp m ω)
        ((1 / ((M : ℝ) * (K : ℝ))) • ∑ m ∈ Finset.range (M * K),
          minimaxSampleVec μ σ f h vHat ρ tSamp xSamp ξSamp (M * K + m) ω) := by rfl

/-- Combined minimax sample family `{((t_m, x_m), \xi_{m, 1})}_{m < 2MK}` indexed on
`Fin (2 * (M * K))` for expressing mutual independence across the `2MK` split samples. -/
def minimaxSampleFamily {Ω : Type*} {d q : ℕ}
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (M K : ℕ) : Fin (2 * (M * K)) → Ω → (ℝ × Euc d) × Euc q :=
  fun m ω ↦ ((tSamp m.1 ω, xSamp m.1 ω), ξSamp m.1 0 ω)

theorem minimaxSampleFamily_def {Ω : Type*} {d q : ℕ}
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (M K : ℕ) :
    minimaxSampleFamily tSamp xSamp ξSamp M K =
      fun m ω ↦ ((tSamp m.1 ω, xSamp m.1 ω), ξSamp m.1 0 ω) := by rfl

@[simp, grind =]
theorem minimaxSampleFamily_apply {Ω : Type*} {d q : ℕ}
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (M K : ℕ)
    (m : Fin (2 * (M * K))) (ω : Ω) :
    minimaxSampleFamily tSamp xSamp ξSamp M K m ω =
      ((tSamp m.1 ω, xSamp m.1 ω), ξSamp m.1 0 ω) := by rfl

end DensityAndEstimators

/-! ### 2. Conditional Moment and Independence Helpers -/

section CondExpHelpers

private lemma ae_eq_condExpGiven_of_indepFun {Ω γ β : Type*}
    [MeasurableSpace Ω] [mγ : MeasurableSpace γ] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → γ} {Z : Ω → β}
    (hW : Measurable W) (hZ : Measurable Z) (hInd : IndepFun W Z P)
    {Ψ : γ × β → ℝ} (hΨ : Measurable Ψ) (hInt : Integrable (fun ω ↦ Ψ (W ω, Z ω)) P) :
    condExpGiven W (fun ω ↦ Ψ (W ω, Z ω)) P =ᵐ[P] fun ω ↦ ∫ z, Ψ (W ω, z) ∂(P.map Z) := by
  let g : γ → ℝ := fun w ↦ ∫ z, Ψ (w, z) ∂(P.map Z)
  have hg_sm : StronglyMeasurable g := hΨ.stronglyMeasurable.integral_prod_right'
  have hmap : P.map (fun ω ↦ (W ω, Z ω)) = (P.map W).prod (P.map Z) :=
    hInd.map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable
  have hInt_prod : Integrable Ψ ((P.map W).prod (P.map Z)) := by
    rw [← hmap]
    exact (integrable_map_measure hΨ.aestronglyMeasurable
      (hW.aemeasurable.prodMk hZ.aemeasurable)).mpr hInt
  have hg_int : Integrable (g ∘ W) P :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hW.aemeasurable).mp
      hInt_prod.integral_prod_left
  have hgW_sm : StronglyMeasurable[mγ.comap W] (g ∘ W) :=
    hg_sm.comp_measurable (comap_measurable W)
  rw [condExpGiven_def]; symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hInt
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hgW_sm.aestronglyMeasurable
  rintro s ⟨t, ht, rfl⟩ _
  have hs_W : MeasurableSet (W ⁻¹' t) := hW ht
  have hL : ∫ ω in W ⁻¹' t, (g ∘ W) ω ∂P = ∫ w in t, g w ∂(P.map W) := by
    have hind : (W ⁻¹' t).indicator (g ∘ W) = fun ω ↦ t.indicator g (W ω) := by
      ext ω; by_cases hω : W ω ∈ t <;> simp [Set.indicator, hω]
    rw [← integral_indicator hs_W, ← integral_indicator ht, hind,
      ← integral_map hW.aemeasurable (hg_sm.indicator ht).aestronglyMeasurable]
  have hR : ∫ ω in W ⁻¹' t, Ψ (W ω, Z ω) ∂P =
      ∫ p in t ×ˢ Set.univ, Ψ p ∂((P.map W).prod (P.map Z)) := by
    have hind : (W ⁻¹' t).indicator (fun ω ↦ Ψ (W ω, Z ω)) =
        fun ω ↦ (t ×ˢ Set.univ).indicator Ψ (W ω, Z ω) := by
      ext ω; by_cases hω : W ω ∈ t <;> simp [Set.indicator, hω]
    rw [← integral_indicator hs_W, ← integral_indicator (ht.prod MeasurableSet.univ), hind,
      ← hmap, integral_map (hW.aemeasurable.prodMk hZ.aemeasurable)
        (hΨ.stronglyMeasurable.indicator (ht.prod MeasurableSet.univ)).aestronglyMeasurable]
  have hFub : ∫ p in t ×ˢ Set.univ, Ψ p ∂((P.map W).prod (P.map Z)) =
      ∫ w in t, g w ∂(P.map W) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod Ψ (hInt_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  exact hL.trans (hR.trans hFub).symm

private noncomputable def splitHalfAvgProd (K : ℕ) (v : Fin (2 * K) → ℝ) : ℝ :=
  ((1 / (K : ℝ)) * ∑ k : Fin K, v ⟨k.1, by omega⟩) *
    ((1 / (K : ℝ)) * ∑ k : Fin K, v ⟨K + k.1, by omega⟩)

private lemma measurable_splitHalfAvgProd (K : ℕ) : Measurable (splitHalfAvgProd K) := by
  refine Measurable.mul ?_ ?_ <;>
    exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)

private noncomputable def rawSplitEst {Ω : Type*} {d q : ℕ} (R : ℝ → Euc d → Euc q → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q)
    (K m : ℕ) (ω : Ω) : ℝ :=
  splitHalfAvgProd K fun k : Fin (2 * K) ↦ R (tSamp m ω) (xSamp m ω) (ξSamp m k.1 ω)

private lemma strongRdmPointEstimator_eq_rawSplitEst {Ω : Type*} {d q : ℕ}
    (μ : ℝ → Euc d → ℝ → Euc d) (σ : ℝ → Euc d → ℝ → Mat d q)
    (f : ℝ → Euc d → ℝ → ℝ) (h : ℝ) (vHat : ℝ → Euc d → ℝ)
    (tSamp : ℕ → Ω → ℝ) (xSamp : ℕ → Ω → Euc d) (ξSamp : ℕ → ℕ → Ω → Euc q) (K m : ℕ) :
    strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K m =
      rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m := by
  ext ω
  simp only [strongRdmPointEstimator_apply, rawSplitEst, splitHalfAvgProd]
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m k ω)) K,
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    rdmResidual μ σ f h vHat (tSamp m ω) (xSamp m ω) (ξSamp m (K + k) ω)) K]

section RawSplitSetup

variable {Ω : Type*} [MeasurableSpace Ω] {d q M K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {R : ℝ → Euc d → Euc q → ℝ} {tSamp : ℕ → Ω → ℝ} {xSamp : ℕ → Ω → Euc d}
  {ξSamp : ℕ → ℕ → Ω → Euc q} {ξRef : Ω → Euc q}
  (hT : ∀ m < M, Measurable (tSamp m)) (hX : ∀ m < M, Measurable (xSamp m))
  (hξ : ∀ m < M, ∀ k < 2 * K, Measurable (ξSamp m k))
  (hR : Measurable fun p : (ℝ × Euc d) × Euc q ↦ R p.1.1 p.1.2 p.2)
  (hIndep : iIndepFun (strongRdmSampleFamily tSamp xSamp ξSamp M K) P)
  (hIdTX : ∀ m < M, IdentDistrib (fun ω ↦ (tSamp m ω, xSamp m ω))
    (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P P)
  (hIdξ : ∀ m < M, ∀ k < 2 * K, IdentDistrib (ξSamp m k) ξRef P P)
  (hM : 1 ≤ M) (hK : 1 ≤ K)

omit [IsProbabilityMeasure P] in
include hT hX hξ in
private lemma measurable_strongRdmSampleFamily :
    ∀ i : Fin M ⊕ (Fin M × Fin (2 * K)),
      Measurable (strongRdmSampleFamily tSamp xSamp ξSamp M K i)
  | Sum.inl i => measurable_inl.comp ((hT i.1 i.2).prodMk (hX i.1 i.2))
  | Sum.inr ⟨i, k⟩ => measurable_inr.comp (hξ i.1 i.2 k.1 k.2)

omit [IsProbabilityMeasure P] in
include hT hX hξ hIndep in
private lemma indepFun_strongRdm_W_xi {m : ℕ} (hm : m < M) :
    IndepFun (fun ω ↦ (tSamp m ω, xSamp m ω)) (fun ω (k : Fin (2 * K)) ↦ ξSamp m k.1 ω) P := by
  let mIdx : Fin M := ⟨m, hm⟩
  let S₁ : Finset (Fin M ⊕ (Fin M × Fin (2 * K))) := {Sum.inl mIdx}
  let S₂ : Finset (Fin M ⊕ (Fin M × Fin (2 * K))) :=
    Finset.image (fun k : Fin (2 * K) ↦ Sum.inr (mIdx, k)) Finset.univ
  have hDisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [S₁, Finset.mem_singleton, S₂, Finset.mem_image, Finset.mem_univ, true_and]
      at hx1 hx2
    rcases hx2 with ⟨_, h⟩; rw [hx1] at h; cases h
  have hSub := hIndep.indepFun_finset S₁ S₂ hDisj
    (measurable_strongRdmSampleFamily hT hX hξ)
  let g₁ : (S₁ → (ℝ × Euc d) ⊕ Euc q) → ℝ × Euc d := fun f ↦
    Sum.elim id (fun _ ↦ ((0 : ℝ), (0 : Euc d))) (f ⟨Sum.inl mIdx, Finset.mem_singleton_self _⟩)
  let g₂ : (S₂ → (ℝ × Euc d) ⊕ Euc q) → Fin (2 * K) → Euc q := fun f k ↦
    Sum.elim (fun _ ↦ (0 : Euc q)) id
      (f ⟨Sum.inr (mIdx, k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
  exact hSub.comp
    (show Measurable g₁ from (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _))
    (show Measurable g₂ from measurable_pi_iff.mpr fun _ ↦
      (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _))

omit [IsProbabilityMeasure P] in
include hIndep in
private lemma iIndepFun_strongRdm_xi {m : ℕ} (hm : m < M) :
    iIndepFun (fun (k : Fin (2 * K)) ω ↦ ξSamp m k.1 ω) P := by
  let f : Fin (2 * K) → Fin M ⊕ (Fin M × Fin (2 * K)) := fun k ↦ Sum.inr (⟨m, hm⟩, k)
  have hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  exact (hIndep.precomp hf).comp (fun _ ↦ Sum.elim (fun _ ↦ (0 : Euc q)) id)
    (fun _ ↦ measurable_const.sumElim measurable_id)

include hT hX hξ hIndep hIdTX hIdξ hM in
private lemma identDistrib_strongRdm_block {m : ℕ} (hm : m < M) :
    IdentDistrib
      (fun ω ↦ ((tSamp m ω, xSamp m ω), fun k : Fin (2 * K) ↦ ξSamp m k.1 ω))
      (fun ω ↦ ((tSamp 0 ω, xSamp 0 ω), fun k : Fin (2 * K) ↦ ξSamp 0 k.1 ω)) P P := by
  have hId_xi : IdentDistrib (fun ω (k : Fin (2 * K)) ↦ ξSamp m k.1 ω)
      (fun ω (k : Fin (2 * K)) ↦ ξSamp 0 k.1 ω) P P :=
    IdentDistrib.pi (fun k ↦ (hIdξ m hm k.1 k.2).trans (hIdξ 0 hM k.1 k.2).symm)
      (iIndepFun_strongRdm_xi hIndep hm) (iIndepFun_strongRdm_xi hIndep hM)
  exact (hIdTX m hm).prodMk hId_xi
    (indepFun_strongRdm_W_xi hT hX hξ hIndep hm) (indepFun_strongRdm_W_xi hT hX hξ hIndep hM)

omit [IsProbabilityMeasure P] in
include hξ hIndep hIdξ in
private lemma map_strongRdm_xi_eq_pi {m : ℕ} (hm : m < M) :
    P.map (fun ω (k : Fin (2 * K)) ↦ ξSamp m k.1 ω) =
      Measure.pi (fun _ : Fin (2 * K) ↦ P.map ξRef) := by
  have hmap := (iIndepFun_strongRdm_xi hIndep hm).map_fun_eq_pi_map
    (fun (k : Fin (2 * K)) ↦ (hξ m hm k.1 k.2).aemeasurable)
  have heq : (fun k : Fin (2 * K) ↦ P.map (fun ω ↦ ξSamp m k.1 ω)) = fun _ ↦ P.map ξRef :=
    funext fun (k : Fin (2 * K)) ↦ (hIdξ m hm k.1 k.2).map_eq
  rw [hmap, heq]

include hT hX hξ hR hIndep hIdTX hIdξ hM hK in
private lemma rawSplit_residual_memLp {p : ℝ≥0∞}
    (hMem : MemLp (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) p P)
    {m k : ℕ} (hm : m < M) (hk : k < 2 * K) :
    MemLp (fun ω ↦ R (tSamp m ω) (xSamp m ω) (ξSamp m k ω)) p P := by
  have hBlock := identDistrib_strongRdm_block hT hX hξ hIndep hIdTX hIdξ hM hm
  have hm_ind := indepFun_strongRdm_W_xi hT hX hξ hIndep hm
  have hId_0 : IdentDistrib (fun ω ↦ R (tSamp m ω) (xSamp m ω) (ξSamp m k ω))
      (fun ω ↦ R (tSamp m ω) (xSamp m ω) (ξSamp m 0 ω)) P P :=
    ((IdentDistrib.refl ((hT m hm).prodMk (hX m hm)).aemeasurable).prodMk
      ((hIdξ m hm k hk).trans (hIdξ m hm 0 (by omega)).symm)
      (hm_ind.comp measurable_id (measurable_pi_apply (⟨k, hk⟩ : Fin (2 * K))))
      (hm_ind.comp measurable_id (measurable_pi_apply (⟨0, by omega⟩ : Fin (2 * K))))).comp hR
  have hId_m0 : IdentDistrib (fun ω ↦ R (tSamp m ω) (xSamp m ω) (ξSamp m 0 ω))
      (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) P P :=
    hBlock.comp (hR.comp (measurable_fst.prodMk
      ((measurable_pi_apply (⟨0, by omega⟩ : Fin (2 * K))).comp measurable_snd)))
  exact (hId_0.trans hId_m0).symm.memLp_snd hMem

include hT hX hξ hR hIndep hIdTX hIdξ hM hK in
private lemma rawSplit_halfAvg_memLp {p : ℝ≥0∞}
    (hMem : MemLp (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) p P)
    {m offset : ℕ} (hm : m < M) (hoff : offset + K ≤ 2 * K) :
    MemLp (fun ω ↦
      (1 / (K : ℝ)) * ∑ k : Fin K, R (tSamp m ω) (xSamp m ω) (ξSamp m (offset + k.1) ω)) p P :=
  (memLp_finsetSum Finset.univ fun k _ ↦
    rawSplit_residual_memLp hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem hm (by omega)).const_mul _

include hT hX hξ hR in
private lemma measurable_rawSplitEst {m : ℕ} (hm : m < M) :
    Measurable (rawSplitEst R tSamp xSamp ξSamp K m) :=
  (measurable_splitHalfAvgProd K).comp (measurable_pi_iff.mpr fun k ↦
    hR.comp (((hT m hm).prodMk (hX m hm)).prodMk (hξ m hm k.1 k.2)))

include hT hX hξ hR hIndep hIdTX hIdξ hM hK in
private lemma rawSplitEst_memLp_two
    (hMem4 : MemLp (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P)
    {m : ℕ} (hm : m < M) :
    MemLp (rawSplitEst R tSamp xSamp ξSamp K m) 2 P := by
  let A : Ω → ℝ := fun ω ↦
    (1 / (K : ℝ)) * ∑ k : Fin K, R (tSamp m ω) (xSamp m ω) (ξSamp m (0 + k.1) ω)
  let B : Ω → ℝ := fun ω ↦
    (1 / (K : ℝ)) * ∑ k : Fin K, R (tSamp m ω) (xSamp m ω) (ξSamp m (K + k.1) ω)
  have hA4 := rawSplit_halfAvg_memLp hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 hm
    (offset := 0) (by omega)
  have hB4 := rawSplit_halfAvg_memLp hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 hm
    (offset := K) (by omega)
  have hsq2 : ∀ {g : Ω → ℝ}, MemLp g 4 P → MemLp (fun ω ↦ g ω ^ 2) 2 P := fun {g} hg ↦ by
    refine (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable.pow 2)).mpr ?_
    refine (hg.integrable_norm_pow (p := 4) (by norm_num)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.pow_apply, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
  refine (memLp_two_iff_integrable_sq
    (measurable_rawSplitEst hT hX hξ hR hm).aestronglyMeasurable).mpr ?_
  rw [show (fun ω ↦ rawSplitEst R tSamp xSamp ξSamp K m ω ^ 2) =
      (fun ω ↦ A ω ^ 2) * (fun ω ↦ B ω ^ 2) by
    ext ω; simp [rawSplitEst, splitHalfAvgProd, A, B, mul_pow]]
  exact (hsq2 hA4).integrable_mul (hsq2 hB4)

include hT hX hξ hR hIndep hIdTX hIdξ hM hK in
private lemma integrable_rawSplitEst
    (hMem2 : MemLp (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 2 P)
    {m : ℕ} (hm : m < M) :
    Integrable (rawSplitEst R tSamp xSamp ξSamp K m) P := by
  have hA2 := rawSplit_halfAvg_memLp hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem2 hm
    (offset := 0) (by omega)
  have hB2 := rawSplit_halfAvg_memLp hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem2 hm
    (offset := K) (by omega)
  rw [show rawSplitEst R tSamp xSamp ξSamp K m =
      (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, R (tSamp m ω) (xSamp m ω) (ξSamp m (0 + k.1) ω)) *
      (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, R (tSamp m ω) (xSamp m ω) (ξSamp m (K + k.1) ω)) by
    ext ω; simp [rawSplitEst, splitHalfAvgProd]]
  exact hA2.integrable_mul hB2

omit [IsProbabilityMeasure P] in
include hT hX hξ hR hIndep in
private lemma indepFun_rawSplitEst {m₁ m₂ : ℕ} (hm₁ : m₁ < M) (hm₂ : m₂ < M) (hne : m₁ ≠ m₂) :
    IndepFun (rawSplitEst R tSamp xSamp ξSamp K m₁)
      (rawSplitEst R tSamp xSamp ξSamp K m₂) P := by
  let S : Fin M → Finset (Fin M ⊕ (Fin M × Fin (2 * K))) := fun m ↦
    insert (Sum.inl m) (Finset.image (fun k : Fin (2 * K) ↦ Sum.inr (m, k)) Finset.univ)
  let m₁Idx : Fin M := ⟨m₁, hm₁⟩
  let m₂Idx : Fin M := ⟨m₂, hm₂⟩
  have hDisj : Disjoint (S m₁Idx) (S m₂Idx) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with rfl | ⟨_, rfl⟩ <;> rcases hx2 with h | ⟨_, h⟩
    · exact hne (Fin.mk.inj (Sum.inl.inj h))
    · cases h
    · cases h
    · exact hne (Fin.mk.inj (Prod.mk.inj (Sum.inr.inj h)).1).symm
  have hSub := hIndep.indepFun_finset (S m₁Idx) (S m₂Idx) hDisj
    (measurable_strongRdmSampleFamily hT hX hξ)
  let evalEst : ∀ m : Fin M, (S m → (ℝ × Euc d) ⊕ Euc q) → ℝ := fun m γ ↦
    let tx := Sum.elim id (fun _ ↦ ((0 : ℝ), (0 : Euc d)))
      (γ ⟨Sum.inl m, Finset.mem_insert_self _ _⟩)
    splitHalfAvgProd K fun k : Fin (2 * K) ↦
      R tx.1 tx.2 (Sum.elim (fun _ ↦ (0 : Euc q)) id (γ ⟨Sum.inr (m, k),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩))
  have hevalM : ∀ m : Fin M, Measurable (evalEst m) := fun m ↦
    (measurable_splitHalfAvgProd K).comp (measurable_pi_iff.mpr fun k ↦
      hR.comp (((measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)).prodMk
        ((measurable_const.sumElim measurable_id).comp (measurable_pi_apply _))))
  exact hSub.comp (hevalM m₁Idx) (hevalM m₂Idx)

end RawSplitSetup

end CondExpHelpers

/-! ### 3. Conditional Moments, Unbiasedness, and Strong-Form RDM Variance -/

section StrongRdmAnalysis

private noncomputable def rawMean {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξRef : Ω → Euc q) (R : ℝ → Euc d → Euc q → ℝ)
    (t : ℝ) (x : Euc d) : ℝ :=
  ∫ ω, R t x (ξRef ω) ∂P

private noncomputable def rawVar {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξRef : Ω → Euc q) (R : ℝ → Euc d → Euc q → ℝ)
    (t : ℝ) (x : Euc d) : ℝ :=
  Var[fun ω ↦ R t x (ξRef ω); P]

private lemma rawSplit_pi_moments {Ω : Type*} [MeasurableSpace Ω] {d q K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ℝ → Euc d → Euc q → ℝ}
    {ξRef : Ω → Euc q} (hξRef : Measurable ξRef)
    (hR : Measurable fun p : (ℝ × Euc d) × Euc q ↦ R p.1.1 p.1.2 p.2)
    (hK : 1 ≤ K) (t : ℝ) (x : Euc d)
    (hw2 : MemLp (fun z : Euc q ↦ R t x z) 2 (P.map ξRef)) :
    (∫ z, (splitHalfAvgProd K fun k ↦ R t x (z k))
        ∂(Measure.pi fun _ : Fin (2 * K) ↦ P.map ξRef) = (rawMean P ξRef R t x) ^ 2) ∧
      (∫ z, (splitHalfAvgProd K fun k ↦ R t x (z k)) ^ 2
          ∂(Measure.pi fun _ : Fin (2 * K) ↦ P.map ξRef) =
        ((rawMean P ξRef R t x) ^ 2 + rawVar P ξRef R t x / (K : ℝ)) ^ 2) := by
  let ν := Measure.pi (fun _ : Fin (2 * K) ↦ P.map ξRef)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let X : Fin (2 * K) → (Fin (2 * K) → Euc q) → ℝ := fun k z ↦ R t x (z k)
  let Afun : (Fin (2 * K) → Euc q) → ℝ := fun z ↦ (1 / (K : ℝ)) * ∑ k : Fin K, X ⟨k.1, by omega⟩ z
  let Bfun : (Fin (2 * K) → Euc q) → ℝ :=
    fun z ↦ (1 / (K : ℝ)) * ∑ k : Fin K, X ⟨K + k.1, by omega⟩ z
  have hR_w : Measurable fun z : Euc q ↦ R t x z :=
    hR.comp ((measurable_const (a := (t, x))).prodMk measurable_id)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hR_w.comp (measurable_pi_apply k)
  have hX_mem : ∀ k, MemLp (X k) 2 ν := fun k ↦
    hw2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (2 * K) ↦ P.map ξRef) k)
  have hX_mean : ∀ k, ∫ z, X k z ∂ν = rawMean P ξRef R t x := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin (2 * K) ↦ P.map ξRef) k
    rw [show ∫ z, X k z ∂ν = ∫ u, R t x u ∂(P.map ξRef) by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
          hR_w.aestronglyMeasurable],
      integral_map hξRef.aemeasurable hR_w.aestronglyMeasurable]; rfl
  have hX_var : ∀ k, Var[X k; ν] = rawVar P ξRef R t x := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin (2 * K) ↦ P.map ξRef) k
    rw [hmp.variance_fun_comp hR_w.aemeasurable,
      variance_map hR_w.aemeasurable hξRef.aemeasurable]; rfl
  have hpi_ind : iIndepFun (fun (k : Fin (2 * K)) (z : Fin (2 * K) → Euc q) ↦ z k) ν :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hX_ind : iIndepFun X ν := hpi_ind.comp (fun _ u ↦ R t x u) (fun _ ↦ hR_w)
  let S₁ : Finset (Fin (2 * K)) :=
    Finset.image (fun k : Fin K ↦ (⟨k.1, by omega⟩ : Fin (2 * K))) Finset.univ
  let S₂ : Finset (Fin (2 * K)) :=
    Finset.image (fun k : Fin K ↦ (⟨K + k.1, by omega⟩ : Fin (2 * K))) Finset.univ
  have hDisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hi1 hi2
    rcases hi1 with ⟨k1, rfl⟩; rcases hi2 with ⟨k2, h⟩; have := Fin.mk.inj h; omega
  have hAB_ind : IndepFun Afun Bfun ν := by
    have hSub := hpi_ind.indepFun_finset S₁ S₂ hDisj (fun k ↦ measurable_pi_apply k)
    let fA : (S₁ → Euc q) → ℝ := fun γ ↦ (1 / (K : ℝ)) * ∑ k : Fin K,
      R t x (γ ⟨⟨k.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    let fB : (S₂ → Euc q) → ℝ := fun γ ↦ (1 / (K : ℝ)) * ∑ k : Fin K,
      R t x (γ ⟨⟨K + k.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    exact hSub.comp
      (show Measurable fA from measurable_const.mul
        (Finset.measurable_sum _ fun _ _ ↦ hR_w.comp (measurable_pi_apply _)))
      (show Measurable fB from measurable_const.mul
        (Finset.measurable_sum _ fun _ _ ↦ hR_w.comp (measurable_pi_apply _)))
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hHalf : ∀ (idx : Fin K → Fin (2 * K)), Function.Injective idx →
      let F : (Fin (2 * K) → Euc q) → ℝ := fun z ↦ (1 / (K : ℝ)) * ∑ k : Fin K, X (idx k) z
      MemLp F 2 ν ∧ (∫ z, F z ∂ν = rawMean P ξRef R t x) ∧
        (∫ z, (F z) ^ 2 ∂ν = (rawMean P ξRef R t x) ^ 2 + rawVar P ξRef R t x / (K : ℝ)) := by
    intro idx hidx F
    have hF_mem : MemLp F 2 ν :=
      (memLp_finsetSum Finset.univ fun k _ ↦ hX_mem (idx k)).const_mul _
    have hF_mean : ∫ z, F z ∂ν = rawMean P ξRef R t x := by
      dsimp only [F]
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hX_mem _).integrable one_le_two]
      simp_rw [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, one_div, inv_mul_cancel₀ hK0, one_mul]
    have hF_var : Var[F; ν] = rawVar P ξRef R t x / (K : ℝ) := by
      dsimp only [F]
      rw [variance_const_mul, variance_fun_sum fun k ↦ hX_mem (idx k)]
      have hcov : ∀ k l : Fin K, cov[X (idx k), X (idx l); ν] =
          if k = l then rawVar P ξRef R t x else 0 := fun k l ↦ by
        by_cases hkl : k = l
        · subst hkl; simp [covariance_self (hX_meas (idx k)).aemeasurable, hX_var]
        · simp only [hkl, ↓reduceIte]
          exact (hX_ind.indepFun fun h ↦ hkl (hidx h)).covariance_eq_zero
            (hX_mem (idx k)) (hX_mem (idx l))
      simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK0]
    have hF_sq : ∫ z, (F z) ^ 2 ∂ν =
        (rawMean P ξRef R t x) ^ 2 + rawVar P ξRef R t x / (K : ℝ) := by
      have h := variance_eq_sub hF_mem
      change Var[F; ν] = (∫ z, (F z) ^ 2 ∂ν) - (∫ z, F z ∂ν) ^ 2 at h
      rw [h, hF_mean] at hF_var; linarith
    exact ⟨hF_mem, hF_mean, hF_sq⟩
  obtain ⟨hA_mem, hA_mean, hA_sq⟩ := hHalf (fun k ↦ ⟨k.1, by omega⟩) fun _ _ h ↦
    Fin.ext (Fin.mk.inj h)
  obtain ⟨hB_mem, hB_mean, hB_sq⟩ := hHalf (fun k ↦ ⟨K + k.1, by omega⟩) fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
  have hAB_sq_ind : IndepFun (fun z ↦ (Afun z) ^ 2) (fun z ↦ (Bfun z) ^ 2) ν :=
    hAB_ind.comp (Measurable.pow_const measurable_id 2) (Measurable.pow_const measurable_id 2)
  refine ⟨?_, ?_⟩
  · change ∫ z, Afun z * Bfun z ∂ν = _
    rw [hAB_ind.integral_fun_mul_eq_mul_integral (hA_mem.integrable one_le_two).aestronglyMeasurable
      (hB_mem.integrable one_le_two).aestronglyMeasurable, hA_mean, hB_mean, sq]
  · change ∫ z, (Afun z * Bfun z) ^ 2 ∂ν = _
    simp_rw [mul_pow]
    rw [hAB_sq_ind.integral_fun_mul_eq_mul_integral hA_mem.integrable_sq.aestronglyMeasurable
      hB_mem.integrable_sq.aestronglyMeasurable, hA_sq, hB_sq, sq]; ring

section RawSplitCondMoments

variable {Ω : Type*} [MeasurableSpace Ω] {d q M K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {R : ℝ → Euc d → Euc q → ℝ} {tSamp : ℕ → Ω → ℝ} {xSamp : ℕ → Ω → Euc d}
  {ξSamp : ℕ → ℕ → Ω → Euc q} {ξRef : Ω → Euc q}
  (hT : ∀ m < M, Measurable (tSamp m)) (hX : ∀ m < M, Measurable (xSamp m))
  (hξ : ∀ m < M, ∀ k < 2 * K, Measurable (ξSamp m k)) (hξRef : Measurable ξRef)
  (hR : Measurable fun p : (ℝ × Euc d) × Euc q ↦ R p.1.1 p.1.2 p.2)
  (hIndep : iIndepFun (strongRdmSampleFamily tSamp xSamp ξSamp M K) P)
  (hIdTX : ∀ m < M, IdentDistrib (fun ω ↦ (tSamp m ω, xSamp m ω))
    (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P P)
  (hIdξ : ∀ m < M, ∀ k < 2 * K, IdentDistrib (ξSamp m k) ξRef P P)
  (hM : 1 ≤ M) (hK : 1 ≤ K)

include hT hX hξ hR hIndep hIdTX hIdξ hM hK in
private lemma rawSplit_ae_memLp_residual
    (hMem2 : MemLp (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 2 P)
    {m : ℕ} (hm : m < M) :
    ∀ᵐ ω ∂P, MemLp (fun z : Euc q ↦ R (tSamp m ω) (xSamp m ω) z) 2 (P.map ξRef) := by
  let W : Ω → ℝ × Euc d := fun ω ↦ (tSamp m ω, xSamp m ω)
  have hW : Measurable W := (hT m hm).prodMk (hX m hm)
  have hInd0 : IndepFun W (ξSamp m 0) P :=
    (indepFun_strongRdm_W_xi hT hX hξ hIndep hm).comp measurable_id
      (measurable_pi_apply (⟨0, by omega⟩ : Fin (2 * K)))
  have hmap0 : P.map (fun ω ↦ (W ω, ξSamp m 0 ω)) = (P.map W).prod (P.map ξRef) := by
    rw [hInd0.map_prod_eq_prod_map_map hW.aemeasurable (hξ m hm 0 (by omega)).aemeasurable,
      (hIdξ m hm 0 (by omega)).map_eq]
  have hSqInt0 : Integrable (fun ω ↦ (R (W ω).1 (W ω).2 (ξSamp m 0 ω)) ^ 2) P :=
    (rawSplit_residual_memLp hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem2 hm
      (by omega)).integrable_sq
  have hSqInt_prod : Integrable (fun p : (ℝ × Euc d) × Euc q ↦ (R p.1.1 p.1.2 p.2) ^ 2)
      ((P.map W).prod (P.map ξRef)) := by
    rw [← hmap0]
    exact (integrable_map_measure (hR.pow_const 2).aestronglyMeasurable
      (hW.aemeasurable.prodMk (hξ m hm 0 (by omega)).aemeasurable)).mpr hSqInt0
  filter_upwards [ae_of_ae_map hW.aemeasurable hSqInt_prod.prod_right_ae] with ω hω
  exact (memLp_two_iff_integrable_sq
    (hR.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hω

include hT hX hξ hIndep hIdξ in
private lemma rawSplit_condExp_fn {Φ : (ℝ × Euc d) × (Fin (2 * K) → Euc q) → ℝ}
    (hΦ : Measurable Φ) {m : ℕ} (hm : m < M)
    (hInt : Integrable (fun ω ↦ Φ ((tSamp m ω, xSamp m ω), fun k ↦ ξSamp m k.1 ω)) P) :
    condExpGiven (fun ω ↦ (tSamp m ω, xSamp m ω))
        (fun ω ↦ Φ ((tSamp m ω, xSamp m ω), fun k ↦ ξSamp m k.1 ω)) P =ᵐ[P]
      fun ω ↦ ∫ z, Φ ((tSamp m ω, xSamp m ω), z)
        ∂(Measure.pi fun _ : Fin (2 * K) ↦ P.map ξRef) := by
  have hce := ae_eq_condExpGiven_of_indepFun ((hT m hm).prodMk (hX m hm))
    (measurable_pi_iff.mpr fun k ↦ hξ m hm k.1 k.2)
    (indepFun_strongRdm_W_xi hT hX hξ hIndep hm) hΦ hInt
  have hpi := map_strongRdm_xi_eq_pi hξ hIndep hIdξ hm
  filter_upwards [hce] with ω hω_ce
  rw [hω_ce, hpi]

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
private lemma rawSplit_condExp
    (hMem2 : MemLp (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 2 P)
    {m : ℕ} (hm : m < M) :
    condExpGiven (fun ω ↦ (tSamp m ω, xSamp m ω)) (rawSplitEst R tSamp xSamp ξSamp K m) P =ᵐ[P]
      fun ω ↦ (rawMean P ξRef R (tSamp m ω) (xSamp m ω)) ^ 2 := by
  let Φ : (ℝ × Euc d) × (Fin (2 * K) → Euc q) → ℝ :=
    fun p ↦ splitHalfAvgProd K fun k ↦ R p.1.1 p.1.2 (p.2 k)
  have hΦ : Measurable Φ := (measurable_splitHalfAvgProd K).comp
    (measurable_pi_iff.mpr fun k ↦
      hR.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))
  have hEst : rawSplitEst R tSamp xSamp ξSamp K m =
      fun ω ↦ Φ ((tSamp m ω, xSamp m ω), fun k ↦ ξSamp m k.1 ω) := by
    ext ω; dsimp only [Φ, rawSplitEst]
  have hInt : Integrable (fun ω ↦ Φ ((tSamp m ω, xSamp m ω), fun k ↦ ξSamp m k.1 ω)) P := by
    rw [← hEst]
    exact integrable_rawSplitEst hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem2 hm
  have hce := rawSplit_condExp_fn hT hX hξ hIndep hIdξ hΦ hm hInt
  have hae := rawSplit_ae_memLp_residual hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem2 hm
  rw [hEst]
  filter_upwards [hce, hae] with ω hω_ce hω_mem
  rw [hω_ce]
  dsimp only [Φ]
  exact (rawSplit_pi_moments hξRef hR hK (tSamp m ω) (xSamp m ω) hω_mem).1

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
private lemma rawSplit_condExp_sq
    (hMem4 : MemLp (fun ω ↦ R (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P)
    {m : ℕ} (hm : m < M) :
    condExpGiven (fun ω ↦ (tSamp m ω, xSamp m ω))
        ((rawSplitEst R tSamp xSamp ξSamp K m) ^ 2) P =ᵐ[P]
      fun ω ↦ ((rawMean P ξRef R (tSamp m ω) (xSamp m ω)) ^ 2 +
        rawVar P ξRef R (tSamp m ω) (xSamp m ω) / (K : ℝ)) ^ 2 := by
  let Φ : (ℝ × Euc d) × (Fin (2 * K) → Euc q) → ℝ :=
    fun p ↦ (splitHalfAvgProd K fun k ↦ R p.1.1 p.1.2 (p.2 k)) ^ 2
  have hΦ : Measurable Φ := ((measurable_splitHalfAvgProd K).comp
    (measurable_pi_iff.mpr fun k ↦
      hR.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))).pow_const 2
  have hEst : (rawSplitEst R tSamp xSamp ξSamp K m) ^ 2 =
      fun ω ↦ Φ ((tSamp m ω, xSamp m ω), fun k ↦ ξSamp m k.1 ω) := by
    ext ω; simp only [Pi.pow_apply]; dsimp only [Φ, rawSplitEst]
  have hInt : Integrable (fun ω ↦ Φ ((tSamp m ω, xSamp m ω), fun k ↦ ξSamp m k.1 ω)) P :=
    (rawSplitEst_memLp_two hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 hm).integrable_sq.congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Φ, rawSplitEst])
  have hce := rawSplit_condExp_fn hT hX hξ hIndep hIdξ hΦ hm hInt
  have hae := rawSplit_ae_memLp_residual hT hX hξ hR hIndep hIdTX hIdξ hM hK
    (hMem4.mono_exponent (by norm_num)) hm
  rw [hEst]
  filter_upwards [hce, hae] with ω hω_ce hω_mem
  rw [hω_ce]
  dsimp only [Φ]
  exact (rawSplit_pi_moments hξRef hR hK (tSamp m ω) (xSamp m ω) hω_mem).2

end RawSplitCondMoments

private lemma rawSplit_stronglyMeasurable_mean_var {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ℝ → Euc d → Euc q → ℝ}
    {ξRef : Ω → Euc q} (hξRef : Measurable ξRef)
    (hR : Measurable fun p : (ℝ × Euc d) × Euc q ↦ R p.1.1 p.1.2 p.2) :
    StronglyMeasurable (fun w : ℝ × Euc d ↦ rawMean P ξRef R w.1 w.2) ∧
      StronglyMeasurable (fun w : ℝ × Euc d ↦ rawVar P ξRef R w.1 w.2) := by
  have hsm1 : StronglyMeasurable fun p : (ℝ × Euc d) × Ω ↦ R p.1.1 p.1.2 (ξRef p.2) :=
    (hR.comp (measurable_fst.prodMk (hξRef.comp measurable_snd))).stronglyMeasurable
  have hmean : StronglyMeasurable fun w : ℝ × Euc d ↦ rawMean P ξRef R w.1 w.2 :=
    hsm1.integral_prod_right'
  have hsm2 : StronglyMeasurable fun p : (ℝ × Euc d) × Ω ↦
      (R p.1.1 p.1.2 (ξRef p.2) - rawMean P ξRef R p.1.1 p.1.2) ^ 2 :=
    (hsm1.sub (hmean.comp_measurable measurable_fst)).pow 2
  have hvar_eq : (fun w : ℝ × Euc d ↦ rawVar P ξRef R w.1 w.2) =
      fun w : ℝ × Euc d ↦ ∫ ω', (R w.1 w.2 (ξRef ω') - rawMean P ξRef R w.1 w.2) ^ 2 ∂P := by
    ext w
    exact variance_eq_integral (hR.comp (measurable_const.prodMk hξRef)).aemeasurable
  refine ⟨hmean, ?_⟩
  rw [hvar_eq]
  exact hsm2.integral_prod_right'

section StrongRdmPublic

variable {Ω : Type*} [MeasurableSpace Ω] {d q M K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : ℝ → Euc d → ℝ → Euc d} {σ : ℝ → Euc d → ℝ → Mat d q}
  {f : ℝ → Euc d → ℝ → ℝ} {h : ℝ} {vHat : ℝ → Euc d → ℝ}
  {tSamp : ℕ → Ω → ℝ} {xSamp : ℕ → Ω → Euc d} {ξSamp : ℕ → ℕ → Ω → Euc q} {ξRef : Ω → Euc q}
  (hT : ∀ m < M, Measurable (tSamp m)) (hX : ∀ m < M, Measurable (xSamp m))
  (hξ : ∀ m < M, ∀ k < 2 * K, Measurable (ξSamp m k)) (hξRef : Measurable ξRef)
  (hR : Measurable fun p : (ℝ × Euc d) × Euc q ↦ rdmResidual μ σ f h vHat p.1.1 p.1.2 p.2)
  (hIndep : iIndepFun (strongRdmSampleFamily tSamp xSamp ξSamp M K) P)
  (hIdTX : ∀ m < M, IdentDistrib (fun ω ↦ (tSamp m ω, xSamp m ω))
    (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P P)
  (hIdξ : ∀ m < M, ∀ k < 2 * K, IdentDistrib (ξSamp m k) ξRef P P) (hM : 1 ≤ M) (hK : 1 ≤ K)

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Unbiasedness of `strongRdmPointEstimator` (`\mathbb{E}[R_m^2] = \mathbb{E}[\mu(t_1, x_1)^2]`).
-/
theorem strongRdmPointEstimator_integral_eq
    (hMem2 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 2 P)
    {m : ℕ} (hm : m < M) :
    ∫ ω, strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K m ω ∂P =
      ∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P := by
  rw [strongRdmPointEstimator_eq_rawSplitEst]
  have hce := rawSplit_condExp hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem2 hm
  have hW : Measurable fun ω ↦ (tSamp m ω, xSamp m ω) := (hT m hm).prodMk (hX m hm)
  have hm_eq : ∫ ω, rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m ω ∂P =
      ∫ ω, (rawMean P ξRef (rdmResidual μ σ f h vHat) (tSamp m ω) (xSamp m ω)) ^ 2 ∂P := by
    calc ∫ ω, rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m ω ∂P
        = ∫ ω, condExpGiven (fun ω ↦ (tSamp m ω, xSamp m ω))
            (rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m) P ω ∂P := by
          rw [condExpGiven_def, integral_condExp hW.comap_le]
      _ = ∫ ω, (rawMean P ξRef (rdmResidual μ σ f h vHat) (tSamp m ω) (xSamp m ω)) ^ 2 ∂P :=
          integral_congr_ae hce
  rw [hm_eq]
  exact ((hIdTX m hm).comp ((rawSplit_stronglyMeasurable_mean_var hξRef hR
    (P := P)).1.pow 2).measurable).integral_eq

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Unbiasedness of `strongMiniBatchRdmLoss` (`\mathbb{E}[\hat{L}_{\mathrm{rdm}}(\hat{v})] =
\mathbb{E}[\mu(t_1, x_1)^2]`). -/
theorem strongMiniBatchRdmLoss_integral_eq
    (hMem2 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 2 P) :
    ∫ ω, strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K ω ∂P =
      ∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P := by
  simp_rw [strongMiniBatchRdmLoss_def, strongRdmPointEstimator_eq_rawSplitEst]
  rw [integral_const_mul, integral_finsetSum _ fun m hm ↦
    integrable_rawSplitEst hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem2 (Finset.mem_range.mp hm)]
  have h1 : ∀ m ∈ Finset.range M,
      ∫ ω, rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m ω ∂P =
        ∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P :=
    fun m hm ↦ by
      rw [← strongRdmPointEstimator_eq_rawSplitEst]
      exact strongRdmPointEstimator_integral_eq hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem2
        (Finset.mem_range.mp hm)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Unbiasedness against the normalized continuous RDM loss `L_{\mathrm{rdm}}(\hat{v}) / (T - h)`
when `(t_1, x_1)` has density `\tilde{p}` on `[0, T - h] × ℝ^d`. -/
theorem strongMiniBatchRdmLoss_integral_eq_rdmLoss_div {p : ℝ → Euc d → ℝ} {T : ℝ}
    (hMem2 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 2 P)
    (hTh : 0 < T - h) (hp : ∀ t ∈ Set.Icc 0 (T - h), ∀ x : Euc d, 0 ≤ p t x)
    [HasPDF (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P volume]
    (hPDF : MeasureTheory.pdf (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P volume =ᵐ[volume]
      fun q : ℝ × Euc d ↦ ENNReal.ofReal
        (if q.1 ∈ Set.Icc 0 (T - h) then normalizedWeightPdf p T h q.1 q.2 else 0)) :
    ∫ ω, strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K ω ∂P =
      rdmLoss P ξRef μ σ f p T h vHat / (T - h) := by
  rw [strongMiniBatchRdmLoss_integral_eq hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem2]
  let φ : ℝ × Euc d → ℝ := fun q ↦ (residualCondMean P ξRef μ σ f h vHat q.1 q.2) ^ 2
  have hφ_sm : StronglyMeasurable φ :=
    (rawSplit_stronglyMeasurable_mean_var hξRef hR (P := P)).1.pow 2
  have hce0 := rawSplit_condExp hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem2 hM
  rw [condExpGiven_def] at hce0
  have hφ_int_P : Integrable (fun ω ↦ φ (tSamp 0 ω, xSamp 0 ω)) P := integrable_condExp.congr hce0
  have hφ_pdf_eq : ∫ ω, φ (tSamp 0 ω, xSamp 0 ω) ∂P =
      ∫ q : ℝ × Euc d,
        (MeasureTheory.pdf (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P volume q).toReal * φ q := by
    simpa [smul_eq_mul] using
      (MeasureTheory.pdf.integral_pdf_smul hφ_sm.aestronglyMeasurable).symm
  have h_ae : (fun q : ℝ × Euc d ↦
        (MeasureTheory.pdf (fun ω ↦ (tSamp 0 ω, xSamp 0 ω)) P volume q).toReal * φ q) =ᵐ[volume]
      fun q : ℝ × Euc d ↦
        (if q.1 ∈ Set.Icc 0 (T - h) then normalizedWeightPdf p T h q.1 q.2 else 0) * φ q := by
    filter_upwards [hPDF] with q hq
    rw [hq]
    by_cases ht : q.1 ∈ Set.Icc 0 (T - h)
    · simp only [ht, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (normalizedWeightPdf_nonneg hTh.le (hp q.1 ht q.2))]
    · simp [ht]
  have hInt_prod : Integrable (fun q : ℝ × Euc d ↦
      (if q.1 ∈ Set.Icc 0 (T - h) then normalizedWeightPdf p T h q.1 q.2 else 0) * φ q)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((MeasureTheory.pdf.integrable_pdf_smul_iff hφ_sm.aestronglyMeasurable).mpr
      hφ_int_P).congr (by simpa only [smul_eq_mul] using h_ae)
  rw [hφ_pdf_eq, integral_congr_ae h_ae]
  change ∫ q : ℝ × Euc d, _ ∂(volume : Measure (ℝ × Euc d)) = _
  rw [Measure.volume_eq_prod, integral_prod _ hInt_prod,
    rdmLoss_eq_mul_normalizedWeightPdf P ξRef μ σ f p T h vHat hTh.ne',
    mul_div_cancel_left₀ _ hTh.ne', ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc 0 (T - h)
  · simp only [Set.indicator_of_mem ht, ht, ↓reduceIte]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [φ, residualCondMean_apply, sq_abs, mul_comm]
  · simp [ht]

include hT hX hξ hR hIndep hIdTX hIdξ hM hK in
/-- Variance reduction across the `M` spatial points (Eq. (162)). -/
theorem strongMiniBatchRdmLoss_variance_eq_div
    (hMem4 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P) :
    Var[strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K; P] =
      (1 / (M : ℝ)) * Var[strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K 0; P] := by
  simp_rw [strongMiniBatchRdmLoss_def, strongRdmPointEstimator_eq_rawSplitEst]
  rw [variance_const_mul, variance_fun_sum' fun m hm ↦
    rawSplitEst_memLp_two hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 (Finset.mem_range.mp hm)]
  have hcov : ∀ m ∈ Finset.range M, ∀ m' ∈ Finset.range M,
      cov[rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m,
          rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m'; P] =
        if m = m' then
          Var[rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K 0; P] else 0 := by
    intro m hm m' hm'
    have hmM := Finset.mem_range.mp hm; have hm'M := Finset.mem_range.mp hm'
    by_cases heq : m = m'
    · subst heq
      simp only [↓reduceIte,
        covariance_self (measurable_rawSplitEst hT hX hξ hR hmM).aemeasurable]
      let mapFn : (ℝ × Euc d) × (Fin (2 * K) → Euc q) → ℝ :=
        fun p ↦ splitHalfAvgProd K fun k ↦ rdmResidual μ σ f h vHat p.1.1 p.1.2 (p.2 k)
      have hmapFn : Measurable mapFn := (measurable_splitHalfAvgProd K).comp
        (measurable_pi_iff.mpr fun k ↦
          hR.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))
      exact ((identDistrib_strongRdm_block hT hX hξ hIndep hIdTX hIdξ hM hmM).comp
        hmapFn).variance_eq
    · simp only [heq, ↓reduceIte]
      exact (indepFun_rawSplitEst hT hX hξ hR hIndep hmM hm'M heq).covariance_eq_zero
        (rawSplitEst_memLp_two hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 hmM)
        (rawSplitEst_memLp_two hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 hm'M)
  have hsum : ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M,
      cov[rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m,
          rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K m'; P] =
      (M : ℝ) * Var[rawSplitEst (rdmResidual μ σ f h vHat) tSamp xSamp ξSamp K 0; P] := by
    rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun m' hm' ↦ hcov m hm m' hm']
    simp_rw [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl fun m hm ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hm) h,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM0]

include hT hX hξ hR hIndep hIdTX hIdξ hM hK in
/-- Law of total variance for `R_1^2` given `(t_1, x_1)` (Eq. (163)). -/
theorem strongRdmPointEstimator_variance_decomp
    (hMem4 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P) :
    Var[strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K 0; P] =
      Var[condExpGiven (fun ω ↦ (tSamp 0 ω, xSamp 0 ω))
          (strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K 0) P; P] +
        ∫ ω, condVarGiven (fun ω ↦ (tSamp 0 ω, xSamp 0 ω))
          (strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K 0) P ω ∂P := by
  rw [strongRdmPointEstimator_eq_rawSplitEst]
  have h := integral_condVarGiven_add_variance ((hT 0 hM).prodMk (hX 0 hM))
    (rawSplitEst_memLp_two hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 hM)
  linarith

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Conditional mean variance term `\mathrm{Var}(\mathbb{E}[R_1^2 \mid t_1, x_1]) =
\mathrm{Var}(\mu(t_1, x_1)^2)` (Eq. (164)). -/
theorem strongRdmPointEstimator_variance_condExp_eq
    (hMem2 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 2 P) :
    Var[condExpGiven (fun ω ↦ (tSamp 0 ω, xSamp 0 ω))
        (strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K 0) P; P] =
      Var[fun ω ↦ (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2; P] := by
  rw [strongRdmPointEstimator_eq_rawSplitEst]
  exact variance_congr (rawSplit_condExp hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem2 hM)

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Repaired exact conditional variance formula (Eq. (165)):
`\mathrm{Var}(R_1^2 \mid t_1, x_1) = 2 \mu(t_1, x_1)^2 \sigma^2(t_1, x_1) / K +
\sigma^4(t_1, x_1) / K^2`. -/
theorem strongRdmPointEstimator_condVar_ae_eq
    (hMem4 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P) :
    condVarGiven (fun ω ↦ (tSamp 0 ω, xSamp 0 ω))
        (strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K 0) P =ᵐ[P]
      fun ω ↦ 2 * (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
          residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) / (K : ℝ) +
        (residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 / (K : ℝ) ^ 2 := by
  rw [strongRdmPointEstimator_eq_rawSplitEst]
  have hW : Measurable fun ω ↦ (tSamp 0 ω, xSamp 0 ω) := (hT 0 hM).prodMk (hX 0 hM)
  have hcv := condVar_ae_eq_condExp_sq_sub_sq_condExp hW.comap_le
    (rawSplitEst_memLp_two hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4 hM)
  rw [← condVarGiven_def, ← condExpGiven_def, ← condExpGiven_def] at hcv
  have hMem2 := hMem4.mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num)
  have hce1 := rawSplit_condExp hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem2 hM
  have hce2 := rawSplit_condExp_sq hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem4 hM
  filter_upwards [hcv, hce1, hce2] with ω hω_cv hω_1 hω_2
  simp only [Pi.sub_apply, Pi.pow_apply] at hω_cv
  rw [hω_cv, hω_2, hω_1]
  change (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) ^ 2 +
      residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) / (K : ℝ)) ^ 2 -
      (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) ^ 2) ^ 2 = _
  ring

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Repaired exact total variance formula (Eq. (166)):
`\mathrm{Var}(\hat{L}_{\mathrm{rdm}}(\hat{v})) = \frac{1}{M} (\mathrm{Var}(\mu(W_1)^2) +
\frac{2}{K} \mathbb{E}[\mu(W_1)^2 \sigma^2(W_1)] + \frac{1}{K^2} \mathbb{E}[\sigma^4(W_1)])`. -/
theorem strongMiniBatchRdmLoss_variance_eq
    (hMem4 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P) :
    Var[strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K; P] =
      (1 / (M : ℝ)) *
        (Var[fun ω ↦ (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2; P] +
          2 * (∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
            residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) ∂P) / (K : ℝ) +
          (∫ ω, (residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P) /
            (K : ℝ) ^ 2) := by
  have hMem2 := hMem4.mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num)
  rw [strongMiniBatchRdmLoss_variance_eq_div hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4,
    strongRdmPointEstimator_variance_decomp hT hX hξ hR hIndep hIdTX hIdξ hM hK hMem4,
    strongRdmPointEstimator_variance_condExp_eq hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem2]
  have hcv := strongRdmPointEstimator_condVar_ae_eq hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem4
  have hW : Measurable fun ω ↦ (tSamp 0 ω, xSamp 0 ω) := (hT 0 hM).prodMk (hX 0 hM)
  obtain ⟨hmean_sm, hvar_sm⟩ := rawSplit_stronglyMeasurable_mean_var hξRef hR (P := P)
  let f₁ : Ω → ℝ := fun ω ↦ (2 * (K : ℝ)⁻¹) *
    ((residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
      residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω))
  let f₂ : Ω → ℝ := fun ω ↦ ((K : ℝ) ^ 2)⁻¹ *
    (residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2
  have hf₁_nn : ∀ ω, 0 ≤ f₁ ω := fun ω ↦
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))
  have hf₂_nn : ∀ ω, 0 ≤ f₂ ω := fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hcv' : condVarGiven (fun ω ↦ (tSamp 0 ω, xSamp 0 ω))
      (strongRdmPointEstimator μ σ f h vHat tSamp xSamp ξSamp K 0) P =ᵐ[P]
      fun ω ↦ f₁ ω + f₂ ω := by
    filter_upwards [hcv] with ω hω; rw [hω]; simp only [f₁, f₂]; ring
  have hsum_int : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := by
    rw [condVarGiven_def] at hcv'; exact (integrable_condVar (μ := P)).congr hcv'
  have hf₁_int : Integrable f₁ P := hsum_int.mono
    ((((hmean_sm.comp_measurable hW).pow 2).mul
      (hvar_sm.comp_measurable hW)).const_mul _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hf₁_nn ω),
        Real.norm_of_nonneg (add_nonneg (hf₁_nn ω) (hf₂_nn ω))]
      linarith [hf₂_nn ω])
  have hf₂_int : Integrable f₂ P := hsum_int.mono
    (((hvar_sm.comp_measurable hW).pow 2).const_mul _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hf₂_nn ω),
        Real.norm_of_nonneg (add_nonneg (hf₁_nn ω) (hf₂_nn ω))]
      linarith [hf₁_nn ω])
  rw [integral_congr_ae hcv', integral_add hf₁_int hf₂_int]
  simp only [f₁, f₂, integral_const_mul]; ring

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Asymptotic `\mathcal{O}(1 / M)` variance upper bound (Eq. (21)) for `1 ≤ M` and
`1 ≤ K`. -/
theorem strongMiniBatchRdmLoss_variance_le
    (hMem4 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P) :
    Var[strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K; P] ≤
      (Var[fun ω ↦ (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2; P] +
        2 * ∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
          residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) ∂P +
        ∫ ω, (residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P) / (M : ℝ) := by
  rw [strongMiniBatchRdmLoss_variance_eq hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem4,
    one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have h1 : 2 * (∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
      residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) ∂P) / (K : ℝ) ≤
      2 * ∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
        residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) ∂P :=
    div_le_self (mul_nonneg zero_le_two
      (integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ _))) hK1
  have h2 : (∫ ω, (residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P) /
      (K : ℝ) ^ 2 ≤ ∫ ω, (residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P :=
    div_le_self (integral_nonneg fun ω ↦ sq_nonneg _) hK2
  linarith

include hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK in
/-- Specialization to the zero-mean residual regime (`\mu(t_1, x_1) = 0` a.s.): the variance
decays at rate `\mathcal{O}(1 / (M K^2))`. -/
theorem strongMiniBatchRdmLoss_variance_eq_of_mean_zero
    (hMem4 : MemLp (fun ω ↦ rdmResidual μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) (ξSamp 0 0 ω)) 4 P)
    (hZero : ∀ᵐ ω ∂P, residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) = 0) :
    Var[strongMiniBatchRdmLoss μ σ f h vHat tSamp xSamp ξSamp M K; P] =
      (∫ ω, (residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 ∂P) /
        ((M : ℝ) * (K : ℝ) ^ 2) := by
  rw [strongMiniBatchRdmLoss_variance_eq hT hX hξ hξRef hR hIndep hIdTX hIdξ hM hK hMem4]
  have hZsq : (fun ω ↦ (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2) =ᵐ[P]
      (0 : Ω → ℝ) := by
    filter_upwards [hZero] with ω hω
    simp only [hω, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.zero_apply]
  have hv0 : Var[fun ω ↦ (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2; P] =
      0 := by rw [variance_congr hZsq, variance_zero]
  have hZm : (fun ω ↦ (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
      residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hZero] with ω hω
    simp only [hω, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  have hi0 : ∫ ω, (residualCondMean P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω)) ^ 2 *
      residualCondVar P ξRef μ σ f h vHat (tSamp 0 ω) (xSamp 0 ω) ∂P = 0 := by
    rw [integral_congr_ae hZm, integral_zero]
  rw [hv0, hi0]; ring

end StrongRdmPublic

end StrongRdmAnalysis

end Papers.arxiv_2506_20308

