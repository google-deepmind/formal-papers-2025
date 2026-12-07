module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deming Sheng, Ricardo Henao, "Learning
   Survival Distributions with the Asymmetric Laplace Distribution", arXiv:2505.03712 (v2),
   https://arxiv.org/abs/2505.03712. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_03712.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Maximum Likelihood Survival Learning for the Asymmetric Laplace Distribution

This module formalizes the neural parameter-prediction model (Section 3.2 and Appendix B.3), the
right- and left-censored maximum likelihood objectives (Section 3.3), and the closed-form
observed and censored negative log-likelihood derivations of Theorem 1 (Appendix A.1) of Deming
Sheng and Ricardo Henao, *Learning Survival Distributions with the Asymmetric Laplace
Distribution* (`arXiv:2505.03712v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_03712.aldObsLoss`, `Papers.arxiv_2505_03712.aldCensLoss`:
  closed-form per-sample observed and right-censored losses $\mathcal{L}_{\mathrm{o}}$ and
  $\mathcal{L}_{\mathrm{c}}$.
* `Papers.arxiv_2505_03712.neg_log_survivalFun_aldMeasure_eq`,
  `Papers.arxiv_2505_03712.neg_log_aldPdf_eq`:
  exact pointwise identities relating $-\log S_{\mathrm{ALD}}(y)$ to $\mathcal{L}_{\mathrm{c}}$
  and $-\log f_{\mathrm{ALD}}(y)$ to $\mathcal{L}_{\mathrm{o}} - \log \sqrt{2}$.
* `Papers.arxiv_2505_03712.aldDatasetLogLikelihood`,
  `Papers.arxiv_2505_03712.aldDatasetNLL`, `Papers.arxiv_2505_03712.aldDatasetLoss`,
  `Papers.arxiv_2505_03712.aldDatasetNLL_eq_aldDatasetLoss_sub`:
  censored survival log-likelihood, negative log-likelihood, and exact dataset-level Theorem 1
  identity with $-|\mathcal{D}_{\mathrm{o}}| \log \sqrt{2}$.
* `Papers.arxiv_2505_03712.isMinOn_aldDatasetNLL_iff_isMinOn_aldDatasetLoss`,
  `Papers.arxiv_2505_03712.isMaxOn_aldDatasetLogLikelihood_iff_isMinOn_aldDatasetLoss`:
  exact equivalence of maximum likelihood estimation and minimization of
  $\mathcal{L}_{\mathrm{ALD}}$ over any admissible parameter family.
* `Papers.arxiv_2505_03712.aldLeftCensLoss`:
  left-censored negative log-likelihood $-\log(1 - S_{\mathrm{ALD}}(y)) =
  -\log F_{\mathrm{ALD}}(y)$ and its explicit two-branch formula.
* `Papers.arxiv_2505_03712.AldResidualNet`:
  two-hidden-layer residual ReLU network on `EuclideanSpace ℝ (Fin d)` with exponential output
  heads predicting $(\theta(\mathbf{x}), \sigma(\mathbf{x}), \kappa(\mathbf{x})) \in
  (0, \infty)^3$, together with a concrete joint non-vacuity instantiation on `Fin 3`.

## Source correspondence

* Section 3.2 (`example_paper.tex:261-268`) and Appendix B.3 (`example_paper.tex:1047`):
  shared ReLU encoder with residual connection and exponential $(\theta, \sigma, \kappa)$ heads.
* Section 3.3, Equation (3) (`\label{eq:ald_loss}`, `example_paper.tex:269-294`):
  right-censored survival log-likelihood and left-censoring adaptation remark.
* Appendix A.1, Theorem 1, Equations (7)–(9) (`example_paper.tex:665-696`):
  closed-form observed and censored negative log-likelihood components.

## Formalization Notes

* Appendix A.1, Theorem 1, Equations (7)–(8) (`example_paper.tex:668-686`):
  $-\log f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ equals
  $\mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa) - \log \sqrt{2}$ rather than
  $\mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa)$ (`neg_log_aldPdf_ne_aldObsLoss` and
  `aldDatasetNLL_ne_aldDatasetLoss_example`). Since $-|\mathcal{D}_{\mathrm{o}}| \log \sqrt{2}$
  is independent of $(\theta, \sigma, \kappa)$, maximum-likelihood optimizers coincide
  (`isMinOn_aldDatasetNLL_iff_isMinOn_aldDatasetLoss`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_03712

open MeasureTheory ProbabilityTheory Set

/-! ### Appendix A.1 (Equations 8–9): Per-sample observed and censored ALD losses -/

/-- Closed-form per-sample observed loss $\mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa)$
for uncensored survival observations under $\mathcal{AL}(\theta, \sigma, \kappa)$. -/
noncomputable def aldObsLoss (θ σ κ y : ℝ) : ℝ :=
  Real.log σ - Real.log (κ / (κ ^ 2 + 1)) +
    √2 / σ * if θ ≤ y then κ * (y - θ) else 1 / κ * (θ - y)

theorem aldObsLoss_def : aldObsLoss = fun θ σ κ y ↦
    Real.log σ - Real.log (κ / (κ ^ 2 + 1)) +
      √2 / σ * if θ ≤ y then κ * (y - θ) else 1 / κ * (θ - y) := by rfl

@[simp]
theorem aldObsLoss_apply (θ σ κ y : ℝ) : aldObsLoss θ σ κ y =
    Real.log σ - Real.log (κ / (κ ^ 2 + 1)) +
      √2 / σ * if θ ≤ y then κ * (y - θ) else 1 / κ * (θ - y) := by rfl

theorem aldObsLoss_of_ge {θ σ κ y : ℝ} (hy : θ ≤ y) : aldObsLoss θ σ κ y =
    Real.log σ - Real.log (κ / (κ ^ 2 + 1)) + √2 / σ * (κ * (y - θ)) := by
  rw [aldObsLoss_apply, ite_eq_left hy]

theorem aldObsLoss_of_lt {θ σ κ y : ℝ} (hy : y < θ) : aldObsLoss θ σ κ y =
    Real.log σ - Real.log (κ / (κ ^ 2 + 1)) + √2 / σ * (1 / κ * (θ - y)) := by
  rw [aldObsLoss_apply, ite_eq_right (not_le.mpr hy)]

/-- Closed-form per-sample right-censored loss
$\mathcal{L}_{\mathrm{c}}(y; \theta, \sigma, \kappa)$ for right-censored observations under
$\mathcal{AL}(\theta, \sigma, \kappa)$. -/
noncomputable def aldCensLoss (θ σ κ y : ℝ) : ℝ :=
  if θ ≤ y then Real.log (κ ^ 2 + 1) + √2 / σ * κ * (y - θ)
  else Real.log (κ ^ 2 + 1) -
    Real.log (1 + κ ^ 2 * (1 - Real.exp (-(√2 / (σ * κ) * (θ - y)))))

theorem aldCensLoss_def : aldCensLoss = fun θ σ κ y ↦
    if θ ≤ y then Real.log (κ ^ 2 + 1) + √2 / σ * κ * (y - θ)
    else Real.log (κ ^ 2 + 1) -
      Real.log (1 + κ ^ 2 * (1 - Real.exp (-(√2 / (σ * κ) * (θ - y))))) := by rfl

@[simp]
theorem aldCensLoss_apply (θ σ κ y : ℝ) : aldCensLoss θ σ κ y =
    if θ ≤ y then Real.log (κ ^ 2 + 1) + √2 / σ * κ * (y - θ)
    else Real.log (κ ^ 2 + 1) -
      Real.log (1 + κ ^ 2 * (1 - Real.exp (-(√2 / (σ * κ) * (θ - y))))) := by rfl

theorem aldCensLoss_of_ge {θ σ κ y : ℝ} (hy : θ ≤ y) :
    aldCensLoss θ σ κ y = Real.log (κ ^ 2 + 1) + √2 / σ * κ * (y - θ) := by
  rw [aldCensLoss_apply, ite_eq_left hy]

theorem aldCensLoss_of_lt {θ σ κ y : ℝ} (hy : y < θ) : aldCensLoss θ σ κ y =
    Real.log (κ ^ 2 + 1) -
      Real.log (1 + κ ^ 2 * (1 - Real.exp (-(√2 / (σ * κ) * (θ - y))))) := by
  rw [aldCensLoss_apply, ite_eq_right (not_le.mpr hy)]

/-! ### Pointwise negative log-likelihood identities and constant discrepancy -/

/-- Exact pointwise identity $-\log S_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) =
\mathcal{L}_{\mathrm{c}}(y; \theta, \sigma, \kappa)$ for $\sigma > 0$ and $\kappa > 0$. -/
theorem neg_log_survivalFun_aldMeasure_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    -Real.log (survivalFun (aldMeasure θ σ κ) y) = aldCensLoss θ σ κ y := by
  by_cases hy : θ ≤ y
  · rw [survivalFun_aldMeasure_of_ge hσ hκ hy, aldCensLoss_of_ge hy,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp,
      add_comm 1 (κ ^ 2)]
    ring
  · have hlt : y < θ := not_le.mp hy
    rw [survivalFun_aldMeasure_of_lt hσ hκ hlt, aldCensLoss_of_lt hlt]
    set E := Real.exp (√2 / (σ * κ) * (y - θ))
    have hE_eq : Real.exp (-(√2 / (σ * κ) * (θ - y))) = E := by dsimp [E]; congr 1; ring
    have hE_lt : E < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt))
    have hnum_pos : 0 < 1 + κ ^ 2 * (1 - E) := by have := sub_pos.mpr hE_lt; positivity
    have hfrac : 1 - κ ^ 2 / (1 + κ ^ 2) * E = (1 + κ ^ 2 * (1 - E)) / (κ ^ 2 + 1) := by
      field_simp; ring
    rw [hE_eq, hfrac, Real.log_div hnum_pos.ne' (by positivity)]; ring

/-- Exact pointwise identity $-\log(1 - F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)) =
\mathcal{L}_{\mathrm{c}}(y; \theta, \sigma, \kappa)$ for $\sigma > 0$ and $\kappa > 0$. -/
theorem neg_log_one_sub_cdf_aldMeasure_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    -Real.log (1 - cdf (aldMeasure θ σ κ) y) = aldCensLoss θ σ κ y := by
  rw [← survivalFun_def, neg_log_survivalFun_aldMeasure_eq θ hσ hκ y]

/-- Exact equality between `cumHazardFun (aldMeasure θ σ κ) y` and `aldCensLoss θ σ κ y`. -/
theorem cumHazardFun_aldMeasure_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    cumHazardFun (aldMeasure θ σ κ) y = aldCensLoss θ σ κ y := by
  rw [cumHazardFun_def, neg_log_survivalFun_aldMeasure_eq θ hσ hκ y]

/-- Strict positivity $0 < \mathcal{L}_{\mathrm{c}}(y; \theta, \sigma, \kappa)$ for $\sigma > 0$
and $\kappa > 0$. -/
theorem aldCensLoss_pos (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    0 < aldCensLoss θ σ κ y := by
  rw [← neg_log_survivalFun_aldMeasure_eq θ hσ hκ y, neg_pos]
  exact Real.log_neg (survivalFun_aldMeasure_pos θ hσ hκ y)
    (survivalFun_aldMeasure_lt_one θ hσ hκ y)

/-- Exact pointwise observed negative log-likelihood identity:
$-\log f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) =
\mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa) - \log \sqrt{2}$. -/
theorem neg_log_aldPdf_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    -Real.log (aldPdf θ σ κ y) = aldObsLoss θ σ κ y - Real.log √2 := by
  have hpref : 0 < √2 / σ * (κ / (1 + κ ^ 2)) := by positivity
  by_cases hy : θ ≤ y
  · rw [aldPdf_of_ge hσ hκ hy, aldObsLoss_of_ge hy,
      Real.log_mul hpref.ne' (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hσ.ne',
      Real.log_exp, add_comm 1 (κ ^ 2)]
    ring
  · have hlt : y < θ := not_le.mp hy
    rw [aldPdf_of_lt hσ hκ hlt, aldObsLoss_of_lt hlt,
      Real.log_mul hpref.ne' (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hσ.ne',
      Real.log_exp, add_comm 1 (κ ^ 2)]
    field_simp; ring

/-- Equivalent form of `neg_log_aldPdf_eq` writing $\log \sqrt{2} = \frac{1}{2} \log 2$. -/
theorem neg_log_aldPdf_eq_sub_half_log_two (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    -Real.log (aldPdf θ σ κ y) = aldObsLoss θ σ κ y - 1 / 2 * Real.log 2 := by
  rw [neg_log_aldPdf_eq θ hσ hκ y, Real.log_sqrt (by positivity)]; ring

theorem aldObsLoss_zero_one_one_zero : aldObsLoss 0 1 1 0 = Real.log 2 := by
  rw [aldObsLoss_of_ge le_rfl]; simp [Real.log_inv]; norm_num

theorem neg_log_aldPdf_zero_one_one_zero : -Real.log (aldPdf 0 1 1 0) = 1 / 2 * Real.log 2 := by
  rw [neg_log_aldPdf_eq_sub_half_log_two 0 zero_lt_one zero_lt_one 0,
    aldObsLoss_zero_one_one_zero]
  ring

/-- Concrete witness at $(\theta, \sigma, \kappa, y) = (0, 1, 1, 0)$ showing
$-\log f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) \neq
\mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa)$ due to the $-\log \sqrt{2}$ term. -/
theorem neg_log_aldPdf_ne_aldObsLoss : -Real.log (aldPdf 0 1 1 0) ≠ aldObsLoss 0 1 1 0 := by
  rw [neg_log_aldPdf_zero_one_one_zero, aldObsLoss_zero_one_one_zero]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- For fixed $\sigma > 0$, $\kappa > 0$, and $y \in \mathbb{R}$, the observed loss
$\theta \mapsto \mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa)$ attains its minimum at
$\theta = y$. -/
theorem aldObsLoss_self_le (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    aldObsLoss y σ κ y ≤ aldObsLoss θ σ κ y := by
  rw [aldObsLoss_of_ge le_rfl]; simp only [sub_self, mul_zero, add_zero]
  by_cases hy : θ ≤ y
  · rw [aldObsLoss_of_ge hy]
    linarith [mul_nonneg (by positivity : 0 ≤ √2 / σ) (mul_nonneg hκ.le (sub_nonneg.mpr hy))]
  · have hlt : y < θ := not_le.mp hy
    rw [aldObsLoss_of_lt hlt]
    linarith [mul_nonneg (by positivity : 0 ≤ √2 / σ)
      (mul_nonneg (by positivity : 0 ≤ 1 / κ) (sub_nonneg.mpr hlt.le))]

/-- Equality $\mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa) =
\mathcal{L}_{\mathrm{o}}(y; y, \sigma, \kappa)$ holds for $\sigma, \kappa > 0$ iff $\theta = y$. -/
theorem aldObsLoss_eq_self_iff (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    aldObsLoss θ σ κ y = aldObsLoss y σ κ y ↔ θ = y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [aldObsLoss_of_ge le_rfl] at heq; simp only [sub_self, mul_zero, add_zero] at heq
  rcases lt_trichotomy θ y with hlt | rfl | hgt
  · rw [aldObsLoss_of_ge hlt.le] at heq
    linarith [mul_pos (by positivity : 0 < √2 / σ) (mul_pos hκ (sub_pos.mpr hlt))]
  · rfl
  · rw [aldObsLoss_of_lt hgt] at heq
    linarith [mul_pos (by positivity : 0 < √2 / σ)
      (mul_pos (by positivity : 0 < 1 / κ) (sub_pos.mpr hgt))]

/-! ### Section 3.3 & Appendix A.1 Theorem 1: Dataset log-likelihood and MLE equivalence -/

/-- Subset $\mathcal{D}_{\mathrm{o}} = \{n \in \mathcal{D} \mid e_n = 1\}$ of uncensored sample
indices in a finite survival dataset $\mathcal{D}$. -/
def observedSubset {ι : Type*} (D : Finset ι) (e : ι → Bool) : Finset ι :=
  D.filter fun n ↦ e n = true

theorem observedSubset_def {ι : Type*} :
    observedSubset (ι := ι) = fun D e ↦ D.filter fun n ↦ e n = true := by rfl

@[simp]
theorem mem_observedSubset {ι : Type*} {D : Finset ι} {e : ι → Bool} {n : ι} :
    n ∈ observedSubset D e ↔ n ∈ D ∧ e n = true := by
  rw [observedSubset_def]; exact Finset.mem_filter

/-- Subset $\mathcal{D}_{\mathrm{c}} = \{n \in \mathcal{D} \mid e_n = 0\}$ of right-censored
sample indices in a finite survival dataset $\mathcal{D}$. -/
def censoredSubset {ι : Type*} (D : Finset ι) (e : ι → Bool) : Finset ι :=
  D.filter fun n ↦ e n = false

theorem censoredSubset_def {ι : Type*} :
    censoredSubset (ι := ι) = fun D e ↦ D.filter fun n ↦ e n = false := by rfl

@[simp]
theorem mem_censoredSubset {ι : Type*} {D : Finset ι} {e : ι → Bool} {n : ι} :
    n ∈ censoredSubset D e ↔ n ∈ D ∧ e n = false := by
  rw [censoredSubset_def]; exact Finset.mem_filter

theorem observedSubset_union_censoredSubset {ι : Type*} [DecidableEq ι] (D : Finset ι)
    (e : ι → Bool) : observedSubset D e ∪ censoredSubset D e = D := by
  ext n; simp only [Finset.mem_union, mem_observedSubset, mem_censoredSubset]
  cases e n <;> simp

theorem disjoint_observedSubset_censoredSubset {ι : Type*} (D : Finset ι) (e : ι → Bool) :
    Disjoint (observedSubset D e) (censoredSubset D e) := by
  rw [Finset.disjoint_left]; intro n ho hc
  rw [mem_observedSubset] at ho; rw [mem_censoredSubset] at hc; rw [ho.2] at hc
  exact Bool.noConfusion hc.2

theorem card_observedSubset_add_card_censoredSubset {ι : Type*} (D : Finset ι) (e : ι → Bool) :
    (observedSubset D e).card + (censoredSubset D e).card = D.card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_observedSubset_censoredSubset D e),
    observedSubset_union_censoredSubset D e]

/-- Censored survival dataset log-likelihood
$\sum_{n \in \mathcal{D}_{\mathrm{o}}} \log f_{\mathrm{ALD}}(y_n \mid \mathbf{x}_n) +
\sum_{n \in \mathcal{D}_{\mathrm{c}}} \log S_{\mathrm{ALD}}(y_n \mid \mathbf{x}_n)$. -/
noncomputable def aldDatasetLogLikelihood {ι X : Type*} (D : Finset ι) (y : ι → ℝ)
    (e : ι → Bool) (x : ι → X) (θ σ κ : X → ℝ) : ℝ :=
  (∑ n ∈ observedSubset D e, Real.log (aldPdf (θ (x n)) (σ (x n)) (κ (x n)) (y n))) +
    ∑ n ∈ censoredSubset D e,
      Real.log (survivalFun (aldMeasure (θ (x n)) (σ (x n)) (κ (x n))) (y n))

theorem aldDatasetLogLikelihood_def {ι X : Type*} :
    aldDatasetLogLikelihood (ι := ι) (X := X) = fun D y e x θ σ κ ↦
      (∑ n ∈ observedSubset D e, Real.log (aldPdf (θ (x n)) (σ (x n)) (κ (x n)) (y n))) +
        ∑ n ∈ censoredSubset D e,
          Real.log (survivalFun (aldMeasure (θ (x n)) (σ (x n)) (κ (x n))) (y n)) := by rfl

@[simp]
theorem aldDatasetLogLikelihood_apply {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (θ σ κ : X → ℝ) : aldDatasetLogLikelihood D y e x θ σ κ =
      (∑ n ∈ observedSubset D e, Real.log (aldPdf (θ (x n)) (σ (x n)) (κ (x n)) (y n))) +
        ∑ n ∈ censoredSubset D e,
          Real.log (survivalFun (aldMeasure (θ (x n)) (σ (x n)) (κ (x n))) (y n)) := by rfl

/-- Exact dataset negative log-likelihood of right-censored survival observations under
$\mathcal{AL}(\theta(\mathbf{x}_n), \sigma(\mathbf{x}_n), \kappa(\mathbf{x}_n))$. -/
noncomputable def aldDatasetNLL {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (θ σ κ : X → ℝ) : ℝ := -aldDatasetLogLikelihood D y e x θ σ κ

theorem aldDatasetNLL_def {ι X : Type*} : aldDatasetNLL (ι := ι) (X := X) =
    fun D y e x θ σ κ ↦ -aldDatasetLogLikelihood D y e x θ σ κ := by rfl

@[simp]
theorem aldDatasetNLL_apply {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (θ σ κ : X → ℝ) :
    aldDatasetNLL D y e x θ σ κ = -aldDatasetLogLikelihood D y e x θ σ κ := by rfl

theorem aldDatasetNLL_eq_neg_sum {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (θ σ κ : X → ℝ) : aldDatasetNLL D y e x θ σ κ =
      -(∑ n ∈ observedSubset D e, Real.log (aldPdf (θ (x n)) (σ (x n)) (κ (x n)) (y n))) -
        ∑ n ∈ censoredSubset D e,
          Real.log (1 - cdf (aldMeasure (θ (x n)) (σ (x n)) (κ (x n))) (y n)) := by
  rw [aldDatasetNLL_apply, aldDatasetLogLikelihood_apply]; simp_rw [survivalFun_def]; ring

/-- Dataset ALD training objective $\mathcal{L}_{\mathrm{ALD}}$ summing `aldObsLoss` over
$\mathcal{D}_{\mathrm{o}}$ and `aldCensLoss` over $\mathcal{D}_{\mathrm{c}}$. -/
noncomputable def aldDatasetLoss {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (θ σ κ : X → ℝ) : ℝ :=
  (∑ n ∈ observedSubset D e, aldObsLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n)) +
    ∑ n ∈ censoredSubset D e, aldCensLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n)

theorem aldDatasetLoss_def {ι X : Type*} :
    aldDatasetLoss (ι := ι) (X := X) = fun D y e x θ σ κ ↦
      (∑ n ∈ observedSubset D e, aldObsLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n)) +
        ∑ n ∈ censoredSubset D e, aldCensLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n) := by rfl

@[simp]
theorem aldDatasetLoss_apply {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (θ σ κ : X → ℝ) : aldDatasetLoss D y e x θ σ κ =
      (∑ n ∈ observedSubset D e, aldObsLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n)) +
        ∑ n ∈ censoredSubset D e, aldCensLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n) := by rfl

/-- Exact dataset negative log-likelihood decomposition: when $\sigma(\mathbf{x}_n) > 0$ and
$\kappa(\mathbf{x}_n) > 0$ on $\mathcal{D}$, `aldDatasetNLL` equals `aldDatasetLoss` minus
$|\mathcal{D}_{\mathrm{o}}| \log \sqrt{2}$. -/
theorem aldDatasetNLL_eq_aldDatasetLoss_sub {ι X : Type*} (D : Finset ι) (y : ι → ℝ)
    (e : ι → Bool) (x : ι → X) (θ σ κ : X → ℝ) (hσ : ∀ n ∈ D, 0 < σ (x n))
    (hκ : ∀ n ∈ D, 0 < κ (x n)) :
    aldDatasetNLL D y e x θ σ κ =
      aldDatasetLoss D y e x θ σ κ - ((observedSubset D e).card : ℝ) * Real.log √2 := by
  rw [aldDatasetNLL_apply, aldDatasetLogLikelihood_apply, aldDatasetLoss_apply, neg_add_rev,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  have ho : (∑ n ∈ observedSubset D e,
      -Real.log (aldPdf (θ (x n)) (σ (x n)) (κ (x n)) (y n))) =
      (∑ n ∈ observedSubset D e, aldObsLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n)) -
        ((observedSubset D e).card : ℝ) * Real.log √2 := by
    rw [Finset.sum_congr rfl fun n hn ↦
        neg_log_aldPdf_eq (θ (x n)) (hσ n (mem_observedSubset.mp hn).1)
          (hκ n (mem_observedSubset.mp hn).1) (y n),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc : (∑ n ∈ censoredSubset D e,
      -Real.log (survivalFun (aldMeasure (θ (x n)) (σ (x n)) (κ (x n))) (y n))) =
      ∑ n ∈ censoredSubset D e, aldCensLoss (θ (x n)) (σ (x n)) (κ (x n)) (y n) :=
    Finset.sum_congr rfl fun n hn ↦
      neg_log_survivalFun_aldMeasure_eq (θ (x n)) (hσ n (mem_censoredSubset.mp hn).1)
        (hκ n (mem_censoredSubset.mp hn).1) (y n)
  rw [ho, hc]; ring

theorem aldDatasetNLL_eq_aldDatasetLoss_of_all_censored {ι X : Type*} (D : Finset ι) (y : ι → ℝ)
    (e : ι → Bool) (x : ι → X) (θ σ κ : X → ℝ) (he : ∀ n ∈ D, e n = false)
    (hσ : ∀ n ∈ D, 0 < σ (x n)) (hκ : ∀ n ∈ D, 0 < κ (x n)) :
    aldDatasetNLL D y e x θ σ κ = aldDatasetLoss D y e x θ σ κ := by
  have hempty : observedSubset D e = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
    rw [mem_observedSubset] at hn; rw [he n hn.1] at hn; exact Bool.noConfusion hn.2
  rw [aldDatasetNLL_eq_aldDatasetLoss_sub D y e x θ σ κ hσ hκ, hempty]; simp

/-- Single-observation uncensored dataset counterexample on `Fin 1` witnessing
`aldDatasetNLL ≠ aldDatasetLoss` when $|\mathcal{D}_{\mathrm{o}}| = 1 > 0$. -/
theorem aldDatasetNLL_ne_aldDatasetLoss_example :
    aldDatasetNLL (Finset.univ : Finset (Fin 1)) (fun _ ↦ 0) (fun _ ↦ true) (fun _ ↦ (0 : ℝ))
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) ≠
      aldDatasetLoss (Finset.univ : Finset (Fin 1)) (fun _ ↦ 0) (fun _ ↦ true) (fun _ ↦ (0 : ℝ))
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [aldDatasetNLL_eq_aldDatasetLoss_sub Finset.univ (fun _ ↦ 0) (fun _ ↦ true)
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ zero_lt_one)]
  have hcard : (observedSubset (Finset.univ : Finset (Fin 1)) (fun _ ↦ true)).card = 1 := by
    decide
  rw [hcard, Nat.cast_one, one_mul, Real.log_sqrt (by positivity)]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Minimizing the exact dataset negative log-likelihood `aldDatasetNLL` over any admissible
parameter family $S$ is equivalent to minimizing `aldDatasetLoss` over $S$. -/
theorem isMinOn_aldDatasetNLL_iff_isMinOn_aldDatasetLoss {ι X : Type*} (D : Finset ι)
    (y : ι → ℝ) (e : ι → Bool) (x : ι → X) (S : Set ((X → ℝ) × (X → ℝ) × (X → ℝ)))
    (hS : ∀ p ∈ S, ∀ n ∈ D, 0 < p.2.1 (x n) ∧ 0 < p.2.2 (x n))
    {p₀ : (X → ℝ) × (X → ℝ) × (X → ℝ)} (hp₀ : p₀ ∈ S) :
    IsMinOn (fun p : (X → ℝ) × (X → ℝ) × (X → ℝ) ↦ aldDatasetNLL D y e x p.1 p.2.1 p.2.2) S p₀ ↔
      IsMinOn (fun p : (X → ℝ) × (X → ℝ) × (X → ℝ) ↦
        aldDatasetLoss D y e x p.1 p.2.1 p.2.2) S p₀ := by
  simp only [isMinOn_iff]
  have h₀ := aldDatasetNLL_eq_aldDatasetLoss_sub D y e x p₀.1 p₀.2.1 p₀.2.2
    (fun n hn ↦ (hS p₀ hp₀ n hn).1) (fun n hn ↦ (hS p₀ hp₀ n hn).2)
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hsub := h p hp
    rw [h₀, aldDatasetNLL_eq_aldDatasetLoss_sub D y e x p.1 p.2.1 p.2.2
      (fun n hn ↦ (hS p hp n hn).1) (fun n hn ↦ (hS p hp n hn).2)] at hsub
    linarith
  · rw [h₀, aldDatasetNLL_eq_aldDatasetLoss_sub D y e x p.1 p.2.1 p.2.2
      (fun n hn ↦ (hS p hp n hn).1) (fun n hn ↦ (hS p hp n hn).2)]
    linarith [h p hp]

/-- Maximizing `aldDatasetLogLikelihood` over any admissible parameter family $S$ is equivalent
to minimizing `aldDatasetLoss` over $S$. -/
theorem isMaxOn_aldDatasetLogLikelihood_iff_isMinOn_aldDatasetLoss {ι X : Type*} (D : Finset ι)
    (y : ι → ℝ) (e : ι → Bool) (x : ι → X) (S : Set ((X → ℝ) × (X → ℝ) × (X → ℝ)))
    (hS : ∀ p ∈ S, ∀ n ∈ D, 0 < p.2.1 (x n) ∧ 0 < p.2.2 (x n))
    {p₀ : (X → ℝ) × (X → ℝ) × (X → ℝ)} (hp₀ : p₀ ∈ S) :
    IsMaxOn (fun p : (X → ℝ) × (X → ℝ) × (X → ℝ) ↦
        aldDatasetLogLikelihood D y e x p.1 p.2.1 p.2.2) S p₀ ↔
      IsMinOn (fun p : (X → ℝ) × (X → ℝ) × (X → ℝ) ↦
        aldDatasetLoss D y e x p.1 p.2.1 p.2.2) S p₀ := by
  rw [← isMinOn_aldDatasetNLL_iff_isMinOn_aldDatasetLoss D y e x S hS hp₀]
  simp only [isMaxOn_iff, isMinOn_iff, aldDatasetNLL_apply, neg_le_neg_iff]

/-! ### Section 3.3 (Left-censoring remark): Left-censored negative log-likelihood -/

/-- Per-sample negative log-likelihood $-\log F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ for a
left-censored observation under $\mathcal{AL}(\theta, \sigma, \kappa)$. -/
noncomputable def aldLeftCensLoss (θ σ κ y : ℝ) : ℝ := -Real.log (cdf (aldMeasure θ σ κ) y)

theorem aldLeftCensLoss_def :
    aldLeftCensLoss = fun θ σ κ y ↦ -Real.log (cdf (aldMeasure θ σ κ) y) := by rfl

@[simp]
theorem aldLeftCensLoss_apply (θ σ κ y : ℝ) :
    aldLeftCensLoss θ σ κ y = -Real.log (cdf (aldMeasure θ σ κ) y) := by rfl

theorem neg_log_one_sub_survivalFun_aldMeasure_eq (θ σ κ y : ℝ) :
    -Real.log (1 - survivalFun (aldMeasure θ σ κ) y) = aldLeftCensLoss θ σ κ y := by
  rw [aldLeftCensLoss_apply, survivalFun_def, sub_sub_cancel]

theorem aldLeftCensLoss_pos (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    0 < aldLeftCensLoss θ σ κ y := by
  rw [aldLeftCensLoss_apply, neg_pos]
  exact Real.log_neg (cdf_aldMeasure_pos θ hσ hκ y) (cdf_aldMeasure_lt_one θ hσ hκ y)

/-- Explicit two-branch closed form for `aldLeftCensLoss θ σ κ y` when $\sigma, \kappa > 0$. -/
theorem aldLeftCensLoss_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    aldLeftCensLoss θ σ κ y =
      if θ ≤ y then
        Real.log (κ ^ 2 + 1) - Real.log (κ ^ 2 + (1 - Real.exp (-(√2 * κ / σ * (y - θ)))))
      else Real.log (κ ^ 2 + 1) - 2 * Real.log κ + √2 / (σ * κ) * (θ - y) := by
  rw [aldLeftCensLoss_apply]
  by_cases hy : θ ≤ y
  · rw [cdf_aldMeasure_of_ge hσ hκ hy, ite_eq_left hy]
    set E := Real.exp (√2 * κ / σ * (θ - y))
    have hE_eq : Real.exp (-(√2 * κ / σ * (y - θ))) = E := by dsimp [E]; congr 1; ring
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hy))
    have hnum_pos : 0 < κ ^ 2 + (1 - E) := by have := sub_nonneg.mpr hE_le; positivity
    have hfrac : 1 - 1 / (1 + κ ^ 2) * E = (κ ^ 2 + (1 - E)) / (κ ^ 2 + 1) := by
      field_simp; ring
    rw [hE_eq, hfrac, Real.log_div hnum_pos.ne' (by positivity)]; ring
  · have hlt : y < θ := not_le.mp hy
    rw [cdf_aldMeasure_of_lt hσ hκ hlt, ite_eq_right hy,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp,
      add_comm 1 (κ ^ 2)]
    push_cast; ring

theorem aldLeftCensLoss_of_ge {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : θ ≤ y) :
    aldLeftCensLoss θ σ κ y =
      Real.log (κ ^ 2 + 1) - Real.log (κ ^ 2 + (1 - Real.exp (-(√2 * κ / σ * (y - θ))))) := by
  rw [aldLeftCensLoss_eq θ hσ hκ y, ite_eq_left hy]

theorem aldLeftCensLoss_of_lt {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : y < θ) :
    aldLeftCensLoss θ σ κ y =
      Real.log (κ ^ 2 + 1) - 2 * Real.log κ + √2 / (σ * κ) * (θ - y) := by
  rw [aldLeftCensLoss_eq θ hσ hκ y, ite_eq_right (not_le.mpr hy)]

/-! ### Section 3.2 & Appendix B.3: Residual ReLU encoder with exponential ALD heads -/

/-- Coordinatewise ReLU activation $\mathbf{v} \mapsto (\max(v_i, 0))_{i < m}$ on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def reluCoord {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ max (v i) 0

theorem reluCoord_def {m : ℕ} :
    reluCoord (m := m) = fun v ↦ WithLp.toLp 2 fun i ↦ max (v i) 0 := by rfl

@[simp]
theorem reluCoord_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    reluCoord v i = max (v i) 0 := by rfl

theorem reluCoord_nonneg {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ reluCoord v i := by
  rw [reluCoord_apply]; exact le_max_right (v i) 0

theorem continuous_reluCoord {m : ℕ} : Continuous (reluCoord (m := m)) := by
  rw [reluCoord_def]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).continuous).max continuous_const

/-- Shared two-layer ReLU encoder with residual skip connection and three exponential readout
heads predicting positive $(\theta(\mathbf{x}), \sigma(\mathbf{x}), \kappa(\mathbf{x}))$
parameters of $\mathcal{AL}(\theta(\mathbf{x}), \sigma(\mathbf{x}), \kappa(\mathbf{x}))$. -/
structure AldResidualNet (d m : ℕ) where
  /-- Shared feature-extraction linear map from $\mathbb{R}^d$ to hidden width $m$. -/
  enc₁ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Bias vector of the shared feature-extraction layer. -/
  bias₁ : EuclideanSpace ℝ (Fin m)
  /-- Hidden linear transformation inside the residual block on $\mathbb{R}^m$. -/
  enc₂ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Bias vector of the residual hidden layer. -/
  bias₂ : EuclideanSpace ℝ (Fin m)
  /-- Linear head mapping shared features to the pre-exponential location score. -/
  headLoc : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ
  /-- Scalar bias of the location head. -/
  biasLoc : ℝ
  /-- Linear head mapping shared features to the pre-exponential scale score. -/
  headScale : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ
  /-- Scalar bias of the scale head. -/
  biasScale : ℝ
  /-- Linear head mapping shared features to the pre-exponential asymmetry score. -/
  headAsym : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ
  /-- Scalar bias of the asymmetry head. -/
  biasAsym : ℝ

namespace AldResidualNet

variable {d m : ℕ} (net : AldResidualNet d m)

/-- First ReLU hidden representation $\mathbf{h}_1(\mathbf{x}) =
\mathrm{ReLU}(W_1 \mathbf{x} + \mathbf{b}_1)$. -/
noncomputable def hidden₁ (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  reluCoord (net.enc₁ x + net.bias₁)

theorem hidden₁_def : net.hidden₁ = fun x ↦ reluCoord (net.enc₁ x + net.bias₁) := by rfl

@[simp]
theorem hidden₁_apply (x : EuclideanSpace ℝ (Fin d)) :
    net.hidden₁ x = reluCoord (net.enc₁ x + net.bias₁) := by rfl

/-- Residual shared feature representation $\mathbf{h}_2(\mathbf{x}) =
\mathrm{ReLU}(W_2 \mathbf{h}_1(\mathbf{x}) + \mathbf{b}_2) + \mathbf{h}_1(\mathbf{x})$. -/
noncomputable def features (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  reluCoord (net.enc₂ (net.hidden₁ x) + net.bias₂) + net.hidden₁ x

theorem features_def : net.features =
    fun x ↦ reluCoord (net.enc₂ (net.hidden₁ x) + net.bias₂) + net.hidden₁ x := by rfl

@[simp]
theorem features_apply (x : EuclideanSpace ℝ (Fin d)) :
    net.features x = reluCoord (net.enc₂ (net.hidden₁ x) + net.bias₂) + net.hidden₁ x := by rfl

/-- Exponentially activated location prediction $\theta(\mathbf{x}) > 0$. -/
noncomputable def theta (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (net.headLoc (net.features x) + net.biasLoc)

theorem theta_def :
    net.theta = fun x ↦ Real.exp (net.headLoc (net.features x) + net.biasLoc) := by rfl

@[simp]
theorem theta_apply (x : EuclideanSpace ℝ (Fin d)) :
    net.theta x = Real.exp (net.headLoc (net.features x) + net.biasLoc) := by rfl

/-- Exponentially activated scale prediction $\sigma(\mathbf{x}) > 0$. -/
noncomputable def sigma (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (net.headScale (net.features x) + net.biasScale)

theorem sigma_def :
    net.sigma = fun x ↦ Real.exp (net.headScale (net.features x) + net.biasScale) := by rfl

@[simp]
theorem sigma_apply (x : EuclideanSpace ℝ (Fin d)) :
    net.sigma x = Real.exp (net.headScale (net.features x) + net.biasScale) := by rfl

/-- Exponentially activated asymmetry prediction $\kappa(\mathbf{x}) > 0$. -/
noncomputable def kappa (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (net.headAsym (net.features x) + net.biasAsym)

theorem kappa_def :
    net.kappa = fun x ↦ Real.exp (net.headAsym (net.features x) + net.biasAsym) := by rfl

@[simp]
theorem kappa_apply (x : EuclideanSpace ℝ (Fin d)) :
    net.kappa x = Real.exp (net.headAsym (net.features x) + net.biasAsym) := by rfl

theorem theta_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < net.theta x := Real.exp_pos _

theorem sigma_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < net.sigma x := Real.exp_pos _

theorem kappa_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < net.kappa x := Real.exp_pos _

theorem isProbabilityMeasure_aldMeasure (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (aldMeasure (net.theta x) (net.sigma x) (net.kappa x)) :=
  Papers.arxiv_2505_03712.isProbabilityMeasure_aldMeasure (net.theta x) (net.sigma_pos x)
    (net.kappa_pos x)

theorem continuous_hidden₁ : Continuous net.hidden₁ := by
  rw [hidden₁_def]
  exact continuous_reluCoord.comp
    (net.enc₁.continuous_of_finiteDimensional.add continuous_const)

theorem continuous_features : Continuous net.features := by
  rw [features_def]
  exact (continuous_reluCoord.comp
    ((net.enc₂.continuous_of_finiteDimensional.comp net.continuous_hidden₁).add
      continuous_const)).add net.continuous_hidden₁

theorem continuous_theta : Continuous net.theta := by
  rw [theta_def]
  exact Real.continuous_exp.comp
    ((net.headLoc.continuous_of_finiteDimensional.comp net.continuous_features).add
      continuous_const)

theorem continuous_sigma : Continuous net.sigma := by
  rw [sigma_def]
  exact Real.continuous_exp.comp
    ((net.headScale.continuous_of_finiteDimensional.comp net.continuous_features).add
      continuous_const)

theorem continuous_kappa : Continuous net.kappa := by
  rw [kappa_def]
  exact Real.continuous_exp.comp
    ((net.headAsym.continuous_of_finiteDimensional.comp net.continuous_features).add
      continuous_const)

theorem aldDatasetNLL_eq {ι : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    aldDatasetNLL D y e x net.theta net.sigma net.kappa =
      aldDatasetLoss D y e x net.theta net.sigma net.kappa -
        ((observedSubset D e).card : ℝ) * Real.log √2 :=
  aldDatasetNLL_eq_aldDatasetLoss_sub D y e x net.theta net.sigma net.kappa
    (fun n _ ↦ net.sigma_pos (x n)) (fun n _ ↦ net.kappa_pos (x n))

end AldResidualNet

/-- Concrete two-dimensional `AldResidualNet 2 2` instance with nontrivial feature weights and
biases for joint hypothesis verification. -/
noncomputable def exampleAldResidualNet : AldResidualNet 2 2 where
  enc₁ := LinearMap.id
  bias₁ := WithLp.toLp 2 ![1, 0]
  enc₂ := LinearMap.id
  bias₂ := WithLp.toLp 2 ![0, 1]
  headLoc := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  biasLoc := 0
  headScale := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  biasScale := 0
  headAsym :=
    PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 + PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  biasAsym := 0

/-- Joint non-vacuity verification on a mixed 3-sample dataset (`Fin 3`) containing uncensored
and right-censored observations, covariate-dependent residual ReLU-exponential predictions,
valid ALD probability measures, and the exact dataset negative log-likelihood decomposition. -/
theorem exists_mixed_survival_dataset_aldResidualNet :
    ∃ (net : AldResidualNet 2 2) (o c : Fin 3 → ℝ) (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      let y := fun n ↦ observedTime (o n) (c n)
      let e := fun n ↦ eventIndicator (o n) (c n)
      (observedSubset (Finset.univ : Finset (Fin 3)) e).card = 2 ∧
      (censoredSubset (Finset.univ : Finset (Fin 3)) e).card = 1 ∧
      net.theta (x 0) ≠ net.theta (x 1) ∧
      (∀ n, IsProbabilityMeasure
        (aldMeasure (net.theta (x n)) (net.sigma (x n)) (net.kappa (x n)))) ∧
      aldDatasetNLL Finset.univ y e x net.theta net.sigma net.kappa =
        aldDatasetLoss Finset.univ y e x net.theta net.sigma net.kappa - 2 * Real.log √2 := by
  refine ⟨exampleAldResidualNet, ![1, 4, 2], ![3, 2, 5],
    fun i ↦ match i with
      | 0 => WithLp.toLp 2 ![0, 1]
      | 1 => WithLp.toLp 2 ![1, 0]
      | 2 => WithLp.toLp 2 ![-2, 2], ?_⟩
  dsimp only
  have ho_card : (observedSubset (Finset.univ : Finset (Fin 3))
      (fun n ↦ eventIndicator (![1, 4, 2] n) (![3, 2, 5] n))).card = 2 := by
    have heq : observedSubset (Finset.univ : Finset (Fin 3))
        (fun n ↦ eventIndicator (![1, 4, 2] n) (![3, 2, 5] n)) = {0, 2} := by
      ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    rw [heq]; decide
  have hc_card : (censoredSubset (Finset.univ : Finset (Fin 3))
      (fun n ↦ eventIndicator (![1, 4, 2] n) (![3, 2, 5] n))).card = 1 := by
    have hsum := card_observedSubset_add_card_censoredSubset (Finset.univ : Finset (Fin 3))
      (fun n ↦ eventIndicator (![1, 4, 2] n) (![3, 2, 5] n))
    rw [ho_card] at hsum; change 2 + _ = 3 at hsum; omega
  have htheta_ne : exampleAldResidualNet.theta (WithLp.toLp 2 ![0, 1]) ≠
      exampleAldResidualNet.theta (WithLp.toLp 2 ![1, 0]) := by
    simp [exampleAldResidualNet, AldResidualNet.theta, AldResidualNet.features,
      AldResidualNet.hidden₁]
  refine ⟨ho_card, hc_card, htheta_ne,
    fun n ↦ exampleAldResidualNet.isProbabilityMeasure_aldMeasure _, ?_⟩
  rw [exampleAldResidualNet.aldDatasetNLL_eq, ho_card, Nat.cast_ofNat]

end Papers.arxiv_2505_03712
