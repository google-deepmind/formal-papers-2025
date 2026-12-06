module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.DiracExplicitAndW2

import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Discrete Schemes, Stable Diffusion, and Appendix A Bayes Derivation

Formalization in Lean 4 under standard Lean axioms of Section 4.3
(`\eqref{eq:euler}`--`\eqref{eq:sig_n}`)
and Appendix A (, ,
`\eqref{eq:stable_formula}`--`\eqref{eq:sigma2_m_appendix}`) of
`reverse_diff.tex`:

1. **Euler--Maruyama discretization (`\eqref{eq:euler}`)**: `ouReverseEulerStep`, its Gaussian
   conditional transition law (`hasLaw_ouReverseEulerStep`), and a covariance/variance mismatch
   counterexample (`ouReverseEulerStepPaperRaw_variance_mismatch`) for the missing $\sqrt{2}$ in the
   noise coefficient of `reverse_diff.tex` line 914.
2. **Exact integration of the frozen-$\overline{\mathbf{x}}_0$ linear SDE (`\eqref{eq:linear_SDE}`
   $\to$ `\eqref{eq:euler_better}`)**: `ouReverseLinearSDEStep` and its Itô SDE characterization
   (`isMultiLocalItoProcess_ouReverseLinearSDEStepCoord`) and Gaussian step law
   (`hasLaw_ouReverseLinearSDEStep`).
3. **Stable Diffusion equivalence (`\eqref{eq:stable_diffusion}`--`\eqref{eq:sig_n}`)**:
   `stableDiffusionMean`, `stableDiffusionVar`, `ouReverseStableDiffStep`, and exact algebraic and
   distributional equivalence with `\eqref{eq:euler_better}`
   (`ouReverseStableDiffStep_eq_stableDiffusion`).
4. **Product of isotropic Gaussians (Appendix A, Lemma `\ref{lem:product_gauss}`)**:
   `productGaussMean`, `productGaussVar`, pointwise density-product identity
   (`multivariateGaussianPDFReal_mul_eq`), and normalized measure-level Bayes posterior
   (`bayesPosterior_mul_multivariateGaussian_eq`).
5. **Markov Bayes derivation of Stable Diffusion (Appendix A, `\eqref{eq:stable_formula}`--
   `\eqref{eq:sigma2_m_appendix}`)**: `appendixStableMean`, `appendixStableVar`, exact
   Ornstein--Uhlenbeck Bayes ratio (`ouTransitionDensity_bayes_ratio_eq`), identification with
   `stableDiffusionMean`/`stableDiffusionVar`, and regular conditional law of $X_{m-1}$ given
   $(X_m, X_0 = x_0)$ on the two-step Markov chain `ouTransitionKernel t_{m-1} x₀ ⊗ₘ
   ouTransitionKernel Δt_m` (`ouMarkovTwoStep_condLaw_eq`).

## Main declarations

* `Papers.arxiv_2501_17054.ouReverseEulerStep`,
  `Papers.arxiv_2501_17054.hasLaw_ouReverseEulerStep`,
  `Papers.arxiv_2501_17054.ouReverseEulerStepPaperRaw`,
  `Papers.arxiv_2501_17054.ouReverseEulerStepPaperRaw_variance_mismatch`.
* `Papers.arxiv_2501_17054.ouReverseLinearSDEStep`,
  `Papers.arxiv_2501_17054.isMultiLocalItoProcess_ouReverseLinearSDEStepCoord`,
  `Papers.arxiv_2501_17054.hasLaw_ouReverseLinearSDEStep`.
* `Papers.arxiv_2501_17054.stableDiffusionMean`,
  `Papers.arxiv_2501_17054.stableDiffusionVar`,
  `Papers.arxiv_2501_17054.ouReverseStableDiffStep`,
  `Papers.arxiv_2501_17054.ouReverseStableDiffStep_eq_stableDiffusion`.
* `Papers.arxiv_2501_17054.productGaussMean`,
  `Papers.arxiv_2501_17054.productGaussVar`,
  `Papers.arxiv_2501_17054.multivariateGaussianPDFReal_mul_eq`,
  `Papers.arxiv_2501_17054.bayesPosterior_mul_multivariateGaussian_eq`.
* `Papers.arxiv_2501_17054.appendixStableMean`,
  `Papers.arxiv_2501_17054.appendixStableVar`,
  `Papers.arxiv_2501_17054.ouTransitionDensity_bayes_ratio_eq`,
  `Papers.arxiv_2501_17054.ouMarkovTwoStep_condLaw_eq`.

## Source correspondence

`reverse_diff.tex`:
*  (`\eqref{eq:euler}`, `\eqref{eq:linear_SDE}`--`\eqref{eq:sig_n}`,
  `\eqref{eq:stable_diffusion}`--`\eqref{eq:sig_n}`): Section 4.3 (module parts 1--3).
*  (,
  `\eqref{eq:stable_formula}`--`\eqref{eq:sigma2_m_appendix}`): Appendix A (module parts 4--5).

## Formalization Notes

* In `arXiv:2501.17054` (`reverse_diff.tex`, `\eqref{eq:euler}`, line 914), the Euler--Maruyama
  discretization of `\eqref{eq:reverse_SDE_alternative_form}` writes the Gaussian noise term as
  $\sqrt{\Delta s_n}\,\epsilon_n$ rather than $\sqrt{2\,\Delta s_n}\,\epsilon_n$, omitting the
  $\sqrt{2}$ factor from the $\sqrt{2}\,\mathrm{d}B_s$ diffusion term
  (`ouReverseEulerStep`, `ouReverseEulerStepPaperRaw_variance_mismatch`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 4. Euler--Maruyama, Frozen Linear SDE Step, and Stable Diffusion -/

section DiscreteSchemes

/-- Corrected Euler--Maruyama discretization (`\eqref{eq:euler}`) of the reverse SDE
`\eqref{eq:reverse_SDE_alternative_form}` with diffusion $\sqrt{2}\,\mathrm{d}B_s$ over step
$\Delta s_n > 0$ at remaining forward time $t_n = T_* - s_n$:
$$X_{\mathrm{next}} = x + \Delta s_n \left(x + 2\,\frac{\mathrm{e}^{-t_n}\overline{x}_0 - x}
{1 - \mathrm{e}^{-2t_n}}\right) + \sqrt{2\,\Delta s_n}\,\epsilon.$$ -/
def ouReverseEulerStep {d : ℕ} (t_n Δs : ℝ) (xbar₀ x ε : Euc(d)) : Euc(d) :=
  x + Δs • reverseDriftOfOrigin t_n xbar₀ x + Real.sqrt (2 * Δs) • ε

/-- Definitional unfolding of `ouReverseEulerStep`. -/
theorem ouReverseEulerStep_def {d : ℕ} (t_n Δs : ℝ) (xbar₀ x ε : Euc(d)) :
    ouReverseEulerStep t_n Δs xbar₀ x ε =
      x + Δs • (x + (2 / ouVariance t_n) • (Real.exp (-t_n) • xbar₀ - x)) +
        Real.sqrt (2 * Δs) • ε := rfl

/-- Raw Euler--Maruyama formula printed in `reverse_diff.tex` (`\eqref{eq:euler}`, line 914), which
omits the factor $\sqrt{2}$ in the Gaussian increment ($\sqrt{\Delta s}\,\epsilon$ instead of
$\sqrt{2\,\Delta s}\,\epsilon$). -/
def ouReverseEulerStepPaperRaw {d : ℕ} (t_n Δs : ℝ) (xbar₀ x ε : Euc(d)) : Euc(d) :=
  x + Δs • reverseDriftOfOrigin t_n xbar₀ x + Real.sqrt Δs • ε

/-- Exact Gaussian law of one corrected Euler--Maruyama step `ouReverseEulerStep` when
$\epsilon \sim \mathcal{N}(0, \mathrm{Id})$ and $\Delta s \ge 0$. -/
theorem hasLaw_ouReverseEulerStep {d : ℕ} (t_n : ℝ) {Δs : ℝ} (hΔ : 0 ≤ Δs)
    (xbar₀ x : Euc(d)) :
    HasLaw (ouReverseEulerStep t_n Δs xbar₀ x)
      (multivariateGaussian (x + Δs • reverseDriftOfOrigin t_n xbar₀ x)
        ((2 * Δs) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (stdGaussian (Euc(d))) := by
  have h1 : (stdGaussian (Euc(d))) = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [multivariateGaussian]
  have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) Matrix.PosSemidef.one
    (x + Δs • reverseDriftOfOrigin t_n xbar₀ x) (Real.sqrt (2 * Δs))
  simp only [smul_zero, add_zero] at hmap
  rw [Real.sq_sqrt (by linarith)] at hmap
  have hcont : Continuous (ouReverseEulerStep t_n Δs xbar₀ x) := by
    unfold ouReverseEulerStep; fun_prop
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  change (stdGaussian (Euc(d))).map (fun ε ↦ (x + Δs • reverseDriftOfOrigin t_n xbar₀ x) +
      Real.sqrt (2 * Δs) • ε) = _
  rw [h1, hmap]

/-- **Erratum witness (`reverse_diff.tex`, `\eqref{eq:euler}`, line 914)**: for every dimension
$d \ge 1$ (`NeZero d`) and every positive step $\Delta s > 0$, the Gaussian step law of
`ouReverseEulerStepPaperRaw` has covariance $\Delta s\,\mathrm{Id}$, which disagrees strictly with
the true Euler--Maruyama discretization covariance $2\,\Delta s\,\mathrm{Id}$ of the reverse SDE
`\eqref{eq:reverse_SDE_alternative_form}` (`\mathrm{d}B_s` coefficient $\sqrt{2}$). -/
theorem ouReverseEulerStepPaperRaw_variance_mismatch {d : ℕ} [NeZero d] (t_n : ℝ) {Δs : ℝ}
    (hΔ : 0 < Δs) (xbar₀ x : Euc(d)) :
    (stdGaussian (Euc(d))).map (ouReverseEulerStepPaperRaw t_n Δs xbar₀ x) =
      multivariateGaussian (x + Δs • reverseDriftOfOrigin t_n xbar₀ x)
        (Δs • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (stdGaussian (Euc(d))).map (ouReverseEulerStepPaperRaw t_n Δs xbar₀ x) ≠
      (stdGaussian (Euc(d))).map (ouReverseEulerStep t_n Δs xbar₀ x) := by
  have h1 : (stdGaussian (Euc(d))) = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [multivariateGaussian]
  have hmap_raw := map_add_smul_multivariateGaussian (0 : Euc(d)) Matrix.PosSemidef.one
    (x + Δs • reverseDriftOfOrigin t_n xbar₀ x) (Real.sqrt Δs)
  simp only [smul_zero, add_zero, Real.sq_sqrt hΔ.le] at hmap_raw
  have hlaw_raw : (stdGaussian (Euc(d))).map (ouReverseEulerStepPaperRaw t_n Δs xbar₀ x) =
      multivariateGaussian (x + Δs • reverseDriftOfOrigin t_n xbar₀ x)
        (Δs • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    change (stdGaussian (Euc(d))).map (fun ε ↦ (x + Δs • reverseDriftOfOrigin t_n xbar₀ x) +
        Real.sqrt Δs • ε) = _
    rw [h1, hmap_raw]
  refine ⟨hlaw_raw, fun heq ↦ ?_⟩
  rw [hlaw_raw, (hasLaw_ouReverseEulerStep t_n hΔ.le xbar₀ x).map_eq] at heq
  have hcov := congrArg covarianceBilin heq
  have hpsd1 : (Δs • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hΔ.le
  have hpsd2 : ((2 * Δs) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by linarith)
  let e : Euc(d) := EuclideanSpace.single 0 (1 : ℝ)
  have heval := congrArg (fun B ↦ B e e) hcov
  rw [covarianceBilin_multivariateGaussian hpsd1,
    covarianceBilin_multivariateGaussian hpsd2] at heval
  have he_dot : e.ofLp ⬝ᵥ e.ofLp = 1 := by
    have hdot : e.ofLp ⬝ᵥ e.ofLp = ⟪e, e⟫ := (EuclideanSpace.inner_eq_star_dotProduct e e).symm
    rw [hdot, EuclideanSpace.inner_single_left]
    simp [e]
  have he_lhs : e.ofLp ⬝ᵥ (Δs • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ e.ofLp = Δs := by
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, he_dot]
  have he_rhs : e.ofLp ⬝ᵥ ((2 * Δs) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ e.ofLp = 2 * Δs := by
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, he_dot]
  rw [he_lhs, he_rhs] at heval
  linarith

/-- Exact pathwise integration of the frozen-$\overline{\mathbf{x}}_0$ linear SDE
`\eqref{eq:linear_SDE}` over a step $[0, \Delta s_n]$ starting at $x_n$ with remaining forward time
$t_n = T_* - s_n > \Delta s_n > 0$. This equals `ouReverseDiracProcess t_n Δs xbar₀ x_n`. -/
def ouReverseLinearSDEStep {d : ℕ} (t_n : ℝ) (Δs : ℝ≥0) (xbar₀ x_n : Euc(d))
    (ω : MultiWienerSpace (Fin d)) : Euc(d) :=
  ouReverseDiracProcess t_n Δs xbar₀ x_n Δs ω

/-- **Linear SDE verification (`\eqref{eq:linear_SDE}`)**: for $0 < \Delta s < t_n$, the process
`u ↦ ouReverseDiracProcess t_n Δs xbar₀ x_n u ω` solves the frozen-$\overline{\mathbf{x}}_0$
linear SDE $\mathrm{d}X_u = \big(-\tanh(\frac{t_n - u}{2}) X_u + \mathrm{csch}(t_n - u)
(\overline{x}_0 - X_u)\big)\,\mathrm{d}u + \sqrt{2}\,\mathrm{d}B_u$ on $u \in [0, \Delta s]$
starting at $x_n$ and evaluates at $u = \Delta s$ to `ouReverseLinearSDEStep`. -/
theorem isMultiLocalItoProcess_ouReverseLinearSDEStepCoord {d : ℕ} {t_n : ℝ}
    {Δs : ℝ≥0} (hΔ_lt : (Δs : ℝ) < t_n) (xbar₀ x_n : Euc(d)) (k : Fin d) :
    ∃ (a : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ)
      (b : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ),
      IsMultiLocalItoProcess (ouReverseDiracCoord t_n Δs xbar₀ x_n k) (fun _ ↦ x_n k) a b ∧
      (∀ u ≤ Δs, ∀ ω,
        a u ω =
          ((-Real.tanh ((t_n - (u : ℝ)) / 2)) •
            ouReverseDiracProcess t_n Δs xbar₀ x_n u ω +
            (Real.sinh (t_n - (u : ℝ)))⁻¹ •
              (xbar₀ - ouReverseDiracProcess t_n Δs xbar₀ x_n u ω)) k) ∧
      (∀ j : Fin d, ∀ u : ℝ≥0, ∀ ω, b j u ω = if j = k then Real.sqrt 2 else 0) := by
  have ht_pos : 0 < t_n := lt_of_le_of_lt Δs.coe_nonneg hΔ_lt
  obtain ⟨a, b, hproc, ha, hb⟩ :=
    isMultiLocalItoProcess_ouReverseDiracCoord ht_pos hΔ_lt xbar₀ x_n k
  refine ⟨a, b, hproc, fun u hu ω ↦ ?_, hb⟩
  have hu_lt : (u : ℝ) < t_n := lt_of_le_of_lt (NNReal.coe_le_coe.mpr hu) hΔ_lt
  have h1 := ha u hu ω
  rw [ouReverseDrift_eq_tanh_half_csch (Measure.dirac xbar₀) hu_lt,
    ouExpectedOrigin_dirac xbar₀ (sub_pos.mpr hu_lt)] at h1
  exact h1

/-- **Exact Gaussian law of `\eqref{eq:euler_better}`**: for $0 < \Delta s < t_n$ and
$t_{n+1} = t_n - \Delta s > 0$,
$$\cev{X}_{s_{n+1}} \sim \mathcal{N}\!\left(\frac{\sinh t_{n+1}}{\sinh t_n}\,x_n +
\frac{\sinh \Delta s}{\sinh t_n}\,\overline{x}_0,\;
2\,\sinh(t_{n+1})\frac{\sinh \Delta s}{\sinh t_n}\,\mathrm{Id}\right).$$ -/
theorem hasLaw_ouReverseLinearSDEStep {d : ℕ} {t_n : ℝ} {Δs : ℝ≥0} (hΔ_lt : (Δs : ℝ) < t_n)
    (xbar₀ x_n : Euc(d)) :
    HasLaw (ouReverseLinearSDEStep t_n Δs xbar₀ x_n)
      (multivariateGaussian
        ((Real.sinh (t_n - (Δs : ℝ)) / Real.sinh t_n) • x_n +
          (Real.sinh (Δs : ℝ) / Real.sinh t_n) • xbar₀)
        ((2 * Real.sinh (t_n - (Δs : ℝ)) * Real.sinh (Δs : ℝ) / Real.sinh t_n) •
          (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multiWienerMeasure (Fin d)) :=
  hasLaw_ouReverseDiracProcess (lt_of_le_of_lt Δs.coe_nonneg hΔ_lt) hΔ_lt le_rfl xbar₀ x_n

/-- Conditional mean $\mu_{n+1}$ in the Stable Diffusion discrete formula (`\eqref{eq:mu_n}`):
$$\mu_{n+1} = \frac{\mathrm{e}^{-\Delta s_n}(1 - \mathrm{e}^{-2 t_{n+1}})}{1 - \mathrm{e}^{-2 t_n}}
x_n + \frac{\mathrm{e}^{-t_{n+1}}(1 - \mathrm{e}^{-2\Delta s_n})}{1 - \mathrm{e}^{-2 t_n}}
\overline{x}_0.$$ -/
def stableDiffusionMean {d : ℕ} (t_n t_next Δs : ℝ) (x_n xbar₀ : Euc(d)) : Euc(d) :=
  (Real.exp (-Δs) * (1 - Real.exp (-2 * t_next)) / (1 - Real.exp (-2 * t_n))) • x_n +
    (Real.exp (-t_next) * (1 - Real.exp (-2 * Δs)) / (1 - Real.exp (-2 * t_n))) • xbar₀

/-- Conditional scalar variance $\sigma_{n+1}^2$ in the Stable Diffusion discrete formula
(`\eqref{eq:sig_n}`):
$$\sigma_{n+1}^2 = \frac{(1 - \mathrm{e}^{-2 t_{n+1}})(1 - \mathrm{e}^{-2\Delta s_n})}
{1 - \mathrm{e}^{-2 t_n}}.$$ -/
def stableDiffusionVar (t_n t_next Δs : ℝ) : ℝ :=
  (1 - Real.exp (-2 * t_next)) * (1 - Real.exp (-2 * Δs)) / (1 - Real.exp (-2 * t_n))

/-- Stable Diffusion transition map (`\eqref{eq:stable_diffusion}`):
$X_{s_{n+1}} = \mu_{n+1} + \sigma_{n+1}\,\epsilon$. -/
def ouReverseStableDiffStep {d : ℕ} (t_n t_next Δs : ℝ) (x_n xbar₀ ε : Euc(d)) : Euc(d) :=
  stableDiffusionMean t_n t_next Δs x_n xbar₀ + Real.sqrt (stableDiffusionVar t_n t_next Δs) • ε

private lemma sinh_exp_denoms_ne_zero {t_n : ℝ} (ht_ne : t_n ≠ 0) :
    Real.exp t_n ^ 2 - 1 ≠ 0 ∧ Real.exp t_n - 1 / Real.exp t_n ≠ 0 ∧
      1 - (1 / Real.exp t_n) ^ 2 ≠ 0 := by
  have hE_pos : 0 < Real.exp t_n := Real.exp_pos _
  have hE2_ne : Real.exp t_n ^ 2 - 1 ≠ 0 := by
    intro h
    have hE2 : Real.exp t_n ^ 2 = 1 := sub_eq_zero.mp h
    have hE1 : Real.exp t_n = 1 := by nlinarith
    exact ht_ne (Real.exp_injective (by simpa using hE1))
  refine ⟨hE2_ne, ?_, ?_⟩
  · intro h
    apply hE2_ne
    have : Real.exp t_n * (Real.exp t_n - 1 / Real.exp t_n) = Real.exp t_n ^ 2 - 1 := by
      field_simp [hE_pos.ne']
    rw [h, mul_zero] at this
    exact this.symm
  · intro h
    apply hE2_ne
    have : Real.exp t_n ^ 2 * (1 - (1 / Real.exp t_n) ^ 2) = Real.exp t_n ^ 2 - 1 := by
      field_simp [hE_pos.ne']
    rw [h, mul_zero] at this
    exact this.symm

/-- **Hyperbolic-to-exponential weight identity 1**: for $t_{n+1} = t_n - \Delta s$ ($t_n \ne 0$),
$$\frac{\sinh t_{n+1}}{\sinh t_n} =
\frac{\mathrm{e}^{-\Delta s}(1 - \mathrm{e}^{-2 t_{n+1}})}{1 - \mathrm{e}^{-2 t_n}}.$$ -/
theorem sinh_div_sinh_eq_exp_weight {t_n Δs : ℝ} (ht_ne : t_n ≠ 0) :
    Real.sinh (t_n - Δs) / Real.sinh t_n =
      Real.exp (-Δs) * (1 - Real.exp (-2 * (t_n - Δs))) / (1 - Real.exp (-2 * t_n)) := by
  obtain ⟨hE2_ne, hden1, hden2⟩ := sinh_exp_denoms_ne_zero ht_ne
  have hE_pos : 0 < Real.exp t_n := Real.exp_pos _
  have hD_pos : 0 < Real.exp Δs := Real.exp_pos _
  rw [Real.sinh_eq, Real.sinh_eq,
    show Real.exp (-t_n) = 1 / Real.exp t_n by rw [one_div, Real.exp_neg],
    show Real.exp (-Δs) = 1 / Real.exp Δs by rw [one_div, Real.exp_neg],
    show Real.exp (t_n - Δs) = Real.exp t_n / Real.exp Δs by
      rw [show t_n - Δs = t_n + (-Δs) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv],
    show Real.exp (-(t_n - Δs)) = Real.exp Δs / Real.exp t_n by
      rw [show -(t_n - Δs) = Δs + (-t_n) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv],
    show Real.exp (-2 * t_n) = (1 / Real.exp t_n) ^ 2 by
      rw [show -2 * t_n = (-t_n) + (-t_n) by ring, Real.exp_add, Real.exp_neg, one_div]; ring,
    show Real.exp (-2 * (t_n - Δs)) = (Real.exp Δs / Real.exp t_n) ^ 2 by
      rw [show -2 * (t_n - Δs) = (-(t_n - Δs)) + (-(t_n - Δs)) by ring, Real.exp_add,
        show -(t_n - Δs) = Δs + (-t_n) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv]; ring]
  field_simp [hden1, hden2, hE2_ne, hE_pos.ne', hD_pos.ne']

/-- **Hyperbolic-to-exponential weight identity 2**: for $t_{n+1} = t_n - \Delta s$ ($t_n \ne 0$),
$$\frac{\sinh \Delta s}{\sinh t_n} =
\frac{\mathrm{e}^{-t_{n+1}}(1 - \mathrm{e}^{-2\Delta s})}{1 - \mathrm{e}^{-2 t_n}}.$$ -/
theorem sinh_delta_div_sinh_eq_exp_weight {t_n Δs : ℝ} (ht_ne : t_n ≠ 0) :
    Real.sinh Δs / Real.sinh t_n =
      Real.exp (-(t_n - Δs)) * (1 - Real.exp (-2 * Δs)) / (1 - Real.exp (-2 * t_n)) := by
  obtain ⟨hE2_ne, hden1, hden2⟩ := sinh_exp_denoms_ne_zero ht_ne
  have hE_pos : 0 < Real.exp t_n := Real.exp_pos _
  have hD_pos : 0 < Real.exp Δs := Real.exp_pos _
  rw [Real.sinh_eq, Real.sinh_eq,
    show Real.exp (-t_n) = 1 / Real.exp t_n by rw [one_div, Real.exp_neg],
    show Real.exp (-Δs) = 1 / Real.exp Δs by rw [one_div, Real.exp_neg],
    show Real.exp (-(t_n - Δs)) = Real.exp Δs / Real.exp t_n by
      rw [show -(t_n - Δs) = Δs + (-t_n) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv],
    show Real.exp (-2 * t_n) = (1 / Real.exp t_n) ^ 2 by
      rw [show -2 * t_n = (-t_n) + (-t_n) by ring, Real.exp_add, Real.exp_neg, one_div]; ring,
    show Real.exp (-2 * Δs) = (1 / Real.exp Δs) ^ 2 by
      rw [show -2 * Δs = (-Δs) + (-Δs) by ring, Real.exp_add, Real.exp_neg, one_div]; ring]
  field_simp [hden1, hden2, hE2_ne, hE_pos.ne', hD_pos.ne']

/-- **Hyperbolic-to-exponential variance identity (`\eqref{eq:sig_n}`)**: for
$t_{n+1} = t_n - \Delta s$ ($t_n \ne 0$),
$$2\,\sinh(t_{n+1})\frac{\sinh \Delta s}{\sinh t_n} = \mathrm{stableDiffusionVar}\;t_n\;
(t_n - \Delta s)\;\Delta s.$$ -/
theorem two_sinh_mul_div_sinh_eq_stableDiffusionVar {t_n Δs : ℝ} (ht_ne : t_n ≠ 0) :
    2 * Real.sinh (t_n - Δs) * Real.sinh Δs / Real.sinh t_n =
      stableDiffusionVar t_n (t_n - Δs) Δs := by
  dsimp only [stableDiffusionVar]
  obtain ⟨hE2_ne, hden1, hden2⟩ := sinh_exp_denoms_ne_zero ht_ne
  have hE_pos : 0 < Real.exp t_n := Real.exp_pos _
  have hD_pos : 0 < Real.exp Δs := Real.exp_pos _
  rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq,
    show Real.exp (-t_n) = 1 / Real.exp t_n by rw [one_div, Real.exp_neg],
    show Real.exp (-Δs) = 1 / Real.exp Δs by rw [one_div, Real.exp_neg],
    show Real.exp (t_n - Δs) = Real.exp t_n / Real.exp Δs by
      rw [show t_n - Δs = t_n + (-Δs) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv],
    show Real.exp (-(t_n - Δs)) = Real.exp Δs / Real.exp t_n by
      rw [show -(t_n - Δs) = Δs + (-t_n) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv],
    show Real.exp (-2 * t_n) = (1 / Real.exp t_n) ^ 2 by
      rw [show -2 * t_n = (-t_n) + (-t_n) by ring, Real.exp_add, Real.exp_neg, one_div]; ring,
    show Real.exp (-2 * Δs) = (1 / Real.exp Δs) ^ 2 by
      rw [show -2 * Δs = (-Δs) + (-Δs) by ring, Real.exp_add, Real.exp_neg, one_div]; ring,
    show Real.exp (-2 * (t_n - Δs)) = (Real.exp Δs / Real.exp t_n) ^ 2 by
      rw [show -2 * (t_n - Δs) = (-(t_n - Δs)) + (-(t_n - Δs)) by ring, Real.exp_add,
        show -(t_n - Δs) = Δs + (-t_n) by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv]; ring]
  field_simp [hden1, hden2, hE2_ne, hE_pos.ne', hD_pos.ne']

/-- **Stable Diffusion equivalence (`\eqref{eq:euler_better}` $\iff$
`\eqref{eq:stable_diffusion}`--`\eqref{eq:sig_n}`)**: for $0 < \Delta s < t_n$ and
$t_{n+1} = t_n - \Delta s$, the exact Gaussian step of the frozen-$\overline{\mathbf{x}}_0$ linear
SDE `ouReverseLinearSDEStep` equals the distribution of the Stable Diffusion step
`ouReverseStableDiffStep` when $\epsilon \sim \mathcal{N}(0, \mathrm{Id})$. -/
theorem ouReverseStableDiffStep_eq_stableDiffusion {d : ℕ} {t_n : ℝ} {Δs : ℝ≥0}
    (hΔ_lt : (Δs : ℝ) < t_n) (xbar₀ x_n : Euc(d)) :
    (multiWienerMeasure (Fin d)).map (ouReverseLinearSDEStep t_n Δs xbar₀ x_n) =
      (stdGaussian (Euc(d))).map
        (ouReverseStableDiffStep t_n (t_n - (Δs : ℝ)) (Δs : ℝ) x_n xbar₀) := by
  have ht_pos : 0 < t_n := lt_of_le_of_lt Δs.coe_nonneg hΔ_lt
  have ht_next_pos : 0 < t_n - (Δs : ℝ) := sub_pos.mpr hΔ_lt
  have hL := (hasLaw_ouReverseLinearSDEStep hΔ_lt xbar₀ x_n).map_eq
  have hmean :
      (Real.sinh (t_n - (Δs : ℝ)) / Real.sinh t_n) • x_n +
          (Real.sinh (Δs : ℝ) / Real.sinh t_n) • xbar₀ =
        stableDiffusionMean t_n (t_n - (Δs : ℝ)) (Δs : ℝ) x_n xbar₀ := by
    dsimp only [stableDiffusionMean]
    rw [sinh_div_sinh_eq_exp_weight ht_pos.ne',
      sinh_delta_div_sinh_eq_exp_weight ht_pos.ne']
  have hvar :
      2 * Real.sinh (t_n - (Δs : ℝ)) * Real.sinh (Δs : ℝ) / Real.sinh t_n =
        stableDiffusionVar t_n (t_n - (Δs : ℝ)) (Δs : ℝ) :=
    two_sinh_mul_div_sinh_eq_stableDiffusionVar ht_pos.ne'
  have hvar_nn : 0 ≤ stableDiffusionVar t_n (t_n - (Δs : ℝ)) (Δs : ℝ) := by
    dsimp only [stableDiffusionVar]
    have h1 : Real.exp (-2 * (t_n - (Δs : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have h2 : Real.exp (-2 * (Δs : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Δs.coe_nonneg])
    have h3 : Real.exp (-2 * t_n) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) (sub_pos.mpr h3).le
  have h1 : (stdGaussian (Euc(d))) = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [multivariateGaussian]
  have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) Matrix.PosSemidef.one
    (stableDiffusionMean t_n (t_n - (Δs : ℝ)) (Δs : ℝ) x_n xbar₀)
    (Real.sqrt (stableDiffusionVar t_n (t_n - (Δs : ℝ)) (Δs : ℝ)))
  simp only [smul_zero, add_zero, Real.sq_sqrt hvar_nn] at hmap
  rw [hL, hmean, hvar, ← hmap, ← h1]
  rfl

end DiscreteSchemes

/-! ### 5. Appendix A: Product of Gaussians and Bayes Derivation of Stable Diffusion -/

section AppendixA

/-- Mean $\overline{\mu} = \frac{\sigma_2^2 \mu_1 + \sigma_1^2 \mu_2}{\sigma_1^2 + \sigma_2^2}$
of the normalized product of two isotropic Gaussian densities (`\eqref{eq:mu_sigma2_lemma}`). -/
def productGaussMean {d : ℕ} (σ₁ σ₂ : ℝ) (μ₁ μ₂ : Euc(d)) : Euc(d) :=
  (σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)) • μ₁ + (σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)) • μ₂

/-- Variance $\overline{\sigma}^2 = \frac{\sigma_1^2 \sigma_2^2}{\sigma_1^2 + \sigma_2^2}$
of the normalized product of two isotropic Gaussian densities (`\eqref{eq:mu_sigma2_lemma}`). -/
def productGaussVar (σ₁ σ₂ : ℝ) : ℝ :=
  σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)

private lemma det_smul_one_eq {d : ℕ} (v : ℝ) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).det = v ^ d := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma inv_smul_one_toEuclideanLin {d : ℕ} {v : ℝ} (hv : v ≠ 0) (w : Euc(d)) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin w = v⁻¹ • w := by
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [smul_mul_smul, one_mul, mul_inv_cancel₀ hv, one_smul]
  rw [hinv]
  simp [Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one]

private lemma multivariateGaussianPDFReal_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v)
    (m z : Euc(d)) :
    multivariateGaussianPDFReal m (v • (1 : Matrix (Fin d) (Fin d) ℝ)) z =
      (2 * π) ^ (-(d : ℝ) / 2) * (v ^ d) ^ (-(1 : ℝ) / 2) *
        Real.exp (-‖z - m‖ ^ 2 / (2 * v)) := by
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, det_smul_one_eq, inv_smul_one_toEuclideanLin hv.ne',
    inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2
  ring

/-- **Lemma `\ref{lem:product_gauss}`** (exact normalizing constant): for $\sigma_1, \sigma_2 > 0$,
$\mu_1, \mu_2, z \in \mathbb{R}^d$,
$$f(z)\,g(z) = c(\mu_1, \mu_2)\,\mathrm{multivariateGaussianPDFReal}\;\overline{\mu}\;
(\overline{\sigma}^2\,\mathrm{Id})\;z,$$
where $f = \mathcal{N}(\mu_1, \sigma_1^2\,\mathrm{Id})$,
$g = \mathcal{N}(\mu_2, \sigma_2^2\,\mathrm{Id})$, and $c(\mu_1, \mu_2) =
\mathrm{multivariateGaussianPDFReal}\;\mu_1\;((\sigma_1^2 + \sigma_2^2)\,\mathrm{Id})\;\mu_2 > 0$.
-/
theorem multivariateGaussianPDFReal_mul_eq {d : ℕ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (μ₁ μ₂ z : Euc(d)) :
    multivariateGaussianPDFReal μ₁ (σ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) z *
        multivariateGaussianPDFReal μ₂ (σ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) z =
      multivariateGaussianPDFReal μ₁ ((σ₁ ^ 2 + σ₂ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) μ₂ *
        multivariateGaussianPDFReal (productGaussMean σ₁ σ₂ μ₁ μ₂)
          (productGaussVar σ₁ σ₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) z := by
  have hs_pos : 0 < σ₁ ^ 2 + σ₂ ^ 2 := by positivity
  have hv_pos : 0 < productGaussVar σ₁ σ₂ := by dsimp only [productGaussVar]; positivity
  rw [multivariateGaussianPDFReal_smul_one (sq_pos_of_pos hσ₁),
    multivariateGaussianPDFReal_smul_one (sq_pos_of_pos hσ₂),
    multivariateGaussianPDFReal_smul_one hs_pos,
    multivariateGaussianPDFReal_smul_one hv_pos]
  have hdet_prod :
      ((σ₁ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) * ((σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) =
        ((σ₁ ^ 2 + σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) *
          ((productGaussVar σ₁ σ₂) ^ d) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    calc (σ₁ ^ 2) ^ d * (σ₂ ^ 2) ^ d
        = (σ₁ ^ 2 * σ₂ ^ 2) ^ d := (mul_pow _ _ d).symm
      _ = ((σ₁ ^ 2 + σ₂ ^ 2) * productGaussVar σ₁ σ₂) ^ d := by
          congr 1
          dsimp only [productGaussVar]
          field_simp [hs_pos.ne']
      _ = (σ₁ ^ 2 + σ₂ ^ 2) ^ d * (productGaussVar σ₁ σ₂) ^ d := mul_pow _ _ d
  have hquad :
      -‖z - μ₁‖ ^ 2 / (2 * σ₁ ^ 2) + -‖z - μ₂‖ ^ 2 / (2 * σ₂ ^ 2) =
        -‖μ₂ - μ₁‖ ^ 2 / (2 * (σ₁ ^ 2 + σ₂ ^ 2)) +
          -‖z - productGaussMean σ₁ σ₂ μ₁ μ₂‖ ^ 2 / (2 * productGaussVar σ₁ σ₂) := by
    let α : ℝ := σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
    let β : ℝ := σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
    have hmean_norm : ‖productGaussMean σ₁ σ₂ μ₁ μ₂‖ ^ 2 =
        α ^ 2 * ‖μ₁‖ ^ 2 + 2 * α * β * ⟪μ₁, μ₂⟫ + β ^ 2 * ‖μ₂‖ ^ 2 := by
      change ‖α • μ₁ + β • μ₂‖ ^ 2 = _
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hmean_inner : ⟪z, productGaussMean σ₁ σ₂ μ₁ μ₂⟫ =
        α * ⟪z, μ₁⟫ + β * ⟪z, μ₂⟫ := by
      change ⟪z, α • μ₁ + β • μ₂⟫ = _
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real μ₂ μ₁,
      norm_sub_sq_real z (productGaussMean σ₁ σ₂ μ₁ μ₂), hmean_norm, hmean_inner,
      real_inner_comm μ₂ μ₁]
    dsimp only [α, β, productGaussVar]
    field_simp [hσ₁.ne', hσ₂.ne', hs_pos.ne']
    ring
  calc ((2 * π) ^ (-(d : ℝ) / 2) * ((σ₁ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) *
          Real.exp (-‖z - μ₁‖ ^ 2 / (2 * σ₁ ^ 2))) *
        ((2 * π) ^ (-(d : ℝ) / 2) * ((σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) *
          Real.exp (-‖z - μ₂‖ ^ 2 / (2 * σ₂ ^ 2)))
      = ((2 * π) ^ (-(d : ℝ) / 2) * (2 * π) ^ (-(d : ℝ) / 2)) *
          (((σ₁ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) * ((σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-‖z - μ₁‖ ^ 2 / (2 * σ₁ ^ 2)) *
            Real.exp (-‖z - μ₂‖ ^ 2 / (2 * σ₂ ^ 2))) := by ring
    _ = ((2 * π) ^ (-(d : ℝ) / 2) * (2 * π) ^ (-(d : ℝ) / 2)) *
          (((σ₁ ^ 2 + σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) *
            ((productGaussVar σ₁ σ₂) ^ d) ^ (-(1 : ℝ) / 2)) *
          Real.exp (-‖μ₂ - μ₁‖ ^ 2 / (2 * (σ₁ ^ 2 + σ₂ ^ 2)) +
            -‖z - productGaussMean σ₁ σ₂ μ₁ μ₂‖ ^ 2 / (2 * productGaussVar σ₁ σ₂)) := by
          rw [hdet_prod, ← Real.exp_add, hquad]
    _ = ((2 * π) ^ (-(d : ℝ) / 2) * ((σ₁ ^ 2 + σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) *
          Real.exp (-‖μ₂ - μ₁‖ ^ 2 / (2 * (σ₁ ^ 2 + σ₂ ^ 2)))) *
        ((2 * π) ^ (-(d : ℝ) / 2) * ((productGaussVar σ₁ σ₂) ^ d) ^ (-(1 : ℝ) / 2) *
          Real.exp (-‖z - productGaussMean σ₁ σ₂ μ₁ μ₂‖ ^ 2 / (2 * productGaussVar σ₁ σ₂))) := by
          rw [Real.exp_add]; ring

/-- Measure-level **Lemma `\ref{lem:product_gauss}`**: normalizing the product density of
$\mathcal{N}(\mu_1, \sigma_1^2\,\mathrm{Id})$ and $\mathcal{N}(\mu_2, \sigma_2^2\,\mathrm{Id})$
produces the multivariate Gaussian probability measure
$\mathcal{N}(\overline{\mu}, \overline{\sigma}^2\,\mathrm{Id})$. -/
theorem bayesPosterior_mul_multivariateGaussian_eq {d : ℕ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (μ₁ μ₂ : Euc(d)) :
    (multivariateGaussianPDF μ₁ ((σ₁ ^ 2 + σ₂ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) μ₂)⁻¹ •
      volume.withDensity (fun z ↦
        multivariateGaussianPDF μ₁ (σ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) z *
          multivariateGaussianPDF μ₂ (σ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) z) =
      multivariateGaussian (productGaussMean σ₁ σ₂ μ₁ μ₂)
        (productGaussVar σ₁ σ₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hs_pos : 0 < σ₁ ^ 2 + σ₂ ^ 2 := by positivity
  have hv_pos : 0 < productGaussVar σ₁ σ₂ := by dsimp only [productGaussVar]; positivity
  have hS_pd : (productGaussVar σ₁ σ₂ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hv_pos
  have hS_sum_pd : ((σ₁ ^ 2 + σ₂ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hs_pos
  set c : ℝ := multivariateGaussianPDFReal μ₁
    ((σ₁ ^ 2 + σ₂ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) μ₂
  have hc_pos : 0 < c := multivariateGaussianPDFReal_pos hS_sum_pd.det_pos μ₁ μ₂
  have hc_ne0 : (ENNReal.ofReal c) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_top : (ENNReal.ofReal c) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprod_eq :
      (fun z ↦
        multivariateGaussianPDF μ₁ (σ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) z *
          multivariateGaussianPDF μ₂ (σ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) z) =
        ENNReal.ofReal c •
          multivariateGaussianPDF (productGaussMean σ₁ σ₂ μ₁ μ₂)
            (productGaussVar σ₁ σ₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext z
    simp only [multivariateGaussianPDF_def, Pi.smul_apply, smul_eq_mul]
    have hnn1 := multivariateGaussianPDFReal_nonneg μ₁
      (σ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) z
    rw [← ENNReal.ofReal_mul hnn1, multivariateGaussianPDFReal_mul_eq hσ₁ hσ₂ μ₁ μ₂ z,
      ENNReal.ofReal_mul hc_pos.le]
  rw [hprod_eq, withDensity_smul (ENNReal.ofReal c) (measurable_multivariateGaussianPDF _ _),
    smul_smul, multivariateGaussianPDF_def]
  change ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) •
      volume.withDensity (multivariateGaussianPDF (productGaussMean σ₁ σ₂ μ₁ μ₂)
        (productGaussVar σ₁ σ₂ • (1 : Matrix (Fin d) (Fin d) ℝ))) = _
  rw [ENNReal.inv_mul_cancel hc_ne0 hc_top, one_smul, ← multivariateGaussian_eq_withDensity hS_pd]

/-- Mean $\overline{\mu}_{m-1}$ in the Appendix A Bayes derivation of Stable Diffusion
(`\eqref{eq:mu_m_appendix}`):
$$\overline{\mu}_{m-1} = \frac{\mathrm{e}^{-\Delta t_m}(1 - \mathrm{e}^{-2t_{m-1}})}
{1 - \mathrm{e}^{-2t_m}}\,X_m + \frac{\mathrm{e}^{-t_{m-1}}(1 - \mathrm{e}^{-2\Delta t_m})}
{1 - \mathrm{e}^{-2t_m}}\,x_0,$$
with $\Delta t_m = t_m - t_{m-1}$. -/
def appendixStableMean {d : ℕ} (t_m t_prev : ℝ) (X_m x₀ : Euc(d)) : Euc(d) :=
  let Δt := t_m - t_prev
  (Real.exp (-Δt) * (1 - Real.exp (-2 * t_prev)) / (1 - Real.exp (-2 * t_m))) • X_m +
    (Real.exp (-t_prev) * (1 - Real.exp (-2 * Δt)) / (1 - Real.exp (-2 * t_m))) • x₀

/-- Variance $\overline{\sigma}_{m-1}^2$ in the Appendix A Bayes derivation of Stable Diffusion
(`\eqref{eq:sigma2_m_appendix}`):
$$\overline{\sigma}_{m-1}^2 = \frac{(1 - \mathrm{e}^{-2\Delta t_m})(1 - \mathrm{e}^{-2t_{m-1}})}
{1 - \mathrm{e}^{-2t_m}},$$
with $\Delta t_m = t_m - t_{m-1}$. -/
def appendixStableVar (t_m t_prev : ℝ) : ℝ :=
  let Δt := t_m - t_prev
  (1 - Real.exp (-2 * Δt)) * (1 - Real.exp (-2 * t_prev)) / (1 - Real.exp (-2 * t_m))

/-- Appendix A mean `\eqref{eq:mu_m_appendix}` equals `\eqref{eq:mu_n}`
with $t_n = t_m$, $t_{n+1} = t_{m-1}$, $\Delta s_n = t_m - t_{m-1}$. -/
theorem appendixStableMean_eq_stableDiffusionMean {d : ℕ} (t_m t_prev : ℝ) (X_m x₀ : Euc(d)) :
    appendixStableMean t_m t_prev X_m x₀ =
      stableDiffusionMean t_m t_prev (t_m - t_prev) X_m x₀ := rfl

/-- Appendix A variance `\eqref{eq:sigma2_m_appendix}` equals `\eqref{eq:sig_n}`
with $t_n = t_m$, $t_{n+1} = t_{m-1}$, $\Delta s_n = t_m - t_{m-1}$. -/
theorem appendixStableVar_eq_stableDiffusionVar (t_m t_prev : ℝ) :
    appendixStableVar t_m t_prev = stableDiffusionVar t_m t_prev (t_m - t_prev) := by
  dsimp only [appendixStableVar, stableDiffusionVar]; ring

private lemma ouTransitionDensity_rev_eq {d : ℕ} {Δt : ℝ} (hΔ : 0 < Δt) (z X_m : Euc(d)) :
    ouTransitionDensity Δt z X_m =
      Real.exp ((d : ℝ) * Δt) *
        multivariateGaussianPDFReal (Real.exp Δt • X_m)
          ((Real.exp (2 * Δt) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) z := by
  have h1 : 0 < Real.exp (2 * Δt) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hv : 0 < ouVariance Δt := ouVariance_pos hΔ
  rw [ouTransitionDensity_eq_multivariateGaussianPDFReal hΔ z X_m,
    multivariateGaussianPDFReal_smul_one hv, multivariateGaussianPDFReal_smul_one h1]
  have hnorm : ‖X_m - Real.exp (-Δt) • z‖ ^ 2 / (2 * ouVariance Δt) =
      ‖z - Real.exp Δt • X_m‖ ^ 2 / (2 * (Real.exp (2 * Δt) - 1)) := by
    have hvec : z - Real.exp Δt • X_m = Real.exp Δt • (Real.exp (-Δt) • z - X_m) := by
      rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos Δt), mul_pow,
      norm_sub_rev (Real.exp (-Δt) • z) X_m, ouVariance_apply]
    have hE2 : Real.exp (2 * Δt) = Real.exp Δt ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hEm2 : Real.exp (-2 * Δt) = (Real.exp Δt ^ 2)⁻¹ := by
      rw [show -2 * Δt = -(Δt + Δt) by ring, Real.exp_neg, Real.exp_add, sq]
    rw [hE2, hEm2]
    have hE_gt : 1 < Real.exp Δt := Real.one_lt_exp_iff.mpr hΔ
    have hE2_ne : Real.exp Δt ^ 2 - 1 ≠ 0 := by nlinarith
    have hvar_ne : 1 - (Real.exp Δt ^ 2)⁻¹ ≠ 0 := by
      have : (Real.exp Δt ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      linarith
    field_simp [(Real.exp_pos Δt).ne', hE2_ne, hvar_ne]
  have hpref : ((ouVariance Δt) ^ d) ^ (-(1 : ℝ) / 2) =
      Real.exp ((d : ℝ) * Δt) * ((Real.exp (2 * Δt) - 1) ^ d) ^ (-(1 : ℝ) / 2) := by
    have hrel : (Real.exp (2 * Δt) - 1) = Real.exp (2 * Δt) * ouVariance Δt := by
      rw [ouVariance_apply, mul_sub, mul_one, ← Real.exp_add,
        show 2 * Δt + -2 * Δt = 0 by ring, Real.exp_zero]
    rw [hrel, mul_pow, Real.mul_rpow (by positivity) (by positivity)]
    have hE : ((Real.exp (2 * Δt) ^ d) ^ (-(1 : ℝ) / 2)) = Real.exp (-((d : ℝ) * Δt)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((d : ℝ) * (-(1 : ℝ) / 2)) = -(d : ℝ) / 2 by ring, ← Real.exp_mul]
      congr 1; ring
    rw [hE, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [show -‖X_m - Real.exp (-Δt) • z‖ ^ 2 / (2 * ouVariance Δt) =
      -(‖X_m - Real.exp (-Δt) • z‖ ^ 2 / (2 * ouVariance Δt)) by rw [neg_div],
    hnorm, ← neg_div, hpref]
  ring

/-- **Appendix A Bayes density ratio (`\eqref{eq:stable_formula}`--
`\eqref{eq:sigma2_m_appendix}`)**: for any $0 < t_{m-1} < t_m$, $\Delta t_m = t_m - t_{m-1}$,
and $x_0, X_m, z \in \mathbb{R}^d$,
$$\frac{p_{\Delta t_m}(z, X_m)\,p_{t_{m-1}}(x_0, z)}{p_{t_m}(x_0, X_m)} =
\mathrm{multivariateGaussianPDFReal}\;\overline{\mu}_{m-1}\;
(\overline{\sigma}_{m-1}^2\,\mathrm{Id})\;z.$$ -/
theorem ouTransitionDensity_bayes_ratio_eq {d : ℕ} {t_prev t_m : ℝ} (ht_prev : 0 < t_prev)
    (ht_lt : t_prev < t_m) (x₀ X_m z : Euc(d)) :
    ouTransitionDensity (t_m - t_prev) z X_m * ouTransitionDensity t_prev x₀ z /
        ouTransitionDensity t_m x₀ X_m =
      multivariateGaussianPDFReal (appendixStableMean t_m t_prev X_m x₀)
        (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) z := by
  let Δt : ℝ := t_m - t_prev
  have hΔ : 0 < Δt := sub_pos.mpr ht_lt
  have ht_m : 0 < t_m := lt_trans ht_prev ht_lt
  have h1_pos : 0 < Real.exp (2 * Δt) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have h2_pos : 0 < ouVariance t_prev := ouVariance_pos ht_prev
  let σ₁ : ℝ := Real.sqrt (Real.exp (2 * Δt) - 1)
  let σ₂ : ℝ := Real.sqrt (ouVariance t_prev)
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr h1_pos
  have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr h2_pos
  have hσ₁_sq : σ₁ ^ 2 = Real.exp (2 * Δt) - 1 := Real.sq_sqrt h1_pos.le
  have hσ₂_sq : σ₂ ^ 2 = ouVariance t_prev := Real.sq_sqrt h2_pos.le
  rw [ouTransitionDensity_rev_eq hΔ z X_m,
    ouTransitionDensity_eq_multivariateGaussianPDFReal ht_prev x₀ z,
    ← hσ₁_sq, ← hσ₂_sq, mul_assoc,
    multivariateGaussianPDFReal_mul_eq hσ₁ hσ₂ (Real.exp Δt • X_m) (Real.exp (-t_prev) • x₀) z]
  have hden : Real.exp (2 * Δt) - 1 + (1 - Real.exp (-2 * t_prev)) =
      Real.exp (2 * Δt) * (1 - Real.exp (-2 * t_m)) := by
    have h1 : Real.exp (2 * Δt) * Real.exp (-2 * t_m) = Real.exp (-2 * t_prev) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Δt]; ring
    linarith
  have hexp_sub : Real.exp (2 * Δt) - 1 = Real.exp (2 * Δt) * (1 - Real.exp (-2 * Δt)) := by
    rw [show -2 * Δt = -(2 * Δt) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos (2 * Δt)).ne']
  have hmean_eq :
      productGaussMean σ₁ σ₂ (Real.exp Δt • X_m) (Real.exp (-t_prev) • x₀) =
        appendixStableMean t_m t_prev X_m x₀ := by
    dsimp only [productGaussMean, appendixStableMean]
    rw [hσ₁_sq, hσ₂_sq, ouVariance_apply, smul_smul, smul_smul]
    have hE_ne : Real.exp (-2 * t_m) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
    have hc1 : (1 - Real.exp (-2 * t_prev)) /
        (Real.exp (2 * Δt) - 1 + (1 - Real.exp (-2 * t_prev))) * Real.exp Δt =
        Real.exp (-Δt) * (1 - Real.exp (-2 * t_prev)) / (1 - Real.exp (-2 * t_m)) := by
      rw [hden, show Real.exp (2 * Δt) = Real.exp Δt * Real.exp Δt by
          rw [← Real.exp_add, two_mul],
        show Real.exp (-Δt) = (Real.exp Δt)⁻¹ by rw [Real.exp_neg]]
      field_simp [(Real.exp_pos Δt).ne', sub_ne_zero.mpr hE_ne.symm]
    have hc2 : (Real.exp (2 * Δt) - 1) /
        (Real.exp (2 * Δt) - 1 + (1 - Real.exp (-2 * t_prev))) * Real.exp (-t_prev) =
        Real.exp (-t_prev) * (1 - Real.exp (-2 * Δt)) / (1 - Real.exp (-2 * t_m)) := by
      rw [hden, hexp_sub]
      field_simp [(Real.exp_pos (2 * Δt)).ne', sub_ne_zero.mpr hE_ne.symm]
    rw [hc1, hc2]
  have hvar_eq : productGaussVar σ₁ σ₂ = appendixStableVar t_m t_prev := by
    dsimp only [productGaussVar, appendixStableVar]
    rw [hσ₁_sq, hσ₂_sq, ouVariance_apply, hden, hexp_sub]
    have hE_ne : Real.exp (-2 * t_m) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
    dsimp only [Δt]
    field_simp [(Real.exp_pos (2 * (t_m - t_prev))).ne', sub_ne_zero.mpr hE_ne.symm]
  have hnorm_eq :
      Real.exp ((d : ℝ) * Δt) *
          multivariateGaussianPDFReal (Real.exp Δt • X_m)
            ((σ₁ ^ 2 + σ₂ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (Real.exp (-t_prev) • x₀) =
        ouTransitionDensity t_m x₀ X_m := by
    have hs_pos : 0 < σ₁ ^ 2 + σ₂ ^ 2 := by positivity
    rw [multivariateGaussianPDFReal_smul_one hs_pos,
      ouTransitionDensity_eq_multivariateGaussianPDFReal ht_m x₀ X_m,
      multivariateGaussianPDFReal_smul_one (ouVariance_pos ht_m)]
    have hsum_eq : σ₁ ^ 2 + σ₂ ^ 2 = Real.exp (2 * Δt) * ouVariance t_m := by
      rw [hσ₁_sq, hσ₂_sq, ouVariance_apply, ouVariance_apply]
      have h1 : Real.exp (2 * Δt) * Real.exp (-2 * t_m) = Real.exp (-2 * t_prev) := by
        rw [← Real.exp_add]; congr 1; dsimp only [Δt]; ring
      linarith
    have hvec : Real.exp (-t_prev) • x₀ - Real.exp Δt • X_m =
        -(Real.exp Δt • (X_m - Real.exp (-t_m) • x₀)) := by
      rw [smul_sub, smul_smul, ← Real.exp_add, show Δt + -t_m = -t_prev by dsimp only [Δt]; ring]
      abel
    have hquad : ‖Real.exp (-t_prev) • x₀ - Real.exp Δt • X_m‖ ^ 2 / (2 * (σ₁ ^ 2 + σ₂ ^ 2)) =
        ‖X_m - Real.exp (-t_m) • x₀‖ ^ 2 / (2 * ouVariance t_m) := by
      rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos Δt), mul_pow,
        hsum_eq, show Real.exp Δt ^ 2 = Real.exp (2 * Δt) by
          rw [two_mul, Real.exp_add, sq]]
      field_simp [(Real.exp_pos (2 * Δt)).ne', (ouVariance_pos ht_m).ne']
    have hpref : Real.exp ((d : ℝ) * Δt) * ((σ₁ ^ 2 + σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) =
        ((ouVariance t_m) ^ d) ^ (-(1 : ℝ) / 2) := by
      rw [hsum_eq, mul_pow, Real.mul_rpow (by positivity) (pow_nonneg (ouVariance_pos ht_m).le d)]
      have hE : ((Real.exp (2 * Δt) ^ d) ^ (-(1 : ℝ) / 2)) = Real.exp (-((d : ℝ) * Δt)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((d : ℝ) * (-(1 : ℝ) / 2)) = -(d : ℝ) / 2 by ring, ← Real.exp_mul]
        congr 1; ring
      rw [hE, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [show -‖Real.exp (-t_prev) • x₀ - Real.exp Δt • X_m‖ ^ 2 / (2 * (σ₁ ^ 2 + σ₂ ^ 2)) =
        -(‖Real.exp (-t_prev) • x₀ - Real.exp Δt • X_m‖ ^ 2 / (2 * (σ₁ ^ 2 + σ₂ ^ 2))) by
          rw [neg_div],
      hquad, ← neg_div]
    calc Real.exp ((d : ℝ) * Δt) *
          ((2 * π) ^ (-(d : ℝ) / 2) * ((σ₁ ^ 2 + σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) *
            Real.exp (-‖X_m - Real.exp (-t_m) • x₀‖ ^ 2 / (2 * ouVariance t_m)))
        = (2 * π) ^ (-(d : ℝ) / 2) *
            (Real.exp ((d : ℝ) * Δt) * ((σ₁ ^ 2 + σ₂ ^ 2) ^ d) ^ (-(1 : ℝ) / 2)) *
            Real.exp (-‖X_m - Real.exp (-t_m) • x₀‖ ^ 2 / (2 * ouVariance t_m)) := by ring
      _ = (2 * π) ^ (-(d : ℝ) / 2) * ((ouVariance t_m) ^ d) ^ (-(1 : ℝ) / 2) *
            Real.exp (-‖X_m - Real.exp (-t_m) • x₀‖ ^ 2 / (2 * ouVariance t_m)) := by
          rw [hpref]
  rw [hmean_eq, hvar_eq, ← mul_assoc, hnorm_eq,
    mul_div_cancel_left₀ _ (ouTransitionDensity_pos ht_m x₀ X_m).ne']

/-- **Regular conditional distribution of $X_{m-1}$ given $(X_m, X_0 = x_0)$
(`\eqref{eq:stable_formula}`)**: on the two-step Ornstein--Uhlenbeck Markov chain
$$\Pi = (\mathrm{ouTransitionKernel}\;t_{m-1}\;x_0) \otimes_m
(\mathrm{ouTransitionKernel}\;\Delta t_m)$$
with $0 < t_{m-1} < t_m$, $\Delta t_m = t_m - t_{m-1}$, the joint probability of $X_{m-1} \in A$
and $X_m \in B$ integrates the conditional Gaussian law
$\mathcal{N}(\overline{\mu}_{m-1}(y), \overline{\sigma}_{m-1}^2\,\mathrm{Id})(A)$ against the
marginal law $\Pi.\mathrm{snd} = \mathrm{ouTransitionKernel}\;t_m\;x_0$ over $y \in B$. -/
theorem ouMarkovTwoStep_condLaw_eq {d : ℕ} {t_prev t_m : ℝ} (ht_prev : 0 < t_prev)
    (ht_lt : t_prev < t_m) (x₀ : Euc(d)) {A B : Set (Euc(d))} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ((ouTransitionKernel t_prev x₀) ⊗ₘ (ouTransitionKernel (t_m - t_prev))) (A ×ˢ B) =
      ∫⁻ y in B,
        multivariateGaussian (appendixStableMean t_m t_prev y x₀)
          (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) A
        ∂((ouTransitionKernel t_prev x₀) ⊗ₘ (ouTransitionKernel (t_m - t_prev))).snd := by
  let Δt : ℝ := t_m - t_prev
  have hΔ : 0 < Δt := sub_pos.mpr ht_lt
  have ht_m : 0 < t_m := lt_trans ht_prev ht_lt
  have hsnd :
      ((ouTransitionKernel t_prev x₀) ⊗ₘ (ouTransitionKernel Δt)).snd =
        ouTransitionKernel t_m x₀ := by
    rw [Measure.snd_compProd,
      ← Kernel.comp_apply (ouTransitionKernel Δt) (ouTransitionKernel t_prev),
      ouTransitionKernel_comp ht_prev.le hΔ.le, show t_prev + Δt = t_m by dsimp only [Δt]; ring]
  rw [hsnd]
  have hker_prev : ouTransitionKernel t_prev x₀ =
      volume.withDensity fun z ↦ ENNReal.ofReal (ouTransitionDensity t_prev x₀ z) := by
    rw [ouTransitionKernel_of_nonneg ht_prev.le,
      ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht_prev x₀]
  have hker_Δ : ∀ z : Euc(d), ouTransitionKernel Δt z =
      volume.withDensity fun y ↦ ENNReal.ofReal (ouTransitionDensity Δt z y) := fun z ↦ by
    rw [ouTransitionKernel_of_nonneg hΔ.le,
      ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity hΔ z]
  have hker_m : ouTransitionKernel t_m x₀ =
      volume.withDensity fun y ↦ ENNReal.ofReal (ouTransitionDensity t_m x₀ y) := by
    rw [ouTransitionKernel_of_nonneg ht_m.le,
      ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht_m x₀]
  have hL :
      ((ouTransitionKernel t_prev x₀) ⊗ₘ (ouTransitionKernel Δt)) (A ×ˢ B) =
        ∫⁻ z in A, (∫⁻ y in B,
          ENNReal.ofReal (ouTransitionDensity Δt z y * ouTransitionDensity t_prev x₀ z) ∂volume)
          ∂volume := by
    rw [Measure.compProd_apply (hA.prod hB)]
    have hsec : (fun z ↦ (ouTransitionKernel Δt z) (Prod.mk z ⁻¹' (A ×ˢ B))) =
        Set.indicator A fun z ↦ (ouTransitionKernel Δt z) B := by
      ext z
      by_cases hz : z ∈ A <;> simp [hz]
    rw [hsec, lintegral_indicator hA, hker_prev,
      setLIntegral_withDensity_eq_setLIntegral_mul volume
        (continuous_ouTransitionDensity_right ht_prev x₀).measurable.ennreal_ofReal
        ((ouTransitionKernel Δt).measurable_coe hB) hA]
    refine setLIntegral_congr_fun hA fun z _ ↦ ?_
    simp only [Pi.mul_apply, hker_Δ, withDensity_apply _ hB]
    rw [mul_comm, ← lintegral_mul_const _
      (continuous_ouTransitionDensity_right hΔ z).measurable.ennreal_ofReal]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [← ENNReal.ofReal_mul (ouTransitionDensity_pos hΔ z y).le]
  have hvar_pos : 0 < appendixStableVar t_m t_prev := by
    dsimp only [appendixStableVar]
    have h1 : Real.exp (-2 * Δt) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : Real.exp (-2 * t_prev) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h3 : Real.exp (-2 * t_m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (sub_pos.mpr h3)
  have hS_pd : (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hvar_pos
  have hmean_cont : Continuous (fun y : Euc(d) ↦ appendixStableMean t_m t_prev y x₀) := by
    unfold appendixStableMean; fun_prop
  have hg_meas : Measurable (fun y : Euc(d) ↦
      multivariateGaussian (appendixStableMean t_m t_prev y x₀)
        (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) A) := by
    have heq : (fun y : Euc(d) ↦
        multivariateGaussian (appendixStableMean t_m t_prev y x₀)
          (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) A) =
        fun y ↦ ∫⁻ z in A,
          ENNReal.ofReal (multivariateGaussianPDFReal (appendixStableMean t_m t_prev y x₀)
            (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) z) ∂volume := by
      ext y
      rw [multivariateGaussian_eq_withDensity hS_pd, withDensity_apply _ hA]
      simp only [multivariateGaussianPDF_def]
    rw [heq]
    have hjoint_cont : Continuous (fun p : Euc(d) × Euc(d) ↦
        multivariateGaussianPDFReal (appendixStableMean t_m t_prev p.1 x₀)
          (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2) := by
      have hfun : (fun p : Euc(d) × Euc(d) ↦
          multivariateGaussianPDFReal (appendixStableMean t_m t_prev p.1 x₀)
            (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2) =
          fun p ↦ (2 * π) ^ (-(d : ℝ) / 2) *
            ((appendixStableVar t_m t_prev ^ d) ^ (-(1 : ℝ) / 2)) *
            Real.exp (-‖p.2 - appendixStableMean t_m t_prev p.1 x₀‖ ^ 2 /
              (2 * appendixStableVar t_m t_prev)) := by
        ext p; exact multivariateGaussianPDFReal_smul_one hvar_pos _ _
      rw [hfun]
      exact Continuous.mul continuous_const (Real.continuous_exp.comp
        (((continuous_snd.sub (hmean_cont.comp continuous_fst)).norm.pow 2).neg.div_const _))
    exact (hjoint_cont.measurable.ennreal_ofReal).lintegral_prod_right'
  have hR :
      (∫⁻ y in B,
          multivariateGaussian (appendixStableMean t_m t_prev y x₀)
            (appendixStableVar t_m t_prev • (1 : Matrix (Fin d) (Fin d) ℝ)) A
          ∂(ouTransitionKernel t_m x₀)) =
        ∫⁻ y in B, (∫⁻ z in A,
          ENNReal.ofReal (ouTransitionDensity Δt z y * ouTransitionDensity t_prev x₀ z) ∂volume)
          ∂volume := by
    rw [hker_m, setLIntegral_withDensity_eq_setLIntegral_mul volume
      (continuous_ouTransitionDensity_right ht_m x₀).measurable.ennreal_ofReal hg_meas hB]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    simp only [Pi.mul_apply]
    rw [multivariateGaussian_eq_withDensity hS_pd, withDensity_apply _ hA, mul_comm,
      ← lintegral_mul_const _ (measurable_multivariateGaussianPDF _ _)]
    refine setLIntegral_congr_fun hA fun z _ ↦ ?_
    rw [multivariateGaussianPDF_def]
    dsimp only
    rw [mul_comm, ← ENNReal.ofReal_mul (ouTransitionDensity_pos ht_m x₀ y).le,
      ← ouTransitionDensity_bayes_ratio_eq ht_prev ht_lt x₀ y z,
      mul_div_cancel₀ _ (ouTransitionDensity_pos ht_m x₀ y).ne']
  rw [hL, hR]
  have hpair_meas : Measurable (Function.uncurry fun z y : Euc(d) ↦
      ENNReal.ofReal (ouTransitionDensity Δt z y * ouTransitionDensity t_prev x₀ z)) :=
    ((continuous_ouTransitionDensity_pair hΔ).mul
      ((continuous_ouTransitionDensity_right ht_prev x₀).comp
        continuous_fst)).measurable.ennreal_ofReal
  exact lintegral_lintegral_swap (μ := volume.restrict A) (ν := volume.restrict B)
    hpair_meas.aemeasurable

end AppendixA

end Papers.arxiv_2501_17054

end
