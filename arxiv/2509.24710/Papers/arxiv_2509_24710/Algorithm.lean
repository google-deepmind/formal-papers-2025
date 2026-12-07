module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2509_24710.Inference

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# MAD Finite-Difference Inference Algorithm

This module formalizes the finite-difference inference algorithm (`alg:main`) from Section 4
(`sec:implementation`) of `arXiv:2509.24710v3`, together with measurability and non-degeneracy
guarantees for the resulting pushforward probability law:

- The forward finite-difference approximation `finiteDiffScoreDeriv` to
  $\frac{\mathrm{d}}{\mathrm{d}\sigma} S_\theta(t_i, x_i)$ and its $\delta \to 0$ limit
  `tendsto_finiteDiffScoreDeriv`,
- The single-step update `madAlgorithmStep`, its $\delta \to 0$ convergence to
  `modifiedInferenceStep` (`tendsto_madAlgorithmStep_modifiedInferenceStep`) and to
  `standardDiracUpdate` on `diracScoreModel` (`tendsto_madAlgorithmStep_diracScoreModel`),
- The $N$-step deterministic loop `madInferenceLoop` and output law `madInferenceLaw`
  (`alg:main`),
- Measurability of `finiteDiffScoreDeriv`, `madAlgorithmStep`, and `madInferenceLoop`,
  probability-measure verification `isProbabilityMeasure_madInferenceLaw` and
  `isProbabilityMeasure_madInferenceLaw_diracScoreModel`, and the concrete non-degenerate witness
  `exists_madAlgorithmStep_witness`.

## Main declarations

- `Papers.«arxiv-2509.24710».finiteDiffScoreDeriv`
- `Papers.«arxiv-2509.24710».tendsto_finiteDiffScoreDeriv`
- `Papers.«arxiv-2509.24710».madAlgorithmStep`
- `Papers.«arxiv-2509.24710».tendsto_madAlgorithmStep_modifiedInferenceStep`
- `Papers.«arxiv-2509.24710».tendsto_madAlgorithmStep_diracScoreModel`
- `Papers.«arxiv-2509.24710».madInferenceLoop`
- `Papers.«arxiv-2509.24710».madInferenceLaw`
- `Papers.«arxiv-2509.24710».measurable_finiteDiffScoreDeriv`
- `Papers.«arxiv-2509.24710».measurable_madAlgorithmStep`
- `Papers.«arxiv-2509.24710».measurable_madInferenceLoop`
- `Papers.«arxiv-2509.24710».isProbabilityMeasure_madInferenceLaw`
- `Papers.«arxiv-2509.24710».isProbabilityMeasure_madInferenceLaw_diracScoreModel`
- `Papers.«arxiv-2509.24710».exists_madAlgorithmStep_witness`

## Source correspondence

- `sec:implementation`, `alg:main`: `finiteDiffScoreDeriv`, `tendsto_finiteDiffScoreDeriv`,
  `madAlgorithmStep`, `tendsto_madAlgorithmStep_modifiedInferenceStep`,
  `tendsto_madAlgorithmStep_diracScoreModel`, `madInferenceLoop`, `madInferenceLaw`,
  `madInferenceLaw_def`, `madInferenceLaw_zero`, `measurable_finiteDiffScoreDeriv`,
  `measurable_madAlgorithmStep`, `measurable_madInferenceLoop`,
  `isProbabilityMeasure_madInferenceLaw`, `isProbabilityMeasure_madInferenceLaw_diracScoreModel`,
  `exists_madAlgorithmStep_witness`.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory

@[expose] public section

/-! ### Finite-Difference Score Derivative and MAD Inference Algorithm -/

/-- Forward finite-difference approximation to the $\sigma$-derivative
$\frac{\mathrm{d}}{\mathrm{d}\sigma} S_\theta(t_i, x_i)$ with relative step size $\delta$:
$$s'_i = \frac{S_\theta((1 + \delta) t_i, x_i) - S_\theta(t_i, x_i)}{\delta t_i}.$$ -/
noncomputable def finiteDiffScoreDeriv {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ t_curr : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (δ * t_curr)⁻¹ • (Sθ ((1 + δ) * t_curr) x - Sθ t_curr x)

theorem finiteDiffScoreDeriv_def {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ t_curr : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    finiteDiffScoreDeriv Sθ δ t_curr x =
      (δ * t_curr)⁻¹ • (Sθ ((1 + δ) * t_curr) x - Sθ t_curr x) :=
  rfl

@[simp]
theorem finiteDiffScoreDeriv_zero_delta {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t_curr : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    finiteDiffScoreDeriv Sθ 0 t_curr x = 0 := by
  simp [finiteDiffScoreDeriv]

/-- As $\delta \to 0$ ($\delta \ne 0$), the finite-difference approximation
`finiteDiffScoreDeriv Sθ δ t_curr x` converges to the exact derivative
$\frac{\mathrm{d}}{\mathrm{d}s}\big|_{s = t_{\mathrm{curr}}} S_\theta(s, x)$ whenever
$t_{\mathrm{curr}} \ne 0$ and $s \mapsto S_\theta(s, x)$ is differentiable at
$t_{\mathrm{curr}}$. -/
theorem tendsto_finiteDiffScoreDeriv {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t_curr : ℝ} (ht : t_curr ≠ 0) (x : EuclideanSpace ℝ (Fin d))
    (hS : DifferentiableAt ℝ (fun s ↦ Sθ s x) t_curr) :
    Filter.Tendsto (fun δ ↦ finiteDiffScoreDeriv Sθ δ t_curr x)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (fun s ↦ Sθ s x) t_curr)) := by
  have hslope : Filter.Tendsto
      (fun h : ℝ ↦ h⁻¹ • (Sθ (t_curr + h) x - Sθ t_curr x))
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (fun s ↦ Sθ s x) t_curr)) := by
    have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hS.hasDerivAt
    simpa only [slope_def_field] using h0
  have hmul : Filter.Tendsto (fun δ : ℝ ↦ δ * t_curr)
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun δ : ℝ ↦ δ * t_curr) (nhds 0) (nhds (0 * t_curr)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
      exact mul_ne_zero hδ ht
  have hcomp := hslope.comp hmul
  refine hcomp.congr (fun δ ↦ ?_)
  dsimp [Function.comp, finiteDiffScoreDeriv]
  have harg : t_curr + δ * t_curr = (1 + δ) * t_curr := by ring
  rw [harg]

/-- One iteration of the Manifold Attracted Diffusion (MAD) inference algorithm:
given parameters $a, b, p, \delta$ and time step $t_i \to t_{i+1}$, solves
$a \gamma_i^{2/p} + b \gamma_i = t_i^2$, evaluates $s_i = S_\theta(t_i, x_i)$ and the finite
difference $s'_i$, computes $m_i = (1 + \gamma_i - b \gamma_i / t_i^2)^{-1}$, and updates
$$x_{i+1} = x_i - m_i (t_{i+1} - t_i) t_i
  \left((1 + \gamma_i) s_i + \frac{b \gamma_i}{2 t_i} s'_i\right).$$ -/
noncomputable def madAlgorithmStep {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let γ_i := solveScheduleGamma a b p t_curr
  let s_i := Sθ t_curr x
  let s'_i := finiteDiffScoreDeriv Sθ δ t_curr x
  let m_i := correctionFactor b γ_i t_curr
  x - (m_i * (t_next - t_curr) * t_curr) •
    ((1 + γ_i) • s_i + (b * γ_i / (2 * t_curr)) • s'_i)

theorem madAlgorithmStep_def {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    madAlgorithmStep Sθ a b p δ t_curr t_next x =
      let γ_i := solveScheduleGamma a b p t_curr
      let s_i := Sθ t_curr x
      let s'_i := finiteDiffScoreDeriv Sθ δ t_curr x
      let m_i := correctionFactor b γ_i t_curr
      x - (m_i * (t_next - t_curr) * t_curr) •
        ((1 + γ_i) • s_i + (b * γ_i / (2 * t_curr)) • s'_i) :=
  rfl

@[simp]
theorem madAlgorithmStep_same {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    madAlgorithmStep Sθ a b p δ t t x = x := by
  simp [madAlgorithmStep]

/-- As the finite-difference step size $\delta \to 0$ ($\delta \ne 0$), the algorithmic update
`madAlgorithmStep Sθ a b p δ t_curr t_next x` converges to the exact derivative update
`modifiedInferenceStep` whenever $t_{\mathrm{curr}} \ne 0$ and $s \mapsto S_\theta(s, x)$ is
differentiable at $t_{\mathrm{curr}}$. -/
theorem tendsto_madAlgorithmStep_modifiedInferenceStep {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p : ℝ) {t_curr : ℝ} (ht : t_curr ≠ 0) (t_next : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hS : DifferentiableAt ℝ (fun s ↦ Sθ s x) t_curr) :
    Filter.Tendsto (fun δ ↦ madAlgorithmStep Sθ a b p δ t_curr t_next x)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (modifiedInferenceStep Sθ b
        (correctionFactor b (solveScheduleGamma a b p t_curr) t_curr)
        (solveScheduleGamma a b p t_curr) t_curr t_next x)) := by
  have hfd := tendsto_finiteDiffScoreDeriv Sθ ht x hS
  set γ_i := solveScheduleGamma a b p t_curr
  set m_i := correctionFactor b γ_i t_curr
  dsimp only [madAlgorithmStep]
  rw [modifiedInferenceStep_def]
  exact tendsto_const_nhds.sub
    ((tendsto_const_nhds.add (hfd.const_smul (b * γ_i / (2 * t_curr)))).const_smul
      (m_i * (t_next - t_curr) * t_curr))

/-- On the Dirac score model `diracScoreModel μ` with $a, b, p, t_{\mathrm{curr}} > 0$, as
$\delta \to 0$ ($\delta \ne 0$), `madAlgorithmStep` converges to `standardDiracUpdate μ`. -/
theorem tendsto_madAlgorithmStep_diracScoreModel {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {a b p t_curr : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t_curr)
    (t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun δ ↦ madAlgorithmStep (diracScoreModel μ) a b p δ t_curr t_next x)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (standardDiracUpdate μ t_curr t_next x)) := by
  have hlim := tendsto_madAlgorithmStep_modifiedInferenceStep (diracScoreModel μ) a b p ht.ne'
    t_next x (differentiableAt_diracScoreModel_sigma μ ht.ne' x)
  rwa [modifiedInferenceStep_diracScoreModel_of_schedulePoly μ ha
    (solveScheduleGamma_pos ha hb hp ht) ht
    (schedulePoly_solveScheduleGamma ha hb hp ht) t_next x] at hlim

/-- Multi-step inference trajectory generated by iterating `madAlgorithmStep` over a time grid
$(t_i)_{i \in \mathbb{N}}$ starting from $x_0 \in \mathbb{R}^d$. -/
noncomputable def madInferenceLoop {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ : ℝ) (t : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, x₀ => x₀
  | n + 1, x₀ =>
      madAlgorithmStep Sθ a b p δ (t n) (t (n + 1))
        (madInferenceLoop Sθ a b p δ t n x₀)

@[simp]
theorem madInferenceLoop_zero {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ : ℝ) (t : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    madInferenceLoop Sθ a b p δ t 0 x₀ = x₀ :=
  rfl

@[simp]
theorem madInferenceLoop_succ {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ : ℝ) (t : ℕ → ℝ) (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    madInferenceLoop Sθ a b p δ t (n + 1) x₀ =
      madAlgorithmStep Sθ a b p δ (t n) (t (n + 1))
        (madInferenceLoop Sθ a b p δ t n x₀) :=
  rfl

/-- Probabilistic output law of the MAD inference algorithm (`alg:main`): sample
$x_0 \sim \mathcal{N}(0, t_0^2 I_d)$ and push forward along the $N$-step deterministic loop
`madInferenceLoop`. -/
noncomputable def madInferenceLaw {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ : ℝ) (t : ℕ → ℝ) (N : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    ((t 0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
    (madInferenceLoop Sθ a b p δ t N)

theorem madInferenceLaw_def {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    madInferenceLaw Sθ a b p δ t N =
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((t 0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (madInferenceLoop Sθ a b p δ t N) :=
  rfl

@[simp]
theorem madInferenceLaw_zero {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b p δ : ℝ) (t : ℕ → ℝ) :
    madInferenceLaw Sθ a b p δ t 0 =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((t 0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hid : madInferenceLoop Sθ a b p δ t 0 = id := by
    ext x i
    rfl
  rw [madInferenceLaw_def, hid, Measure.map_id]

/-! ### Measurability and Non-Degeneracy of the Output Law -/

/-- If $S_\theta(t_{\mathrm{curr}}, \cdot)$ and $S_\theta((1 + \delta) t_{\mathrm{curr}}, \cdot)$
are measurable, then `finiteDiffScoreDeriv Sθ δ t_curr` is measurable. -/
theorem measurable_finiteDiffScoreDeriv {d : ℕ}
    {Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (δ t_curr : ℝ) (hS₁ : Measurable (Sθ t_curr))
    (hS₂ : Measurable (Sθ ((1 + δ) * t_curr))) :
    Measurable (finiteDiffScoreDeriv Sθ δ t_curr) :=
  (hS₂.sub hS₁).const_smul (δ * t_curr)⁻¹

/-- If $S_\theta(t_{\mathrm{curr}}, \cdot)$ and $S_\theta((1 + \delta) t_{\mathrm{curr}}, \cdot)$
are measurable, then the single-step update `madAlgorithmStep Sθ a b p δ t_curr t_next` is
measurable. -/
theorem measurable_madAlgorithmStep {d : ℕ}
    {Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (a b p δ t_curr t_next : ℝ) (hS₁ : Measurable (Sθ t_curr))
    (hS₂ : Measurable (Sθ ((1 + δ) * t_curr))) :
    Measurable (madAlgorithmStep Sθ a b p δ t_curr t_next) := by
  have hfd := measurable_finiteDiffScoreDeriv δ t_curr hS₁ hS₂
  let γ_i := solveScheduleGamma a b p t_curr
  let m_i := correctionFactor b γ_i t_curr
  have h1 : Measurable fun x ↦ (1 + γ_i) • Sθ t_curr x :=
    hS₁.const_smul (1 + γ_i)
  have h2 : Measurable fun x ↦ (b * γ_i / (2 * t_curr)) • finiteDiffScoreDeriv Sθ δ t_curr x :=
    hfd.const_smul (b * γ_i / (2 * t_curr))
  have h3 : Measurable fun x ↦
      (m_i * (t_next - t_curr) * t_curr) •
        ((1 + γ_i) • Sθ t_curr x +
          (b * γ_i / (2 * t_curr)) • finiteDiffScoreDeriv Sθ δ t_curr x) :=
    (h1.add h2).const_smul (m_i * (t_next - t_curr) * t_curr)
  exact measurable_id.sub h3

/-- If $S_\theta(s, \cdot)$ is measurable for every $s \in \mathbb{R}$, then the $N$-step loop
`madInferenceLoop Sθ a b p δ t N` is measurable. -/
theorem measurable_madInferenceLoop {d : ℕ}
    {Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (a b p δ : ℝ) (t : ℕ → ℝ) (hS : ∀ s, Measurable (Sθ s)) (N : ℕ) :
    Measurable (madInferenceLoop Sθ a b p δ t N) := by
  induction N with
  | zero => exact measurable_id
  | succ n ih =>
    exact (measurable_madAlgorithmStep a b p δ (t n) (t (n + 1))
      (hS (t n)) (hS ((1 + δ) * t n))).comp ih

/-- If $S_\theta(s, \cdot)$ is measurable for every $s \in \mathbb{R}$, then the pushforward output
measure `madInferenceLaw Sθ a b p δ t N` (`alg:main`) is a probability measure (and does not
collapse to `0` from non-measurability). -/
theorem isProbabilityMeasure_madInferenceLaw {d : ℕ}
    {Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (a b p δ : ℝ) (t : ℕ → ℝ) (hS : ∀ s, Measurable (Sθ s)) (N : ℕ) :
    IsProbabilityMeasure (madInferenceLaw Sθ a b p δ t N) := by
  rw [madInferenceLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_madInferenceLoop a b p δ t hS N).aemeasurable).mpr inferInstance

/-- For the Dirac score model `diracScoreModel μ`, `madInferenceLaw (diracScoreModel μ) a b p δ t N`
is a probability measure for every $N \in \mathbb{N}$. -/
theorem isProbabilityMeasure_madInferenceLaw_diracScoreModel {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (a b p δ : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    IsProbabilityMeasure (madInferenceLaw (diracScoreModel μ) a b p δ t N) := by
  refine isProbabilityMeasure_madInferenceLaw a b p δ t (fun s ↦ ?_) N
  have hcont : Continuous (diracScoreModel μ s) := by
    change Continuous fun x ↦ -((s ^ 2)⁻¹ • (x - μ))
    exact ((continuous_id.sub continuous_const).const_smul (s ^ 2)⁻¹).neg
  exact hcont.measurable

/-- Concrete non-degenerate witness in dimension $d = 1$ with $a = b = 1$, $p = 3$,
$t_{\mathrm{curr}} = 2$, $t_{\mathrm{next}} = 1$, $\mu = 0$, and $x \ne 0$: the one-step output law
`madInferenceLaw (diracScoreModel 0) 1 1 3 0.01 (fun k ↦ (2 : ℝ)⁻¹ ^ k) 1` is a probability
measure, and `madAlgorithmStep` converges as $\delta \to 0$ ($\delta \ne 0$) to
$(1 / 2) \cdot x$. -/
theorem exists_madAlgorithmStep_witness :
    ∃ x : EuclideanSpace ℝ (Fin 1),
      x ≠ 0 ∧
      IsProbabilityMeasure
        (madInferenceLaw (diracScoreModel (0 : EuclideanSpace ℝ (Fin 1)))
          1 1 3 (0.01 : ℝ) (fun k ↦ (2 : ℝ)⁻¹ ^ k) 1) ∧
      Filter.Tendsto
        (fun δ ↦ madAlgorithmStep (diracScoreModel (0 : EuclideanSpace ℝ (Fin 1)))
          1 1 3 δ 2 1 x)
        (nhdsWithin 0 {0}ᶜ) (nhds ((1 / 2 : ℝ) • x)) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hx : x ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z ↦ z 0) h0
    simp [x] at hcoord
  refine ⟨x, hx,
    isProbabilityMeasure_madInferenceLaw_diracScoreModel 0 1 1 3 0.01 (fun k ↦ (2 : ℝ)⁻¹ ^ k) 1,
    ?_⟩
  have hlim := tendsto_madAlgorithmStep_diracScoreModel (0 : EuclideanSpace ℝ (Fin 1))
    one_pos one_pos (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2) 1 x
  have hstd : standardDiracUpdate (0 : EuclideanSpace ℝ (Fin 1)) 2 1 x = (1 / 2 : ℝ) • x := by
    rw [standardDiracUpdate_def, sub_zero]
    calc
      x - ((2 - 1 : ℝ) / 2) • x = (1 : ℝ) • x - (1 / 2 : ℝ) • x := by norm_num
      _ = (1 - 1 / 2 : ℝ) • x := (sub_smul _ _ _).symm
      _ = (1 / 2 : ℝ) • x := by norm_num
  rwa [hstd] at hlim

end

end Papers.arxiv_2509_24710
