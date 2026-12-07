module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Stacked Euclidean Laplace Noise, Summable Perturbation Moments, and Adaptive Privacy Composition

This module develops the probabilistic and measure-theoretic privacy infrastructure for the
distributed proximal primal-dual algorithm $\mathrm{DPP}^2$ of Ou, Wang, Liu, and Lu
(`arXiv:2511.02283v1`), built over `PaperLib.InformationTheory.DifferentialPrivacy`:

1. **$\ell_1$-to-$\ell_2$ sensitivity inequality on `EuclideanSpace ℝ (Fin d)`**: coordinatewise
   $\ell_1$ norm `euclidL1Norm` and Cauchy--Schwarz upper bound
   $\|u - v\|_1 \le \sqrt{d}\,\|u - v\|_2$.
2. **Stacked multi-agent Euclidean Laplace distribution**: `stackedLaplaceMeasure` on
   `EuclideanSpace ℝ (Fin N × Fin d)` with node-dependent scales, probability-measure instances,
   translation equivariance, mean $\mu$, exact second moment $\sum_{i=1}^N 2 d b_i^2$, and
   single-node $\ell_2$-sensitivity $(\sqrt{d}\,\Delta / b_{i_0}, 0)$-indistinguishability.
3. **Decaying finite-horizon Laplace noise and summable perturbation moments**: nodewise geometric
   schedules `noiseScale`, step and finite-horizon product laws `stepNoiseMeasure` and
   `horizonNoiseMeasure`, single-step and finite-horizon weighted second-moment bounds
   (`expected_weighted_noise_sum_le` and `expected_discounted_noise_sum_le`), and a concrete
   counterexample `lemma_summable_error_counterexample` to the dimension-free bound.
4. **Adaptive sequential privacy composition and Bayesian posterior privacy**: graph-extension laws
   `adaptiveGraphMeasure` and `shiftExtendMeasure`, pure $(\varepsilon_1 + \varepsilon_2, 0)$
   composition under state-dependent additive shifts, and the uniform-prior Bayesian posterior ratio
   bound `posterior_prob_le_of_isApproxIndistinguishable`.

## Main declarations

- `euclidL1Norm`, `euclidL1Norm_le_sqrt_mul_norm`, `euclidL1Norm_sub_le_sqrt_mul_norm`:
  coordinatewise $\ell_1$ norm on `EuclideanSpace ℝ (Fin d)` and its $\sqrt{d}$ comparison with the
  Euclidean $\ell_2$ norm.
- `stackedLaplaceMeasure`, `isProbabilityMeasure_stackedLaplaceMeasure`,
  `stackedLaplaceMeasure_zero_map_add_left`, `stackedLaplaceMeasure_zero_map_add_right`,
  `integral_id_stackedLaplaceMeasure`, `integral_norm_sq_stackedLaplaceMeasure`,
  `isApproxIndistinguishable_stackedLaplaceMeasure_of_single_node`: multi-agent stacked Laplace law,
  translation equivariance, moments, and single-node sensitivity privacy.
- `noiseScale`, `maxNoiseInit`, `maxNoiseDecay`, `stepNoiseMeasure`, `horizonNoiseMeasure`,
  `integral_weighted_stepNoise_le`, `expected_weighted_noise_sum_le`,
  `expected_discounted_noise_sum_le`, `lemma_summable_error_counterexample`: geometrically decaying
  dual-channel Laplace noise laws, summable and discounted second-moment bounds, and
  dimension-factor witness.
- `adaptiveGraphMeasure`, `shiftExtendMeasure`, `shiftExtendMeasure_eq_adaptiveGraphMeasure`,
  `isApproxIndistinguishable_adaptiveGraphMeasure`, `isApproxIndistinguishable_shiftExtendMeasure`,
  `jointPriorObs`, `posteriorProb`, `posterior_prob_le_of_isApproxIndistinguishable`: adaptive step
  composition and Bayesian posterior differential privacy.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:

- Section II-B, Definition 2 and Appendix ("Proof of Differential Privacy", Eq. (65) at
  `single-column_SupplementaryMaterial.tex:935`): `jointPriorObs`, `posteriorProb`,
  `posteriorProb_div_le_exp_of_isApproxIndistinguishable`,
  `posterior_prob_le_of_isApproxIndistinguishable`.
- Section III-B (`single-column_SupplementaryMaterial.tex:349`): `stackedLaplaceMeasure`,
  `noiseScale`, `stepNoiseMeasure`, `horizonNoiseMeasure`.
- Section IV-A, Lemma 2, Eq. (30) (`single-column_SupplementaryMaterial.tex:460-469`), and
  Appendix B (`single-column_SupplementaryMaterial.tex:794-802`): `maxNoiseInit`, `maxNoiseDecay`,
  `integral_weighted_stepNoise_le`, `expected_weighted_noise_sum_le`,
  `lemma_summable_error_counterexample`.
- Appendix D, Proof of Theorem 2, Eq. (59) (`single-column_SupplementaryMaterial.tex:880-888`):
  `expected_discounted_noise_sum_le`.
- Appendix (`single-column_SupplementaryMaterial.tex:902-953`): `euclidL1Norm_sub_le_sqrt_mul_norm`,
  `isApproxIndistinguishable_stackedLaplaceMeasure_of_single_node`, `shiftExtendMeasure`,
  `isApproxIndistinguishable_shiftExtendMeasure`.

## Formalization Notes

In `arXiv:2511.02283v1`, Lemma 2 (Eq. (30), `single-column_SupplementaryMaterial.tex:460-469`) omits
the ambient dimension factor $d$ in $\mathbb{E}[\|w_i^k\|^2] = 2 d (\theta_{w,i}^k)^2$ when summing
the second moments of $d$-dimensional coordinatewise Laplace perturbations across $N$ agents. For
$d \ge 2$, the unamended bound $(D_1 + D_2) \frac{2 N \bar{u}^2}{1 - \bar{r}^2}$ does not hold
under the stated hypotheses, as witnessed at $N = 2$, $d = 2$, $K = 0$ by
`lemma_summable_error_counterexample` (where the expectation equals $16 > 32 / 3$).
The repaired bound carrying the factor $d$ is established in `expected_weighted_noise_sum_le` (and
its discounted counterpart `expected_discounted_noise_sum_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### Coordinatewise $\ell_1$ norm and $\ell_1$-to-$\ell_2$ sensitivity on Euclidean space -/

section EuclidL1Norm

/-- Coordinatewise $\ell_1$ norm $\sum_{t=1}^d |v_t|$ of a vector $v \in \mathbb{R}^d$ represented
in `EuclideanSpace ℝ (Fin d)`. -/
def euclidL1Norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t : Fin d, |v t|

lemma euclidL1Norm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    euclidL1Norm v = ∑ t : Fin d, |v t| := by rfl

@[simp, grind =]
lemma euclidL1Norm_zero {d : ℕ} : euclidL1Norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [euclidL1Norm_def]

@[simp, grind =]
lemma euclidL1Norm_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    euclidL1Norm (-v) = euclidL1Norm v := by
  simp [euclidL1Norm_def]

/-- The coordinatewise $\ell_1$ norm on `EuclideanSpace ℝ (Fin d)` is nonnegative. -/
lemma euclidL1Norm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ euclidL1Norm v :=
  Finset.sum_nonneg fun t _ ↦ abs_nonneg (v t)

lemma euclidL1Norm_sub_eq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    euclidL1Norm (u - v) = ∑ t : Fin d, |u t - v t| := by
  simp [euclidL1Norm_def]

/-- Cauchy--Schwarz comparison between the coordinatewise $\ell_1$ norm and the Euclidean $\ell_2$
norm on `EuclideanSpace ℝ (Fin d)`: $\sum_{t=1}^d |v_t| \le \sqrt{d}\,\|v\|_2$. -/
theorem euclidL1Norm_le_sqrt_mul_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    euclidL1Norm v ≤ Real.sqrt (d : ℝ) * ‖v‖ := by
  have hcs : (∑ t : Fin d, (1 : ℝ) * |v t|) ^ 2 ≤
      (∑ _t : Fin d, (1 : ℝ) ^ 2) * ∑ t : Fin d, |v t| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun t ↦ |v t|)
  have hsq : (euclidL1Norm v) ^ 2 ≤ (Real.sqrt (d : ℝ) * ‖v‖) ^ 2 := by
    calc
      (euclidL1Norm v) ^ 2 = (∑ t : Fin d, (1 : ℝ) * |v t|) ^ 2 := by
        simp [euclidL1Norm_def]
      _ ≤ (∑ _t : Fin d, (1 : ℝ) ^ 2) * ∑ t : Fin d, |v t| ^ 2 := hcs
      _ = (d : ℝ) * ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [sq_abs]
      _ = (Real.sqrt (d : ℝ) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))

/-- Coordinatewise $\ell_1$ sensitivity bound on `EuclideanSpace ℝ (Fin d)`: for all
$u, v \in \mathbb{R}^d$, $\sum_{t=1}^d |u_t - v_t| \le \sqrt{d}\,\|u - v\|_2$. -/
theorem euclidL1Norm_sub_le_sqrt_mul_norm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ t : Fin d, |u t - v t| ≤ Real.sqrt (d : ℝ) * ‖u - v‖ := by
  rw [← euclidL1Norm_sub_eq]
  exact euclidL1Norm_le_sqrt_mul_norm (u - v)

end EuclidL1Norm

/-! ### Stacked multi-agent Euclidean Laplace distribution -/

section StackedLaplaceMeasure

private def stackBlocksCLM (N d : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)
      map_add' := fun u v ↦ by ext p; rfl
      map_smul' := fun c v ↦ by ext p; rfl }

private lemma stackBlocksCLM_apply {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackBlocksCLM N d v = WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2) := rfl

private lemma measurable_stackBlocks {N d : ℕ} :
    Measurable (fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)) :=
  (stackBlocksCLM N d).continuous.measurable

private lemma norm_sq_stackBlocks {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma laplaceEuclideanMeasure_map_add_left {d : ℕ}
    (y₀ y : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (InformationTheory.laplaceEuclideanMeasure y₀ b).map (fun z ↦ y + z) =
      InformationTheory.laplaceEuclideanMeasure (y + y₀) b := by
  have hm_add : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ y + z) := by fun_prop
  have hm_pi : Measurable (fun w : Fin d → ℝ ↦ w + WithLp.ofLp y) := by fun_prop
  rw [InformationTheory.laplaceEuclideanMeasure_def, InformationTheory.laplaceEuclideanMeasure_def,
    Measure.map_map hm_add (WithLp.measurable_toLp 2 (Fin d → ℝ))]
  have hcomp : ((fun z : EuclideanSpace ℝ (Fin d) ↦ y + z) ∘ WithLp.toLp 2) =
      (WithLp.toLp 2 ∘ fun w : Fin d → ℝ ↦ w + WithLp.ofLp y) := by
    funext w
    ext t
    exact add_comm (y t) (w t)
  have hy : WithLp.ofLp y₀ + WithLp.ofLp y = WithLp.ofLp (y + y₀) := by
    ext t
    exact add_comm (y₀ t) (y t)
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) hm_pi,
    InformationTheory.laplacePiMeasure_map_add_const, hy]

private lemma integrable_norm_sq_sub_laplaceEuclideanMeasure {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ 2)
      (InformationTheory.laplaceEuclideanMeasure y b) := by
  by_cases hd : d = 0
  · subst hd
    have hzero : (fun x : EuclideanSpace ℝ (Fin 0) ↦ ‖x - y‖ ^ 2) = fun _ ↦ 0 := by
      funext x
      rw [Subsingleton.elim x y, sub_self, norm_zero, sq, mul_zero]
    rw [hzero]
    exact integrable_zero _ _ _
  · have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    by_cases hb : 0 < b
    · rw [InformationTheory.laplaceEuclideanMeasure_def]
      refine (integrable_map_measure (by fun_prop)
        (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr ?_
      have hfun : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ 2) ∘ WithLp.toLp 2) =
          fun z : Fin d → ℝ ↦ ∑ t : Fin d, (z t - y t) ^ 2 := by
        funext z
        change ‖WithLp.toLp 2 z - y‖ ^ 2 = ∑ t : Fin d, (z t - y t) ^ 2
        rw [EuclideanSpace.real_norm_sq_eq]
        simp
      rw [hfun]
      refine integrable_finsetSum Finset.univ fun t _ ↦ ?_
      have h2 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) (y t) 2
      have h2' : Integrable (fun u : ℝ ↦ (u - y t) ^ 2)
          (TauCeti.Probability.laplaceMeasure (y t) b) := by
        simpa [sq_abs] using h2
      rw [← InformationTheory.laplacePiMeasure_map_eval hb (WithLp.ofLp y) t] at h2'
      exact (integrable_map_measure h2'.aestronglyMeasurable
        (measurable_pi_apply t).aemeasurable).mp h2'
    · rw [InformationTheory.laplaceEuclideanMeasure_def,
        InformationTheory.laplacePiMeasure_of_nonpos (not_lt.mp hb), Measure.map_zero]
      exact integrable_zero_measure

private lemma integrable_norm_sq_laplaceEuclideanMeasure {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (InformationTheory.laplaceEuclideanMeasure y b) := by
  have hsub := integrable_norm_sq_sub_laplaceEuclideanMeasure y b
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2)
      (InformationTheory.laplaceEuclideanMeasure y b) :=
    (hsub.const_mul 2).add (integrable_const (2 * ‖y‖ ^ 2))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
  have hsq1 : ‖x‖ ^ 2 ≤ (‖y‖ + ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) htri 2
  have hsq2 : 0 ≤ (‖x - y‖ - ‖y‖) ^ 2 := sq_nonneg _
  linarith

/-- Stacked $N$-agent Euclidean Laplace distribution on `EuclideanSpace ℝ (Fin N × Fin d)` with
location $\mu$ and per-agent scale vector `scale : Fin N → ℝ`, defined by pushing the independent
product of blockwise Laplace laws `laplaceEuclideanMeasure (μ_i) (scale i)` forward to the stacked
Euclidean space. -/
def stackedLaplaceMeasure {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    Measure (EuclideanSpace ℝ (Fin N × Fin d)) :=
  (Measure.pi fun i : Fin N ↦
    InformationTheory.laplaceEuclideanMeasure
      (WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t))) (scale i)).map
    (fun v ↦ WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2))

lemma stackedLaplaceMeasure_def {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    stackedLaplaceMeasure μ scale =
      (Measure.pi fun i : Fin N ↦
        InformationTheory.laplaceEuclideanMeasure
          (WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t))) (scale i)).map
        (fun v ↦ WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)) := by rfl

/-- For every location $\mu$ and scale vector `scale`, `stackedLaplaceMeasure μ scale` is a finite
measure. -/
instance isFiniteMeasure_stackedLaplaceMeasure {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    IsFiniteMeasure (stackedLaplaceMeasure μ scale) := by
  rw [stackedLaplaceMeasure_def]
  infer_instance

/-- When every agent scale is strictly positive, `stackedLaplaceMeasure μ scale` is a probability
measure. -/
theorem isProbabilityMeasure_stackedLaplaceMeasure {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i) :
    IsProbabilityMeasure (stackedLaplaceMeasure μ scale) := by
  have _ : ∀ i : Fin N, IsProbabilityMeasure
      (InformationTheory.laplaceEuclideanMeasure
        (WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t))) (scale i)) :=
    fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hscale i) _
  rw [stackedLaplaceMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_stackBlocks.aemeasurable).mpr
    inferInstance

/-- Left-translation equivariance of `stackedLaplaceMeasure`: shifting by $\mu$ pushes
`stackedLaplaceMeasure μ₀ scale` to `stackedLaplaceMeasure (μ + μ₀) scale`. -/
theorem stackedLaplaceMeasure_map_add_left {N d : ℕ}
    (μ μ₀ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    (stackedLaplaceMeasure μ₀ scale).map (fun w ↦ μ + w) =
      stackedLaplaceMeasure (μ + μ₀) scale := by
  let ν₀ : Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦
    InformationTheory.laplaceEuclideanMeasure
      (WithLp.toLp 2 (fun t : Fin d ↦ μ₀ (i, t))) (scale i)
  let shiftBlock : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i z ↦ WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t)) + z
  have hm_add : Measurable (fun w : EuclideanSpace ℝ (Fin N × Fin d) ↦ μ + w) := by fun_prop
  have hm_block : ∀ i : Fin N, Measurable (shiftBlock i) := fun i ↦ by
    dsimp only [shiftBlock]
    fun_prop
  have _ : ∀ i : Fin N, IsFiniteMeasure ((ν₀ i).map (shiftBlock i)) :=
    fun _ ↦ Measure.isFiniteMeasure_map _ _
  rw [stackedLaplaceMeasure_def, stackedLaplaceMeasure_def,
    Measure.map_map hm_add measurable_stackBlocks]
  have hcomp :
      ((fun w : EuclideanSpace ℝ (Fin N × Fin d) ↦ μ + w) ∘
        fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦
          WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)) =
      ((fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦
          WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)) ∘
        fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ shiftBlock i (v i)) := by
    funext v
    ext ⟨i, t⟩
    rfl
  have hmeas_pi : Measurable (fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦
      fun i ↦ shiftBlock i (v i)) :=
    Measurable.of_eval fun i ↦ (hm_block i).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map measurable_stackBlocks hmeas_pi]
  congr 1
  have hpi := Measure.pi_map_pi (μ := ν₀) (f := shiftBlock)
    (fun i ↦ (hm_block i).aemeasurable)
  refine hpi.trans (congrArg Measure.pi (funext fun i ↦ ?_))
  exact laplaceEuclideanMeasure_map_add_left _ _ (scale i)

/-- Adding a constant location $\mu$ on the left to centered multi-agent Laplace noise yields
`stackedLaplaceMeasure μ scale`. -/
@[simp]
theorem stackedLaplaceMeasure_zero_map_add_left {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    (stackedLaplaceMeasure 0 scale).map (fun w ↦ μ + w) = stackedLaplaceMeasure μ scale := by
  simpa using stackedLaplaceMeasure_map_add_left μ 0 scale

/-- Adding a constant location $\mu$ on the right to centered multi-agent Laplace noise yields
`stackedLaplaceMeasure μ scale`. -/
@[simp]
theorem stackedLaplaceMeasure_zero_map_add_right {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    (stackedLaplaceMeasure 0 scale).map (fun w ↦ w + μ) = stackedLaplaceMeasure μ scale := by
  have hcomm : (fun w : EuclideanSpace ℝ (Fin N × Fin d) ↦ w + μ) = fun w ↦ μ + w :=
    funext fun w ↦ add_comm w μ
  rw [hcomm, stackedLaplaceMeasure_zero_map_add_left]

/-- The identity map on `EuclideanSpace ℝ (Fin N × Fin d)` is integrable under
`stackedLaplaceMeasure μ scale`. -/
theorem integrable_id_stackedLaplaceMeasure {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    Integrable id (stackedLaplaceMeasure μ scale) := by
  let ν : Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦
    InformationTheory.laplaceEuclideanMeasure
      (WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t))) (scale i)
  have hpi : Integrable id (Measure.pi ν) := by
    rw [integrable_pi_iff]
    intro i
    exact integrable_eval (InformationTheory.integrable_id_laplaceEuclideanMeasure _ (scale i))
  rw [stackedLaplaceMeasure_def]
  exact (integrable_map_measure aestronglyMeasurable_id
    measurable_stackBlocks.aemeasurable).mpr ((stackBlocksCLM N d).integrable_comp hpi)

/-- When all agent scales are positive, the mean of `stackedLaplaceMeasure μ scale` equals $\mu$. -/
theorem integral_id_stackedLaplaceMeasure {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i) :
    ∫ x, x ∂stackedLaplaceMeasure μ scale = μ := by
  let ν : Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦
    InformationTheory.laplaceEuclideanMeasure
      (WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t))) (scale i)
  have _ : ∀ i : Fin N, IsProbabilityMeasure (ν i) :=
    fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hscale i) _
  have hpi : Integrable id (Measure.pi ν) := by
    rw [integrable_pi_iff]
    intro i
    exact integrable_eval (InformationTheory.integrable_id_laplaceEuclideanMeasure _ (scale i))
  change ∫ x, id x ∂stackedLaplaceMeasure μ scale = μ
  rw [stackedLaplaceMeasure_def]
  change ∫ x, id x ∂(Measure.pi ν).map
    (fun v ↦ WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)) = μ
  rw [integral_map measurable_stackBlocks.aemeasurable aestronglyMeasurable_id]
  have hcomm := (stackBlocksCLM N d).integral_comp_comm hpi
  dsimp only [id_eq] at hcomm
  change ∫ v, stackBlocksCLM N d v ∂Measure.pi ν = μ
  rw [hcomm]
  have hmean : ∫ v, v ∂Measure.pi ν =
      fun i : Fin N ↦ WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t)) := by
    ext i t
    have hcoord : ∀ j : Fin N, Integrable (fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦ v j)
        (Measure.pi ν) := integrable_pi_iff.mp hpi
    rw [eval_integral hcoord i, integral_eval,
      InformationTheory.integral_id_laplaceEuclideanMeasure (hscale i)]
  rw [hmean, stackBlocksCLM_apply]

/-- Centered multi-agent Laplace noise has zero expectation when all agent scales are positive. -/
@[simp]
theorem integral_id_stackedLaplaceMeasure_zero {N d : ℕ} {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i) :
    ∫ x, x ∂stackedLaplaceMeasure (d := d) 0 scale = 0 :=
  integral_id_stackedLaplaceMeasure 0 hscale

private lemma integrable_comp_eval_of_prob {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {ν : ι → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) {g : X → ℝ} (hg : Integrable g (ν i)) :
    Integrable (fun ω : ι → X ↦ g (ω i)) (Measure.pi ν) := by
  rw [← (measurePreserving_eval ν i).map_eq] at hg
  exact (integrable_map_measure hg.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hg

/-- The squared Euclidean norm `w ↦ ‖w‖ ^ 2` is integrable under `stackedLaplaceMeasure μ scale`. -/
theorem integrable_norm_sq_stackedLaplaceMeasure {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) (scale : Fin N → ℝ) :
    Integrable (fun w ↦ ‖w‖ ^ 2) (stackedLaplaceMeasure μ scale) := by
  by_cases hd : d = 0
  · subst hd
    have hzero : (fun w : EuclideanSpace ℝ (Fin N × Fin 0) ↦ ‖w‖ ^ 2) = fun _ ↦ 0 := by
      funext w
      rw [Subsingleton.elim w 0, norm_zero, sq, mul_zero]
    rw [hzero]
    exact integrable_zero _ _ _
  · have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    let ν : Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦
      InformationTheory.laplaceEuclideanMeasure
        (WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t))) (scale i)
    by_cases hscale : ∀ i : Fin N, 0 < scale i
    · have _ : ∀ i : Fin N, IsProbabilityMeasure (ν i) :=
        fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hscale i) _
      rw [stackedLaplaceMeasure_def]
      change Integrable (fun w ↦ ‖w‖ ^ 2) ((Measure.pi ν).map _)
      refine (integrable_map_measure (by fun_prop) measurable_stackBlocks.aemeasurable).mpr ?_
      have hfun : ((fun w : EuclideanSpace ℝ (Fin N × Fin d) ↦ ‖w‖ ^ 2) ∘
          fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦
            WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)) =
          fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin N, ‖v i‖ ^ 2 :=
        funext norm_sq_stackBlocks
      rw [hfun]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_comp_eval_of_prob (ν := ν) i
          (integrable_norm_sq_laplaceEuclideanMeasure _ (scale i))
    · push Not at hscale
      rcases hscale with ⟨i₀, hi₀⟩
      have hν_zero : ν i₀ = 0 := by
        dsimp only [ν]
        rw [InformationTheory.laplaceEuclideanMeasure_def,
          InformationTheory.laplacePiMeasure_of_nonpos hi₀, Measure.map_zero]
      have hpi_zero : Measure.pi ν = 0 := by
        rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hν_zero])
      rw [stackedLaplaceMeasure_def]
      change Integrable (fun w ↦ ‖w‖ ^ 2) ((Measure.pi ν).map _)
      rw [hpi_zero, Measure.map_zero]
      exact integrable_zero_measure

/-- Exact second central moment of `stackedLaplaceMeasure μ scale` when all agent scales are
positive: $\mathbb{E}[\|w - \mu\|_2^2] = \sum_{i=1}^N 2 d (\mathrm{scale}_i)^2$. -/
theorem integral_norm_sq_sub_stackedLaplaceMeasure {N d : ℕ}
    (μ : EuclideanSpace ℝ (Fin N × Fin d)) {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i) :
    ∫ w, ‖w - μ‖ ^ 2 ∂stackedLaplaceMeasure μ scale =
      ∑ i : Fin N, 2 * (d : ℝ) * (scale i) ^ 2 := by
  let slice : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ WithLp.toLp 2 (fun t : Fin d ↦ μ (i, t))
  let ν : Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦
    InformationTheory.laplaceEuclideanMeasure (slice i) (scale i)
  have _ : ∀ i : Fin N, IsProbabilityMeasure (ν i) :=
    fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hscale i) _
  rw [stackedLaplaceMeasure_def]
  change ∫ w, ‖w - μ‖ ^ 2 ∂(Measure.pi ν).map
    (fun v ↦ WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2)) = _
  rw [integral_map measurable_stackBlocks.aemeasurable (by fun_prop)]
  have hfun : (fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ‖WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2) - μ‖ ^ 2) =
      fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin N, ‖v i - slice i‖ ^ 2 := by
    funext v
    have hsub : WithLp.toLp 2 (fun p : Fin N × Fin d ↦ v p.1 p.2) - μ =
        WithLp.toLp 2 (fun p : Fin N × Fin d ↦ (v p.1 - slice p.1) p.2) := by
      ext ⟨i, t⟩
      rfl
    rw [hsub]
    exact norm_sq_stackBlocks (fun i ↦ v i - slice i)
  rw [hfun, integral_finsetSum Finset.univ fun i _ ↦
    integrable_comp_eval_of_prob (ν := ν) i
      (integrable_norm_sq_sub_laplaceEuclideanMeasure (slice i) (scale i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heval : (∫ v : Fin N → EuclideanSpace ℝ (Fin d), ‖v i - slice i‖ ^ 2 ∂Measure.pi ν) =
      ∫ x, ‖x - slice i‖ ^ 2 ∂ν i := by
    symm
    rw [← (measurePreserving_eval ν i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  change (∫ v : Fin N → EuclideanSpace ℝ (Fin d), ‖v i - slice i‖ ^ 2 ∂Measure.pi ν) =
    2 * (d : ℝ) * (scale i) ^ 2
  rw [heval]
  dsimp only [ν]
  rw [InformationTheory.integral_norm_sq_sub_laplaceEuclideanMeasure (hscale i) (slice i),
    Fintype.card_fin]

/-- Exact expected squared Euclidean norm of centered multi-agent Laplace noise when all agent
scales are positive: $\mathbb{E}[\|w\|_2^2] = \sum_{i=1}^N 2 d (\mathrm{scale}_i)^2$. -/
theorem integral_norm_sq_stackedLaplaceMeasure {N d : ℕ} {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i) :
    ∫ w, ‖w‖ ^ 2 ∂stackedLaplaceMeasure (d := d) 0 scale =
      ∑ i : Fin N, 2 * (d : ℝ) * (scale i) ^ 2 := by
  simpa using integral_norm_sq_sub_stackedLaplaceMeasure (d := d) 0 hscale

/-- Multi-agent $\ell_2$-sensitivity indistinguishability for `stackedLaplaceMeasure`: when all
agent scales are positive, two stacked Laplace laws with locations $\mu_1, \mu_2$ are pure
$(\sum_i \sqrt{d}\,\|\mu_{1,i} - \mu_{2,i}\|_2 / \mathrm{scale}_i, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_stackedLaplaceMeasure {N d : ℕ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin N × Fin d)} {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i) :
    InformationTheory.IsApproxIndistinguishable
      (∑ i : Fin N, Real.sqrt (d : ℝ) *
        ‖WithLp.toLp 2 (fun t : Fin d ↦ μ₁ (i, t)) -
          WithLp.toLp 2 (fun t : Fin d ↦ μ₂ (i, t))‖ / scale i) 0
      (stackedLaplaceMeasure μ₁ scale) (stackedLaplaceMeasure μ₂ scale) := by
  rw [stackedLaplaceMeasure_def, stackedLaplaceMeasure_def]
  refine (InformationTheory.IsApproxIndistinguishable.pi fun i ↦ ?_).map measurable_stackBlocks
  let s₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun t : Fin d ↦ μ₁ (i, t))
  let s₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun t : Fin d ↦ μ₂ (i, t))
  have hbase := InformationTheory.isApproxIndistinguishable_laplaceEuclideanMeasure
    (hscale i) s₁ s₂
  have hle : (∑ t : Fin d, |s₁ t - s₂ t|) / scale i ≤
      Real.sqrt (d : ℝ) * ‖s₁ - s₂‖ / scale i :=
    div_le_div_of_nonneg_right (euclidL1Norm_sub_le_sqrt_mul_norm s₁ s₂) (hscale i).le
  exact hbase.mono hle le_rfl

/-- Single-node $\ell_2$-sensitivity indistinguishability for `stackedLaplaceMeasure`: if two
stacked locations $\mu_1, \mu_2$ agree on every agent $i \neq i_0$ and satisfy
$\|\mu_{1,i_0} - \mu_{2,i_0}\|_2 \le \Delta$ at agent $i_0$, then their stacked Laplace laws are
pure $(\sqrt{d}\,\Delta / \mathrm{scale}_{i_0}, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_stackedLaplaceMeasure_of_single_node {N d : ℕ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin N × Fin d)} {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i) (i₀ : Fin N) {Δ : ℝ}
    (hother : ∀ i : Fin N, i ≠ i₀ → ∀ t : Fin d, μ₁ (i, t) = μ₂ (i, t))
    (hi₀ : ‖WithLp.toLp 2 (fun t : Fin d ↦ μ₁ (i₀, t)) -
      WithLp.toLp 2 (fun t : Fin d ↦ μ₂ (i₀, t))‖ ≤ Δ) :
    InformationTheory.IsApproxIndistinguishable
      (Real.sqrt (d : ℝ) * Δ / scale i₀) 0
      (stackedLaplaceMeasure μ₁ scale) (stackedLaplaceMeasure μ₂ scale) := by
  refine (isApproxIndistinguishable_stackedLaplaceMeasure hscale).mono ?_ le_rfl
  rw [Finset.sum_eq_single i₀]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi₀ (Real.sqrt_nonneg (d : ℝ))) (hscale i₀).le
  · intro i _ hi
    have hslice : WithLp.toLp 2 (fun t : Fin d ↦ μ₁ (i, t)) =
        WithLp.toLp 2 (fun t : Fin d ↦ μ₂ (i, t)) := by
      ext t
      exact hother i hi t
    simp [hslice]
  · intro habs
    exact False.elim (habs (Finset.mem_univ i₀))

end StackedLaplaceMeasure

/-! ### Geometrically decaying finite-horizon Laplace noise and summable moments -/

section DecayingNoiseMoments

/-- Geometrically decaying per-agent Laplace scale $(r_i)^k u_i$ at iteration $k$. -/
def noiseScale {N : ℕ} (r u : Fin N → ℝ) (k : ℕ) (i : Fin N) : ℝ :=
  (r i) ^ k * u i

lemma noiseScale_def {N : ℕ} (r u : Fin N → ℝ) (k : ℕ) :
    noiseScale r u k = fun i ↦ (r i) ^ k * u i := by rfl

@[simp, grind =]
lemma noiseScale_apply {N : ℕ} (r u : Fin N → ℝ) (k : ℕ) (i : Fin N) :
    noiseScale r u k i = (r i) ^ k * u i := by rfl

/-- When $r_i > 0$ and $u_i > 0$, the geometric noise scale `noiseScale r u k i` is positive. -/
lemma noiseScale_pos {N : ℕ} {r u : Fin N → ℝ} (hr : ∀ i : Fin N, 0 < r i)
    (hu : ∀ i : Fin N, 0 < u i) (k : ℕ) (i : Fin N) :
    0 < noiseScale r u k i :=
  mul_pos (pow_pos (hr i) k) (hu i)

/-- Maximum initial Laplace noise scale $\bar{u} = \max_i \{u_{w,i}, u_{e,i}\}$ across all $N$
agents and both perturbation channels. -/
def maxNoiseInit {N : ℕ} [NeZero N] (u_w u_e : Fin N → ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty u_w) (Finset.univ.sup' Finset.univ_nonempty u_e)

lemma maxNoiseInit_def {N : ℕ} [NeZero N] (u_w u_e : Fin N → ℝ) :
    maxNoiseInit u_w u_e =
      max (Finset.univ.sup' Finset.univ_nonempty u_w)
        (Finset.univ.sup' Finset.univ_nonempty u_e) := by rfl

lemma le_maxNoiseInit_left {N : ℕ} [NeZero N] (u_w u_e : Fin N → ℝ) (i : Fin N) :
    u_w i ≤ maxNoiseInit u_w u_e :=
  (Finset.le_sup' u_w (Finset.mem_univ i)).trans (le_max_left _ _)

lemma le_maxNoiseInit_right {N : ℕ} [NeZero N] (u_w u_e : Fin N → ℝ) (i : Fin N) :
    u_e i ≤ maxNoiseInit u_w u_e :=
  (Finset.le_sup' u_e (Finset.mem_univ i)).trans (le_max_right _ _)

@[simp]
lemma maxNoiseInit_const {N : ℕ} [NeZero N] (a b : ℝ) :
    maxNoiseInit (N := N) (fun _ ↦ a) (fun _ ↦ b) = max a b := by
  simp [maxNoiseInit_def]

/-- Maximum per-agent geometric decay factor $\bar{r} = \max_i r_i$. -/
def maxNoiseDecay {N : ℕ} [NeZero N] (r : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

lemma maxNoiseDecay_def {N : ℕ} [NeZero N] (r : Fin N → ℝ) :
    maxNoiseDecay r = Finset.univ.sup' Finset.univ_nonempty r := by rfl

lemma le_maxNoiseDecay {N : ℕ} [NeZero N] (r : Fin N → ℝ) (i : Fin N) :
    r i ≤ maxNoiseDecay r :=
  Finset.le_sup' r (Finset.mem_univ i)

/-- If every agent's decay rate lies in $(0, 1)$, then `maxNoiseDecay r` also lies in $(0, 1)$. -/
lemma maxNoiseDecay_mem_Ioo {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) :
    maxNoiseDecay r ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact (hr 0).1.trans_le (le_maxNoiseDecay r 0)
  · rw [maxNoiseDecay_def, Finset.sup'_lt_iff]
    exact fun i _ ↦ (hr i).2

@[simp]
lemma maxNoiseDecay_const {N : ℕ} [NeZero N] (c : ℝ) :
    maxNoiseDecay (N := N) (fun _ ↦ c) = c := by
  simp [maxNoiseDecay_def]

/-- Joint law of the independent primal-transmission and gradient-transmission stacked Laplace
perturbations $(w^k, e^k)$ at iteration $k$. -/
def stepNoiseMeasure {N d : ℕ} (r u_w u_e : Fin N → ℝ) (k : ℕ) :
    Measure (EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :=
  (stackedLaplaceMeasure 0 (noiseScale r u_w k)).prod
    (stackedLaplaceMeasure 0 (noiseScale r u_e k))

lemma stepNoiseMeasure_def {N d : ℕ} (r u_w u_e : Fin N → ℝ) (k : ℕ) :
    stepNoiseMeasure (d := d) r u_w u_e k =
      (stackedLaplaceMeasure 0 (noiseScale r u_w k)).prod
        (stackedLaplaceMeasure 0 (noiseScale r u_e k)) := by rfl

/-- `stepNoiseMeasure` is always a finite measure. -/
instance isFiniteMeasure_stepNoiseMeasure {N d : ℕ} (r u_w u_e : Fin N → ℝ) (k : ℕ) :
    IsFiniteMeasure (stepNoiseMeasure (d := d) r u_w u_e k) := by
  rw [stepNoiseMeasure_def]
  infer_instance

/-- When initial noise scales and decay rates are positive, `stepNoiseMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_stepNoiseMeasure {N d : ℕ} {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (k : ℕ) :
    IsProbabilityMeasure (stepNoiseMeasure (d := d) r u_w u_e k) := by
  have _ : IsProbabilityMeasure
      (stackedLaplaceMeasure (d := d) 0 (noiseScale r u_w k)) :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_w k)
  have _ : IsProbabilityMeasure
      (stackedLaplaceMeasure (d := d) 0 (noiseScale r u_e k)) :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_e k)
  rw [stepNoiseMeasure_def]
  infer_instance

/-- Joint independent product law over `M_steps` iterations of the dual-channel Laplace
perturbation pairs $((w^0, e^0), \dots, (w^{M-1}, e^{M-1}))$. -/
def horizonNoiseMeasure {N d : ℕ} (r u_w u_e : Fin N → ℝ) (M_steps : ℕ) :
    Measure (Fin M_steps →
      EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :=
  Measure.pi fun k : Fin M_steps ↦ stepNoiseMeasure r u_w u_e k.1

lemma horizonNoiseMeasure_def {N d : ℕ} (r u_w u_e : Fin N → ℝ) (M_steps : ℕ) :
    horizonNoiseMeasure (d := d) r u_w u_e M_steps =
      Measure.pi fun k : Fin M_steps ↦ stepNoiseMeasure r u_w u_e k.1 := by rfl

/-- `horizonNoiseMeasure` is always a finite measure. -/
instance isFiniteMeasure_horizonNoiseMeasure {N d : ℕ} (r u_w u_e : Fin N → ℝ) (M_steps : ℕ) :
    IsFiniteMeasure (horizonNoiseMeasure (d := d) r u_w u_e M_steps) := by
  rw [horizonNoiseMeasure_def]
  infer_instance

/-- When initial noise scales and decay rates are positive, `horizonNoiseMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_horizonNoiseMeasure {N d : ℕ} {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (M_steps : ℕ) :
    IsProbabilityMeasure (horizonNoiseMeasure (d := d) r u_w u_e M_steps) := by
  have _ : ∀ k : Fin M_steps, IsProbabilityMeasure (stepNoiseMeasure (d := d) r u_w u_e k.1) :=
    fun k ↦ isProbabilityMeasure_stepNoiseMeasure hu_w hu_e hr k.1
  rw [horizonNoiseMeasure_def]
  infer_instance

private lemma integrable_weighted_stepNoise {N d : ℕ} (D₁ D₂ : ℝ)
    (r u_w u_e : Fin N → ℝ) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
      D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) (stepNoiseMeasure (d := d) r u_w u_e k) := by
  rw [stepNoiseMeasure_def]
  have h1 := ((integrable_norm_sq_stackedLaplaceMeasure (d := d) 0
    (noiseScale r u_w k)).const_mul D₁).comp_fst
      (stackedLaplaceMeasure (d := d) 0 (noiseScale r u_e k))
  have h2 := ((integrable_norm_sq_stackedLaplaceMeasure (d := d) 0
    (noiseScale r u_e k)).const_mul D₂).comp_snd
      (stackedLaplaceMeasure (d := d) 0 (noiseScale r u_w k))
  exact h1.add h2

/-- Exact expectation of the weighted squared norm $D_1 \|w^k\|_2^2 + D_2 \|e^k\|_2^2$ under
`stepNoiseMeasure` when all initial scales and decay rates are positive. -/
theorem integral_weighted_stepNoise_eq {N d : ℕ} (D₁ D₂ : ℝ) {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (k : ℕ) :
    ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e k =
      D₁ * (∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_w k i) ^ 2) +
        D₂ * (∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_e k i) ^ 2) := by
  let μw := stackedLaplaceMeasure (d := d) 0 (noiseScale r u_w k)
  let μe := stackedLaplaceMeasure (d := d) 0 (noiseScale r u_e k)
  have _ : IsProbabilityMeasure μw :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_w k)
  have _ : IsProbabilityMeasure μe :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_e k)
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ D₁ * ‖p.1‖ ^ 2) (μw.prod μe) :=
    ((integrable_norm_sq_stackedLaplaceMeasure (d := d) 0
      (noiseScale r u_w k)).const_mul D₁).comp_fst μe
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ D₂ * ‖p.2‖ ^ 2) (μw.prod μe) :=
    ((integrable_norm_sq_stackedLaplaceMeasure (d := d) 0
      (noiseScale r u_e k)).const_mul D₂).comp_snd μw
  have hfst : (∫ p, D₁ * ‖p.1‖ ^ 2 ∂(μw.prod μe)) = ∫ w, D₁ * ‖w‖ ^ 2 ∂μw := by
    calc
      (∫ p, D₁ * ‖p.1‖ ^ 2 ∂(μw.prod μe))
          = ∫ w, D₁ * ‖w‖ ^ 2 ∂((μw.prod μe).map Prod.fst) := by
        rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
      _ = ∫ w, D₁ * ‖w‖ ^ 2 ∂μw := by
        rw [(measurePreserving_fst (μ := μw) (ν := μe)).map_eq]
  have hsnd : (∫ p, D₂ * ‖p.2‖ ^ 2 ∂(μw.prod μe)) = ∫ e, D₂ * ‖e‖ ^ 2 ∂μe := by
    calc
      (∫ p, D₂ * ‖p.2‖ ^ 2 ∂(μw.prod μe))
          = ∫ e, D₂ * ‖e‖ ^ 2 ∂((μw.prod μe).map Prod.snd) := by
        rw [integral_map measurable_snd.aemeasurable (by fun_prop)]
      _ = ∫ e, D₂ * ‖e‖ ^ 2 ∂μe := by
        rw [(measurePreserving_snd (μ := μw) (ν := μe)).map_eq]
  rw [stepNoiseMeasure_def]
  change ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂(μw.prod μe) = _
  rw [integral_add h1 h2, hfst, hsnd, integral_const_mul, integral_const_mul,
    integral_norm_sq_stackedLaplaceMeasure (noiseScale_pos hr hu_w k),
    integral_norm_sq_stackedLaplaceMeasure (noiseScale_pos hr hu_e k)]

/-- Single-step upper bound on $\mathbb{E}[D_1 \|w^k\|_2^2 + D_2 \|e^k\|_2^2]$ in terms of the
maximum decay rate $\bar{r}$ and maximum initial scale $\bar{u}$. -/
theorem integral_weighted_stepNoise_le {N d : ℕ} [NeZero N] {D₁ D₂ : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (k : ℕ) :
    ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e k ≤
      (D₁ + D₂) *
        (2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) * (maxNoiseInit u_w u_e) ^ 2) := by
  rw [integral_weighted_stepNoise_eq D₁ D₂ hu_w hu_e hr k]
  have hbound_w : ∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_w k i) ^ 2 ≤
      2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) * (maxNoiseInit u_w u_e) ^ 2 := by
    calc
      ∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_w k i) ^ 2
          ≤ ∑ _i : Fin N, 2 * (d : ℝ) *
              ((maxNoiseDecay r) ^ k * maxNoiseInit u_w u_e) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : noiseScale r u_w k i ≤ (maxNoiseDecay r) ^ k * maxNoiseInit u_w u_e :=
          mul_le_mul (pow_le_pow_left₀ (hr i).le (le_maxNoiseDecay r i) k)
            (le_maxNoiseInit_left u_w u_e i) (hu_w i).le
            (pow_nonneg ((hr i).le.trans (le_maxNoiseDecay r i)) k)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (noiseScale_pos hr hu_w k i).le hle 2) (by positivity)
      _ = 2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) * (maxNoiseInit u_w u_e) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          ← pow_mul]
        ring
  have hbound_e : ∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_e k i) ^ 2 ≤
      2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) * (maxNoiseInit u_w u_e) ^ 2 := by
    calc
      ∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_e k i) ^ 2
          ≤ ∑ _i : Fin N, 2 * (d : ℝ) *
              ((maxNoiseDecay r) ^ k * maxNoiseInit u_w u_e) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : noiseScale r u_e k i ≤ (maxNoiseDecay r) ^ k * maxNoiseInit u_w u_e :=
          mul_le_mul (pow_le_pow_left₀ (hr i).le (le_maxNoiseDecay r i) k)
            (le_maxNoiseInit_right u_w u_e i) (hu_e i).le
            (pow_nonneg ((hr i).le.trans (le_maxNoiseDecay r i)) k)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (noiseScale_pos hr hu_e k i).le hle 2) (by positivity)
      _ = 2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) * (maxNoiseInit u_w u_e) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          ← pow_mul]
        ring
  calc
    D₁ * (∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_w k i) ^ 2) +
        D₂ * (∑ i : Fin N, 2 * (d : ℝ) * (noiseScale r u_e k i) ^ 2)
        ≤ D₁ * (2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) *
            (maxNoiseInit u_w u_e) ^ 2) +
          D₂ * (2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) *
            (maxNoiseInit u_w u_e) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hbound_w hD₁)
        (mul_le_mul_of_nonneg_left hbound_e hD₂)
    _ = (D₁ + D₂) *
          (2 * (N : ℝ) * (d : ℝ) * (maxNoiseDecay r) ^ (2 * k) * (maxNoiseInit u_w u_e) ^ 2) := by
      ring

/-- Uniform finite-horizon bound on the expected cumulative weighted perturbation energy
$\mathbb{E}\bigl[\sum_{k=0}^K (D_1 \|w^k\|_2^2 + D_2 \|e^k\|_2^2)\bigr]$ for $N$ agents in
dimension $d$ under geometrically decaying Laplace noise scales with $r_i \in (0, 1)$. -/
theorem expected_weighted_noise_sum_le {N d : ℕ} [NeZero N] {D₁ D₂ : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) (K : ℕ) :
    ∫ ω, (∑ k : Fin (K + 1), (D₁ * ‖(ω k).1‖ ^ 2 + D₂ * ‖(ω k).2‖ ^ 2))
        ∂horizonNoiseMeasure (d := d) r u_w u_e (K + 1) ≤
      (D₁ + D₂) *
        (2 * (N : ℝ) * (d : ℝ) * (maxNoiseInit u_w u_e) ^ 2 /
          (1 - (maxNoiseDecay r) ^ 2)) := by
  have hr_pos : ∀ i : Fin N, 0 < r i := fun i ↦ (hr i).1
  let Pair := EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)
  let ν : Fin (K + 1) → Measure Pair := fun k ↦ stepNoiseMeasure (d := d) r u_w u_e k.1
  have _ : ∀ k : Fin (K + 1), IsProbabilityMeasure (ν k) :=
    fun k ↦ isProbabilityMeasure_stepNoiseMeasure hu_w hu_e hr_pos k.1
  rw [horizonNoiseMeasure_def]
  change ∫ ω, ∑ k : Fin (K + 1), (D₁ * ‖(ω k).1‖ ^ 2 + D₂ * ‖(ω k).2‖ ^ 2) ∂Measure.pi ν ≤ _
  rw [integral_finsetSum Finset.univ
    (f := fun (k : Fin (K + 1)) (ω : Fin (K + 1) → Pair) ↦ D₁ * ‖(ω k).1‖ ^ 2 + D₂ * ‖(ω k).2‖ ^ 2)
    fun k _ ↦ integrable_comp_eval_of_prob (ν := ν) k
      (integrable_weighted_stepNoise D₁ D₂ r u_w u_e k.1)]
  have hstep_eq : ∀ k : Fin (K + 1),
      (∫ ω : Fin (K + 1) → Pair, (D₁ * ‖(ω k).1‖ ^ 2 + D₂ * ‖(ω k).2‖ ^ 2) ∂Measure.pi ν) =
        ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e k.1 := by
    intro k
    symm
    change ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂ν k = _
    rw [← (measurePreserving_eval ν k).map_eq,
      integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
  simp_rw [hstep_eq]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e k)]
  have hrbar := maxNoiseDecay_mem_Ioo hr
  set q : ℝ := (maxNoiseDecay r) ^ 2
  have hq_nonneg : 0 ≤ q := sq_nonneg _
  have hq_lt_one : q < 1 := by nlinarith [hrbar.1, hrbar.2]
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hgeom : ∑ k ∈ Finset.range (K + 1), q ^ k ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ h1q_pos, geom_sum_mul_neg]
    linarith [pow_nonneg hq_nonneg (K + 1)]
  set C : ℝ := (D₁ + D₂) * (2 * (N : ℝ) * (d : ℝ) * (maxNoiseInit u_w u_e) ^ 2)
  have hC_nonneg : 0 ≤ C := by
    refine mul_nonneg (add_nonneg hD₁ hD₂) ?_
    positivity
  calc
    ∑ k ∈ Finset.range (K + 1),
        (∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e k)
        ≤ ∑ k ∈ Finset.range (K + 1), C * q ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (integral_weighted_stepNoise_le hD₁ hD₂ hu_w hu_e hr_pos k).trans_eq ?_
      simp only [C, q, pow_mul]
      ring
    _ = C * ∑ k ∈ Finset.range (K + 1), q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom hC_nonneg
    _ = (D₁ + D₂) *
          (2 * (N : ℝ) * (d : ℝ) * (maxNoiseInit u_w u_e) ^ 2 /
            (1 - (maxNoiseDecay r) ^ 2)) := by
      simp only [C, q]
      ring

/-- Discounted geometric convolution bound on the single-step expected perturbation energies: when
$(\max_i r_i)^2 < 1 - \zeta$, the discounted sum
$\sum_{t=0}^{k-1} (1 - \zeta)^{k - 1 - t} \mathbb{E}[D_1 \|w^t\|_2^2 + D_2 \|e^t\|_2^2]$ is at most
$(1 - \zeta)^k \frac{2 N d (D_1 + D_2) \bar{u}^2}{1 - \zeta - \bar{r}^2}$. -/
theorem expected_discounted_noise_sum_le {N d : ℕ} [NeZero N] {D₁ D₂ ζ : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (hrζ : (maxNoiseDecay r) ^ 2 < 1 - ζ) (k : ℕ) :
    ∑ t ∈ Finset.range k,
        (1 - ζ) ^ (k - 1 - t) *
          (∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e t) ≤
      (1 - ζ) ^ k *
        (2 * (N : ℝ) * (d : ℝ) * (D₁ + D₂) * (maxNoiseInit u_w u_e) ^ 2 /
          (1 - ζ - (maxNoiseDecay r) ^ 2)) := by
  set a : ℝ := 1 - ζ
  set b : ℝ := (maxNoiseDecay r) ^ 2
  have hb_nonneg : 0 ≤ b := sq_nonneg _
  have ha_pos : 0 < a := hb_nonneg.trans_lt hrζ
  have hab_pos : 0 < a - b := sub_pos.mpr hrζ
  set C : ℝ := 2 * (N : ℝ) * (d : ℝ) * (D₁ + D₂) * (maxNoiseInit u_w u_e) ^ 2
  have hC_nonneg : 0 ≤ C := by
    have hD : 0 ≤ D₁ + D₂ := add_nonneg hD₁ hD₂
    positivity
  have hgeom : ∑ t ∈ Finset.range k, a ^ (k - 1 - t) * b ^ t ≤ a ^ k / (a - b) := by
    rw [le_div_iff₀ hab_pos]
    have hmul : (∑ t ∈ Finset.range k, a ^ (k - 1 - t) * b ^ t) * (a - b) = a ^ k - b ^ k := by
      have hg := geom_sum₂_mul b a k
      have hsum_eq : (∑ t ∈ Finset.range k, b ^ t * a ^ (k - 1 - t)) =
          ∑ t ∈ Finset.range k, a ^ (k - 1 - t) * b ^ t :=
        Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
      rw [hsum_eq] at hg
      linarith
    linarith [pow_nonneg hb_nonneg k]
  calc
    ∑ t ∈ Finset.range k,
        a ^ (k - 1 - t) *
          (∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e t)
        ≤ ∑ t ∈ Finset.range k, a ^ (k - 1 - t) * (C * b ^ t) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha_pos.le _)
      refine (integral_weighted_stepNoise_le hD₁ hD₂ hu_w hu_e hr t).trans_eq ?_
      simp only [C, b, pow_mul]
      ring
    _ = C * ∑ t ∈ Finset.range k, a ^ (k - 1 - t) * b ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ C * (a ^ k / (a - b)) := mul_le_mul_of_nonneg_left hgeom hC_nonneg
    _ = a ^ k * (C / (a - b)) := by ring

/-- Concrete counterexample showing that the dimension-free bound
$(D_1 + D_2) \frac{2 N \bar{u}^2}{1 - \bar{r}^2}$ fails for $d = 2$: with $N = 2$ agents, ambient
dimension $d = 2$, horizon $K = 0$, unit initial scales $u_{w,i} = u_{e,i} = 1$, decay rates
$r_i = 1 / 2 \in (0, 1)$, and weights $D_1 = D_2 = 1$, the expected perturbation energy equals
$16$, strictly exceeding $(1 + 1) \cdot \frac{2 \cdot 2 \cdot 1^2}{1 - (1/2)^2} = \frac{32}{3}$. -/
theorem lemma_summable_error_counterexample :
    let u_w : Fin 2 → ℝ := fun _ ↦ 1
    let u_e : Fin 2 → ℝ := fun _ ↦ 1
    let r : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (∀ i : Fin 2, 0 < u_w i) ∧
      (∀ i : Fin 2, 0 < u_e i) ∧
      (∀ i : Fin 2, r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∫ ω, (∑ k : Fin (0 + 1), ((1 : ℝ) * ‖(ω k).1‖ ^ 2 + (1 : ℝ) * ‖(ω k).2‖ ^ 2))
          ∂horizonNoiseMeasure (N := 2) (d := 2) r u_w u_e (0 + 1) >
        ((1 : ℝ) + 1) *
          (2 * (2 : ℝ) * (maxNoiseInit u_w u_e) ^ 2 / (1 - (maxNoiseDecay r) ^ 2)) := by
  dsimp only
  have hu_w : ∀ i : Fin 2, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  have hu_e : ∀ i : Fin 2, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  have hr : ∀ i : Fin 2, (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by norm_num
  refine ⟨hu_w, hu_e, hr, ?_⟩
  let ν : Fin 1 → Measure (EuclideanSpace ℝ (Fin 2 × Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
    fun k ↦ stepNoiseMeasure (N := 2) (d := 2) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) k.1
  have _ : ∀ k : Fin 1, IsProbabilityMeasure (ν k) :=
    fun k ↦ isProbabilityMeasure_stepNoiseMeasure hu_w hu_e (fun i ↦ (hr i).1) k.1
  have hLHS :
      (∫ ω, (∑ k : Fin 1, ((1 : ℝ) * ‖(ω k).1‖ ^ 2 + (1 : ℝ) * ‖(ω k).2‖ ^ 2))
        ∂horizonNoiseMeasure (N := 2) (d := 2) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) 1) =
        16 := by
    rw [horizonNoiseMeasure_def]
    change ∫ ω, (∑ k : Fin 1, ((1 : ℝ) * ‖(ω k).1‖ ^ 2 + (1 : ℝ) * ‖(ω k).2‖ ^ 2))
        ∂Measure.pi ν = 16
    simp_rw [Fin.sum_univ_one]
    have heval :
        (∫ ω, ((1 : ℝ) * ‖(ω 0).1‖ ^ 2 + (1 : ℝ) * ‖(ω 0).2‖ ^ 2) ∂Measure.pi ν) =
          ∫ p, ((1 : ℝ) * ‖p.1‖ ^ 2 + (1 : ℝ) * ‖p.2‖ ^ 2) ∂ν 0 := by
      rw [← (measurePreserving_eval ν 0).map_eq,
        integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    change (∫ ω, ((1 : ℝ) * ‖(ω 0).1‖ ^ 2 + (1 : ℝ) * ‖(ω 0).2‖ ^ 2) ∂Measure.pi ν) = 16
    rw [heval]
    change (∫ p, ((1 : ℝ) * ‖p.1‖ ^ 2 + (1 : ℝ) * ‖p.2‖ ^ 2)
        ∂stepNoiseMeasure (N := 2) (d := 2) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) 0) = 16
    rw [integral_weighted_stepNoise_eq 1 1 hu_w hu_e (fun i ↦ (hr i).1) 0]
    norm_num
  rw [hLHS, maxNoiseInit_const, maxNoiseDecay_const]
  norm_num

end DecayingNoiseMoments

/-! ### Adaptive sequential privacy composition and Bayesian posterior privacy -/

section AdaptiveCompositionAndPosterior

/-- Adaptive step-extension of a base measure $\mu$ on $A$ by a transition family
$\kappa : A \to \mathrm{Measure}\,B$, producing the joint law on $A \times B$ via
`μ.bind (fun a ↦ (κ a).map (fun b ↦ (a, b)))`. -/
def adaptiveGraphMeasure {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (κ : A → Measure B) : Measure (A × B) :=
  μ.bind fun a ↦ (κ a).map fun b ↦ (a, b)

lemma adaptiveGraphMeasure_def {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (κ : A → Measure B) :
    adaptiveGraphMeasure μ κ = μ.bind fun a ↦ (κ a).map fun b ↦ (a, b) := by rfl

private lemma adaptiveGraphMeasure_le_smul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ₁ μ₂ : Measure A} {κ₁ κ₂ : A → Measure B} {ε₁ ε₂ : ℝ}
    (hκ₁ : AEMeasurable (fun a ↦ (κ₁ a).map fun b ↦ (a, b)) μ₁)
    (hκ₂ : AEMeasurable (fun a ↦ (κ₂ a).map fun b ↦ (a, b)) μ₂)
    (hμ : InformationTheory.IsApproxIndistinguishable ε₁ 0 μ₁ μ₂)
    (hκ : ∀ a : A, InformationTheory.IsApproxIndistinguishable ε₂ 0 (κ₁ a) (κ₂ a)) :
    adaptiveGraphMeasure μ₁ κ₁ ≤
      ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • adaptiveGraphMeasure μ₂ κ₂ := by
  rw [Measure.le_iff]
  intro E hE
  rw [adaptiveGraphMeasure_def, adaptiveGraphMeasure_def, Measure.bind_apply hE hκ₁]
  have hpt : ∀ a : A, ((κ₁ a).map fun b ↦ (a, b)) E ≤
      ENNReal.ofReal (Real.exp ε₂) * ((κ₂ a).map fun b ↦ (a, b)) E := by
    intro a
    have hmap := (hκ a).map (measurable_prodMk_left (x := a))
    simpa [smul_apply, smul_eq_mul] using hmap.le_smul E
  calc
    (∫⁻ a, ((κ₁ a).map fun b ↦ (a, b)) E ∂μ₁)
        ≤ ∫⁻ a, ENNReal.ofReal (Real.exp ε₂) * ((κ₂ a).map fun b ↦ (a, b)) E ∂μ₁ :=
      lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp ε₂) * ∫⁻ a, ((κ₂ a).map fun b ↦ (a, b)) E ∂μ₁ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp ε₂) *
          (∫⁻ a, ((κ₂ a).map fun b ↦ (a, b)) E ∂(ENNReal.ofReal (Real.exp ε₁) • μ₂)) :=
      mul_le_mul_of_nonneg_left (lintegral_mono' hμ.le_smul le_rfl) (by positivity)
    _ = (ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂)) *
          ∫⁻ a, ((κ₂ a).map fun b ↦ (a, b)) E ∂μ₂ := by
      rw [lintegral_smul_measure, smul_eq_mul]
      ring
    _ = (ENNReal.ofReal (Real.exp (ε₁ + ε₂)) •
          μ₂.bind fun a ↦ (κ₂ a).map fun b ↦ (a, b)) E := by
      rw [smul_apply, smul_eq_mul, Measure.bind_apply hE hκ₂,
        ← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add]

/-- Adaptive sequential composition for `adaptiveGraphMeasure`: if $\mu_1 \approx_{\varepsilon_1, 0}
\mu_2$ and $\kappa_1(a) \approx_{\varepsilon_2, 0} \kappa_2(a)$ for every $a \in A$ with
probability kernels $\kappa_1, \kappa_2$, then their joint graph measures are
$(\varepsilon_1 + \varepsilon_2, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_adaptiveGraphMeasure {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ₁ μ₂ : Measure A} {κ₁ κ₂ : A → Measure B}
    {ε₁ ε₂ : ℝ}
    (hκ₁ : AEMeasurable (fun a ↦ (κ₁ a).map fun b ↦ (a, b)) μ₁)
    (hκ₂ : AEMeasurable (fun a ↦ (κ₂ a).map fun b ↦ (a, b)) μ₂)
    (hprob₁ : ∀ a : A, IsProbabilityMeasure (κ₁ a))
    (hprob₂ : ∀ a : A, IsProbabilityMeasure (κ₂ a))
    (hμ : InformationTheory.IsApproxIndistinguishable ε₁ 0 μ₁ μ₂)
    (hκ : ∀ a : A, InformationTheory.IsApproxIndistinguishable ε₂ 0 (κ₁ a) (κ₂ a)) :
    InformationTheory.IsApproxIndistinguishable (ε₁ + ε₂) 0
      (adaptiveGraphMeasure μ₁ κ₁) (adaptiveGraphMeasure μ₂ κ₂) := by
  have _ : IsFiniteMeasure μ₁ := hμ.isFiniteMeasure_left
  have _ : IsFiniteMeasure μ₂ := hμ.isFiniteMeasure_right
  have hfin₁ : IsFiniteMeasure (adaptiveGraphMeasure μ₁ κ₁) := by
    refine ⟨?_⟩
    rw [adaptiveGraphMeasure_def, Measure.bind_apply MeasurableSet.univ hκ₁]
    have huniv : ∀ a : A, ((κ₁ a).map fun b ↦ (a, b)) Set.univ = 1 := fun a ↦ by
      have _ := hprob₁ a
      rw [Measure.map_apply (measurable_prodMk_left (x := a)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    simp [huniv, measure_lt_top]
  have hfin₂ : IsFiniteMeasure (adaptiveGraphMeasure μ₂ κ₂) := by
    refine ⟨?_⟩
    rw [adaptiveGraphMeasure_def, Measure.bind_apply MeasurableSet.univ hκ₂]
    have huniv : ∀ a : A, ((κ₂ a).map fun b ↦ (a, b)) Set.univ = 1 := fun a ↦ by
      have _ := hprob₂ a
      rw [Measure.map_apply (measurable_prodMk_left (x := a)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    simp [huniv, measure_lt_top]
  have h12 := adaptiveGraphMeasure_le_smul hκ₁ hκ₂ hμ hκ
  have h21 := adaptiveGraphMeasure_le_smul hκ₂ hκ₁ hμ.symm fun a ↦ (hκ a).symm
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE
  have hleft := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (adaptiveGraphMeasure μ₂ κ₂) E))
    (h12 E)
  have hright := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (adaptiveGraphMeasure μ₁ κ₁) E))
    (h21 E)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ← measureReal_def] at hleft hright
  exact (InformationTheory.approxIndistinguishableReal_iff _ _ _ _).mpr
    ⟨by simpa using hleft, by simpa using hright⟩

/-- Adaptive additive-noise step extension of a base law $\mu$ on $A$ by an independent noise law
$\nu$ on $B$ shifted by a state-dependent offset `shift : A → B`, defined as the pushforward of
$\mu \otimes \nu$ under $(a, b) \mapsto (a, \mathrm{shift}(a) + b)$. -/
def shiftExtendMeasure {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [Add B]
    (μ : Measure A) (ν : Measure B) (shift : A → B) : Measure (A × B) :=
  (μ.prod ν).map fun p ↦ (p.1, shift p.1 + p.2)

lemma shiftExtendMeasure_def {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [Add B]
    (μ : Measure A) (ν : Measure B) (shift : A → B) :
    shiftExtendMeasure μ ν shift = (μ.prod ν).map fun p ↦ (p.1, shift p.1 + p.2) := by rfl

instance isFiniteMeasure_shiftExtendMeasure {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Add B] (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (shift : A → B) : IsFiniteMeasure (shiftExtendMeasure μ ν shift) := by
  rw [shiftExtendMeasure_def]
  infer_instance

/-- When $\mu$ and $\nu$ are probability measures and `shift` is measurable,
`shiftExtendMeasure μ ν shift` is a probability measure. -/
theorem isProbabilityMeasure_shiftExtendMeasure {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Add B] [MeasurableAdd₂ B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {shift : A → B} (hshift : Measurable shift) :
    IsProbabilityMeasure (shiftExtendMeasure μ ν shift) := by
  have hg : Measurable (fun p : A × B ↦ (p.1, shift p.1 + p.2)) :=
    measurable_fst.prodMk ((hshift.comp measurable_fst).add measurable_snd)
  rw [shiftExtendMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance

/-- Projecting `shiftExtendMeasure μ ν shift` onto its first coordinate recovers $\mu$ whenever
$\nu$ is a probability measure and `shift` is measurable. -/
@[simp]
theorem shiftExtendMeasure_map_fst {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Add B] [MeasurableAdd₂ B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν]
    {shift : A → B} (hshift : Measurable shift) :
    (shiftExtendMeasure μ ν shift).map Prod.fst = μ := by
  let g : A × B → A × B := fun p ↦ (p.1, shift p.1 + p.2)
  have hg : Measurable g := measurable_fst.prodMk ((hshift.comp measurable_fst).add measurable_snd)
  rw [shiftExtendMeasure_def]
  change ((μ.prod ν).map g).map Prod.fst = μ
  rw [Measure.map_map measurable_fst hg]
  have hcomp : Prod.fst ∘ g = Prod.fst := rfl
  rw [hcomp]
  exact (measurePreserving_fst (μ := μ) (ν := ν)).map_eq

/-- For an $\sigma$-finite noise law $\nu$ and measurable `shift : A → B`, `shiftExtendMeasure`
coincides with `adaptiveGraphMeasure` for the translated kernel $a \mapsto (\mathrm{shift}(a) +
\cdot)_* \nu$. -/
theorem shiftExtendMeasure_eq_adaptiveGraphMeasure {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Add B] [MeasurableAdd₂ B]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    {shift : A → B} (hshift : Measurable shift) :
    shiftExtendMeasure μ ν shift =
      adaptiveGraphMeasure μ (fun a ↦ ν.map fun b ↦ shift a + b) := by
  let g : A × B → A × B := fun p ↦ (p.1, shift p.1 + p.2)
  have hg : Measurable g := measurable_fst.prodMk ((hshift.comp measurable_fst).add measurable_snd)
  have hker_meas : Measurable (fun a : A ↦ (ν.map fun b ↦ shift a + b).map fun b ↦ (a, b)) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hval : (fun a : A ↦ ((ν.map fun b ↦ shift a + b).map fun b ↦ (a, b)) E) =
        fun a : A ↦ ν (Prod.mk a ⁻¹' (g ⁻¹' E)) := by
      funext a
      rw [Measure.map_apply (measurable_prodMk_left (x := a)) hE,
        Measure.map_apply (measurable_const_add (shift a))
          (hE.preimage (measurable_prodMk_left (x := a)))]
      rfl
    rw [hval]
    exact measurable_measure_prodMk_left (hg hE)
  ext E hE
  rw [shiftExtendMeasure_def, adaptiveGraphMeasure_def]
  change ((μ.prod ν).map g) E = (μ.bind fun a ↦ (ν.map fun b ↦ shift a + b).map fun b ↦ (a, b)) E
  rw [Measure.map_apply hg hE, Measure.prod_apply (hg hE),
    Measure.bind_apply hE hker_meas.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (measurable_prodMk_left (x := a)) hE,
    Measure.map_apply (measurable_const_add (shift a))
      (hE.preimage (measurable_prodMk_left (x := a)))]
  rfl

private lemma shiftExtendMeasure_le_smul {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Add B] [MeasurableAdd₂ B]
    {μ₁ μ₂ : Measure A} {ν : Measure B} [SFinite ν] {shift₁ shift₂ : A → B}
    (hshift₁ : Measurable shift₁) (hshift₂ : Measurable shift₂) {ε₁ ε₂ : ℝ}
    (hμ : InformationTheory.IsApproxIndistinguishable ε₁ 0 μ₁ μ₂)
    (hν : ∀ a : A, InformationTheory.IsApproxIndistinguishable ε₂ 0
      (ν.map fun b ↦ shift₁ a + b) (ν.map fun b ↦ shift₂ a + b)) :
    shiftExtendMeasure μ₁ ν shift₁ ≤
      ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • shiftExtendMeasure μ₂ ν shift₂ := by
  let g₁ : A × B → A × B := fun p ↦ (p.1, shift₁ p.1 + p.2)
  let g₂ : A × B → A × B := fun p ↦ (p.1, shift₂ p.1 + p.2)
  have hg₁ : Measurable g₁ :=
    measurable_fst.prodMk ((hshift₁.comp measurable_fst).add measurable_snd)
  have hg₂ : Measurable g₂ :=
    measurable_fst.prodMk ((hshift₂.comp measurable_fst).add measurable_snd)
  rw [Measure.le_iff]
  intro E hE
  rw [shiftExtendMeasure_def, shiftExtendMeasure_def]
  change ((μ₁.prod ν).map g₁) E ≤ (ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • (μ₂.prod ν).map g₂) E
  rw [Measure.map_apply hg₁ hE, Measure.prod_apply (hg₁ hE)]
  have hpt : ∀ a : A, ν (Prod.mk a ⁻¹' (g₁ ⁻¹' E)) ≤
      ENNReal.ofReal (Real.exp ε₂) * ν (Prod.mk a ⁻¹' (g₂ ⁻¹' E)) := by
    intro a
    have hEa : MeasurableSet (Prod.mk a ⁻¹' E) := hE.preimage measurable_prodMk_left
    have hmap₁ : (ν.map fun b ↦ shift₁ a + b) (Prod.mk a ⁻¹' E) =
        ν (Prod.mk a ⁻¹' (g₁ ⁻¹' E)) :=
      Measure.map_apply (measurable_const_add (shift₁ a)) hEa
    have hmap₂ : (ν.map fun b ↦ shift₂ a + b) (Prod.mk a ⁻¹' E) =
        ν (Prod.mk a ⁻¹' (g₂ ⁻¹' E)) :=
      Measure.map_apply (measurable_const_add (shift₂ a)) hEa
    rw [← hmap₁, ← hmap₂]
    simpa [smul_apply, smul_eq_mul] using (hν a).le_smul (Prod.mk a ⁻¹' E)
  calc
    (∫⁻ a, ν (Prod.mk a ⁻¹' (g₁ ⁻¹' E)) ∂μ₁)
        ≤ ∫⁻ a, ENNReal.ofReal (Real.exp ε₂) * ν (Prod.mk a ⁻¹' (g₂ ⁻¹' E)) ∂μ₁ :=
      lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp ε₂) * ∫⁻ a, ν (Prod.mk a ⁻¹' (g₂ ⁻¹' E)) ∂μ₁ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp ε₂) *
          ∫⁻ a, ν (Prod.mk a ⁻¹' (g₂ ⁻¹' E)) ∂(ENNReal.ofReal (Real.exp ε₁) • μ₂) :=
      mul_le_mul_of_nonneg_left (lintegral_mono' hμ.le_smul le_rfl) (by positivity)
    _ = (ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂)) *
          ∫⁻ a, ν (Prod.mk a ⁻¹' (g₂ ⁻¹' E)) ∂μ₂ := by
      rw [lintegral_smul_measure, smul_eq_mul]
      ring
    _ = (ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • (μ₂.prod ν).map g₂) E := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add,
        smul_apply, smul_eq_mul, Measure.map_apply hg₂ hE, Measure.prod_apply (hg₂ hE)]

/-- Adaptive sequential privacy composition for `shiftExtendMeasure`: if prior transcript laws
satisfy $\mu_1 \approx_{\varepsilon_1, 0} \mu_2$ and, conditioned on every prior transcript $a$,
the shifted noise laws satisfy $(\mathrm{shift}_1(a) + \cdot)_* \nu \approx_{\varepsilon_2, 0}
(\mathrm{shift}_2(a) + \cdot)_* \nu$, then the extended transcript laws are pure
$(\varepsilon_1 + \varepsilon_2, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_shiftExtendMeasure {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Add B] [MeasurableAdd₂ B]
    {μ₁ μ₂ : Measure A} {ν : Measure B} [IsFiniteMeasure ν]
    {shift₁ shift₂ : A → B} (hshift₁ : Measurable shift₁) (hshift₂ : Measurable shift₂)
    {ε₁ ε₂ : ℝ}
    (hμ : InformationTheory.IsApproxIndistinguishable ε₁ 0 μ₁ μ₂)
    (hν : ∀ a : A, InformationTheory.IsApproxIndistinguishable ε₂ 0
      (ν.map fun b ↦ shift₁ a + b) (ν.map fun b ↦ shift₂ a + b)) :
    InformationTheory.IsApproxIndistinguishable (ε₁ + ε₂) 0
      (shiftExtendMeasure μ₁ ν shift₁) (shiftExtendMeasure μ₂ ν shift₂) := by
  have _ : IsFiniteMeasure μ₁ := hμ.isFiniteMeasure_left
  have _ : IsFiniteMeasure μ₂ := hμ.isFiniteMeasure_right
  have h12 := shiftExtendMeasure_le_smul hshift₁ hshift₂ hμ hν
  have h21 := shiftExtendMeasure_le_smul hshift₂ hshift₁ hμ.symm fun a ↦ (hν a).symm
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE
  have hleft := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (shiftExtendMeasure μ₂ ν shift₂) E))
    (h12 E)
  have hright := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (shiftExtendMeasure μ₁ ν shift₁) E))
    (h21 E)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ← measureReal_def] at hleft hright
  exact (InformationTheory.approxIndistinguishableReal_iff _ _ _ _).mpr
    ⟨by simpa using hleft, by simpa using hright⟩

/-- Joint measure on `Bool × Ω` induced by a uniform $(1/2, 1/2)$ binary prior over two candidate
observation laws $\mu_1$ (`true`) and $\mu_2$ (`false`). -/
def jointPriorObs {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) : Measure (Bool × Ω) :=
  (2⁻¹ : ℝ≥0∞) • ((Measure.dirac true).prod μ₁ + (Measure.dirac false).prod μ₂)

lemma jointPriorObs_def {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) :
    jointPriorObs μ₁ μ₂ =
      (2⁻¹ : ℝ≥0∞) • ((Measure.dirac true).prod μ₁ + (Measure.dirac false).prod μ₂) := by rfl

instance isFiniteMeasure_jointPriorObs {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    IsFiniteMeasure (jointPriorObs μ₁ μ₂) := by
  refine ⟨?_⟩
  rw [jointPriorObs_def, smul_apply, add_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp)
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)

/-- When $\mu_1$ and $\mu_2$ are probability measures, `jointPriorObs μ₁ μ₂` is a probability
measure on `Bool × Ω`. -/
instance isProbabilityMeasure_jointPriorObs {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (jointPriorObs μ₁ μ₂) := by
  refine ⟨?_⟩
  rw [jointPriorObs_def, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

@[simp, grind =]
lemma jointPriorObs_true_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂] (E : Set Ω) :
    jointPriorObs μ₁ μ₂ ({true} ×ˢ E) = (2⁻¹ : ℝ≥0∞) * μ₁ E := by
  rw [jointPriorObs_def, smul_apply, add_apply, Measure.prod_prod, Measure.prod_prod]
  simp [smul_eq_mul]

@[simp, grind =]
lemma jointPriorObs_false_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂] (E : Set Ω) :
    jointPriorObs μ₁ μ₂ ({false} ×ˢ E) = (2⁻¹ : ℝ≥0∞) * μ₂ E := by
  rw [jointPriorObs_def, smul_apply, add_apply, Measure.prod_prod, Measure.prod_prod]
  simp [smul_eq_mul]

@[grind =]
lemma jointPriorObs_univ_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂] (E : Set Ω) :
    jointPriorObs μ₁ μ₂ (Set.univ ×ˢ E) = (2⁻¹ : ℝ≥0∞) * (μ₁ E + μ₂ E) := by
  rw [jointPriorObs_def, smul_apply, add_apply, Measure.prod_prod, Measure.prod_prod]
  simp [smul_eq_mul]

@[simp, grind =]
lemma jointPriorObs_real_true_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (E : Set Ω) :
    (jointPriorObs μ₁ μ₂).real ({true} ×ˢ E) = 2⁻¹ * μ₁.real E := by
  simp [measureReal_def]

@[simp, grind =]
lemma jointPriorObs_real_false_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (E : Set Ω) :
    (jointPriorObs μ₁ μ₂).real ({false} ×ˢ E) = 2⁻¹ * μ₂.real E := by
  simp [measureReal_def]

@[grind =]
lemma jointPriorObs_real_univ_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (E : Set Ω) :
    (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) = 2⁻¹ * (μ₁.real E + μ₂.real E) := by
  rw [measureReal_def, jointPriorObs_univ_prod, ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top μ₁ E) (measure_ne_top μ₂ E)]
  simp [measureReal_def]

/-- Joint event bound under `jointPriorObs`: pure $(\varepsilon, 0)$-indistinguishability between
$\mu_1$ and $\mu_2$ implies $\mathbb{P}(\mathrm{true}, E) \le e^\varepsilon
\mathbb{P}(\mathrm{false}, E)$ for every measurable observation event $E$. -/
theorem jointPriorObs_real_true_le_exp_mul_false {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ : Measure Ω} {ε : ℝ}
    (h : InformationTheory.IsApproxIndistinguishable ε 0 μ₁ μ₂)
    {E : Set Ω} (hE : MeasurableSet E) :
    (jointPriorObs μ₁ μ₂).real ({true} ×ˢ E) ≤
      Real.exp ε * (jointPriorObs μ₁ μ₂).real ({false} ×ˢ E) := by
  have _ : IsFiniteMeasure μ₁ := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure μ₂ := h.isFiniteMeasure_right
  rw [jointPriorObs_real_true_prod, jointPriorObs_real_false_prod]
  have hle : μ₁.real E ≤ Real.exp ε * μ₂.real E := by
    simpa using (h.approxIndistinguishableReal hE).1
  linarith

/-- Bayesian posterior probability $\mathbb{P}(b \mid E)$ of binary hypothesis
$b \in \{\mathrm{true}, \mathrm{false}\}$ given observation event $E \subseteq \Omega$ under
`jointPriorObs μ₁ μ₂`. -/
def posteriorProb {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) (b : Bool) (E : Set Ω) : ℝ :=
  (jointPriorObs μ₁ μ₂).real ({b} ×ˢ E) / (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E)

lemma posteriorProb_def {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) (b : Bool) (E : Set Ω) :
    posteriorProb μ₁ μ₂ b E =
      (jointPriorObs μ₁ μ₂).real ({b} ×ˢ E) /
        (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) := by rfl

/-- For any observation event $E$ of nonzero marginal probability under `jointPriorObs μ₁ μ₂`, the
two posterior hypothesis probabilities sum to $1$. -/
theorem posteriorProb_add_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ : Measure Ω} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {E : Set Ω}
    (hpos : (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) ≠ 0) :
    posteriorProb μ₁ μ₂ true E + posteriorProb μ₁ μ₂ false E = 1 := by
  rw [posteriorProb_def, posteriorProb_def, ← add_div]
  have hsum : (jointPriorObs μ₁ μ₂).real ({true} ×ˢ E) +
      (jointPriorObs μ₁ μ₂).real ({false} ×ˢ E) =
      (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) := by
    rw [jointPriorObs_real_true_prod, jointPriorObs_real_false_prod,
      jointPriorObs_real_univ_prod]
    ring
  rw [hsum, div_self hpos]

/-- Under pure $(\varepsilon, 0)$-indistinguishability, every measurable observation event $E$ of
nonzero marginal probability has strictly positive posterior probability under both hypotheses. -/
theorem posteriorProb_pos_of_isApproxIndistinguishable {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ : Measure Ω} {ε : ℝ}
    (h : InformationTheory.IsApproxIndistinguishable ε 0 μ₁ μ₂)
    {E : Set Ω} (hE : MeasurableSet E)
    (hpos : (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) ≠ 0) (b : Bool) :
    0 < posteriorProb μ₁ μ₂ b E := by
  have _ : IsFiniteMeasure μ₁ := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure μ₂ := h.isFiniteMeasure_right
  have hden_pos : 0 < (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) :=
    lt_of_le_of_ne measureReal_nonneg hpos.symm
  have hsum_pos : 0 < μ₁.real E + μ₂.real E := by
    rw [jointPriorObs_real_univ_prod] at hden_pos
    linarith
  have h12 : μ₁.real E ≤ Real.exp ε * μ₂.real E := by
    simpa using (h.approxIndistinguishableReal hE).1
  have h21 : μ₂.real E ≤ Real.exp ε * μ₁.real E := by
    simpa using (h.approxIndistinguishableReal hE).2
  rw [posteriorProb_def]
  cases b with
  | false =>
    rw [jointPriorObs_real_false_prod]
    have hμ₂ : 0 < μ₂.real E := by
      by_contra hle
      have h0 : μ₂.real E = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      rw [h0, mul_zero] at h12
      linarith
    exact div_pos (by positivity) hden_pos
  | true =>
    rw [jointPriorObs_real_true_prod]
    have hμ₁ : 0 < μ₁.real E := by
      by_contra hle
      have h0 : μ₁.real E = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      rw [h0, mul_zero] at h21
      linarith
    exact div_pos (by positivity) hden_pos

/-- Bayes odds-ratio identity under a uniform binary prior: for any event $E$ of nonzero marginal
probability, $\frac{\mathbb{P}(\mathrm{true} \mid E)}{\mathbb{P}(\mathrm{false} \mid E)} =
\frac{\mu_1(E)}{\mu_2(E)}$ and is bounded above by $e^\varepsilon$ whenever
$\mu_1 \approx_{\varepsilon, 0} \mu_2$. -/
theorem posteriorProb_div_le_exp_of_isApproxIndistinguishable {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ : Measure Ω} {ε : ℝ}
    (h : InformationTheory.IsApproxIndistinguishable ε 0 μ₁ μ₂)
    {E : Set Ω} (hE : MeasurableSet E)
    (hpos : (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) ≠ 0) :
    posteriorProb μ₁ μ₂ true E / posteriorProb μ₁ μ₂ false E ≤ Real.exp ε := by
  have _ : IsFiniteMeasure μ₁ := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure μ₂ := h.isFiniteMeasure_right
  have hfalse_pos : 0 < posteriorProb μ₁ μ₂ false E :=
    posteriorProb_pos_of_isApproxIndistinguishable h hE hpos false
  have hμ₂_pos : 0 < μ₂.real E := by
    rw [posteriorProb_def, jointPriorObs_real_false_prod] at hfalse_pos
    have hden_pos : 0 < (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) :=
      lt_of_le_of_ne measureReal_nonneg hpos.symm
    have hnum_pos : 0 < 2⁻¹ * μ₂.real E := (div_pos_iff_of_pos_right hden_pos).mp hfalse_pos
    linarith
  have hratio : posteriorProb μ₁ μ₂ true E / posteriorProb μ₁ μ₂ false E =
      μ₁.real E / μ₂.real E := by
    rw [posteriorProb_def, posteriorProb_def, div_div_div_cancel_right₀ hpos,
      jointPriorObs_real_true_prod, jointPriorObs_real_false_prod,
      mul_div_mul_left _ _ (by norm_num)]
  rw [hratio, div_le_iff₀ hμ₂_pos]
  simpa using (h.approxIndistinguishableReal hE).1

/-- Bayesian posterior differential privacy: if two observation laws satisfy
$\mu_1 \approx_{\varepsilon, 0} \mu_2$, then for every measurable observation event $E$ of nonzero
marginal probability under the uniform binary prior `jointPriorObs μ₁ μ₂`, the posterior hypothesis
probabilities satisfy $\mathbb{P}(\mathrm{true} \mid E) \le e^\varepsilon \mathbb{P}(\mathrm{false}
\mid E)$. -/
theorem posterior_prob_le_of_isApproxIndistinguishable {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ : Measure Ω} {ε : ℝ}
    (h : InformationTheory.IsApproxIndistinguishable ε 0 μ₁ μ₂)
    {E : Set Ω} (hE : MeasurableSet E)
    (hpos : (jointPriorObs μ₁ μ₂).real (Set.univ ×ˢ E) ≠ 0) :
    posteriorProb μ₁ μ₂ true E ≤ Real.exp ε * posteriorProb μ₁ μ₂ false E :=
  (div_le_iff₀ (posteriorProb_pos_of_isApproxIndistinguishable h hE hpos false)).mp
    (posteriorProb_div_le_exp_of_isApproxIndistinguishable h hE hpos)

end AdaptiveCompositionAndPosterior

end Papers.arxiv_2511_02283

end
