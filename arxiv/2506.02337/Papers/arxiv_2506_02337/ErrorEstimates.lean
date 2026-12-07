module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrienne M. Propp, Jonas A. Actor, Elise
   Walker, Houman Owhadi, Nathaniel Trask, Daniel M. Tartakovsky, "Discovery of Probabilistic
   Dirichlet-to-Neumann Maps on Graphs", arXiv:2506.02337 (v2),
   https://arxiv.org/abs/2506.02337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2506_02337.OptimalRecovery

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Process Posterior Error Estimates

This module formalizes the a-priori mean-squared error (MSE) and high-probability pointwise
absolute error bounds in Section 3.5 (`\label{sec:error}`, Theorem 2 / `\label{lem:error}`) of
Propp et al., *Discovery of Probabilistic Dirichlet-to-Neumann Maps on Graphs*
(`arXiv:2506.02337v2`).

## Main declarations

- `gpWeights` and `gpRegressor`: GP posterior mean weight vector
  `φ(x) = [K(X, X) + σ_ε² I]⁻¹ K(X, x)` and posterior mean regressor `f̂(x) = φ(x)ᵀ Y`.
- `gpCondVarSq` and `gpCondStd`: GP posterior conditional variance
  `σ(x)² = K(x, x) - K(x, X) [K(X, X) + σ_ε² I]⁻¹ K(X, x) ≥ 0` and standard deviation `σ(x)`.
- `abs_gpDetError_le` and `gpDetError_sq_le`: deterministic RKHS residual bounds
  `|e_det(x)| ≤ σ(x) ‖f‖_{H_K}` and `e_det(x)² ≤ σ(x)² ‖f‖_{H_K}²`.
- `lem_error_mse`: mean-squared error bound
  `MSE(x) ≤ σ(x)² ‖f‖_{H_K}² + σ_ε² ‖K(x, X) [K(X, X) + σ_ε² I]⁻¹‖₂²`.
- `lem_error_high_prob`: high-probability pointwise absolute error bound
  `|f(x) - f̂(x)| ≤ σ(x) ‖f‖_{H_K} + σ_ε ‖K(x, X) [K(X, X) + σ_ε² I]⁻¹‖₂ √(2 log(2 / δ))`
  holding with probability at least `1 - δ`.

## Source correspondence

- `computation.tex:125-135` and `computation.tex:136-214` (Theorem 2 / `\label{lem:error}`,
  Equation 26, MSE bound): `gpCondVarSq`, `gpCondStd`, `abs_gpDetError_le`, and `lem_error_mse`.
- `computation.tex:130-134` and `computation.tex:216-233` (Theorem 2 / `\label{lem:error}`,
  Equation 27, high-probability error bound): `lem_error_high_prob`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02337

open scoped Matrix ENNReal NNReal
open MeasureTheory ProbabilityTheory

section DeterministicDecomposition

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- GP posterior weight vector `φ(x) = [K(X, X) + σ_ε² I]⁻¹ K(X, x)` (`computation.tex:155`). -/
noncomputable def gpWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (x : X) : ι → ℝ :=
  (regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x

/-- GP posterior mean prediction `f̂(x) = φ(x)ᵀ Y = ∑ i, φ_i(x) y_i`
(`computation.tex:141, 151`). -/
noncomputable def gpRegressor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (ys : ι → ℝ) (σsq : ℝ) (x : X) : ℝ :=
  dotProduct (gpWeights H xs σsq x) ys

/-- Conditional posterior variance `σ(x)² = K(x, x) - K(x, X) [K(X, X) + σ_ε² I]⁻¹ K(X, x)`
(`computation.tex:130`). -/
noncomputable def gpCondVarSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (x : X) : ℝ :=
  scalarKernel H x x - dotProduct (kernelCrossVec H xs x) (gpWeights H xs σsq x)

/-- Conditional posterior standard deviation `σ(x) = √(σ(x)²)` (`computation.tex:132, 201`). -/
noncomputable def gpCondStd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (x : X) : ℝ :=
  Real.sqrt (gpCondVarSq H xs σsq x)

/-- Deterministic approximation error `e_det(x) = f(x) - ∑ i, φ_i(x) f(x_i)`
(`computation.tex:160`). -/
noncomputable def gpDetError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (f : H) (x : X) : ℝ :=
  f x - dotProduct (gpWeights H xs σsq x) (fun i ↦ f (xs i))

/-- Residual RKHS element `r_x = K(x, ·) - K(·, X) [K(X, X) + σ_ε² I]⁻¹ K(X, x) ∈ H_K`
(`computation.tex:181`). -/
noncomputable def gpDetResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (x : X) : H :=
  scalarKerFun H x - posteriorKernelSection H xs σsq x

/-- Reproducing-property representation `e_det(x) = ⟪f, r_x⟫_{H_K}` (`computation.tex:175`). -/
theorem gpDetError_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (f : H) (x : X) :
    gpDetError H xs σsq f x = inner ℝ f (gpDetResidual H xs σsq x) := by
  simp only [gpDetError, gpDetResidual, posteriorKernelSection_def, inner_sub_right,
    inner_scalarKerFun, inner_kernelExpansion_right, gpWeights, dotProduct]

/-- Residual norm bound `‖r_x‖_{H_K}² ≤ σ(x)²` (`computation.tex:183-195`). -/
theorem norm_gpDetResidual_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) (x : X) :
    ‖gpDetResidual H xs σsq x‖ ^ 2 ≤ gpCondVarSq H xs σsq x := by
  have hlem := lem_reproducing_property_example H xs hσ x
  have hinner :
      inner ℝ (scalarKerFun H x) (posteriorKernelSection H xs σsq x) =
        dotProduct (kernelCrossVec H xs x) (gpWeights H xs σsq x) := by
    simp only [posteriorKernelSection_def, inner_kernelExpansion_right, gpWeights, dotProduct,
      kernelCrossVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← scalarKernel_apply, mul_comm]
  have hself : inner ℝ (scalarKerFun H x) (scalarKerFun H x) = scalarKernel H x x := by
    rw [scalarKerFun_inner, scalarKernel_apply]
  have hexp :
      ‖gpDetResidual H xs σsq x‖ ^ 2 =
        scalarKernel H x x -
          2 * dotProduct (kernelCrossVec H xs x) (gpWeights H xs σsq x) +
          ‖posteriorKernelSection H xs σsq x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (gpDetResidual H xs σsq x), gpDetResidual,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (scalarKerFun H x) (posteriorKernelSection H xs σsq x),
      real_inner_self_eq_norm_sq (posteriorKernelSection H xs σsq x), hinner, hself]
    ring
  rw [hexp, gpCondVarSq]
  have hgw : gpWeights H xs σsq x =
      (regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x := rfl
  rw [← hgw] at hlem
  linarith

/-- Nonnegativity of the conditional posterior variance `σ(x)² ≥ 0` (`computation.tex:195-201`). -/
theorem gpCondVarSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) (x : X) :
    0 ≤ gpCondVarSq H xs σsq x :=
  le_trans (sq_nonneg _) (norm_gpDetResidual_sq_le H xs hσ x)

/-- Deterministic absolute error bound `|e_det(x)| ≤ σ(x) ‖f‖_{H_K}` (`computation.tex:199`). -/
theorem abs_gpDetError_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) (f : H) (x : X) :
    |gpDetError H xs σsq f x| ≤ gpCondStd H xs σsq x * ‖f‖ := by
  rw [gpDetError_eq_inner]
  have hcs : |inner ℝ f (gpDetResidual H xs σsq x)| ≤ ‖f‖ * ‖gpDetResidual H xs σsq x‖ :=
    abs_real_inner_le_norm f (gpDetResidual H xs σsq x)
  have hnorm : ‖gpDetResidual H xs σsq x‖ ≤ gpCondStd H xs σsq x := by
    rw [gpCondStd, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_gpDetResidual_sq_le H xs hσ x)
  nlinarith [norm_nonneg f]

/-- Squared deterministic error bound `e_det(x)² ≤ σ(x)² ‖f‖_{H_K}²` (`computation.tex:128`). -/
theorem gpDetError_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) (f : H) (x : X) :
    gpDetError H xs σsq f x ^ 2 ≤ gpCondVarSq H xs σsq x * ‖f‖ ^ 2 := by
  have habs := abs_gpDetError_le H xs hσ f x
  have hsq : gpDetError H xs σsq f x ^ 2 ≤ (gpCondStd H xs σsq x * ‖f‖) ^ 2 := by
    nlinarith [abs_nonneg (gpDetError H xs σsq f x), sq_abs (gpDetError H xs σsq f x)]
  rw [mul_pow, gpCondStd, Real.sq_sqrt (gpCondVarSq_nonneg H xs hσ x)] at hsq
  exact hsq

/-- Pointwise error decomposition `f(x) - f̂(x) = e_det(x) - e_noise(x)` (`computation.tex:161`). -/
theorem sub_gpRegressor_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (f : H) (eps : ι → ℝ) (x : X) :
    f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i) σsq x =
      gpDetError H xs σsq f x - dotProduct (gpWeights H xs σsq x) eps := by
  simp only [gpRegressor, gpDetError, dotProduct, mul_add, Finset.sum_add_distrib]
  ring

end DeterministicDecomposition

section MSEBound

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- **Theorem 2, Part 1 (`computation.tex:125-129`, Equation 26)**:
For uncorrelated centered noise `ε_1, …, ε_N` with variance `σ_ε² = σsq > 0`, the mean squared
error `MSE(x) = 𝔼[(f(x) - f̂(x))²]` at any `x ∈ X` satisfies
`MSE(x) ≤ σ(x)² ‖f‖_{H_K}² + σ_ε² ‖K(x, X) [K(X, X) + σ_ε² I]⁻¹‖₂²`. -/
theorem lem_error_mse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) (f : H) (x : X)
    (eps : ι → Ω₀ → ℝ)
    (hmem : ∀ i : ι, MemLp (eps i) 2 P)
    (hmean : ∀ i : ι, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i : ι, ∫ ω, eps i ω ^ 2 ∂P = σsq)
    (huncorr : ∀ i j : ι, i ≠ j → ∫ ω, eps i ω * eps j ω ∂P = 0) :
    ∫ ω, (f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x) ^ 2 ∂P ≤
      gpCondVarSq H xs σsq x * ‖f‖ ^ 2 +
        σsq * ∑ i : ι, gpWeights H xs σsq x i ^ 2 := by
  let w : ι → ℝ := gpWeights H xs σsq x
  let d : ℝ := gpDetError H xs σsq f x
  have heq_fn :
      (fun ω ↦ (f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x) ^ 2) =
      fun ω ↦ d ^ 2 - 2 * d * (∑ i : ι, w i * eps i ω) + (∑ i : ι, w i * eps i ω) ^ 2 := by
    ext ω
    rw [sub_gpRegressor_eq]
    dsimp only [d, w, dotProduct]
    ring
  have hint1 : Integrable (fun ω ↦ ∑ i : ι, w i * eps i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((hmem i).integrable one_le_two).const_mul (w i)
  have hint_prod : ∀ i j : ι, Integrable (fun ω ↦ (w i * eps i ω) * (w j * eps j ω)) P := by
    intro i j
    have hij := MemLp.integrable_mul (hmem i) (hmem j)
    have hrew : (fun ω ↦ (w i * eps i ω) * (w j * eps j ω)) =
        fun ω ↦ (w i * w j) * (eps i ω * eps j ω) := by
      ext ω
      ring
    rw [hrew]
    exact hij.const_mul (w i * w j)
  have hint2 : Integrable (fun ω ↦ (∑ i : ι, w i * eps i ω) ^ 2) P := by
    have hsq : (fun ω ↦ (∑ i : ι, w i * eps i ω) ^ 2) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, (w i * eps i ω) * (w j * eps j ω) := by
      ext ω
      rw [sq, Finset.sum_mul_sum]
    rw [hsq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j
  have hmean_noise : ∫ ω, (∑ i : ι, w i * eps i ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hmem i).integrable one_le_two).const_mul (w i)]
    simp [integral_const_mul, hmean]
  have hvar_noise : ∫ ω, (∑ i : ι, w i * eps i ω) ^ 2 ∂P = σsq * ∑ i : ι, w i ^ 2 := by
    have hsq : (fun ω ↦ (∑ i : ι, w i * eps i ω) ^ 2) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, (w i * eps i ω) * (w j * eps j ω) := by
      ext ω
      rw [sq, Finset.sum_mul_sum]
    have hterm : ∀ i j : ι,
        (∫ ω, (w i * eps i ω) * (w j * eps j ω) ∂P) = if j = i then w i ^ 2 * σsq else 0 := by
      intro i j
      have hrew : (fun ω ↦ (w i * eps i ω) * (w j * eps j ω)) =
          fun ω ↦ (w i * w j) * (eps i ω * eps j ω) := by
        ext ω
        ring
      rw [hrew, integral_const_mul]
      by_cases hij : j = i
      · subst hij
        simp_rw [← sq]
        rw [hvar j]
        simp only [↓reduceIte]
      · simp [huncorr i j (Ne.symm hij), hij]
    calc
      ∫ ω, (∑ i : ι, w i * eps i ω) ^ 2 ∂P =
          ∫ ω, ∑ i : ι, ∑ j : ι, (w i * eps i ω) * (w j * eps j ω) ∂P := by rw [hsq]
      _ = ∑ i : ι, ∫ ω, ∑ j : ι, (w i * eps i ω) * (w j * eps j ω) ∂P :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j
      _ = ∑ i : ι, ∑ j : ι, ∫ ω, (w i * eps i ω) * (w j * eps j ω) ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j
      _ = ∑ i : ι, ∑ j : ι, (if j = i then w i ^ 2 * σsq else 0) := by
          simp_rw [hterm]
      _ = σsq * ∑ i : ι, w i ^ 2 := by
          simp [Finset.sum_ite_eq', ← Finset.mul_sum, mul_comm]
  have hint_sub : Integrable (fun ω ↦ d ^ 2 - 2 * d * ∑ i : ι, w i * eps i ω) P :=
    (integrable_const (d ^ 2)).sub (hint1.const_mul (2 * d))
  rw [heq_fn, integral_add hint_sub hint2,
    integral_sub (integrable_const (d ^ 2)) (hint1.const_mul (2 * d)), integral_const,
    probReal_univ, one_smul, integral_const_mul, hmean_noise, hvar_noise]
  have hdet_sq := gpDetError_sq_le H xs hσ f x
  dsimp only [d, w] at hdet_sq ⊢
  linarith

end MSEBound

section HighProbabilityBound

private lemma gaussianReal_abs_ge_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {z : ℝ | t ≤ |z|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_pos
  let s : ℝ := t / (v : ℝ)
  have hs : 0 ≤ s := div_nonneg ht (le_of_lt hv_pos)
  have hpos_tail :
      (gaussianReal 0 v).real {z : ℝ | t ≤ z} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
    have hcgf := measure_ge_le_exp_cgf (X := id) (μ := gaussianReal 0 v) t hs
      (integrable_exp_mul_gaussianReal s)
    have hcgf_val : cgf id (gaussianReal 0 v) s = t ^ 2 / (2 * (v : ℝ)) := by
      rw [cgf_gaussianReal HasLaw.id]
      dsimp only [s]
      field_simp [hv_ne]
      ring
    rw [hcgf_val] at hcgf
    refine le_trans hcgf (le_of_eq ?_)
    congr 1
    dsimp only [s]
    field_simp [hv_ne]
    ring
  have hneg_tail :
      (gaussianReal 0 v).real {z : ℝ | t ≤ -z} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
    have hmap : (gaussianReal 0 v).map (fun z : ℝ ↦ -z) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    have hmeas_eq :
        (gaussianReal 0 v).real {z : ℝ | t ≤ -z} = (gaussianReal 0 v).real {z : ℝ | t ≤ z} := by
      calc
        (gaussianReal 0 v).real {z : ℝ | t ≤ -z} =
            ((gaussianReal 0 v).map (fun z : ℝ ↦ -z)).real (Set.Ici t) := by
          rw [map_measureReal_apply (f := fun z : ℝ ↦ -z) measurable_neg measurableSet_Ici]
          rfl
        _ = (gaussianReal 0 v).real {z : ℝ | t ≤ z} := by
          rw [hmap]
          rfl
    rw [hmeas_eq]
    exact hpos_tail
  have hsub : {z : ℝ | t ≤ |z|} ⊆ {z : ℝ | t ≤ z} ∪ {z : ℝ | t ≤ -z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rcases le_or_gt 0 z with hz0 | hz0
    · left
      rwa [abs_of_nonneg hz0] at hz
    · right
      rwa [abs_of_neg hz0] at hz
  calc
    (gaussianReal 0 v).real {z : ℝ | t ≤ |z|} ≤
        (gaussianReal 0 v).real ({z : ℝ | t ≤ z} ∪ {z : ℝ | t ≤ -z}) :=
      measureReal_mono hsub
    _ ≤ (gaussianReal 0 v).real {z : ℝ | t ≤ z} + (gaussianReal 0 v).real {z : ℝ | t ≤ -z} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by linarith

private lemma hasLaw_finset_sum_gaussianReal {ι : Type*}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {v : ℝ≥0} {eps : ι → Ω₀ → ℝ}
    (hindep : iIndepFun eps P)
    (hlaw : ∀ i : ι, HasLaw (eps i) (gaussianReal 0 v) P)
    (w : ι → ℝ) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, w i * eps i ω)
      (gaussianReal 0 (∑ i ∈ s, ⟨w i ^ 2, sq_nonneg _⟩ * v)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_law :
        HasLaw (fun ω ↦ w a * eps a ω) (gaussianReal 0 (⟨w a ^ 2, sq_nonneg _⟩ * v)) P := by
      have h := gaussianReal_const_mul (hlaw a) (w a)
      rw [mul_zero] at h
      exact h
    have hindep_step : IndepFun (fun ω ↦ w a * eps a ω) (fun ω ↦ ∑ i ∈ s, w i * eps i ω) P := by
      have hfin := hindep.indepFun_finset₀ {a} s (Finset.disjoint_singleton_left.mpr ha)
        (fun i ↦ (hlaw i).aemeasurable)
      have h1 :
          Measurable (fun g : ({a} : Finset ι) → ℝ ↦ w a * g ⟨a, Finset.mem_singleton_self a⟩) :=
        measurable_const.mul (measurable_pi_apply _)
      have h2 : Measurable (fun g : s → ℝ ↦ ∑ i : s, w i.1 * g i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
      have hcomp := hfin.comp h1 h2
      have hatt :
          ((fun g : s → ℝ ↦ ∑ i : s, w i.1 * g i) ∘ fun ω (i : s) ↦ eps i.1 ω) =
            fun ω ↦ ∑ i ∈ s, w i * eps i ω := by
        ext ω
        simp only [Function.comp_def]
        exact Finset.sum_attach s (fun i ↦ w i * eps i ω)
      rwa [hatt] at hcomp
    have hsum_law := gaussianReal_add_gaussianReal_of_indepFun hindep_step ha_law ih
    rw [add_zero] at hsum_law
    exact ⟨ha_law.aemeasurable.add ih.aemeasurable, hsum_law⟩

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- **Theorem 2, Part 2 (`computation.tex:130-135`, Equation 27)**:
For i.i.d. centered Gaussian observation noise `ε_i ~ 𝒩(0, σ_ε²)` (`σ_ε > 0`) and confidence
parameter `δ ∈ (0, 2]`, with probability at least `1 - δ` the pointwise error satisfies
`|f(x) - f̂(x)| ≤ σ(x) ‖f‖_{H_K} + σ_ε ‖K(x, X) [K(X, X) + σ_ε² I]⁻¹‖₂ √(2 log(2 / δ))`. -/
theorem lem_error_high_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (xs : ι → X) {σ_eps : ℝ} (hσ : 0 < σ_eps) (f : H) (x : X)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2)
    (eps : ι → Ω₀ → ℝ)
    (hindep : iIndepFun eps P)
    (hlaw : ∀ i : ι, HasLaw (eps i) (gaussianReal 0 ⟨σ_eps ^ 2, sq_nonneg _⟩) P) :
    1 - δ ≤
      P.real {ω | |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) (σ_eps ^ 2) x| ≤
        gpCondStd H xs (σ_eps ^ 2) x * ‖f‖ +
          σ_eps * Real.sqrt (∑ i : ι, gpWeights H xs (σ_eps ^ 2) x i ^ 2) *
            Real.sqrt (2 * Real.log (2 / δ))} := by
  let σsq : ℝ := σ_eps ^ 2
  have hσsq : 0 < σsq := sq_pos_of_pos hσ
  let w : ι → ℝ := gpWeights H xs σsq x
  let wNormSq : ℝ := ∑ i : ι, w i ^ 2
  have hwNormSq_nn : 0 ≤ wNormSq := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hlog_nn : 0 ≤ 2 * Real.log (2 / δ) := by
    have hratio : 1 ≤ 2 / δ := (one_le_div hδ_pos).mpr hδ_le
    exact mul_nonneg (by norm_num) (Real.log_nonneg hratio)
  let tNoise : ℝ := σ_eps * Real.sqrt wNormSq * Real.sqrt (2 * Real.log (2 / δ))
  have htNoise_nn : 0 ≤ tNoise := by positivity
  let bound : ℝ := gpCondStd H xs σsq x * ‖f‖ + tNoise
  let noise : Ω₀ → ℝ := fun ω ↦ ∑ i : ι, w i * eps i ω
  rcases eq_or_lt_of_le hwNormSq_nn with hw0 | hwpos
  · have hw_zero : ∀ i : ι, w i = 0 := by
      have hsq0 : ∀ i ∈ Finset.univ, w i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hw0.symm
      intro i
      exact sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i))
    have hall :
        {ω | |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x| ≤ bound} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [sub_gpRegressor_eq]
      have hdot0 : dotProduct w (fun i ↦ eps i ω) = 0 := by
        simp [dotProduct, hw_zero]
      rw [hdot0, sub_zero]
      have hdet := abs_gpDetError_le H xs hσsq f x
      dsimp only [bound]
      linarith
    change 1 - δ ≤ P.real {ω | |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x| ≤ bound}
    rw [hall, probReal_univ]
    linarith
  · have hnoise_law :
        HasLaw noise (gaussianReal 0 (∑ i : ι, ⟨w i ^ 2, sq_nonneg _⟩ * ⟨σsq, le_of_lt hσsq⟩)) P :=
      hasLaw_finset_sum_gaussianReal hindep hlaw w Finset.univ
    have hmeas_noise : AEMeasurable noise P := hnoise_law.aemeasurable
    have hset_eq_sub :
        {ω | bound < |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x|} =
          {ω | bound < |gpDetError H xs σsq f x - noise ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_gpRegressor_eq]
      rfl
    have hmeas_set :
        NullMeasurableSet {ω | bound < |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x|}
          P := by
      rw [hset_eq_sub]
      exact (aemeasurable_const.sub hmeas_noise).norm.nullMeasurable measurableSet_Ioi
    have hcompl :
        P.real {ω | |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x| ≤ bound} =
          1 - P.real {ω | bound < |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x|} := by
      have hset_eq :
          {ω | |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x| ≤ bound} =
            {ω | bound < |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x|}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      rw [hset_eq, probReal_compl_eq_one_sub₀ hmeas_set]
    have hsub :
        {ω | bound < |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x|} ⊆
          {ω | tNoise ≤ |noise ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [sub_gpRegressor_eq] at hω
      have htri : |gpDetError H xs σsq f x - dotProduct w (fun i ↦ eps i ω)| ≤
          |gpDetError H xs σsq f x| + |noise ω| := abs_sub _ _
      have hdet := abs_gpDetError_le H xs hσsq f x
      dsimp only [bound] at hω
      linarith
    have htail : P.real {ω | tNoise ≤ |noise ω|} ≤ δ := by
      let vTot : ℝ≥0 := ∑ i : ι, ⟨w i ^ 2, sq_nonneg _⟩ * ⟨σsq, le_of_lt hσsq⟩
      have hvTot_val : (vTot : ℝ) = wNormSq * σsq := by
        simp only [vTot, wNormSq, NNReal.coe_sum, Finset.sum_mul]
        rfl
      rw [hnoise_law.measureReal_eq (p := fun z : ℝ ↦ tNoise ≤ |z|)
        (measurableSet_le measurable_const measurable_norm)]
      change (gaussianReal 0 vTot).real {z : ℝ | tNoise ≤ |z|} ≤ δ
      have hvpos : 0 < vTot := by
        rw [← NNReal.coe_pos, hvTot_val]
        exact mul_pos hwpos hσsq
      have hbound := gaussianReal_abs_ge_le hvpos htNoise_nn
      have hexp_eq :
          2 * Real.exp (-tNoise ^ 2 / (2 * (vTot : ℝ))) = δ := by
        have hv_ne : (vTot : ℝ) ≠ 0 := ne_of_gt hvpos
        have ht_sq : tNoise ^ 2 = 2 * (vTot : ℝ) * Real.log (2 / δ) := by
          dsimp only [tNoise]
          rw [mul_pow, mul_pow, Real.sq_sqrt hwNormSq_nn, Real.sq_sqrt hlog_nn, hvTot_val]
          dsimp only [σsq]
          ring
        have hdiv : -tNoise ^ 2 / (2 * (vTot : ℝ)) = -Real.log (2 / δ) := by
          rw [ht_sq]
          field_simp [hv_ne]
        rw [hdiv, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ_pos)]
        field_simp [ne_of_gt hδ_pos]
      exact le_trans hbound (le_of_eq hexp_eq)
    have hmono :
        P.real {ω | bound < |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x|} ≤
          P.real {ω | tNoise ≤ |noise ω|} :=
      measureReal_mono hsub
    change 1 - δ ≤ P.real {ω | |f x - gpRegressor H xs (fun i ↦ f (xs i) + eps i ω) σsq x| ≤ bound}
    rw [hcompl]
    linarith

end HighProbabilityBound

end Papers.arxiv_2506_02337
