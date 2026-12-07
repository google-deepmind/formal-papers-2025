module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v2),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import Papers.arxiv_2510_05930.FlowMatching
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Optimal Carré du Champ Estimation, Rescaling, and Low-Rank Reduction

This module formalizes Section 3.2 (L271–297), Appendix E (`\label{section:cdc_optimality}`,
L898–985), and Appendix F (`\label{section:complexity}`, L986–996)
of `arXiv:2510.05930v2`:

1. **Variable-bandwidth kernel & carré du champ bridge (Section 3.2, L271–297)**:
   `varBandwidthWeight`, `diffKernelProb`, `localTransitionMeasure`, Markov kernels
   `rowStochasticKernel`, `diffTransitionKernel`, `discreteMarkovKernel`, `diffDiscreteKernel`,
   `markovOp` (`\ref{eq:markov_kernel}`), `localMean`, `localCdcMatrix`
   (`\ref{eq:optimal_covariance}`), `localCdcMatrix_eq_covMatrix`, and the exact carré du champ
   bridge (`two_mul_markovCarreDuChamp_coord_eq`,
   `two_mul_markovCarreDuChamp_discreteMarkovKernel_coord_eq`).
2. **Theorem 2 (`\label{optimalGM}`, L898–951) — Expected log-likelihood & KL minimization**:
   `gaussLogLik`, `expectedGaussLogLik`, `Matrix.logDetDiv` decomposition, mean optimality
   (`expectedGaussLogLik_le_mean`), joint optimality & uniqueness over `\mathbb{S}^d_{++}` under
   `(TauCeti.covMatrix P).PosDef` (`expectedGaussLogLik_le_optimal`, `_eq_optimal_iff`), KL
   minimization (`klDiv_multivariateGaussian_covMatrix_le_right`, `_right_iff`), and discrete
   `k`-NN counterexamples (`klDiv_finset_supported_eq_top_of_posDef`, `klDiv_two_atoms_eq_top`,
   `not_posDef_localCdcMatrix_of_card_le`, `counterexample_optimalGM_fin_two`).
3. **Rescaling heuristic (`\label{section:rescaling}`, L953–985) and `FlowMatching` bridge**:
   `expected_sq_norm_sub_eq_trace`, `cdcRescaleFactor` (`\ref{eq:cdc rescale constraint}`), exact
   eigenvalue bounds (`cdcRescale_eigenvalue_le`, `cdcRescale_top_eigenvalue_eq`), `cdcCondCov` /
   `cdcCondPath` bridge, and L980 counterexample `erratum_rescaling_div_four_counterexample`.
4. **Appendix F reduced `k`-dimensional subspace (`\label{section:complexity}`, L986–996)**:
   rank bounds (`rank_localCdcMatrix_le`, `rank_localCdcMatrix_le_pred`,
   `rank_covMatrix_sum_smul_dirac_le_pred`), isometric lifting `U * G_red * Uᵀ`, square-root &
   trace identities (`sqrt_liftSubspace_eq`, `trace_liftSubspace_eq`), spectrum preservation
   (`eigenvalues₀_liftSubspace_castLE`, `eigenvalues₀_liftSubspace_eq_zero`), `reducedCdcMatrix`,
   and constructive orthonormal basis existence `exists_orthonormal_reduced_basis_localCdcMatrix`.

## Main declarations

- `Papers.arxiv_2510_05930.varBandwidthWeight`, `diffKernelProb`, `rowStochasticKernel`,
  `markovOp`, `localMean`, `localCdcMatrix`, `two_mul_markovCarreDuChamp_coord_eq`,
  `expectedGaussLogLik_le_optimal`, `klDiv_multivariateGaussian_covMatrix_le_right`,
  `cdcRescaleFactor`, `cdcRescale_top_eigenvalue_eq`, `reducedCdcMatrix`,
  `sqrt_liftSubspace_eq`, `eigenvalues₀_liftSubspace_castLE`.

## Source correspondence

- `\label{section:CDC}` (L271–290), `\label{optimalGM}` (L905–951), `\label{section:rescaling}`
  (L953–985), `\label{section:complexity}` (L986–996).

## Formalization Notes

- Appendix E (`\label{optimalGM}`, L906–918): Theorem 2 omits the positive-definiteness guard
  `(TauCeti.covMatrix P_x).PosDef` (for `k ≤ d` neighbours, `S^*` is singular; witnessed by
  `not_posDef_localCdcMatrix_of_card_le` and `counterexample_optimalGM_fin_two`) and omits
  absolute-continuity/finite-KL assumptions (for finitely supported discrete `P_x`,
  `klDiv P_x (multivariateGaussian m S) = \top`, witnessed by
  `klDiv_finset_supported_eq_top_of_posDef` and `klDiv_two_atoms_eq_top`).
- Appendix E (L980): Claims the largest eigenvalue after rescaling by `\ref{eq:cdc rescale
  constraint}` (L977, dividing by `9`) is `\min(\|x^{(i)} - \pi(x^{(i)})\|^2 / 4, c_{\max}^2)`;
  the true value uses `/ 9`, refuted by `erratum_rescaling_div_four_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_05930

/-! ### 1. Variable-Bandwidth Diffusion Kernel, Discrete Markov Kernel, and CDC Matrix -/

section DiffusionKernelAndCdc

private lemma integrable_finsetSum_ofReal_dirac {J α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (s : Finset J) (w : J → ℝ) (y : J → α)
    (f : α → E) :
    Integrable f (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (y j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integrable_add_measure]
    refine ⟨?_, ih⟩
    by_cases h0 : ENNReal.ofReal (w a) = 0
    · simp [h0]
    · exact (integrable_smul_measure h0 ENNReal.ofReal_ne_top).mpr (integrable_dirac eNorm_lt_top)

private lemma integral_finsetSum_ofReal_dirac {J α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset J) {w : J → ℝ} (hw : ∀ j ∈ s, 0 ≤ w j) (y : J → α) (f : α → E) :
    ∫ z, f z ∂(∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (y j)) =
      ∑ j ∈ s, w j • f (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
    have ha_int : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (y a)) := by
      by_cases h0 : ENNReal.ofReal (w a) = 0
      · simp [h0]
      · exact (integrable_smul_measure h0 ENNReal.ofReal_ne_top).mpr
          (integrable_dirac eNorm_lt_top)
    have hs_int : Integrable f (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (y j)) :=
      integrable_finsetSum_ofReal_dirac s w y f
    rw [Finset.sum_insert ha, integral_add_measure ha_int hs_int, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal hwa, Finset.sum_insert ha, ih hws]

private lemma isProbabilityMeasure_finset_ofReal_dirac {J α : Type*} [Fintype J]
    [MeasurableSpace α] {w : J → ℝ} (hnn : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) (y : J → α) :
    IsProbabilityMeasure (∑ j : J, ENNReal.ofReal (w j) • Measure.dirac (y j)) := by
  let wnn : J → ℝ≥0 := fun j ↦ ⟨w j, hnn j⟩
  have hwnn : ∑ j : J, wnn j = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact hsum
  have hmeas :
      (∑ j : J, ENNReal.ofReal (w j) • Measure.dirac (y j)) =
        ∑ j : J, wnn j • Measure.dirac (y j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.smul_def, ENNReal.ofReal_eq_coe_nnreal (hnn j)]
    rfl
  rw [hmeas]
  exact TauCeti.isProbabilityMeasure_sum_smul_dirac hwnn y

/-- Variable-bandwidth Gaussian kernel weight
`w_ε(x^{(i)}, x^{(j)}) = exp(-‖x^{(i)} - x^{(j)}‖^2 / (ε_i ε_j))` (Section 3.2, L273). -/
def varBandwidthWeight {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i j : Fin N) : ℝ :=
  Real.exp (-‖x i - x j‖ ^ 2 / (ε i * ε j))

theorem varBandwidthWeight_def {ι : Type*} [Fintype ι] {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ ι) (ε : Fin N → ℝ) :
    varBandwidthWeight x ε = fun i j ↦ Real.exp (-‖x i - x j‖ ^ 2 / (ε i * ε j)) := by
  funext i j; rw [varBandwidthWeight]

@[grind =]
theorem varBandwidthWeight_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ ι) (ε : Fin N → ℝ) (i j : Fin N) :
    varBandwidthWeight x ε i j = Real.exp (-‖x i - x j‖ ^ 2 / (ε i * ε j)) := by
  rw [varBandwidthWeight]

/-- Every variable-bandwidth kernel weight is strictly positive. -/
theorem varBandwidthWeight_pos {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i j : Fin N) : 0 < varBandwidthWeight x ε i j := by
  rw [varBandwidthWeight_apply]
  exact Real.exp_pos _

/-- Symmetry of the variable-bandwidth Gaussian kernel weight. -/
theorem varBandwidthWeight_symm {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i j : Fin N) :
    varBandwidthWeight x ε i j = varBandwidthWeight x ε j i := by
  simp only [varBandwidthWeight_apply, norm_sub_rev, mul_comm]

/-- Diagonal entries of `varBandwidthWeight` equal `1`. -/
@[simp, grind =]
theorem varBandwidthWeight_self {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i : Fin N) : varBandwidthWeight x ε i i = 1 := by
  simp [varBandwidthWeight_apply]

/-- Normalized Markov transition probabilities
`P_{ij} = w_ε(x^{(i)}, x^{(j)}) / ∑_l w_ε(x^{(i)}, x^{(l)})` (`\ref{eq:markov_kernel}`). -/
def diffKernelProb {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i j : Fin N) : ℝ :=
  varBandwidthWeight x ε i j / ∑ l : Fin N, varBandwidthWeight x ε i l

theorem diffKernelProb_def {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) :
    diffKernelProb x ε =
      fun i j ↦ varBandwidthWeight x ε i j / ∑ l : Fin N, varBandwidthWeight x ε i l := by
  funext i j; rw [diffKernelProb]

@[grind =]
theorem diffKernelProb_apply {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i j : Fin N) :
    diffKernelProb x ε i j =
      varBandwidthWeight x ε i j / ∑ l : Fin N, varBandwidthWeight x ε i l := by
  rw [diffKernelProb]

/-- Normalized diffusion transition probabilities are strictly positive. -/
theorem diffKernelProb_pos {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i j : Fin N) : 0 < diffKernelProb x ε i j := by
  rw [diffKernelProb_apply]
  have hden : 0 < ∑ l : Fin N, varBandwidthWeight x ε i l :=
    Finset.sum_pos (fun l _ ↦ varBandwidthWeight_pos x ε i l) ⟨i, Finset.mem_univ i⟩
  exact div_pos (varBandwidthWeight_pos x ε i j) hden

/-- Normalized diffusion transition probabilities are nonnegative. -/
theorem diffKernelProb_nonneg {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i j : Fin N) : 0 ≤ diffKernelProb x ε i j :=
  (diffKernelProb_pos x ε i j).le

/-- Each row of `diffKernelProb` sums to `1`. -/
@[simp]
theorem sum_diffKernelProb {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) (i : Fin N) : ∑ j : Fin N, diffKernelProb x ε i j = 1 := by
  have hden : ∑ l : Fin N, varBandwidthWeight x ε i l ≠ 0 :=
    (Finset.sum_pos (fun l _ ↦ varBandwidthWeight_pos x ε i l) ⟨i, Finset.mem_univ i⟩).ne'
  simp_rw [diffKernelProb_apply, ← Finset.sum_div]
  exact div_self hden

/-- Empirical transition probability measure `P_i = ∑_j P_{ij} δ_{x^{(j)}}` on
`EuclideanSpace ℝ ι`. -/
def localTransitionMeasure {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) : Measure (EuclideanSpace ℝ ι) :=
  ∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac (x j)

theorem localTransitionMeasure_def {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) :
    localTransitionMeasure P x =
      fun i ↦ ∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac (x j) := by
  funext i; rw [localTransitionMeasure]

/-- `localTransitionMeasure P x i` is a probability measure whenever row `i` of `P` is
nonnegative and sums to `1`. -/
theorem isProbabilityMeasure_localTransitionMeasure {ι : Type*} {N : ℕ}
    (P : Fin N → Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N)
    (hnn : ∀ j, 0 ≤ P i j) (hsum : ∑ j, P i j = 1) :
    IsProbabilityMeasure (localTransitionMeasure P x i) := by
  rw [localTransitionMeasure_def]
  exact isProbabilityMeasure_finset_ofReal_dirac hnn hsum x

/-- Transition kernel from sample index `i : Fin N` to `EuclideanSpace ℝ ι` sending `i` to
`∑ j, P_{ij} δ_{x^{(j)}}`. -/
def rowStochasticKernel {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) : Kernel (Fin N) (EuclideanSpace ℝ ι) :=
  Kernel.ofFunOfCountable (localTransitionMeasure P x)

theorem rowStochasticKernel_def {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) :
    rowStochasticKernel P x = Kernel.ofFunOfCountable (localTransitionMeasure P x) := by
  rw [rowStochasticKernel]

@[simp, grind =]
theorem rowStochasticKernel_apply {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) :
    rowStochasticKernel P x i = localTransitionMeasure P x i := by
  rw [rowStochasticKernel_def]; rfl

/-- `rowStochasticKernel P x` is a Markov kernel for every row-stochastic matrix `P`. -/
theorem isMarkovKernel_rowStochasticKernel {ι : Type*} {N : ℕ}
    {P : Fin N → Fin N → ℝ} (hnn : ∀ i j, 0 ≤ P i j) (hsum : ∀ i, ∑ j, P i j = 1)
    (x : Fin N → EuclideanSpace ℝ ι) :
    IsMarkovKernel (rowStochasticKernel P x) :=
  ⟨fun i ↦ isProbabilityMeasure_localTransitionMeasure P x i (hnn i) (hsum i)⟩

/-- Variable-bandwidth diffusion transition kernel from `Fin N` to `EuclideanSpace ℝ ι`. -/
def diffTransitionKernel {ι : Type*} {N : ℕ} [Fintype ι]
    (x : Fin N → EuclideanSpace ℝ ι) (ε : Fin N → ℝ) : Kernel (Fin N) (EuclideanSpace ℝ ι) :=
  rowStochasticKernel (diffKernelProb x ε) x

theorem diffTransitionKernel_def {ι : Type*} {N : ℕ} [Fintype ι]
    (x : Fin N → EuclideanSpace ℝ ι) (ε : Fin N → ℝ) :
    diffTransitionKernel x ε = rowStochasticKernel (diffKernelProb x ε) x := by
  rw [diffTransitionKernel]

instance instIsMarkovKernelDiffTransitionKernel {ι : Type*} {N : ℕ} [Fintype ι]
    (x : Fin N → EuclideanSpace ℝ ι) (ε : Fin N → ℝ) :
    IsMarkovKernel (diffTransitionKernel x ε) := by
  rw [diffTransitionKernel_def]
  exact isMarkovKernel_rowStochasticKernel (diffKernelProb_nonneg x ε) (sum_diffKernelProb x ε) x

/-- Discrete-state Markov transition kernel on `Fin N` defined by the matrix `P`. -/
def discreteMarkovKernel {N : ℕ} (P : Fin N → Fin N → ℝ) : Kernel (Fin N) (Fin N) :=
  Kernel.ofFunOfCountable fun i ↦ ∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac j

theorem discreteMarkovKernel_def {N : ℕ} (P : Fin N → Fin N → ℝ) :
    discreteMarkovKernel P =
      Kernel.ofFunOfCountable fun i ↦ ∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac j := by
  rw [discreteMarkovKernel]

@[simp, grind =]
theorem discreteMarkovKernel_apply {N : ℕ} (P : Fin N → Fin N → ℝ) (i : Fin N) :
    discreteMarkovKernel P i = ∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac j := by
  rw [discreteMarkovKernel_def]; rfl

/-- `discreteMarkovKernel P` is a Markov kernel for every row-stochastic matrix `P`. -/
theorem isMarkovKernel_discreteMarkovKernel {N : ℕ} {P : Fin N → Fin N → ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) (hsum : ∀ i, ∑ j, P i j = 1) :
    IsMarkovKernel (discreteMarkovKernel P) :=
  ⟨fun i ↦ isProbabilityMeasure_finset_ofReal_dirac (hnn i) (hsum i) id⟩

/-- Variable-bandwidth diffusion Markov kernel on the index set `Fin N`. -/
def diffDiscreteKernel {ι : Type*} [Fintype ι] {N : ℕ} (x : Fin N → EuclideanSpace ℝ ι)
    (ε : Fin N → ℝ) : Kernel (Fin N) (Fin N) :=
  discreteMarkovKernel (diffKernelProb x ε)

theorem diffDiscreteKernel_def {ι : Type*} [Fintype ι] {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ ι) (ε : Fin N → ℝ) :
    diffDiscreteKernel x ε = discreteMarkovKernel (diffKernelProb x ε) := by
  rw [diffDiscreteKernel]

instance instIsMarkovKernelDiffDiscreteKernel {ι : Type*} [Fintype ι] {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ ι) (ε : Fin N → ℝ) :
    IsMarkovKernel (diffDiscreteKernel x ε) := by
  rw [diffDiscreteKernel_def]
  exact isMarkovKernel_discreteMarkovKernel (diffKernelProb_nonneg x ε) (sum_diffKernelProb x ε)

/-- Discrete Markov transition operator `(P f)(x^{(i)}) = ∑_j P_{ij} f(x^{(j)})`
(`\ref{eq:markov_kernel}`). -/
def markovOp {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) : ℝ :=
  ∑ j : Fin N, P i j * f (x j)

theorem markovOp_def {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (x : Fin N → EuclideanSpace ℝ ι) :
    markovOp P f x = fun i ↦ ∑ j : Fin N, P i j * f (x j) := by
  funext i; rw [markovOp]

@[simp, grind =]
theorem markovOp_apply {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) :
    markovOp P f x i = ∑ j : Fin N, P i j * f (x j) := by
  rw [markovOp]

/-- `markovOp` equals integration against `rowStochasticKernel`. -/
theorem markovOp_eq_integral {ι : Type*} [Finite ι] {N : ℕ} {P : Fin N → Fin N → ℝ}
    (i : Fin N) (hnn : ∀ j, 0 ≤ P i j) (f : EuclideanSpace ℝ ι → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) :
    markovOp P f x i = ∫ y, f y ∂(rowStochasticKernel P x i) := by
  rw [rowStochasticKernel_apply, localTransitionMeasure_def,
    integral_finsetSum_ofReal_dirac Finset.univ (fun j _ ↦ hnn j) x f]
  simp [markovOp_apply, smul_eq_mul]

/-- `markovOp` coincides with `ProbabilityTheory.markovStepOp` of `discreteMarkovKernel`. -/
theorem markovOp_eq_markovStepOp {ι : Type*} {N : ℕ} {P : Fin N → Fin N → ℝ} (i : Fin N)
    (hnn : ∀ j, 0 ≤ P i j) (f : EuclideanSpace ℝ ι → ℝ) (x : Fin N → EuclideanSpace ℝ ι) :
    markovOp P f x i =
      ProbabilityTheory.markovStepOp (discreteMarkovKernel P) (fun j ↦ f (x j)) i := by
  rw [ProbabilityTheory.markovStepOp_apply, discreteMarkovKernel_apply]
  have hid : (∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac j) =
      ∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac ((fun k : Fin N ↦ k) j) := rfl
  rw [hid, integral_finsetSum_ofReal_dirac Finset.univ (fun j _ ↦ hnn j)
    (fun k : Fin N ↦ k) (fun j ↦ f (x j))]
  simp [markovOp_apply, smul_eq_mul]

/-- Local weighted mean `m^*(x^{(i)}) = ∑_j P_{ij} x^{(j)}`. -/
def localMean {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ ι)
    (i : Fin N) : EuclideanSpace ℝ ι :=
  ∑ j : Fin N, P i j • x j

theorem localMean_def {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) :
    localMean P x = fun i ↦ ∑ j : Fin N, P i j • x j := by
  funext i; rw [localMean]

@[simp, grind =]
theorem localMean_apply {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) :
    localMean P x i = ∑ j : Fin N, P i j • x j := by
  rw [localMean]

/-- `localMean` equals the Bochner expectation under `rowStochasticKernel`. -/
theorem localMean_eq_integral {ι : Type*} {N : ℕ} [Fintype ι] {P : Fin N → Fin N → ℝ}
    (i : Fin N) (hnn : ∀ j, 0 ≤ P i j) (x : Fin N → EuclideanSpace ℝ ι) :
    localMean P x i = ∫ y, y ∂(rowStochasticKernel P x i) := by
  rw [rowStochasticKernel_apply, localTransitionMeasure_def]
  dsimp only
  change localMean P x i = ∫ z, id z ∂_
  rw [integral_finsetSum_ofReal_dirac Finset.univ (fun j _ ↦ hnn j) x id]
  simp [localMean_apply]

/-- Local carré du champ covariance matrix
`Γ̂(x^{(i)}) = ∑_j P_{ij} (x^{(j)} - m^*(x^{(i)}))(x^{(j)} - m^*(x^{(i)}))^T`
(`\ref{eq:optimal_covariance}`). -/
def localCdcMatrix {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) : Matrix ι ι ℝ :=
  ∑ j : Fin N, P i j • Matrix.vecMulVec (x j - localMean P x i) (x j - localMean P x i)

theorem localCdcMatrix_def {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) :
    localCdcMatrix P x = fun i ↦
      ∑ j : Fin N, P i j • Matrix.vecMulVec (x j - localMean P x i) (x j - localMean P x i) := by
  funext i; rw [localCdcMatrix]

@[simp, grind =]
theorem localCdcMatrix_apply {ι : Type*} {N : ℕ} (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) :
    localCdcMatrix P x i =
      ∑ j : Fin N, P i j • Matrix.vecMulVec (x j - localMean P x i) (x j - localMean P x i) := by
  rw [localCdcMatrix]

/-- Every empirical transition measure `rowStochasticKernel P x i` is square-integrable. -/
theorem memLp_id_rowStochasticKernel {ι : Type*} {N : ℕ} [Fintype ι] (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) :
    MemLp id 2 (rowStochasticKernel P x i) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, rowStochasticKernel_apply,
    localTransitionMeasure_def]
  exact integrable_finsetSum_ofReal_dirac Finset.univ (P i) x _

/-- `localCdcMatrix P x i` is positive semidefinite for any nonnegative weights `P i ·`. -/
theorem posSemidef_localCdcMatrix {ι : Type*} {N : ℕ} [Finite ι] {P : Fin N → Fin N → ℝ}
    (i : Fin N) (hnn : ∀ j, 0 ≤ P i j) (x : Fin N → EuclideanSpace ℝ ι) :
    (localCdcMatrix P x i).PosSemidef := by
  rw [localCdcMatrix_apply]
  refine Finset.sum_induction _ (fun M : Matrix ι ι ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ ?_
  simpa only [Pi.star_apply, star_trivial] using
    (Matrix.posSemidef_vecMulVec_self_star (x j - localMean P x i).ofLp).smul (hnn j)

/-- `localCdcMatrix P x i` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_localCdcMatrix {ι : Type*} {N : ℕ} [Finite ι] {P : Fin N → Fin N → ℝ}
    (i : Fin N) (hnn : ∀ j, 0 ≤ P i j) (x : Fin N → EuclideanSpace ℝ ι) :
    (localCdcMatrix P x i).IsHermitian :=
  (posSemidef_localCdcMatrix i hnn x).isHermitian

/-- Exact identification of `localCdcMatrix` with `TauCeti.covMatrix` of the transition measure
`rowStochasticKernel P x i`. -/
theorem localCdcMatrix_eq_covMatrix {ι : Type*} {N : ℕ} [Finite ι] {P : Fin N → Fin N → ℝ}
    (i : Fin N) (hnn : ∀ j, 0 ≤ P i j) (hsum : ∑ j, P i j = 1)
    (x : Fin N → EuclideanSpace ℝ ι) :
    localCdcMatrix P x i = TauCeti.covMatrix (rowStochasticKernel P x i) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : IsProbabilityMeasure (rowStochasticKernel P x i) :=
    isProbabilityMeasure_localTransitionMeasure P x i hnn hsum
  have hmem : MemLp id 2 (rowStochasticKernel P x i) := memLp_id_rowStochasticKernel P x i
  have hcoord : ∀ a : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z a) 2 (rowStochasticKernel P x i) :=
    fun a ↦ by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)
  have hmean_coord : ∀ a : ι, ∫ z, z a ∂(rowStochasticKernel P x i) = localMean P x i a := by
    intro a
    have h := eval_integral_piLp (q := 2) (μ := rowStochasticKernel P x i)
      (fun r ↦ (hcoord r).integrable one_le_two) a
    rw [← localMean_eq_integral i hnn] at h
    exact h.symm
  ext a b
  rw [TauCeti.covMatrix_apply, covariance, hmean_coord a, hmean_coord b,
    rowStochasticKernel_apply, localTransitionMeasure_def,
    integral_finsetSum_ofReal_dirac Finset.univ (fun j _ ↦ hnn j) x]
  simp only [localCdcMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    PiLp.sub_apply, smul_eq_mul]

/-- **Carré du champ covariance–bias identity** for a general Markov kernel `κ` on
`EuclideanSpace ℝ ι`: `2 * Γ_κ(z ↦ z a, z ↦ z b)(x₀)` equals `covMatrix (κ x₀) a b` plus the
rank-one mean-bias correction `(m* a - x₀ a) * (m* b - x₀ b)` where `m* = ∫ y, y ∂(κ x₀)`. -/
theorem two_mul_markovCarreDuChamp_coord_eq {ι : Type*} [Fintype ι]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (x₀ : EuclideanSpace ℝ ι) (hκ : MemLp id 2 (κ x₀)) (a b : ι) :
    2 * ProbabilityTheory.markovCarreDuChamp κ (fun z ↦ z a) (fun z ↦ z b) x₀ =
      TauCeti.covMatrix (κ x₀) a b +
        ((∫ y, y ∂(κ x₀)) a - x₀ a) * ((∫ y, y ∂(κ x₀)) b - x₀ b) := by
  set μ := κ x₀
  set m := ∫ y, y ∂μ
  have hcoord : ∀ r : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z r) 2 μ := fun r ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hκ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj r)
  have hm : ∀ r : ι, ∫ y, y r ∂μ = m r := fun r ↦
    (eval_integral_piLp (q := 2) (μ := μ) (fun s ↦ (hcoord s).integrable one_le_two) r).symm
  have hz : ∀ r : ι, Integrable (fun y : EuclideanSpace ℝ ι ↦ y r - m r) μ := fun r ↦
    ((hcoord r).integrable one_le_two).sub (integrable_const _)
  have hmean : ∀ r : ι, ∫ y, (y r - m r) ∂μ = 0 := fun r ↦ by
    rw [integral_sub ((hcoord r).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, hm r, sub_self]
  have hcov_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ (y a - m a) * (y b - m b)) μ :=
    ((hcoord a).sub (memLp_const _)).integrable_mul ((hcoord b).sub (memLp_const _))
  have h1_int : Integrable (fun y : EuclideanSpace ℝ ι ↦
      (y a - m a) * (y b - m b) + (m b - x₀ b) * (y a - m a)) μ :=
    hcov_int.add ((hz a).const_mul _)
  have h2_int : Integrable (fun y : EuclideanSpace ℝ ι ↦
      (m a - x₀ a) * (y b - m b) + (m a - x₀ a) * (m b - x₀ b)) μ :=
    ((hz b).const_mul _).add (integrable_const _)
  have hpt :
      (fun y : EuclideanSpace ℝ ι ↦ (y a - x₀ a) * (y b - x₀ b)) = fun y ↦
        ((y a - m a) * (y b - m b) + (m b - x₀ b) * (y a - m a)) +
          ((m a - x₀ a) * (y b - m b) + (m a - x₀ a) * (m b - x₀ b)) := by
    ext y; ring
  rw [ProbabilityTheory.two_mul_markovCarreDuChamp_eq_integral κ
    ((hcoord a).integrable one_le_two) ((hcoord b).integrable one_le_two)
    ((hcoord a).integrable_mul (hcoord b)), hpt, integral_add h1_int h2_int,
    integral_add hcov_int ((hz a).const_mul _),
    integral_add ((hz b).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, hmean a, hmean b, mul_zero, mul_zero,
    add_zero, zero_add, integral_const, probReal_univ, one_smul, TauCeti.covMatrix_apply,
    covariance, hm a, hm b]

/-- When a Markov kernel `κ` on `EuclideanSpace ℝ ι` is locally unbiased at `x₀`
(`∫ y, y ∂(κ x₀) = x₀`), `2 * Γ_κ(z ↦ z a, z ↦ z b)(x₀)` equals `TauCeti.covMatrix (κ x₀) a b`. -/
theorem two_mul_markovCarreDuChamp_coord_eq_covMatrix {ι : Type*} [Fintype ι]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (x₀ : EuclideanSpace ℝ ι) (hκ : MemLp id 2 (κ x₀)) (hunbiased : ∫ y, y ∂(κ x₀) = x₀)
    (a b : ι) :
    2 * ProbabilityTheory.markovCarreDuChamp κ (fun z ↦ z a) (fun z ↦ z b) x₀ =
      TauCeti.covMatrix (κ x₀) a b := by
  rw [two_mul_markovCarreDuChamp_coord_eq κ x₀ hκ a b, hunbiased, sub_self, zero_mul, add_zero]

/-- **Discrete carré du champ–local covariance identity**: for `discreteMarkovKernel P` on `Fin N`,
`2 * Γ_P(j ↦ x_j a, j ↦ x_j b)(i)` equals `localCdcMatrix P x i a b` plus the mean-shift term
`(m* a - x_i a) * (m* b - x_i b)`. -/
theorem two_mul_markovCarreDuChamp_discreteMarkovKernel_coord_eq {ι : Type*} {N : ℕ}
    {P : Fin N → Fin N → ℝ} (hnn : ∀ r s, 0 ≤ P r s) (hsum : ∀ r, ∑ s, P r s = 1)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) (a b : ι) :
    2 * ProbabilityTheory.markovCarreDuChamp (discreteMarkovKernel P)
        (fun j ↦ x j a) (fun j ↦ x j b) i =
      localCdcMatrix P x i a b +
        (localMean P x i a - x i a) * (localMean P x i b - x i b) := by
  have : IsMarkovKernel (discreteMarkovKernel P) :=
    isMarkovKernel_discreteMarkovKernel hnn hsum
  have hint : ∀ f : Fin N → ℝ, Integrable f (discreteMarkovKernel P i) := fun f ↦
    integrable_finsetSum_ofReal_dirac Finset.univ (P i) (fun k : Fin N ↦ k) f
  rw [ProbabilityTheory.two_mul_markovCarreDuChamp_eq_integral (discreteMarkovKernel P)
      (hint _) (hint _) (hint _),
    discreteMarkovKernel_apply]
  have hid : (∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac j) =
      ∑ j : Fin N, ENNReal.ofReal (P i j) • Measure.dirac ((fun k : Fin N ↦ k) j) := rfl
  rw [hid, integral_finsetSum_ofReal_dirac Finset.univ (fun j _ ↦ hnn i j)
    (fun k : Fin N ↦ k) _]
  set m := localMean P x i
  have hm_zero : ∀ r : ι, ∑ j : Fin N, P i j * (x j r - m r) = 0 := fun r ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum i, one_mul]
    have hm : ∑ j : Fin N, P i j * x j r = m r := by
      simp [m, localMean_apply, Finset.sum_apply, smul_eq_mul]
    rw [hm, sub_self]
  have hsum_eq :
      (∑ j : Fin N, P i j • ((x j a - x i a) * (x j b - x i b))) =
        ∑ j : Fin N,
          (P i j * ((x j a - m a) * (x j b - m b)) +
            (m b - x i b) * (P i j * (x j a - m a)) +
            (m a - x i a) * (P i j * (x j b - m b)) +
            P i j * ((m a - x i a) * (m b - x i b))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hm_zero a, hm_zero b, hsum i]
  simp only [mul_zero, add_zero, one_mul, localCdcMatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.sub_apply, smul_eq_mul]
  rfl

/-- When `localMean P x i = x i`, `localCdcMatrix P x i` equals twice the discrete Markov carré du
champ on coordinate projections. -/
theorem localCdcMatrix_eq_two_mul_markovCarreDuChamp_of_unbiased {ι : Type*} {N : ℕ}
    {P : Fin N → Fin N → ℝ} (hnn : ∀ r s, 0 ≤ P r s) (hsum : ∀ r, ∑ s, P r s = 1)
    {x : Fin N → EuclideanSpace ℝ ι} {i : Fin N} (hunbiased : localMean P x i = x i) (a b : ι) :
    localCdcMatrix P x i a b =
      2 * ProbabilityTheory.markovCarreDuChamp (discreteMarkovKernel P)
        (fun j ↦ x j a) (fun j ↦ x j b) i := by
  rw [two_mul_markovCarreDuChamp_discreteMarkovKernel_coord_eq hnn hsum x i a b, hunbiased,
    sub_self, zero_mul, add_zero]

end DiffusionKernelAndCdc

/-! ### 2. Theorem 2 — Expected Log-Likelihood and KL Minimization -/

section OptimalGaussianFit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise Gaussian log-likelihood `log N(x; m, S)` for `x, m ∈ ℝ^ι` and covariance `S`. -/
def gaussLogLik (x m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : ℝ :=
  Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)

theorem gaussLogLik_def (x m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    gaussLogLik x m S = Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
  rw [gaussLogLik]

/-- Closed-form expression for `gaussLogLik x m S` when `S` is positive definite (`S ≻ 0`). -/
theorem gaussLogLik_eq_of_posDef (x m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussLogLik x m S =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) -
        (1 / 2 : ℝ) * Real.log S.det -
        (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
  have hdet : 0 < S.det := hS.det_pos
  rw [gaussLogLik_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_exp, Real.log_rpow (by positivity), Real.log_rpow hdet]
  ring

/-- Expected Gaussian log-likelihood `E_{Y ~ P}[log N(Y; m, S)]`. -/
def expectedGaussLogLik (P : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : ℝ :=
  ∫ x, gaussLogLik x m S ∂P

theorem expectedGaussLogLik_def (P : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    expectedGaussLogLik P m S = ∫ x, gaussLogLik x m S ∂P := by
  rw [expectedGaussLogLik]

/-- Under finite second moments and `S.PosDef`, `x ↦ gaussLogLik x m S` is `P`-integrable. -/
theorem integrable_gaussLogLik {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦ gaussLogLik x m S) P := by
  have hquad := integrable_inner_toEuclideanLin_sub_of_memLp_two hP S⁻¹ m
  have heq : (fun x ↦ gaussLogLik x m S) =
      fun x ↦ (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) -
        (1 / 2 : ℝ) * Real.log S.det) -
        (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    ext x
    exact gaussLogLik_eq_of_posDef x m hS
  rw [heq]
  exact (integrable_const _).sub (hquad.const_mul _)

/-- Closed-form evaluation of `expectedGaussLogLik P m S` for `MemLp id 2 P` and `S.PosDef`. -/
theorem expectedGaussLogLik_eq {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expectedGaussLogLik P m S =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) -
        (1 / 2 : ℝ) * Real.log S.det -
        (1 / 2 : ℝ) * ((TauCeti.covMatrix P * S⁻¹).trace +
          ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫) := by
  set c := -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - (1 / 2 : ℝ) * Real.log S.det
  have heq : (fun x ↦ gaussLogLik x m S) =
      fun x ↦ c - (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    ext x
    exact gaussLogLik_eq_of_posDef x m hS
  have hquad := integrable_inner_toEuclideanLin_sub_of_memLp_two hP S⁻¹ m
  rw [expectedGaussLogLik_def, heq,
    integral_sub (integrable_const c) (hquad.const_mul _),
    integral_const c, probReal_univ, one_smul, integral_const_mul,
    integral_inner_toEuclideanLin_sub_eq_trace_add hP hS.inv.isHermitian m,
    Matrix.trace_mul_comm S⁻¹ (TauCeti.covMatrix P)]

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  have hmul : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M v
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, hmul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma posSemidef_inner_toEuclideanLin_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v.ofLp

private lemma posDef_inner_toEuclideanLin_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < ⟪v, M.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (by ext i; exact congrFun h i)
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv'

/-- Mean-centering excess identity for fixed `S.PosDef` (no non-degeneracy on `covMatrix P`). -/
theorem expectedGaussLogLik_sub_mean_eq {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expectedGaussLogLik P (∫ y, y ∂P) S - expectedGaussLogLik P m S =
      (1 / 2 : ℝ) * ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫ := by
  rw [expectedGaussLogLik_eq hP (∫ y, y ∂P) hS, expectedGaussLogLik_eq hP m hS]
  simp only [sub_self, map_zero, inner_zero_right, add_zero]
  ring

/-- For fixed `S.PosDef`, `m* = ∫ y, y ∂P` maximizes `m ↦ expectedGaussLogLik P m S`. -/
theorem expectedGaussLogLik_le_mean {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expectedGaussLogLik P m S ≤ expectedGaussLogLik P (∫ y, y ∂P) S := by
  have hdiff := expectedGaussLogLik_sub_mean_eq hP m hS
  have hpos := posSemidef_inner_toEuclideanLin_nonneg hS.inv.posSemidef ((∫ y, y ∂P) - m)
  linarith

/-- For fixed `S.PosDef`, `m = ∫ y, y ∂P` is the unique maximizer of
`m ↦ expectedGaussLogLik P m S`. -/
theorem expectedGaussLogLik_eq_mean_iff {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expectedGaussLogLik P m S = expectedGaussLogLik P (∫ y, y ∂P) S ↔ m = ∫ y, y ∂P := by
  refine ⟨fun heq ↦ ?_, fun hm ↦ by subst hm; rfl⟩
  have hdiff := expectedGaussLogLik_sub_mean_eq hP m hS
  have hzero : ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫ = 0 := by linarith
  by_contra hne
  have hpos := posDef_inner_toEuclideanLin_pos hS.inv (sub_ne_zero.mpr (Ne.symm hne))
  linarith

/-- **Bregman log-det decomposition of the expected Gaussian log-likelihood gap**: when
`S* = TauCeti.covMatrix P` and `S` are positive definite,
`expectedGaussLogLik P m* S* - expectedGaussLogLik P m S =
(1/2) * (Matrix.logDetDiv S* S + ⟪m* - m, S⁻¹ (m* - m)⟫)`. -/
theorem expectedGaussLogLik_sub_eq_half_logDetDiv_add {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hSstar : (TauCeti.covMatrix P).PosDef)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expectedGaussLogLik P (∫ y, y ∂P) (TauCeti.covMatrix P) - expectedGaussLogLik P m S =
      (1 / 2 : ℝ) * (PaperLib.Matrix.logDetDiv (TauCeti.covMatrix P) S +
        ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫) := by
  have hinv : TauCeti.covMatrix P * (TauCeti.covMatrix P)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSstar.det_pos.ne')
  have hld := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hSstar hS
  simp only [RCLike.re_to_real] at hld
  rw [expectedGaussLogLik_eq hP (∫ y, y ∂P) hSstar, expectedGaussLogLik_eq hP m hS,
    hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero, hld]
  ring

/-- **Theorem 2 (`\label{optimalGM}`, log-likelihood optimality)**: when `covMatrix P` is positive
definite, `(∫ y, y ∂P, TauCeti.covMatrix P)` maximizes `expectedGaussLogLik P` over all
`m ∈ ℝ^ι` and `S.PosDef`. -/
theorem expectedGaussLogLik_le_optimal {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hSstar : (TauCeti.covMatrix P).PosDef) (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expectedGaussLogLik P m S ≤ expectedGaussLogLik P (∫ y, y ∂P) (TauCeti.covMatrix P) := by
  have hdiff := expectedGaussLogLik_sub_eq_half_logDetDiv_add hP hSstar m hS
  have hld := PaperLib.Matrix.PosDef.logDetDiv_nonneg hSstar hS
  have hquad := posSemidef_inner_toEuclideanLin_nonneg hS.inv.posSemidef ((∫ y, y ∂P) - m)
  linarith

/-- **Theorem 2 (`\label{optimalGM}`, uniqueness)**: when `covMatrix P` is positive definite,
`(m, S)` attains the maximum expected Gaussian log-likelihood over `ℝ^ι × {S | S.PosDef}`
if and only if `m = ∫ y, y ∂P` and `S = TauCeti.covMatrix P`. -/
theorem expectedGaussLogLik_eq_optimal_iff {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hSstar : (TauCeti.covMatrix P).PosDef)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expectedGaussLogLik P m S = expectedGaussLogLik P (∫ y, y ∂P) (TauCeti.covMatrix P) ↔
      m = (∫ y, y ∂P) ∧ S = TauCeti.covMatrix P := by
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hcov⟩ ↦ by rw [hm, hcov]⟩
  have hdiff := expectedGaussLogLik_sub_eq_half_logDetDiv_add hP hSstar m hS
  have hld := PaperLib.Matrix.PosDef.logDetDiv_nonneg hSstar hS
  have hquad := posSemidef_inner_toEuclideanLin_nonneg hS.inv.posSemidef ((∫ y, y ∂P) - m)
  have hld0 : PaperLib.Matrix.logDetDiv (TauCeti.covMatrix P) S = 0 := by linarith
  have hquad0 : ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫ = 0 := by linarith
  have hS_eq : S = TauCeti.covMatrix P :=
    ((PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hSstar hS).mp hld0).symm
  have hm_eq : m = ∫ y, y ∂P := by
    by_contra hne
    have hpos := posDef_inner_toEuclideanLin_pos hS.inv (sub_ne_zero.mpr (Ne.symm hne))
    linarith
  exact ⟨hm_eq, hS_eq⟩

/-- **Theorem 2 (`\label{optimalGM}`, KL minimization)**: via the multivariate Gaussian Pythagorean
identity, `multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)` minimizes
`(m, S) ↦ klDiv P (multivariateGaussian m S)` over all `m` and `S.PosDef`. -/
theorem klDiv_multivariateGaussian_covMatrix_le_right {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hSstar : (TauCeti.covMatrix P).PosDef)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) ≤
      klDiv P (multivariateGaussian m S) := by
  rw [klDiv_eq_klDiv_multivariateGaussian_covMatrix_add hP hSstar m hS]
  exact le_self_add

/-- **Theorem 2 (`\label{optimalGM}`, KL uniqueness when finite)**: when
`klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) ≠ ⊤`, `(m, S)` minimizes
`klDiv P (multivariateGaussian m S)` if and only if `m = ∫ y, y ∂P` and
`S = TauCeti.covMatrix P`. -/
theorem klDiv_eq_klDiv_multivariateGaussian_covMatrix_right_iff
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hSstar : (TauCeti.covMatrix P).PosDef)
    (hfin : klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) ≠ ⊤)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv P (multivariateGaussian m S) =
        klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) ↔
      m = (∫ y, y ∂P) ∧ S = TauCeti.covMatrix P := by
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hcov⟩ ↦ by rw [hm, hcov]⟩
  rw [klDiv_eq_klDiv_multivariateGaussian_covMatrix_add hP hSstar m hS] at heq
  nth_rw 2 [← add_zero (klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)))] at heq
  have hkl0 : klDiv (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian m S) = 0 := (ENNReal.add_right_inj hfin).mp heq
  have hgauss : multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P) =
      multivariateGaussian m S := klDiv_eq_zero_iff.mp hkl0
  have hm : m = ∫ y, y ∂P := by
    have hi := congrArg (fun η : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, x ∂η) hgauss
    simpa only [integral_id_multivariateGaussian] using hi.symm
  have hcov : S = TauCeti.covMatrix P := by
    have hc := congrArg TauCeti.covMatrix hgauss
    simpa only [TauCeti.Probability.covMatrix_multivariateGaussian _ hSstar.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS.posSemidef] using hc.symm
  exact ⟨hm, hcov⟩

/-- Exact equality between the Gaussian KL gap and the expected log-likelihood gap:
`(klDiv N* N).toReal = expectedGaussLogLik P m* S* - expectedGaussLogLik P m S`. -/
theorem toReal_klDiv_optimal_eq_expectedGaussLogLik_sub {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hSstar : (TauCeti.covMatrix P).PosDef)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (klDiv (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian m S)).toReal =
      expectedGaussLogLik P (∫ y, y ∂P) (TauCeti.covMatrix P) - expectedGaussLogLik P m S := by
  have hkl := toReal_klDiv_multivariateGaussian (∫ y, y ∂P) m hSstar hS
  have hquad_neg : ⟪m - (∫ y, y ∂P), S⁻¹.toEuclideanLin (m - (∫ y, y ∂P))⟫ =
      ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫ := by
    have h : m - (∫ y, y ∂P) = -((∫ y, y ∂P) - m) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hld := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hSstar hS
  simp only [RCLike.re_to_real] at hld
  rw [expectedGaussLogLik_sub_eq_half_logDetDiv_add hP hSstar m hS, hkl, hquad_neg, hld,
    Matrix.trace_mul_comm S⁻¹ (TauCeti.covMatrix P),
    Real.log_div hS.det_pos.ne' hSstar.det_pos.ne']
  ring

/-- When `klDiv P N* ≠ ⊤`, `(klDiv P N).toReal - (klDiv P N*).toReal` equals the expected
log-likelihood gap `expectedGaussLogLik P m* S* - expectedGaussLogLik P m S`. -/
theorem toReal_klDiv_sub_eq_expectedGaussLogLik_sub {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hSstar : (TauCeti.covMatrix P).PosDef)
    (hfin : klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P)) ≠ ⊤)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (klDiv P (multivariateGaussian m S)).toReal -
        (klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))).toReal =
      expectedGaussLogLik P (∫ y, y ∂P) (TauCeti.covMatrix P) - expectedGaussLogLik P m S := by
  have hfin_gauss :
      klDiv (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian m S) ≠ ⊤ :=
    klDiv_multivariateGaussian_ne_top hSstar hS
  rw [klDiv_eq_klDiv_multivariateGaussian_covMatrix_add hP hSstar m hS,
    ENNReal.toReal_add hfin hfin_gauss,
    toReal_klDiv_optimal_eq_expectedGaussLogLik_sub hP hSstar m hS]
  ring

omit [Fintype ι] [DecidableEq ι] in
private lemma posSemidef_exists_pos_diag_of_ne_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hne : S ≠ 0) : ∃ k : ι, 0 < S k k := by
  classical
  by_contra h
  push Not at h
  have hdiag : ∀ k, S k k = 0 := fun k ↦ le_antisymm (h k) hS.diag_nonneg
  apply hne
  ext i j
  rw [Matrix.zero_apply]
  have hsym : S j i = S i j := by
    simpa using congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hS.isHermitian.eq
  have hexp : ∀ t : ℝ, 0 ≤ 2 * t * S i j := fun t ↦ by
    let u : ι →₀ ℝ := Finsupp.single i (1 : ℝ) + Finsupp.single j t
    have hq := hS.2 u
    have hu : ∀ g : ι → ℝ → ℝ, (∀ a, g a 0 = 0) → (∀ a r s, g a (r + s) = g a r + g a s) →
        u.sum g = g i 1 + g j t := fun g h0 hadd ↦ by
      rw [Finsupp.sum_add_index' h0 hadd, Finsupp.sum_single_index (h0 i),
        Finsupp.sum_single_index (h0 j)]
    have hq1 : u.sum (fun a xa ↦ u.sum (fun b xb ↦ star xa * S a b * xb)) =
        (u.sum (fun b xb ↦ star (1 : ℝ) * S i b * xb)) +
          (u.sum (fun b xb ↦ star t * S j b * xb)) :=
      hu _ (fun a ↦ by simp [Finsupp.sum]) (fun a r s ↦ by
        simp [Finsupp.sum, add_mul, Finset.sum_add_distrib])
    rw [hq1, hu _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add]),
      hu _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])] at hq
    simp only [star_trivial, one_mul, mul_one, hdiag, zero_mul, mul_zero, add_zero, zero_add,
      hsym] at hq
    linarith
  have h1 := hexp 1
  have hneg := hexp (-1)
  linarith

private lemma multivariateGaussian_singleton_eq_zero_of_posSemidef_ne_zero (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hne : S ≠ 0) (y : EuclideanSpace ℝ ι) :
    multivariateGaussian m S {y} = 0 := by
  obtain ⟨k, hk⟩ := posSemidef_exists_pos_diag_of_ne_zero hS hne
  have hmap := (measurePreserving_eval_multivariateGaussian (μ := m) hS (i := k)).map_eq
  have hac : gaussianReal (m k) (S k k).toNNReal ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous (m k) (Real.toNNReal_pos.mpr hk).ne'
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ x k) := by fun_prop
  have hsub : ({y} : Set (EuclideanSpace ℝ ι)) ⊆ (fun x : EuclideanSpace ℝ ι ↦ x k) ⁻¹' {y k} :=
    fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; subst hz; simp
  have hle : multivariateGaussian m S {y} ≤
      ((multivariateGaussian m S).map (fun x : EuclideanSpace ℝ ι ↦ x k)) {y k} := by
    rw [Measure.map_apply hmeas (measurableSet_singleton (y k))]
    exact measure_mono hsub
  have hg0 : gaussianReal (m k) (S k k).toNNReal {y k} = 0 := hac (by simp)
  rw [hmap, hg0] at hle
  exact le_antisymm hle bot_le

/-- **Infinite-KL caveat to Theorem 2**: for any nonempty dimension `ι`, any
probability measure `P` supported on a finite set `S₀ : Finset` (such as a `k`-NN empirical
measure), and any `S.PosDef`, `klDiv P (multivariateGaussian m S) = ⊤`. -/
theorem klDiv_finset_supported_eq_top_of_posDef [Nonempty ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hsupp : ∃ S₀ : Finset (EuclideanSpace ℝ ι), ∀ᵐ x ∂P, x ∈ S₀)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv P (multivariateGaussian m S) = ⊤ := by
  obtain ⟨S₀, hS₀⟩ := hsupp
  have hP_S : P (S₀ : Set (EuclideanSpace ℝ ι)) = 1 := by
    have hcompl : P (S₀ : Set (EuclideanSpace ℝ ι))ᶜ = 0 :=
      ae_iff.mp (hS₀.mono fun x hx ↦ by simpa using hx)
    have h := measure_add_measure_compl S₀.measurableSet (μ := P)
    rw [hcompl, add_zero, measure_univ] at h
    exact h
  have hvol_S : (volume : Measure (EuclideanSpace ℝ ι)) (S₀ : Set (EuclideanSpace ℝ ι)) = 0 := by
    have hEq : (S₀ : Set (EuclideanSpace ℝ ι)) =
        ⋃ x ∈ (S₀ : Set (EuclideanSpace ℝ ι)), ({x} : Set (EuclideanSpace ℝ ι)) := by
      ext y; simp
    rw [hEq, measure_biUnion_null_iff S₀.countable_toSet]
    exact fun x _ ↦ measure_singleton x
  have hgauss_S : multivariateGaussian m S (S₀ : Set (EuclideanSpace ℝ ι)) = 0 :=
    multivariateGaussian_absolutelyContinuous_volume m hS hvol_S
  refine klDiv_of_not_ac fun hac ↦ ?_
  have h0 : P (S₀ : Set (EuclideanSpace ℝ ι)) = 0 := hac hgauss_S
  rw [hP_S] at h0
  exact one_ne_zero h0

/-- Specialization of `klDiv_finset_supported_eq_top_of_posDef` to `rowStochasticKernel P x i`. -/
theorem klDiv_rowStochasticKernel_eq_top_of_posDef [Nonempty ι] {N : ℕ}
    {P : Fin N → Fin N → ℝ} (i : Fin N) (hnn : ∀ j, 0 ≤ P i j) (hsum : ∑ j, P i j = 1)
    (x : Fin N → EuclideanSpace ℝ ι) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    klDiv (rowStochasticKernel P x i) (multivariateGaussian m S) = ⊤ := by
  have : IsProbabilityMeasure (rowStochasticKernel P x i) :=
    isProbabilityMeasure_localTransitionMeasure P x i hnn hsum
  refine klDiv_finset_supported_eq_top_of_posDef ?_ m hS
  refine ⟨Finset.univ.image x, ?_⟩
  rw [ae_iff, rowStochasticKernel_apply, localTransitionMeasure_def]
  dsimp only
  have hset : ({a : EuclideanSpace ℝ ι | ¬ a ∈ Finset.univ.image x} : Set _) =
      ((Finset.univ.image x : Set (EuclideanSpace ℝ ι))ᶜ) := rfl
  rw [hset, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hmem : x j ∈ (Finset.univ.image x : Set (EuclideanSpace ℝ ι)) :=
    Finset.mem_image_of_mem x (Finset.mem_univ j)
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Finset.measurableSet _).compl,
    Set.indicator_of_notMem (by simp), mul_zero]

/-- If `P` assigns nonzero mass to at least two distinct points `a ≠ b`, then
`klDiv P (multivariateGaussian m S) = ⊤` for EVERY `(m, S)` (even singular/non-PSD `S`). -/
theorem klDiv_two_atoms_eq_top {P : Measure (EuclideanSpace ℝ ι)}
    (hatoms : ∃ a b : EuclideanSpace ℝ ι, a ≠ b ∧ P {a} ≠ 0 ∧ P {b} ≠ 0)
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    klDiv P (multivariateGaussian m S) = ⊤ := by
  obtain ⟨a, b, hab, ha0, hb0⟩ := hatoms
  have hnot_dirac : ¬ P ≪ Measure.dirac m := fun hdir ↦ by
    by_cases ham : a = m
    · subst ham
      exact hb0 (hdir (by simp [hab.symm]))
    · exact ha0 (hdir (by simp [ham]))
  refine klDiv_of_not_ac fun hac ↦ ?_
  by_cases hS : S.PosSemidef
  · by_cases hS0 : S = 0
    · subst hS0
      rw [TauCeti.Probability.multivariateGaussian_zero_right m] at hac
      exact hnot_dirac hac
    · exact ha0 (hac (multivariateGaussian_singleton_eq_zero_of_posSemidef_ne_zero m hS hS0 a))
  · rw [ProbabilityTheory.multivariateGaussian_of_not_posSemidef m hS] at hac
    exact hnot_dirac hac

end OptimalGaussianFit

/-! ### 3. Rank Bound for Empirical CDC Matrices and Singular `S*` Counterexample -/

section RankAndSingularCounterexample

private lemma rank_finsetSum_le_card {ι J : Type*} [Fintype ι] (s : Finset J)
    (f : J → Matrix ι ι ℝ) (hf : ∀ j ∈ s, (f j).rank ≤ 1) :
    (∑ j ∈ s, f j).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (Matrix.rank_add_le _ _).trans ?_
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    omega

/-- Rank bound for any finite empirical CDC matrix: `(localCdcMatrix P x i).rank ≤ N`. -/
theorem rank_localCdcMatrix_le {ι : Type*} {N : ℕ} [Fintype ι] (P : Fin N → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N) :
    (localCdcMatrix P x i).rank ≤ N := by
  rw [localCdcMatrix_apply]
  refine (rank_finsetSum_le_card Finset.univ _ fun j _ ↦ ?_).trans (by simp)
  by_cases hp : P i j = 0
  · simp [hp]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (isUnit_iff_ne_zero.mpr hp).mem_nonZeroDivisors]
    exact Matrix.rank_vecMulVec_le _ _

/-- Sharper rank bound: when `0 < N` and `∑ j, P i j = 1`, the centered differences satisfy
`∑ j, P i j • (x j - localMean P x i) = 0`, so `(localCdcMatrix P x i).rank ≤ N - 1`. -/
theorem rank_localCdcMatrix_le_pred {ι : Type*} {N : ℕ} [Fintype ι] (hN : 0 < N)
    {P : Fin N → Fin N → ℝ} (i : Fin N) (hsum : ∑ j, P i j = 1)
    (x : Fin N → EuclideanSpace ℝ ι) :
    (localCdcMatrix P x i).rank ≤ N - 1 := by
  classical
  by_cases hzero : ∃ j₀ : Fin N, P i j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    rw [localCdcMatrix_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj₀,
      zero_smul, zero_add]
    refine (rank_finsetSum_le_card (Finset.univ.erase j₀) _ fun j _ ↦ ?_).trans ?_
    · by_cases hp : P i j = 0
      · simp [hp]
      · have hnz := (isUnit_iff_ne_zero.mpr hp).mem_nonZeroDivisors
        rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hnz]
        exact Matrix.rank_vecMulVec_le _ _
    · rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
  · push Not at hzero
    let j₀ : Fin N := ⟨0, hN⟩
    let v : Fin N → (ι → ℝ) := fun j a ↦ (x j - localMean P x i) a
    have hvsum : ∑ j : Fin N, P i j • v j = 0 := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v, PiLp.sub_apply,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      have hm : ∑ j : Fin N, P i j * x j a = localMean P x i a := by
        simp [localMean_apply, Finset.sum_apply, smul_eq_mul]
      rw [hm, sub_self]
    let T : Finset (ι → ℝ) := (Finset.univ.erase j₀).image v
    let S : Submodule ℝ (ι → ℝ) := Submodule.span ℝ (T : Set (ι → ℝ))
    have hv0_mem : v j₀ ∈ S := by
      have hlin : P i j₀ • v j₀ = -∑ j ∈ Finset.univ.erase j₀, P i j • v j := by
        have h := Finset.add_sum_erase Finset.univ (fun j ↦ P i j • v j) (Finset.mem_univ j₀)
        rw [hvsum] at h
        exact eq_neg_of_add_eq_zero_left h
      have hv0_eq : v j₀ = (P i j₀)⁻¹ • (-∑ j ∈ Finset.univ.erase j₀, P i j • v j) := by
        rw [← hlin, smul_smul, inv_mul_cancel₀ (hzero j₀), one_smul]
      rw [hv0_eq]
      exact S.smul_mem _ (S.neg_mem (S.sum_mem fun j hj ↦ S.smul_mem _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hj)))))
    have hv_mem : ∀ j : Fin N, v j ∈ S := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; exact hv0_mem
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem v (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))
    have hrange_le : LinearMap.range (localCdcMatrix P x i).mulVecLin ≤ S := by
      rintro _ ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, localCdcMatrix_apply, Matrix.sum_mulVec]
      refine S.sum_mem fun j _ ↦ ?_
      rw [Matrix.smul_mulVec]
      refine S.smul_mem _ ?_
      have hmv : Matrix.vecMulVec (v j) (v j) *ᵥ w = (v j ⬝ᵥ w) • v j := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      change Matrix.vecMulVec (v j) (v j) *ᵥ w ∈ S
      rw [hmv]
      exact S.smul_mem _ (hv_mem j)
    have hfinrank_S : Module.finrank ℝ S ≤ N - 1 := by
      refine (finrank_span_le_card _).trans ?_
      rw [Finset.toFinset_coe]
      exact Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin])
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hrange_le).trans hfinrank_S

/-- When `0 < N ≤ Fintype.card ι` (including `k = d`), `localCdcMatrix P x i` is singular
(`¬ (localCdcMatrix P x i).PosDef`). -/
theorem not_posDef_localCdcMatrix_of_card_le {ι : Type*} {N : ℕ} [Fintype ι]
    (hN : 0 < N) (hle : N ≤ Fintype.card ι) {P : Fin N → Fin N → ℝ} (i : Fin N)
    (hsum : ∑ j, P i j = 1) (x : Fin N → EuclideanSpace ℝ ι) :
    ¬ (localCdcMatrix P x i).PosDef := by
  classical
  intro hpd
  have hfull : (localCdcMatrix P x i).rank = Fintype.card ι :=
    (Matrix.rank_eq_card_iff_mulVec_injective (localCdcMatrix P x i)).mpr hpd.mulVec_injective
  have hrk := rank_localCdcMatrix_le_pred hN i hsum x
  omega

/-- Sharper rank bound (`≤ k - 1`) for `TauCeti.covMatrix` of a nonempty `k`-point probability
measure. -/
theorem rank_covMatrix_sum_smul_dirac_le_pred {ι : Type*} {k : ℕ} [Fintype ι] (hk : 0 < k)
    {w : Fin k → ℝ≥0} (hw : ∑ j, w j = 1) (y : Fin k → EuclideanSpace ℝ ι) :
    (TauCeti.covMatrix (∑ j : Fin k, w j • Measure.dirac (y j))).rank ≤ k - 1 := by
  let P : Fin k → Fin k → ℝ := fun _ j ↦ (w j : ℝ)
  let i₀ : Fin k := ⟨0, hk⟩
  have hnn : ∀ j, 0 ≤ P i₀ j := fun j ↦ (w j).coe_nonneg
  have hsum : ∑ j, P i₀ j = 1 := by simpa [P] using congrArg ((↑) : ℝ≥0 → ℝ) hw
  have hmeas : rowStochasticKernel P y i₀ = ∑ j : Fin k, w j • Measure.dirac (y j) := by
    rw [rowStochasticKernel_apply, localTransitionMeasure_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.smul_def, ENNReal.ofReal_eq_coe_nnreal (hnn j)]
    rfl
  rw [← hmeas, ← localCdcMatrix_eq_covMatrix i₀ hnn hsum y]
  exact rank_localCdcMatrix_le_pred hk i₀ hsum y

/-- Rank bound (`≤ k`) for `TauCeti.covMatrix` of a `k`-point probability measure. -/
theorem rank_covMatrix_sum_smul_dirac_le {ι : Type*} {k : ℕ} [Fintype ι]
    {w : Fin k → ℝ≥0} (hw : ∑ j, w j = 1) (y : Fin k → EuclideanSpace ℝ ι) :
    (TauCeti.covMatrix (∑ j : Fin k, w j • Measure.dirac (y j))).rank ≤ k := by
  by_cases hk : k = 0
  · subst hk
    simp at hw
  · exact (rank_covMatrix_sum_smul_dirac_le_pred (Nat.pos_of_ne_zero hk) hw y).trans
      (Nat.sub_le k 1)

/-- **Counterexample to unqualified Theorem 2 on `Fin 2`**: a `2`-NN
empirical measure `P_x` on `EuclideanSpace ℝ (Fin 2)` supported on `k = 2` distinct points is a
square-integrable probability measure, yet:
(1) `¬ (TauCeti.covMatrix P_x).PosDef` (so `S* ∉ \mathbb{S}^2_{++}`), and
(2) `klDiv P_x (multivariateGaussian m S) = ⊤` for every `(m, S)`. -/
theorem counterexample_optimalGM_fin_two :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 (1 : ℝ)]
    let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := rowStochasticKernel P x 0
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ¬ (TauCeti.covMatrix μ).PosDef ∧
      ∀ (m : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
        klDiv μ (multivariateGaussian m S) = ⊤ := by
  intro x P μ
  have hnn : ∀ j : Fin 2, 0 ≤ P 0 j := fun _ ↦ by norm_num [P]
  have hsum : ∑ j : Fin 2, P 0 j = 1 := by norm_num [P]
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_localTransitionMeasure P x 0 hnn hsum
  have hmem : MemLp id 2 μ := memLp_id_rowStochasticKernel P x 0
  have hnotpd : ¬ (TauCeti.covMatrix μ).PosDef := by
    rw [← localCdcMatrix_eq_covMatrix 0 hnn hsum x]
    exact not_posDef_localCdcMatrix_of_card_le (by decide) (by simp) 0 hsum x
  have hne : x 0 ≠ x 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x] at h0
  have hμ_apply : ∀ z : EuclideanSpace ℝ (Fin 2),
      μ {z} = ENNReal.ofReal (1 / 2) * Measure.dirac (x 0) {z} +
        ENNReal.ofReal (1 / 2) * Measure.dirac (x 1) {z} := fun z ↦ by
    simp [μ, rowStochasticKernel_apply, localTransitionMeasure_def, P, Fin.sum_univ_two]
  have hkl : ∀ (m : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      klDiv μ (multivariateGaussian m S) = ⊤ := fun m S ↦ by
    refine klDiv_two_atoms_eq_top ⟨x 0, x 1, hne, ?_, ?_⟩ m S
    · rw [hμ_apply (x 0)]; simp
    · rw [hμ_apply (x 1)]; simp
  exact ⟨hprob, hmem, hnotpd, hkl⟩

end RankAndSingularCounterexample

/-! ### 4. Rescaling Heuristic, Eigenvalue Bounds, and L980 Counterexample -/

section RescalingHeuristic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Appendix E (L958–960): for `X ~ N(x, Γ)` with `Γ.PosSemidef`,
`E[‖X - x‖^2] = tr(Γ)`. -/
theorem expected_sq_norm_sub_eq_trace (x : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ}
    (hΓ : Γ.PosSemidef) :
    ∫ y, ‖y - x‖ ^ 2 ∂(multivariateGaussian x Γ) = Γ.trace := by
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _
      IsGaussian.memLp_two_id x,
    integral_id_multivariateGaussian, sub_self, norm_zero, sq, mul_zero,
    zero_add, TauCeti.Probability.covMatrix_multivariateGaussian x hΓ]

/-- Local–global CDC rescaling factor
`c_i = min(d_nn^2 / 9, c_max^2) / λ_1^i` (`\ref{eq:cdc rescale constraint}`, L977). -/
def cdcRescaleFactor (d_nn cmax lam1 : ℝ) : ℝ :=
  min (d_nn ^ 2 / 9) (cmax ^ 2) / lam1

theorem cdcRescaleFactor_def (d_nn cmax lam1 : ℝ) :
    cdcRescaleFactor d_nn cmax lam1 = min (d_nn ^ 2 / 9) (cmax ^ 2) / lam1 := by
  rw [cdcRescaleFactor]

/-- When `0 < λ_1`, `cdcRescaleFactor d_nn cmax lam1` is nonnegative. -/
theorem cdcRescaleFactor_nonneg {d_nn cmax lam1 : ℝ} (hlam1 : 0 < lam1) :
    0 ≤ cdcRescaleFactor d_nn cmax lam1 := by
  rw [cdcRescaleFactor_def]
  exact div_nonneg (le_min (by positivity) (by positivity)) hlam1.le

/-- **Eigenvalue bound for rescaled CDC covariance**: if `Γ.PosSemidef` and every sorted eigenvalue
of `Γ` is at most `lam1 > 0`, then every sorted eigenvalue of `cdcRescaleFactor d_nn cmax lam1 • Γ`
is at most `min (d_nn^2 / 9) (cmax^2)`. -/
theorem cdcRescale_eigenvalue_le {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    {d_nn cmax lam1 : ℝ} (hlam1 : 0 < lam1) (hmax : ∀ j, hΓ.isHermitian.eigenvalues₀ j ≤ lam1)
    (j : Fin (Fintype.card ι)) :
    (hΓ.isHermitian.smul (IsSelfAdjoint.all (cdcRescaleFactor d_nn cmax lam1))).eigenvalues₀ j ≤
      min (d_nn ^ 2 / 9) (cmax ^ 2) := by
  have hc : 0 ≤ cdcRescaleFactor d_nn cmax lam1 := cdcRescaleFactor_nonneg hlam1
  rw [Matrix.eigenvalues₀_smul_of_nonneg hΓ.isHermitian hc j, cdcRescaleFactor_def,
    div_mul_eq_mul_div, div_le_iff₀ hlam1]
  exact mul_le_mul_of_nonneg_left (hmax j) (le_min (by positivity) (by positivity))

/-- **Exact top eigenvalue of rescaled CDC covariance**: when `[Nonempty ι]` and
`lam1 = λ_0(Γ) > 0`, the top eigenvalue of `cdcRescaleFactor d_nn cmax lam1 • Γ` equals
`min (d_nn^2 / 9) (cmax^2)` (not `/ 4`). -/
theorem cdcRescale_top_eigenvalue_eq [Nonempty ι] {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (d_nn cmax : ℝ)
    (hlam1 : 0 < hΓ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    let lam1 := hΓ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    (hΓ.isHermitian.smul (IsSelfAdjoint.all (cdcRescaleFactor d_nn cmax lam1))).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ =
      min (d_nn ^ 2 / 9) (cmax ^ 2) := by
  intro lam1
  have hc : 0 ≤ cdcRescaleFactor d_nn cmax lam1 := cdcRescaleFactor_nonneg hlam1
  rw [Matrix.eigenvalues₀_smul_of_nonneg hΓ.isHermitian hc ⟨0, Fintype.card_pos⟩,
    cdcRescaleFactor_def, div_mul_cancel₀ _ hlam1.ne']

/-- Bridge to `FlowMatching`: at `t = 1`, `cdcCondCov` of the rescaled local CDC matrix
`(γ * c_i) • localCdcMatrix P x i` equals `(γ * c_i) • localCdcMatrix P x i`. -/
theorem cdcCondCov_rescaled_one {N : ℕ} {P : Fin N → Fin N → ℝ} (i : Fin N)
    (hnn : ∀ j, 0 ≤ P i j) (x : Fin N → EuclideanSpace ℝ ι) {γ c : ℝ} (hγ : 0 ≤ γ)
    (hc : 0 ≤ c) :
    cdcCondCov ((γ * c) • localCdcMatrix P x i) 1 = (γ * c) • localCdcMatrix P x i :=
  cdcCondCov_one ((posSemidef_localCdcMatrix i hnn x).smul (mul_nonneg hγ hc))

/-- Expected squared norm deviation at `t = 1` along `cdcCondPath` for the rescaled local CDC
covariance. -/
theorem expected_sq_norm_sub_cdcCondPath_one {N : ℕ} {P : Fin N → Fin N → ℝ} (i : Fin N)
    (hnn : ∀ j, 0 ≤ P i j) (x : Fin N → EuclideanSpace ℝ ι) {γ c : ℝ} (hγ : 0 ≤ γ)
    (hc : 0 ≤ c) :
    ∫ y, ‖y - x i‖ ^ 2 ∂(cdcCondPath ((γ * c) • localCdcMatrix P x i) 1 (x i)) =
      (γ * c) * (localCdcMatrix P x i).trace := by
  have hpsd : ((γ * c) • localCdcMatrix P x i).PosSemidef :=
    (posSemidef_localCdcMatrix i hnn x).smul (mul_nonneg hγ hc)
  rw [cdcCondPath_def, one_smul, cdcCondCov_rescaled_one i hnn x hγ hc,
    expected_sq_norm_sub_eq_trace (x i) hpsd, Matrix.trace_smul, smul_eq_mul]

/-- **Erratum counterexample (L980 `/ 4` vs L977 `/ 9`)**: for `Γ = 1 : Matrix (Fin 2) (Fin 2) ℝ`,
`d_nn = 3`, `cmax = 10`, and `lam1 = 1`, the top eigenvalue after rescaling by `cdcRescaleFactor`
is `1 = min (3^2 / 9) (10^2)`, strictly less than L980's `min (3^2 / 4) (10^2) = 9 / 4`. -/
theorem erratum_rescaling_div_four_counterexample :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hΓ : Γ.PosSemidef := Matrix.PosSemidef.one
    let lam1 : ℝ := hΓ.isHermitian.eigenvalues₀ ⟨0, by decide⟩
    let c : ℝ := cdcRescaleFactor 3 10 lam1
    let topEig : ℝ :=
      (hΓ.isHermitian.smul (IsSelfAdjoint.all c)).eigenvalues₀ ⟨0, by decide⟩
    lam1 = 1 ∧ topEig = min ((3 : ℝ) ^ 2 / 9) ((10 : ℝ) ^ 2) ∧
      topEig < min ((3 : ℝ) ^ 2 / 4) ((10 : ℝ) ^ 2) ∧
      topEig ≠ min ((3 : ℝ) ^ 2 / 4) ((10 : ℝ) ^ 2) := by
  intro Γ hΓ lam1 c topEig
  have hchar : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal]
    simp [sq]
  have hroots : ((1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      [(1 : ℝ), 1] := by
    have h2 : (2 • ({(1 : ℝ)} : Multiset ℝ)) = (([(1 : ℝ), 1] : List ℝ) : Multiset ℝ) := by
      rw [Multiset.nsmul_singleton]; rfl
    rw [hchar, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    simp only [RCLike.re_to_real, Multiset.map_id', h2, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by simp)
  have hlist : List.ofFn hΓ.isHermitian.eigenvalues₀ = [(1 : ℝ), 1] := by
    rw [← hΓ.isHermitian.sort_roots_charpoly_eq_eigenvalues₀]
    exact hroots
  have hlam1 : lam1 = 1 := by
    have h0 := congrArg (fun l : List ℝ ↦ l[0]?) hlist
    simpa [lam1] using h0
  have htop : topEig = min ((3 : ℝ) ^ 2 / 9) ((10 : ℝ) ^ 2) := by
    have hpos : 0 < lam1 := by rw [hlam1]; norm_num
    simpa [topEig, c, lam1] using cdcRescale_top_eigenvalue_eq hΓ 3 10 hpos
  have hlt : topEig < min ((3 : ℝ) ^ 2 / 4) ((10 : ℝ) ^ 2) := by rw [htop]; norm_num
  exact ⟨hlam1, htop, hlt, hlt.ne⟩

end RescalingHeuristic

/-! ### 5. Appendix F Reduced `k`-Dimensional Subspace and Matrix Square Root -/

section ReducedSubspace

/-- Lifted covariance `U * G_red * Uᵀ` from a `κ`-dimensional subspace with columns
`U : Matrix ι κ ℝ`. -/
theorem posSemidef_liftSubspace {ι κ : Type*} [Finite ι] [Fintype κ] (U : Matrix ι κ ℝ)
    {G_red : Matrix κ κ ℝ} (hG : G_red.PosSemidef) : (U * G_red * Uᵀ).PosSemidef := by
  classical
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hG.mul_mul_conjTranspose_same U

/-- Rank bound for the lifted covariance: `(U * G_red * Uᵀ).rank ≤ Fintype.card κ`. -/
theorem rank_liftSubspace_le {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι κ ℝ)
    (G_red : Matrix κ κ ℝ) :
    (U * G_red * Uᵀ).rank ≤ Fintype.card κ :=
  (Matrix.rank_mul_le_left (U * G_red) Uᵀ).trans
    ((Matrix.rank_mul_le_left U G_red).trans U.rank_le_card_width)

/-- Any matrix `U : Matrix ι κ ℝ` with orthonormal columns (`Uᵀ * U = 1`) satisfies
`Fintype.card κ ≤ Fintype.card ι`. -/
theorem card_le_of_transpose_mul_self_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (U : Matrix ι κ ℝ) (hU : Uᵀ * U = 1) :
    Fintype.card κ ≤ Fintype.card ι := by
  calc Fintype.card κ = (1 : Matrix κ κ ℝ).rank := (Matrix.rank_one (R := ℝ) (n := κ)).symm
    _ = (Uᵀ * U).rank := by rw [hU]
    _ ≤ U.rank := Matrix.rank_mul_le_right Uᵀ U
    _ ≤ Fintype.card ι := U.rank_le_card_height

/-- **Appendix F square-root reduction**: when `Uᵀ * U = 1` and `G_red.PosSemidef`,
`CFC.sqrt (U * G_red * Uᵀ) = U * CFC.sqrt G_red * Uᵀ`. -/
theorem sqrt_liftSubspace_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ ℝ) (hU : Uᵀ * U = 1) {G_red : Matrix κ κ ℝ} (hG : G_red.PosSemidef) :
    (have : DecidableEq ι := Classical.decEq ι; CFC.sqrt (U * G_red * Uᵀ)) =
      U * CFC.sqrt G_red * Uᵀ := by
  classical
  let R : Matrix ι ι ℝ := U * CFC.sqrt G_red * Uᵀ
  have hsqrt_psd : (CFC.sqrt G_red).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G_red)
  have hR_psd : R.PosSemidef := posSemidef_liftSubspace U hsqrt_psd
  have hR_nonneg : (0 : Matrix ι ι ℝ) ≤ R := Matrix.nonneg_iff_posSemidef.2 hR_psd
  have hsq : R ^ 2 = U * G_red * Uᵀ := by
    rw [pow_two]
    calc (U * CFC.sqrt G_red * Uᵀ) * (U * CFC.sqrt G_red * Uᵀ)
        = U * (CFC.sqrt G_red * (Uᵀ * U) * CFC.sqrt G_red) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt G_red * CFC.sqrt G_red) * Uᵀ := by rw [hU, Matrix.mul_one]
      _ = U * G_red * Uᵀ := by rw [CFC.sqrt_mul_sqrt_self G_red hG.nonneg]
  rw [← hsq, CFC.sqrt_sq R hR_nonneg]

/-- Trace invariance under orthonormal lifting: `(U * G_red * Uᵀ).trace = G_red.trace`. -/
theorem trace_liftSubspace_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ ℝ) (hU : Uᵀ * U = 1) (G_red : Matrix κ κ ℝ) :
    (U * G_red * Uᵀ).trace = G_red.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private lemma list_ofFn_eigenvalues₀_liftSubspace {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (U : Matrix ι κ ℝ) (hU : Uᵀ * U = 1)
    {G_red : Matrix κ κ ℝ} (hG : G_red.PosSemidef) :
    List.ofFn (posSemidef_liftSubspace U hG).isHermitian.eigenvalues₀ =
      List.ofFn hG.isHermitian.eigenvalues₀ ++
        List.replicate (Fintype.card ι - Fintype.card κ) (0 : ℝ) := by
  have hcard := card_le_of_transpose_mul_self_eq_one U hU
  have hchar : (U * G_red * Uᵀ).charpoly =
      Polynomial.X ^ (Fintype.card ι - Fintype.card κ) * G_red.charpoly := by
    have hmul : (U * G_red) * Uᵀ = U * G_red * Uᵀ := rfl
    rw [← hmul, Matrix.charpoly_mul_comm_of_le (U * G_red) Uᵀ hcard, ← Matrix.mul_assoc, hU,
      Matrix.one_mul]
  have hroots : (U * G_red * Uᵀ).charpoly.roots =
      Multiset.replicate (Fintype.card ι - Fintype.card κ) 0 + G_red.charpoly.roots := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Matrix.charpoly_monic G_red).ne_zero),
      Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton]
  let target : List ℝ :=
    List.ofFn hG.isHermitian.eigenvalues₀ ++
      List.replicate (Fintype.card ι - Fintype.card κ) (0 : ℝ)
  have hG_coe : (List.ofFn hG.isHermitian.eigenvalues₀ : Multiset ℝ) = G_red.charpoly.roots := by
    have hG_roots : List.ofFn hG.isHermitian.eigenvalues₀ = G_red.charpoly.roots.sort (· ≥ ·) := by
      simpa [RCLike.re_to_real] using hG.isHermitian.sort_roots_charpoly_eq_eigenvalues₀.symm
    rw [hG_roots, Multiset.sort_eq]
  have hmult : (U * G_red * Uᵀ).charpoly.roots = (target : Multiset ℝ) := by
    simp only [target]
    rw [← Multiset.coe_add, Multiset.coe_replicate, hG_coe, hroots, add_comm]
  have hsorted_target : List.Pairwise (· ≥ ·) target := by
    refine List.pairwise_append.mpr ⟨?_, ?_, fun x hx y hy ↦ ?_⟩
    · simp only [← List.sortedGE_iff_pairwise]
      exact hG.isHermitian.eigenvalues₀_antitone.sortedGE_ofFn
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
      exact hG.eigenvalues₀_nonneg i
  have hsort_target : (U * G_red * Uᵀ).charpoly.roots.sort (· ≥ ·) = target := by
    have hperm : ((U * G_red * Uᵀ).charpoly.roots.sort (· ≥ ·)).Perm target :=
      Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, hmult])
    exact hperm.eq_of_pairwise' (by simp) hsorted_target
  rw [← (posSemidef_liftSubspace U hG).isHermitian.sort_roots_charpoly_eq_eigenvalues₀]
  simpa [RCLike.re_to_real] using hsort_target

/-- **Appendix F spectrum preservation (nonzero block)**: the top `card κ` sorted eigenvalues of
`U * G_red * Uᵀ` coincide identically with the sorted eigenvalues of the `k × k` reduced matrix
`G_red`. -/
theorem eigenvalues₀_liftSubspace_castLE {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (U : Matrix ι κ ℝ) (hU : Uᵀ * U = 1) {G_red : Matrix κ κ ℝ}
    (hG : G_red.PosSemidef) (j : Fin (Fintype.card κ)) :
    (posSemidef_liftSubspace U hG).isHermitian.eigenvalues₀
        (Fin.castLE (card_le_of_transpose_mul_self_eq_one U hU) j) =
      hG.isHermitian.eigenvalues₀ j := by
  have hcard := card_le_of_transpose_mul_self_eq_one U hU
  have hlist := list_ofFn_eigenvalues₀_liftSubspace U hU hG
  have hidx := congrArg (fun l : List ℝ ↦ l[j.val]?) hlist
  have hlen : j.val < (List.ofFn hG.isHermitian.eigenvalues₀).length := by simp
  have hlen' : j.val <
      (List.ofFn (posSemidef_liftSubspace U hG).isHermitian.eigenvalues₀).length := by
    simpa using lt_of_lt_of_le j.isLt hcard
  rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen',
    List.getElem?_eq_getElem hlen] at hidx
  simpa [Fin.castLE] using Option.some.inj hidx

/-- **Appendix F spectrum preservation (zero tail)**: all remaining eigenvalues at index
`≥ Fintype.card κ` of `U * G_red * Uᵀ` vanish. -/
theorem eigenvalues₀_liftSubspace_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : Matrix ι κ ℝ) {G_red : Matrix κ κ ℝ} (hG : G_red.PosSemidef)
    (j : Fin (Fintype.card ι)) (hj : Fintype.card κ ≤ (j : ℕ)) :
    (posSemidef_liftSubspace U hG).isHermitian.eigenvalues₀ j = 0 :=
  (posSemidef_liftSubspace U hG).eigenvalues₀_eq_zero_of_rank_le (rank_liftSubspace_le U G_red) j hj

/-- Reduced `k × k` covariance matrix `G_red = Uᵀ * Γ * U` in the subspace spanned by columns of
`U : Matrix ι κ ℝ`. -/
def reducedCdcMatrix {ι κ : Type*} [Fintype ι] (U : Matrix ι κ ℝ) (Γ : Matrix ι ι ℝ) :
    Matrix κ κ ℝ :=
  Uᵀ * Γ * U

theorem reducedCdcMatrix_def {ι κ : Type*} [Fintype ι] (U : Matrix ι κ ℝ) (Γ : Matrix ι ι ℝ) :
    reducedCdcMatrix U Γ = Uᵀ * Γ * U := by
  rw [reducedCdcMatrix]

/-- When `Γ` is PSD, `reducedCdcMatrix U Γ` is PSD. -/
theorem posSemidef_reducedCdcMatrix {ι κ : Type*} [Fintype ι] [Finite κ] (U : Matrix ι κ ℝ)
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) :
    (reducedCdcMatrix U Γ).PosSemidef := by
  classical
  rw [reducedCdcMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.conjTranspose_mul_mul_same U

/-- If every neighbour difference `x j - localMean P x i` lies in the column space of `U`
(satisfying `U *ᵥ (Uᵀ *ᵥ v) = v`), then lifting `reducedCdcMatrix U (localCdcMatrix P x i)`
recovers `localCdcMatrix P x i` exactly. -/
theorem liftSubspace_reducedCdcMatrix_localCdcMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : ℕ} (P : Fin N → Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ ι) (i : Fin N)
    (U : Matrix ι κ ℝ)
    (hproj : ∀ j : Fin N,
      U *ᵥ (Uᵀ *ᵥ (fun a ↦ (x j - localMean P x i) a)) = fun a ↦ (x j - localMean P x i) a) :
    U * reducedCdcMatrix U (localCdcMatrix P x i) * Uᵀ = localCdcMatrix P x i := by
  have hmul_vec : ∀ (M : Matrix ι ι ℝ) (v w : ι → ℝ),
      M * Matrix.vecMulVec v w = Matrix.vecMulVec (M *ᵥ v) w := by
    intro M v w
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  have hvec_mul : ∀ (v w : ι → ℝ) (M : Matrix ι ι ℝ),
      Matrix.vecMulVec v w * M = Matrix.vecMulVec v (Mᵀ *ᵥ w) := by
    intro v w M
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      mul_left_comm, mul_comm]
  have hvec : ∀ v : ι → ℝ, U *ᵥ (Uᵀ *ᵥ v) = v →
      U * (Uᵀ * Matrix.vecMulVec v v * U) * Uᵀ = Matrix.vecMulVec v v := by
    intro v hv
    have hreassoc :
        U * (Uᵀ * Matrix.vecMulVec v v * U) * Uᵀ = (U * Uᵀ) * Matrix.vecMulVec v v * (U * Uᵀ) := by
      simp only [Matrix.mul_assoc]
    have hsym : (U * Uᵀ)ᵀ = U * Uᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hreassoc, hmul_vec, hvec_mul, hsym, ← Matrix.mulVec_mulVec, hv]
  rw [reducedCdcMatrix_def, localCdcMatrix_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hvec _ (hproj j)]

/-- **Constructive Appendix F subspace existence**: for every `N`-sample local CDC matrix
`localCdcMatrix P x i`, there exists `r ≤ N` and an orthonormal basis matrix
`U : Matrix ι (Fin r) ℝ` (`Uᵀ * U = 1`) such that `localCdcMatrix P x i = U * G_red * Uᵀ`
with `G_red = reducedCdcMatrix U (localCdcMatrix P x i)` and
`CFC.sqrt (localCdcMatrix P x i) = U * CFC.sqrt G_red * Uᵀ`. -/
theorem exists_orthonormal_reduced_basis_localCdcMatrix {ι : Type*} [Fintype ι] {N : ℕ}
    {P : Fin N → Fin N → ℝ} (i : Fin N) (hnn : ∀ j, 0 ≤ P i j)
    (x : Fin N → EuclideanSpace ℝ ι) :
    ∃ (r : ℕ) (U : Matrix ι (Fin r) ℝ), r ≤ N ∧ Uᵀ * U = 1 ∧
      U * reducedCdcMatrix U (localCdcMatrix P x i) * Uᵀ = localCdcMatrix P x i ∧
      (have : DecidableEq ι := Classical.decEq ι; CFC.sqrt (localCdcMatrix P x i)) =
        U * CFC.sqrt (reducedCdcMatrix U (localCdcMatrix P x i)) * Uᵀ := by
  classical
  let S : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Submodule.span ℝ (Set.range fun j : Fin N ↦ x j - localMean P x i)
  let r : ℕ := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin r) ℝ S := stdOrthonormalBasis ℝ S
  let U : Matrix ι (Fin r) ℝ := Matrix.of fun a k ↦ (b k : EuclideanSpace ℝ ι) a
  have hU : Uᵀ * U = 1 := by
    ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪(b k₁ : EuclideanSpace ℝ ι), (b k₂ : EuclideanSpace ℝ ι)⟫ =
        if k₁ = k₂ then (1 : ℝ) else 0 := by
      change ⟪b k₁, b k₂⟫ = _
      exact (orthonormal_iff_ite.mp b.orthonormal) k₁ k₂
    rw [PiLp.inner_apply] at hinner
    refine Eq.trans ?_ hinner
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [U, Matrix.transpose_apply, Matrix.of_apply]
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hproj : ∀ j : Fin N,
      U *ᵥ (Uᵀ *ᵥ (fun a ↦ (x j - localMean P x i) a)) = fun a ↦ (x j - localMean P x i) a := by
    intro j
    let v : S := ⟨x j - localMean P x i, Submodule.subset_span ⟨j, rfl⟩⟩
    have hv : ∑ k : Fin r, ⟪b k, v⟫ • b k = v := b.sum_repr' v
    have hv_coe : ∑ k : Fin r, ⟪(b k : EuclideanSpace ℝ ι), x j - localMean P x i⟫ •
        (b k : EuclideanSpace ℝ ι) = x j - localMean P x i := by
      have hval := congrArg (Subtype.val : S → EuclideanSpace ℝ ι) hv
      simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_inner, v] using hval
    ext a
    have ha := congrArg (fun z : EuclideanSpace ℝ ι ↦ z a) hv_coe
    rw [WithLp.ofLp_sum, Finset.sum_apply] at ha
    have ha' : ∑ k : Fin r, U a k * (∑ a' : ι, U a' k * (x j - localMean P x i) a') =
        (x j - localMean P x i) a := by
      refine Eq.trans ?_ ha
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
      dsimp only [U, Matrix.of_apply]
      rw [mul_comm ((b k : EuclideanSpace ℝ ι) a)]
      congr 1
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    refine Eq.trans ?_ ha'
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  have hr : r ≤ N := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hlift := liftSubspace_reducedCdcMatrix_localCdcMatrix P x i U hproj
  have hGred : (reducedCdcMatrix U (localCdcMatrix P x i)).PosSemidef :=
    posSemidef_reducedCdcMatrix U (posSemidef_localCdcMatrix i hnn x)
  have hsqrt : CFC.sqrt (localCdcMatrix P x i) =
      U * CFC.sqrt (reducedCdcMatrix U (localCdcMatrix P x i)) * Uᵀ := by
    conv_lhs => rw [← hlift]
    exact sqrt_liftSubspace_eq U hU hGred
  exact ⟨r, U, hr, hU, hlift, hsqrt⟩

end ReducedSubspace

end Papers.arxiv_2510_05930
