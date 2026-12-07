module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_00940.AlternativePCA
public import Papers.arxiv_2505_00940.DualSubgradient
public import Papers.arxiv_2505_00940.StatisticalConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Joint Intended-Domain Non-Vacuity Witness for Multi-Source StablePCA

This module constructs a concrete, heterogeneous, multi-source random feature model on canonical
matrix and product-probability carriers ($L = 2$, $d = 3$, $k = 1$, $n_l = 8$, $T = 5$, $t = 3$)
and proves that all standing assumptions and hypotheses of the deterministic and finite-sample
main theorems of Wang, Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`) hold simultaneously with a
strictly positive high-probability lower bound $1 - 2 L e^{-t} > 4 / 5 > 1 / 2$:

1. **Heterogeneous positive-definite source covariances (`witnessSigma`)**: models two sources
   sharing a latent top principal direction $e_0$ ($\lambda_1 \ge 4$) with swapped secondary
   variances along $e_1, e_2$ ($\Sigma^{(1)} = \mathrm{Diag}(5, 2, 1) \ne \Sigma^{(2)} =
   \mathrm{Diag}(4, 1, 2)$, $\rho_{\max} = 5$), mirroring the multi-source latent-factor geometry
   of Section 2.3.
2. **Exact dual objective, unique dual optimizer, and Fantope tightness**: proves
   $\phi(\omega) = 4 + \omega_0$ on $\Delta^2$, uniquely minimized at $\omega^* = (0, 1)$ with
   sorted eigendecomposition $\Sigma(\omega^*) = U \mathrm{Diag}(4, 2, 1) U^\top$, strict eigengap
   $\delta_* = 4 - 2 = 2 > 0$, Fréchet differentiability of $\phi$ at $\omega^*$, and Fantope
   tightness recovering $P^* = \mathrm{Diag}(1, 0, 0) \in \mathcal{P}^1$.
3. **Genuine i.i.d. multi-source Rademacher sample model**: constructs the finite product sample
   space `WitnessSampleSpace` equipped with `witnessMeasure` and scaled Rademacher samples
   `witnessSamples`, verifying `SubgaussianSourceSamples` with $\sigma = 4$.
4. **Joint instantiation (`witness_joint_main_theorems_nonvacuous`)**: simultaneously instantiates
   Fantope tightness, deterministic Mirror-Prox and dual subgradient rates (Algorithms 1, 2, 3),
   and all five finite-sample high-probability bounds (Theorems 2, 3, 5, 6, and Equation (23)),
   showing every individual event has probability $> 1 / 2$ and their joint intersection is
   nonempty.

## Main declarations

- `Papers.arxiv_2505_00940.nonVacuity_prob_lower_bound_pos`: strict positivity bound
  $1 / 2 < 1 - 2 \cdot 2 \cdot e^{-3}$.
- `Papers.arxiv_2505_00940.witnessSigma`, `Papers.arxiv_2505_00940.witnessOmegaStar`,
  `Papers.arxiv_2505_00940.witnessPermU`: heterogeneous positive-definite source matrices,
  unique dual optimizer, and eigengap basis.
- `Papers.arxiv_2505_00940.WitnessSampleSpace`, `Papers.arxiv_2505_00940.witnessMeasure`,
  `Papers.arxiv_2505_00940.witnessSamples`,
  `Papers.arxiv_2505_00940.subgaussianSourceSamples_witness`: multi-source i.i.d. Rademacher
  probability model satisfying `SubgaussianSourceSamples`.
- `Papers.arxiv_2505_00940.witness_joint_main_theorems_nonvacuous`: combined non-vacuity theorem
  instantiating all main deterministic and statistical guarantees on a single model.

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`):
  - Section 2.3 (multi-source shared principal subspace geometry): `witnessSigma`, `witnessSamples`.
  - Sections 4–6 and Appendices A–C (Condition 1, Theorems 1–6, Equation (23), Algorithm 2,
    Algorithm 3): `subgaussianSourceSamples_witness`, `witness_joint_main_theorems_nonvacuous`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

/-! ### 1. Numerical Tail Bound and Heterogeneous Source Second-Moment Matrices -/

section PopulationModel

private lemma four_fifths_lt_prob_lower_bound :
    (4 / 5 : ℝ) < 1 - 2 * (2 : ℝ) * Real.exp (-3) := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : (20 : ℝ) < Real.exp 3 := by
    have hpow : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    rw [hpow]
    nlinarith
  have hmul : Real.exp 3 * Real.exp (-3) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_pos : 0 < Real.exp (-3) := Real.exp_pos (-3)
  nlinarith

/-- Strict lower bound `1 / 2 < 1 - 2 * 2 * exp (-3)` ensuring that the high-probability events at
`L = 2` and `t = 3` hold with probability strictly exceeding `1 / 2`. -/
theorem nonVacuity_prob_lower_bound_pos :
    (1 / 2 : ℝ) < 1 - 2 * (2 : ℝ) * Real.exp (-3) :=
  lt_trans (by norm_num) four_fifths_lt_prob_lower_bound

/-- Heterogeneous two-source `3 × 3` population second-moment family with shared top principal
direction `e_0` (`5` and `4`) and swapped secondary variances along `e_1, e_2`. -/
def witnessSigma (l : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  if l = 0 then Matrix.diagonal ![5, 2, 1] else Matrix.diagonal ![4, 1, 2]

theorem witnessSigma_def (l : Fin 2) :
    witnessSigma l = if l = 0 then Matrix.diagonal ![5, 2, 1] else Matrix.diagonal ![4, 1, 2] := by
  rfl

@[simp, grind =]
theorem witnessSigma_zero : witnessSigma 0 = Matrix.diagonal ![5, 2, 1] := by
  simp [witnessSigma_def]

@[simp, grind =]
theorem witnessSigma_one : witnessSigma 1 = Matrix.diagonal ![4, 1, 2] := by
  simp [witnessSigma_def]

/-- The two source second-moment matrices are distinct (genuine distributional heterogeneity). -/
theorem witnessSigma_ne : witnessSigma 0 ≠ witnessSigma 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  norm_num [witnessSigma_zero, witnessSigma_one] at h00

/-- Every source matrix `witnessSigma l` is symmetric. -/
theorem isSymm_witnessSigma (l : Fin 2) : (witnessSigma l).IsSymm := by
  fin_cases l <;> simp [Matrix.isSymm_diagonal]

/-- Every source matrix `witnessSigma l` is strictly positive definite. -/
theorem posDef_witnessSigma (l : Fin 2) : (witnessSigma l).PosDef := by
  fin_cases l
  · simp only [Fin.zero_eta, Fin.isValue, witnessSigma_zero]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · simp only [Fin.mk_one, Fin.isValue, witnessSigma_one]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Every source matrix `witnessSigma l` is positive semidefinite. -/
theorem posSemidef_witnessSigma (l : Fin 2) : (witnessSigma l).PosSemidef :=
  (posDef_witnessSigma l).posSemidef

/-- The spectral norm of `witnessSigma 0 = Diag(5, 2, 1)` equals `5`. -/
theorem spectralNorm_witnessSigma_zero : Matrix.spectralNorm (witnessSigma 0) = 5 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : ((witnessSigma 0).toEuclideanLin x) 0 = 5 * x 0 := by
      change ((witnessSigma 0) *ᵥ x.ofLp) 0 = 5 * x.ofLp 0
      simp [witnessSigma_zero, Matrix.mulVec_diagonal]
    have h1 : ((witnessSigma 0).toEuclideanLin x) 1 = 2 * x 1 := by
      change ((witnessSigma 0) *ᵥ x.ofLp) 1 = 2 * x.ofLp 1
      simp [witnessSigma_zero, Matrix.mulVec_diagonal]
    have h2 : ((witnessSigma 0).toEuclideanLin x) 2 = x 2 := by
      change ((witnessSigma 0) *ᵥ x.ofLp) 2 = x.ofLp 2
      simp [witnessSigma_zero, Matrix.mulVec_diagonal]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · have hv : dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] ≤ 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hle := abs_dotProduct_mulVec_le_spectralNorm (witnessSigma 0) hv
    simpa [witnessSigma_zero, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three] using hle

/-- The spectral norm of `witnessSigma 1 = Diag(4, 1, 2)` equals `4`. -/
theorem spectralNorm_witnessSigma_one : Matrix.spectralNorm (witnessSigma 1) = 4 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : ((witnessSigma 1).toEuclideanLin x) 0 = 4 * x 0 := by
      change ((witnessSigma 1) *ᵥ x.ofLp) 0 = 4 * x.ofLp 0
      simp [witnessSigma_one, Matrix.mulVec_diagonal]
    have h1 : ((witnessSigma 1).toEuclideanLin x) 1 = x 1 := by
      change ((witnessSigma 1) *ᵥ x.ofLp) 1 = x.ofLp 1
      simp [witnessSigma_one, Matrix.mulVec_diagonal]
    have h2 : ((witnessSigma 1).toEuclideanLin x) 2 = 2 * x 2 := by
      change ((witnessSigma 1) *ᵥ x.ofLp) 2 = 2 * x.ofLp 2
      simp [witnessSigma_one, Matrix.mulVec_diagonal]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · have hv : dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] ≤ 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hle := abs_dotProduct_mulVec_le_spectralNorm (witnessSigma 1) hv
    simpa [witnessSigma_one, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three] using hle

/-- The maximum source operator norm `maxSourceOpNorm witnessSigma` equals `5`. -/
theorem maxSourceOpNorm_witnessSigma : maxSourceOpNorm witnessSigma = 5 := by
  refine le_antisymm ?_ ?_
  · rw [maxSourceOpNorm_def]
    refine ciSup_le fun l ↦ ?_
    fin_cases l
    · exact spectralNorm_witnessSigma_zero.le
    · exact spectralNorm_witnessSigma_one.le.trans (by norm_num)
  · simpa only [spectralNorm_witnessSigma_zero] using
      spectralNorm_le_maxSourceOpNorm witnessSigma 0

end PopulationModel

/-! ### 2. Dual Eigenvalue-Sum Objective, Unique Dual Optimizer, and Fantope Tightness -/

section DualAndTightness

/-- The unique dual minimizer `ω* = ![0, 1]` on `probSimplex 2` for `witnessSigma`. -/
def witnessOmegaStar : Fin 2 → ℝ := ![0, 1]

theorem witnessOmegaStar_def : witnessOmegaStar = ![0, 1] := by rfl

@[simp, grind =]
theorem witnessOmegaStar_zero : witnessOmegaStar 0 = 0 := by
  simp [witnessOmegaStar_def]

@[simp, grind =]
theorem witnessOmegaStar_one : witnessOmegaStar 1 = 1 := by
  simp [witnessOmegaStar_def]

/-- `witnessOmegaStar` belongs to `probSimplex 2`. -/
theorem witnessOmegaStar_mem_probSimplex : witnessOmegaStar ∈ probSimplex 2 := by
  rw [mem_probSimplex_iff_coords]
  refine ⟨fun l ↦ by fin_cases l <;> simp, ?_⟩
  simp [Fin.sum_univ_two]

/-- Orthogonal `3 × 3` permutation matrix swapping indices `1` and `2` (`Equiv.swap 1 2`). -/
def witnessPermU : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if Equiv.swap (1 : Fin 3) 2 i = j then 1 else 0

theorem witnessPermU_def :
    witnessPermU = Matrix.of fun i j ↦ if Equiv.swap (1 : Fin 3) 2 i = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem witnessPermU_apply (i j : Fin 3) :
    witnessPermU i j = if Equiv.swap (1 : Fin 3) 2 i = j then 1 else 0 := by
  simp [witnessPermU_def]

/-- `witnessPermU` is an orthogonal `3 × 3` matrix. -/
theorem witnessPermU_mem_orthogonalGroup : witnessPermU ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Equiv.swap_apply_def]

/-- The rank-`1` top eigenprojector associated with `witnessPermU` is `Diag(1, 0, 0)`. -/
theorem topKProjector_witnessPermU :
    topKProjector 1 witnessPermU = Matrix.diagonal ![1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topKProjector_def, topKDiag_def, Matrix.mul_apply, Equiv.swap_apply_def]

/-- Explicit diagonal formula for the mixture covariance `weightedCov witnessSigma ω`. -/
theorem weightedCov_witnessSigma (ω : Fin 2 → ℝ) :
    weightedCov witnessSigma ω =
      Matrix.diagonal ![5 * ω 0 + 4 * ω 1, 2 * ω 0 + ω 1, ω 0 + 2 * ω 1] := by
  ext i j
  rw [weightedCov_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Sorted eigendecomposition `Σ(ω*) = U Diag(4, 2, 1) Uᵀ` at `witnessOmegaStar`. -/
theorem isSortedEigenDecomp_witnessOmegaStar :
    Matrix.IsSortedEigenDecomp (weightedCov witnessSigma witnessOmegaStar) ![4, 2, 1]
      witnessPermU := by
  rw [Matrix.isSortedEigenDecomp_iff]
  refine ⟨witnessPermU_mem_orthogonalGroup, ?_, ?_⟩
  · intro i j hij
    (fin_cases i <;> fin_cases j <;> simp_all); norm_num
  · ext i j
    rw [weightedCov_witnessSigma]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Equiv.swap_apply_def]

/-- On `probSimplex 2`, the dual top-`1` eigenvalue objective equals `4 + ω 0`. -/
theorem dualEigenSum_witnessSigma_eq {ω : Fin 2 → ℝ} (hω : ω ∈ probSimplex 2) :
    dualEigenSum witnessSigma 1 ω = 4 + ω 0 := by
  rcases mem_probSimplex_iff_coords.mp hω with ⟨hnn, hsum⟩
  rw [Fin.sum_univ_two] at hsum
  have h0 : 0 ≤ ω 0 := hnn 0
  have h1 : 0 ≤ ω 1 := hnn 1
  have hP_rk : Matrix.diagonal (![1, 0, 0] : Fin 3 → ℝ) ∈ rankKProjectors 3 1 := by
    rw [← topKProjector_witnessPermU]
    exact topKProjector_mem_rankKProjectors (by decide) witnessPermU_mem_orthogonalGroup
  have hP_fan : Matrix.diagonal (![1, 0, 0] : Fin 3 → ℝ) ∈ fantope 3 1 :=
    rankKProjectors_subset_fantope 3 1 hP_rk
  have hP_tr : traceInner (weightedCov witnessSigma ω) (Matrix.diagonal ![1, 0, 0]) =
      4 + ω 0 := by
    rw [weightedCov_witnessSigma, traceInner_apply]
    simp [Fin.sum_univ_three]
    linarith
  refine le_antisymm ?_ ?_
  · rw [dualEigenSum_def]
    refine csSup_le ⟨4 + ω 0, Matrix.diagonal ![1, 0, 0], hP_fan, hP_tr⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    dsimp only
    have hM0 : 0 ≤ M 0 0 := diag_nonneg_of_mem_fantope hM 0
    have hM1 : 0 ≤ M 1 1 := diag_nonneg_of_mem_fantope hM 1
    have hM2 : 0 ≤ M 2 2 := diag_nonneg_of_mem_fantope hM 2
    have hMtr : M 0 0 + M 1 1 + M 2 2 = 1 := by
      simpa [Matrix.trace, Fin.sum_univ_three] using trace_of_mem_fantope hM
    have hexp : traceInner (weightedCov witnessSigma ω) M =
        (5 * ω 0 + 4 * ω 1) * M 0 0 + (2 * ω 0 + ω 1) * M 1 1 + (ω 0 + 2 * ω 1) * M 2 2 := by
      rw [weightedCov_witnessSigma, traceInner_apply]
      simp [Fin.sum_univ_three]
    rw [hexp]
    nlinarith
  · rw [← hP_tr]
    exact traceInner_weightedCov_le_dualEigenSum witnessSigma ω hP_fan

/-- `witnessOmegaStar = ![0, 1]` uniquely minimizes `dualEigenSum witnessSigma 1` over
`probSimplex 2`, with minimum value `4`. -/
theorem witnessOmegaStar_unique_dual_opt :
    dualEigenSum witnessSigma 1 witnessOmegaStar = 4 ∧
      ∀ ω ∈ probSimplex 2,
        dualEigenSum witnessSigma 1 witnessOmegaStar ≤ dualEigenSum witnessSigma 1 ω ∧
          (dualEigenSum witnessSigma 1 ω = dualEigenSum witnessSigma 1 witnessOmegaStar ↔
            ω = witnessOmegaStar) := by
  have hval : dualEigenSum witnessSigma 1 witnessOmegaStar = 4 := by
    rw [dualEigenSum_witnessSigma_eq witnessOmegaStar_mem_probSimplex, witnessOmegaStar_zero,
      add_zero]
  refine ⟨hval, fun ω hω ↦ ?_⟩
  rcases mem_probSimplex_iff_coords.mp hω with ⟨hnn, hsum⟩
  rw [Fin.sum_univ_two] at hsum
  rw [dualEigenSum_witnessSigma_eq hω, hval]
  refine ⟨by linarith [hnn 0], ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩⟩
  have hω0 : ω 0 = 0 := by linarith
  have hω1 : ω 1 = 1 := by linarith
  ext l
  fin_cases l <;> simp [hω0, hω1]

private lemma witness_primal_opt_diag :
    let PStar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    PStar ∈ fantope 3 1 ∧
      ∀ M ∈ fantope 3 1,
        (⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) M) ≤
          ⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) PStar := by
  intro PStar
  have hP_rk : PStar ∈ rankKProjectors 3 1 := by
    dsimp only [PStar]
    rw [← topKProjector_witnessPermU]
    exact topKProjector_mem_rankKProjectors (by decide) witnessPermU_mem_orthogonalGroup
  have hP_fan : PStar ∈ fantope 3 1 := rankKProjectors_subset_fantope 3 1 hP_rk
  refine ⟨hP_fan, fun M hM ↦ ?_⟩
  have _ : Nonempty (probSimplex 2) := ⟨⟨witnessOmegaStar, witnessOmegaStar_mem_probSimplex⟩⟩
  have hlow : (4 : ℝ) ≤ ⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) PStar := by
    refine le_ciInf fun ω ↦ ?_
    rcases mem_probSimplex_iff_coords.mp ω.2 with ⟨hnn, hsum⟩
    rw [Fin.sum_univ_two] at hsum
    have htr : traceInner (weightedCov witnessSigma ω.1) PStar = 4 + ω.1 0 := by
      dsimp only [PStar]
      rw [weightedCov_witnessSigma, traceInner_apply]
      simp [Fin.sum_univ_three]
      linarith
    linarith [hnn 0]
  have hbdd : BddBelow
      (Set.range fun ω : probSimplex 2 ↦ traceInner (weightedCov witnessSigma ω.1) M) := by
    refine ⟨-(5 : ℝ), ?_⟩
    rintro _ ⟨ω, rfl⟩
    dsimp only
    have habs := abs_traceInner_weightedCov_le_maxSourceOpNorm_mul_traceNorm witnessSigma ω.2
      (isSymm_of_mem_fantope hM)
    rw [maxSourceOpNorm_witnessSigma, traceNorm_of_mem_fantope hM, Nat.cast_one, mul_one] at habs
    linarith [neg_abs_le (traceInner (weightedCov witnessSigma ω.1) M)]
  have hup : (⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) M) ≤ 4 :=
    (ciInf_le hbdd ⟨witnessOmegaStar, witnessOmegaStar_mem_probSimplex⟩).trans
      ((traceInner_weightedCov_le_dualEigenSum witnessSigma witnessOmegaStar hM).trans_eq
        witnessOmegaStar_unique_dual_opt.1)
  exact hup.trans hlow

end DualAndTightness

/-! ### 3. Multi-Source I.I.D. Rademacher Sample Model and `SubgaussianSourceSamples` -/

section RademacherSampleModel

/-- Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem radSign_def (b : Bool) : radSign b = if b then 1 else -1 := by rfl

@[simp, grind =]
theorem radSign_true : radSign true = 1 := by rfl

@[simp, grind =]
theorem radSign_false : radSign false = -1 := by rfl

@[simp, grind =]
theorem radSign_sq (b : Bool) : radSign b * radSign b = 1 := by
  cases b <;> norm_num

/-- Coordinate standard-deviation scales generating `witnessSigma`:
`![√5, √2, 1]` for source `0` and `![2, 1, √2]` for source `1`. -/
noncomputable def witnessScale (l : Fin 2) : Fin 3 → ℝ :=
  if l = 0 then ![Real.sqrt 5, Real.sqrt 2, 1] else ![2, 1, Real.sqrt 2]

theorem witnessScale_def (l : Fin 2) :
    witnessScale l = if l = 0 then ![Real.sqrt 5, Real.sqrt 2, 1] else ![2, 1, Real.sqrt 2] := by
  rfl

@[simp, grind =]
theorem witnessScale_zero : witnessScale 0 = ![Real.sqrt 5, Real.sqrt 2, 1] := by
  simp [witnessScale_def]

@[simp, grind =]
theorem witnessScale_one : witnessScale 1 = ![2, 1, Real.sqrt 2] := by
  simp [witnessScale_def]

/-- Finite product sample space for `L = 2` sources, `n = 8` samples per source, and `d = 3`
Rademacher coordinates per sample. -/
abbrev WitnessSampleSpace : Type := ∀ _ : Fin 2, Fin 8 → Fin 3 → Bool

/-- Uniform probability measure on the single-vector sign cube `Fin 3 → Bool`. -/
noncomputable def witnessCellMeasure : Measure (Fin 3 → Bool) :=
  (8 : ℝ≥0∞)⁻¹ • ∑ x : Fin 3 → Bool, Measure.dirac x

theorem witnessCellMeasure_def :
    witnessCellMeasure = (8 : ℝ≥0∞)⁻¹ • ∑ x : Fin 3 → Bool, Measure.dirac x := by
  rfl

/-- `witnessCellMeasure` is a probability measure on `Fin 3 → Bool`. -/
instance instIsProbabilityMeasureWitnessCellMeasure :
    IsProbabilityMeasure witnessCellMeasure where
  measure_univ := by
    rw [witnessCellMeasure_def, smul_apply, sum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Product probability measure over `8` i.i.d. samples in a single source. -/
noncomputable def witnessSourceMeasure : Measure (Fin 8 → Fin 3 → Bool) :=
  Measure.pi fun _ : Fin 8 ↦ witnessCellMeasure

theorem witnessSourceMeasure_def :
    witnessSourceMeasure = Measure.pi fun _ : Fin 8 ↦ witnessCellMeasure := by
  rfl

/-- `witnessSourceMeasure` is a probability measure. -/
instance instIsProbabilityMeasureWitnessSourceMeasure :
    IsProbabilityMeasure witnessSourceMeasure := by
  rw [witnessSourceMeasure_def]
  infer_instance

/-- Joint product probability measure across both sources on `WitnessSampleSpace`. -/
noncomputable def witnessMeasure : Measure WitnessSampleSpace :=
  Measure.pi fun _ : Fin 2 ↦ witnessSourceMeasure

theorem witnessMeasure_def :
    witnessMeasure = Measure.pi fun _ : Fin 2 ↦ witnessSourceMeasure := by
  rfl

/-- `witnessMeasure` is a probability measure on `WitnessSampleSpace`. -/
instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure_def]
  infer_instance

/-- Multi-source scaled Rademacher feature vectors `X_{l,i}(ω)_a = witnessScale l a * radSign`. -/
noncomputable def witnessSamples (l : Fin 2) (i : Fin 8) (ω : WitnessSampleSpace) (a : Fin 3) :
    ℝ :=
  witnessScale l a * radSign (ω l i a)

theorem witnessSamples_def (l : Fin 2) (i : Fin 8) (ω : WitnessSampleSpace) (a : Fin 3) :
    witnessSamples l i ω a = witnessScale l a * radSign (ω l i a) := by
  rfl

@[simp, grind =]
theorem witnessSamples_apply (l : Fin 2) (i : Fin 8) (ω : WitnessSampleSpace) (a : Fin 3) :
    witnessSamples l i ω a = witnessScale l a * radSign (ω l i a) := by
  rfl

private noncomputable def witnessCellVec (l : Fin 2) (v : Fin 3 → Bool) : Fin 3 → ℝ :=
  fun a ↦ witnessScale l a * radSign (v a)

private lemma measurePreserving_source_eval (l : Fin 2) :
    MeasurePreserving (Function.eval l) witnessMeasure witnessSourceMeasure := by
  rw [witnessMeasure_def]
  exact measurePreserving_eval (fun _ : Fin 2 ↦ witnessSourceMeasure) l

private lemma measurePreserving_cell_eval (l : Fin 2) (i : Fin 8) :
    MeasurePreserving (fun ω : WitnessSampleSpace ↦ ω l i) witnessMeasure witnessCellMeasure := by
  have h_cell : MeasurePreserving (Function.eval i) witnessSourceMeasure witnessCellMeasure := by
    rw [witnessSourceMeasure_def]
    exact measurePreserving_eval (fun _ : Fin 8 ↦ witnessCellMeasure) i
  exact h_cell.comp (measurePreserving_source_eval l)

private lemma integral_witnessCellMeasure (f : (Fin 3 → Bool) → ℝ) :
    ∫ v, f v ∂witnessCellMeasure = (1 / 8 : ℝ) * ∑ v : Fin 3 → Bool, f v := by
  rw [witnessCellMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ Integrable.of_finite)]
  have htoReal : ((8 : ℝ≥0∞)⁻¹).toReal = (1 / 8 : ℝ) := by norm_num
  rw [htoReal, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact integral_dirac' f x Measurable.of_discrete.stronglyMeasurable

private lemma integral_comp_cell_eval (l : Fin 2) (i : Fin 8) (f : (Fin 3 → Bool) → ℝ) :
    ∫ ω, f (ω l i) ∂witnessMeasure = (1 / 8 : ℝ) * ∑ v : Fin 3 → Bool, f v := by
  have hmp := measurePreserving_cell_eval l i
  rw [← integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hmp.map_eq]
  exact integral_witnessCellMeasure f

private lemma sum_radSign_eq_zero (a : Fin 3) :
    ∑ v : Fin 3 → Bool, radSign (v a) = 0 := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun v ↦ (v 0, v 1, v 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun v ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  dsimp only [e]
  fin_cases a <;> simp [Fintype.sum_prod_type]

private lemma sum_radSign_mul_eq (a b : Fin 3) :
    ∑ v : Fin 3 → Bool, radSign (v a) * radSign (v b) = if a = b then 8 else 0 := by
  split_ifs with hab
  · subst hab
    simp [radSign_sq]
  · let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun v ↦ (v 0, v 1, v 2)
        invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        left_inv := fun v ↦ by ext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm]
    dsimp only [e]
    fin_cases a <;> fin_cases b <;> simp_all [Fintype.sum_prod_type]

private lemma witnessScale_sq_eq (l : Fin 2) (a : Fin 3) :
    witnessScale l a * witnessScale l a = witnessSigma l a a := by
  (fin_cases l <;> fin_cases a <;> simp); norm_num

private lemma witness_second_moment_eq (l : Fin 2) (i : Fin 8) (a b : Fin 3) :
    ∫ ω, witnessSamples l i ω a * witnessSamples l i ω b ∂witnessMeasure =
      witnessSigma l a b := by
  have hfun : (fun ω : WitnessSampleSpace ↦ witnessSamples l i ω a * witnessSamples l i ω b) =
      fun ω ↦ (witnessScale l a * witnessScale l b) * (radSign (ω l i a) * radSign (ω l i b)) := by
    ext ω
    simp only [witnessSamples_apply]
    ring
  rw [hfun]
  have hint := integral_comp_cell_eval l i
    (fun v ↦ (witnessScale l a * witnessScale l b) * (radSign (v a) * radSign (v b)))
  rw [hint, ← Finset.mul_sum, sum_radSign_mul_eq]
  split_ifs with hab
  · subst hab
    linarith [witnessScale_sq_eq l a]
  · rw [mul_zero, mul_zero]
    fin_cases l <;> simp [Matrix.diagonal_apply_ne _ hab]

private lemma witness_indep_samples (l : Fin 2) :
    ProbabilityTheory.iIndepFun (witnessSamples l) witnessMeasure := by
  let g : Fin 8 → (Fin 8 → Fin 3 → Bool) → Fin 3 → ℝ :=
    fun i ω_l ↦ witnessCellVec l (ω_l i)
  have hg_indep : ProbabilityTheory.iIndepFun g witnessSourceMeasure := by
    rw [witnessSourceMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hg_map := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun _ ↦ Measurable.of_discrete.aemeasurable)).mp hg_indep
  refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun _ ↦ Measurable.of_discrete.aemeasurable)).mpr ?_
  have hmp := (measurePreserving_source_eval l).map_eq
  have hlhs : witnessMeasure.map (fun ω i ↦ witnessSamples l i ω) =
      witnessSourceMeasure.map (fun ω_l i ↦ g i ω_l) := by
    rw [← hmp, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have hrhs : (fun i ↦ witnessMeasure.map (witnessSamples l i)) =
      fun i ↦ witnessSourceMeasure.map (g i) := by
    ext i : 1
    rw [← hmp, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [hlhs, hrhs, hg_map]

private lemma witness_dotProduct_integral_eq_zero (l : Fin 2) (i : Fin 8) (u : Fin 3 → ℝ) :
    ∫ ω, dotProduct (witnessSamples l i ω) u ∂witnessMeasure = 0 := by
  have hfun : (fun ω : WitnessSampleSpace ↦ dotProduct (witnessSamples l i ω) u) =
      fun ω ↦ ∑ a : Fin 3, (witnessScale l a * u a) * radSign (ω l i a) := by
    ext ω
    simp only [dotProduct, witnessSamples_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfun]
  have hint := integral_comp_cell_eval l i
    (fun v ↦ ∑ a : Fin 3, (witnessScale l a * u a) * radSign (v a))
  rw [hint, Finset.sum_comm]
  have hsum0 : ∑ a : Fin 3, ∑ x : Fin 3 → Bool, (witnessScale l a * u a) * radSign (x a) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.mul_sum, sum_radSign_eq_zero, mul_zero]
  rw [hsum0, mul_zero]

private lemma witness_dotProduct_mem_Icc (l : Fin 2) (i : Fin 8) (ω : WitnessSampleSpace)
    {u : Fin 3 → ℝ} (hu : dotProduct u u = 1) :
    dotProduct (witnessSamples l i ω) u ∈ Set.Icc (-Real.sqrt 8) (Real.sqrt 8) := by
  set v : Fin 3 → ℝ := witnessSamples l i ω
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 8 := by
    have hsq : ∀ a : Fin 3, v a ^ 2 = witnessSigma l a a := fun a ↦ by
      calc v a ^ 2 = (witnessScale l a * witnessScale l a) *
            (radSign (ω l i a) * radSign (ω l i a)) := by
            simp only [v, witnessSamples_apply]; ring
        _ = witnessSigma l a a := by rw [witnessScale_sq_eq, radSign_sq, mul_one]
    rw [hsq 0, hsq 1, hsq 2]
    fin_cases l <;> norm_num
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have hcs : (dotProduct v u) ^ 2 ≤ (Real.sqrt 8) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    have hexp : dotProduct v u = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hexp]
    nlinarith [sq_nonneg (v 0 * u 1 - v 1 * u 0), sq_nonneg (v 0 * u 2 - v 2 * u 0),
      sq_nonneg (v 1 * u 2 - v 2 * u 1)]
  exact abs_le_of_sq_le_sq' hcs (Real.sqrt_nonneg 8)

/-- The concrete two-source Rademacher sample model `(witnessMeasure, witnessSamples)` satisfies
`SubgaussianSourceSamples` with population matrices `witnessSigma` and sub-Gaussian parameter
`4`. -/
theorem subgaussianSourceSamples_witness :
    SubgaussianSourceSamples witnessMeasure (fun _ : Fin 2 ↦ 8) witnessSamples witnessSigma
      (4 : ℝ) where
  sigma_nonneg := by norm_num
  sigma_symm := isSymm_witnessSigma
  measurable_samples _ _ := Measurable.of_discrete
  indep_samples := witness_indep_samples
  identDistrib_samples l i j :=
    { aemeasurable_fst := Measurable.of_discrete.aemeasurable
      aemeasurable_snd := Measurable.of_discrete.aemeasurable
      map_eq := by
        change witnessMeasure.map (witnessCellVec l ∘ fun ω : WitnessSampleSpace ↦ ω l i) =
          witnessMeasure.map (witnessCellVec l ∘ fun ω : WitnessSampleSpace ↦ ω l j)
        rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
          ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
          (measurePreserving_cell_eval l i).map_eq,
          (measurePreserving_cell_eval l j).map_eq] }
  second_moment := witness_second_moment_eq
  subgaussian_proj l i u hu := by
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := witnessMeasure) (a := -Real.sqrt 8) (b := Real.sqrt 8)
      Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ witness_dotProduct_mem_Icc l i ω hu)
      (witness_dotProduct_integral_eq_zero l i u)
    refine ⟨HasSubgaussianMGF.memSubgaussianPsi2 hsg, ?_⟩
    have hc1 : (((‖Real.sqrt 8 - -Real.sqrt 8‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 8 := by
      push_cast
      rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 8),
        mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt (by norm_num)]
    have hnorm := HasSubgaussianMGF.subgaussianPsi2Norm_le hsg
    rw [hc1] at hnorm
    refine hnorm.trans ?_
    have h4_le : (4 : ℝ) ≤ Matrix.spectralNorm (witnessSigma l) := by
      fin_cases l
      · change (4 : ℝ) ≤ Matrix.spectralNorm (witnessSigma 0)
        rw [spectralNorm_witnessSigma_zero]; norm_num
      · change (4 : ℝ) ≤ Matrix.spectralNorm (witnessSigma 1)
        rw [spectralNorm_witnessSigma_one]
    calc Real.sqrt (6 * 8)
      _ ≤ Real.sqrt (16 * 4) := Real.sqrt_le_sqrt (by norm_num)
      _ = 4 * Real.sqrt 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 4),
          Real.sqrt_sq (by norm_num)]
      _ ≤ 4 * Real.sqrt (Matrix.spectralNorm (witnessSigma l)) := by gcongr

end RademacherSampleModel

/-! ### 4. Joint Non-Vacuity Theorem Across All Main Deterministic and Statistical Results -/

section JointNonVacuity

private lemma joint_five_events_pos_and_nonempty {E₁ E₂ E₃ E₄ E₅ : Set WitnessSampleSpace}
    (h₁ : (4 / 5 : ℝ) < witnessMeasure.real E₁)
    (h₂ : (4 / 5 : ℝ) < witnessMeasure.real E₂)
    (h₃ : (4 / 5 : ℝ) < witnessMeasure.real E₃)
    (h₄ : (4 / 5 : ℝ) < witnessMeasure.real E₄)
    (h₅ : (4 / 5 : ℝ) < witnessMeasure.real E₅) :
    0 < witnessMeasure.real (E₁ ∩ (E₂ ∩ (E₃ ∩ (E₄ ∩ E₅)))) ∧
      (E₁ ∩ (E₂ ∩ (E₃ ∩ (E₄ ∩ E₅)))).Nonempty := by
  let S := E₁ ∩ (E₂ ∩ (E₃ ∩ (E₄ ∩ E₅)))
  have hc_sub : Sᶜ ⊆ E₁ᶜ ∪ (E₂ᶜ ∪ (E₃ᶜ ∪ (E₄ᶜ ∪ E₅ᶜ))) := by
    intro ω hω
    simp only [S, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
    tauto
  have hcompl : ∀ E : Set WitnessSampleSpace,
      witnessMeasure.real Eᶜ = 1 - witnessMeasure.real E := fun E ↦ by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hle_union : witnessMeasure.real Sᶜ ≤
      witnessMeasure.real E₁ᶜ + witnessMeasure.real E₂ᶜ + witnessMeasure.real E₃ᶜ +
        witnessMeasure.real E₄ᶜ + witnessMeasure.real E₅ᶜ := by
    have u1 := (measureReal_mono hc_sub (measure_ne_top witnessMeasure _)).trans
      (measureReal_union_le E₁ᶜ _)
    have u2 := measureReal_union_le (μ := witnessMeasure) E₂ᶜ (E₃ᶜ ∪ (E₄ᶜ ∪ E₅ᶜ))
    have u3 := measureReal_union_le (μ := witnessMeasure) E₃ᶜ (E₄ᶜ ∪ E₅ᶜ)
    have u4 := measureReal_union_le (μ := witnessMeasure) E₄ᶜ E₅ᶜ
    linarith
  have hSc_lt : witnessMeasure.real Sᶜ < 1 := by
    rw [hcompl E₁, hcompl E₂, hcompl E₃, hcompl E₄, hcompl E₅] at hle_union
    linarith
  have hS_pos : 0 < witnessMeasure.real S := by
    have hS_eq := hcompl S
    linarith
  refine ⟨hS_pos, ?_⟩
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  change S = ∅ at hemp
  rw [hemp, measureReal_empty] at hS_pos
  exact lt_irrefl 0 hS_pos

/-- **Joint intended-domain non-vacuity witness**: on the single concrete heterogeneous two-source
model `(witnessSigma, witnessOmegaStar, witnessPermU, witnessMeasure, witnessSamples)` with
`L = 2`, `d = 3`, `k = 1`, `n = fun _ ↦ 8`, `n_min = 8`, `T = 5`, and `t = 3`:
1. `witnessSigma 0 ≠ witnessSigma 1` and every `witnessSigma l` is strictly positive definite;
2. `SubgaussianSourceSamples` holds with `σ = 4`;
3. the Fantope relaxation is tight with unique rank-`1` optimal projector `Diag(1, 0, 0)`,
   `dualEigenSum` is Fréchet differentiable at `witnessOmegaStar`, and the deterministic
   Mirror-Prox / subgradient / SquaredPCA / FairPCA bounds hold at `T = 5`;
4. all five finite-sample high-probability events hold individually with probability strictly
   greater than `1 / 2`, and their joint intersection has strictly positive probability (hence is
   nonempty). -/
theorem witness_joint_main_theorems_nonvacuous :
    let PStar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let Mhat : WitnessSampleSpace → Matrix (Fin 3) (Fin 3) ℝ := fun ω ↦
      let SigmaHat := empiricalSourceCov witnessSamples ω
      stablePcaAvgM SigmaHat 1 (stablePcaStepM SigmaHat 1) (stablePcaStepOmega SigmaHat 1) 5
    let Phat : WitnessSampleSpace → Matrix (Fin 3) (Fin 3) ℝ := fun ω ↦
      let SigmaHat := empiricalSourceCov witnessSamples ω
      stablePcaProjM SigmaHat 1 (stablePcaStepM SigmaHat 1) (stablePcaStepOmega SigmaHat 1) 5
    let τ : WitnessSampleSpace → ℝ := fun ω ↦
      let SigmaHat := empiricalSourceCov witnessSamples ω
      stablePcaCert SigmaHat 1 (stablePcaStepM SigmaHat 1) (stablePcaStepOmega SigmaHat 1) 5
    let u : ℝ := ((3 : ℝ) + 3) / (8 : ℝ)
    let s : ℝ := Real.sqrt ((1 : ℝ) * Real.log ((3 : ℝ) / (1 : ℝ)) * Real.log (2 : ℝ)) / (5 : ℝ)
    (witnessSigma 0 ≠ witnessSigma 1 ∧ ∀ l : Fin 2, (witnessSigma l).PosDef) ∧
      SubgaussianSourceSamples witnessMeasure (fun _ : Fin 2 ↦ 8) witnessSamples witnessSigma
        (4 : ℝ) ∧
      (PStar ∈ rankKProjectors 3 1 ∧
        (⨆ P : rankKProjectors 3 1,
            ⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) P.1) =
          (⨆ M : fantope 3 1,
            ⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) M.1) ∧
        (∀ M ∈ fantope 3 1,
          (∀ N ∈ fantope 3 1,
            (⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) N) ≤
              ⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) M) →
            M = PStar) ∧
        HasFDerivAt (dualEigenSum witnessSigma 1) (dualEigenSumGrad witnessSigma 1 witnessPermU)
          witnessOmegaStar) ∧
      ((⨆ M : fantope 3 1, worstCaseExplainedVar witnessSigma M.1) -
          worstCaseExplainedVar witnessSigma
            (stablePcaAvgM witnessSigma 1 (stablePcaStepM witnessSigma 1)
              (stablePcaStepOmega witnessSigma 1) 5) ≤
          8 * maxSourceOpNorm witnessSigma * (1 : ℝ) * s ∧
        dualEigenSum witnessSigma 1
            (dualSubgradAvg witnessSigma 1 isSymm_witnessSigma
              (Real.sqrt (2 * Real.log (2 : ℝ) / (5 : ℝ)) /
                ((1 : ℝ) * maxSourceOpNorm witnessSigma)) 5) -
          dualEigenSum witnessSigma 1 witnessOmegaStar ≤
          (1 : ℝ) * maxSourceOpNorm witnessSigma *
            Real.sqrt (2 * Real.log (2 : ℝ) / (5 : ℝ)) ∧
        (⨆ Q : rankKProjectors 3 1, worstCaseExplainedVar (squaredCovShift witnessSigma 1) Q.1) -
          worstCaseExplainedVar (squaredCovShift witnessSigma 1)
            (squaredPcaProjM witnessSigma 1 (stablePcaStepM (squaredCovShift witnessSigma 1) 1)
              (stablePcaStepOmega (squaredCovShift witnessSigma 1) 1) 5) ≤
          8 * maxSourceOpNorm (squaredCovShift witnessSigma 1) * (1 : ℝ) * s +
            squaredPcaCert witnessSigma 1 (stablePcaStepM (squaredCovShift witnessSigma 1) 1)
              (stablePcaStepOmega (squaredCovShift witnessSigma 1) 1) 5 ∧
        (⨆ Q : rankKProjectors 3 1, worstCaseExplainedVar (fairCovShift witnessSigma 1) Q.1) -
          worstCaseExplainedVar (fairCovShift witnessSigma 1)
            (fairPcaProjM witnessSigma 1 (stablePcaStepM (fairCovShift witnessSigma 1) 1)
              (stablePcaStepOmega (fairCovShift witnessSigma 1) 1) 5) ≤
          8 * maxSourceOpNorm (fairCovShift witnessSigma 1) * (1 : ℝ) * s +
            fairPcaCert witnessSigma 1 (stablePcaStepM (fairCovShift witnessSigma 1) 1)
              (stablePcaStepOmega (fairCovShift witnessSigma 1) 1) 5) ∧
      ∃ (C₂ C₃ C₅ C₆ C₂₃ : ℝ), 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₅ ∧ 0 < C₆ ∧ 0 < C₂₃ ∧
        let E₂ : Set WitnessSampleSpace := {ω |
          0 ≤ (⨆ M : fantope 3 1, worstCaseExplainedVar witnessSigma M.1) -
              worstCaseExplainedVar witnessSigma (Mhat ω) ∧
            (⨆ M : fantope 3 1, worstCaseExplainedVar witnessSigma M.1) -
                worstCaseExplainedVar witnessSigma (Mhat ω) ≤
              C₂ * (4 : ℝ) ^ 2 * maxSourceOpNorm witnessSigma * (1 : ℝ) *
                (Real.sqrt u + s)}
        let E₃ : Set WitnessSampleSpace := {ω |
          0 ≤ (⨆ P : rankKProjectors 3 1, worstCaseExplainedVar witnessSigma P.1) -
              worstCaseExplainedVar witnessSigma (Phat ω) ∧
            (⨆ P : rankKProjectors 3 1, worstCaseExplainedVar witnessSigma P.1) -
                worstCaseExplainedVar witnessSigma (Phat ω) ≤
              C₃ * (4 : ℝ) ^ 2 * maxSourceOpNorm witnessSigma * (1 : ℝ) *
                (Real.sqrt u + s) + τ ω}
        let E₅ : Set WitnessSampleSpace := {ω |
          (τ ω) ^ 2 ≤
            C₅ * (4 : ℝ) ^ 6 * (maxSourceOpNorm witnessSigma) ^ 3 *
              ((1 : ℝ) ^ 2 / (2 : ℝ)) * (Real.sqrt u + s)}
        let E₆ : Set WitnessSampleSpace := {ω |
          ‖Phat ω - PStar‖ ^ 2 ≤
            C₆ * (4 : ℝ) ^ 2 * maxSourceOpNorm witnessSigma * (1 : ℝ) / (2 : ℝ) *
              (Real.sqrt u + s)}
        let E₂₃ : Set WitnessSampleSpace := {ω |
          0 ≤ (⨆ P : rankKProjectors 3 1, worstCaseExplainedVar witnessSigma P.1) -
              worstCaseExplainedVar witnessSigma (Phat ω) ∧
            (⨆ P : rankKProjectors 3 1, worstCaseExplainedVar witnessSigma P.1) -
                worstCaseExplainedVar witnessSigma (Phat ω) ≤
              C₂₃ * (4 : ℝ) ^ 3 *
                Real.sqrt ((maxSourceOpNorm witnessSigma) ^ 3 / (2 : ℝ)) * (1 : ℝ) *
                (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ))}
        (1 / 2 : ℝ) < witnessMeasure.real E₂ ∧
          (1 / 2 : ℝ) < witnessMeasure.real E₃ ∧
          (1 / 2 : ℝ) < witnessMeasure.real E₅ ∧
          (1 / 2 : ℝ) < witnessMeasure.real E₆ ∧
          (1 / 2 : ℝ) < witnessMeasure.real E₂₃ ∧
          (E₂ ∩ (E₃ ∩ (E₅ ∩ (E₆ ∩ E₂₃)))).Nonempty := by
  intro PStar Mhat Phat τ u s
  have hω_opt : ∀ ω ∈ probSimplex 2,
      dualEigenSum witnessSigma 1 witnessOmegaStar ≤ dualEigenSum witnessSigma 1 ω :=
    fun ω hω ↦ (witnessOmegaStar_unique_dual_opt.2 ω hω).1
  have heig := isSortedEigenDecomp_witnessOmegaStar
  have hgap_pair : ∀ i j : Fin 3, i.1 < 1 → 1 ≤ j.1 → (![4, 2, 1] : Fin 3 → ℝ) j < ![4, 2, 1] i :=
    forall_lt_of_antitone_of_eigengap (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
      Nat.one_pos (by decide) (by norm_num)
  have htight_P := fantope_tight_of_eigengap (by decide) (by decide) witness_primal_opt_diag.1
    witness_primal_opt_diag.2 witnessOmegaStar_mem_probSimplex hω_opt heig hgap_pair
  have hP_eq : topKProjector 1 witnessPermU = PStar := topKProjector_witnessPermU
  have huniq : ∀ M ∈ fantope 3 1,
      (∀ N ∈ fantope 3 1,
        (⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) N) ≤
          ⨅ ω : probSimplex 2, traceInner (weightedCov witnessSigma ω.1) M) →
        M = PStar := fun M hM hM_opt ↦ by
    rw [← hP_eq]
    exact (fantope_tight_of_eigengap (by decide) (by decide) hM hM_opt
      witnessOmegaStar_mem_probSimplex hω_opt heig hgap_pair).1
  have hfderiv := hasFDerivAt_dualEigenSum_of_eigengap (by decide) heig hgap_pair
  have hmp1 := (stablePca_mirrorProx_opt_gap (L := 2) (d := 3) (k := 1) (T := 5)
    (by decide) (by decide) (by decide) (by decide) isSymm_witnessSigma).2
  have hG_pos : 0 < ((1 : ℕ) : ℝ) * maxSourceOpNorm witnessSigma := by
    rw [maxSourceOpNorm_witnessSigma]; norm_num
  have hdual2 := dualEigenSum_dualSubgradAvg_opt_step_le (L := 2) (d := 3) (k := 1) (T := 5)
    (by decide) (by decide) (by decide) witnessSigma isSymm_witnessSigma hG_pos
    witnessOmegaStar_mem_probSimplex
  have hsq3 := (squaredPcaProjM_opt_gap_le (L := 2) (d := 3) (k := 1) (T := 5)
    (by decide) (by decide) (by decide) (by decide) isSymm_witnessSigma).2
  have hfair3 := (fairPcaProjM_opt_gap_le (L := 2) (d := 3) (k := 1) (T := 5)
    (by decide) (by decide) (by decide) (by decide) isSymm_witnessSigma).2
  have ht_mem : (3 : ℝ) ∈ Set.Icc 0 (((8 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) := by norm_num
  have hδ_eq : (![4, 2, 1] : Fin 3 → ℝ) ⟨1 - 1, by omega⟩ -
      (![4, 2, 1] : Fin 3 → ℝ) ⟨1, by decide⟩ = (2 : ℝ) := by norm_num
  have hδ_pos : 0 < (![4, 2, 1] : Fin 3 → ℝ) ⟨1 - 1, by omega⟩ -
      (![4, 2, 1] : Fin 3 → ℝ) ⟨1, by decide⟩ := by rw [hδ_eq]; norm_num
  obtain ⟨C₂, hC₂, hthm2⟩ := exists_const_subgaussian_opt_gap
  obtain ⟨C₃, hC₃, hthm3⟩ := exists_const_subgaussian_proj_opt_gap
  obtain ⟨C₅, hC₅, hthm5⟩ := exists_const_subgaussian_cert_sq_le
  obtain ⟨C₆, hC₆, hthm6⟩ := exists_const_subgaussian_proj_point_conv
  obtain ⟨C₂₃, hC₂₃, hthm23⟩ := exists_const_subgaussian_original_opt_gap_fourth_root
  have hp2 := hthm2 (k := 1) (T := 5) (n_min := 8) subgaussianSourceSamples_witness
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ le_rfl) ht_mem
  have hp3 := hthm3 (k := 1) (T := 5) (n_min := 8) subgaussianSourceSamples_witness
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ le_rfl) ht_mem
  have hp5 := hthm5 (T := 5) (n_min := 8) subgaussianSourceSamples_witness
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ le_rfl)
    witnessOmegaStar_mem_probSimplex hω_opt heig hδ_pos ht_mem
  have hp6 := hthm6 (T := 5) (n_min := 8) subgaussianSourceSamples_witness
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ le_rfl)
    witnessOmegaStar_mem_probSimplex hω_opt heig hδ_pos ht_mem
  have hp23 := hthm23 (T := 5) (n_min := 8) subgaussianSourceSamples_witness
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ le_rfl)
    witnessOmegaStar_mem_probSimplex hω_opt heig hδ_pos ht_mem
  dsimp only at hdual2 hp2 hp3 hp5 hp6 hp23
  rw [hδ_eq] at hp5 hp6 hp23
  rw [hP_eq] at hp6
  simp only [Nat.cast_one, Nat.cast_ofNat] at hmp1 hdual2 hsq3 hfair3 hp2 hp3 hp5 hp6 hp23
  have h45 := four_fifths_lt_prob_lower_bound
  have hhalf := nonVacuity_prob_lower_bound_pos
  refine ⟨⟨witnessSigma_ne, posDef_witnessSigma⟩, subgaussianSourceSamples_witness,
    ⟨htight_P.2.1, htight_P.2.2.1, huniq, hfderiv⟩,
    ⟨by simpa only [s, mul_div_assoc] using hmp1, hdual2,
      by simpa only [s, mul_div_assoc] using hsq3,
      by simpa only [s, mul_div_assoc] using hfair3⟩,
    C₂, C₃, C₅, C₆, C₂₃, hC₂, hC₃, hC₅, hC₆, hC₂₃,
    hhalf.trans_le hp2, hhalf.trans_le hp3, hhalf.trans_le hp5, hhalf.trans_le hp6,
    hhalf.trans_le hp23,
    (joint_five_events_pos_and_nonempty (h45.trans_le hp2) (h45.trans_le hp3)
      (h45.trans_le hp5) (h45.trans_le hp6) (h45.trans_le hp23)).2⟩

end JointNonVacuity

end Papers.arxiv_2505_00940
