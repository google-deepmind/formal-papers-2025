module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import Papers.arxiv_2501_09734.SecondOrderAndSketchDefs
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TauCeti.Probability.Distributions.MatrixNormal.Rank

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Scaled Gaussian Sketching Matrix Theory (`arXiv:2501.09734v1`)

This module proves the Gaussian sketching matrix probability bounds and rank-preservation results
used across Sections 1, 4, 5, and 6 of `arXiv:2501.09734v1`, under standard Lean axioms on
canonical `Matrix`, `EuclideanSpace`, `MeasureTheory`, `TauCeti`, and `PaperLib` carriers:

1. **Scaled Gaussian law equivalence**: exact agreement of `Matrix.scaledGaussianMatrixMeasure l d`
   with `TauCeti.Probability.scaledGaussianMatrix l d (Real.sqrt l)⁻¹` and with the pushforward of
   `TauCeti.Probability.stdGaussianMatrix l d` by `(Real.sqrt l)⁻¹ • ·`.
2. **Johnson–Lindenstrauss lemma (`lem:JL`)**: both the sharp Dasgupta–Gupta threshold
   `2 * log (2 * |Y| / δ) / (ε² / 2 - ε³ / 3) ≤ l` and the clean `O(ε⁻² log(|Y| / δ))` corollary
   for `IsScaledGaussianLaw`, together with the `IsSetObliviousEmbedding` form.
3. **Operator-norm tail bound (`lem:GaussSMax:CubicSubspace`)**: high-probability upper bound
   `‖S‖ ≤ 1 + √(d / l) + √(2 log(1 / δ_S^(2)) / l)` via Gordon–Chevet and Gaussian Lipschitz
   concentration.
4. **One-sided Gaussian subspace embedding (`lem:Gauss_embedding`)**: explicit universal constant
   `gaussianEmbeddingConst = 144` yielding failure probability at most
   `exp (-l * ε² / 144 + r + 1)` for any fixed `d × k` matrix of rank at most `r + 1`.
5. **Rank preservation (`lem:orth:invariance`, `lem:polynomial:zeros`, `lem:rank_preserve`)**:
   right orthogonal invariance, Lebesgue-null polynomial zero sets, and almost-sure exact rank
   `rank (S A Sᵀ) = min l r` for symmetric `A` of rank `r` via spectral decomposition and a
   principal minor determinant polynomial.
6. **Second-order Gaussian norm and conditional orthogonality (`lem:WrWr`, `lem:WiWr`,
   `lem:wIwRallIneqR`, `lem:wrAndAllwi`)**: chi-squared norm concentration with explicit constant
   `gaussianNormConst = 12`, elementary standard normal `|Z| ≤ 4` probability `≥ 0.9999`,
   conditional and joint approximate orthogonality of orthonormal columns of `S`.

## Main declarations

* `scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix`,
  `scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix`
* `measureReal_scaledGaussian_jl_sharp`, `measureReal_scaledGaussian_jl`,
  `isSetObliviousEmbedding_scaledGaussian_finset`
* `measureReal_opNorm_scaledGaussian_le`
* `gaussianEmbeddingConst`, `gaussianEmbeddingConst_def`, `gaussianEmbeddingConst_pos`,
  `measureReal_scaledGaussian_oneSided_embedding`
* `IsScaledGaussianLaw.mul_orthogonal`, `ae_mvPolynomial_eval_ne_zero`,
  `ae_rank_mul_symm_mul_transpose_scaledGaussian`,
  `measureReal_rank_mul_symm_mul_transpose_scaledGaussian`
* `gaussianNormConst`, `gaussianNormConst_def`, `gaussianNormConst_pos`,
  `measureReal_scaledGaussianVec_norm_sq_approx`, `gaussianReal_abs_le_four`,
  `measureReal_inner_sq_scaledGaussianCols_cond`,
  `measureReal_forall_inner_sq_scaledGaussianCols_cond`,
  `measureReal_norm_and_inner_sq_scaledGaussianCols`

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`):
  `\label{lem:JL}`, `\label{lem:wrAndAllwi}`.

## Formalization Notes

* In `\label{lem:JL}` (`main.tex:128`), `Y ⊂ ℝⁿ` is a typographical vestige for `Y ⊂ ℝᵈ`;
  formalized on `EuclideanSpace ℝ (Fin d)`.
* In `\label{lem:WrWr}` (`main.tex:1244-1260`), the constant `C` is stated as a problem-independent
  constant; formalized explicitly with `gaussianNormConst = 12`, which holds for all `ε ∈ (0, 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Equivalence of Scaled Gaussian Matrix Measures -/

private lemma jlGaussianMatrixMeasure_map_of_eq_stdGaussianMatrix (l d : ℕ) :
    (jlGaussianMatrixMeasure l d).map (Matrix.of : (Fin l → Fin d → ℝ) → Matrix (Fin l) (Fin d) ℝ) =
      TauCeti.Probability.stdGaussianMatrix l d := by
  let uncurry : (Fin l → Fin d → ℝ) → (Fin l × Fin d → ℝ) := fun G p ↦ G p.1 p.2
  have hunc : Measurable uncurry :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hpi : (jlGaussianMatrixMeasure l d).map uncurry =
      Measure.pi fun _ : Fin l × Fin d ↦ gaussianReal (0 : ℝ) 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hunc (MeasurableSet.univ_pi hs)]
    have hpre : uncurry ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Fin l ↦ Set.univ.pi fun j : Fin d ↦ s (i, j) := by
      ext G; simp [uncurry, Set.mem_pi]
    rw [hpre, jlGaussianMatrixMeasure_def, Measure.pi_pi]
    simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
  have hmp := TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix l d
  have hcomp : (Matrix.of : (Fin l → Fin d → ℝ) → Matrix (Fin l) (Fin d) ℝ) =
      (fun x : Fin l × Fin d → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) ∘ uncurry := by
    funext G; ext i j; rfl
  rw [hcomp, ← Measure.map_map hmp.measurable hunc, hpi, hmp.map_eq]

/-- Equivalence of `Matrix.scaledGaussianMatrixMeasure l d` with the pushforward of
`TauCeti.Probability.stdGaussianMatrix l d` by `(Real.sqrt l)⁻¹ • ·`. -/
theorem scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix (l d : ℕ) :
    Matrix.scaledGaussianMatrixMeasure l d =
      (TauCeti.Probability.stdGaussianMatrix l d).map
        (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) := by
  have hof : Measurable (Matrix.of : (Fin l → Fin d → ℝ) → Matrix (Fin l) (Fin d) ℝ) := by
    fun_prop
  have hsmul : Measurable (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) :=
    (continuous_const_smul _).measurable
  have hcomp : Matrix.gaussianScaledMatrix l d =
      (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) ∘ Matrix.of := by
    funext G; ext i j; simp [Matrix.gaussianScaledMatrix_apply, one_div]
  rw [Matrix.scaledGaussianMatrixMeasure_def, hcomp, ← Measure.map_map hsmul hof,
    jlGaussianMatrixMeasure_map_of_eq_stdGaussianMatrix]

/-- Exact equality between `Matrix.scaledGaussianMatrixMeasure l d` and
`TauCeti.Probability.scaledGaussianMatrix l d (Real.sqrt l)⁻¹`. -/
theorem scaledGaussianMatrixMeasure_eq_scaledGaussianMatrix (l d : ℕ) :
    Matrix.scaledGaussianMatrixMeasure l d =
      TauCeti.Probability.scaledGaussianMatrix l d (Real.sqrt (l : ℝ))⁻¹ := by
  rw [scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix,
    TauCeti.Probability.scaledGaussianMatrix_def]

/-! ### 2. Lemma 1.1: Johnson–Lindenstrauss Lemma -/

private lemma measurableSet_jl_good {l d : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    MeasurableSet {M : Matrix (Fin l) (Fin d) ℝ |
      ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖M.toEuclideanLin y‖ ^ 2 ∧
        ‖M.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} := by
  have hset : {M : Matrix (Fin l) (Fin d) ℝ |
      ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖M.toEuclideanLin y‖ ^ 2 ∧
        ‖M.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} =
      ⋂ y ∈ Y, ({M : Matrix (Fin l) (Fin d) ℝ | (1 - ε) * ‖y‖ ^ 2 ≤ ‖M.toEuclideanLin y‖ ^ 2} ∩
        {M : Matrix (Fin l) (Fin d) ℝ | ‖M.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2}) := by
    ext M; simp
  rw [hset]
  refine Finset.measurableSet_biInter Y fun y _ ↦ ?_
  have hcont : Continuous (fun M : Matrix (Fin l) (Fin d) ℝ ↦ ‖M.toEuclideanLin y‖ ^ 2) := by
    have hsum : (fun M : Matrix (Fin l) (Fin d) ℝ ↦ ‖M.toEuclideanLin y‖ ^ 2) =
        fun M ↦ ∑ i : Fin l, (∑ j : Fin d, M i j * y.ofLp j) ^ 2 := by
      funext M
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Real.norm_eq_abs, sq_abs]
    rw [hsum]; fun_prop
  exact (measurableSet_le measurable_const hcont.measurable).inter
    (measurableSet_le hcont.measurable measurable_const)

private lemma measureReal_scaledGaussianMatrixMeasure_jl_core {l d : ℕ} (hl : 1 ≤ l)
    (Y : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 2 * (Y.card : ℝ) * Real.exp (-(l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤
      (Matrix.scaledGaussianMatrixMeasure l d).real {M : Matrix (Fin l) (Fin d) ℝ |
        ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖M.toEuclideanLin y‖ ^ 2 ∧
          ‖M.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} := by
  let good : Set (Matrix (Fin l) (Fin d) ℝ) :=
    {M | ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖M.toEuclideanLin y‖ ^ 2 ∧
      ‖M.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2}
  have hgood_meas : MeasurableSet good := measurableSet_jl_good Y ε
  let bad : EuclideanSpace ℝ (Fin d) → Set (Fin l → Fin d → ℝ) := fun y ↦
    {G | ‖gaussianProjectionLinearMap G y‖ ^ 2 < (1 - ε) * ‖y‖ ^ 2 ∨
      (1 + ε) * ‖y‖ ^ 2 < ‖gaussianProjectionLinearMap G y‖ ^ 2}
  have hsub : (Matrix.gaussianScaledMatrix l d) ⁻¹' goodᶜ ⊆ ⋃ y ∈ Y, bad y := by
    intro G hG
    simp only [mem_preimage, mem_compl_iff, good, Set.mem_ofPred_eq, not_forall] at hG
    rcases hG with ⟨y, hy, hfail⟩
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    rw [Matrix.gaussianScaledMatrix_toEuclideanLin_eq] at hfail
    simp only [bad, Set.mem_ofPred_eq]
    by_contra hok; push Not at hok; exact hfail hok
  have hbad : (Matrix.scaledGaussianMatrixMeasure l d).real goodᶜ ≤
      2 * (Y.card : ℝ) * Real.exp (-(l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
    rw [Matrix.scaledGaussianMatrixMeasure_def, measureReal_def,
      Measure.map_apply (Matrix.measurable_gaussianScaledMatrix l d) hgood_meas.compl]
    calc ((jlGaussianMatrixMeasure l d) ((Matrix.gaussianScaledMatrix l d) ⁻¹' goodᶜ)).toReal
        = (jlGaussianMatrixMeasure l d).real ((Matrix.gaussianScaledMatrix l d) ⁻¹' goodᶜ) := rfl
      _ ≤ (jlGaussianMatrixMeasure l d).real (⋃ y ∈ Y, bad y) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ y ∈ Y, (jlGaussianMatrixMeasure l d).real (bad y) :=
          measureReal_biUnion_finset_le Y bad
      _ ≤ ∑ _y ∈ Y, 2 * Real.exp (-(l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) :=
          Finset.sum_le_sum fun y _ ↦
            measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hl hε0 hε1 y
      _ = 2 * (Y.card : ℝ) * Real.exp (-(l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [probReal_compl_eq_one_sub hgood_meas] at hbad; linarith

/-- **Johnson–Lindenstrauss lemma (sharp Dasgupta–Gupta threshold):**
for any finite set `Y ⊂ ℝᵈ`, distortion `ε ∈ (0, 1)`, failure tolerance `δ > 0`, and scaled
Gaussian matrix `S ∈ ℝ^{l × d}` with
`2 * log (2 * |Y| / δ) / (ε² / 2 - ε³ / 3) ≤ l`, `S` preserves the squared Euclidean norms of all
`y ∈ Y` within factor `1 ± ε` with probability at least `1 - δ`. -/
theorem measureReal_scaledGaussian_jl_sharp {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    (Y : Finset (EuclideanSpace ℝ (Fin d))) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hl : 2 * Real.log (2 * (Y.card : ℝ) / δ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ (l : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖(S ω).toEuclideanLin y‖ ^ 2 ∧
      ‖(S ω).toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} := by
  obtain ⟨hl1, hS_law⟩ := isScaledGaussianLaw_iff.mp hS
  let good : Set (Matrix (Fin l) (Fin d) ℝ) :=
    {M | ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖M.toEuclideanLin y‖ ^ 2 ∧
      ‖M.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2}
  have hpre : P.real {ω | ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖(S ω).toEuclideanLin y‖ ^ 2 ∧
        ‖(S ω).toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} =
      (Matrix.scaledGaussianMatrixMeasure l d).real good := by
    change P.real (S ⁻¹' good) = _
    rw [measureReal_def, measureReal_def, ← hS_law.map_eq,
      Measure.map_apply_of_aemeasurable hS_law.aemeasurable (measurableSet_jl_good Y ε)]
  rw [hpre]
  have hcore := measureReal_scaledGaussianMatrixMeasure_jl_core hl1 Y hε0.le hε1
  by_cases hY : Y.card = 0
  · rw [hY, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hcore; linarith
  · have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY)
    have hdenom : 0 < ε ^ 2 / 2 - ε ^ 3 / 3 := by
      have h1 : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have h2 : 0 < 1 / 2 - ε / 3 := by linarith
      nlinarith
    have hmul : 2 * Real.log (2 * (Y.card : ℝ) / δ) ≤ (l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) :=
      (div_le_iff₀ hdenom).mp hl
    have hexp : Real.exp (-(l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ / (2 * (Y.card : ℝ)) := by
      have harg : -(l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2 ≤ -Real.log (2 * (Y.card : ℝ) / δ) := by
        linarith
      refine (Real.exp_le_exp.mpr harg).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hprod : 2 * (Y.card : ℝ) * Real.exp (-(l : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by field_simp [hYpos.ne'])
    linarith

/-- **Johnson–Lindenstrauss lemma (explicit `O(ε⁻² log(|Y| / δ))` form):**
for any finite set `Y ⊂ ℝᵈ`, `ε ∈ (0, 1)`, `δ > 0`, and scaled Gaussian matrix `S ∈ ℝ^{l × d}`
with `12 * ε⁻¹ ^ 2 * Real.log (max 2 (2 * |Y| / δ)) ≤ l`, `S` is an `ε`-embedding for `Y` with
probability at least `1 - δ`. -/
theorem measureReal_scaledGaussian_jl {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    (Y : Finset (EuclideanSpace ℝ (Fin d))) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hl : 12 * ε⁻¹ ^ 2 * Real.log (max 2 (2 * (Y.card : ℝ) / δ)) ≤ (l : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖(S ω).toEuclideanLin y‖ ^ 2 ∧
      ‖(S ω).toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} := by
  have hdenom_ge : ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by
    have h1 : 0 ≤ ε ^ 2 * (1 - ε) := mul_nonneg (sq_nonneg ε) (by linarith)
    linarith
  have hdenom_pos : 0 < ε ^ 2 / 2 - ε ^ 3 / 3 := lt_of_lt_of_le (by positivity) hdenom_ge
  have hlog_pos : 0 ≤ Real.log (max 2 (2 * (Y.card : ℝ) / δ)) :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hlog_le : Real.log (2 * (Y.card : ℝ) / δ) ≤ Real.log (max 2 (2 * (Y.card : ℝ) / δ)) := by
    by_cases hY : Y.card = 0
    · rw [hY, Nat.cast_zero, mul_zero, zero_div, Real.log_zero]
      exact Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
    · have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY)
      exact Real.log_le_log (by positivity) (le_max_right _ _)
  have hsharp : 2 * Real.log (2 * (Y.card : ℝ) / δ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ (l : ℝ) := by
    refine le_trans ?_ hl
    rw [div_le_iff₀ hdenom_pos]
    have hmul : 12 * ε⁻¹ ^ 2 * (ε ^ 2 / 6) = 2 := by field_simp [hε0.ne']; ring
    calc 2 * Real.log (2 * (Y.card : ℝ) / δ)
        ≤ 2 * Real.log (max 2 (2 * (Y.card : ℝ) / δ)) := by linarith
      _ = 12 * ε⁻¹ ^ 2 * Real.log (max 2 (2 * (Y.card : ℝ) / δ)) * (ε ^ 2 / 6) := by
          rw [← hmul]; ring
      _ ≤ 12 * ε⁻¹ ^ 2 * Real.log (max 2 (2 * (Y.card : ℝ) / δ)) * (ε ^ 2 / 2 - ε ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left hdenom_ge (by positivity)
  exact measureReal_scaledGaussian_jl_sharp hS Y hε0 hε1 hδ0 hsharp

/-- Oblivious-embedding formulation of `\label{lem:JL}`: for cardinality bound `m`, `ε ∈ (0, 1)`,
`δ > 0`, and `12 * ε⁻¹ ^ 2 * log (max 2 (2 * m / δ)) ≤ l` (`1 ≤ l`),
`Matrix.scaledGaussianMatrixMeasure l d` is an `(ε, δ)`-oblivious embedding
(`IsSetObliviousEmbedding`) for all finite subsets of `EuclideanSpace ℝ (Fin d)` of size at most
`m`. -/
theorem isSetObliviousEmbedding_scaledGaussian_finset {l d m : ℕ} (hl1 : 1 ≤ l) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hl : 12 * ε⁻¹ ^ 2 * Real.log (max 2 (2 * (m : ℝ) / δ)) ≤ (l : ℝ)) :
    IsSetObliviousEmbedding (Matrix.scaledGaussianMatrixMeasure l d)
      {S : Set (EuclideanSpace ℝ (Fin d)) | ∃ Y : Finset (EuclideanSpace ℝ (Fin d)),
        Y.card ≤ m ∧ (Y : Set (EuclideanSpace ℝ (Fin d))) = S} ε δ := by
  rw [isSetObliviousEmbedding_iff]
  refine ⟨inferInstance, ?_⟩
  rintro _ ⟨Y, hYm, rfl⟩
  have hS : IsScaledGaussianLaw (id : Matrix (Fin l) (Fin d) ℝ → Matrix (Fin l) (Fin d) ℝ)
      (Matrix.scaledGaussianMatrixMeasure l d) :=
    isScaledGaussianLaw_iff.mpr ⟨hl1, ⟨aemeasurable_id, Measure.map_id⟩⟩
  have hmax : max 2 (2 * (Y.card : ℝ) / δ) ≤ max 2 (2 * (m : ℝ) / δ) :=
    max_le_max_left 2 (div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 hYm)
      hδ0.le)
  have hlY : 12 * ε⁻¹ ^ 2 * Real.log (max 2 (2 * (Y.card : ℝ) / δ)) ≤ (l : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hmax) (by positivity)) hl
  simpa using measureReal_scaledGaussian_jl hS Y hε0 hε1 hδ0 hlY

/-! ### 3. Lemma 4.3: Operator Norm Tail Bound -/

private lemma l2_opNorm_eq_toEuclideanLin_clm {l d : ℕ} (M : Matrix (Fin l) (Fin d) ℝ) :
    ‖M‖ = ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [Matrix.l2_opNorm_def]; rfl

/-- **Operator-norm tail bound for scaled Gaussian matrices**: for any scaled Gaussian matrix `S
∈ ℝ^{l × d}` and any
`δS₂ > 0`, `‖S‖ ≤ 1 + √(d / l) + √(2 * log (1 / δS₂) / l)` holds with probability at least
`1 - δS₂`. -/
theorem measureReal_opNorm_scaledGaussian_le {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    {δS₂ : ℝ} (hδ : 0 < δS₂) :
    1 - δS₂ ≤ P.real {ω | ‖S ω‖ ≤ 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
      Real.sqrt (2 * Real.log (1 / δS₂) / (l : ℝ))} := by
  obtain ⟨hl1, hS_law⟩ := isScaledGaussianLaw_iff.mp hS
  by_cases hδ1 : 1 < δS₂
  · exact le_trans (by linarith) measureReal_nonneg
  · push Not at hδ1
    set sMax : ℝ := 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
      Real.sqrt (2 * Real.log (1 / δS₂) / (l : ℝ)) with hsMax_def
    have hgood_meas : MeasurableSet {M : Matrix (Fin l) (Fin d) ℝ | ‖M‖ ≤ sMax} :=
      measurableSet_le continuous_norm.measurable measurable_const
    have hpre : P.real {ω | ‖S ω‖ ≤ sMax} =
        (Matrix.scaledGaussianMatrixMeasure l d).real
          {M : Matrix (Fin l) (Fin d) ℝ | ‖M‖ ≤ sMax} := by
      change P.real (S ⁻¹' {M | ‖M‖ ≤ sMax}) = _
      rw [measureReal_def, measureReal_def, ← hS_law.map_eq,
        Measure.map_apply_of_aemeasurable hS_law.aemeasurable hgood_meas]
    rw [hpre, scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix]
    have hsmul : Measurable (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) :=
      (continuous_const_smul _).measurable
    have hlog_nn : 0 ≤ Real.log (1 / δS₂) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    set u : ℝ := Real.sqrt (2 * Real.log (1 / δS₂)) with hu_def
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hsqrt_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl1)
    have htail := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
      (1 : Matrix (Fin l) (Fin l) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) hu
    have hexp_u : Real.exp (-u ^ 2 / 2) = δS₂ := by
      rw [hu_def, Real.sq_sqrt (by positivity),
        show -(2 * Real.log (1 / δS₂)) / 2 = -Real.log (1 / δS₂) by ring,
        Real.exp_neg, Real.exp_log (div_pos one_pos hδ), one_div, inv_inv]
    have hI_op (n : ℕ) :
        ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hsub :
        (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) ⁻¹'
          {M : Matrix (Fin l) (Fin d) ℝ | ‖M‖ ≤ sMax}ᶜ ⊆
        {G : Matrix (Fin l) (Fin d) ℝ |
          ‖(1 : Matrix (Fin l) (Fin l) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
              Real.sqrt ((1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1).trace +
            Real.sqrt ((1 : Matrix (Fin l) (Fin l) ℝ)ᵀ * 1).trace *
              ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
            u * ‖(1 : Matrix (Fin l) (Fin l) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
              ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ <
          ‖((1 : Matrix (Fin l) (Fin l) ℝ) * G *
            (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin.toContinuousLinearMap‖} := by
      intro G hG
      simp only [mem_preimage, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        l2_opNorm_eq_toEuclideanLin_clm] at hG
      have hlt : Real.sqrt (l : ℝ) * sMax < ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
        have := mul_lt_mul_of_pos_left hG hsqrt_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at this
      have hsMax_mul : Real.sqrt (l : ℝ) * sMax = Real.sqrt (d : ℝ) + Real.sqrt (l : ℝ) + u := by
        rw [hsMax_def, hu_def, Real.sqrt_div (Nat.cast_nonneg d),
          Real.sqrt_div (by positivity : 0 ≤ 2 * Real.log (1 / δS₂))]
        field_simp [hsqrt_pos.ne']; ring
      have htr_l : ((1 : Matrix (Fin l) (Fin l) ℝ)ᵀ * 1).trace = (l : ℝ) := by
        simp [Matrix.trace_one]
      have htr_d : ((1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1).trace = (d : ℝ) := by
        simp [Matrix.trace_one]
      have h1 : ‖(1 : Matrix (Fin l) (Fin l) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt (d : ℝ) ≤ 1 * Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_right (hI_op l) (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (l : ℝ) *
          ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt (l : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (hI_op d) (Real.sqrt_nonneg _)
      have h3 : u * ‖(1 : Matrix (Fin l) (Fin l) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ u * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hI_op l) hu) (hI_op d) (norm_nonneg _)
          (by positivity)
      rw [htr_d, htr_l, Matrix.one_mul, Matrix.mul_one]
      linarith
    have hcompl : ((TauCeti.Probability.stdGaussianMatrix l d).map
        (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G)).real
        {M : Matrix (Fin l) (Fin d) ℝ | ‖M‖ ≤ sMax}ᶜ ≤ δS₂ := by
      rw [measureReal_def, Measure.map_apply hsmul hgood_meas.compl]
      exact (measureReal_mono hsub).trans (htail.trans_eq hexp_u)
    have _ : IsProbabilityMeasure ((TauCeti.Probability.stdGaussianMatrix l d).map
        (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G)) :=
      (Measure.isProbabilityMeasure_map_iff hsmul.aemeasurable).mpr inferInstance
    rw [probReal_compl_eq_one_sub hgood_meas] at hcompl; linarith

/-! ### 4. Lemma 4.4: One-Sided Gaussian Subspace Embedding -/

/-- Explicit absolute constant `C_l = 144` in `\label{lem:Gauss_embedding}`. -/
def gaussianEmbeddingConst : ℝ := 144

/-- Definitional unfolding of `gaussianEmbeddingConst`. -/
theorem gaussianEmbeddingConst_def : gaussianEmbeddingConst = 144 := by
  unfold gaussianEmbeddingConst; rfl

/-- Positivity of `gaussianEmbeddingConst`. -/
theorem gaussianEmbeddingConst_pos : 0 < gaussianEmbeddingConst := by
  rw [gaussianEmbeddingConst_def]; norm_num

private lemma exists_orthonormalCols_eq_range {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
    ∃ U : Matrix (Fin d) (Fin M.rank) ℝ,
      Uᵀ * U = 1 ∧ LinearMap.range U.toEuclideanLin = LinearMap.range M.toEuclideanLin := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range M.toEuclideanLin
  have hW : Module.finrank ℝ W = M.rank := (Matrix.rank_eq_finrank_range_toEuclideanLin M).symm
  let e : OrthonormalBasis (Fin M.rank) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let U : Matrix (Fin d) (Fin M.rank) ℝ :=
    Matrix.of fun i j ↦ (e j : EuclideanSpace ℝ (Fin d)).ofLp i
  have hU_orth : Uᵀ * U = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪e j₁, e j₂⟫_ℝ = ∑ i : Fin d, U i j₁ * U i j₂ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (e j₂ : EuclideanSpace ℝ (Fin d)).ofLp i * (e j₁ : EuclideanSpace ℝ (Fin d)).ofLp i =
        (e j₁ : EuclideanSpace ℝ (Fin d)).ofLp i * (e j₂ : EuclideanSpace ℝ (Fin d)).ofLp i
      ring
    simp only [Matrix.transpose_apply]
    rw [← hinner, orthonormal_iff_ite.mp e.orthonormal]
  have hU_apply (x : EuclideanSpace ℝ (Fin M.rank)) :
      U.toEuclideanLin x = ∑ j : Fin M.rank, x.ofLp j • (e j : EuclideanSpace ℝ (Fin d)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (e j : EuclideanSpace ℝ (Fin d)).ofLp i * x.ofLp j =
      x.ofLp j * (e j : EuclideanSpace ℝ (Fin d)).ofLp i
    ring
  have hrange : LinearMap.range U.toEuclideanLin = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hU_apply]; exact Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (e j).2
    · intro w hw
      refine ⟨WithLp.toLp 2 (fun j ↦ e.repr ⟨w, hw⟩ j), ?_⟩
      rw [hU_apply]
      have hrepr : (⟨w, hw⟩ : W) = ∑ j : Fin M.rank, e.repr ⟨w, hw⟩ j • e j :=
        (e.sum_repr ⟨w, hw⟩).symm
      simpa using congrArg Subtype.val hrepr.symm
  exact ⟨U, hU_orth, hrange⟩

private lemma oneSided_of_gram_opNorm_le {l d k q : ℕ} {A : Matrix (Fin l) (Fin d) ℝ}
    {M : Matrix (Fin d) (Fin k) ℝ} {U : Matrix (Fin d) (Fin q) ℝ}
    (hU_orth : Uᵀ * U = 1) (hU_range : LinearMap.range U.toEuclideanLin =
      LinearMap.range M.toEuclideanLin) {ε : ℝ}
    (hgram : ‖(A * U)ᵀ * (A * U) - 1‖ ≤ ε) (z : EuclideanSpace ℝ (Fin k)) :
    (1 - ε) * ‖M.toEuclideanLin z‖ ^ 2 ≤ ‖(A * M).toEuclideanLin z‖ ^ 2 := by
  have hmem : M.toEuclideanLin z ∈ LinearMap.range U.toEuclideanLin := by
    rw [hU_range]; exact ⟨z, rfl⟩
  rcases hmem with ⟨x, hx⟩
  have hcomp : (A * M).toEuclideanLin z = (A * U).toEuclideanLin x := by
    have h1 : (A * M).toEuclideanLin z = A.toEuclideanLin (M.toEuclideanLin z) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have h2 : (A * U).toEuclideanLin x = A.toEuclideanLin (U.toEuclideanLin x) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [h1, ← hx, h2]
  have hU_norm : ‖U.toEuclideanLin x‖ = ‖x‖ := by
    have hq := U.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hU_orth] at hq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
  let H : Matrix (Fin q) (Fin q) ℝ := (A * U)ᵀ * (A * U) - 1
  have hinner : ‖(A * U).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 = ⟪x, H.toEuclideanLin x⟫_ℝ := by
    have hq := (A * U).inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hq
    rw [real_inner_self_eq_norm_sq] at hq
    have h1 : ⟪x, (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [show H = (A * U)ᵀ * (A * U) - 1 from rfl, map_sub, LinearMap.sub_apply,
      inner_sub_right, hq, h1]
  have herr : |‖(A * U).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2 := by
    rw [hinner]
    calc |⟪x, H.toEuclideanLin x⟫_ℝ|
        ≤ ‖x‖ * ‖H.toEuclideanLin x‖ := abs_real_inner_le_norm x _
      _ ≤ ‖x‖ * (‖H‖ * ‖x‖) := mul_le_mul_of_nonneg_left (H.l2_opNorm_mulVec x) (norm_nonneg x)
      _ = ‖H‖ * ‖x‖ ^ 2 := by ring
      _ ≤ ε * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hgram (sq_nonneg _)
  rw [hcomp, ← hx, hU_norm]
  linarith [(abs_le.mp herr).1]

/-- **One-sided Gaussian subspace embedding:** for `εS₂ ∈ (0, 1)`,
any scaled Gaussian matrix `S ∈ ℝ^{l × d}`, and any fixed `d × k` matrix `M` with `M.rank ≤ r + 1`,
with probability at least `1 - exp (-l * εS₂ ^ 2 / gaussianEmbeddingConst + r + 1)` we have
`‖(S * M) z‖ ^ 2 ≥ (1 - εS₂) * ‖M z‖ ^ 2` simultaneously for all `z ∈ ℝᵏ`. -/
theorem measureReal_scaledGaussian_oneSided_embedding {Ω : Type*} [MeasurableSpace Ω] {l d k r : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    {εS₂ : ℝ} (hε0 : 0 < εS₂) (hε1 : εS₂ < 1)
    (M : Matrix (Fin d) (Fin k) ℝ) (hM : M.rank ≤ r + 1) :
    1 - Real.exp (-(l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1) ≤
      P.real {ω | ∀ z : EuclideanSpace ℝ (Fin k),
        (1 - εS₂) * ‖M.toEuclideanLin z‖ ^ 2 ≤ ‖(S ω * M).toEuclideanLin z‖ ^ 2} := by
  obtain ⟨hl1, hS_law⟩ := isScaledGaussianLaw_iff.mp hS
  have _ : IsProbabilityMeasure P := hS_law.isProbabilityMeasure
  let δS₃ : ℝ := Real.exp (-(l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1)
  by_cases htriv : (l : ℝ) * εS₂ ^ 2 ≤ gaussianEmbeddingConst * ((r : ℝ) + 1)
  · have hdiv : (l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst ≤ (r : ℝ) + 1 :=
      (div_le_iff₀ gaussianEmbeddingConst_pos).mpr (by linarith)
    have harg : 0 ≤ -(l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst + (r : ℝ) + 1 := by
      have heq : -(l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst =
          -((l : ℝ) * εS₂ ^ 2 / gaussianEmbeddingConst) := by ring
      linarith
    have hδ1 : 1 ≤ δS₃ := Real.one_le_exp harg
    exact le_trans (by linarith) measureReal_nonneg
  · push Not at htriv
    obtain ⟨U, hU_orth, hU_range⟩ := exists_orthonormalCols_eq_range M
    let q : ℕ := M.rank
    obtain ⟨N, hN_card, hN_unit, hN_net⟩ := Matrix.exists_unitSphere_quarter_net q
    let goodGram : Set (Matrix (Fin l) (Fin d) ℝ) :=
      {A | ‖(A * U)ᵀ * (A * U) - 1‖ ≤ εS₂}
    have hgood_meas : MeasurableSet goodGram := by
      have hmul : Continuous (fun A : Matrix (Fin l) (Fin d) ℝ ↦ A * U) :=
        continuous_id.matrix_mul continuous_const
      have htr : Continuous (fun A : Matrix (Fin l) (Fin d) ℝ ↦ (A * U)ᵀ) :=
        continuous_matrix fun i j ↦ (continuous_apply_apply j i).comp hmul
      exact measurableSet_le
        (continuous_norm.comp ((htr.matrix_mul hmul).sub continuous_const)).measurable
        measurable_const
    have hgood_sub : S ⁻¹' goodGram ⊆
        {ω | ∀ z : EuclideanSpace ℝ (Fin k),
          (1 - εS₂) * ‖M.toEuclideanLin z‖ ^ 2 ≤ ‖(S ω * M).toEuclideanLin z‖ ^ 2} :=
      fun _ hω z ↦ oneSided_of_gram_opNorm_le hU_orth hU_range hω z
    let η : ℝ := εS₂ / 2
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η < 1 := by dsimp [η]; linarith
    let badSet : EuclideanSpace ℝ (Fin q) → Set (Fin l → Fin d → ℝ) := fun u ↦
      {G | ‖gaussianProjectionLinearMap G (U.toEuclideanLin u)‖ ^ 2 <
          (1 - η) * ‖U.toEuclideanLin u‖ ^ 2 ∨
        (1 + η) * ‖U.toEuclideanLin u‖ ^ 2 <
          ‖gaussianProjectionLinearMap G (U.toEuclideanLin u)‖ ^ 2}
    have hsub_bad : (Matrix.gaussianScaledMatrix l d) ⁻¹' goodGramᶜ ⊆ ⋃ u ∈ N, badSet u := by
      intro G hG
      by_contra hnot
      apply hG
      refine Matrix.l2_opNorm_sub_one_le_of_net (Matrix.gaussianScaledMatrix l d G * U)
        hN_unit hN_net hε0.le fun u hu ↦ ?_
      have hGu : G ∉ badSet u := fun hc ↦ hnot (mem_iUnion₂.mpr ⟨u, hu, hc⟩)
      simp only [badSet, Set.mem_ofPred_eq, not_or, not_lt] at hGu
      have hU_u : ‖U.toEuclideanLin u‖ = 1 := by
        have hq := U.inner_toEuclideanLin_toEuclideanLin 1 u
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
          Matrix.conjTranspose_eq_transpose_of_trivial, hU_orth] at hq
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hN_unit u hu, one_pow] at hq
        simpa using (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hq.trans (one_pow 2).symm)
      have hcomp_u : (Matrix.gaussianScaledMatrix l d G * U).toEuclideanLin u =
          gaussianProjectionLinearMap G (U.toEuclideanLin u) := by
        rw [← Matrix.gaussianScaledMatrix_toEuclideanLin_eq G (U.toEuclideanLin u)]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp_u]; rw [hU_u, one_pow, mul_one, mul_one] at hGu
      dsimp only [η] at hGu
      exact abs_le.mpr ⟨by linarith [hGu.1], by linarith [hGu.2]⟩
    have hten : (10 : ℝ) ≤ Real.exp 4 := by
      have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ Real.exp 1 ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hcard_exp : (N.card : ℝ) * 2 ≤ Real.exp (5 * ((r : ℝ) + 1)) := by
      have hq_le : (q : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hM
      calc (N.card : ℝ) * 2
          ≤ ((10 ^ q : ℕ) : ℝ) * 2 := by gcongr
        _ = (10 : ℝ) ^ q * 2 := by push_cast; rfl
        _ ≤ Real.exp 4 ^ q * Real.exp 1 := by gcongr; exact Real.exp_one_gt_two.le
        _ = Real.exp ((q : ℝ) * 4 + 1) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (5 * ((r : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
    have hbad_le : (Matrix.scaledGaussianMatrixMeasure l d).real goodGramᶜ ≤ δS₃ := by
      rw [Matrix.scaledGaussianMatrixMeasure_def, measureReal_def,
        Measure.map_apply (Matrix.measurable_gaussianScaledMatrix l d) hgood_meas.compl]
      have h1 : (jlGaussianMatrixMeasure l d).real
            ((Matrix.gaussianScaledMatrix l d) ⁻¹' goodGramᶜ) ≤
          (N.card : ℝ) * 2 * Real.exp (-(l : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
        calc (jlGaussianMatrixMeasure l d).real
              ((Matrix.gaussianScaledMatrix l d) ⁻¹' goodGramᶜ)
            ≤ (jlGaussianMatrixMeasure l d).real (⋃ u ∈ N, badSet u) :=
              measureReal_mono hsub_bad (measure_ne_top _ _)
          _ ≤ ∑ u ∈ N, (jlGaussianMatrixMeasure l d).real (badSet u) :=
              measureReal_biUnion_finset_le N badSet
          _ ≤ ∑ _u ∈ N, 2 * Real.exp (-(l : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) :=
              Finset.sum_le_sum fun u _ ↦
                measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hl1 hη0 hη1
                  (U.toEuclideanLin u)
          _ = (N.card : ℝ) * 2 * Real.exp (-(l : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have h2 : Real.exp (-(l : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) ≤
          Real.exp (-(l : ℝ) * εS₂ ^ 2 / 24) := by
        refine Real.exp_le_exp.mpr ?_
        have hcubic : εS₂ ^ 2 / 12 ≤ η ^ 2 / 2 - η ^ 3 / 3 := by
          have : 0 ≤ εS₂ ^ 2 * (1 - εS₂) := mul_nonneg (sq_nonneg εS₂) (by linarith)
          dsimp [η]; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) l]
      calc _ ≤ _ := h1
        _ ≤ Real.exp (5 * ((r : ℝ) + 1)) * Real.exp (-(l : ℝ) * εS₂ ^ 2 / 24) :=
            mul_le_mul hcard_exp h2 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (5 * ((r : ℝ) + 1) + -(l : ℝ) * εS₂ ^ 2 / 24) := (Real.exp_add _ _).symm
        _ ≤ δS₃ := Real.exp_le_exp.mpr (by rw [gaussianEmbeddingConst_def] at htriv ⊢; linarith)
    have hgood_prob : 1 - δS₃ ≤ P.real (S ⁻¹' goodGram) := by
      have hpre : P.real (S ⁻¹' goodGram) =
          (Matrix.scaledGaussianMatrixMeasure l d).real goodGram := by
        rw [measureReal_def, measureReal_def, ← hS_law.map_eq,
          Measure.map_apply_of_aemeasurable hS_law.aemeasurable hgood_meas]
      rw [hpre]; rw [probReal_compl_eq_one_sub hgood_meas] at hbad_le; linarith
    exact hgood_prob.trans (measureReal_mono hgood_sub)

/-! ### 5. Section 5.1 Rank-Preservation Lemmas -/

/-- **Right orthogonal invariance:** if `S ∈ ℝ^{l × d}` is a scaled
Gaussian matrix and `Q ∈ ℝ^{d × d}` satisfies `Qᵀ * Q = 1` (in particular any orthogonal matrix),
then `S * Q` is also a scaled Gaussian matrix. -/
theorem IsScaledGaussianLaw.mul_orthogonal {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    IsScaledGaussianLaw (fun ω ↦ S ω * Q) P := by
  obtain ⟨hl1, hS_law⟩ := isScaledGaussianLaw_iff.mp hS
  rw [isScaledGaussianLaw_iff]
  refine ⟨hl1, ?_⟩
  have hmul : Measurable (fun M : Matrix (Fin l) (Fin d) ℝ ↦ M * Q) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hlaw_comp : HasLaw (fun ω ↦ S ω * Q)
      ((Matrix.scaledGaussianMatrixMeasure l d).map (fun M ↦ M * Q)) P :=
    ⟨hmul.comp_aemeasurable hS_law.aemeasurable, by
      rw [← hS_law.map_eq, AEMeasurable.map_map_of_aemeasurable hmul.aemeasurable
        hS_law.aemeasurable]; rfl⟩
  have hmap_eq : (Matrix.scaledGaussianMatrixMeasure l d).map (fun M ↦ M * Q) =
      Matrix.scaledGaussianMatrixMeasure l d := by
    rw [scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix]
    have hsmul : Measurable (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) :=
      (continuous_const_smul _).measurable
    rw [Measure.map_map hmul hsmul]
    have hcomm : (fun M : Matrix (Fin l) (Fin d) ℝ ↦ M * Q) ∘
          (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) =
        (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) ∘ (fun G ↦ G * Q) := by
      funext G; simp [Matrix.smul_mul]
    rw [hcomm, ← Measure.map_map hsmul hmul,
      (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix hQ).map_eq]
  rwa [hmap_eq] at hlaw_comp

/-- **Zero locus of a real multivariate polynomial:** every
polynomial `p : MvPolynomial (Fin n) ℝ` is either identically zero or vanishes on a Lebesgue-null
subset of `Fin n → ℝ`. -/
theorem ae_mvPolynomial_eval_ne_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p = 0 ∨ volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  by_cases hp : p = 0
  · exact Or.inl hp
  · exact Or.inr (MvPolynomial.volume_setOfPred_eval_eq_zero p hp)

private lemma exists_orth_diagonal_prefix_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Qᵀ * Q = 1 ∧ A = Q * Matrix.diagonal lam * Qᵀ ∧
      (∀ i : Fin d, i.val < A.rank → lam i ≠ 0) := by
  classical
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  let V : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hH.eigenvalues
  have hV_orth : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hA_spec : A = V * Matrix.diagonal ev * Vᵀ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem
  let nz : Finset (Fin d) := Finset.univ.filter fun i ↦ ev i ≠ 0
  have hnz_card : nz.card = A.rank := by
    rw [hH.rank_eq_rank_diagonal, Matrix.rank_diagonal]
    simp [nz, ev, Fintype.card_subtype]
  have hcomp_card : nzᶜ.card = d - A.rank := by
    have hsum := Finset.card_add_card_compl nz
    rw [Fintype.card_fin, hnz_card] at hsum; omega
  have hr_le : A.rank ≤ d := A.rank_le_height
  let e1 : Fin A.rank ≃ {i : Fin d // i ∈ nz} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hnz_card])).symm
  let e2 : Fin (d - A.rank) ≃ {i : Fin d // i ∈ nzᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcomp_card])).symm
  let eSum : Fin A.rank ⊕ Fin (d - A.rank) ≃ Fin d :=
    (Equiv.sumCongr e1 e2).trans
      { toFun := fun s ↦ s.elim Subtype.val Subtype.val
        invFun := fun i ↦ if hi : i ∈ nz then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, by simpa using hi⟩
        left_inv := fun s ↦ by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ nz := by simpa using hi
            simp [hni]
        right_inv := fun i ↦ by by_cases hi : i ∈ nz <;> simp [hi] }
  let σ : Equiv.Perm (Fin d) :=
    (finCongr (Nat.add_sub_of_le hr_le)).symm.trans (finSumFinEquiv.symm.trans eSum)
  let P : Matrix (Fin d) (Fin d) ℝ := Equiv.Perm.permMatrix ℝ σ⁻¹
  have hP_orth : Pᵀ * P = 1 := by
    dsimp only [P]
    rw [Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  let Q : Matrix (Fin d) (Fin d) ℝ := V * P
  let lam : Fin d → ℝ := fun i ↦ ev (σ i)
  have hQ_orth : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = Pᵀ * (Vᵀ * V) * P := by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * P := by rw [hV_orth, Matrix.mul_one]
      _ = 1 := hP_orth
  have hdiag_conj : P * Matrix.diagonal lam * Pᵀ = Matrix.diagonal ev := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    dsimp only [P]
    rw [Matrix.transpose_permMatrix, inv_inv, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
    ext i
    simp [lam, Matrix.mulVec_diagonal, Pi.single_apply]
  have hA_eq : A = Q * Matrix.diagonal lam * Qᵀ := by
    calc A = V * Matrix.diagonal ev * Vᵀ := hA_spec
      _ = V * (P * Matrix.diagonal lam * Pᵀ) * Vᵀ := by rw [hdiag_conj]
      _ = Q * Matrix.diagonal lam * Qᵀ := by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨Q, lam, hQ_orth, hA_eq, fun i hi ↦ ?_⟩
  have hcast : (finCongr (Nat.add_sub_of_le hr_le)).symm i =
      Fin.castAdd (d - A.rank) ⟨i.val, hi⟩ := by ext; simp
  have hσ_eq : σ i = (e1 ⟨i.val, hi⟩).1 := by
    change eSum (finSumFinEquiv.symm ((finCongr (Nat.add_sub_of_le hr_le)).symm i)) = _
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]; rfl
  have hmem : σ i ∈ nz := by rw [hσ_eq]; exact (e1 ⟨i.val, hi⟩).2
  exact (Finset.mem_filter.mp hmem).2

/-- Almost-sure rank preservation for scaled Gaussian sketches:
if `A ∈ ℝ^{d × d}` is symmetric of rank `r` and `S ∈ ℝ^{l × d}` is a scaled Gaussian matrix, then
`rank (S A Sᵀ) = min l r` holds almost surely. -/
theorem ae_rank_mul_symm_mul_transpose_scaledGaussian {Ω : Type*} [MeasurableSpace Ω] {l d r : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hr : A.rank = r)
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P) :
    ∀ᵐ ω ∂P, (S ω * A * (S ω)ᵀ).rank = min l r := by
  classical
  have hl1 : 1 ≤ l := (isScaledGaussianLaw_iff.mp hS).1
  obtain ⟨Q, lam, hQ_orth, hA_eq, hlam_nz⟩ := exists_orth_diagonal_prefix_ne_zero hA
  let G : Ω → Matrix (Fin l) (Fin d) ℝ := fun ω ↦ S ω * Q
  have hG_law : HasLaw G (Matrix.scaledGaussianMatrixMeasure l d) P :=
    (isScaledGaussianLaw_iff.mp (hS.mul_orthogonal hQ_orth)).2
  have hSAS_eq : ∀ ω, S ω * A * (S ω)ᵀ = G ω * Matrix.diagonal lam * (G ω)ᵀ := fun ω ↦ by
    calc S ω * A * (S ω)ᵀ
        = S ω * (Q * Matrix.diagonal lam * Qᵀ) * (S ω)ᵀ := by rw [hA_eq]
      _ = G ω * Matrix.diagonal lam * (G ω)ᵀ := by simp [G, Matrix.transpose_mul, Matrix.mul_assoc]
  let m : ℕ := min l r
  have hm_l : m ≤ l := min_le_left l r
  have hm_r : m ≤ r := min_le_right l r
  have hm_d : m ≤ d := hm_r.trans (hr ▸ A.rank_le_height)
  have hdet_meas : MeasurableSet {M : Matrix (Fin l) (Fin d) ℝ |
      ((M * Matrix.diagonal lam * Mᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)).det ≠ 0} := by
    have hprod : Continuous (fun M : Matrix (Fin l) (Fin d) ℝ ↦
        M * Matrix.diagonal lam * Mᵀ) :=
      (continuous_id.matrix_mul continuous_const).matrix_mul
        (continuous_matrix fun a b ↦ continuous_apply_apply b a)
    have hcont : Continuous (fun M : Matrix (Fin l) (Fin d) ℝ ↦
        ((M * Matrix.diagonal lam * Mᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)).det) :=
      Continuous.matrix_det (continuous_matrix fun i j ↦
        (continuous_apply_apply (Fin.castLE hm_l i) (Fin.castLE hm_l j)).comp hprod)
    exact (isOpen_ne.preimage hcont).measurableSet
  have hdet_ae : ∀ᵐ M ∂(Matrix.scaledGaussianMatrixMeasure l d),
      ((M * Matrix.diagonal lam * Mᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)).det ≠ 0 := by
    let pMat : Matrix (Fin m) (Fin m) (MvPolynomial (Fin l × Fin d) ℝ) :=
      Matrix.of fun i j ↦ ∑ k : Fin d,
        MvPolynomial.C (lam k) *
          MvPolynomial.X (Fin.castLE hm_l i, k) * MvPolynomial.X (Fin.castLE hm_l j, k)
    let poly : MvPolynomial (Fin l × Fin d) ℝ := pMat.det
    have heval : ∀ (M : Matrix (Fin l) (Fin d) ℝ),
        MvPolynomial.eval (fun p : Fin l × Fin d ↦ M p.1 p.2) poly =
          ((M * Matrix.diagonal lam * Mᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)).det := by
      intro M
      rw [show poly = pMat.det from rfl, RingHom.map_det]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      change MvPolynomial.eval (fun p : Fin l × Fin d ↦ M p.1 p.2) (pMat i j) = _
      simp only [pMat, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hpoly_ne : poly ≠ 0 := by
      intro hzero
      let M₀ : Matrix (Fin l) (Fin d) ℝ :=
        Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < m then (1 : ℝ) else 0
      have h0 : MvPolynomial.eval (fun p : Fin l × Fin d ↦ M₀ p.1 p.2) poly = 0 := by
        rw [hzero, map_zero]
      rw [heval M₀] at h0
      have hsub_diag :
          (M₀ * Matrix.diagonal lam * M₀ᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l) =
            Matrix.diagonal (fun i : Fin m ↦ lam (Fin.castLE hm_d i)) := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, M₀, Matrix.of_apply, Fin.val_castLE]
        rw [Finset.sum_eq_single (Fin.castLE hm_d i)]
        · by_cases hij : i = j
          · subst hij; simp [i.isLt]
          · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
            simp [hij, hne]
        · intro k _ hk
          have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsub_diag, Matrix.det_diagonal] at h0
      exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦
        hlam_nz (Fin.castLE hm_d i) (by
          simpa only [hr, Fin.val_castLE] using lt_of_lt_of_le i.isLt hm_r)) h0
    rw [scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix]
    have hsmul : Measurable (fun M : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • M) :=
      (continuous_const_smul _).measurable
    rw [ae_map_iff hsmul.aemeasurable hdet_meas]
    have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix l d
    have hnull : (Measure.pi fun _ : Fin l × Fin d ↦ gaussianReal (0 : ℝ) 1)
        {x | MvPolynomial.eval x poly = 0} = 0 := by
      have _ : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ poly hpoly_ne
    have hstd_ae : ∀ᵐ M ∂(TauCeti.Probability.stdGaussianMatrix l d),
        ((M * Matrix.diagonal lam * Mᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)).det ≠ 0 := by
      have hpull := hmp.quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr hnull)
      filter_upwards [hpull] with M hM; rwa [heval M] at hM
    have hscale_ne : (Real.sqrt (l : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hl1))
    filter_upwards [hstd_ae] with M hM
    have hmat : (((Real.sqrt (l : ℝ))⁻¹ • M) * Matrix.diagonal lam *
          ((Real.sqrt (l : ℝ))⁻¹ • M)ᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l) =
        ((Real.sqrt (l : ℝ))⁻¹ ^ 2) •
          ((M * Matrix.diagonal lam * Mᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)) := by
      ext i j; simp [Matrix.smul_mul, Matrix.mul_smul, sq, mul_assoc]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero m (pow_ne_zero 2 hscale_ne)) hM
  have hG_det_ae : ∀ᵐ ω ∂P,
      ((G ω * Matrix.diagonal lam * (G ω)ᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)).det ≠
        0 :=
    (ae_map_iff hG_law.aemeasurable hdet_meas).mp (by rwa [hG_law.map_eq])
  filter_upwards [hG_det_ae] with ω hω
  have hle : (S ω * A * (S ω)ᵀ).rank ≤ m :=
    le_min (S ω * A * (S ω)ᵀ).rank_le_height
      (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hr.le)
  have hge : m ≤ (S ω * A * (S ω)ᵀ).rank := by
    rw [hSAS_eq ω]
    have hsub_rank :
        ((G ω * Matrix.diagonal lam * (G ω)ᵀ).submatrix (Fin.castLE hm_l) (Fin.castLE hm_l)).rank =
          m := by simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hω
    exact hsub_rank ▸ Matrix.rank_submatrix_le _ (Fin.castLE hm_l) (Fin.castLE hm_l)
  exact le_antisymm hle hge

/-- **Rank preservation probability:** if `A ∈ ℝ^{d × d}` is symmetric
of rank `r` and `S ∈ ℝ^{l × d}` is a scaled Gaussian matrix on `(Ω, P)`, then
`P.real {ω | (S ω * A * (S ω)ᵀ).rank = min l r} = 1`. -/
theorem measureReal_rank_mul_symm_mul_transpose_scaledGaussian {Ω : Type*} [MeasurableSpace Ω]
    {l d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hr : A.rank = r)
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P) :
    P.real {ω | (S ω * A * (S ω)ᵀ).rank = min l r} = 1 := by
  obtain ⟨_, hS_law⟩ := isScaledGaussianLaw_iff.mp hS
  have _ : IsProbabilityMeasure P := hS_law.isProbabilityMeasure
  have hae : ({ω | (S ω * A * (S ω)ᵀ).rank = min l r} : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [ae_rank_mul_symm_mul_transpose_scaledGaussian hA hr hS] with ω hω
    simp [hω]
  rw [measureReal_congr hae, probReal_univ]

/-! ### 6. Section 6.2 Gaussian Norm and Conditional Orthogonality Lemmas -/

/-- Explicit universal constant `C = 12` for `\label{lem:WrWr}`, valid for all `ε ∈ (0, 1)`. -/
def gaussianNormConst : ℝ := 12

/-- Definitional unfolding of `gaussianNormConst`. -/
theorem gaussianNormConst_def : gaussianNormConst = 12 := by
  unfold gaussianNormConst; rfl

/-- Positivity of `gaussianNormConst`. -/
theorem gaussianNormConst_pos : 0 < gaussianNormConst := by
  rw [gaussianNormConst_def]; norm_num

private lemma measureReal_pi_scaledGaussian_norm_sq_approx {l : ℕ} (hl : 1 ≤ l)
    {εS : ℝ} (hε0 : 0 < εS) (hε1 : εS < 1) :
    1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst) ≤
      (Measure.pi fun _ : Fin l ↦ gaussianReal (0 : ℝ) ⟨(l : ℝ)⁻¹, by positivity⟩).real
        {x : Fin l → ℝ | |∑ i : Fin l, x i ^ 2 - 1| ≤ εS} := by
  let v : ℝ≥0 := ⟨(l : ℝ)⁻¹, by positivity⟩
  let μ : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ gaussianReal (0 : ℝ) v
  have _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  let Z : Fin l → (Fin l → ℝ) → ℝ := fun i x ↦ Real.sqrt (l : ℝ) * x i
  have hZ_indep : iIndepFun Z μ := by
    have h0 := iIndepFun_pi (μ := fun _ : Fin l ↦ gaussianReal (0 : ℝ) v)
      (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa [Z, Function.comp_def] using h0.comp (fun _ (t : ℝ) ↦ Real.sqrt (l : ℝ) * t)
      (fun _ ↦ by fun_prop)
  have hZ_law : ∀ i : Fin l, HasLaw (Z i) (gaussianReal 0 1) μ := fun i ↦ by
    have hcoord : HasLaw (fun x : Fin l → ℝ ↦ x i) (gaussianReal (0 : ℝ) v) μ :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have hmul := gaussianReal_mul_const hcoord (Real.sqrt (l : ℝ))
    have hvar : NNReal.mk (Real.sqrt (l : ℝ) ^ 2) (sq_nonneg _) * v = 1 := by
      apply NNReal.coe_injective
      change Real.sqrt (l : ℝ) ^ 2 * (l : ℝ)⁻¹ = 1
      rw [Real.sq_sqrt hl_pos.le, mul_inv_cancel₀ hl_pos.ne']
    rw [mul_zero, hvar] at hmul
    simpa [Z, mul_comm] using hmul
  have _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have htail := hZ_indep.measureReal_sum_sq_gaussian_div_two_sided_le_exp hZ_law hε0.le hε1
  have hsum_eq : ∀ x : Fin l → ℝ,
      (∑ i : Fin l, Z i x ^ 2) / (Fintype.card (Fin l) : ℝ) = ∑ i : Fin l, x i ^ 2 := fun x ↦ by
    rw [Fintype.card_fin]
    have hterm : ∀ i : Fin l, Z i x ^ 2 = (l : ℝ) * x i ^ 2 := fun i ↦ by
      simp [Z, mul_pow, Real.sq_sqrt hl_pos.le]
    simp_rw [hterm, ← Finset.mul_sum]; field_simp [hl_pos.ne']
  simp_rw [hsum_eq, Fintype.card_fin] at htail
  have hgood_meas : MeasurableSet {x : Fin l → ℝ | |∑ i : Fin l, x i ^ 2 - 1| ≤ εS} :=
    measurableSet_le (by fun_prop : Continuous fun x : Fin l → ℝ ↦ |∑ i, x i ^ 2 - 1|).measurable
      measurable_const
  have hcompl_eq : {x : Fin l → ℝ | |∑ i : Fin l, x i ^ 2 - 1| ≤ εS}ᶜ =
      {x : Fin l → ℝ | ∑ i : Fin l, x i ^ 2 < 1 - εS ∨ 1 + εS < ∑ i : Fin l, x i ^ 2} := by
    ext x
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hexp_le : Real.exp (-(l : ℝ) * (εS ^ 2 / 2 - εS ^ 3 / 3) / 2) ≤
      Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst) := by
    refine Real.exp_le_exp.mpr ?_
    rw [gaussianNormConst_def]
    have : 0 ≤ εS ^ 2 * (1 - εS) := mul_nonneg (sq_nonneg εS) (by linarith)
    nlinarith
  have hbad : μ.real {x : Fin l → ℝ | |∑ i : Fin l, x i ^ 2 - 1| ≤ εS}ᶜ ≤
      2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst) := by
    rw [hcompl_eq]; exact htail.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  rw [probReal_compl_eq_one_sub hgood_meas] at hbad; linarith

/-- **Gaussian vector norm concentration:** if `w : Ω → EuclideanSpace ℝ
(Fin l)` (`1 ≤ l`) has i.i.d. `N(0, l⁻¹)` coordinates and `εS ∈ (0, 1)`, then
`P(|‖w‖² - 1| ≤ εS) ≥ 1 - 2 * exp (-l * εS² / gaussianNormConst)`. -/
theorem measureReal_scaledGaussianVec_norm_sq_approx {Ω : Type*} [MeasurableSpace Ω] {l : ℕ}
    (hl : 1 ≤ l) {w : Ω → EuclideanSpace ℝ (Fin l)} {P : Measure Ω}
    (hw : HasLaw (fun ω i ↦ (w ω).ofLp i)
      (Measure.pi fun _ : Fin l ↦ gaussianReal (0 : ℝ) ⟨(l : ℝ)⁻¹, by positivity⟩) P)
    {εS : ℝ} (hε0 : 0 < εS) (hε1 : εS < 1) :
    1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst) ≤
      P.real {ω | |‖w ω‖ ^ 2 - 1| ≤ εS} := by
  have hset : {ω | |‖w ω‖ ^ 2 - 1| ≤ εS} =
      (fun ω i ↦ (w ω).ofLp i) ⁻¹' {x : Fin l → ℝ | |∑ i : Fin l, x i ^ 2 - 1| ≤ εS} := by
    ext ω; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hmeas : MeasurableSet {x : Fin l → ℝ | |∑ i : Fin l, x i ^ 2 - 1| ≤ εS} :=
    measurableSet_le (by fun_prop : Continuous fun x : Fin l → ℝ ↦ |∑ i, x i ^ 2 - 1|).measurable
      measurable_const
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hw.aemeasurable hmeas, hw.map_eq]
  exact measureReal_pi_scaledGaussian_norm_sq_approx hl hε0 hε1

/-- **Standard normal four-sigma tail bound (`main.tex:1281-1283`):** for `Z ~ N(0, 1)`,
`P(|Z| ≤ 4) ≥ 9999 / 10000`. -/
theorem gaussianReal_abs_le_four :
    (9999 / 10000 : ℝ) ≤ (gaussianReal (0 : ℝ) 1).real {z : ℝ | |z| ≤ 4} := by
  have hmeas : MeasurableSet {z : ℝ | |z| ≤ 4} :=
    measurableSet_le continuous_abs.measurable measurable_const
  suffices htail : (gaussianReal (0 : ℝ) 1).real {z : ℝ | 4 < |z|} ≤ 1 / 10000 by
    have hcompl : {z : ℝ | |z| ≤ 4}ᶜ = {z : ℝ | 4 < |z|} := by ext z; simp
    rw [← hcompl, probReal_compl_eq_one_sub hmeas] at htail; linarith
  have hsplit : {z : ℝ | 4 < |z|} = Ioi (4 : ℝ) ∪ Iio (-4 : ℝ) := by
    ext z; simp only [Set.mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hsymm : (gaussianReal (0 : ℝ) 1).real (Iio (-4 : ℝ)) =
      (gaussianReal (0 : ℝ) 1).real (Ioi (4 : ℝ)) := by
    rw [measureReal_def, measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi 4]
    congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; simp [gaussianPDFReal]
  have htail_le : (gaussianReal (0 : ℝ) 1).real {z : ℝ | 4 < |z|} ≤
      2 * (gaussianReal (0 : ℝ) 1).real (Ioi (4 : ℝ)) := by
    rw [hsplit]; exact (measureReal_union_le _ _).trans (by rw [hsymm]; linarith)
  have hIoi_eq : (gaussianReal (0 : ℝ) 1).real (Ioi (4 : ℝ)) =
      ∫ x in Ioi (4 : ℝ), gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  have hderiv : ∀ x ∈ Ici (4 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      have hsq := ((hasDerivAt_id' x).pow 2).neg.div_const 2
      convert hsq using 1; ring
    convert h1.exp.neg using 1; ring
  have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
      have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
      simpa [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h2
    simpa using (Real.tendsto_exp_atBot.comp hsq).neg
  have hnn : ∀ x ∈ Ioi (4 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) := fun x hx ↦
    mul_nonneg (by linarith [mem_Ioi.mp hx]) (Real.exp_pos _).le
  have hftc : ∫ x in Ioi (4 : ℝ), x * Real.exp (-x ^ 2 / 2) = Real.exp (-8) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]; norm_num
  have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) (Ioi (4 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have hIoi_bound : ∫ x in Ioi (4 : ℝ), gaussianPDFReal 0 1 x ≤
      ((4 * Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-8) := by
    have hmono : ∫ x in Ioi (4 : ℝ), gaussianPDFReal 0 1 x ≤
        ∫ x in Ioi (4 : ℝ), ((4 * Real.sqrt (2 * Real.pi))⁻¹) * (x * Real.exp (-x ^ 2 / 2)) := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (hint.const_mul _) measurableSet_Ioi fun x hx ↦ ?_
      have hx4 : (4 : ℝ) < x := mem_Ioi.mp hx
      have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) =
          (4 * Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.exp (-x ^ 2 / 2)) := by
        field_simp [hsq_pos.ne']
      rw [h1]; gcongr
    rwa [integral_const_mul, hftc] at hmono
  have hnum : 2 * (((4 * Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-8)) ≤ 1 / 10000 := by
    have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      have h4 : (2 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) h4
    have hexp8 : (2700 : ℝ) < Real.exp 8 := by
      have hpow : (2.7 : ℝ) ^ (8 : ℕ) < Real.exp 1 ^ (8 : ℕ) :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hsimp : 2 * (((4 * Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-8)) =
        (2 * Real.sqrt (2 * Real.pi) * Real.exp 8)⁻¹ := by
      rw [Real.exp_neg]
      have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp_ne : Real.exp 8 ≠ 0 := (Real.exp_pos 8).ne'
      field_simp [hsq_ne, hexp_ne]; ring
    rw [hsimp, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  linarith [htail_le, hIoi_eq, hIoi_bound, hnum]

private lemma measurePreserving_colSplit_stdGaussianMatrix {l r : ℕ} (hr : 1 ≤ r) :
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    MeasurePreserving
      (fun G : Matrix (Fin l) (Fin r) ℝ ↦
        (fun i : {j : Fin r // j ≠ idxLast} ↦ WithLp.toLp 2 (fun a : Fin l ↦ G a i.1),
          WithLp.toLp 2 (fun a : Fin l ↦ G a idxLast)))
      (TauCeti.Probability.stdGaussianMatrix l r)
      ((Measure.pi fun _ : {j : Fin r // j ≠ idxLast} ↦
          stdGaussian (EuclideanSpace ℝ (Fin l))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin l)))) := by
  classical
  intro idxLast
  let μl : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ gaussianReal (0 : ℝ) 1
  let eCol : ({j : Fin r // j ≠ idxLast} ⊕ Unit) ≃ Fin r :=
    { toFun := fun s ↦ s.elim Subtype.val (fun _ ↦ idxLast)
      invFun := fun j ↦ if hj : j = idxLast then Sum.inr () else Sum.inl ⟨j, hj⟩
      left_inv := fun s ↦ by rcases s with ⟨j, hj⟩ | ⟨⟩ <;> simp_all
      right_inv := fun j ↦ by by_cases hj : j = idxLast <;> simp [hj] }
  let toCols : Matrix (Fin l) (Fin r) ℝ → (Fin r → Fin l → ℝ) := fun G j a ↦ G a j
  have htoCols_mp : MeasurePreserving toCols (TauCeti.Probability.stdGaussianMatrix l r)
      (Measure.pi fun _ : Fin r ↦ μl) := by
    refine ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply, ?_⟩
    have hmp_e := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix l r
    have hcurry : Measurable (fun x : Fin l × Fin r → ℝ ↦ fun j a ↦ x (a, j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (a, j)
    rw [show toCols = (fun x : Fin l × Fin r → ℝ ↦ fun j a ↦ x (a, j)) ∘
        (fun G : Matrix (Fin l) (Fin r) ℝ ↦ fun p : Fin l × Fin r ↦ G p.1 p.2) from rfl,
      ← Measure.map_map hcurry hmp_e.measurable, hmp_e.map_eq]
    have hswap := measurePreserving_piCongrLeft
      (fun _ : Fin r × Fin l ↦ gaussianReal (0 : ℝ) 1) (Equiv.prodComm (Fin l) (Fin r))
    let hme : MeasurableEquiv (Fin r → Fin l → ℝ) (Fin r × Fin l → ℝ) :=
      { toFun := fun f p ↦ f p.1 p.2, invFun := fun x j a ↦ x (j, a)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        measurable_toFun :=
          measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
        measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun a ↦
          measurable_pi_apply (j, a) }
    have hcur : MeasurePreserving hme (Measure.pi fun _ : Fin r ↦ μl)
        (Measure.pi fun _ : Fin r × Fin l ↦ gaussianReal (0 : ℝ) 1) := by
      refine ⟨hme.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
      rw [Measure.map_apply hme.measurable (MeasurableSet.univ_pi ht)]
      have hpre : (hme : (Fin r → Fin l → ℝ) → Fin r × Fin l → ℝ) ⁻¹' Set.univ.pi t =
          Set.univ.pi fun j : Fin r ↦ Set.univ.pi fun a : Fin l ↦ t (j, a) := by
        ext f; simp [hme, Set.mem_pi]
      rw [hpre, Measure.pi_pi]; simp_rw [μl, Measure.pi_pi, ← Fintype.prod_prod_type']
    have hfn : (fun x : Fin l × Fin r → ℝ ↦ fun j a ↦ x (a, j)) =
        (hme.symm : (Fin r × Fin l → ℝ) → Fin r → Fin l → ℝ) ∘
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodComm (Fin l) (Fin r))) := by
      funext x j a; simp [hme, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rw [hfn]; exact ((hcur.symm hme).comp hswap).map_eq
  have hsplit : MeasurePreserving
      (fun f : Fin r → Fin l → ℝ ↦ (fun i : {j : Fin r // j ≠ idxLast} ↦ f i.1, f idxLast))
      (Measure.pi fun _ : Fin r ↦ μl)
      ((Measure.pi fun _ : {j : Fin r // j ≠ idxLast} ↦ μl).prod μl) := by
    have h1 := (measurePreserving_piCongrLeft (fun _ : Fin r ↦ μl) eCol).symm
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Fin l → ℝ) eCol)
    have h2 := measurePreserving_sumPiEquivProdPi (fun _ : {j : Fin r // j ≠ idxLast} ⊕ Unit ↦ μl)
    have h3 : MeasurePreserving (fun g : Unit → Fin l → ℝ ↦ g ())
        (Measure.pi fun _ : Unit ↦ μl) μl := measurePreserving_eval (fun _ : Unit ↦ μl) ()
    convert ((MeasurePreserving.id _).prod h3).comp (h2.comp h1) using 1
    funext f; refine Prod.ext (funext fun i ↦ ?_) ?_ <;>
      simp [eCol, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  have htoLp : MeasurePreserving (WithLp.toLp 2 : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l))
      μl (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  exact ((measurePreserving_pi _ _ fun _ ↦ htoLp).prod htoLp).comp (hsplit.comp htoCols_mp)

private lemma stdGaussian_inner_unit_abs_le_four {l : ℕ} (v : EuclideanSpace ℝ (Fin l))
    (hv : ‖v‖ = 1) :
    (9999 / 10000 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin l))).real
      {x : EuclideanSpace ℝ (Fin l) | |⟪x, v⟫_ℝ| ≤ 4} := by
  have hdot := hasLaw_dotProduct_pi_gaussianReal v
  have h1 : ‖v‖₊ ^ 2 = (1 : ℝ≥0) := by apply NNReal.coe_injective; simp [coe_nnNorm, hv]
  rw [h1] at hdot
  have hmeas : MeasurableSet {z : ℝ | |z| ≤ 4} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hlaw_std : HasLaw (fun x : EuclideanSpace ℝ (Fin l) ↦ ⟪x, v⟫_ℝ) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin l))) := by
    rw [← map_pi_eq_stdGaussian]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin l) ↦ ⟪x, v⟫_ℝ) :=
      continuous_id.inner continuous_const
    refine ⟨hcont.measurable.aemeasurable, ?_⟩
    rw [Measure.map_map hcont.measurable (WithLp.measurable_toLp 2 _)]
    have hfn : (fun x : EuclideanSpace ℝ (Fin l) ↦ ⟪x, v⟫_ℝ) ∘
        (WithLp.toLp 2 : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l)) =
        fun g : Fin l → ℝ ↦ ∑ j : Fin l, g j * v j := by
      funext g
      simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hfn, hdot.map_eq]
  change (stdGaussian (EuclideanSpace ℝ (Fin l))).real
    ((fun x : EuclideanSpace ℝ (Fin l) ↦ ⟪x, v⟫_ℝ) ⁻¹' {z : ℝ | |z| ≤ 4}) ≥ _
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw_std.aemeasurable hmeas,
    hlaw_std.map_eq]
  exact gaussianReal_abs_le_four

private lemma hasLaw_scaledGaussian_mul_orthonormal {Ω : Type*} [MeasurableSpace Ω] {l d r : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    HasLaw (fun ω ↦ S ω * U) (Matrix.scaledGaussianMatrixMeasure l r) P := by
  obtain ⟨_, hS_law⟩ := isScaledGaussianLaw_iff.mp hS
  have hmul : Measurable (fun M : Matrix (Fin l) (Fin d) ℝ ↦ M * U) :=
    (continuous_id.matrix_mul continuous_const).measurable
  refine ⟨hmul.comp_aemeasurable hS_law.aemeasurable, ?_⟩
  rw [show (fun ω ↦ S ω * U) = (fun M ↦ M * U) ∘ S from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmul.aemeasurable hS_law.aemeasurable, hS_law.map_eq,
    scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix l d,
    scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix l r]
  have hsmul_d : Measurable (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) :=
    (continuous_const_smul _).measurable
  have hsmul_r : Measurable (fun G : Matrix (Fin l) (Fin r) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) :=
    (continuous_const_smul _).measurable
  rw [Measure.map_map hmul hsmul_d, show (fun M : Matrix (Fin l) (Fin d) ℝ ↦ M * U) ∘
        (fun G : Matrix (Fin l) (Fin d) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) =
      (fun G : Matrix (Fin l) (Fin r) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) ∘ (fun G ↦ G * U) from
      funext fun G ↦ by simp [Matrix.smul_mul], ← Measure.map_map hsmul_r hmul,
    (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix hU).map_eq]

private lemma measureReal_cond_ge_of_inter_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A₁ A₂ : Set Ω} {c : ℝ}
    (hpos : 0 < P.real A₁) (hinter : c * P.real A₁ ≤ P.real (A₁ ∩ A₂)) :
    c ≤ (P[|A₁]).real A₂ := by
  have hle : P (A₁ ∩ A₂) ≤ P.restrict A₁ A₂ := by
    rw [inter_comm]; exact Measure.le_restrict_apply A₁ A₂
  have hcond_ge : (P.real A₁)⁻¹ * P.real (A₁ ∩ A₂) ≤ (P[|A₁]).real A₂ := by
    rw [measureReal_def, measureReal_def, ProbabilityTheory.cond, measureReal_def]
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top (P.restrict A₁) A₂) hle) (inv_nonneg.mpr hpos.le)
  have hdiv : c ≤ (P.real A₁)⁻¹ * P.real (A₁ ∩ A₂) := by
    have h1 := mul_le_mul_of_nonneg_left hinter (inv_nonneg.mpr hpos.le)
    have h2 : (P.real A₁)⁻¹ * (c * P.real A₁) = c := by field_simp [hpos.ne']
    linarith
  exact hdiv.trans hcond_ge

private lemma measureReal_scaledGaussian_orth_core {Ω : Type*} [MeasurableSpace Ω] {l d r : ℕ}
    (hr : 1 ≤ r) {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) {εS : ℝ} (hε0 : 0 < εS)
    (I : Finset {j : Fin r // j ≠ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩}) :
    (9999 / 10000 : ℝ) ^ I.card *
        P.real {ω | |‖(S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦
          U a ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))‖ ^ 2 - 1| ≤ εS} ≤
      P.real ({ω | |‖(S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦
          U a ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))‖ ^ 2 - 1| ≤ εS} ∩
        {ω | ∀ i ∈ I, ⟪(S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a i.1)),
          (S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦
            U a ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩))⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}) := by
  classical
  have hl1 : 1 ≤ l := (isScaledGaussianLaw_iff.mp hS).1
  let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  let w : Fin r → Ω → EuclideanSpace ℝ (Fin l) :=
    fun i ω ↦ (S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a i))
  let A₁ : Set Ω := {ω | |‖w idxLast ω‖ ^ 2 - 1| ≤ εS}
  let A₂ : Set Ω := {ω | ∀ i ∈ I, ⟪w i.1 ω, w idxLast ω⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}
  change (9999 / 10000 : ℝ) ^ I.card * P.real A₁ ≤ P.real (A₁ ∩ A₂)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
  have hsqrt_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hl_pos
  have hlaw_SU := hasLaw_scaledGaussian_mul_orthonormal hS hU
  have hw_eq : ∀ i ω, w i ω = WithLp.toLp 2 (fun a : Fin l ↦ (S ω * U) a i) := fun i ω ↦ by
    apply WithLp.ofLp_injective 2; ext a
    simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  let B₁ : Set (EuclideanSpace ℝ (Fin l)) := {y | |(l : ℝ)⁻¹ * ‖y‖ ^ 2 - 1| ≤ εS}
  let B₂ : Set (({j : Fin r // j ≠ idxLast} → EuclideanSpace ℝ (Fin l)) ×
      EuclideanSpace ℝ (Fin l)) :=
    {p | ∀ i ∈ I, ⟪p.1 i, p.2⟫_ℝ ^ 2 ≤ 16 * (l : ℝ) * (1 + εS)}
  let B : Set (({j : Fin r // j ≠ idxLast} → EuclideanSpace ℝ (Fin l)) ×
      EuclideanSpace ℝ (Fin l)) := (Prod.snd ⁻¹' B₁) ∩ B₂
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_le (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin l) ↦
      |(l : ℝ)⁻¹ * ‖y‖ ^ 2 - 1|).measurable measurable_const
  have hB₂_meas : MeasurableSet B₂ := by
    rw [show B₂ = ⋂ i ∈ I, {p | ⟪p.1 i, p.2⟫_ℝ ^ 2 ≤ 16 * (l : ℝ) * (1 + εS)} from by
      ext p; simp [B₂]]
    exact Finset.measurableSet_biInter I fun i _ ↦ measurableSet_le
      ((((continuous_apply i).comp continuous_fst).inner continuous_snd).pow 2).measurable
      measurable_const
  have hB_meas : MeasurableSet B := (hB₁_meas.preimage measurable_snd).inter hB₂_meas
  let φ : Matrix (Fin l) (Fin r) ℝ →
      ({j : Fin r // j ≠ idxLast} → EuclideanSpace ℝ (Fin l)) × EuclideanSpace ℝ (Fin l) :=
    fun M ↦
      (fun i ↦ WithLp.toLp 2 (fun a : Fin l ↦ Real.sqrt (l : ℝ) * M a i.1),
        WithLp.toLp 2 (fun a : Fin l ↦ Real.sqrt (l : ℝ) * M a idxLast))
  have hφ_meas : Measurable φ := Measurable.prodMk
    (measurable_pi_iff.mpr fun _ ↦ (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.mul Matrix.measurable_apply))
    ((WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.mul Matrix.measurable_apply))
  let ν₁ : Measure ({j : Fin r // j ≠ idxLast} → EuclideanSpace ℝ (Fin l)) :=
    Measure.pi fun _ : {j : Fin r // j ≠ idxLast} ↦ stdGaussian (EuclideanSpace ℝ (Fin l))
  let ν₂ : Measure (EuclideanSpace ℝ (Fin l)) := stdGaussian (EuclideanSpace ℝ (Fin l))
  have hφ_law : HasLaw (fun ω ↦ φ (S ω * U)) (ν₁.prod ν₂) P := by
    refine ⟨hφ_meas.comp_aemeasurable hlaw_SU.aemeasurable, ?_⟩
    rw [show (fun ω ↦ φ (S ω * U)) = φ ∘ fun ω ↦ S ω * U from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hlaw_SU.aemeasurable,
      hlaw_SU.map_eq, scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix l r]
    have hsmul_r : Measurable (fun G : Matrix (Fin l) (Fin r) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) :=
      (continuous_const_smul _).measurable
    rw [Measure.map_map hφ_meas hsmul_r]
    have hcomp : φ ∘ (fun G : Matrix (Fin l) (Fin r) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) =
        fun G : Matrix (Fin l) (Fin r) ℝ ↦
          (fun i : {j : Fin r // j ≠ idxLast} ↦ WithLp.toLp 2 (fun a : Fin l ↦ G a i.1),
            WithLp.toLp 2 (fun a : Fin l ↦ G a idxLast)) := by
      funext G; refine Prod.ext (funext fun i ↦ ?_) ?_ <;>
        (apply WithLp.ofLp_injective 2; ext a; simp [φ, mul_inv_cancel_left₀ hsqrt_pos.ne'])
    rw [hcomp]
    exact (measurePreserving_colSplit_stdGaussianMatrix (l := l) hr).map_eq
  have hpre_A₁ : A₁ = (fun ω ↦ φ (S ω * U)) ⁻¹' (Prod.snd ⁻¹' B₁) := by
    ext ω; simp only [A₁, B₁, mem_preimage, Set.mem_ofPred_eq, hw_eq]
    have hnorm : ‖(φ (S ω * U)).2‖ ^ 2 = (l : ℝ) *
        ‖WithLp.toLp 2 (fun a : Fin l ↦ (S ω * U) a idxLast)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ a : Fin l, ‖(φ (S ω * U)).2 a‖ ^ 2 =
          (l : ℝ) * ‖(S ω * U) a idxLast‖ ^ 2 := fun a ↦ by
        change ‖Real.sqrt (l : ℝ) * (S ω * U) a idxLast‖ ^ 2 = _
        rw [norm_mul, mul_pow, Real.norm_of_nonneg hsqrt_pos.le, Real.sq_sqrt hl_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hnorm, inv_mul_cancel_left₀ hl_pos.ne']
  have hpre_inter : A₁ ∩ A₂ = (fun ω ↦ φ (S ω * U)) ⁻¹' B := by
    ext ω; simp only [B, mem_inter_iff, mem_preimage, hpre_A₁]
    refine and_congr_right fun _ ↦ ?_
    change (∀ i ∈ I, ⟪w i.1 ω, w idxLast ω⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)) ↔
      (∀ i ∈ I, ⟪(φ (S ω * U)).1 i, (φ (S ω * U)).2⟫_ℝ ^ 2 ≤ 16 * (l : ℝ) * (1 + εS))
    refine forall₂_congr fun i _ ↦ ?_
    rw [hw_eq i.1 ω, hw_eq idxLast ω]
    have hinner : ⟪(φ (S ω * U)).1 i, (φ (S ω * U)).2⟫_ℝ =
        (l : ℝ) * ⟪WithLp.toLp 2 (fun a : Fin l ↦ (S ω * U) a i.1),
          WithLp.toLp 2 (fun a : Fin l ↦ (S ω * U) a idxLast)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change (Real.sqrt (l : ℝ) * (S ω * U) a idxLast) * (Real.sqrt (l : ℝ) * (S ω * U) a i.1) =
        (l : ℝ) * ((S ω * U) a idxLast * (S ω * U) a i.1)
      calc _ = (Real.sqrt (l : ℝ) ^ 2) * ((S ω * U) a idxLast * (S ω * U) a i.1) := by ring
        _ = _ := by rw [Real.sq_sqrt hl_pos.le]
    rw [hinner, mul_pow]
    constructor
    · intro h
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg (l : ℝ))).trans_eq (by field_simp [hl_pos.ne'])
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg (l : ℝ)))
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hl_pos.ne'), one_mul] at hmul
      exact hmul.trans_eq (by field_simp [hl_pos.ne'])
  have hslice_bound : ∀ y ∈ B₁,
      ENNReal.ofReal ((9999 / 10000 : ℝ) ^ I.card) ≤
        ν₁ {x : {j : Fin r // j ≠ idxLast} → EuclideanSpace ℝ (Fin l) | (x, y) ∈ B₂} := by
    intro y hy
    have hy_abs : |(l : ℝ)⁻¹ * ‖y‖ ^ 2 - 1| ≤ εS := hy
    have hy_norm_le : ‖y‖ ^ 2 ≤ (l : ℝ) * (1 + εS) := by
      have h2 := mul_le_mul_of_nonneg_left
        (show (l : ℝ)⁻¹ * ‖y‖ ^ 2 ≤ 1 + εS by linarith [(abs_le.mp hy_abs).2]) hl_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul] at h2
    by_cases hy0 : y = 0
    · subst hy0
      have huniv : {x | (x, (0 : EuclideanSpace ℝ (Fin l))) ∈ B₂} = Set.univ := by
        ext x; simp only [B₂, Set.mem_ofPred_eq, Set.mem_univ, iff_true, inner_zero_right,
          zero_pow two_ne_zero]
        intro _ _; positivity
      rw [huniv, measure_univ]
      exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · let v : EuclideanSpace ℝ (Fin l) := ‖y‖⁻¹ • y
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      let slice : {j : Fin r // j ≠ idxLast} → Set (EuclideanSpace ℝ (Fin l)) :=
        fun i ↦ if i ∈ I then {u : EuclideanSpace ℝ (Fin l) | |⟪u, v⟫_ℝ| ≤ 4} else Set.univ
      have hbox_sub : Set.univ.pi slice ⊆ {x | (x, y) ∈ B₂} := by
        intro x hx i hi
        have hxi : |⟪x i, v⟫_ℝ| ≤ 4 := by simpa [slice, hi] using hx i (mem_univ i)
        have hsq1 : ⟪x i, v⟫_ℝ ^ 2 ≤ 16 := by
          have h := pow_le_pow_left₀ (abs_nonneg _) hxi 2; rw [sq_abs] at h; linarith
        have hinner_v : ⟪x i, y⟫_ℝ = ‖y‖ * ⟪x i, v⟫_ℝ := by
          simp only [v, inner_smul_right]; rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
        rw [hinner_v, mul_pow]
        calc ‖y‖ ^ 2 * ⟪x i, v⟫_ℝ ^ 2 ≤ ((l : ℝ) * (1 + εS)) * 16 :=
              mul_le_mul hy_norm_le hsq1 (sq_nonneg _) (by positivity)
          _ = 16 * (l : ℝ) * (1 + εS) := by ring
      have hbox_meas : ENNReal.ofReal ((9999 / 10000 : ℝ) ^ I.card) ≤ ν₁ (Set.univ.pi slice) := by
        rw [show ν₁ (Set.univ.pi slice) = ∏ i : {j : Fin r // j ≠ idxLast}, ν₂ (slice i) from
          Measure.pi_pi _ _]
        calc ENNReal.ofReal ((9999 / 10000 : ℝ) ^ I.card)
            = (ENNReal.ofReal (9999 / 10000 : ℝ)) ^ I.card :=
              ENNReal.ofReal_pow (by norm_num) I.card
          _ = ∏ i : {j : Fin r // j ≠ idxLast},
                (if i ∈ I then ENNReal.ofReal (9999 / 10000 : ℝ) else 1) := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ ≤ ∏ i : {j : Fin r // j ≠ idxLast}, ν₂ (slice i) := by
              refine Finset.prod_le_prod fun i _ ↦ ?_
              by_cases hi : i ∈ I
              · simp only [hi, ↓reduceIte, slice]
                rw [← ENNReal.ofReal_toReal (measure_ne_top ν₂ _)]
                exact ENNReal.ofReal_le_ofReal (stdGaussian_inner_unit_abs_le_four v hv_norm)
              · simp [hi, slice, measure_univ]
      exact hbox_meas.trans (measure_mono hbox_sub)
  have hprod_bound : ENNReal.ofReal ((9999 / 10000 : ℝ) ^ I.card) * ν₂ B₁ ≤ (ν₁.prod ν₂) B := by
    rw [Measure.prod_apply_symm hB_meas]
    calc ENNReal.ofReal ((9999 / 10000 : ℝ) ^ I.card) * ν₂ B₁
        = ∫⁻ y, B₁.indicator (fun _ ↦ ENNReal.ofReal ((9999 / 10000 : ℝ) ^ I.card)) y ∂ν₂ := by
          rw [lintegral_indicator_const hB₁_meas]
      _ ≤ ∫⁻ y, ν₁ ((fun x ↦ (x, y)) ⁻¹' B) ∂ν₂ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ B₁
          · rw [Set.indicator_of_mem hy, show (fun x ↦ (x, y)) ⁻¹' B = {x | (x, y) ∈ B₂} from by
              ext x; simp [B, hy]]
            exact hslice_bound y hy
          · rw [Set.indicator_of_notMem hy]; exact bot_le
  have hA₁_eq : P.real A₁ = ν₂.real B₁ := by
    rw [hpre_A₁, measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hφ_law.aemeasurable (hB₁_meas.preimage measurable_snd),
      hφ_law.map_eq, ← Measure.map_apply measurable_snd hB₁_meas, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hinter_eq : P.real (A₁ ∩ A₂) = (ν₁.prod ν₂).real B := by
    rw [hpre_inter, measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hφ_law.aemeasurable hB_meas, hφ_law.map_eq]
  rw [hA₁_eq, hinter_eq, measureReal_def, measureReal_def]
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hprod_bound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- **Single-index conditional approximate orthogonality:** for `1 ≤ r`,
a scaled Gaussian matrix `S ∈ ℝ^{l × d}`, orthonormal columns `U ∈ ℝ^{d × r}` (`Uᵀ * U = 1`),
`εS > 0`, and any index `i ≠ r - 1`, setting `w_j = S u_j`,
`P(A₁ ∩ A₂) ≥ (9999 / 10000) * P(A₁)` and `P(A₂ | A₁) ≥ 9999 / 10000` whenever `0 < P(A₁)`,
where `A₁ = {|‖w_{r-1}‖² - 1| ≤ εS}` and `A₂ = {⟪w_i, w_{r-1}⟫² ≤ 16 l⁻¹ (1 + εS)}`. -/
theorem measureReal_inner_sq_scaledGaussianCols_cond {Ω : Type*} [MeasurableSpace Ω] {l d r : ℕ}
    (hr : 1 ≤ r) {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} (hS : IsScaledGaussianLaw S P)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) {εS : ℝ} (hε0 : 0 < εS)
    {i : Fin r} (hi : i ≠ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) :
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    let w : Fin r → Ω → EuclideanSpace ℝ (Fin l) :=
      fun j ω ↦ (S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a j))
    let A₁ : Set Ω := {ω | |‖w idxLast ω‖ ^ 2 - 1| ≤ εS}
    let A₂ : Set Ω := {ω | ⟪w i ω, w idxLast ω⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}
    (9999 / 10000 : ℝ) * P.real A₁ ≤ P.real (A₁ ∩ A₂) ∧
      (0 < P.real A₁ → (9999 / 10000 : ℝ) ≤ (P[|A₁]).real A₂) := by
  have _ : IsProbabilityMeasure P := (isScaledGaussianLaw_iff.mp hS).2.isProbabilityMeasure
  intro idxLast w A₁ A₂
  have hcore := measureReal_scaledGaussian_orth_core hr hS hU hε0 {⟨i, hi⟩}
  have hset_eq : {ω | ∀ j ∈ ({⟨i, hi⟩} : Finset {j : Fin r // j ≠ idxLast}),
      ⟪(S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a j.1)),
        (S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a idxLast))⟫_ℝ ^ 2 ≤
        16 * (l : ℝ)⁻¹ * (1 + εS)} = A₂ := by ext ω; simp [A₂, w]
  have hinter : (9999 / 10000 : ℝ) * P.real A₁ ≤ P.real (A₁ ∩ A₂) := by
    rw [Finset.card_singleton, pow_one] at hcore; exact hset_eq ▸ hcore
  exact ⟨hinter, fun hpos ↦ measureReal_cond_ge_of_inter_ge hpos hinter⟩

/-- **Joint conditional approximate orthogonality:** for `1 ≤ r`,
a scaled Gaussian matrix `S ∈ ℝ^{l × d}`, orthonormal columns `U ∈ ℝ^{d × r}` (`Uᵀ * U = 1`),
and `εS > 0`, setting `w_j = S u_j`,
`P(A₁ ∩ A₂) ≥ (9999 / 10000) ^ (r - 1) * P(A₁)` and `P(A₂ | A₁) ≥ (9999 / 10000) ^ (r - 1)`
whenever `0 < P(A₁)`, where `A₁ = {|‖w_{r-1}‖² - 1| ≤ εS}` and
`A₂ = {∀ i ≠ r - 1, ⟪w_i, w_{r-1}⟫² ≤ 16 l⁻¹ (1 + εS)}`. -/
theorem measureReal_forall_inner_sq_scaledGaussianCols_cond {Ω : Type*} [MeasurableSpace Ω]
    {l d r : ℕ} (hr : 1 ≤ r) {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsScaledGaussianLaw S P) {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {εS : ℝ} (hε0 : 0 < εS) :
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    let w : Fin r → Ω → EuclideanSpace ℝ (Fin l) :=
      fun j ω ↦ (S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a j))
    let A₁ : Set Ω := {ω | |‖w idxLast ω‖ ^ 2 - 1| ≤ εS}
    let A₂ : Set Ω :=
      {ω | ∀ i : Fin r, i ≠ idxLast → ⟪w i ω, w idxLast ω⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}
    (9999 / 10000 : ℝ) ^ (r - 1) * P.real A₁ ≤ P.real (A₁ ∩ A₂) ∧
      (0 < P.real A₁ → (9999 / 10000 : ℝ) ^ (r - 1) ≤ (P[|A₁]).real A₂) := by
  classical
  have _ : IsProbabilityMeasure P := (isScaledGaussianLaw_iff.mp hS).2.isProbabilityMeasure
  intro idxLast w A₁ A₂
  have hcore := measureReal_scaledGaussian_orth_core hr hS hU hε0 Finset.univ
  have hcard : (Finset.univ : Finset {j : Fin r // j ≠ idxLast}).card = r - 1 := by
    rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hset_eq : {ω | ∀ j ∈ (Finset.univ : Finset {j : Fin r // j ≠ idxLast}),
      ⟪(S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a j.1)),
        (S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a idxLast))⟫_ℝ ^ 2 ≤
        16 * (l : ℝ)⁻¹ * (1 + εS)} = A₂ := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left, Subtype.forall, A₂, w]
  have hinter : (9999 / 10000 : ℝ) ^ (r - 1) * P.real A₁ ≤ P.real (A₁ ∩ A₂) := by
    rw [hcard] at hcore; exact hset_eq ▸ hcore
  exact ⟨hinter, fun hpos ↦ measureReal_cond_ge_of_inter_ge hpos hinter⟩

/-- **Joint norm concentration and approximate orthogonality:** for
`1 ≤ r`, a scaled Gaussian matrix `S ∈ ℝ^{l × d}`, orthonormal columns `U ∈ ℝ^{d × r}`
(`Uᵀ * U = 1`), and `εS ∈ (0, 1)`, setting `w_j = S u_j`,
`P({|‖w_{r-1}‖² - 1| ≤ εS} ∩ {∀ i ≠ r - 1, ⟪w_i, w_{r-1}⟫² ≤ 16 l⁻¹ (1 + εS)}) ≥
(9999 / 10000) ^ (r - 1) * (1 - 2 * exp (-l * εS² / gaussianNormConst))`. -/
theorem measureReal_norm_and_inner_sq_scaledGaussianCols {Ω : Type*} [MeasurableSpace Ω]
    {l d r : ℕ} (hr : 1 ≤ r) {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω}
    (hS : IsScaledGaussianLaw S P) {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {εS : ℝ} (hε0 : 0 < εS) (hε1 : εS < 1) :
    let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    let w : Fin r → Ω → EuclideanSpace ℝ (Fin l) :=
      fun j ω ↦ (S ω).toEuclideanLin (WithLp.toLp 2 (fun a ↦ U a j))
    let A₁ : Set Ω := {ω | |‖w idxLast ω‖ ^ 2 - 1| ≤ εS}
    let A₂ : Set Ω :=
      {ω | ∀ i : Fin r, i ≠ idxLast → ⟪w i ω, w idxLast ω⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)}
    (9999 / 10000 : ℝ) ^ (r - 1) *
        (1 - 2 * Real.exp (-(l : ℝ) * εS ^ 2 / gaussianNormConst)) ≤
      P.real (A₁ ∩ A₂) := by
  have hl1 : 1 ≤ l := (isScaledGaussianLaw_iff.mp hS).1
  intro idxLast w A₁ A₂
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
  have hcond := (measureReal_forall_inner_sq_scaledGaussianCols_cond hr hS hU hε0).1
  have hlaw_SU := hasLaw_scaledGaussian_mul_orthonormal hS hU
  let v : ℝ≥0 := ⟨(l : ℝ)⁻¹, by positivity⟩
  have hlaw_w : HasLaw (fun ω a ↦ (w idxLast ω).ofLp a)
      (Measure.pi fun _ : Fin l ↦ gaussianReal (0 : ℝ) v) P := by
    let colLast : Matrix (Fin l) (Fin r) ℝ → (Fin l → ℝ) := fun M a ↦ M a idxLast
    have hcol_meas : Measurable colLast := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
    have hfn : (fun ω a ↦ (w idxLast ω).ofLp a) = colLast ∘ (fun ω ↦ S ω * U) := by
      funext ω a
      simp [w, colLast, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply]
    rw [hfn]
    refine ⟨hcol_meas.comp_aemeasurable hlaw_SU.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hcol_meas.aemeasurable hlaw_SU.aemeasurable,
      hlaw_SU.map_eq, scaledGaussianMatrixMeasure_eq_map_stdGaussianMatrix l r]
    have hsmul : Measurable (fun G : Matrix (Fin l) (Fin r) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) :=
      (continuous_const_smul _).measurable
    rw [Measure.map_map hcol_meas hsmul]
    have hof_mp : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin l → ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin l)))
        (Measure.pi fun _ : Fin l ↦ gaussianReal (0 : ℝ) 1) := by
      refine ⟨WithLp.measurable_ofLp 2 _, ?_⟩
      rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 _)
        (WithLp.measurable_toLp 2 _)]
      exact Measure.map_id
    have hmp_last := hof_mp.comp
      (measurePreserving_snd.comp (measurePreserving_colSplit_stdGaussianMatrix (l := l) hr))
    have hcomp : colLast ∘ (fun G : Matrix (Fin l) (Fin r) ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ • G) =
        (fun x : Fin l → ℝ ↦ fun a : Fin l ↦ (Real.sqrt (l : ℝ))⁻¹ * x a) ∘
          (WithLp.ofLp (p := 2) (V := Fin l → ℝ) ∘ Prod.snd ∘ fun G : Matrix (Fin l) (Fin r) ℝ ↦
            (fun i : {j : Fin r // j ≠ idxLast} ↦ WithLp.toLp 2 (fun a : Fin l ↦ G a i.1),
              WithLp.toLp 2 (fun a : Fin l ↦ G a idxLast))) := rfl
    have hscale_meas :
        Measurable (fun x : Fin l → ℝ ↦ fun a : Fin l ↦ (Real.sqrt (l : ℝ))⁻¹ * x a) :=
      measurable_pi_iff.mpr fun a ↦ measurable_const.mul (measurable_pi_apply a)
    rw [hcomp, ← Measure.map_map hscale_meas hmp_last.measurable, hmp_last.map_eq]
    have hcoord_mp : ∀ _ : Fin l, MeasurePreserving (fun t : ℝ ↦ (Real.sqrt (l : ℝ))⁻¹ * t)
        (gaussianReal (0 : ℝ) 1) (gaussianReal (0 : ℝ) v) := fun _ ↦ by
      refine ⟨measurable_const.mul measurable_id, ?_⟩
      have hmul := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) (Real.sqrt (l : ℝ))⁻¹
      have hvar : NNReal.mk ((Real.sqrt (l : ℝ))⁻¹ ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = v := by
        apply NNReal.coe_injective
        change ((Real.sqrt (l : ℝ))⁻¹ ^ 2) * (1 : ℝ) = (l : ℝ)⁻¹
        rw [inv_pow, Real.sq_sqrt hl_pos.le, mul_one]
      rwa [mul_zero, hvar] at hmul
    exact (measurePreserving_pi (fun _ : Fin l ↦ gaussianReal (0 : ℝ) 1)
      (fun _ : Fin l ↦ gaussianReal (0 : ℝ) v) hcoord_mp).map_eq
  exact (mul_le_mul_of_nonneg_left
    (measureReal_scaledGaussianVec_norm_sq_approx hl1 hlaw_w hε0 hε1) (by positivity)).trans hcond

end Papers.arxiv_2501_09734
