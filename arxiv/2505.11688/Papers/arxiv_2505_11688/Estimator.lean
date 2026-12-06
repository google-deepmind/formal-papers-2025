module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Deterministic Theory of the ℓ₂-Norm Estimator and Frobenius-Sphere Covering

This module develops the deterministic optimization, matrix-norm, and metric-entropy foundations for
identifying a finite-memory linear operator `G_star : Matrix (Fin r) (Fin M) ℝ` from corrupted
vector-valued observations `y t ∈ EuclideanSpace ℝ (Fin r)` and feature vectors
`ψ t ∈ EuclideanSpace ℝ (Fin M)` over a horizon `t ∈ Finset.Ico τ T` via unsquared Euclidean
residual minimization (`arXiv:2505.11688v3`):
`∑ t ∈ Finset.Ico τ T, ‖y t - G.toEuclideanLin (ψ t)‖`.

## Main declarations

* `frobenius_norm_sq_eq_sum`, `trace_transpose_mul_self_eq_frobenius_sq`: identities relating the
  squared Frobenius norm `‖Z‖ ^ 2` to entrywise sums of squares and `(Zᵀ * Z).trace`.
* `colEuclidean`, `toEuclideanLin_eq_sum_smul_colEuclidean`, `sum_norm_colEuclidean_sq`,
  `frobenius_le_sum_norm_colEuclidean`, `sum_norm_colEuclidean_le_sqrt_mul_frobenius`,
  `norm_toEuclideanLin_le_frobenius`: column decomposition and Frobenius operator bounds for
  `Z.toEuclideanLin`.
* `norm_toEuclideanLin_sq_eq_trace`, `mul_frobenius_sq_le_trace_of_posSemidef_sub`: quadratic
  trace representation and Loewner lower bound `c * ‖Z‖ ^ 2 ≤ (Zᵀ * Z * S).trace` when `S - c • 1`
  is positive semidefinite.
* `frobeniusSphere`: the unit Frobenius sphere `Metric.sphere 0 1` in `Matrix (Fin r) (Fin M) ℝ`.
* `signedIndicator`, `signedMarginSum`: the `±1`-valued event indicator and the signed margin sum
  `∑ t ∈ Finset.Ico τ T, signedIndicator (W t = 0) * ‖Z.toEuclideanLin (ψ t)‖`, with homogeneity
  (`signedMarginSum_smul`), clean-minus-corrupted decomposition
  (`signedMarginSum_eq_clean_sub_corrupted`), Lipschitz continuity in the Frobenius norm
  (`abs_signedMarginSum_sub_le`), perturbation lower bound (`signedMarginSum_le_sum_norm_add_sub`),
  and canonical basis excitation bound (`one_le_signedMarginSum_of_single_clean`).
* `l2EstimatorObj`, `IsL2Estimator`, `exists_isL2Estimator`: objective and optimality predicate for
  the unsquared Euclidean norm estimator, together with unconditional global existence of a
  minimizer on `Matrix (Fin r) (Fin M) ℝ`.
* `isL2Estimator_unique_of_signedMarginSum_pos`, `isL2Estimator_unique_of_clean_gt_corrupted`:
  exact recovery and uniqueness of `G_star` under zero past-state and approximation residuals
  whenever the signed margin sum is strictly positive on `frobeniusSphere r M`.
* `sum_norm_add_sub_le_two_mul_residuals`,
  `frobenius_sub_le_of_isL2Estimator_of_signedMarginSum_ge`: deterministic perturbation bound and
  Frobenius estimation error bound `‖G_star - G_hat‖ ≤ 2 * (∑ ...) / γ` under nonzero state
  truncation and approximation residuals.
* `exists_finset_isCover_frobeniusSphere`, `forall_frobeniusSphere_signedMarginSum_ge_of_isCover`:
  volumetric `(1 + 2 / ε) ^ (r * M)` internal `ε`-net bound on `frobeniusSphere r M` and uniform
  positive-margin transfer from a finite net to the full sphere.
* `sum_abs_le_sqrt_mul_norm`, `div_sqrt_le_sup_abs`, `onesEuclidean`,
  `sum_abs_onesEuclidean_eq_sqrt_mul_norm`, `div_sqrt_onesEuclidean_eq_sup_abs`: `ℓ₁`/`ℓ₂`/`ℓ_∞`
  norm comparisons on `EuclideanSpace ℝ (Fin r)` and sharpness at the all-ones vector.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
* `Eq. (12)` (`l2EstimatorObj` objective in Section 2) — `l2EstimatorObj`, `IsL2Estimator`,
  `exists_isL2Estimator`.
* `Theorem 3.3` — `signedMarginSum_eq_clean_sub_corrupted`,
  `isL2Estimator_unique_of_clean_gt_corrupted`.
* `Theorem D.1`, `Eq. (32)`, and triangle-inequality margin bound in `Theorem D.1` —
  `signedIndicator`, `signedMarginSum`, `signedMarginSum_le_sum_norm_add_sub`,
  `isL2Estimator_unique_of_signedMarginSum_pos`.
* Basis-map column-norm and minimum-eigenvalue bounds in `Lemma D.3` — `colEuclidean`,
  `toEuclideanLin_eq_sum_smul_colEuclidean`, `sum_norm_colEuclidean_le_sqrt_mul_frobenius`,
  `norm_toEuclideanLin_le_frobenius`, `norm_toEuclideanLin_sq_eq_trace`,
  `mul_frobenius_sq_le_trace_of_posSemidef_sub`.
* `Lemma D.7` and net discretization in `Theorem D.8` — `frobeniusSphere`,
  `exists_finset_isCover_frobeniusSphere`, `abs_signedMarginSum_sub_le`,
  `forall_frobeniusSphere_signedMarginSum_ge_of_isCover`.
* `Eq. (17)`, `Eq. (73)`, and deterministic error bound in `Theorem D.10` —
  `sum_norm_add_sub_le_two_mul_residuals`,
  `frobenius_sub_le_of_isL2Estimator_of_signedMarginSum_ge`.
* `Remark 3.4` — `sum_abs_le_sqrt_mul_norm`, `div_sqrt_le_sup_abs`, `onesEuclidean`,
  `sum_abs_onesEuclidean_eq_sqrt_mul_norm`, `div_sqrt_onesEuclidean_eq_sup_abs`.
-/

public section

namespace Papers.arxiv_2505_11688

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Frobenius Norm, Column Decomposition, and Loewner Trace Bounds -/

section FrobeniusAndColumns

/-- The squared Frobenius norm of a real `r × M` matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) :
    ‖Z‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin M, (Z i j) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin M, ‖Z i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- For any real `r × M` matrix `Z`, the trace of `Zᵀ * Z` equals the squared Frobenius norm
`‖Z‖ ^ 2`. -/
theorem trace_transpose_mul_self_eq_frobenius_sq {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) :
    (Zᵀ * Z).trace = ‖Z‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Matrix.trace]
  simp_rw [diag_apply, Matrix.mul_apply, transpose_apply, ← sq]
  exact Finset.sum_comm

/-- The `j`-th column of `Z : Matrix (Fin r) (Fin M) ℝ` viewed as a vector in
`EuclideanSpace ℝ (Fin r)`. -/
def colEuclidean {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) (j : Fin M) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ Z i j)

theorem colEuclidean_def {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) (j : Fin M) :
    colEuclidean Z j = WithLp.toLp 2 (fun i ↦ Z i j) := by
  rfl

@[simp, grind =]
theorem colEuclidean_ofLp {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) (j : Fin M) (i : Fin r) :
    (colEuclidean Z j).ofLp i = Z i j := by
  rfl

/-- Applying `Z.toEuclideanLin` to a Euclidean vector `v` expands as the linear combination of the
Euclidean columns of `Z` weighted by the coordinates of `v`. -/
theorem toEuclideanLin_eq_sum_smul_colEuclidean {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) :
    Z.toEuclideanLin v = ∑ j : Fin M, v.ofLp j • colEuclidean Z j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The sum of squared Euclidean norms of the columns of `Z` equals its squared Frobenius norm. -/
theorem sum_norm_colEuclidean_sq {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) :
    ∑ j : Fin M, ‖colEuclidean Z j‖ ^ 2 = ‖Z‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, ← Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colEuclidean_ofLp, Real.norm_eq_abs, sq_abs]

/-- The Frobenius norm of `Z` is bounded above by the sum of the Euclidean norms of its columns. -/
theorem frobenius_le_sum_norm_colEuclidean {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) :
    ‖Z‖ ≤ ∑ j : Fin M, ‖colEuclidean Z j‖ := by
  have hsq : ‖Z‖ ^ 2 ≤ (∑ j : Fin M, ‖colEuclidean Z j‖) ^ 2 := by
    rw [← sum_norm_colEuclidean_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg (colEuclidean Z j)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun j _ ↦ norm_nonneg (colEuclidean Z j))

/-- By the Cauchy–Schwarz inequality, the sum of the Euclidean norms of the `M` columns of `Z` is
at most `√M * ‖Z‖`. -/
theorem sum_norm_colEuclidean_le_sqrt_mul_frobenius {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ) :
    ∑ j : Fin M, ‖colEuclidean Z j‖ ≤ Real.sqrt M * ‖Z‖ := by
  have hcs :
      (∑ j : Fin M, (1 : ℝ) * ‖colEuclidean Z j‖) ^ 2 ≤
        (∑ _j : Fin M, (1 : ℝ) ^ 2) * ∑ j : Fin M, ‖colEuclidean Z j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖colEuclidean Z j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sum_norm_colEuclidean_sq] at hcs
  have hrhs : (Real.sqrt M * ‖Z‖) ^ 2 = (M : ℝ) * ‖Z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [← hrhs] at hcs
  exact le_of_sq_le_sq hcs (by positivity)

/-- The Euclidean norm of `Z.toEuclideanLin v` is bounded by the product of the Frobenius norm of
`Z` and the Euclidean norm of `v`. -/
theorem norm_toEuclideanLin_le_frobenius {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) :
    ‖Z.toEuclideanLin v‖ ≤ ‖Z‖ * ‖v‖ := by
  have hsq : ‖Z.toEuclideanLin v‖ ^ 2 ≤ (‖Z‖ * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin r, ‖(Z.toEuclideanLin v).ofLp i‖ ^ 2
          = ∑ i : Fin r, (∑ j : Fin M, Z i j * v.ofLp j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin r, ((∑ j : Fin M, (Z i j) ^ 2) * ∑ j : Fin M, (v.ofLp j) ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Z i j) (fun j ↦ v.ofLp j)
      _ = (∑ i : Fin r, ∑ j : Fin M, (Z i j) ^ 2) * ∑ j : Fin M, (v.ofLp j) ^ 2 := by
            rw [← Finset.sum_mul]
      _ = (‖Z‖ * ‖v‖) ^ 2 := by
            rw [← frobenius_norm_sq_eq_sum, mul_pow, PiLp.norm_sq_eq_of_L2]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
  exact le_of_sq_le_sq hsq (by positivity)

/-- For any `Z : Matrix (Fin r) (Fin M) ℝ` and `v : EuclideanSpace ℝ (Fin M)`, the squared
Euclidean norm `‖Z.toEuclideanLin v‖ ^ 2` equals `(Zᵀ * Z * vecMulVec v.ofLp v.ofLp).trace`. -/
theorem norm_toEuclideanLin_sq_eq_trace {r M : ℕ} (Z : Matrix (Fin r) (Fin M) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) :
    ‖Z.toEuclideanLin v‖ ^ 2 = (Zᵀ * Z * vecMulVec v.ofLp v.ofLp).trace := by
  rw [PiLp.norm_sq_eq_of_L2, Matrix.trace]
  calc
    ∑ i : Fin r, ‖(Z.toEuclideanLin v).ofLp i‖ ^ 2
        = ∑ i : Fin r, ∑ j : Fin M, ∑ k : Fin M, Z i j * Z i k * (v.ofLp j * v.ofLp k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sq]
          simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ j : Fin M, ∑ i : Fin r, ∑ k : Fin M, Z i j * Z i k * (v.ofLp j * v.ofLp k) :=
          Finset.sum_comm
    _ = ∑ j : Fin M, ∑ k : Fin M, (∑ i : Fin r, Z i j * Z i k) * (v.ofLp k * v.ofLp j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ j : Fin M, diag (Zᵀ * Z * vecMulVec v.ofLp v.ofLp) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [diag_apply, Matrix.mul_apply, transpose_apply, vecMulVec_apply]

/-- Loewner trace lower bound: if `S - c • 1` is positive semidefinite on `Fin M`, then for every
`Z : Matrix (Fin r) (Fin M) ℝ` one has `c * ‖Z‖ ^ 2 ≤ (Zᵀ * Z * S).trace`. -/
theorem mul_frobenius_sq_le_trace_of_posSemidef_sub {r M : ℕ} {S : Matrix (Fin M) (Fin M) ℝ}
    {c : ℝ} (hS : (S - c • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef)
    (Z : Matrix (Fin r) (Fin M) ℝ) :
    c * ‖Z‖ ^ 2 ≤ (Zᵀ * Z * S).trace := by
  have hpsd : (Z * (S - c • (1 : Matrix (Fin M) (Fin M) ℝ)) * Zᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same Z
  have htr : 0 ≤ (Z * (S - c • (1 : Matrix (Fin M) (Fin M) ℝ)) * Zᵀ).trace := hpsd.trace_nonneg
  have hident :
      (Z * (S - c • (1 : Matrix (Fin M) (Fin M) ℝ)) * Zᵀ).trace =
        (Zᵀ * Z * S).trace - c * ‖Z‖ ^ 2 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_mul_comm (Z * S) Zᵀ, ← Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_one, trace_mul_comm Z Zᵀ,
      trace_transpose_mul_self_eq_frobenius_sq, smul_eq_mul]
  linarith

/-- The unit Frobenius sphere `{Z : Matrix (Fin r) (Fin M) ℝ | ‖Z‖ = 1}`. -/
noncomputable def frobeniusSphere (r M : ℕ) : Set (Matrix (Fin r) (Fin M) ℝ) :=
  Metric.sphere 0 1

theorem frobeniusSphere_def (r M : ℕ) :
    frobeniusSphere r M = Metric.sphere (0 : Matrix (Fin r) (Fin M) ℝ) 1 := by
  rfl

@[simp, grind =]
theorem mem_frobeniusSphere_iff {r M : ℕ} {Z : Matrix (Fin r) (Fin M) ℝ} :
    Z ∈ frobeniusSphere r M ↔ ‖Z‖ = 1 := by
  simp [frobeniusSphere]

private lemma inv_norm_smul_mem_frobeniusSphere {r M : ℕ} {Z : Matrix (Fin r) (Fin M) ℝ}
    (hZ : Z ≠ 0) :
    ‖Z‖⁻¹ • Z ∈ frobeniusSphere r M := by
  rw [mem_frobeniusSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hZ)]

end FrobeniusAndColumns

/-! ### 2. Signed Indicator and Signed Margin Sum -/

section SignedMargin

/-- The signed event indicator returning `1` when `P` holds and `-1` otherwise. -/
noncomputable def signedIndicator (P : Prop) : ℝ := by
  classical exact if P then 1 else -1

theorem signedIndicator_def (P : Prop) [Decidable P] :
    signedIndicator P = if P then 1 else -1 := by
  unfold signedIndicator
  congr

theorem signedIndicator_of_true {P : Prop} (h : P) : signedIndicator P = 1 := by
  classical simp [signedIndicator_def, h]

theorem signedIndicator_of_false {P : Prop} (h : ¬ P) : signedIndicator P = -1 := by
  classical simp [signedIndicator_def, h]

@[simp, grind =]
theorem signedIndicator_true : signedIndicator True = 1 :=
  signedIndicator_of_true trivial

@[simp, grind =]
theorem signedIndicator_false : signedIndicator False = -1 :=
  signedIndicator_of_false not_false

@[simp, grind =]
theorem abs_signedIndicator (P : Prop) : |signedIndicator P| = 1 := by
  by_cases h : P
  · simp [signedIndicator_of_true h]
  · simp [signedIndicator_of_false h]

/-- The signed indicator of any proposition is at most `1`. -/
theorem signedIndicator_le_one (P : Prop) : signedIndicator P ≤ 1 := by
  by_cases h : P
  · simp [signedIndicator_of_true h]
  · norm_num [signedIndicator_of_false h]

/-- The signed indicator of any proposition is at least `-1`. -/
theorem neg_one_le_signedIndicator (P : Prop) : -1 ≤ signedIndicator P := by
  by_cases h : P
  · norm_num [signedIndicator_of_true h]
  · simp [signedIndicator_of_false h]

/-- Logical implication preserves order under `signedIndicator`. -/
theorem signedIndicator_mono {P Q : Prop} (h : P → Q) :
    signedIndicator P ≤ signedIndicator Q := by
  by_cases hP : P
  · rw [signedIndicator_of_true hP, signedIndicator_of_true (h hP)]
  · rw [signedIndicator_of_false hP]
    exact neg_one_le_signedIndicator Q

/-- Signed margin sum `∑ t ∈ Finset.Ico τ T, signedIndicator (W t = 0) * ‖Z.toEuclideanLin (ψ t)‖`
measuring clean excitation minus corrupted sensitivity along direction `Z`. -/
noncomputable def signedMarginSum {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T, signedIndicator (W t = 0) * ‖Z.toEuclideanLin (ψ t)‖

theorem signedMarginSum_def {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) :
    signedMarginSum W ψ τ T Z =
      ∑ t ∈ Finset.Ico τ T, signedIndicator (W t = 0) * ‖Z.toEuclideanLin (ψ t)‖ := by
  rfl

@[simp, grind =]
theorem signedMarginSum_zero {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) :
    signedMarginSum W ψ τ T (0 : Matrix (Fin r) (Fin M) ℝ) = 0 := by
  simp [signedMarginSum]

/-- Nonnegative homogeneity of `signedMarginSum` with respect to scalar multiplication on `Z`. -/
theorem signedMarginSum_smul {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (Z : Matrix (Fin r) (Fin M) ℝ) :
    signedMarginSum W ψ τ T (c • Z) = c * signedMarginSum W ψ τ T Z := by
  rw [signedMarginSum_def, signedMarginSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [LinearEquiv.map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hc]
  ring

/-- Clean-minus-corrupted decomposition of `signedMarginSum` into the difference between the sum
over attack-free steps `{t | W t = 0}` and the sum over attacked steps `{t | W t ≠ 0}`. -/
theorem signedMarginSum_eq_clean_sub_corrupted {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) :
    signedMarginSum W ψ τ T Z =
      (∑ t ∈ Finset.Ico τ T,
        ({t | W t = 0}).indicator (fun s ↦ ‖Z.toEuclideanLin (ψ s)‖) t) -
      (∑ t ∈ Finset.Ico τ T,
        ({t | W t ≠ 0}).indicator (fun s ↦ ‖Z.toEuclideanLin (ψ s)‖) t) := by
  rw [signedMarginSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hW : W t = 0
  · simp [hW]
  · simp [hW]

/-- Lipschitz continuity of `signedMarginSum` in `Z` with respect to the Frobenius norm. -/
theorem abs_signedMarginSum_sub_le {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z Z' : Matrix (Fin r) (Fin M) ℝ) :
    |signedMarginSum W ψ τ T Z - signedMarginSum W ψ τ T Z'| ≤
      ‖Z - Z'‖ * ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ := by
  rw [signedMarginSum_def, signedMarginSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    |∑ t ∈ Finset.Ico τ T,
        (signedIndicator (W t = 0) * ‖Z.toEuclideanLin (ψ t)‖ -
          signedIndicator (W t = 0) * ‖Z'.toEuclideanLin (ψ t)‖)|
        ≤ ∑ t ∈ Finset.Ico τ T,
            |signedIndicator (W t = 0) *
              (‖Z.toEuclideanLin (ψ t)‖ - ‖Z'.toEuclideanLin (ψ t)‖)| := by
          simp_rw [← mul_sub]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ Finset.Ico τ T, |‖Z.toEuclideanLin (ψ t)‖ - ‖Z'.toEuclideanLin (ψ t)‖| := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [abs_mul, abs_signedIndicator, one_mul]
    _ ≤ ∑ t ∈ Finset.Ico τ T, ‖(Z - Z').toEuclideanLin (ψ t)‖ := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          simpa only [map_sub, LinearMap.sub_apply] using
            abs_norm_sub_norm_le (Z.toEuclideanLin (ψ t)) (Z'.toEuclideanLin (ψ t))
    _ ≤ ∑ t ∈ Finset.Ico τ T, ‖Z - Z'‖ * ‖ψ t‖ := by
          refine Finset.sum_le_sum fun t _ ↦ norm_toEuclideanLin_le_frobenius (Z - Z') (ψ t)

/-- Lower bound on the perturbation difference `∑ (‖Δ ψ_t + W_t‖ - ‖W_t‖)` by `signedMarginSum`. -/
theorem signedMarginSum_le_sum_norm_add_sub {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Δ : Matrix (Fin r) (Fin M) ℝ) :
    signedMarginSum W ψ τ T Δ ≤
      ∑ t ∈ Finset.Ico τ T, (‖Δ.toEuclideanLin (ψ t) + W t‖ - ‖W t‖) := by
  rw [signedMarginSum_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hW : W t = 0
  · simp [hW]
  · rw [signedIndicator_of_false hW, neg_one_mul, neg_le_sub_iff_le_add]
    simpa only [add_sub_cancel_left] using
      norm_sub_le (Δ.toEuclideanLin (ψ t) + W t) (Δ.toEuclideanLin (ψ t))

/-- Along `M` attack-free steps exciting the standard Euclidean basis vectors of
`EuclideanSpace ℝ (Fin M)`, every `Z` on `frobeniusSphere r M` achieves `signedMarginSum ≥ 1`. -/
theorem one_le_signedMarginSum_of_single_clean {r M : ℕ}
    {W : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    (hW : ∀ j : Fin M, W j.1 = 0)
    (hψ : ∀ j : Fin M, ψ j.1 = PiLp.single 2 j (1 : ℝ)) :
    ∀ Z ∈ frobeniusSphere r M, 1 ≤ signedMarginSum W ψ 0 M Z := by
  intro Z hZ
  have hsum :
      signedMarginSum W ψ 0 M Z = ∑ j : Fin M, ‖colEuclidean Z j‖ := by
    rw [signedMarginSum_def]
    refine Finset.sum_bij (fun t ht ↦ ⟨t, (Finset.mem_Ico.mp ht).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun t₁ _ t₂ _ h ↦ congrArg Fin.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.2⟩, Fin.ext rfl⟩) ?_
    intro t ht
    set j : Fin M := ⟨t, (Finset.mem_Ico.mp ht).2⟩
    have hcol : Z.toEuclideanLin (PiLp.single 2 j (1 : ℝ)) = colEuclidean Z j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [signedIndicator_of_true (hW j), one_mul, hψ j, hcol]
  rw [hsum, ← mem_frobeniusSphere_iff.mp hZ]
  exact frobenius_le_sum_norm_colEuclidean Z

end SignedMargin

/-! ### 3. The ℓ₂-Norm Estimator: Existence, Exact Recovery, and Perturbation Bounds -/

section Estimator

/-- Objective functional `∑ t ∈ Finset.Ico τ T, ‖y t - G.toEuclideanLin (ψ t)‖` of the unsquared
Euclidean residual estimator over time steps `τ ≤ t < T`. -/
noncomputable def l2EstimatorObj {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T, ‖y t - G.toEuclideanLin (ψ t)‖

theorem l2EstimatorObj_def {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) :
    l2EstimatorObj y ψ τ T G = ∑ t ∈ Finset.Ico τ T, ‖y t - G.toEuclideanLin (ψ t)‖ := by
  rfl

/-- Global optimality predicate characterizing `G_hat` as a minimizer of `l2EstimatorObj y ψ τ T`
over all `r × M` real matrices. -/
def IsL2Estimator {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G_hat : Matrix (Fin r) (Fin M) ℝ) : Prop :=
  ∀ G : Matrix (Fin r) (Fin M) ℝ, l2EstimatorObj y ψ τ T G_hat ≤ l2EstimatorObj y ψ τ T G

theorem isL2Estimator_def {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G_hat : Matrix (Fin r) (Fin M) ℝ) :
    IsL2Estimator y ψ τ T G_hat =
      ∀ G : Matrix (Fin r) (Fin M) ℝ, l2EstimatorObj y ψ τ T G_hat ≤ l2EstimatorObj y ψ τ T G := by
  rfl

@[simp, grind =]
theorem isL2Estimator_iff {r M : ℕ} {y : ℕ → EuclideanSpace ℝ (Fin r)}
    {ψ : ℕ → EuclideanSpace ℝ (Fin M)} {τ T : ℕ} {G_hat : Matrix (Fin r) (Fin M) ℝ} :
    IsL2Estimator y ψ τ T G_hat ↔
      ∀ G : Matrix (Fin r) (Fin M) ℝ, l2EstimatorObj y ψ τ T G_hat ≤ l2EstimatorObj y ψ τ T G := by
  rfl

/-- Unconditional existence of a global minimizer `G_hat` for `l2EstimatorObj y ψ τ T` for every
observation trajectory `y`, feature trajectory `ψ`, and horizon `τ, T`. -/
theorem exists_isL2Estimator {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) :
    ∃ G_hat : Matrix (Fin r) (Fin M) ℝ, IsL2Estimator y ψ τ T G_hat := by
  let ι := ↥(Finset.Ico τ T)
  let V := PiLp 1 (fun _ : ι ↦ EuclideanSpace ℝ (Fin r))
  have hfin : FiniteDimensional ℝ V :=
    Module.Finite.equiv (WithLp.linearEquiv 1 ℝ (ι → EuclideanSpace ℝ (Fin r))).symm
  have hproper : ProperSpace V := FiniteDimensional.proper ℝ V
  let Φ : Matrix (Fin r) (Fin M) ℝ →ₗ[ℝ] V :=
    (WithLp.linearEquiv 1 ℝ (ι → EuclideanSpace ℝ (Fin r))).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun t : ι ↦ (LinearMap.applyₗ (ψ t.1)) ∘ₗ toEuclideanLin.toLinearMap)
  let y₀ : V := WithLp.toLp 1 (fun t : ι ↦ y t.1)
  have hdist : ∀ G : Matrix (Fin r) (Fin M) ℝ, dist y₀ (Φ G) = l2EstimatorObj y ψ τ T G := by
    intro G
    rw [dist_eq_norm, PiLp.norm_eq_of_L1, l2EstimatorObj_def,
      ← Finset.sum_coe_sort (Finset.Ico τ T)]
    rfl
  have hclosed : IsClosed (Φ.range : Set V) := Φ.range.isClosed_of_finiteDimensional
  have hne : (Φ.range : Set V).Nonempty := ⟨0, Φ.range.zero_mem⟩
  obtain ⟨z, hz, hz_min⟩ := hclosed.exists_infDist_eq_dist hne y₀
  obtain ⟨G_hat, rfl⟩ := hz
  refine ⟨G_hat, fun G ↦ ?_⟩
  rw [← hdist G_hat, ← hdist G, ← hz_min]
  exact Metric.infDist_le_dist_of_mem ⟨G, rfl⟩

/-- When past-state and basis-approximation residuals vanish (`y t = G_star ψ_t + W_t`), strict
positivity of `signedMarginSum W ψ τ T Z` for every `Z` on the unit Frobenius sphere guarantees that
`G_star` is the unique global minimizer of `l2EstimatorObj y ψ τ T`. -/
theorem isL2Estimator_unique_of_signedMarginSum_pos {r M : ℕ}
    {y W : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star : Matrix (Fin r) (Fin M) ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, 0 < signedMarginSum W ψ τ T Z) :
    ∀ G_hat : Matrix (Fin r) (Fin M) ℝ, IsL2Estimator y ψ τ T G_hat ↔ G_hat = G_star := by
  have hstrict :
      ∀ G : Matrix (Fin r) (Fin M) ℝ,
        G ≠ G_star → l2EstimatorObj y ψ τ T G_star < l2EstimatorObj y ψ τ T G := by
    intro G hne
    set Δ : Matrix (Fin r) (Fin M) ℝ := G_star - G
    have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hΔpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
    have hZmem : ‖Δ‖⁻¹ • Δ ∈ frobeniusSphere r M := inv_norm_smul_mem_frobeniusSphere hΔ0
    have hΔ_eq : Δ = ‖Δ‖ • (‖Δ‖⁻¹ • Δ) := by
      rw [smul_smul, mul_inv_cancel₀ hΔpos.ne', one_smul]
    have hpos : 0 < signedMarginSum W ψ τ T Δ := by
      rw [hΔ_eq, signedMarginSum_smul W ψ τ T hΔpos.le]
      exact mul_pos hΔpos (hmargin _ hZmem)
    have hobj :
        l2EstimatorObj y ψ τ T G - l2EstimatorObj y ψ τ T G_star =
          ∑ t ∈ Finset.Ico τ T, (‖Δ.toEuclideanLin (ψ t) + W t‖ - ‖W t‖) := by
      rw [l2EstimatorObj_def, l2EstimatorObj_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hyt := hy t ht
      have h1 : y t - G.toEuclideanLin (ψ t) = Δ.toEuclideanLin (ψ t) + W t := by
        rw [hyt, map_sub, LinearMap.sub_apply]
        abel
      have h2 : y t - G_star.toEuclideanLin (ψ t) = W t := by
        rw [hyt, add_sub_cancel_left]
      rw [h1, h2]
    linarith [signedMarginSum_le_sum_norm_add_sub W ψ τ T Δ]
  have hstar : IsL2Estimator y ψ τ T G_star := by
    intro G
    by_cases hG : G = G_star
    · rw [hG]
    · exact (hstrict G hG).le
  intro G_hat
  refine ⟨fun hG ↦ ?_, fun hEq ↦ hEq ▸ hstar⟩
  by_contra hne
  exact (hstrict G_hat hne).not_ge (hG G_star)

/-- Clean-minus-corrupted difference-of-sums formulation of exact recovery and uniqueness for
`IsL2Estimator` when past-state and approximation residuals vanish. -/
theorem isL2Estimator_unique_of_clean_gt_corrupted {r M : ℕ}
    {y W : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star : Matrix (Fin r) (Fin M) ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t)
    (hmargin : ∀ Z ∈ frobeniusSphere r M,
      0 < (∑ t ∈ Finset.Ico τ T,
            ({t | W t = 0}).indicator (fun s ↦ ‖Z.toEuclideanLin (ψ s)‖) t) -
          (∑ t ∈ Finset.Ico τ T,
            ({t | W t ≠ 0}).indicator (fun s ↦ ‖Z.toEuclideanLin (ψ s)‖) t)) :
    ∀ G_hat : Matrix (Fin r) (Fin M) ℝ, IsL2Estimator y ψ τ T G_hat ↔ G_hat = G_star := by
  refine isL2Estimator_unique_of_signedMarginSum_pos hy fun Z hZ ↦ ?_
  rw [signedMarginSum_eq_clean_sub_corrupted]
  exact hmargin Z hZ

/-- Deterministic perturbation inequality for any minimizer `G_hat` of `l2EstimatorObj` under the
observation model `y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t`. -/
theorem sum_norm_add_sub_le_two_mul_residuals {r M : ℕ}
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T,
      y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : IsL2Estimator y ψ τ T G_hat) :
    ∑ t ∈ Finset.Ico τ T, (‖(G_star - G_hat).toEuclideanLin (ψ t) + W t‖ - ‖W t‖) ≤
      2 * ∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖) := by
  have hlower :
      ∑ t ∈ Finset.Ico τ T,
          (‖(G_star - G_hat).toEuclideanLin (ψ t) + W t‖ - ‖xRes t + eps t‖) ≤
        l2EstimatorObj y ψ τ T G_hat := by
    rw [l2EstimatorObj_def]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hyt :
        y t - G_hat.toEuclideanLin (ψ t) =
          ((G_star - G_hat).toEuclideanLin (ψ t) + W t) + (xRes t + eps t) := by
      rw [hy t ht, map_sub, LinearMap.sub_apply]
      abel
    rw [hyt, sub_le_iff_le_add]
    simpa only [add_sub_cancel_right] using
      norm_sub_le (((G_star - G_hat).toEuclideanLin (ψ t) + W t) + (xRes t + eps t))
        (xRes t + eps t)
  have hupper :
      l2EstimatorObj y ψ τ T G_star ≤
        ∑ t ∈ Finset.Ico τ T, (‖W t‖ + ‖xRes t + eps t‖) := by
    rw [l2EstimatorObj_def]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hyt : y t - G_star.toEuclideanLin (ψ t) = W t + (xRes t + eps t) := by
      rw [hy t ht]
      abel
    rw [hyt]
    exact norm_add_le (W t) (xRes t + eps t)
  have hopt : l2EstimatorObj y ψ τ T G_hat ≤ l2EstimatorObj y ψ τ T G_star := hG G_star
  have hcomb :
      ∑ t ∈ Finset.Ico τ T, (‖(G_star - G_hat).toEuclideanLin (ψ t) + W t‖ - ‖W t‖) ≤
        2 * ∑ t ∈ Finset.Ico τ T, ‖xRes t + eps t‖ := by
    rw [Finset.sum_sub_distrib] at hlower ⊢
    rw [Finset.sum_add_distrib] at hupper
    linarith
  refine hcomb.trans ?_
  gcongr with t _
  exact norm_add_le (xRes t) (eps t)

/-- Deterministic Frobenius estimation error bound: if `signedMarginSum W ψ τ T Z ≥ γ > 0` holds
uniformly over `Z ∈ frobeniusSphere r M`, then every minimizer `G_hat` of `l2EstimatorObj` satisfies
`‖G_star - G_hat‖ ≤ 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ`. -/
theorem frobenius_sub_le_of_isL2Estimator_of_signedMarginSum_ge {r M : ℕ}
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T,
      y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : IsL2Estimator y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ signedMarginSum W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ := by
  set Δ : Matrix (Fin r) (Fin M) ℝ := G_star - G_hat
  by_cases hΔ0 : Δ = 0
  · have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [hΔ0, norm_zero]
    positivity
  · have hΔpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
    have hZmem : ‖Δ‖⁻¹ • Δ ∈ frobeniusSphere r M := inv_norm_smul_mem_frobeniusSphere hΔ0
    have hΔ_eq : Δ = ‖Δ‖ • (‖Δ‖⁻¹ • Δ) := by
      rw [smul_smul, mul_inv_cancel₀ hΔpos.ne', one_smul]
    have hmul : ‖Δ‖ * γ ≤ signedMarginSum W ψ τ T Δ := by
      calc
        ‖Δ‖ * γ ≤ ‖Δ‖ * signedMarginSum W ψ τ T (‖Δ‖⁻¹ • Δ) :=
          mul_le_mul_of_nonneg_left (hmargin _ hZmem) hΔpos.le
        _ = signedMarginSum W ψ τ T Δ := by
          rw [← signedMarginSum_smul W ψ τ T hΔpos.le, ← hΔ_eq]
    have hpert := sum_norm_add_sub_le_two_mul_residuals hy hG
    have hstep := (hmul.trans (signedMarginSum_le_sum_norm_add_sub W ψ τ T Δ)).trans hpert
    exact (le_div_iff₀ hγ).mpr hstep

end Estimator

/-! ### 4. Covering Number of the Frobenius Sphere and Uniform Net Discretization -/

section Covering

/-- Every unit Frobenius sphere `frobeniusSphere r M` admits a finite internal `ε`-net `N` of
cardinality at most `(1 + 2 / ε) ^ (r * M)` in both the Frobenius norm and the induced Euclidean
operator norm. -/
theorem exists_finset_isCover_frobeniusSphere (r M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Matrix (Fin r) (Fin M) ℝ),
      (N : Set (Matrix (Fin r) (Fin M) ℝ)) ⊆ frobeniusSphere r M ∧
      (∀ Z ∈ frobeniusSphere r M, ∃ Z' ∈ N,
        ‖Z - Z'‖ ≤ ε ∧ ∀ v : EuclideanSpace ℝ (Fin M), ‖(Z - Z').toEuclideanLin v‖ ≤ ε * ‖v‖) ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ (r * M) := by
  let η : NNReal := ⟨ε, hε.le⟩
  have hη : η ≠ 0 := Subtype.coe_ne_coe.mp hε.ne'
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := Matrix (Fin r) (Fin M) ℝ) hη
  have hdim : Module.finrank ℝ (Matrix (Fin r) (Fin M) ℝ) = r * M := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  refine ⟨N, hN_sub, ?_, ?_⟩
  · intro Z hZ
    have hmem := Metric.isCover_iff_subset_iUnion_closedBall.mp hN_cov hZ
    simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall, dist_eq_norm] at hmem
    obtain ⟨Z', hZ'N, hZZ'⟩ := hmem
    refine ⟨Z', hZ'N, hZZ', fun v ↦ ?_⟩
    exact (norm_toEuclideanLin_le_frobenius (Z - Z') v).trans
      (mul_le_mul_of_nonneg_right hZZ' (norm_nonneg v))
  · rw [← hdim]
    exact hN_card

/-- Net discretization for `signedMarginSum`: if `N` is an `ε`-cover of `frobeniusSphere r M` in
Frobenius norm, every point of `N` achieves signed margin at least `α`, and the total feature norm
is at most `B`, then every `Z ∈ frobeniusSphere r M` achieves signed margin at least `α - ε * B`. -/
theorem forall_frobeniusSphere_signedMarginSum_ge_of_isCover {r M : ℕ}
    {W : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {N : Finset (Matrix (Fin r) (Fin M) ℝ)} {ε α B : ℝ}
    (hcov : ∀ Z ∈ frobeniusSphere r M, ∃ Z' ∈ N, ‖Z - Z'‖ ≤ ε)
    (hnet : ∀ Z' ∈ N, α ≤ signedMarginSum W ψ τ T Z')
    (hψ : ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ ≤ B) :
    ∀ Z ∈ frobeniusSphere r M, α - ε * B ≤ signedMarginSum W ψ τ T Z := by
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB_nn : 0 ≤ B := hsum_nn.trans hψ
  intro Z hZ
  obtain ⟨Z', hZ'N, hZZ'⟩ := hcov Z hZ
  have hdiff :
      signedMarginSum W ψ τ T Z' - signedMarginSum W ψ τ T Z ≤ ε * B := by
    calc
      signedMarginSum W ψ τ T Z' - signedMarginSum W ψ τ T Z
          ≤ |signedMarginSum W ψ τ T Z' - signedMarginSum W ψ τ T Z| := le_abs_self _
      _ ≤ ‖Z' - Z‖ * ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ := abs_signedMarginSum_sub_le W ψ τ T Z' Z
      _ = ‖Z - Z'‖ * ∑ t ∈ Finset.Ico τ T, ‖ψ t‖ := by rw [norm_sub_rev]
      _ ≤ ‖Z - Z'‖ * B := mul_le_mul_of_nonneg_left hψ (norm_nonneg _)
      _ ≤ ε * B := mul_le_mul_of_nonneg_right hZZ' hB_nn
  linarith [hnet Z' hZ'N]

end Covering

/-! ### 5. ℓ₁, ℓ₂, and ℓ_∞ Norm Comparison and √r Dimension Penalty -/

section NormComparison

/-- On `EuclideanSpace ℝ (Fin r)`, the `ℓ₁` coordinate sum is bounded above by `√r` times the
Euclidean `ℓ₂` norm. -/
theorem sum_abs_le_sqrt_mul_norm {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) :
    ∑ i : Fin r, |v.ofLp i| ≤ Real.sqrt r * ‖v‖ := by
  have hcs :
      (∑ i : Fin r, (1 : ℝ) * |v.ofLp i|) ^ 2 ≤
        (∑ _i : Fin r, (1 : ℝ) ^ 2) * ∑ i : Fin r, |v.ofLp i| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ |v.ofLp i|)
  have hnorm : ∑ i : Fin r, |v.ofLp i| ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hnorm] at hcs
  have hrhs : (Real.sqrt r * ‖v‖) ^ 2 = (r : ℝ) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  rw [← hrhs] at hcs
  exact le_of_sq_le_sq hcs (by positivity)

/-- For `1 ≤ r`, the Euclidean `ℓ₂` norm divided by `√r` is bounded above by the `ℓ_∞` coordinate
maximum on `EuclideanSpace ℝ (Fin r)`. -/
theorem div_sqrt_le_sup_abs {r : ℕ} (hr : 1 ≤ r) (v : EuclideanSpace ℝ (Fin r)) :
    ‖v‖ / Real.sqrt r ≤ Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|) := by
  set M_sup : ℝ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|)
  have hM_nn : 0 ≤ M_sup :=
    (abs_nonneg (v.ofLp ⟨0, hr⟩)).trans
      (Finset.le_sup' (fun i : Fin r ↦ |v.ofLp i|) (Finset.mem_univ ⟨0, hr⟩))
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  rw [div_le_iff₀ hsqrt_pos]
  have hsq : ‖v‖ ^ 2 ≤ (M_sup * Real.sqrt r) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    calc
      ∑ i : Fin r, ‖v.ofLp i‖ ^ 2
          = ∑ i : Fin r, |v.ofLp i| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin r, M_sup ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact sq_le_sq'
              ((neg_le_neg (Finset.le_sup' (fun j : Fin r ↦ |v.ofLp j|) hi)).trans
                (neg_le_self (abs_nonneg _)))
              (Finset.le_sup' (fun j : Fin r ↦ |v.ofLp j|) hi)
      _ = M_sup ^ 2 * r := by
            simp [mul_comm]
  exact le_of_sq_le_sq hsq (by positivity)

/-- The all-ones vector in `EuclideanSpace ℝ (Fin r)`, attaining the `√r` comparison constants
between `ℓ₁`, `ℓ₂`, and `ℓ_∞` norms. -/
def onesEuclidean (r : ℕ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

theorem onesEuclidean_def (r : ℕ) :
    onesEuclidean r = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem onesEuclidean_ofLp (r : ℕ) (i : Fin r) : (onesEuclidean r).ofLp i = 1 := by
  rfl

@[simp, grind =]
theorem norm_onesEuclidean (r : ℕ) : ‖onesEuclidean r‖ = Real.sqrt r := by
  rw [PiLp.norm_eq_of_L2]
  simp

/-- Sharpness of `sum_abs_le_sqrt_mul_norm`: the all-ones vector achieves exact equality
`∑ i, |(onesEuclidean r).ofLp i| = √r * ‖onesEuclidean r‖`. -/
theorem sum_abs_onesEuclidean_eq_sqrt_mul_norm (r : ℕ) :
    ∑ i : Fin r, |(onesEuclidean r).ofLp i| = Real.sqrt r * ‖onesEuclidean r‖ := by
  rw [norm_onesEuclidean, Real.mul_self_sqrt (Nat.cast_nonneg r)]
  simp

/-- Sharpness of `div_sqrt_le_sup_abs`: for `1 ≤ r`, the all-ones vector achieves exact equality
`‖onesEuclidean r‖ / √r = sup_i |(onesEuclidean r).ofLp i|`. -/
theorem div_sqrt_onesEuclidean_eq_sup_abs {r : ℕ} (hr : 1 ≤ r) :
    ‖onesEuclidean r‖ / Real.sqrt r =
      Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ |(onesEuclidean r).ofLp i|) := by
  have hsqrt_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)).ne'
  rw [norm_onesEuclidean, div_self hsqrt_ne]
  simp only [onesEuclidean_ofLp, abs_one]
  exact (le_antisymm
    (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : Fin r ↦ (1 : ℝ)) (Finset.mem_univ ⟨0, hr⟩))).symm

end NormComparison

end Papers.arxiv_2505_11688
