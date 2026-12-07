module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_19231.InverseWishartMoments
public import Papers.arxiv_2504_19231.InverseWishartSecondMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Ridge Resolvent Trace Bounds and Asymptotics (Lemma 5)

Formalizes Lemma 5 (Equations (5)–(12), `sn-article.tex` lines 174–243) of Alexander Dubbs,
*Test Set Sizing for the Ridge Regression* (`arXiv:2504.19231v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19231».trace_cov_mul_ridgeResolventSq_bounds`,
  `Papers.«arxiv-2504.19231».trace_sq_cov_mul_ridgeResolventSq_bounds`,
  `Papers.«arxiv-2504.19231».sq_trace_cov_mul_ridgeResolventSq_bounds`,
  `Papers.«arxiv-2504.19231».trace_cov_mul_inv_sub_ridge_bounds`,
  `Papers.«arxiv-2504.19231».trace_sq_cov_mul_inv_sub_ridge_bounds`,
  `Papers.«arxiv-2504.19231».sq_trace_cov_mul_inv_sub_ridge_bounds`,
  `Papers.«arxiv-2504.19231».trace_cov_mul_ridge_mul_cov_mul_gram_ridge_bounds`,
  `Papers.«arxiv-2504.19231».trace_cov_mul_ridge_mul_trace_cov_mul_gram_ridge_bounds`:
  deterministic spectral and trace bounds for `G = (W + α • 1)⁻¹` when `W.PosDef`, `S.PosDef`,
  and `0 < α`.
* `Papers.«arxiv-2504.19231».lemma5_eq5_isBigO` through
  `Papers.«arxiv-2504.19231».lemma5_eq12_isBigO`: Lemma 5 Equations (5)–(12).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_19231

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability Unitary
open scoped Asymptotics ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Spectral representations and PosSemidef bounds for ridge resolvents -/

private lemma posSemidef_conjStarAlgAut_diagonal {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℝ)) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (diagonal d)).PosSemidef := by
  rw [conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_diagonal_iff.2 hd).mul_mul_conjTranspose_same
    (U : Matrix (Fin n) (Fin n) ℝ)

private lemma trace_conjStarAlgAut_diagonal {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℝ)) (d : Fin n → ℝ) :
    (conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (diagonal d)).trace = ∑ i : Fin n, d i := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, star_mul_self_of_mem U.2, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i : ι, x i ^ 2 ≤ (∑ i : ι, x i) ^ 2 := by
  have hle (i : ι) : x i ≤ ∑ j : ι, x j :=
    Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
  calc ∑ i : ι, x i ^ 2
      = ∑ i : ι, x i * x i := by simp only [sq]
    _ ≤ ∑ i : ι, x i * ∑ j : ι, x j :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hx i)
    _ = (∑ i : ι, x i) ^ 2 := by rw [← Finset.sum_mul, ← sq]

private lemma spectral_eq_of_posDef {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    W = conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hW.isHermitian.eigenvectorUnitary
      (diagonal hW.isHermitian.eigenvalues) := by
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
    hW.isHermitian.spectral_theorem

private lemma spectral_inv_eq_of_posDef {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    W⁻¹ = conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ (hW.isHermitian.eigenvalues j)⁻¹) := by
  have h0 : W⁻¹ = (W - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by simp
  rw [h0, hW.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
    (zero_notMem_spectrum_of_posDef hW)]
  simp only [RCLike.ofReal_real_eq_id, id_eq, sub_zero]

private lemma trace_inv_eq_sum_eigenvalues_inv {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) :
    W⁻¹.trace = ∑ j : Fin n, (hW.isHermitian.eigenvalues j)⁻¹ := by
  rw [spectral_inv_eq_of_posDef hW, trace_conjStarAlgAut_diagonal]

private lemma spectral_inv_add_smul_one_eq_of_posDef {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hW.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (hW.isHermitian.eigenvalues j + α)⁻¹) := by
  have hrw : W + α • (1 : Matrix (Fin n) (Fin n) ℝ) =
      W - (-α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [neg_smul, sub_neg_eq_add]
  rw [hrw, hW.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
    (neg_notMem_spectrum_of_posSemidef hW.posSemidef hα)]
  simp only [RCLike.ofReal_real_eq_id, id_eq, sub_neg_eq_add]

private lemma spectral_ridgeResolventSq_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 =
      conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hW.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2) := by
  rw [sq, spectral_inv_add_smul_one_eq_of_posDef hW hα, ← map_mul, diagonal_mul_diagonal]
  simp only [sq]

private lemma spectral_mul_ridgeResolventSq_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 =
      conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hW.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦
          hW.isHermitian.eigenvalues j * ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2) := by
  refine (congrArg₂ (· * ·) (spectral_eq_of_posDef hW)
    (spectral_ridgeResolventSq_eq hW hα)).trans ?_
  rw [← map_mul, diagonal_mul_diagonal]

private lemma spectral_inv_sub_mul_ridgeResolventSq_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    W⁻¹ - W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 =
      conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hW.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (hW.isHermitian.eigenvalues j)⁻¹ -
          hW.isHermitian.eigenvalues j * ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2) := by
  refine (congrArg₂ (· - ·) (spectral_inv_eq_of_posDef hW)
    (spectral_mul_ridgeResolventSq_eq hW hα)).trans ?_
  rw [← map_sub, diagonal_sub]

private lemma posSemidef_and_trace_ridgeResolventSq_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    ((W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).PosSemidef ∧
      ((W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤ (W⁻¹.trace) ^ 2 := by
  rw [spectral_ridgeResolventSq_eq hW hα]
  refine ⟨posSemidef_conjStarAlgAut_diagonal _ fun j ↦ sq_nonneg _, ?_⟩
  rw [trace_conjStarAlgAut_diagonal, trace_inv_eq_sum_eigenvalues_inv hW]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
    (sum_sq_le_sq_sum_of_nonneg fun j ↦ inv_nonneg.2 (hW.eigenvalues_pos j).le)
  have hpos := hW.eigenvalues_pos j
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos (by linarith)) 2

private lemma eigenvalue_ridge_sub_bounds {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    0 ≤ lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2 ∧
      lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2 ≤ 2 * α * (lam⁻¹) ^ 2 := by
  have hsum : 0 < lam + α := by linarith
  have h1 : lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2 =
      α * (2 * lam + α) / (lam * (lam + α) ^ 2) := by
    field_simp [hlam.ne', hsum.ne']; ring
  have h2 : 2 * α * (lam⁻¹) ^ 2 - (lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2) =
      α ^ 2 * (3 * lam + 2 * α) / (lam ^ 2 * (lam + α) ^ 2) := by
    field_simp [hlam.ne', hsum.ne']; ring
  refine ⟨by rw [h1]; positivity, sub_nonneg.1 (by rw [h2]; positivity)⟩

private lemma posSemidef_and_trace_mul_ridgeResolventSq_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    (W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).PosSemidef ∧
      (W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤ W⁻¹.trace := by
  rw [spectral_mul_ridgeResolventSq_eq hW hα]
  refine ⟨posSemidef_conjStarAlgAut_diagonal _ fun j ↦
    mul_nonneg (hW.eigenvalues_pos j).le (sq_nonneg _), ?_⟩
  rw [trace_conjStarAlgAut_diagonal, trace_inv_eq_sum_eigenvalues_inv hW]
  exact Finset.sum_le_sum fun j _ ↦
    sub_nonneg.1 (eigenvalue_ridge_sub_bounds (hW.eigenvalues_pos j) hα).1

private lemma posSemidef_and_trace_inv_sub_mul_ridgeResolventSq_le {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    (W⁻¹ - W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).PosSemidef ∧
      (W⁻¹ - W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤
        2 * α * (W⁻¹.trace) ^ 2 := by
  rw [spectral_inv_sub_mul_ridgeResolventSq_eq hW hα]
  refine ⟨posSemidef_conjStarAlgAut_diagonal _ fun j ↦
    (eigenvalue_ridge_sub_bounds (hW.eigenvalues_pos j) hα).1, ?_⟩
  rw [trace_conjStarAlgAut_diagonal, trace_inv_eq_sum_eigenvalues_inv hW]
  calc ∑ j : Fin n, ((hW.isHermitian.eigenvalues j)⁻¹ -
          hW.isHermitian.eigenvalues j * ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2)
      ≤ ∑ j : Fin n, 2 * α * ((hW.isHermitian.eigenvalues j)⁻¹) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ (eigenvalue_ridge_sub_bounds (hW.eigenvalues_pos j) hα).2
    _ = 2 * α * ∑ j : Fin n, ((hW.isHermitian.eigenvalues j)⁻¹) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * α * (∑ j : Fin n, (hW.isHermitian.eigenvalues j)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_sq_le_sq_sum_of_nonneg fun j ↦ inv_nonneg.2 (hW.eigenvalues_pos j).le)
          (by positivity)

/-! ### 2. Four-factor PosSemidef trace inequality and the 8 deterministic bounds of Lemma 5 -/

private lemma posSemidef_mul_mul_self {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) : (S * T * S).PosSemidef := by
  have h := hT.mul_mul_conjTranspose_same S
  rwa [hS.isHermitian.eq] at h

private lemma trace_posSemidef_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace := by
  simpa only [Matrix.one_mul] using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one hA

private lemma trace_mul_mul_mul_bounds_of_posSemidef {n : ℕ}
    {S T₁ T₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT₁ : T₁.PosSemidef) (hT₂ : T₂.PosSemidef) :
    0 ≤ (S * T₁ * S * T₂).trace ∧
      (S * T₁ * S * T₂).trace ≤ S.trace ^ 2 * T₁.trace * T₂.trace := by
  have hSTS : (S * T₁ * S).PosSemidef := posSemidef_mul_mul_self hS hT₁
  have hSS : (S * S).PosSemidef := by
    simpa only [Matrix.mul_one] using posSemidef_mul_mul_self hS Matrix.PosSemidef.one
  refine ⟨trace_mul_nonneg_of_posSemidef hSTS hT₂, ?_⟩
  have h1 : (S * T₁ * S * T₂).trace ≤ (S * T₁ * S).trace * T₂.trace :=
    trace_mul_le_of_posSemidef hSTS hT₂
  have h2 : (S * T₁ * S).trace ≤ S.trace ^ 2 * T₁.trace := by
    rw [Matrix.trace_mul_comm (S * T₁) S, ← Matrix.mul_assoc S S T₁]
    calc ((S * S) * T₁).trace
        ≤ (S * S).trace * T₁.trace := trace_mul_le_of_posSemidef hSS hT₁
      _ ≤ S.trace ^ 2 * T₁.trace := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (trace_mul_le_of_posSemidef hS hS)
            (trace_posSemidef_nonneg hT₁)
  calc (S * T₁ * S * T₂).trace
      ≤ (S * T₁ * S).trace * T₂.trace := h1
    _ ≤ (S.trace ^ 2 * T₁.trace) * T₂.trace :=
        mul_le_mul_of_nonneg_right h2 (trace_posSemidef_nonneg hT₂)

/-- Deterministic pointwise bound for Lemma 5 Eq. (5) (`sn-article.tex` lines 193–197):
`0 ≤ tr(S (W + α I)⁻²) ≤ tr(S) tr(W⁻¹)²`. -/
theorem trace_cov_mul_ridgeResolventSq_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∧
      (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤
        S.trace * (W⁻¹.trace) ^ 2 := by
  have ⟨hG2_psd, hG2_tr⟩ := posSemidef_and_trace_ridgeResolventSq_le hW hα
  refine ⟨trace_mul_nonneg_of_posSemidef hS.posSemidef hG2_psd, ?_⟩
  exact (trace_mul_le_of_posSemidef hS.posSemidef hG2_psd).trans
    (mul_le_mul_of_nonneg_left hG2_tr (trace_posSemidef_nonneg hS.posSemidef))

/-- Deterministic pointwise bound for Lemma 5 Eq. (6) (`sn-article.tex` lines 199–203):
`0 ≤ tr((S (W + α I)⁻²)²) ≤ tr(S)² tr(W⁻¹)⁴`. -/
theorem trace_sq_cov_mul_ridgeResolventSq_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ ((S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace ∧
      ((S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace ≤
        S.trace ^ 2 * (W⁻¹.trace) ^ 4 := by
  set G2 : Matrix (Fin n) (Fin n) ℝ := (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2
  have ⟨hG2_psd, hG2_tr⟩ := posSemidef_and_trace_ridgeResolventSq_le hW hα
  have hG2_nn : 0 ≤ G2.trace := trace_posSemidef_nonneg hG2_psd
  have hW_nn : 0 ≤ (W⁻¹.trace) ^ 2 := sq_nonneg _
  have hrw : (S * G2) ^ 2 = S * G2 * S * G2 := by rw [sq]; simp only [Matrix.mul_assoc]
  rw [hrw]
  have ⟨hnn, hle⟩ := trace_mul_mul_mul_bounds_of_posSemidef hS.posSemidef hG2_psd hG2_psd
  refine ⟨hnn, hle.trans ?_⟩
  calc S.trace ^ 2 * G2.trace * G2.trace
      ≤ S.trace ^ 2 * (W⁻¹.trace) ^ 2 * (W⁻¹.trace) ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hG2_tr (sq_nonneg _)) hG2_tr hG2_nn
          (mul_nonneg (sq_nonneg _) hW_nn)
    _ = S.trace ^ 2 * (W⁻¹.trace) ^ 4 := by ring

/-- Deterministic pointwise bound for Lemma 5 Eq. (7) (`sn-article.tex` lines 205–209):
`0 ≤ tr(S (W + α I)⁻²)² ≤ tr(S)² tr(W⁻¹)⁴`. -/
theorem sq_trace_cov_mul_ridgeResolventSq_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ ((S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 ∧
      ((S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 ≤
        S.trace ^ 2 * (W⁻¹.trace) ^ 4 := by
  have ⟨hnn, hle⟩ := trace_cov_mul_ridgeResolventSq_bounds hS hW hα
  refine ⟨sq_nonneg _, ?_⟩
  calc ((S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2
      ≤ (S.trace * (W⁻¹.trace) ^ 2) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = S.trace ^ 2 * (W⁻¹.trace) ^ 4 := by ring

/-- Deterministic pointwise bound for `tr(S W (W + α I)⁻²)`:
`0 ≤ tr(S W (W + α I)⁻²) ≤ tr(S) tr(W⁻¹)`. -/
theorem trace_cov_mul_gram_mul_ridgeResolventSq_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∧
      (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤
        S.trace * W⁻¹.trace := by
  have ⟨hA_psd, hA_tr⟩ := posSemidef_and_trace_mul_ridgeResolventSq_le hW hα
  rw [Matrix.mul_assoc]
  refine ⟨trace_mul_nonneg_of_posSemidef hS.posSemidef hA_psd, ?_⟩
  exact (trace_mul_le_of_posSemidef hS.posSemidef hA_psd).trans
    (mul_le_mul_of_nonneg_left hA_tr (trace_posSemidef_nonneg hS.posSemidef))

/-- Deterministic pointwise bound for Lemma 5 Eq. (8) (`sn-article.tex` lines 211–213):
`0 ≤ tr(S W⁻¹) - tr(S W (W + α I)⁻²) ≤ 2 α tr(S) tr(W⁻¹)²`. -/
theorem trace_cov_mul_inv_sub_ridge_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ (S * W⁻¹).trace - (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∧
      (S * W⁻¹).trace - (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤
        2 * α * S.trace * (W⁻¹.trace) ^ 2 := by
  have ⟨hD_psd, hD_tr⟩ := posSemidef_and_trace_inv_sub_mul_ridgeResolventSq_le hW hα
  have hsub : (S * W⁻¹).trace - (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace =
      (S * (W⁻¹ - W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2)).trace := by
    rw [Matrix.mul_assoc S W, Matrix.mul_sub, Matrix.trace_sub]
  rw [hsub]
  refine ⟨trace_mul_nonneg_of_posSemidef hS.posSemidef hD_psd, ?_⟩
  calc (S * (W⁻¹ - W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2)).trace
      ≤ S.trace * (W⁻¹ - W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace :=
        trace_mul_le_of_posSemidef hS.posSemidef hD_psd
    _ ≤ S.trace * (2 * α * (W⁻¹.trace) ^ 2) :=
        mul_le_mul_of_nonneg_left hD_tr (trace_posSemidef_nonneg hS.posSemidef)
    _ = 2 * α * S.trace * (W⁻¹.trace) ^ 2 := by ring

/-- Deterministic pointwise bound for Lemma 5 Eq. (9) (`sn-article.tex` lines 215–220):
`0 ≤ tr((S W⁻¹)²) - tr((S W (W + α I)⁻²)²) ≤ 4 α tr(S)² tr(W⁻¹)³` and
`0 ≤ tr((S W (W + α I)⁻²)²)`. -/
theorem trace_sq_cov_mul_inv_sub_ridge_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace ∧
      0 ≤ ((S * W⁻¹) ^ 2).trace -
        ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace ∧
      ((S * W⁻¹) ^ 2).trace -
        ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace ≤
        4 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by
  set A : Matrix (Fin n) (Fin n) ℝ := W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2
  set B : Matrix (Fin n) (Fin n) ℝ := W⁻¹
  set D : Matrix (Fin n) (Fin n) ℝ := B - A
  have ⟨hA_psd, hA_tr⟩ := posSemidef_and_trace_mul_ridgeResolventSq_le hW hα
  have hB_psd : B.PosSemidef := hW.inv.posSemidef
  have ⟨hD_psd, hD_tr⟩ := posSemidef_and_trace_inv_sub_mul_ridgeResolventSq_le hW hα
  have hSA_sq : (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2 = S * A * S * A := by
    dsimp only [A]; rw [sq]; simp only [Matrix.mul_assoc]
  have hdiff : (S * B) ^ 2 - (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2 =
      S * A * S * D + S * D * S * B := by
    rw [hSA_sq, sq]
    dsimp only [D]
    noncomm_ring
  have ⟨hA_nn, _⟩ := trace_mul_mul_mul_bounds_of_posSemidef hS.posSemidef hA_psd hA_psd
  have ⟨h1_nn, h1_le⟩ := trace_mul_mul_mul_bounds_of_posSemidef hS.posSemidef hA_psd hD_psd
  have ⟨h2_nn, h2_le⟩ := trace_mul_mul_mul_bounds_of_posSemidef hS.posSemidef hD_psd hB_psd
  rw [← Matrix.trace_sub, hdiff, Matrix.trace_add]
  refine ⟨by rwa [hSA_sq], add_nonneg h1_nn h2_nn, ?_⟩
  have hB_nn : 0 ≤ B.trace := trace_posSemidef_nonneg hB_psd
  have hD_nn : 0 ≤ D.trace := trace_posSemidef_nonneg hD_psd
  calc (S * A * S * D).trace + (S * D * S * B).trace
      ≤ S.trace ^ 2 * A.trace * D.trace + S.trace ^ 2 * D.trace * B.trace := add_le_add h1_le h2_le
    _ = S.trace ^ 2 * (A.trace + B.trace) * D.trace := by ring
    _ ≤ S.trace ^ 2 * (B.trace + B.trace) * (2 * α * B.trace ^ 2) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left (add_le_add hA_tr le_rfl) (sq_nonneg _))
          hD_tr hD_nn (mul_nonneg (sq_nonneg _) (add_nonneg hB_nn hB_nn))
    _ = 4 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by dsimp only [B]; ring

/-- Deterministic pointwise bound for Lemma 5 Eq. (10) (`sn-article.tex` lines 222–227):
`0 ≤ tr(S W⁻¹)² - tr(S W (W + α I)⁻²)² ≤ 4 α tr(S)² tr(W⁻¹)³` and
`0 ≤ tr(S W (W + α I)⁻²)²`. -/
theorem sq_trace_cov_mul_inv_sub_ridge_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 ∧
      0 ≤ ((S * W⁻¹).trace) ^ 2 -
        ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 ∧
      ((S * W⁻¹).trace) ^ 2 -
        ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 ≤
        4 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by
  have ⟨hA_nn, hA_le⟩ := trace_cov_mul_gram_mul_ridgeResolventSq_bounds hS hW hα
  have hB_nn : 0 ≤ (S * W⁻¹).trace :=
    trace_mul_nonneg_of_posSemidef hS.posSemidef hW.inv.posSemidef
  have hB_le : (S * W⁻¹).trace ≤ S.trace * W⁻¹.trace :=
    trace_mul_le_of_posSemidef hS.posSemidef hW.inv.posSemidef
  have ⟨hD_nn, hD_le⟩ := trace_cov_mul_inv_sub_ridge_bounds hS hW hα
  have hfac : ((S * W⁻¹).trace) ^ 2 -
      ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 =
      ((S * W⁻¹).trace - (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) *
        ((S * W⁻¹).trace + (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) := by
    ring
  rw [hfac]
  refine ⟨sq_nonneg _, mul_nonneg hD_nn (add_nonneg hB_nn hA_nn), ?_⟩
  calc ((S * W⁻¹).trace - (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) *
          ((S * W⁻¹).trace + (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace)
      ≤ (2 * α * S.trace * (W⁻¹.trace) ^ 2) * (S.trace * W⁻¹.trace + S.trace * W⁻¹.trace) :=
        mul_le_mul hD_le (add_le_add hB_le hA_le) (add_nonneg hB_nn hA_nn)
          (mul_nonneg (mul_nonneg (by positivity) (trace_posSemidef_nonneg hS.posSemidef))
            (sq_nonneg _))
    _ = 4 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by ring

/-- Deterministic pointwise bound for Lemma 5 Eq. (11) (`sn-article.tex` lines 229–236):
`0 ≤ tr(S (W + α I)⁻² S W (W + α I)⁻²) ≤ tr(S)² tr(W⁻¹)³`. -/
theorem trace_cov_mul_ridge_mul_cov_mul_gram_ridge_bounds {n : ℕ}
    {S W : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 * S * W *
          (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∧
      (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 * S * W *
          (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤
        S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by
  set G2 : Matrix (Fin n) (Fin n) ℝ := (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2
  set A : Matrix (Fin n) (Fin n) ℝ := W * G2
  have ⟨hG2_psd, hG2_tr⟩ := posSemidef_and_trace_ridgeResolventSq_le hW hα
  have ⟨hA_psd, hA_tr⟩ := posSemidef_and_trace_mul_ridgeResolventSq_le hW hα
  have hrw : S * G2 * S * W * G2 = S * G2 * S * A := by dsimp only [A]; rw [Matrix.mul_assoc]
  rw [hrw]
  have ⟨hnn, hle⟩ := trace_mul_mul_mul_bounds_of_posSemidef hS.posSemidef hG2_psd hA_psd
  refine ⟨hnn, hle.trans ?_⟩
  calc S.trace ^ 2 * G2.trace * A.trace
      ≤ S.trace ^ 2 * (W⁻¹.trace) ^ 2 * W⁻¹.trace := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hG2_tr (sq_nonneg _)) hA_tr
          (trace_posSemidef_nonneg hA_psd) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by ring

/-- Deterministic pointwise bound for Lemma 5 Eq. (12) (`sn-article.tex` lines 238–242):
`0 ≤ tr(S (W + α I)⁻²) tr(S W (W + α I)⁻²) ≤ tr(S)² tr(W⁻¹)³`. -/
theorem trace_cov_mul_ridge_mul_trace_cov_mul_gram_ridge_bounds {n : ℕ}
    {S W : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    0 ≤ (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace *
          (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∧
      (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace *
          (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ≤
        S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by
  have ⟨h1_nn, h1_le⟩ := trace_cov_mul_ridgeResolventSq_bounds hS hW hα
  have ⟨h2_nn, h2_le⟩ := trace_cov_mul_gram_mul_ridgeResolventSq_bounds hS hW hα
  refine ⟨mul_nonneg h1_nn h2_nn, ?_⟩
  calc (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace *
          (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace
      ≤ (S.trace * (W⁻¹.trace) ^ 2) * (S.trace * W⁻¹.trace) :=
        mul_le_mul h1_le h2_le h2_nn
          (mul_nonneg (trace_posSemidef_nonneg hS.posSemidef) (sq_nonneg _))
    _ = S.trace ^ 2 * (W⁻¹.trace) ^ 3 := by ring

/-! ### 3. Measurability, almost-sure positivity, and asymptotic comparison infrastructure -/

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_matrix_apply {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) (i j : Fin n) :
    Measurable fun x ↦ f x i j := by
  have hi : Measurable fun x ↦ f x i := (measurable_pi_apply i).comp hf
  exact (measurable_pi_apply j).comp hi

private lemma measurable_matrix_mul {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x := by
  change Measurable fun x (i : Fin n) (j : Fin n) ↦ (f x * g x) i j
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_matrix_apply hf i k).mul (measurable_matrix_apply hg k j)

private lemma measurable_matrix_sq {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) :
    Measurable fun x ↦ (f x) ^ 2 := by
  simpa only [sq] using measurable_matrix_mul hf hf

private lemma measurable_matrix_trace {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) :
    Measurable fun x ↦ (f x).trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_matrix_apply hf i i

private lemma measurable_ridgeResolventSq {n : ℕ} (α : ℝ) :
    Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 :=
  measurable_matrix_sq (measurable_matrix_inv.comp (continuous_id.add continuous_const).measurable)

private lemma aemeasurable_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasGaussianRows P X S) :
    AEMeasurable (fun ω ↦ (X ω)ᵀ * X ω) P := by
  have h : (fun ω ↦ (X ω)ᵀ * X ω) =
      Subtype.val ∘ fun ω ↦ wishartGram (matrixRow (X ω)) :=
    funext fun ω ↦ (coe_wishartGram_matrixRow (X ω)).symm
  rw [h]
  exact continuous_subtype_val.measurable.comp_aemeasurable hX.hasLaw_wishartGram.aemeasurable

private lemma ae_posDef_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasGaussianRows P X S) (hS : S.PosDef) (hp : n ≤ p) :
    ∀ᵐ ω ∂P, ((X ω)ᵀ * X ω).PosDef := by
  have hlaw := hX.hasLaw_nonsingularWishartMeasure hS hp
  have hae : ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)
      ∂nonsingularWishartMeasure (p : ℝ) S, (A : Matrix (Fin n) (Fin n) ℝ).PosDef :=
    ae_posDef_nonsingularWishartMeasure (p : ℝ) S
  rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable (measurableSet_posDefMatrix n)] at hae
  filter_upwards [hae] with ω hω
  simpa only [coe_wishartGram_matrixRow] using hω

private lemma integrable_and_isBigO_expect_of_posDef_le {n : ℕ} (k : ℕ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF_meas : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hF_le : ∀ W : Matrix (Fin n) (Fin n) ℝ, W.PosDef → 0 ≤ F W ∧ F W ≤ C * (W⁻¹.trace) ^ k)
    {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ} (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (∀ p, n + 2 * k ≤ p → Integrable (fun ω ↦ F ((X p ω)ᵀ * X p ω)) (P p)) ∧
      (fun p : ℕ ↦ ∫ ω, F ((X p ω)ᵀ * X p ω) ∂P p) =O[atTop]
        (fun p : ℕ ↦ ((p : ℝ) ^ k)⁻¹) := by
  have hint (p : ℕ) (hp : n + 2 * k ≤ p) :
      Integrable (fun ω ↦ F ((X p ω)ᵀ * X p ω)) (P p) ∧
        0 ≤ ∫ ω, F ((X p ω)ᵀ * X p ω) ∂P p ∧
        (∫ ω, F ((X p ω)ᵀ * X p ω) ∂P p) ≤
          C * ∫ ω, (((X p ω)ᵀ * X p ω)⁻¹.trace) ^ k ∂P p := by
    have hdom := ((integrable_and_expect_trace_inv_gram_pow_le (hX p) hS hp).1).const_mul C
    have hae := (ae_posDef_gram (hX p) hS (by omega)).mono fun ω hW ↦ hF_le _ hW
    have hF_int : Integrable (fun ω ↦ F ((X p ω)ᵀ * X p ω)) (P p) := by
      refine hdom.mono' (hF_meas.aestronglyMeasurable.comp_aemeasurable
        (aemeasurable_gram (hX p))) ?_
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg hω.1]
      exact hω.2
    refine ⟨hF_int, integral_nonneg_of_ae (hae.mono fun _ h ↦ h.1), ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae hF_int hdom (hae.mono fun _ h ↦ h.2)
  refine ⟨fun p hp ↦ (hint p hp).1, ?_⟩
  obtain ⟨M, hM⟩ := (isBigO_expect_trace_inv_gram_pow k hS hX).bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * |M|, ?_⟩
  filter_upwards [hM, eventually_ge_atTop (n + 2 * k)] with p hpM hp
  have ⟨_, hnn, hle⟩ := hint p hp
  rw [Real.norm_of_nonneg hnn, mul_assoc]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (le_abs_self _).trans (hpM.trans (mul_le_mul_of_nonneg_right (le_abs_self M)
    (norm_nonneg _)))

private lemma isBigO_mul_pow_of_isBigO_inv_pow {f : ℕ → ℝ} {m d : ℕ}
    (hf : f =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (m + d))⁻¹)) :
    (fun p : ℕ ↦ (p : ℝ) ^ m * f p) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ d)⁻¹) := by
  obtain ⟨C, hC⟩ := hf.bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C|, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with p hpC hp1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpm : 0 ≤ (p : ℝ) ^ m := by positivity
  have hpd : 0 ≤ ((p : ℝ) ^ d)⁻¹ := by positivity
  have hpmd : 0 ≤ ((p : ℝ) ^ (m + d))⁻¹ := by positivity
  rw [norm_mul, Real.norm_of_nonneg hpm, Real.norm_of_nonneg hpd]
  rw [Real.norm_of_nonneg hpmd] at hpC
  have h1 : ‖f p‖ ≤ |C| * ((p : ℝ) ^ (m + d))⁻¹ :=
    hpC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpmd)
  calc (p : ℝ) ^ m * ‖f p‖
      ≤ (p : ℝ) ^ m * (|C| * ((p : ℝ) ^ (m + d))⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hpm
    _ = |C| * ((p : ℝ) ^ d)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_comm ((p : ℝ) ^ m) |C|, mul_assoc,
          ← mul_assoc ((p : ℝ) ^ m), mul_inv_cancel₀ (pow_ne_zero m hp0.ne'), one_mul]

private lemma isBigO_pow_mul_expect_sub_of_posDef_le {n : ℕ} (m k : ℕ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {F₀ F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF₀_meas : Measurable F₀) (hF_meas : Measurable F)
    {C : ℝ} (hC : 0 ≤ C)
    (hF_le : ∀ W : Matrix (Fin n) (Fin n) ℝ, W.PosDef →
      0 ≤ F W ∧ 0 ≤ F₀ W - F W ∧ F₀ W - F W ≤ C * (W⁻¹.trace) ^ (m + k))
    {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ} (hX : ∀ p, HasGaussianRows (P p) (X p) S)
    (hF₀_int : ∀ p, n + 3 < p → Integrable (fun ω ↦ F₀ ((X p ω)ᵀ * X p ω)) (P p)) :
    (fun p : ℕ ↦ (p : ℝ) ^ m *
      ((∫ ω, F ((X p ω)ᵀ * X p ω) ∂P p) - (∫ ω, F₀ ((X p ω)ᵀ * X p ω) ∂P p)))
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ k)⁻¹) := by
  have ⟨hdiff_int, hdiff_O⟩ := integrable_and_isBigO_expect_of_posDef_le (m + k) hS
    (F := fun W ↦ F₀ W - F W) (hF₀_meas.sub hF_meas) hC (fun W hW ↦ (hF_le W hW).2) hX
  have hev : (fun p : ℕ ↦ -((p : ℝ) ^ m *
        ∫ ω, (F₀ ((X p ω)ᵀ * X p ω) - F ((X p ω)ᵀ * X p ω)) ∂P p))
      =ᶠ[atTop]
      (fun p : ℕ ↦ (p : ℝ) ^ m *
        ((∫ ω, F ((X p ω)ᵀ * X p ω) ∂P p) - (∫ ω, F₀ ((X p ω)ᵀ * X p ω) ∂P p))) := by
    filter_upwards [eventually_ge_atTop (n + 2 * (m + k) + 4)] with p hp
    have h0 := hF₀_int p (by omega)
    have hd := hdiff_int p (by omega)
    have hF_eq : (fun ω ↦ F ((X p ω)ᵀ * X p ω)) =
        fun ω ↦ F₀ ((X p ω)ᵀ * X p ω) - (F₀ ((X p ω)ᵀ * X p ω) - F ((X p ω)ᵀ * X p ω)) := by
      ext ω; ring
    have hF_int : Integrable (fun ω ↦ F ((X p ω)ᵀ * X p ω)) (P p) := hF_eq ▸ h0.sub hd
    rw [integral_sub h0 hF_int]; ring
  exact ((isBigO_mul_pow_of_isBigO_inv_pow hdiff_O).neg_left).congr' hev EventuallyEq.rfl

/-! ### 4. Lemma 5 Equations (5)–(12): Asymptotics of ridge resolvent traces -/

/-- **Lemma 5, Equation (5)** (`sn-article.tex` line 176): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`E[tr(S (Xᵀ X + α I)⁻²)] = O(p⁻²)` as `p → ∞`. -/
theorem lemma5_eq5_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦
      ∫ ω, (S * ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∂P p)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) := by
  have hmeas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace :=
    measurable_matrix_trace (measurable_matrix_mul measurable_const
      (measurable_ridgeResolventSq α))
  exact (integrable_and_isBigO_expect_of_posDef_le 2 hS hmeas
    (trace_posSemidef_nonneg hS.posSemidef)
    (fun _ hW ↦ trace_cov_mul_ridgeResolventSq_bounds hS hW hα) hX).2

/-- **Lemma 5, Equation (6)** (`sn-article.tex` line 177): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`E[tr((S (Xᵀ X + α I)⁻²)²)] = O(p⁻⁴)` as `p → ∞`. -/
theorem lemma5_eq6_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦
      ∫ ω, ((S * ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace ∂P p)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹) := by
  have hmeas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      ((S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace :=
    measurable_matrix_trace (measurable_matrix_sq
      (measurable_matrix_mul measurable_const (measurable_ridgeResolventSq α)))
  exact (integrable_and_isBigO_expect_of_posDef_le 4 hS hmeas (sq_nonneg _)
    (fun _ hW ↦ trace_sq_cov_mul_ridgeResolventSq_bounds hS hW hα) hX).2

/-- **Lemma 5, Equation (7)** (`sn-article.tex` line 178): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`E[tr(S (Xᵀ X + α I)⁻²)²] = O(p⁻⁴)` as `p → ∞`. -/
theorem lemma5_eq7_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦
      ∫ ω, ((S * ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 ∂P p)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹) := by
  have hmeas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      ((S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 :=
    (measurable_matrix_trace (measurable_matrix_mul measurable_const
      (measurable_ridgeResolventSq α))).pow_const 2
  exact (integrable_and_isBigO_expect_of_posDef_le 4 hS hmeas (sq_nonneg _)
    (fun _ hW ↦ sq_trace_cov_mul_ridgeResolventSq_bounds hS hW hα) hX).2

private lemma measurable_gram_mul_ridgeResolventSq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 :=
  measurable_matrix_mul (measurable_matrix_mul measurable_const measurable_id)
    (measurable_ridgeResolventSq α)

/-- **Lemma 5, Equation (8)** (`sn-article.tex` line 179): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`p E[tr(S Xᵀ X (Xᵀ X + α I)⁻²)] = n + O(p⁻¹)` as `p → ∞`. -/
theorem lemma5_eq8_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦
      (p : ℝ) * (∫ ω, (S * ((X p ω)ᵀ * X p ω) *
        ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∂P p) - (n : ℝ))
      =O[atTop] (fun p : ℕ ↦ (p : ℝ)⁻¹) := by
  have hF₀_meas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦ (S * W⁻¹).trace :=
    measurable_matrix_trace (measurable_matrix_mul measurable_const measurable_matrix_inv)
  have hF_meas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace :=
    measurable_matrix_trace (measurable_gram_mul_ridgeResolventSq S α)
  have hF₀_int (p : ℕ) (hp : n + 3 < p) :
      Integrable (fun ω ↦ (S * ((X p ω)ᵀ * X p ω)⁻¹).trace) (P p) := by
    have hdom := ((integrable_and_expect_trace_inv_gram_pow_le (k := 1) (hX p) hS (by omega)).1)
      |>.const_mul S.trace
    refine hdom.mono' (hF₀_meas.aestronglyMeasurable.comp_aemeasurable
      (aemeasurable_gram (hX p))) ?_
    filter_upwards [ae_posDef_gram (hX p) hS (by omega)] with ω hW
    rw [Real.norm_of_nonneg (trace_mul_nonneg_of_posSemidef hS.posSemidef hW.inv.posSemidef),
      pow_one]
    exact trace_mul_le_of_posSemidef hS.posSemidef hW.inv.posSemidef
  have h1 := isBigO_pow_mul_expect_sub_of_posDef_le 1 1 hS hF₀_meas hF_meas
    (C := 2 * α * S.trace) (mul_nonneg (by positivity) (trace_posSemidef_nonneg hS.posSemidef))
    (fun _ hW ↦ ⟨(trace_cov_mul_gram_mul_ridgeResolventSq_bounds hS hW hα).1,
      trace_cov_mul_inv_sub_ridge_bounds hS hW hα⟩) hX hF₀_int
  simp only [pow_one] at h1
  have h2 : (fun p : ℕ ↦ (p : ℝ) * (∫ ω, (S * ((X p ω)ᵀ * X p ω)⁻¹).trace ∂P p) - (n : ℝ))
      =O[atTop] (fun p : ℕ ↦ (p : ℝ)⁻¹) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨2 * (n : ℝ) * ((n : ℝ) + 1), ?_⟩
    filter_upwards [eventually_ge_atTop (2 * (n + 1) + 1)] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - n - 1 := by
      have : (2 * (n + 1) : ℝ) ≤ p := by exact_mod_cast (show 2 * (n + 1) ≤ p by omega)
      linarith
    have hden : (p : ℝ) - n - 1 ≠ 0 := by linarith
    rw [prop1_eq2_expect_trace_cov_mul_inv_gram (hX p) hS (by omega)]
    have halg : (p : ℝ) * ((n : ℝ) / ((p : ℝ) - n - 1)) - (n : ℝ) =
        (n : ℝ) * ((n : ℝ) + 1) / ((p : ℝ) - n - 1) := by
      field_simp [hden]; ring
    rw [halg, Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith)),
      Real.norm_of_nonneg (by positivity)]
    calc (n : ℝ) * ((n : ℝ) + 1) / ((p : ℝ) - n - 1)
        ≤ (n : ℝ) * ((n : ℝ) + 1) / ((p : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = 2 * (n : ℝ) * ((n : ℝ) + 1) * (p : ℝ)⁻¹ := by
          rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
  exact (h1.add h2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- **Lemma 5, Equation (9)** (`sn-article.tex` line 180): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`p² E[tr((S Xᵀ X (Xᵀ X + α I)⁻²)²)] = n + O(p⁻¹)` as `p → ∞`. -/
theorem lemma5_eq9_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦
      (p : ℝ) ^ 2 * (∫ ω, ((S * ((X p ω)ᵀ * X p ω) *
        ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace ∂P p) -
        (n : ℝ))
      =O[atTop] (fun p : ℕ ↦ (p : ℝ)⁻¹) := by
  have hF₀_meas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦ ((S * W⁻¹) ^ 2).trace :=
    measurable_matrix_trace (measurable_matrix_sq
      (measurable_matrix_mul measurable_const measurable_matrix_inv))
  have hF_meas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) ^ 2).trace :=
    measurable_matrix_trace (measurable_matrix_sq (measurable_gram_mul_ridgeResolventSq S α))
  have h1 := isBigO_pow_mul_expect_sub_of_posDef_le 2 1 hS hF₀_meas hF_meas
    (C := 4 * α * S.trace ^ 2) (mul_nonneg (by positivity) (sq_nonneg _))
    (fun _ hW ↦ trace_sq_cov_mul_inv_sub_ridge_bounds hS hW hα) hX
    (fun p hp ↦ (integrable_and_expect_trace_sq_cov_mul_inv_gram (hX p) hS hp).1)
  have h2_raw := isBigO_mul_pow_of_isBigO_inv_pow (m := 2) (d := 1)
    (prop1_eq4_isBigO_expect_trace_sq_cov_mul_inv_gram hS hX)
  have hev : (fun p : ℕ ↦ (p : ℝ) ^ 2 *
        ((∫ ω, ((S * ((X p ω)ᵀ * X p ω)⁻¹) ^ 2).trace ∂P p) - (n : ℝ) / (p : ℝ) ^ 2))
      =ᶠ[atTop]
      (fun p : ℕ ↦ (p : ℝ) ^ 2 * (∫ ω, ((S * ((X p ω)ᵀ * X p ω)⁻¹) ^ 2).trace ∂P p) - (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hp0)]
  have h2 := h2_raw.congr' hev EventuallyEq.rfl
  simp only [pow_one] at h1 h2
  exact (h1.add h2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- **Lemma 5, Equation (10)** (`sn-article.tex` line 181): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`p² E[tr(S Xᵀ X (Xᵀ X + α I)⁻²)²] = n² + O(p⁻¹)` as `p → ∞`. -/
theorem lemma5_eq10_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦
      (p : ℝ) ^ 2 * (∫ ω, ((S * ((X p ω)ᵀ * X p ω) *
        ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 ∂P p) -
        (n : ℝ) ^ 2)
      =O[atTop] (fun p : ℕ ↦ (p : ℝ)⁻¹) := by
  have hF₀_meas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦ ((S * W⁻¹).trace) ^ 2 :=
    (measurable_matrix_trace (measurable_matrix_mul measurable_const
      measurable_matrix_inv)).pow_const 2
  have hF_meas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      ((S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2 :=
    (measurable_matrix_trace (measurable_gram_mul_ridgeResolventSq S α)).pow_const 2
  have h1 := isBigO_pow_mul_expect_sub_of_posDef_le 2 1 hS hF₀_meas hF_meas
    (C := 4 * α * S.trace ^ 2) (mul_nonneg (by positivity) (sq_nonneg _))
    (fun _ hW ↦ sq_trace_cov_mul_inv_sub_ridge_bounds hS hW hα) hX
    (fun p hp ↦ (integrable_and_expect_sq_trace_cov_mul_inv_gram (hX p) hS hp).1)
  have h2_raw := isBigO_mul_pow_of_isBigO_inv_pow (m := 2) (d := 1)
    (prop1_eq3_isBigO_expect_sq_trace_cov_mul_inv_gram hS hX)
  have hev : (fun p : ℕ ↦ (p : ℝ) ^ 2 *
        ((∫ ω, ((S * ((X p ω)ᵀ * X p ω)⁻¹).trace) ^ 2 ∂P p) - (n : ℝ) ^ 2 / (p : ℝ) ^ 2))
      =ᶠ[atTop]
      (fun p : ℕ ↦ (p : ℝ) ^ 2 *
        (∫ ω, ((S * ((X p ω)ᵀ * X p ω)⁻¹).trace) ^ 2 ∂P p) - (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hp0)]
  have h2 := h2_raw.congr' hev EventuallyEq.rfl
  simp only [pow_one] at h1 h2
  exact (h1.add h2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- **Lemma 5, Equation (11)** (`sn-article.tex` line 182): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`p E[tr(S (Xᵀ X + α I)⁻² S Xᵀ X (Xᵀ X + α I)⁻²)] = O(p⁻²)` as `p → ∞`. -/
theorem lemma5_eq11_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦ (p : ℝ) * ∫ ω,
      (S * ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 *
        S * ((X p ω)ᵀ * X p ω) *
        ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∂P p)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) := by
  have hmeas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 * S * W *
        (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace :=
    measurable_matrix_trace (measurable_matrix_mul
      (measurable_matrix_mul
        (measurable_matrix_mul
          (measurable_matrix_mul measurable_const (measurable_ridgeResolventSq α))
          measurable_const)
        measurable_id)
      (measurable_ridgeResolventSq α))
  have hO3 := (integrable_and_isBigO_expect_of_posDef_le 3 hS hmeas (sq_nonneg _)
    (fun _ hW ↦ trace_cov_mul_ridge_mul_cov_mul_gram_ridge_bounds hS hW hα) hX).2
  simpa only [pow_one] using isBigO_mul_pow_of_isBigO_inv_pow (m := 1) (d := 2) hO3

/-- **Lemma 5, Equation (12)** (`sn-article.tex` line 183): For a sequence of `p × n` Gaussian
design matrices `X p` with row covariance `S` (`S.PosDef`) and ridge parameter `0 < α`,
`p E[tr(S (Xᵀ X + α I)⁻²) tr(S Xᵀ X (Xᵀ X + α I)⁻²)] = O(p⁻²)` as `p → ∞`. -/
theorem lemma5_eq12_isBigO {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ}
    (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦ (p : ℝ) * ∫ ω,
      (S * ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace *
        (S * ((X p ω)ᵀ * X p ω) *
          ((X p ω)ᵀ * X p ω + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace ∂P p)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) := by
  have hmeas : Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦
      (S * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace *
        (S * W * (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace :=
    (measurable_matrix_trace (measurable_matrix_mul measurable_const
      (measurable_ridgeResolventSq α))).mul
      (measurable_matrix_trace (measurable_gram_mul_ridgeResolventSq S α))
  have hO3 := (integrable_and_isBigO_expect_of_posDef_le 3 hS hmeas (sq_nonneg _)
    (fun _ hW ↦ trace_cov_mul_ridge_mul_trace_cov_mul_gram_ridge_bounds hS hW hα) hX).2
  simpa only [pow_one] using isBigO_mul_pow_of_isBigO_inv_pow (m := 1) (d := 2) hO3

end Papers.arxiv_2504_19231
end
