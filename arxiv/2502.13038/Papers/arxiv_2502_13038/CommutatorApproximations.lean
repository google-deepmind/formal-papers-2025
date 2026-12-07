module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.ApproximateDistances

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Commutator Angle Approximations and Rotational Invariance

This module formalizes under standard Lean axioms Sections 3.3.2 (from Lemma 3.4 onward) and 3.4
of P. D. Ledger, W. R. B. Lionheart, and J. Elgy, *"How far are two symmetric matrices from
commuting? With an application to object characterisation and identification in metal detection"*
(`arXiv:2502.13038v1`), building on `Papers.arxiv_2502_13038.ApproximateDistances`.

## Main declarations

* **Normalizing constant `C(K, Λ_A, Λ_B)` and Lemma 3.4**:
  - `Papers.arxiv_2502_13038.commutatorNormConst`: normalizing trace functional
    `C(K, Λ_A, Λ_B)` (eq. 20, line 419).
  - `Papers.arxiv_2502_13038.norm_mul_sq_eq_trace_rot`,
    `Papers.arxiv_2502_13038.norm_mul_sq_rodrigues_expansion`,
    `Papers.arxiv_2502_13038.norm_mul_sq_taylor`,
    `Papers.arxiv_2502_13038.inner_mul_comm_eq_trace_rot`,
    `Papers.arxiv_2502_13038.inner_mul_comm_taylor`: Rodrigues expansions and `O(|θ| ^ 3)` Taylor
    bounds for `‖A * B‖ ^ 2` and `⟪A * B, B * A⟫_ℝ`.
  - `Papers.arxiv_2502_13038.commutatorDist_sq_taylor_theta_sq` and
    `Papers.arxiv_2502_13038.riemannianDistSO3_sq_approx_commutatorDist`: small-angle quadratic
    asymptotics for `d_C(A, B) ^ 2` and `d_R(Q_A, Q_B) ^ 2` (Lemma 3.4, eq. 19).
* **Normalizing matrix `N(A, B)` and Lemma 3.5**:
  - `Papers.arxiv_2502_13038.normMatrixN`: diagonal positive semidefinite matrix `N(A, B)`
    (eqs. 21a–c).
  - `Papers.arxiv_2502_13038.commutatorNormConst_eq_quadForm_normMatrixN`,
    `Papers.arxiv_2502_13038.rayleigh_bounds_normMatrixN`, and
    `Papers.arxiv_2502_13038.quadForm_normMatrixN_pos_of_strictAnti`: quadratic-form identity,
    eigenvalue-free Rayleigh bounds, and strict positivity for distinct eigenvalues (Lemma 3.5).
* **Practical angle estimators `d_{E,θ}` and `d_{C,θ}`**:
  - `Papers.arxiv_2502_13038.maxAbsNormM`, `Papers.arxiv_2502_13038.minAbsNormM`,
    `Papers.arxiv_2502_13038.approxDistDELB`, `Papers.arxiv_2502_13038.approxDistDEUB`,
    `Papers.arxiv_2502_13038.maxNormN`, `Papers.arxiv_2502_13038.minNormN`,
    `Papers.arxiv_2502_13038.approxDistDCLB`, and
    `Papers.arxiv_2502_13038.approxDistDCUB`: eigenvalue-only lower/upper angle estimators with
    nonnegativity, symmetry, vanishing criteria, and Rayleigh sandwiching.
* **Rotational invariance and generator tensor transformation (Section 3.4)**:
  - `Papers.arxiv_2502_13038.rotateSymm`: coordinate rotation `Q_{Rot} A Q_{Rot}ᵀ`, preserving
    symmetry, ordered eigenvalues, and spectral decompositions.
  - Rotational invariance of `riemannianDistSO3`, `chordalDistSOn`, `minSignRotDist`,
    `distinctSymmProdDist`, `dEPlus`, `dEMinus`, `minAbsDE`, `commutatorDist`, `normMatrixM`,
    `normMatrixN`, `approxDistDELB`/`approxDistDEUB`, and `approxDistDCLB`/`approxDistDCUB`.
  - `Papers.arxiv_2502_13038.rotateSymm_exp_smul`,
    `Papers.arxiv_2502_13038.rotateSymm_crossProductMatrix`, and
    `Papers.arxiv_2502_13038.charpoly_crossProductMatrix_of_unit`: skew-generator conjugation
    (lines 541–545) and characteristic polynomial `X * (X ^ 2 + 1)` with complex eigenvalues
    `{0, ±i}`.

## Source correspondence

Corresponds to `mptnumanalpaperv8.tex` (`arXiv:2502.13038v1`):
* Section 3.3.2 (`lines 410–495`): Lemmas 3.4–3.5 and practical angle estimators `d_{E,θ}`,
  `d_{C,θ}` (see also lines 385–387 and line 679).
* Section 3.4 (`lines 497–546`): rotational invariance of metrics, semi-metrics, and approximate
  distances, together with generator tensor conjugation and eigenvalues `{0, ±i}`.

## Formalization Notes

None in Sections 3.3.2 (Lemmas 3.4–3.5 and `d_{E,θ}`, `d_{C,θ}`) and 3.4 formalized by this
module (see `ApproximateDistances` and `SymmetricEigensystem` for earlier-section errata).
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2502_13038

/-! ### Section 3.3.2: Normalizing constant `C(K, Λ_A, Λ_B)` and Rodrigues trace expansions -/

/-- The normalizing constant `C(K, Λ_A, Λ_B)` in the small-angle commutator expansion
(eq. 20, line 419). -/
def commutatorNormConst (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 - Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace -
    4 * (K * Λ_A * Λ_B * K * Λ_A * Λ_B + K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2 -
      K * Λ_A * K * Λ_A * Λ_B ^ 2 - K * Λ_B * K * Λ_B * Λ_A ^ 2).trace

/-- Unfolding equation for `commutatorNormConst`. -/
theorem commutatorNormConst_def (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) :
    commutatorNormConst K Λ_A Λ_B =
      2 * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 - Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace -
        4 * (K * Λ_A * Λ_B * K * Λ_A * Λ_B + K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2 -
          K * Λ_A * K * Λ_A * Λ_B ^ 2 - K * Λ_B * K * Λ_B * Λ_A ^ 2).trace :=
  (rfl)

private lemma one_sub_cos_eq_two_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma one_sub_cos_bounds (θ : ℝ) :
    0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_sin_half_sq]
  refine ⟨by positivity, ?_⟩
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
  linarith

private lemma abs_sin_sq_sub_sq_le (θ : ℝ) :
    |Real.sin θ ^ 2 - θ ^ 2| ≤ |θ| ^ 4 / 3 := by
  have hfac : Real.sin θ ^ 2 - θ ^ 2 = -(θ - Real.sin θ) * (Real.sin θ + θ) := by ring
  have h1 : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := Real.abs_sub_sin_le θ
  have h2 : |Real.sin θ + θ| ≤ 2 * |θ| := by
    linarith [abs_add_le (Real.sin θ) θ, Real.abs_sin_le_abs (x := θ)]
  rw [hfac, abs_mul, abs_neg]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_two_mul_one_sub_cos_sub_sq_le (θ : ℝ) :
    |2 * (1 - Real.cos θ) - θ ^ 2| ≤ |θ| ^ 4 / 12 := by
  have hrew : 2 * (1 - Real.cos θ) - θ ^ 2 = 4 * (Real.sin (θ / 2) ^ 2 - (θ / 2) ^ 2) := by
    rw [one_sub_cos_eq_two_sin_half_sq]; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)]
  have hb := abs_sin_sq_sub_sq_le (θ / 2)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hb
  linarith

private lemma abs_trace_prod_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    |(M * N).trace| ≤ ‖M‖ * ‖N‖ := by
  have htr : (M * N).trace = ⟪Mᵀ, N⟫_ℝ := by
    rw [← trace_mul_transpose_eq_frobenius_inner, ← Matrix.transpose_mul,
      Matrix.trace_transpose, Matrix.trace_mul_comm]
  have hnt : ‖Mᵀ‖ = ‖M‖ := by
    have hsq : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; rfl
    nlinarith [norm_nonneg Mᵀ, norm_nonneg M]
  rw [htr, ← hnt]
  exact abs_real_inner_le_norm Mᵀ N

private lemma rodrigues_norm_expand (s c : ℝ) (M₁ M₂ K Kt : Matrix (Fin 3) (Fin 3) ℝ) :
    M₁ * (1 + s • K + c • K ^ 2) * M₂ * (1 + s • Kt + c • K ^ 2) =
      M₁ * M₂ + s • (M₁ * K * M₂ + M₁ * M₂ * Kt) +
        c • (M₁ * K ^ 2 * M₂ + M₁ * M₂ * K ^ 2) +
        (s ^ 2) • (M₁ * K * M₂ * Kt) +
        (s * c) • (M₁ * K * M₂ * K ^ 2 + M₁ * K ^ 2 * M₂ * Kt) +
        (c ^ 2) • (M₁ * K ^ 2 * M₂ * K ^ 2) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, sq, Matrix.mul_assoc, mul_comm c s]
  abel

/-- Trace identity `‖A * B‖ ^ 2 = tr(Λ_A ^ 2 * R * Λ_B ^ 2 * Rᵀ)` for `R = Q_A Q_Bᵀ`
(proof of Lemma 3.4, line 427). -/
theorem norm_mul_sq_eq_trace_rot {dA dB : Fin 3 → ℝ}
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let R := QA.1 * QB.1ᵀ
    let A := QA.1ᵀ * Λ_A * QA.1
    let B := QB.1ᵀ * Λ_B * QB.1
    ‖A * B‖ ^ 2 = (Λ_A ^ 2 * R * Λ_B ^ 2 * Rᵀ).trace := by
  intro Λ_A Λ_B R A B
  have hAA : QA.1 * QA.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QA.2.1
  have hAtA : QA.1ᵀ * QA.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp QA.2.1
  have hBB : QB.1 * QB.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QB.2.1
  have hAs : Aᵀ = A := by
    simp [A, Λ_A, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hBs : Bᵀ = B := by
    simp [B, Λ_B, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have htr : ‖A * B‖ ^ 2 = (A * B * (B * A)).trace := by
    rw [← real_inner_self_eq_norm_sq, ← trace_mul_transpose_eq_frobenius_inner,
      Matrix.transpose_mul, hAs, hBs]
  have hprod : QA.1 * (A * B * (B * A)) * QA.1ᵀ = (Λ_A * R * Λ_B ^ 2 * Rᵀ) * Λ_A := by
    dsimp [A, B, R]
    calc
      QA.1 * ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1) *
          ((QB.1ᵀ * Λ_B * QB.1) * (QA.1ᵀ * Λ_A * QA.1))) * QA.1ᵀ
          = (QA.1 * QA.1ᵀ) * Λ_A * (QA.1 * QB.1ᵀ) * Λ_B * (QB.1 * QB.1ᵀ) * Λ_B *
              (QB.1 * QA.1ᵀ) * Λ_A * (QA.1 * QA.1ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = Λ_A * (QA.1 * QB.1ᵀ) * (Λ_B * Λ_B) * (QB.1 * QA.1ᵀ) * Λ_A := by
            rw [hAA, hBB, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (Λ_A * R * Λ_B ^ 2 * Rᵀ) * Λ_A := by
            simp only [R, sq, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hcyc : (QA.1 * (A * B * (B * A)) * QA.1ᵀ).trace = (A * B * (B * A)).trace := by
    rw [Matrix.trace_mul_cycle, hAtA, Matrix.one_mul]
  rw [htr, ← hcyc, hprod, Matrix.trace_mul_comm]
  simp only [sq, Matrix.mul_assoc]

/-- Exact Rodrigues expansion of `‖A * B‖ ^ 2` (proof of Lemma 3.4, lines 427–431). -/
theorem norm_mul_sq_rodrigues_expansion {dA dB : Fin 3 → ℝ} {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (θ : ℝ)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
    {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAspec : A = QA.1ᵀ * Matrix.diagonal dA * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal dB * QB.1) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    ‖A * B‖ ^ 2 =
      (Λ_A ^ 2 * Λ_B ^ 2).trace +
        Real.sin θ ^ 2 * (Λ_A ^ 2 * K * Λ_B ^ 2 * Kᵀ).trace +
        (1 - Real.cos θ) * ((Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace +
          (Λ_A ^ 2 * Λ_B ^ 2 * K ^ 2).trace) +
        Real.sin θ * (1 - Real.cos θ) *
          ((Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace) +
        (1 - Real.cos θ) ^ 2 * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace := by
  intro Λ_A Λ_B K
  rw [hAspec, hBspec, norm_mul_sq_eq_trace_rot QA QB]
  have hR_exp : QA.1 * QB.1ᵀ = 1 + Real.sin θ • K + (1 - Real.cos θ) • K ^ 2 := by
    dsimp [K]; rw [hR, exp_smul_crossProductMatrix hk θ]
  have hK_skew : Kᵀ = -K := TauCeti.transpose_crossProductMatrix k
  have hK2_symm : (K ^ 2)ᵀ = K ^ 2 := by rw [sq, Matrix.transpose_mul, hK_skew, neg_mul_neg]
  have hRt : (QA.1 * QB.1ᵀ)ᵀ = 1 + Real.sin θ • Kᵀ + (1 - Real.cos θ) • K ^ 2 := by
    rw [hR_exp, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_smul, hK2_symm]
  have hcommAB2 : Λ_A ^ 2 * Λ_B ^ 2 = Λ_B ^ 2 * Λ_A ^ 2 := by
    dsimp [Λ_A, Λ_B]; simp only [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have hlin1 : (Λ_A ^ 2 * K * Λ_B ^ 2 + Λ_A ^ 2 * Λ_B ^ 2 * Kᵀ).trace = 0 := by
    rw [Matrix.trace_add, hK_skew, Matrix.mul_neg, Matrix.trace_neg, hcommAB2,
      Matrix.mul_assoc (Λ_B ^ 2) (Λ_A ^ 2) K, Matrix.trace_mul_comm (Λ_B ^ 2) (Λ_A ^ 2 * K)]
    exact add_neg_cancel _
  change (Λ_A ^ 2 * (QA.1 * QB.1ᵀ) * Λ_B ^ 2 * (QA.1 * QB.1ᵀ)ᵀ).trace = _
  rw [hRt, hR_exp, rodrigues_norm_expand]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hlin1]
  ring

/-- Small-angle `O(|θ| ^ 3)` Taylor expansion of `‖A * B‖ ^ 2` (lines 435–440). -/
theorem norm_mul_sq_taylor {dA dB : Fin 3 → ℝ} {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ} (hθ : |θ| ≤ 1)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
    {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAspec : A = QA.1ᵀ * Matrix.diagonal dA * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal dB * QB.1) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    |‖A * B‖ ^ 2 - ((Λ_A ^ 2 * Λ_B ^ 2).trace +
        (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 - Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace * θ ^ 2)| ≤
      (|(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| / 12 +
        |(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| / 3 +
        |(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| / 2 +
        |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| / 4) * |θ| ^ 3 := by
  intro Λ_A Λ_B K
  have hK_skew : Kᵀ = -K := TauCeti.transpose_crossProductMatrix k
  have hcomm : Λ_A ^ 2 * Λ_B ^ 2 = Λ_B ^ 2 * Λ_A ^ 2 := by
    dsimp [Λ_A, Λ_B]; simp only [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have htr_sq : (Λ_A ^ 2 * Λ_B ^ 2 * K ^ 2).trace = (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace := by
    rw [hcomm, Matrix.mul_assoc (Λ_B ^ 2) (Λ_A ^ 2) (K ^ 2),
      Matrix.trace_mul_comm (Λ_B ^ 2) (Λ_A ^ 2 * K ^ 2)]
  have htr_kt : (Λ_A ^ 2 * K * Λ_B ^ 2 * Kᵀ).trace = -(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace := by
    rw [hK_skew, Matrix.mul_neg, Matrix.trace_neg]
  have hrem : ‖A * B‖ ^ 2 - ((Λ_A ^ 2 * Λ_B ^ 2).trace +
      (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 - Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace * θ ^ 2) =
      ((2 * (1 - Real.cos θ) - θ ^ 2) * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace +
        (-(Real.sin θ ^ 2 - θ ^ 2)) * (Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace) +
      (Real.sin θ * (1 - Real.cos θ) *
          ((Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace) +
        (1 - Real.cos θ) ^ 2 * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace) := by
    rw [norm_mul_sq_rodrigues_expansion hk QA QB θ hR hAspec hBspec, htr_sq, htr_kt,
      Matrix.trace_sub]
    ring
  have hpow4 : |θ| ^ 4 ≤ |θ| ^ 3 := by
    have h4 : |θ| ^ 4 = |θ| ^ 3 * |θ| := by ring
    nlinarith [pow_nonneg (abs_nonneg θ) 3]
  have hb1 : |(2 * (1 - Real.cos θ) - θ ^ 2) * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| ≤
      (|(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| / 12) * |θ| ^ 3 := by
    rw [abs_mul]
    have hc' : |2 * (1 - Real.cos θ) - θ ^ 2| ≤ |θ| ^ 3 / 12 := by
      linarith [abs_two_mul_one_sub_cos_sub_sq_le θ]
    calc
      |2 * (1 - Real.cos θ) - θ ^ 2| * |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| ≤
          (|θ| ^ 3 / 12) * |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| := by gcongr
      _ = (|(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| / 12) * |θ| ^ 3 := by ring
  have hb2 : |-(Real.sin θ ^ 2 - θ ^ 2) * (Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| ≤
      (|(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| / 3) * |θ| ^ 3 := by
    rw [abs_mul, abs_neg]
    have hs' : |Real.sin θ ^ 2 - θ ^ 2| ≤ |θ| ^ 3 / 3 := by linarith [abs_sin_sq_sub_sq_le θ]
    calc
      |Real.sin θ ^ 2 - θ ^ 2| * |(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| ≤
          (|θ| ^ 3 / 3) * |(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| := by gcongr
      _ = (|(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| / 3) * |θ| ^ 3 := by ring
  have hb3 : |Real.sin θ * (1 - Real.cos θ) *
      ((Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace)| ≤
      (|(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace +
        (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| / 2) * |θ| ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (one_sub_cos_bounds θ).1]
    have hsc : |Real.sin θ| * (1 - Real.cos θ) ≤ |θ| ^ 3 / 2 := by
      have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
      have hm := mul_le_mul Real.abs_sin_le_abs (hsq ▸ (one_sub_cos_bounds θ).2)
        (one_sub_cos_bounds θ).1 (abs_nonneg θ)
      linarith
    calc
      |Real.sin θ| * (1 - Real.cos θ) *
          |(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| ≤
          (|θ| ^ 3 / 2) *
          |(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| := by
        gcongr
      _ = (|(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace +
            (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| / 2) * |θ| ^ 3 := by ring
  have hb4 : |(1 - Real.cos θ) ^ 2 * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| ≤
      (|(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| / 4) * |θ| ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hc2 : (1 - Real.cos θ) ^ 2 ≤ |θ| ^ 3 / 4 := by
      have hsq := pow_le_pow_left₀ (one_sub_cos_bounds θ).1 (one_sub_cos_bounds θ).2 2
      have hθ4 : (θ ^ 2 / 2) ^ 2 = |θ| ^ 4 / 4 := by
        have habs : |θ| ^ 2 = θ ^ 2 := sq_abs θ
        calc (θ ^ 2 / 2) ^ 2 = (|θ| ^ 2) ^ 2 / 4 := by rw [habs]; ring
          _ = |θ| ^ 4 / 4 := by ring
      linarith
    calc
      (1 - Real.cos θ) ^ 2 * |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| ≤
          (|θ| ^ 3 / 4) * |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| := by gcongr
      _ = (|(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| / 4) * |θ| ^ 3 := by ring
  rw [hrem]
  linarith [abs_add_le
      ((2 * (1 - Real.cos θ) - θ ^ 2) * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace +
        -(Real.sin θ ^ 2 - θ ^ 2) * (Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace)
      (Real.sin θ * (1 - Real.cos θ) *
          ((Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace) +
        (1 - Real.cos θ) ^ 2 * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace),
    abs_add_le ((2 * (1 - Real.cos θ) - θ ^ 2) * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace)
      (-(Real.sin θ ^ 2 - θ ^ 2) * (Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace),
    abs_add_le (Real.sin θ * (1 - Real.cos θ) *
        ((Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace))
      ((1 - Real.cos θ) ^ 2 * (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace)]

/-- Trace identity `⟪A * B, B * A⟫_ℝ = tr(Rᵀ * Λ_A * R * Λ_B * Rᵀ * Λ_A * R * Λ_B)` for
`R = Q_A Q_Bᵀ` (proof of Lemma 3.4, line 443). -/
theorem inner_mul_comm_eq_trace_rot {dA dB : Fin 3 → ℝ}
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let R := QA.1 * QB.1ᵀ
    let A := QA.1ᵀ * Λ_A * QA.1
    let B := QB.1ᵀ * Λ_B * QB.1
    ⟪A * B, B * A⟫_ℝ = (Rᵀ * Λ_A * R * Λ_B * Rᵀ * Λ_A * R * Λ_B).trace := by
  intro Λ_A Λ_B R A B
  have hBB : QB.1 * QB.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QB.2.1
  have hBtB : QB.1ᵀ * QB.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp QB.2.1
  have hAs : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [A, Λ_A, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hBs : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [B, Λ_B, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [← trace_mul_self_eq_frobenius_inner hAs hBs]
  have hprod : QB.1 * (A * B * (A * B)) * QB.1ᵀ =
      Rᵀ * Λ_A * R * Λ_B * Rᵀ * Λ_A * R * Λ_B := by
    dsimp [A, B, R]
    calc
      QB.1 * ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1) *
          ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1))) * QB.1ᵀ
          = (QB.1 * QA.1ᵀ) * Λ_A * (QA.1 * QB.1ᵀ) * Λ_B * (QB.1 * QA.1ᵀ) * Λ_A *
              (QA.1 * QB.1ᵀ) * Λ_B * (QB.1 * QB.1ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = Rᵀ * Λ_A * R * Λ_B * Rᵀ * Λ_A * R * Λ_B := by
            rw [hBB, Matrix.mul_one]
            simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcyc : (QB.1 * (A * B * (A * B)) * QB.1ᵀ).trace = (A * B * (A * B)).trace := by
    rw [Matrix.trace_mul_cycle, hBtB, Matrix.one_mul]
  rw [← hcyc, hprod]

private lemma trace_add3_sq_prod (X Y Z M : Matrix (Fin 3) (Fin 3) ℝ) :
    ((X + (Y + Z)) * M * (X + (Y + Z)) * M).trace =
      (X * M * X * M).trace + 2 * (X * M * Y * M).trace +
        (Y * M * Y * M).trace +
        (2 * (X * M * Z * M).trace + 2 * (Y * M * Z * M).trace + (Z * M * Z * M).trace) := by
  have h2 : (Y * M * (X * M)).trace = (X * M * Y * M).trace := by
    rw [Matrix.trace_mul_comm (Y * M) (X * M), ← Matrix.mul_assoc (X * M) Y M]
  have h3 : (Z * M * (X * M)).trace = (X * M * Z * M).trace := by
    rw [Matrix.trace_mul_comm (Z * M) (X * M), ← Matrix.mul_assoc (X * M) Z M]
  have h4 : (Z * M * (Y * M)).trace = (Y * M * Z * M).trace := by
    rw [Matrix.trace_mul_comm (Z * M) (Y * M), ← Matrix.mul_assoc (Y * M) Z M]
  have hm : (X + (Y + Z)) * M * (X + (Y + Z)) * M =
      ((X * M) + ((Y * M) + (Z * M))) * ((X * M) + ((Y * M) + (Z * M))) := by
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  rw [hm]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  rw [h2, h3, h4]
  simp only [Matrix.mul_assoc]
  ring

private lemma trace_inner_diag_identities (dA dB : Fin 3 → ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    (Λ_A * Λ_B * Λ_A * Λ_B).trace = (Λ_A ^ 2 * Λ_B ^ 2).trace ∧
    (Λ_A * Λ_B * (Λ_A * K - K * Λ_A) * Λ_B).trace = 0 ∧
    (Λ_A * Λ_B * (Λ_A * K ^ 2 + K ^ 2 * Λ_A) * Λ_B).trace =
      2 * (K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2).trace ∧
    (Λ_A * Λ_B * (-(K * Λ_A * K)) * Λ_B).trace =
      -(K * Λ_A * K * Λ_A * Λ_B ^ 2).trace ∧
    ((Λ_A * K - K * Λ_A) * Λ_B * (Λ_A * K - K * Λ_A) * Λ_B).trace =
      2 * (K * Λ_A * Λ_B * K * Λ_A * Λ_B).trace -
        2 * (K * Λ_B * K * Λ_B * Λ_A ^ 2).trace := by
  intro Λ_A Λ_B
  have hcomm : Λ_A * Λ_B = Λ_B * Λ_A := by
    dsimp [Λ_A, Λ_B]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hcommA2 : Λ_A ^ 2 * Λ_B = Λ_B * Λ_A ^ 2 := by
    rw [sq, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have h1_mat : Λ_A * Λ_B * Λ_A * Λ_B = Λ_A ^ 2 * Λ_B ^ 2 := by
    calc Λ_A * Λ_B * Λ_A * Λ_B
        = Λ_A * (Λ_B * Λ_A) * Λ_B := by simp only [Matrix.mul_assoc]
      _ = Λ_A * (Λ_A * Λ_B) * Λ_B := by rw [← hcomm]
      _ = (Λ_A * Λ_A) * (Λ_B * Λ_B) := by simp only [Matrix.mul_assoc]
      _ = Λ_A ^ 2 * Λ_B ^ 2 := by rw [sq, sq]
  have h1 : (Λ_A * Λ_B * Λ_A * Λ_B).trace = (Λ_A ^ 2 * Λ_B ^ 2).trace :=
    congrArg Matrix.trace h1_mat
  have h2 : (Λ_A * Λ_B * (Λ_A * K - K * Λ_A) * Λ_B).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    have ha : (Λ_A * Λ_B * (Λ_A * K) * Λ_B).trace =
        (Λ_A * Λ_B * (K * Λ_A) * Λ_B).trace := by
      have hL : (Λ_A * Λ_B * (Λ_A * K) * Λ_B).trace = (Λ_A ^ 2 * Λ_B ^ 2 * K).trace := by
        calc (Λ_A * Λ_B * (Λ_A * K) * Λ_B).trace
            = (Λ_B * (Λ_A * Λ_B * (Λ_A * K))).trace := Matrix.trace_mul_comm _ Λ_B
          _ = ((Λ_B * Λ_A) * (Λ_B * Λ_A) * K).trace := by simp only [Matrix.mul_assoc]
          _ = ((Λ_A * Λ_B) * (Λ_A * Λ_B) * K).trace := by rw [← hcomm]
          _ = ((Λ_A * Λ_B * Λ_A * Λ_B) * K).trace := by simp only [Matrix.mul_assoc]
          _ = (Λ_A ^ 2 * Λ_B ^ 2 * K).trace := by rw [h1_mat]
      have hR : (Λ_A * Λ_B * (K * Λ_A) * Λ_B).trace = (Λ_A ^ 2 * Λ_B ^ 2 * K).trace := by
        calc (Λ_A * Λ_B * (K * Λ_A) * Λ_B).trace
            = (((Λ_A * Λ_B) * K) * (Λ_A * Λ_B)).trace := by simp only [Matrix.mul_assoc]
          _ = ((Λ_A * Λ_B) * ((Λ_A * Λ_B) * K)).trace := Matrix.trace_mul_comm _ _
          _ = ((Λ_A * Λ_B * Λ_A * Λ_B) * K).trace := by simp only [Matrix.mul_assoc]
          _ = (Λ_A ^ 2 * Λ_B ^ 2 * K).trace := by rw [h1_mat]
      exact hL.trans hR.symm
    rw [ha, sub_self]
  have h3 : (Λ_A * Λ_B * (Λ_A * K ^ 2 + K ^ 2 * Λ_A) * Λ_B).trace =
      2 * (K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have ha : (Λ_A * Λ_B * (Λ_A * K ^ 2) * Λ_B).trace = (K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2).trace := by
      calc (Λ_A * Λ_B * (Λ_A * K ^ 2) * Λ_B).trace
          = ((Λ_A * (Λ_B * Λ_A)) * (K ^ 2 * Λ_B)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Λ_A * (Λ_A * Λ_B)) * (K ^ 2 * Λ_B)).trace := by rw [← hcomm]
        _ = ((Λ_A ^ 2 * Λ_B) * (K ^ 2 * Λ_B)).trace := by simp only [sq, Matrix.mul_assoc]
        _ = ((Λ_A ^ 2 * Λ_B * K ^ 2) * Λ_B).trace := by simp only [Matrix.mul_assoc]
        _ = (Λ_B * (Λ_A ^ 2 * Λ_B * K ^ 2)).trace := Matrix.trace_mul_comm _ Λ_B
        _ = ((Λ_B * Λ_A ^ 2) * Λ_B * K ^ 2).trace := by simp only [Matrix.mul_assoc]
        _ = (Λ_A ^ 2 * (Λ_B * Λ_B) * K ^ 2).trace := by
            rw [← hcommA2]; simp only [Matrix.mul_assoc]
        _ = (K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2).trace := by
            rw [← sq, Matrix.trace_mul_comm _ (K ^ 2)]; simp only [Matrix.mul_assoc]
    have hb : (Λ_A * Λ_B * (K ^ 2 * Λ_A) * Λ_B).trace = (K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2).trace := by
      calc (Λ_A * Λ_B * (K ^ 2 * Λ_A) * Λ_B).trace
          = (((Λ_A * Λ_B) * K ^ 2) * (Λ_A * Λ_B)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Λ_A * Λ_B) * ((Λ_A * Λ_B) * K ^ 2)).trace := Matrix.trace_mul_comm _ _
        _ = ((Λ_A * Λ_B * Λ_A * Λ_B) * K ^ 2).trace := by simp only [Matrix.mul_assoc]
        _ = (K ^ 2 * (Λ_A * Λ_B * Λ_A * Λ_B)).trace := Matrix.trace_mul_comm _ (K ^ 2)
        _ = (K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2).trace := by rw [h1_mat, Matrix.mul_assoc]
    rw [ha, hb]; ring
  have h4 : (Λ_A * Λ_B * (-(K * Λ_A * K)) * Λ_B).trace = -(K * Λ_A * K * Λ_A * Λ_B ^ 2).trace := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc (Λ_A * Λ_B * (K * Λ_A * K) * Λ_B).trace
        = ((Λ_A * Λ_B) * (K * Λ_A * K * Λ_B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((K * Λ_A * K * Λ_B) * (Λ_A * Λ_B)).trace := Matrix.trace_mul_comm _ _
      _ = (K * Λ_A * K * (Λ_B * Λ_A) * Λ_B).trace := by simp only [Matrix.mul_assoc]
      _ = (K * Λ_A * K * (Λ_A * Λ_B) * Λ_B).trace := by rw [← hcomm]
      _ = (K * Λ_A * K * Λ_A * Λ_B ^ 2).trace := by simp only [sq, Matrix.mul_assoc]
  have h5 : ((Λ_A * K - K * Λ_A) * Λ_B * (Λ_A * K - K * Λ_A) * Λ_B).trace =
      2 * (K * Λ_A * Λ_B * K * Λ_A * Λ_B).trace -
        2 * (K * Λ_B * K * Λ_B * Λ_A ^ 2).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    have ha : ((Λ_A * K * Λ_B) * (Λ_A * K) * Λ_B).trace =
        (K * Λ_A * Λ_B * K * Λ_A * Λ_B).trace := by
      rw [Matrix.trace_mul_comm (Λ_A * K * Λ_B * (Λ_A * K)) Λ_B]
      calc (Λ_B * (Λ_A * K * Λ_B * (Λ_A * K))).trace
          = ((Λ_B * Λ_A) * (K * Λ_B * Λ_A * K)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Λ_A * Λ_B) * (K * Λ_B * Λ_A * K)).trace := by rw [← hcomm]
        _ = (K * Λ_B * Λ_A * K * (Λ_A * Λ_B)).trace := Matrix.trace_mul_comm _ _
        _ = (K * (Λ_B * Λ_A) * K * Λ_A * Λ_B).trace := by simp only [Matrix.mul_assoc]
        _ = (K * (Λ_A * Λ_B) * K * Λ_A * Λ_B).trace := by rw [← hcomm]
        _ = (K * Λ_A * Λ_B * K * Λ_A * Λ_B).trace := by simp only [Matrix.mul_assoc]
    have hb : ((K * Λ_A * Λ_B) * (K * Λ_A) * Λ_B).trace =
        (K * Λ_A * Λ_B * K * Λ_A * Λ_B).trace := by
      simp only [Matrix.mul_assoc]
    have hc : ((Λ_A * K * Λ_B) * (K * Λ_A) * Λ_B).trace =
        (K * Λ_B * K * Λ_B * Λ_A ^ 2).trace := by
      calc ((Λ_A * K * Λ_B) * (K * Λ_A) * Λ_B).trace
          = ((Λ_A * (K * Λ_B * K)) * (Λ_A * Λ_B)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Λ_A * Λ_B) * (Λ_A * (K * Λ_B * K))).trace := Matrix.trace_mul_comm _ _
        _ = (((Λ_B * Λ_A) * Λ_A) * (K * Λ_B * K)).trace := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = ((Λ_B * Λ_A ^ 2) * (K * Λ_B * K)).trace := by simp only [sq, Matrix.mul_assoc]
        _ = (K * Λ_B * K * (Λ_B * Λ_A ^ 2)).trace := Matrix.trace_mul_comm _ _
        _ = (K * Λ_B * K * Λ_B * Λ_A ^ 2).trace := by simp only [Matrix.mul_assoc]
    have hd : ((K * Λ_A * Λ_B) * (Λ_A * K) * Λ_B).trace =
        (K * Λ_B * K * Λ_B * Λ_A ^ 2).trace := by
      calc ((K * Λ_A * Λ_B) * (Λ_A * K) * Λ_B).trace
          = (K * (Λ_A * Λ_B) * (Λ_A * K) * Λ_B).trace := by simp only [Matrix.mul_assoc]
        _ = (K * (Λ_B * Λ_A) * (Λ_A * K) * Λ_B).trace := by rw [hcomm]
        _ = ((K * Λ_B * (Λ_A ^ 2 * K)) * Λ_B).trace := by simp only [sq, Matrix.mul_assoc]
        _ = (Λ_B * (K * Λ_B * (Λ_A ^ 2 * K))).trace := Matrix.trace_mul_comm _ _
        _ = ((Λ_B * K * Λ_B * Λ_A ^ 2) * K).trace := by simp only [Matrix.mul_assoc]
        _ = (K * (Λ_B * K * Λ_B * Λ_A ^ 2)).trace := Matrix.trace_mul_comm _ K
        _ = (K * Λ_B * K * Λ_B * Λ_A ^ 2).trace := by simp only [Matrix.mul_assoc]
    have hr1 : ((Λ_A * K - K * Λ_A) * Λ_B * (Λ_A * K) * Λ_B).trace =
        ((Λ_A * K * Λ_B) * (Λ_A * K) * Λ_B).trace - ((K * Λ_A * Λ_B) * (Λ_A * K) * Λ_B).trace := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub]
    have hr2 : ((Λ_A * K - K * Λ_A) * Λ_B * (K * Λ_A) * Λ_B).trace =
        ((Λ_A * K * Λ_B) * (K * Λ_A) * Λ_B).trace - ((K * Λ_A * Λ_B) * (K * Λ_A) * Λ_B).trace := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub]
    have hassoc :
        ((Λ_A * K - K * Λ_A) * Λ_B * (Λ_A * K) * Λ_B).trace -
          ((Λ_A * K - K * Λ_A) * Λ_B * (K * Λ_A) * Λ_B).trace =
          2 * (K * Λ_A * Λ_B * K * Λ_A * Λ_B).trace -
            2 * (K * Λ_B * K * Λ_B * Λ_A ^ 2).trace := by
      rw [hr1, hr2, ha, hb, hc, hd]; ring
    simpa only [Matrix.mul_assoc] using hassoc
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Explicit `θ`-independent `O(|θ| ^ 3)` remainder constant for the Rodrigues Taylor expansion
of `⟪A * B, B * A⟫_ℝ` in Lemma 3.4, depending only on `K`, `Λ_A`, and `Λ_B`. -/
def innerMulCommTaylorConst (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let U₁ := Λ_A * K - K * Λ_A
  let V_c := Λ_A * K ^ 2 + K ^ 2 * Λ_A
  let V_s2 := -(K * Λ_A * K)
  let V_sc := K ^ 2 * Λ_A * K - K * Λ_A * K ^ 2
  let V_c2 := K ^ 2 * Λ_A * K ^ 2
  let Mz := ‖V_c‖ / 2 + ‖V_s2‖ + ‖V_sc‖ / 2 + ‖V_c2‖ / 4
  |(U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace| / 3 +
    |(Λ_A * Λ_B * V_c * Λ_B).trace| / 12 +
    |(Λ_A * Λ_B * V_sc * Λ_B).trace| + |(Λ_A * Λ_B * V_c2 * Λ_B).trace| / 2 +
    2 * ‖U₁‖ * ‖Λ_B‖ ^ 2 * Mz + Mz ^ 2 * ‖Λ_B‖ ^ 2

/-- Unfolding equation for `innerMulCommTaylorConst`. -/
theorem innerMulCommTaylorConst_def (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) :
    innerMulCommTaylorConst K Λ_A Λ_B =
      let U₁ := Λ_A * K - K * Λ_A
      let V_c := Λ_A * K ^ 2 + K ^ 2 * Λ_A
      let V_s2 := -(K * Λ_A * K)
      let V_sc := K ^ 2 * Λ_A * K - K * Λ_A * K ^ 2
      let V_c2 := K ^ 2 * Λ_A * K ^ 2
      let Mz := ‖V_c‖ / 2 + ‖V_s2‖ + ‖V_sc‖ / 2 + ‖V_c2‖ / 4
      |(U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace| / 3 +
        |(Λ_A * Λ_B * V_c * Λ_B).trace| / 12 +
        |(Λ_A * Λ_B * V_sc * Λ_B).trace| + |(Λ_A * Λ_B * V_c2 * Λ_B).trace| / 2 +
        2 * ‖U₁‖ * ‖Λ_B‖ ^ 2 * Mz + Mz ^ 2 * ‖Λ_B‖ ^ 2 :=
  (rfl)

/-- Nonnegativity of `innerMulCommTaylorConst`. -/
theorem innerMulCommTaylorConst_nonneg (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ innerMulCommTaylorConst K Λ_A Λ_B := by
  rw [innerMulCommTaylorConst_def]
  dsimp only
  positivity

/-- Rodrigues expansion and explicit `θ`-independent `O(|θ| ^ 3)` Taylor estimate for
`⟪A * B, B * A⟫_ℝ` with constant `innerMulCommTaylorConst K Λ_A Λ_B`
(proof of Lemma 3.4, lines 443–450). -/
theorem inner_mul_comm_taylor {dA dB : Fin 3 → ℝ} {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ} (hθ : |θ| ≤ 1)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k)) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    let A := QA.1ᵀ * Λ_A * QA.1
    let B := QB.1ᵀ * Λ_B * QB.1
    let Cinner := 2 * (K * Λ_A * Λ_B * K * Λ_A * Λ_B + K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2 -
      K * Λ_A * K * Λ_A * Λ_B ^ 2 - K * Λ_B * K * Λ_B * Λ_A ^ 2).trace
    |⟪A * B, B * A⟫_ℝ - ((Λ_A ^ 2 * Λ_B ^ 2).trace + Cinner * θ ^ 2)| ≤
      innerMulCommTaylorConst K Λ_A Λ_B * |θ| ^ 3 := by
  intro Λ_A Λ_B K A B Cinner
  rw [inner_mul_comm_eq_trace_rot QA QB]
  let s := Real.sin θ
  let c := 1 - Real.cos θ
  have hK_skew : Kᵀ = -K := TauCeti.transpose_crossProductMatrix k
  have hK2_symm : (K ^ 2)ᵀ = K ^ 2 := by rw [sq, Matrix.transpose_mul, hK_skew, neg_mul_neg]
  have hR_exp : QA.1 * QB.1ᵀ = 1 + s • K + c • K ^ 2 := by
    dsimp [K, s, c]; rw [hR, exp_smul_crossProductMatrix hk θ]
  have hRt : (QA.1 * QB.1ᵀ)ᵀ = 1 - s • K + c • K ^ 2 := by
    rw [hR_exp, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_smul, hK_skew, hK2_symm, smul_neg, ← sub_eq_add_neg]
  let U₁ := Λ_A * K - K * Λ_A
  let V_c := Λ_A * K ^ 2 + K ^ 2 * Λ_A
  let V_s2 := -(K * Λ_A * K)
  let V_sc := K ^ 2 * Λ_A * K - K * Λ_A * K ^ 2
  let V_c2 := K ^ 2 * Λ_A * K ^ 2
  let Z := c • V_c + s ^ 2 • V_s2 + (s * c) • V_sc + c ^ 2 • V_c2
  have hconj : (QA.1 * QB.1ᵀ)ᵀ * Λ_A * (QA.1 * QB.1ᵀ) = Λ_A + (s • U₁ + Z) := by
    rw [hRt, hR_exp]
    dsimp [U₁, Z, V_c, V_s2, V_sc, V_c2]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_neg, smul_smul, sq,
      Matrix.mul_assoc, mul_comm c s]
    abel
  have hprod_eq : (QA.1 * QB.1ᵀ)ᵀ * Λ_A * (QA.1 * QB.1ᵀ) * Λ_B * (QA.1 * QB.1ᵀ)ᵀ * Λ_A *
      (QA.1 * QB.1ᵀ) * Λ_B =
      ((Λ_A + (s • U₁ + Z)) * Λ_B * (Λ_A + (s • U₁ + Z)) * Λ_B) := by
    rw [← hconj]
    simp only [Matrix.mul_assoc]
  have hident := trace_inner_diag_identities dA dB K
  change |((QA.1 * QB.1ᵀ)ᵀ * Λ_A * (QA.1 * QB.1ᵀ) * Λ_B * (QA.1 * QB.1ᵀ)ᵀ * Λ_A *
    (QA.1 * QB.1ᵀ) * Λ_B).trace - ((Λ_A ^ 2 * Λ_B ^ 2).trace + Cinner * θ ^ 2)| ≤
    innerMulCommTaylorConst K Λ_A Λ_B * |θ| ^ 3
  rw [hprod_eq, trace_add3_sq_prod Λ_A (s • U₁) Z Λ_B]
  have htr_lin : (Λ_A * Λ_B * (s • U₁) * Λ_B).trace = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hident.2.1, mul_zero]
  have htr_sqU : ((s • U₁) * Λ_B * (s • U₁) * Λ_B).trace =
      s ^ 2 * (U₁ * Λ_B * U₁ * Λ_B).trace := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  have hZ_split : (Λ_A * Λ_B * Z * Λ_B).trace =
      c * (Λ_A * Λ_B * V_c * Λ_B).trace + s ^ 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace +
        (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace + c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace) := by
    dsimp [Z]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  have hC_match : (s ^ 2 * (U₁ * Λ_B * U₁ * Λ_B).trace +
      2 * (c * (Λ_A * Λ_B * V_c * Λ_B).trace + s ^ 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace)) -
      Cinner * θ ^ 2 =
      (s ^ 2 - θ ^ 2) * ((U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace) +
        (2 * c - θ ^ 2) * (Λ_A * Λ_B * V_c * Λ_B).trace := by
    have hcoeff : ((U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace) +
        (Λ_A * Λ_B * V_c * Λ_B).trace = Cinner := by
      dsimp [U₁, V_s2, V_c, Cinner]
      rw [hident.2.2.2.2, hident.2.2.2.1, hident.2.2.1]
      simp only [Matrix.trace_add, Matrix.trace_sub]
      ring
    rw [← hcoeff]; ring
  let R3 : ℝ := 2 * (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace +
      c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace) +
    2 * ((s • U₁) * Λ_B * Z * Λ_B).trace + (Z * Λ_B * Z * Λ_B).trace
  have hdiff : ((Λ_A * Λ_B * Λ_A * Λ_B).trace + 2 * (Λ_A * Λ_B * (s • U₁) * Λ_B).trace +
      ((s • U₁) * Λ_B * (s • U₁) * Λ_B).trace +
      (2 * (Λ_A * Λ_B * Z * Λ_B).trace + 2 * ((s • U₁) * Λ_B * Z * Λ_B).trace +
        (Z * Λ_B * Z * Λ_B).trace)) - ((Λ_A ^ 2 * Λ_B ^ 2).trace + Cinner * θ ^ 2) =
      (s ^ 2 - θ ^ 2) * ((U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace) +
        (2 * c - θ ^ 2) * (Λ_A * Λ_B * V_c * Λ_B).trace + R3 := by
    rw [hident.1, htr_lin, htr_sqU, hZ_split, ← hC_match]
    dsimp [R3]; ring
  have hs_le : |s| ≤ |θ| := Real.abs_sin_le_abs
  have hc_nonneg : 0 ≤ c := (one_sub_cos_bounds θ).1
  have hc_le : c ≤ |θ| ^ 2 / 2 := by
    have hb : 1 - Real.cos θ ≤ θ ^ 2 / 2 := (one_sub_cos_bounds θ).2
    simpa [c, sq_abs] using hb
  have hθ2_le : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
  have hθ4_le : |θ| ^ 4 ≤ |θ| ^ 3 := by
    have h4 : |θ| ^ 4 = |θ| ^ 3 * |θ| := by ring
    nlinarith [pow_nonneg (abs_nonneg θ) 3]
  have hZ_norm : ‖Z‖ ≤ (‖V_c‖ / 2 + ‖V_s2‖ + ‖V_sc‖ / 2 + ‖V_c2‖ / 4) * |θ| ^ 2 := by
    have hZ1 : ‖c • V_c + s ^ 2 • V_s2 + (s * c) • V_sc + c ^ 2 • V_c2‖ ≤
        ‖c • V_c‖ + ‖s ^ 2 • V_s2‖ + ‖(s * c) • V_sc‖ + ‖c ^ 2 • V_c2‖ :=
      norm_add₄_le
    have hbVc : ‖c • V_c‖ ≤ (‖V_c‖ / 2) * |θ| ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
      calc c * ‖V_c‖ ≤ (|θ| ^ 2 / 2) * ‖V_c‖ := mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
        _ = (‖V_c‖ / 2) * |θ| ^ 2 := by ring
    have hbVs2 : ‖s ^ 2 • V_s2‖ ≤ ‖V_s2‖ * |θ| ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have hs2 : |s| ^ 2 ≤ |θ| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_le 2
      exact (mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hbVsc : ‖(s * c) • V_sc‖ ≤ (‖V_sc‖ / 2) * |θ| ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nonneg]
      have hsc : |s| * c ≤ |θ| ^ 2 / 2 := by
        have h1 : |s| * c ≤ 1 * (|θ| ^ 2 / 2) :=
          mul_le_mul (hs_le.trans hθ) hc_le hc_nonneg (by positivity)
        linarith
      calc |s| * c * ‖V_sc‖ ≤ (|θ| ^ 2 / 2) * ‖V_sc‖ :=
            mul_le_mul_of_nonneg_right hsc (norm_nonneg _)
        _ = (‖V_sc‖ / 2) * |θ| ^ 2 := by ring
    have hbVc2 : ‖c ^ 2 • V_c2‖ ≤ (‖V_c2‖ / 4) * |θ| ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hc_nonneg]
      have hc2 : c ^ 2 ≤ |θ| ^ 2 / 4 := by
        have hsq := pow_le_pow_left₀ hc_nonneg hc_le 2
        have h1 : (|θ| ^ 2 / 2) ^ 2 = |θ| ^ 4 / 4 := by ring
        linarith [show |θ| ^ 4 ≤ |θ| ^ 2 by nlinarith [sq_nonneg |θ|]]
      calc c ^ 2 * ‖V_c2‖ ≤ (|θ| ^ 2 / 4) * ‖V_c2‖ := mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
        _ = (‖V_c2‖ / 4) * |θ| ^ 2 := by ring
    dsimp [Z]
    linarith
  let Mz := ‖V_c‖ / 2 + ‖V_s2‖ + ‖V_sc‖ / 2 + ‖V_c2‖ / 4
  have hMz_nonneg : 0 ≤ Mz := by positivity
  rw [hdiff, innerMulCommTaylorConst_def]
  have h1 : |(s ^ 2 - θ ^ 2) * ((U₁ * Λ_B * U₁ * Λ_B).trace +
      2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace)| ≤
      (|(U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace| / 3) * |θ| ^ 3 := by
    rw [abs_mul]
    have hs' : |s ^ 2 - θ ^ 2| ≤ |θ| ^ 3 / 3 := by
      dsimp [s]; linarith [abs_sin_sq_sub_sq_le θ]
    exact (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)).trans_eq (by ring)
  have h2 : |(2 * c - θ ^ 2) * (Λ_A * Λ_B * V_c * Λ_B).trace| ≤
      (|(Λ_A * Λ_B * V_c * Λ_B).trace| / 12) * |θ| ^ 3 := by
    rw [abs_mul]
    have hc' : |2 * c - θ ^ 2| ≤ |θ| ^ 3 / 12 := by
      dsimp [c]; linarith [abs_two_mul_one_sub_cos_sub_sq_le θ]
    exact (mul_le_mul_of_nonneg_right hc' (abs_nonneg _)).trans_eq (by ring)
  have h3a : |2 * (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace)| ≤
      |(Λ_A * Λ_B * V_sc * Λ_B).trace| * |θ| ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_nonneg hc_nonneg]
    have hsc3 : 2 * (|s| * c) ≤ |θ| ^ 3 := by
      have hm := mul_le_mul hs_le hc_le hc_nonneg (abs_nonneg θ)
      linarith
    calc 2 * (|s| * c * |(Λ_A * Λ_B * V_sc * Λ_B).trace|)
        = (2 * (|s| * c)) * |(Λ_A * Λ_B * V_sc * Λ_B).trace| := by ring
      _ ≤ |θ| ^ 3 * |(Λ_A * Λ_B * V_sc * Λ_B).trace| := by gcongr
      _ = |(Λ_A * Λ_B * V_sc * Λ_B).trace| * |θ| ^ 3 := mul_comm _ _
  have h3b : |2 * (c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace)| ≤
      (|(Λ_A * Λ_B * V_c2 * Λ_B).trace| / 2) * |θ| ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_nonneg hc_nonneg]
    have hc2 : 2 * c ^ 2 ≤ |θ| ^ 3 / 2 := by
      have hsq := pow_le_pow_left₀ hc_nonneg hc_le 2
      have h1 : (|θ| ^ 2 / 2) ^ 2 = |θ| ^ 4 / 4 := by ring
      linarith
    calc 2 * (c ^ 2 * |(Λ_A * Λ_B * V_c2 * Λ_B).trace|)
        = (2 * c ^ 2) * |(Λ_A * Λ_B * V_c2 * Λ_B).trace| := by ring
      _ ≤ (|θ| ^ 3 / 2) * |(Λ_A * Λ_B * V_c2 * Λ_B).trace| := by gcongr
      _ = (|(Λ_A * Λ_B * V_c2 * Λ_B).trace| / 2) * |θ| ^ 3 := by ring
  have h4 : |2 * ((s • U₁) * Λ_B * Z * Λ_B).trace| ≤
      (2 * ‖U₁‖ * ‖Λ_B‖ ^ 2 * Mz) * |θ| ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have htr : |((s • U₁) * Λ_B * Z * Λ_B).trace| ≤ ‖s • U₁‖ * ‖Λ_B‖ * ‖Z‖ * ‖Λ_B‖ := by
      have hm := abs_trace_prod_le ((s • U₁) * Λ_B * Z) Λ_B
      have hm1 := Matrix.frobenius_norm_mul ((s • U₁) * Λ_B) Z
      have hm2 := Matrix.frobenius_norm_mul (s • U₁) Λ_B
      have h1n : ‖(s • U₁) * Λ_B * Z‖ ≤ ‖s • U₁‖ * ‖Λ_B‖ * ‖Z‖ :=
        hm1.trans (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _))
      exact hm.trans (mul_le_mul_of_nonneg_right h1n (norm_nonneg _))
    have hsm : ‖s • U₁‖ ≤ |θ| * ‖U₁‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
    have hmul : ‖s • U₁‖ * ‖Λ_B‖ * ‖Z‖ * ‖Λ_B‖ ≤
        (|θ| * ‖U₁‖) * ‖Λ_B‖ * (Mz * |θ| ^ 2) * ‖Λ_B‖ := by
      gcongr
    have heq4 : 2 * ((|θ| * ‖U₁‖) * ‖Λ_B‖ * (Mz * |θ| ^ 2) * ‖Λ_B‖) =
        (2 * ‖U₁‖ * ‖Λ_B‖ ^ 2 * Mz) * |θ| ^ 3 := by ring
    linarith
  have h5 : |(Z * Λ_B * Z * Λ_B).trace| ≤ (Mz ^ 2 * ‖Λ_B‖ ^ 2) * |θ| ^ 3 := by
    have htr : |(Z * Λ_B * Z * Λ_B).trace| ≤ ‖Z‖ * ‖Λ_B‖ * ‖Z‖ * ‖Λ_B‖ := by
      have hm := abs_trace_prod_le (Z * Λ_B * Z) Λ_B
      have hm1 := Matrix.frobenius_norm_mul (Z * Λ_B) Z
      have hm2 := Matrix.frobenius_norm_mul Z Λ_B
      have h1n : ‖Z * Λ_B * Z‖ ≤ ‖Z‖ * ‖Λ_B‖ * ‖Z‖ :=
        hm1.trans (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _))
      exact hm.trans (mul_le_mul_of_nonneg_right h1n (norm_nonneg _))
    have hle : ‖Z‖ * ‖Λ_B‖ * ‖Z‖ * ‖Λ_B‖ ≤ (Mz * |θ| ^ 2) * ‖Λ_B‖ * (Mz * |θ| ^ 2) * ‖Λ_B‖ := by
      gcongr
    have h4e : (Mz * |θ| ^ 2) * ‖Λ_B‖ * (Mz * |θ| ^ 2) * ‖Λ_B‖ =
        (Mz ^ 2 * ‖Λ_B‖ ^ 2) * |θ| ^ 4 := by ring
    have h4b : (Mz ^ 2 * ‖Λ_B‖ ^ 2) * |θ| ^ 4 ≤ (Mz ^ 2 * ‖Λ_B‖ ^ 2) * |θ| ^ 3 :=
      mul_le_mul_of_nonneg_left hθ4_le (by positivity)
    linarith
  have hR3 : |R3| ≤ (|(Λ_A * Λ_B * V_sc * Λ_B).trace| + |(Λ_A * Λ_B * V_c2 * Λ_B).trace| / 2 +
      2 * ‖U₁‖ * ‖Λ_B‖ ^ 2 * Mz + Mz ^ 2 * ‖Λ_B‖ ^ 2) * |θ| ^ 3 := by
    dsimp [R3]
    have ha1 := abs_add_le
      (2 * (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace + c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace) +
        2 * ((s • U₁) * Λ_B * Z * Λ_B).trace)
      ((Z * Λ_B * Z * Λ_B).trace)
    have ha2 := abs_add_le
      (2 * (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace + c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace))
      (2 * ((s • U₁) * Λ_B * Z * Λ_B).trace)
    have ha3 := abs_add_le (2 * (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace))
      (2 * (c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace))
    have heq : 2 * (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace +
        c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace) =
        2 * (s * c * (Λ_A * Λ_B * V_sc * Λ_B).trace) +
          2 * (c ^ 2 * (Λ_A * Λ_B * V_c2 * Λ_B).trace) := by ring
    rw [heq] at ha1 ha2 ⊢
    linarith [ha1, ha2, ha3]
  have ha_top := abs_add_le
    ((s ^ 2 - θ ^ 2) * ((U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace) +
      (2 * c - θ ^ 2) * (Λ_A * Λ_B * V_c * Λ_B).trace)
    R3
  have ha_mid := abs_add_le
    ((s ^ 2 - θ ^ 2) * ((U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace))
    ((2 * c - θ ^ 2) * (Λ_A * Λ_B * V_c * Λ_B).trace)
  change _ ≤
    (|(U₁ * Λ_B * U₁ * Λ_B).trace + 2 * (Λ_A * Λ_B * V_s2 * Λ_B).trace| / 3 +
      |(Λ_A * Λ_B * V_c * Λ_B).trace| / 12 +
      |(Λ_A * Λ_B * V_sc * Λ_B).trace| + |(Λ_A * Λ_B * V_c2 * Λ_B).trace| / 2 +
      2 * ‖U₁‖ * ‖Λ_B‖ ^ 2 * Mz + Mz ^ 2 * ‖Λ_B‖ ^ 2) * |θ| ^ 3
  linarith

/-- Explicit `θ`-independent `O(|θ| ^ 3)` remainder constant for the small-angle Taylor expansion
of `d_C(A, B) ^ 2` in Lemma 3.4, depending only on `K`, `Λ_A`, and `Λ_B`. -/
def commutatorDistTaylorConst (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let Cn : ℝ :=
    |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| / 12 +
      |(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| / 3 +
      |(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| / 2 +
      |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| / 4
  2 * Cn + 2 * innerMulCommTaylorConst K Λ_A Λ_B

/-- Unfolding equation for `commutatorDistTaylorConst`. -/
theorem commutatorDistTaylorConst_def (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) :
    commutatorDistTaylorConst K Λ_A Λ_B =
      let Cn : ℝ :=
        |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| / 12 +
          |(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| / 3 +
          |(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| / 2 +
          |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| / 4
      2 * Cn + 2 * innerMulCommTaylorConst K Λ_A Λ_B :=
  (rfl)

/-- Nonnegativity of `commutatorDistTaylorConst`. -/
theorem commutatorDistTaylorConst_nonneg (K Λ_A Λ_B : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ commutatorDistTaylorConst K Λ_A Λ_B := by
  rw [commutatorDistTaylorConst_def]
  have hi := innerMulCommTaylorConst_nonneg K Λ_A Λ_B
  dsimp only
  positivity

/-- **Lemma 3.4 (Taylor expansion)**: `d_C(A, B) ^ 2` equals
`C(K, Λ_A, Λ_B) * θ ^ 2` up to an explicit `θ`-independent `O(|θ| ^ 3)` error bound with constant
`commutatorDistTaylorConst K Λ_A Λ_B` for `|θ| ≤ 1`. -/
theorem commutatorDist_sq_taylor_theta_sq {dA dB : Fin 3 → ℝ} {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ} (hθ : |θ| ≤ 1)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
    {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAspec : A = QA.1ᵀ * Matrix.diagonal dA * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal dB * QB.1) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    |commutatorDist A B ^ 2 - commutatorNormConst K Λ_A Λ_B * θ ^ 2| ≤
      commutatorDistTaylorConst K Λ_A Λ_B * |θ| ^ 3 := by
  intro Λ_A Λ_B K
  have hAs : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hAspec]
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hBs : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hBspec]
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hn := norm_mul_sq_taylor hk QA QB hθ hR hAspec hBspec
  have hi := inner_mul_comm_taylor (dA := dA) (dB := dB) hk QA QB hθ hR
  let Cn : ℝ :=
    |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2).trace| / 12 +
      |(Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace| / 3 +
      |(Λ_A ^ 2 * K * Λ_B ^ 2 * K ^ 2).trace + (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * Kᵀ).trace| / 2 +
      |(Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 * K ^ 2).trace| / 4
  rw [commutatorDist_sq_eq_two_mul_norm_sq_sub_inner hAs hBs, commutatorDistTaylorConst_def]
  let A₀ := QA.1ᵀ * Λ_A * QA.1
  let B₀ := QB.1ᵀ * Λ_B * QB.1
  have hAB : A = A₀ ∧ B = B₀ := ⟨hAspec, hBspec⟩
  let tn := (Λ_A ^ 2 * K ^ 2 * Λ_B ^ 2 - Λ_A ^ 2 * K * Λ_B ^ 2 * K).trace
  let Cinner := 2 * (K * Λ_A * Λ_B * K * Λ_A * Λ_B + K ^ 2 * Λ_A ^ 2 * Λ_B ^ 2 -
    K * Λ_A * K * Λ_A * Λ_B ^ 2 - K * Λ_B * K * Λ_B * Λ_A ^ 2).trace
  have hconst : commutatorNormConst K Λ_A Λ_B = 2 * tn - 2 * Cinner := by
    rw [commutatorNormConst_def]
    dsimp [tn, Cinner]
    ring
  have hsplit : (2 * ‖A₀ * B₀‖ ^ 2 - 2 * ⟪A₀ * B₀, B₀ * A₀⟫_ℝ) -
      commutatorNormConst K Λ_A Λ_B * θ ^ 2 =
      2 * (‖A₀ * B₀‖ ^ 2 - ((Λ_A ^ 2 * Λ_B ^ 2).trace + tn * θ ^ 2)) -
        2 * (⟪A₀ * B₀, B₀ * A₀⟫_ℝ - ((Λ_A ^ 2 * Λ_B ^ 2).trace + Cinner * θ ^ 2)) := by
    rw [hconst]; ring
  have hbound := abs_sub
    (2 * (‖A₀ * B₀‖ ^ 2 - ((Λ_A ^ 2 * Λ_B ^ 2).trace + tn * θ ^ 2)))
    (2 * (⟪A₀ * B₀, B₀ * A₀⟫_ℝ - ((Λ_A ^ 2 * Λ_B ^ 2).trace + Cinner * θ ^ 2)))
  rw [hAB.1, hAB.2] at hn ⊢
  change |(2 * ‖A₀ * B₀‖ ^ 2 - 2 * ⟪A₀ * B₀, B₀ * A₀⟫_ℝ) - commutatorNormConst K Λ_A Λ_B * θ ^ 2| ≤
    (2 * Cn + 2 * innerMulCommTaylorConst K Λ_A Λ_B) * |θ| ^ 3
  rw [hsplit]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hbound
  have hn' : |‖A₀ * B₀‖ ^ 2 - ((Λ_A ^ 2 * Λ_B ^ 2).trace + tn * θ ^ 2)| ≤ Cn * |θ| ^ 3 := hn
  have hi' : |⟪A₀ * B₀, B₀ * A₀⟫_ℝ - ((Λ_A ^ 2 * Λ_B ^ 2).trace + Cinner * θ ^ 2)| ≤
      innerMulCommTaylorConst K Λ_A Λ_B * |θ| ^ 3 :=
    hi
  linarith

/-! ### Normalizing matrix `N(A, B)` and Lemma 3.5 -/

/-- The `3 × 3` diagonal normalizing matrix `N(A, B)` of Lemma 3.5 (eqs. 21a–c). -/
def normMatrixN {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![2 * (orderedEigenvalues hA 1 - orderedEigenvalues hA 2) ^ 2 *
        (orderedEigenvalues hB 1 - orderedEigenvalues hB 2) ^ 2,
      2 * (orderedEigenvalues hA 0 - orderedEigenvalues hA 2) ^ 2 *
        (orderedEigenvalues hB 0 - orderedEigenvalues hB 2) ^ 2,
      2 * (orderedEigenvalues hA 0 - orderedEigenvalues hA 1) ^ 2 *
        (orderedEigenvalues hB 0 - orderedEigenvalues hB 1) ^ 2]

/-- Unfolding equation for `normMatrixN`. -/
theorem normMatrixN_def {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixN hA hB =
      Matrix.diagonal
        ![2 * (orderedEigenvalues hA 1 - orderedEigenvalues hA 2) ^ 2 *
            (orderedEigenvalues hB 1 - orderedEigenvalues hB 2) ^ 2,
          2 * (orderedEigenvalues hA 0 - orderedEigenvalues hA 2) ^ 2 *
            (orderedEigenvalues hB 0 - orderedEigenvalues hB 2) ^ 2,
          2 * (orderedEigenvalues hA 0 - orderedEigenvalues hA 1) ^ 2 *
            (orderedEigenvalues hB 0 - orderedEigenvalues hB 1) ^ 2] :=
  (rfl)

/-- Entry `(0, 0)` (`N_{11}`) of `normMatrixN` (eq. 21a). -/
@[simp]
theorem normMatrixN_apply_zero {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixN hA hB 0 0 =
      2 * (orderedEigenvalues hA 1 - orderedEigenvalues hA 2) ^ 2 *
        (orderedEigenvalues hB 1 - orderedEigenvalues hB 2) ^ 2 := (rfl)

/-- Entry `(1, 1)` (`N_{22}`) of `normMatrixN` (eq. 21b). -/
@[simp]
theorem normMatrixN_apply_one {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixN hA hB 1 1 =
      2 * (orderedEigenvalues hA 0 - orderedEigenvalues hA 2) ^ 2 *
        (orderedEigenvalues hB 0 - orderedEigenvalues hB 2) ^ 2 := (rfl)

/-- Entry `(2, 2)` (`N_{33}`) of `normMatrixN` (eq. 21c). -/
@[simp]
theorem normMatrixN_apply_two {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixN hA hB 2 2 =
      2 * (orderedEigenvalues hA 0 - orderedEigenvalues hA 1) ^ 2 *
        (orderedEigenvalues hB 0 - orderedEigenvalues hB 1) ^ 2 := (rfl)

/-- Off-diagonal entries of `normMatrixN` vanish. -/
@[simp]
theorem normMatrixN_apply_of_ne {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {i j : Fin 3} (hij : i ≠ j) :
    normMatrixN hA hB i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- `normMatrixN` is symmetric in `(A, B)`. -/
theorem normMatrixN_comm {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixN hA hB = normMatrixN hB hA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `normMatrixN hA hB` is diagonal. -/
theorem isDiag_normMatrixN {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (normMatrixN hA hB).IsDiag :=
  Matrix.isDiag_diagonal _

/-- Every diagonal entry of `normMatrixN hA hB` is nonnegative. -/
theorem normMatrixN_diag_nonneg {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin 3) :
    0 ≤ normMatrixN hA hB i i := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, normMatrixN_apply_zero]; positivity
  · simp only [Fin.mk_one, Fin.isValue, normMatrixN_apply_one]; positivity
  · simp only [Fin.reduceFinMk, Fin.isValue, normMatrixN_apply_two]; positivity

/-- `normMatrixN hA hB` is positive semidefinite (`0 ≤ vᵀ N(A, B) v`). -/
theorem dotProduct_mulVec_normMatrixN_nonneg {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (normMatrixN hA hB *ᵥ v) := by
  have hquad : v ⬝ᵥ (normMatrixN hA hB *ᵥ v) = ∑ i : Fin 3, normMatrixN hA hB i i * v i ^ 2 := by
    simp [normMatrixN_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  rw [hquad]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (normMatrixN_diag_nonneg hA hB i) (sq_nonneg _)

/-- `normMatrixN hA hB` is real symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_normMatrixN {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (normMatrixN hA hB).IsHermitian := by
  rw [normMatrixN_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.diagonal_transpose _

/-- Strict positivity `0 < N(A, B)_{ii}` when `A` and `B` have distinct eigenvalues (eqs. 21a–c). -/
theorem normMatrixN_diag_pos_of_strictAnti {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀) (hsB : StrictAnti hB.eigenvalues₀)
    (i : Fin 3) :
    0 < normMatrixN hA hB i i := by
  have hA' := (strictAnti_orderedEigenvalues_iff hA).mpr hsA
  have hB' := (strictAnti_orderedEigenvalues_iff hB).mpr hsB
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, normMatrixN_apply_zero, gt_iff_lt]
    have ha : 0 < orderedEigenvalues hA 1 - orderedEigenvalues hA 2 :=
      sub_pos.mpr (hA' (by decide))
    have hb : 0 < orderedEigenvalues hB 1 - orderedEigenvalues hB 2 :=
      sub_pos.mpr (hB' (by decide))
    positivity
  · simp only [Fin.mk_one, Fin.isValue, normMatrixN_apply_one, gt_iff_lt]
    have ha : 0 < orderedEigenvalues hA 0 - orderedEigenvalues hA 2 :=
      sub_pos.mpr (hA' (by decide))
    have hb : 0 < orderedEigenvalues hB 0 - orderedEigenvalues hB 2 :=
      sub_pos.mpr (hB' (by decide))
    positivity
  · simp only [Fin.reduceFinMk, Fin.isValue, normMatrixN_apply_two, gt_iff_lt]
    have ha : 0 < orderedEigenvalues hA 0 - orderedEigenvalues hA 1 :=
      sub_pos.mpr (hA' (by decide))
    have hb : 0 < orderedEigenvalues hB 0 - orderedEigenvalues hB 1 :=
      sub_pos.mpr (hB' (by decide))
    positivity

/-- **Lemma 3.5 (quadratic-form identity)**:
`C(K, Λ_A, Λ_B) = kᵀ N(A, B) k`. -/
theorem commutatorNormConst_eq_quadForm_normMatrixN {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin 3 → ℝ) :
    let Λ_A := Matrix.diagonal (orderedEigenvalues hA)
    let Λ_B := Matrix.diagonal (orderedEigenvalues hB)
    let K := TauCeti.crossProductMatrix ℝ k
    commutatorNormConst K Λ_A Λ_B = k ⬝ᵥ (normMatrixN hA hB *ᵥ k) := by
  intro Λ_A Λ_B K
  simp only [K, Λ_A, Λ_B, commutatorNormConst_def, normMatrixN_def, sq,
    TauCeti.crossProductMatrix_apply, Matrix.trace_fin_three, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, dotProduct, Matrix.mulVec_diagonal]
  simp
  ring

/-- **Rayleigh quotient bounds for `normMatrixN` (Lemma 3.5, eq. 22)**
for unit `k` (`k ⬝ᵥ k = 1`). -/
theorem rayleigh_bounds_normMatrixN {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ normMatrixN hA hB i i) ≤
      k ⬝ᵥ (normMatrixN hA hB *ᵥ k) ∧
    k ⬝ᵥ (normMatrixN hA hB *ᵥ k) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ normMatrixN hA hB i i) := by
  let m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ normMatrixN hA hB i i)
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ normMatrixN hA hB i i)
  have hquad : k ⬝ᵥ (normMatrixN hA hB *ᵥ k) = ∑ i : Fin 3, normMatrixN hA hB i i * k i ^ 2 := by
    simp [normMatrixN_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  have hksq : ∑ i : Fin 3, k i ^ 2 = 1 := by simpa [dotProduct, sq] using hk
  rw [hquad]
  refine ⟨?_, ?_⟩
  · calc m = ∑ i : Fin 3, m * k i ^ 2 := by rw [← Finset.mul_sum, hksq, mul_one]
      _ ≤ ∑ i : Fin 3, normMatrixN hA hB i i * k i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (Finset.inf'_le (fun j ↦ normMatrixN hA hB j j) (Finset.mem_univ i)) (sq_nonneg _)
  · calc ∑ i : Fin 3, normMatrixN hA hB i i * k i ^ 2 ≤ ∑ i : Fin 3, M * k i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j ↦ normMatrixN hA hB j j) (Finset.mem_univ i)) (sq_nonneg _)
      _ = M := by rw [← Finset.mul_sum, hksq, mul_one]

/-- Strict positivity `0 < kᵀ N(A, B) k` for unit `k` when `A` and `B` have strictly decreasing
eigenvalues (Lemma 3.5). -/
theorem quadForm_normMatrixN_pos_of_strictAnti {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀)
    (hsB : StrictAnti hB.eigenvalues₀) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    0 < k ⬝ᵥ (normMatrixN hA hB *ᵥ k) :=
  ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    normMatrixN_diag_pos_of_strictAnti hA hB hsA hsB i).trans_le
    (rayleigh_bounds_normMatrixN hA hB hk).1

/-- **Lemma 3.4 (normalized `d_R ^ 2` form, eq. 19)**: for `3 × 3`
symmetric `A, B` with strictly decreasing eigenvalues, `|θ| ≤ 1`, and `Q_A Q_Bᵀ = exp(θ K)`
(`k ⬝ᵥ k = 1`), `C(K, Λ_A, Λ_B) > 0` and `|d_R(Q_A, Q_B) ^ 2 - d_C(A, B) ^ 2 / C(K, Λ_A, Λ_B)|`
is bounded by `(commutatorDistTaylorConst K Λ_A Λ_B / C(K, Λ_A, Λ_B)) * |θ| ^ 3`, with explicit
`θ`-independent error constant. -/
theorem riemannianDistSO3_sq_approx_commutatorDist {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀)
    (hsB : StrictAnti hB.eigenvalues₀) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ} (hθ : |θ| ≤ 1)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
    (hAspec : A = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1) :
    let Λ_A := Matrix.diagonal (orderedEigenvalues hA)
    let Λ_B := Matrix.diagonal (orderedEigenvalues hB)
    let K := TauCeti.crossProductMatrix ℝ k
    let c₀ := commutatorNormConst K Λ_A Λ_B
    0 < c₀ ∧
      |riemannianDistSO3 QA QB ^ 2 - commutatorDist A B ^ 2 / c₀| ≤
        (commutatorDistTaylorConst K Λ_A Λ_B / c₀) * |θ| ^ 3 := by
  intro Λ_A Λ_B K c₀
  have hc₀_eq : c₀ = k ⬝ᵥ (normMatrixN hA hB *ᵥ k) :=
    commutatorNormConst_eq_quadForm_normMatrixN hA hB k
  have hc₀_pos : 0 < c₀ := hc₀_eq ▸ quadForm_normMatrixN_pos_of_strictAnti hA hB hsA hsB hk
  refine ⟨hc₀_pos, ?_⟩
  have htaylor := commutatorDist_sq_taylor_theta_sq hk QA QB hθ hR hAspec hBspec
  have hdR : riemannianDistSO3 QA QB ^ 2 = θ ^ 2 := by
    rw [riemannianDistSO3_eq_abs_of_exp_smul_crossProductMatrix hk
      (hθ.trans (by linarith [Real.two_le_pi])) hR, sq_abs]
  rw [hdR]
  have hrew : θ ^ 2 - commutatorDist A B ^ 2 / c₀ =
      -(commutatorDist A B ^ 2 - c₀ * θ ^ 2) / c₀ := by
    have hne : c₀ ≠ 0 := hc₀_pos.ne'
    field_simp; ring
  rw [hrew, abs_div, abs_neg, abs_of_pos hc₀_pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right htaylor hc₀_pos.le

/-- **Uniform-in-`θ` Lemma 3.4**: for fixed strictly decreasing spectra `dA, dB` and unit rotation
axis `k`, `C(K, Λ_A, Λ_B) > 0` and there exists a single `θ`-independent constant `C ≥ 0` bounding
the `O(|θ| ^ 3)` commutator approximation error uniformly over all `QA, QB ∈ SO(3)` and `|θ| ≤ 1`
with `QA * QBᵀ = exp(θ • K)`. -/
theorem riemannianDistSO3_sq_approx_commutatorDist_uniform {dA dB : Fin 3 → ℝ}
    (hdA : StrictAnti dA) (hdB : StrictAnti dB) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    let c₀ := commutatorNormConst K Λ_A Λ_B
    0 < c₀ ∧
      ∃ C ≥ 0, ∀ (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ},
        |θ| ≤ 1 →
        QA.1 * QB.1ᵀ = NormedSpace.exp (θ • K) →
        ∀ {A B : Matrix (Fin 3) (Fin 3) ℝ}, A.IsHermitian → B.IsHermitian →
          A = QA.1ᵀ * Λ_A * QA.1 → B = QB.1ᵀ * Λ_B * QB.1 →
          |riemannianDistSO3 QA QB ^ 2 - commutatorDist A B ^ 2 / c₀| ≤ C * |θ| ^ 3 := by
  intro Λ_A Λ_B K c₀
  let hA₀ := isHermitian_diagonal_real dA
  let hB₀ := isHermitian_diagonal_real dB
  have heigA₀ : orderedEigenvalues hA₀ = dA := orderedEigenvalues_diagonal_of_antitone hdA.antitone
  have heigB₀ : orderedEigenvalues hB₀ = dB := orderedEigenvalues_diagonal_of_antitone hdB.antitone
  have hsA₀ : StrictAnti hA₀.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hA₀, heigA₀]; exact hdA
  have hsB₀ : StrictAnti hB₀.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hB₀, heigB₀]; exact hdB
  have hc₀_pos : 0 < c₀ := by
    have htr : c₀ = k ⬝ᵥ (normMatrixN hA₀ hB₀ *ᵥ k) := by
      simpa only [heigA₀, heigB₀] using commutatorNormConst_eq_quadForm_normMatrixN hA₀ hB₀ k
    exact htr ▸ quadForm_normMatrixN_pos_of_strictAnti hA₀ hB₀ hsA₀ hsB₀ hk
  refine ⟨hc₀_pos, commutatorDistTaylorConst K Λ_A Λ_B / c₀,
    div_nonneg (commutatorDistTaylorConst_nonneg K Λ_A Λ_B) hc₀_pos.le, ?_⟩
  intro QA QB θ hθ hR A B hA hB hAspec hBspec
  have heig_of {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsHermitian)
      (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {d : Fin 3 → ℝ} (hd : Antitone d)
      (hspec : M = Q.1ᵀ * Matrix.diagonal d * Q.1) : orderedEigenvalues hM = d := by
    have hQQ : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2.1
    have hconj : Q.1 * M * Q.1ᵀ = Matrix.diagonal d := by
      rw [hspec]
      calc
        Q.1 * (Q.1ᵀ * Matrix.diagonal d * Q.1) * Q.1ᵀ =
            (Q.1 * Q.1ᵀ) * Matrix.diagonal d * (Q.1 * Q.1ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    have he0 := (exists_orthogonal_conj_eq_iff_eigenvalues₀_eq hM
      (isHermitian_diagonal_real d)).mp ⟨Q.1, Q.2.1, hconj⟩
    have hord : orderedEigenvalues hM = orderedEigenvalues (isHermitian_diagonal_real d) := by
      ext i; rw [orderedEigenvalues_def, orderedEigenvalues_def, he0]
    exact hord.trans (orderedEigenvalues_diagonal_of_antitone hd)
  have heigA : orderedEigenvalues hA = dA := heig_of hA QA hdA.antitone hAspec
  have heigB : orderedEigenvalues hB = dB := heig_of hB QB hdB.antitone hBspec
  have hsA : StrictAnti hA.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hA, heigA]; exact hdA
  have hsB : StrictAnti hB.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hB, heigB]; exact hdB
  have hAspec' : A = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1 := by rwa [heigA]
  have hBspec' : B = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1 := by rwa [heigB]
  have hmain := (riemannianDistSO3_sq_approx_commutatorDist hA hB hsA hsB hk QA QB hθ hR
    hAspec' hBspec').2
  simpa only [heigA, heigB] using hmain

/-- **Asymptotic (`O(θ³)`) form of Lemma 3.4**: `d_R(Q_A, Q_B)^2 - d_C(A, B)^2 / C = O(θ^3)`
as `θ → 0` without any explicit `|θ| ≤ 1` hypothesis. -/
theorem riemannianDistSO3_sq_approx_commutatorDist_isBigO {dA dB : Fin 3 → ℝ}
    (hdA : StrictAnti dA) (hdB : StrictAnti dB) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ θ, (A θ).IsHermitian) (hB : ∀ θ, (B θ).IsHermitian)
    (hR : Filter.Eventually
      (fun θ ↦ (QA θ).1 * (QB θ).1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
      (nhds (0 : ℝ)))
    (hAspec : Filter.Eventually
      (fun θ ↦ A θ = (QA θ).1ᵀ * Matrix.diagonal dA * (QA θ).1) (nhds (0 : ℝ)))
    (hBspec : Filter.Eventually
      (fun θ ↦ B θ = (QB θ).1ᵀ * Matrix.diagonal dB * (QB θ).1) (nhds (0 : ℝ))) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    let c₀ := commutatorNormConst K Λ_A Λ_B
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun θ ↦ riemannianDistSO3 (QA θ) (QB θ) ^ 2 - commutatorDist (A θ) (B θ) ^ 2 / c₀)
      (fun θ : ℝ ↦ θ ^ 3) := by
  intro Λ_A Λ_B K c₀
  obtain ⟨_, C, _, hC⟩ := riemannianDistSO3_sq_approx_commutatorDist_uniform hdA hdB hk
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  have hθ1 : Filter.Eventually (fun θ : ℝ ↦ |θ| ≤ 1) (nhds (0 : ℝ)) :=
    Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun {θ} hθ ↦ by
      rw [Real.dist_eq, sub_zero] at hθ; exact hθ.le⟩
  filter_upwards [hθ1, hR, hAspec, hBspec] with θ hθ hRθ hAθ hBθ
  simpa only [Real.norm_eq_abs, abs_pow] using
    hC (QA θ) (QB θ) hθ hRθ (hA θ) (hB θ) hAθ hBθ

/-! ### Practical eigenvalue-only angle estimators `d_{E,θ}` and `d_{C,θ}` -/

/-- Maximum absolute diagonal entry `max_i |M(A, B)_{ii}|` of `normMatrixM`. -/
def maxAbsNormM {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ |normMatrixM hA hB i i|

/-- Minimum absolute diagonal entry `min_i |M(A, B)_{ii}|` of `normMatrixM`. -/
def minAbsNormM {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin 3 ↦ |normMatrixM hA hB i i|

/-- Practical lower-bound angle estimator `d_{E,θ}^{LB}(A, B)` (Section 3.3.1 & Section 4,
line 679), incorporating the repaired factor `2` from Lemma 3.1. -/
def approxDistDELB {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : ℝ :=
  Real.sqrt (minAbsDE hA hB / (2 * maxAbsNormM hA hB))

/-- Practical upper-bound angle estimator `d_{E,θ}^{UB}(A, B)`. -/
def approxDistDEUB {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : ℝ :=
  Real.sqrt (minAbsDE hA hB / (2 * minAbsNormM hA hB))

/-- Maximum diagonal entry `max_i N(A, B)_{ii}` of `normMatrixN`. -/
def maxNormN {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ normMatrixN hA hB i i

/-- Minimum diagonal entry `min_i N(A, B)_{ii}` of `normMatrixN`. -/
def minNormN {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin 3 ↦ normMatrixN hA hB i i

/-- Practical lower-bound commutator angle estimator `d_{C,θ}^{LB}(A, B)` (Section 3.3.2 &
Section 4, lines 494 & 679). -/
def approxDistDCLB (A B : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : ℝ :=
  commutatorDist A B / Real.sqrt (maxNormN hA hB)

/-- Practical upper-bound commutator angle estimator `d_{C,θ}^{UB}(A, B)`. -/
def approxDistDCUB (A B : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : ℝ :=
  commutatorDist A B / Real.sqrt (minNormN hA hB)

/-- Nonnegativity of `approxDistDELB` and `approxDistDEUB`. -/
theorem approxDistDE_nonneg {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    0 ≤ approxDistDELB hA hB ∧ 0 ≤ approxDistDEUB hA hB :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

/-- Nonnegativity of `approxDistDCLB` and `approxDistDCUB`. -/
theorem approxDistDC_nonneg {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    0 ≤ approxDistDCLB A B hA hB ∧ 0 ≤ approxDistDCUB A B hA hB :=
  ⟨div_nonneg (commutatorDist_nonneg A B) (Real.sqrt_nonneg _),
    div_nonneg (commutatorDist_nonneg A B) (Real.sqrt_nonneg _)⟩

/-- Symmetry of `approxDistDELB` and `approxDistDEUB` in `(A, B)`. -/
theorem approxDistDE_comm {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    approxDistDELB hA hB = approxDistDELB hB hA ∧
      approxDistDEUB hA hB = approxDistDEUB hB hA := by
  have hm : normMatrixM hA hB = normMatrixM hB hA := normMatrixM_comm hA hB
  simp [approxDistDELB, approxDistDEUB, maxAbsNormM, minAbsNormM, dEPlus_comm hA hB, hm]

/-- Symmetry of `approxDistDCLB` and `approxDistDCUB` in `(A, B)`. -/
theorem approxDistDC_comm {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    approxDistDCLB A B hA hB = approxDistDCLB B A hB hA ∧
      approxDistDCUB A B hA hB = approxDistDCUB B A hB hA := by
  have hn : normMatrixN hA hB = normMatrixN hB hA := normMatrixN_comm hA hB
  simp [approxDistDCLB, approxDistDCUB, maxNormN, minNormN, commutatorDist_comm A B, hn]

/-- Rayleigh sandwiching of the normalized `d_E` angle ratio between `approxDistDELB` and
`approxDistDEUB` for any unit axis `k` and strictly decreasing eigenvalues. -/
theorem approxDistDE_rayleigh_sandwich {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀)
    (hsB : StrictAnti hB.eigenvalues₀) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    approxDistDELB hA hB ≤
        Real.sqrt (minAbsDE hA hB / (2 * |k ⬝ᵥ (normMatrixM hA hB *ᵥ k)|)) ∧
      Real.sqrt (minAbsDE hA hB / (2 * |k ⬝ᵥ (normMatrixM hA hB *ᵥ k)|)) ≤
        approxDistDEUB hA hB := by
  have hneg := quadForm_normMatrixM_neg_of_strictAnti hA hB hsA hsB hk
  have hray := rayleigh_bounds_normMatrixM hA hB hk
  have hmin_pos : 0 < minAbsNormM hA hB :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      abs_pos.mpr (normMatrixM_diag_neg_of_strictAnti hA hB hsA hsB i).ne
  have hle_max : |k ⬝ᵥ (normMatrixM hA hB *ᵥ k)| ≤ maxAbsNormM hA hB := by
    rw [abs_of_neg hneg]
    have hinf_eq : -(Finset.univ.inf' Finset.univ_nonempty fun i ↦ normMatrixM hA hB i i) ≤
        maxAbsNormM hA hB := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        fun j : Fin 3 ↦ normMatrixM hA hB j j
      rw [hi, ← abs_of_neg (normMatrixM_diag_neg_of_strictAnti hA hB hsA hsB i)]
      exact Finset.le_sup' (fun j : Fin 3 ↦ |normMatrixM hA hB j j|) (Finset.mem_univ i)
    linarith [hray.1]
  have hmin_le : minAbsNormM hA hB ≤ |k ⬝ᵥ (normMatrixM hA hB *ᵥ k)| := by
    rw [abs_of_neg hneg]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun j : Fin 3 ↦ normMatrixM hA hB j j
    have h1 : minAbsNormM hA hB ≤ |normMatrixM hA hB i i| :=
      Finset.inf'_le (fun j : Fin 3 ↦ |normMatrixM hA hB j j|) (Finset.mem_univ i)
    rw [abs_of_neg (normMatrixM_diag_neg_of_strictAnti hA hB hsA hsB i)] at h1
    linarith [hray.2, hi]
  have hdE_nn : 0 ≤ minAbsDE hA hB := minAbsDE_nonneg hA hB
  have hq_pos : 0 < |k ⬝ᵥ (normMatrixM hA hB *ᵥ k)| := abs_pos.mpr hneg.ne
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · exact div_le_div_of_nonneg_left hdE_nn (by positivity) (by linarith)
  · exact div_le_div_of_nonneg_left hdE_nn (by positivity) (by linarith)

/-- Rayleigh sandwiching of the normalized `d_C` angle ratio between `approxDistDCLB` and
`approxDistDCUB` for any unit axis `k` and strictly decreasing eigenvalues. -/
theorem approxDistDC_rayleigh_sandwich {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀)
    (hsB : StrictAnti hB.eigenvalues₀) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    approxDistDCLB A B hA hB ≤
        commutatorDist A B / Real.sqrt (k ⬝ᵥ (normMatrixN hA hB *ᵥ k)) ∧
      commutatorDist A B / Real.sqrt (k ⬝ᵥ (normMatrixN hA hB *ᵥ k)) ≤
        approxDistDCUB A B hA hB := by
  have hpos := quadForm_normMatrixN_pos_of_strictAnti hA hB hsA hsB hk
  have hray := rayleigh_bounds_normMatrixN hA hB hk
  have hmin_pos : 0 < minNormN hA hB :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      normMatrixN_diag_pos_of_strictAnti hA hB hsA hsB i
  have hdC_nn : 0 ≤ commutatorDist A B := commutatorDist_nonneg A B
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_left hdC_nn (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hray.2)
  · exact div_le_div_of_nonneg_left hdC_nn (Real.sqrt_pos.mpr hmin_pos) (Real.sqrt_le_sqrt hray.1)

/-! ### Section 3.4: Rotational invariance and generator tensor transformation -/

/-- Orthogonal coordinate-system rotation `A' = Q_{Rot} A Q_{Rot}ᵀ` of an `n × n` real matrix by
`Q_{Rot} ∈ SO(n)` (`mptnumanalpaperv8.tex`, Section 3.4, line 499). -/
def rotateSymm {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Qrot.1 * A * Qrot.1ᵀ

/-- Unfolding equation for `rotateSymm`. -/
theorem rotateSymm_def {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    rotateSymm Qrot A = Qrot.1 * A * Qrot.1ᵀ :=
  (rfl)

/-- `rotateSymm` preserves real symmetry (`Matrix.IsHermitian`). -/
theorem IsHermitian.rotateSymm {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (Papers.arxiv_2502_13038.rotateSymm Qrot A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA ⊢
  simp [rotateSymm_def, Matrix.transpose_mul, hA, Matrix.mul_assoc]

/-- `rotateSymm` preserves the Frobenius norm: `‖rotateSymm Qrot A‖ = ‖A‖`. -/
@[simp]
theorem norm_rotateSymm {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖rotateSymm Qrot A‖ = ‖A‖ := by
  have hinv : Qrot.1ᵀ = (Qrot⁻¹).1 := rfl
  rw [rotateSymm_def, hinv, frobenius_norm_mul_specialOrthogonal,
    frobenius_norm_specialOrthogonal_mul]

/-- `rotateSymm` distributes over subtraction. -/
theorem rotateSymm_sub {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    rotateSymm Qrot (A - B) = rotateSymm Qrot A - rotateSymm Qrot B := by
  simp [rotateSymm_def, Matrix.mul_sub, Matrix.sub_mul]

/-- `rotateSymm` is a ring homomorphism with respect to matrix multiplication. -/
theorem rotateSymm_mul {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    rotateSymm Qrot (A * B) = rotateSymm Qrot A * rotateSymm Qrot B := by
  have hQtQ : Qrot.1ᵀ * Qrot.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Qrot.2.1
  calc
    Qrot.1 * (A * B) * Qrot.1ᵀ = Qrot.1 * A * (Qrot.1ᵀ * Qrot.1) * B * Qrot.1ᵀ := by
      rw [hQtQ, Matrix.mul_one, Matrix.mul_assoc Qrot.1 A B]
    _ = (Qrot.1 * A * Qrot.1ᵀ) * (Qrot.1 * B * Qrot.1ᵀ) := by simp only [Matrix.mul_assoc]

/-- `rotateSymm` commutes with `matrixCommutator`. -/
theorem rotateSymm_matrixCommutator {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    rotateSymm Qrot (matrixCommutator A B) =
      matrixCommutator (rotateSymm Qrot A) (rotateSymm Qrot B) := by
  rw [matrixCommutator_def, matrixCommutator_def, rotateSymm_sub, rotateSymm_mul, rotateSymm_mul]

/-- `rotateSymm` preserves `orderedEigenvalues`: `λ_i(Q_{Rot} A Q_{Rot}ᵀ) = λ_i(A)`. -/
theorem orderedEigenvalues_rotateSymm {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    orderedEigenvalues (IsHermitian.rotateSymm Qrot hA) = orderedEigenvalues hA := by
  have heq : (IsHermitian.rotateSymm Qrot hA).eigenvalues₀ = hA.eigenvalues₀ :=
    ((exists_orthogonal_conj_eq_iff_eigenvalues₀_eq hA (IsHermitian.rotateSymm Qrot hA)).mp
      ⟨Qrot.1, Qrot.2.1, rfl⟩).symm
  ext i
  simp [orderedEigenvalues_def, heq]

/-- `rotateSymm` preserves `HasStrictDecrEigenvalues`. -/
theorem HasStrictDecrEigenvalues.rotateSymm {n : ℕ}
    (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasStrictDecrEigenvalues A) :
    HasStrictDecrEigenvalues (Papers.arxiv_2502_13038.rotateSymm Qrot A) := by
  obtain ⟨hAh, hs⟩ := (hasStrictDecrEigenvalues_iff A).mp hA
  refine (hasStrictDecrEigenvalues_iff _).mpr ⟨IsHermitian.rotateSymm Qrot hAh, ?_⟩
  rw [← strictAnti_orderedEigenvalues_iff (IsHermitian.rotateSymm Qrot hAh),
    orderedEigenvalues_rotateSymm]
  exact (strictAnti_orderedEigenvalues_iff hAh).mpr hs

/-- Spectral decomposition of `rotateSymm Qrot A` via `QA * Qrot⁻¹`. -/
theorem rotateSymm_spectral {n : ℕ} (Qrot QA : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (d : Fin n → ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAspec : A = QA.1ᵀ * Matrix.diagonal d * QA.1) :
    rotateSymm Qrot A = (QA * Qrot⁻¹).1ᵀ * Matrix.diagonal d * (QA * Qrot⁻¹).1 := by
  have hinv : (Qrot⁻¹ : Matrix.specialOrthogonalGroup (Fin n) ℝ).1 = Qrot.1ᵀ := rfl
  rw [rotateSymm_def, hAspec]
  simp [Submonoid.coe_mul, hinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Rotational invariance of `distinctSymmProdDist`** under simultaneous coordinate rotation
`rotateSymm Qrot` when `d₂` is bi-invariant on `SO(n)` (covering `riemannianDistSO3` and
`chordalDistSOn`). -/
theorem distinctSymmProdDist_rotateSymm {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hl : ∀ U P Q, d₂ (U * P) (U * Q) = d₂ P Q)
    (hr : ∀ P Q U, d₂ (P * U) (Q * U) = d₂ P Q)
    (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (A B : { M : Matrix (Fin n) (Fin n) ℝ // HasStrictDecrEigenvalues M }) :
    distinctSymmProdDist d₁ d₂
      ⟨rotateSymm Qrot A.1, A.2.rotateSymm Qrot⟩
      ⟨rotateSymm Qrot B.1, B.2.rotateSymm Qrot⟩ =
      distinctSymmProdDist d₁ d₂ A B := by
  let hA := ((hasStrictDecrEigenvalues_iff A.1).mp A.2).choose
  let hB := ((hasStrictDecrEigenvalues_iff B.1).mp B.2).choose
  let hA' := IsHermitian.rotateSymm Qrot hA
  let hB' := IsHermitian.rotateSymm Qrot hB
  let QA := chosenSpectralRot hA
  let QB := chosenSpectralRot hB
  have hspecA' : rotateSymm Qrot A.1 =
      (QA * Qrot⁻¹).1ᵀ * Matrix.diagonal (orderedEigenvalues hA') * (QA * Qrot⁻¹).1 := by
    rw [orderedEigenvalues_rotateSymm Qrot hA]
    exact rotateSymm_spectral Qrot QA _ (chosenSpectralRot_spec hA)
  have hspecB' : rotateSymm Qrot B.1 =
      (QB * Qrot⁻¹).1ᵀ * Matrix.diagonal (orderedEigenvalues hB') * (QB * Qrot⁻¹).1 := by
    rw [orderedEigenvalues_rotateSymm Qrot hB]
    exact rotateSymm_spectral Qrot QB _ (chosenSpectralRot_spec hB)
  rw [distinctSymmProdDist_eq_of_spectral hl hspecA' hspecB',
    distinctSymmProdDist_eq_of_spectral hl (chosenSpectralRot_spec hA) (chosenSpectralRot_spec hB),
    prodDist_def, prodDist_def, orderedEigenvalues_rotateSymm Qrot hA,
    orderedEigenvalues_rotateSymm Qrot hB, minSignRotDist_mul_coord hr]

/-- **Rotational invariance of `dEPlus`, `dEMinus`, and `minAbsDE`**
(Section 3.4, lines 522–528). -/
theorem dE_rotateSymm (Qrot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let hA' := IsHermitian.rotateSymm Qrot hA
    let hB' := IsHermitian.rotateSymm Qrot hB
    dEPlus hA' hB' = dEPlus hA hB ∧
      dEMinus hA' hB' = dEMinus hA hB ∧
      minAbsDE hA' hB' = minAbsDE hA hB := by
  intro hA' hB'
  have hnorm : ‖rotateSymm Qrot A - rotateSymm Qrot B‖ = ‖A - B‖ := by
    rw [← rotateSymm_sub, norm_rotateSymm]
  have hp : dEPlus hA' hB' = dEPlus hA hB := by
    rw [dEPlus_eq_sub, dEPlus_eq_sub, hnorm, orderedEigenvalues_rotateSymm,
      orderedEigenvalues_rotateSymm]
  have hm : dEMinus hA' hB' = dEMinus hA hB := by
    rw [dEMinus_eq_neg_dEPlus, dEMinus_eq_neg_dEPlus, hp]
  exact ⟨hp, hm, by rw [minAbsDE_eq_dEPlus, minAbsDE_eq_dEPlus, hp]⟩

/-- **Rotational invariance of `commutatorDist`** (`d_C(A', B') = d_C(A, B)`, eqs. in lines
531–536). -/
@[simp]
theorem commutatorDist_rotateSymm (Qrot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    commutatorDist (rotateSymm Qrot A) (rotateSymm Qrot B) = commutatorDist A B := by
  rw [commutatorDist_def, commutatorDist_def, ← rotateSymm_matrixCommutator, norm_rotateSymm]

/-- **Rotational invariance of `normMatrixM` and `normMatrixN`** (Section 3.4, lines 528 & 537). -/
theorem normMatrix_rotateSymm (Qrot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    normMatrixM (IsHermitian.rotateSymm Qrot hA) (IsHermitian.rotateSymm Qrot hB) =
        normMatrixM hA hB ∧
      normMatrixN (IsHermitian.rotateSymm Qrot hA) (IsHermitian.rotateSymm Qrot hB) =
        normMatrixN hA hB := by
  have hA' := orderedEigenvalues_rotateSymm Qrot hA
  have hB' := orderedEigenvalues_rotateSymm Qrot hB
  rw [normMatrixM_def, normMatrixM_def, normMatrixN_def, normMatrixN_def, hA', hB']
  exact ⟨rfl, rfl⟩

/-- **Rotational invariance of the practical estimators `approxDistDELB`/`UB` and
`approxDistDCLB`/`UB`** (Section 3.4, lines 528 & 537). -/
theorem approxDist_rotateSymm (Qrot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let hA' := IsHermitian.rotateSymm Qrot hA
    let hB' := IsHermitian.rotateSymm Qrot hB
    approxDistDELB hA' hB' = approxDistDELB hA hB ∧
      approxDistDEUB hA' hB' = approxDistDEUB hA hB ∧
      approxDistDCLB (rotateSymm Qrot A) (rotateSymm Qrot B) hA' hB' = approxDistDCLB A B hA hB ∧
      approxDistDCUB (rotateSymm Qrot A) (rotateSymm Qrot B) hA' hB' =
        approxDistDCUB A B hA hB := by
  intro hA' hB'
  obtain ⟨hM, hN⟩ := normMatrix_rotateSymm Qrot hA hB
  have hdEp : dEPlus hA' hB' = dEPlus hA hB := (dE_rotateSymm Qrot hA hB).1
  simp [approxDistDELB, approxDistDEUB, approxDistDCLB, approxDistDCUB,
    maxAbsNormM, minAbsNormM, maxNormN, minNormN, hdEp, hM, hN, commutatorDist_rotateSymm]

/-- Matrix exponential conjugation under `rotateSymm`:
`Q_{Rot} exp(θ K) Q_{Rot}ᵀ = exp(θ (Q_{Rot} K Q_{Rot}ᵀ))` (Section 3.4, lines 505 & 541–544). -/
theorem rotateSymm_exp_smul {n : ℕ} (Qrot : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (θ : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    rotateSymm Qrot (NormedSpace.exp (θ • K)) = NormedSpace.exp (θ • rotateSymm Qrot K) := by
  have hdet : Qrot.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp Qrot.2).2
  have hunit : IsUnit Qrot.1 := (Matrix.isUnit_iff_isUnit_det Qrot.1).mpr (hdet ▸ isUnit_one)
  have hinv : Qrot.1⁻¹ = Qrot.1ᵀ :=
    Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Qrot.2.1)
  have hsmul : θ • rotateSymm Qrot K = Qrot.1 * (θ • K) * Qrot.1⁻¹ := by
    rw [rotateSymm_def, hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [rotateSymm_def, ← hinv, hsmul, Matrix.exp_conj _ _ hunit]

/-- Rank-two skew-tensor transformation of `crossProductMatrix` under `rotateSymm`
(Section 3.4, lines 541–545). -/
theorem rotateSymm_crossProductMatrix (Qrot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (k : Fin 3 → ℝ) :
    rotateSymm Qrot (TauCeti.crossProductMatrix ℝ k) =
      TauCeti.crossProductMatrix ℝ (Qrot.1 *ᵥ k) :=
  conj_crossProductMatrix_of_mem_specialOrthogonalGroup Qrot k

/-- For any unit axis `k` (`k ⬝ᵥ k = 1`), the skew-symmetric generator `K = crossProductMatrix ℝ k`
has characteristic polynomial `X * (X ^ 2 + 1)`, so its complex eigenvalues `{0, ±i}` carry no axis
information (Section 3.4, line 545). -/
theorem charpoly_crossProductMatrix_of_unit {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    (TauCeti.crossProductMatrix ℝ k).charpoly = Polynomial.X * (Polynomial.X ^ 2 + 1) := by
  rw [charpoly_crossProductMatrix k, hk, map_one]; ring

end Papers.arxiv_2502_13038
