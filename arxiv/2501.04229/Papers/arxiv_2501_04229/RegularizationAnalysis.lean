module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Ge, Juan Zhang, "Three-precision
   iterative refinement with parameter regularization and prediction for solving large sparse
   linear systems", arXiv:2501.04229v5, https://arxiv.org/abs/2501.04229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2501_04229.BackwardError

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Regularization Analysis and Precision Monotonicity for GADI-IR (`arXiv:2501.04229v5`)

Formalizes Sections 3.1–3.2 of Jifeng Ge and Juan Zhang, *Three-Precision Iterative Refinement
with Parameter Regularization and Prediction for Solving Large Sparse Linear Systems*
(`arXiv:2501.04229v5`, `docsiamart.tex`, lines 961–1103): singular
values and Euclidean condition numbers of regularized positive-semidefinite matrices
$\alpha I + U$, the PSD formula for $\hat{\kappa}(H, S)$, the unconditional limit
$\lim_{\alpha \to \infty} \hat{\kappa} = 4$, monotonicity of $\alpha_B$ in $(u_r, u_f)$, and
counterexamples documenting Note 6.

## Main declarations

* `Papers.arxiv_2501_04229.posSemidef_singularValues_eq_eigenvalues₀`,
  `Papers.arxiv_2501_04229.posSemidef_singularValues_smul_one_add`,
  `Papers.arxiv_2501_04229.posSemidef_singularValues_smul_one_add_apply`: singular values of PSD
  matrices and nonnegative identity shifts `(α : 𝕜) • 1 + U`.
* `Papers.arxiv_2501_04229.posSemidef_l2CondNumber_smul_one_add`,
  `Papers.arxiv_2501_04229.posSemidef_l2CondNumber_smul_one_add_eigenvalues`,
  `Papers.arxiv_2501_04229.posSemidef_l2CondNumber_smul_one_add_antitone`: shifted PSD
  condition-number formulas and monotone decrease in `α > 0`.
* `Papers.arxiv_2501_04229.posSemidef_gadiHatKappa_eq`: explicit PSD singular-value formula for
  `gadiHatKappa`.
* `Papers.arxiv_2501_04229.tendsto_gadiHatKappa_atTop`: unconditional limit `gadiHatKappa
  ((α : 𝕜) • 1 + M) ((α : 𝕜) • 1 + N) α → 4` as `α → Filter.atTop`.
* `Papers.arxiv_2501_04229.gadiAlphaBPrecision`,
  `Papers.arxiv_2501_04229.gadiAlphaBPrecision_def`,
  `Papers.arxiv_2501_04229.gadiAlphaBPrecision_nonneg`,
  `Papers.arxiv_2501_04229.gadiAlphaBPrecision_mono`,
  `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le_precision`: backward-error contraction
  factor as a function of precisions `(u_r, u_f)` and its monotone increase in both arguments.
* `Papers.arxiv_2501_04229.not_eq_l2CondNumber_smul_one_add_skewHermitian_fin_three`,
  `Papers.arxiv_2501_04229.not_eq_l2CondNumber_smul_one_add_indefinite_fin_two`,
  `Papers.arxiv_2501_04229.not_eq_l2CondNumber_smul_one_add_indefinite_nonsingular_fin_two`,
  `Papers.arxiv_2501_04229.not_antitone_gadiHatKappa_one`,
  `Papers.arxiv_2501_04229.not_antitone_gadiAlphaBPrecision_alpha_one`: explicit counterexamples
  to the unstated PSD hypothesis in (3.2) and the claimed `α`-antitonicity of `gadiHatKappa` and
  `f(α, u_r, u_f)`.

## Source correspondence

* `docsiamart.tex`, Sections 3.1–3.2 (`lines 961–1103`):
  - Eq. (3.1)–(3.2) (`lines 974–992`): `posSemidef_singularValues_eq_eigenvalues₀`,
    `posSemidef_singularValues_smul_one_add`, `posSemidef_l2CondNumber_smul_one_add`,
    `posSemidef_l2CondNumber_smul_one_add_eigenvalues`,
    `posSemidef_l2CondNumber_smul_one_add_antitone`.
  - Eq. (3.3) (`lines 994–1006`): `posSemidef_gadiHatKappa_eq`.
  - Limit (`line 1011`): `tendsto_gadiHatKappa_atTop`.
  - Eq. (3.5)–(3.6) (`lines 1062–1085`): `gadiAlphaBPrecision`, `gadiAlphaBPrecision_def`,
    `gadiAlphaBPrecision_nonneg`, `gadiAlphaBPrecision_mono`,
    `div_norm_residual_gadiIR_le_precision`.

## Formalization Notes

* **Note 6** (`docsiamart.tex`, Section 3.1–3.2, `lines 982–984`, `1001`, `1007–1008`, `1065`,
  and `1076–1092`):
  1. Equations (3.2) and (3.3) state `κ₂(αI + U) = (α + σ_max(U)) / (α + σ_min(U))` without
     requiring `U` to be Hermitian positive semidefinite. For skew-Hermitian accretive matrices
     (`Uᴴ = -U`) on `Fin 3`, `(1 + U).l2CondNumber = √5 ≠ 3`
     (`not_eq_l2CondNumber_smul_one_add_skewHermitian_fin_three`), and for indefinite real
     symmetric matrices on `Fin 2`, `1 + U` can be singular
     (`not_eq_l2CondNumber_smul_one_add_indefinite_fin_two`) or nonsingular with
     `(1 + U).l2CondNumber = 4 ≠ 4 / 3`
     (`not_eq_l2CondNumber_smul_one_add_indefinite_nonsingular_fin_two`).
  2. Line 1001 in the derivation of (3.3) omits a factor of `2` on the `+ α^2` term (restored as
     `4 α^2` in line 1003), and line 1065 omits `γ` on the second line of (3.5) (present in line
     1063 and Theorem 2.6).
  3. Lines 1007–1008 claim that `gadiHatKappa` is monotonically decreasing in `α` (inherited in
     lines 1076–1092 for `f(α, u_r, u_f)`). Even for positive-definite `M = N = 1`, `gadiHatKappa`
     increases from `3 / 2` at `α = 1` to `20 / 9` at `α = 2`
     (`not_antitone_gadiHatKappa_one`, `not_antitone_gadiAlphaBPrecision_alpha_one`).
-/

public section

namespace Papers.arxiv_2501_04229

open Filter Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### PSD Shifted Singular Values and Eq. (3.2) -/

section PsdShiftedSpectrum

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For a positive-semidefinite matrix `U`, the `k`-th singular value of `toEuclideanLin U`
equals the `k`-th nonincreasing eigenvalue `hU.isHermitian.eigenvalues₀ k`. -/
theorem posSemidef_singularValues_eq_eigenvalues₀ {U : Matrix ι ι 𝕜} (hU : U.PosSemidef)
    (k : Fin (Fintype.card ι)) :
    (toEuclideanLin U).singularValues k = hU.isHermitian.eigenvalues₀ k := by
  let W : unitaryGroup ι 𝕜 := hU.isHermitian.eigenvectorUnitary
  let d : ι → 𝕜 := RCLike.ofReal ∘ hU.isHermitian.eigenvalues
  have hspec : U = (W : Matrix ι ι 𝕜) * diagonal d * (↑(star W) : Matrix ι ι 𝕜) := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hU.isHermitian.spectral_theorem
  let π : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hd_norm (j : Fin (Fintype.card ι)) : ‖d (π j)‖ = hU.isHermitian.eigenvalues₀ j := by
    simp only [d, Function.comp_apply, π,
      IsHermitian.eigenvalues_apply_equivOfCardEq hU.isHermitian]
    exact RCLike.norm_of_nonneg (PosSemidef.eigenvalues₀_nonneg hU j)
  have hanti : Antitone fun j : Fin (Fintype.card ι) ↦ ‖d (π j)‖ := fun i j hij ↦ by
    dsimp only
    rw [hd_norm i, hd_norm j]
    exact hU.isHermitian.eigenvalues₀_antitone hij
  have hU_sv :
      (toEuclideanLin U).singularValues = (toEuclideanLin (diagonal d)).singularValues := by
    conv_lhs => rw [hspec]
    rw [singularValues_toEuclideanLin_mul_unitary _ (star W),
      singularValues_toEuclideanLin_unitary_mul _ W]
  rw [hU_sv]
  simpa only [toEuclideanLin_eq_toLin_orthonormal, hd_norm] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun ι 𝕜) d π hanti k

/-- For `0 ≤ α` and positive-semidefinite `U`, the shifted matrix `(α : 𝕜) • 1 + U` is positive
semidefinite and its `k`-th singular value equals `α + (toEuclideanLin U).singularValues k` for
every `k : Fin (Fintype.card ι)`. -/
theorem posSemidef_singularValues_smul_one_add {U : Matrix ι ι 𝕜} (hU : U.PosSemidef) {α : ℝ}
    (hα : 0 ≤ α) :
    ((α : 𝕜) • 1 + U).PosSemidef ∧
      ∀ k : Fin (Fintype.card ι),
        (toEuclideanLin ((α : 𝕜) • 1 + U)).singularValues k =
          α + (toEuclideanLin U).singularValues k := by
  have hshift_psd : ((α : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul]
    exact posSemidef_diagonal_iff.mpr fun _ ↦ by
      simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
        RCLike.ofReal_nonneg.mpr hα
  refine ⟨hshift_psd.add hU, fun k ↦ ?_⟩
  let W : unitaryGroup ι 𝕜 := hU.isHermitian.eigenvectorUnitary
  let d : ι → 𝕜 := fun j ↦ ((α + hU.isHermitian.eigenvalues j : ℝ) : 𝕜)
  have hW_mul : (W : Matrix ι ι 𝕜) * (↑(star W) : Matrix ι ι 𝕜) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.mul_star_self_of_mem W.2
  have hspec : U = (W : Matrix ι ι 𝕜) * diagonal (RCLike.ofReal ∘ hU.isHermitian.eigenvalues) *
      (↑(star W) : Matrix ι ι 𝕜) := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hU.isHermitian.spectral_theorem
  have hdiag_split : diagonal d = (α : 𝕜) • 1 +
      diagonal (RCLike.ofReal ∘ hU.isHermitian.eigenvalues) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [d, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Function.comp_apply, RCLike.ofReal_add]
    · simp [d, hij]
  have hshift_spec : (α : 𝕜) • 1 + U =
      (W : Matrix ι ι 𝕜) * diagonal d * (↑(star W) : Matrix ι ι 𝕜) := by
    rw [hdiag_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hW_mul, ← hspec]
  let π : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hd_norm (j : Fin (Fintype.card ι)) : ‖d (π j)‖ = α + hU.isHermitian.eigenvalues₀ j := by
    simp only [d, π, IsHermitian.eigenvalues_apply_equivOfCardEq hU.isHermitian]
    exact RCLike.norm_of_nonneg (add_nonneg hα (PosSemidef.eigenvalues₀_nonneg hU j))
  have hanti : Antitone fun j : Fin (Fintype.card ι) ↦ ‖d (π j)‖ := fun i j hij ↦ by
    dsimp only
    rw [hd_norm i, hd_norm j]
    exact add_le_add_right (hU.isHermitian.eigenvalues₀_antitone hij) α
  have hshift_sv : (toEuclideanLin ((α : 𝕜) • 1 + U)).singularValues =
      (toEuclideanLin (diagonal d)).singularValues := by
    conv_lhs => rw [hshift_spec]
    rw [singularValues_toEuclideanLin_mul_unitary _ (star W),
      singularValues_toEuclideanLin_unitary_mul _ W]
  have hdiag_sv : (toEuclideanLin (diagonal d)).singularValues k =
      α + hU.isHermitian.eigenvalues₀ k := by
    simpa only [toEuclideanLin_eq_toLin_orthonormal, hd_norm] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun ι 𝕜) d π hanti k
  rw [hshift_sv, hdiag_sv, posSemidef_singularValues_eq_eigenvalues₀ hU k]

/-- Entrywise singular-value shift formula for positive-semidefinite matrices under `0 ≤ α`. -/
theorem posSemidef_singularValues_smul_one_add_apply {U : Matrix ι ι 𝕜} (hU : U.PosSemidef)
    {α : ℝ} (hα : 0 ≤ α) (k : Fin (Fintype.card ι)) :
    (toEuclideanLin ((α : 𝕜) • 1 + U)).singularValues k =
      α + (toEuclideanLin U).singularValues k :=
  (posSemidef_singularValues_smul_one_add hU hα).2 k

omit [Fintype ι] in
private lemma posDef_smul_one_add_of_posSemidef {U : Matrix ι ι 𝕜} (hU : U.PosSemidef) {α : ℝ}
    (hα : 0 < α) : ((α : 𝕜) • 1 + U).PosDef := by
  have hshift : ((α : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef := by
    rw [← diagonal_one, ← diagonal_smul]
    exact posDef_diagonal_iff.mpr fun _ ↦ by
      simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
        RCLike.ofReal_pos.mpr hα
  exact hshift.add_posSemidef hU

private lemma posDef_l2_opNorm_mul_l2_opNorm_inv [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    ‖A‖ * ‖A⁻¹‖ =
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        hA.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let k_last : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let π : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hpos_eig (i : ι) : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have hpos₀ (j : Fin (Fintype.card ι)) : 0 < hA.isHermitian.eigenvalues₀ j := by
    rw [← IsHermitian.eigenvalues_apply_equivOfCardEq hA.isHermitian j]
    exact hpos_eig (π j)
  have heig_symm (i : ι) :
      hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ (π.symm i) := by
    simpa [π] using IsHermitian.eigenvalues_apply_equivOfCardEq hA.isHermitian (π.symm i)
  let W : unitaryGroup ι 𝕜 := hA.isHermitian.eigenvectorUnitary
  let d : ι → 𝕜 := RCLike.ofReal ∘ hA.isHermitian.eigenvalues
  let dinv : ι → 𝕜 := fun i ↦ (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : 𝕜)
  have hspec : A = (W : Matrix ι ι 𝕜) * diagonal d * (star W : unitaryGroup ι 𝕜) := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hA.isHermitian.spectral_theorem
  have hddinv : diagonal d * diagonal dinv = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : ι ↦ d i * dinv i) = 1 := funext fun i ↦ by
      dsimp only [d, dinv, Function.comp_apply]
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (hpos_eig i).ne', RCLike.ofReal_one, Pi.one_apply]
    rw [h1]; exact diagonal_one
  have hAinv : A⁻¹ = (W : Matrix ι ι 𝕜) * diagonal dinv * (star W : unitaryGroup ι 𝕜) :=
    Matrix.inv_eq_right_inv <| by
      calc
        A * ((W : Matrix ι ι 𝕜) * diagonal dinv * (star W : unitaryGroup ι 𝕜))
          = (W : Matrix ι ι 𝕜) * diagonal d *
              ((star W : unitaryGroup ι 𝕜) * (W : Matrix ι ι 𝕜)) *
              diagonal dinv * (star W : unitaryGroup ι 𝕜) := by
            rw [hspec]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Unitary.coe_star, Unitary.star_mul_self_of_mem W.2, Matrix.mul_one,
              Matrix.mul_assoc _ (diagonal d) (diagonal dinv), hddinv, Matrix.mul_one,
              Unitary.mul_star_self_of_mem W.2]
  have hA_norm : ‖A‖ = hA.isHermitian.eigenvalues₀ k₀ := by
    conv_lhs => rw [hspec]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (hpos₀ k₀).le).mpr fun i ↦ ?_
      dsimp only [d, Function.comp_apply]
      rw [RCLike.norm_ofReal, abs_of_pos (hpos_eig i), heig_symm i]
      exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
    · have hle := norm_le_pi_norm d (π k₀)
      dsimp only [d, Function.comp_apply] at hle
      rwa [RCLike.norm_ofReal, abs_of_pos (hpos_eig (π k₀)),
        IsHermitian.eigenvalues_apply_equivOfCardEq hA.isHermitian k₀] at hle
  have hAinv_norm : ‖A⁻¹‖ = (hA.isHermitian.eigenvalues₀ k_last)⁻¹ := by
    rw [hAinv, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (hpos₀ k_last).le)).mpr fun i ↦ ?_
      dsimp only [dinv]
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hpos_eig i)), heig_symm i]
      refine inv_anti₀ (hpos₀ k_last) (hA.isHermitian.eigenvalues₀_antitone ?_)
      exact Fin.le_def.mpr (Nat.le_sub_one_of_lt (π.symm i).isLt)
    · have hle := norm_le_pi_norm dinv (π k_last)
      dsimp only [dinv] at hle
      rwa [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hpos_eig (π k_last))),
        IsHermitian.eigenvalues_apply_equivOfCardEq hA.isHermitian k_last] at hle
  rw [hA_norm, hAinv_norm, div_eq_mul_inv]

/-- On a nonempty finite index type, the `L2Operator` condition number of `(α : 𝕜) • 1 + U` for
positive-semidefinite `U` and `0 < α` equals the ratio of shifted extreme eigenvalues
`(α + λ_0(U)) / (α + λ_{card ι - 1}(U))`. -/
theorem posSemidef_l2CondNumber_smul_one_add_eigenvalues [Nonempty ι] {U : Matrix ι ι 𝕜}
    (hU : U.PosSemidef) {α : ℝ} (hα : 0 < α) :
    ((α : 𝕜) • 1 + U).l2CondNumber =
      (α + hU.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) /
        (α + hU.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  have hUα_psd : ((α : 𝕜) • 1 + U).PosSemidef :=
    (posSemidef_singularValues_smul_one_add hU hα.le).1
  have hUα_pd : ((α : 𝕜) • 1 + U).PosDef := posDef_smul_one_add_of_posSemidef hU hα
  let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let k_last : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmax : hUα_pd.isHermitian.eigenvalues₀ k₀ = α + hU.isHermitian.eigenvalues₀ k₀ := by
    rw [← posSemidef_singularValues_eq_eigenvalues₀ hUα_psd k₀,
      posSemidef_singularValues_smul_one_add_apply hU hα.le k₀,
      posSemidef_singularValues_eq_eigenvalues₀ hU k₀]
  have hmin : hUα_pd.isHermitian.eigenvalues₀ k_last = α + hU.isHermitian.eigenvalues₀ k_last := by
    rw [← posSemidef_singularValues_eq_eigenvalues₀ hUα_psd k_last,
      posSemidef_singularValues_smul_one_add_apply hU hα.le k_last,
      posSemidef_singularValues_eq_eigenvalues₀ hU k_last]
  rw [l2CondNumber_def, posDef_l2_opNorm_mul_l2_opNorm_inv hUα_pd, hmax, hmin]

/-- For `U : Matrix (Fin n) (Fin n) 𝕜` with `[NeZero n]`, `hU : U.PosSemidef`, and `0 < α`,
`((α : 𝕜) • 1 + U).l2CondNumber = (α + σ_0(U)) / (α + σ_{n - 1}(U))`. -/
theorem posSemidef_l2CondNumber_smul_one_add {n : ℕ} [NeZero n] {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U.PosSemidef) {α : ℝ} (hα : 0 < α) :
    ((α : 𝕜) • 1 + U).l2CondNumber =
      (α + (toEuclideanLin U).singularValues 0) /
        (α + (toEuclideanLin U).singularValues (n - 1)) := by
  have hUα_pd : ((α : 𝕜) • 1 + U).PosDef := posDef_smul_one_add_of_posSemidef hU hα
  let k₀ : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
  let k_last : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [l2CondNumber_eq_div_singularValues hUα_pd.isUnit]
  have h0 := posSemidef_singularValues_smul_one_add_apply hU hα.le k₀
  have hlast := posSemidef_singularValues_smul_one_add_apply hU hα.le k_last
  simpa only [k₀, k_last, Fin.val_mk] using congrArg₂ (· / ·) h0 hlast

/-- For any positive-semidefinite matrix `U`, `((α : 𝕜) • 1 + U).l2CondNumber` is antitone in
`α > 0`. -/
theorem posSemidef_l2CondNumber_smul_one_add_antitone {U : Matrix ι ι 𝕜} (hU : U.PosSemidef)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) :
    ((α₂ : 𝕜) • 1 + U).l2CondNumber ≤ ((α₁ : 𝕜) • 1 + U).l2CondNumber := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [Subsingleton.elim ((α₂ : 𝕜) • (1 : Matrix ι ι 𝕜) + U) ((α₁ : 𝕜) • 1 + U)]
  · have hα₂ : 0 < α₂ := hα₁.trans_le hα₁₂
    rw [posSemidef_l2CondNumber_smul_one_add_eigenvalues hU hα₁,
      posSemidef_l2CondNumber_smul_one_add_eigenvalues hU hα₂]
    let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    let k_last : Fin (Fintype.card ι) :=
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hmin_nn : 0 ≤ hU.isHermitian.eigenvalues₀ k_last :=
      PosSemidef.eigenvalues₀_nonneg hU k_last
    have hmin_le : hU.isHermitian.eigenvalues₀ k_last ≤ hU.isHermitian.eigenvalues₀ k₀ :=
      hU.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
    have hd₁ : 0 < α₁ + hU.isHermitian.eigenvalues₀ k_last := by linarith
    have hd₂ : 0 < α₂ + hU.isHermitian.eigenvalues₀ k_last := by linarith
    rw [div_le_div_iff₀ hd₂ hd₁]
    have hdiff : 0 ≤ (α₂ - α₁) *
        (hU.isHermitian.eigenvalues₀ k₀ - hU.isHermitian.eigenvalues₀ k_last) :=
      mul_nonneg (sub_nonneg.mpr hα₁₂) (sub_nonneg.mpr hmin_le)
    linarith

end PsdShiftedSpectrum

/-! ### Eq. (3.3) for Hermitian PSD `(M, N)` -/

section PsdHatKappa

/-- **Eq. (3.3) for Hermitian PSD splittings**: for `M, N : Matrix (Fin n) (Fin n) 𝕜` with
`[NeZero n]`, `M.PosSemidef`, `N.PosSemidef`, and `0 < α`,
`gadiHatKappa ((α : 𝕜) • 1 + M) ((α : 𝕜) • 1 + N) α` equals
`(4 * α ^ 2 + α * (σ_0(M) + σ_0(N))) /
  (α ^ 2 + α * (σ_{n-1}(M) + σ_{n-1}(N)) + σ_{n-1}(M) * σ_{n-1}(N))`. -/
theorem posSemidef_gadiHatKappa_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {M N : Matrix (Fin n) (Fin n) 𝕜} (hM : M.PosSemidef) (hN : N.PosSemidef)
    {α : ℝ} (hα : 0 < α) :
    gadiHatKappa ((α : 𝕜) • 1 + M) ((α : 𝕜) • 1 + N) α =
      (4 * α ^ 2 + α *
          ((toEuclideanLin M).singularValues 0 + (toEuclideanLin N).singularValues 0)) /
        (α ^ 2 + α * ((toEuclideanLin M).singularValues (n - 1) +
            (toEuclideanLin N).singularValues (n - 1)) +
          (toEuclideanLin M).singularValues (n - 1) *
            (toEuclideanLin N).singularValues (n - 1)) := by
  let H := (α : 𝕜) • 1 + M
  let S := (α : 𝕜) • 1 + N
  have hH_pd : H.PosDef := posDef_smul_one_add_of_posSemidef hM hα
  have hS_pd : S.PosDef := posDef_smul_one_add_of_posSemidef hN hα
  let k₀ : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
  let k_last : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hH_norm : ‖H‖ = α + (toEuclideanLin M).singularValues 0 := by
    rw [l2_opNorm_eq_singularValues_zero]
    simpa only [k₀, Fin.val_mk] using posSemidef_singularValues_smul_one_add_apply hM hα.le k₀
  have hS_norm : ‖S‖ = α + (toEuclideanLin N).singularValues 0 := by
    rw [l2_opNorm_eq_singularValues_zero]
    simpa only [k₀, Fin.val_mk] using posSemidef_singularValues_smul_one_add_apply hN hα.le k₀
  have hH_inv_norm : ‖H⁻¹‖ = (α + (toEuclideanLin M).singularValues (n - 1))⁻¹ := by
    rw [l2_opNorm_inv_eq_inv_singularValues_pred hH_pd.isUnit]
    congr 1
    simpa only [k_last, Fin.val_mk] using
      posSemidef_singularValues_smul_one_add_apply hM hα.le k_last
  have hS_inv_norm : ‖S⁻¹‖ = (α + (toEuclideanLin N).singularValues (n - 1))⁻¹ := by
    rw [l2_opNorm_inv_eq_inv_singularValues_pred hS_pd.isUnit]
    congr 1
    simpa only [k_last, Fin.val_mk] using
      posSemidef_singularValues_smul_one_add_apply hN hα.le k_last
  have hH_pos : 0 < ‖H‖ := l2_opNorm_pos_of_isUnit hH_pd.isUnit
  have hS_pos : 0 < ‖S‖ := l2_opNorm_pos_of_isUnit hS_pd.isUnit
  have hM_nn : 0 ≤ (toEuclideanLin M).singularValues (n - 1) :=
    (toEuclideanLin M).singularValues_nonneg _
  have hN_nn : 0 ≤ (toEuclideanLin N).singularValues (n - 1) :=
    (toEuclideanLin N).singularValues_nonneg _
  have hM_den : 0 < α + (toEuclideanLin M).singularValues (n - 1) := by linarith
  have hN_den : 0 < α + (toEuclideanLin N).singularValues (n - 1) := by linarith
  change gadiHatKappa H S α = _
  rw [gadiHatKappa_def, l2CondNumber_def, l2CondNumber_def, hH_norm, hS_norm, hH_inv_norm,
    hS_inv_norm]
  have hH_ne : α + (toEuclideanLin M).singularValues 0 ≠ 0 := (hH_norm ▸ hH_pos).ne'
  have hS_ne : α + (toEuclideanLin N).singularValues 0 ≠ 0 := (hS_norm ▸ hS_pos).ne'
  have hMd_ne : α + (toEuclideanLin M).singularValues (n - 1) ≠ 0 := hM_den.ne'
  have hNd_ne : α + (toEuclideanLin N).singularValues (n - 1) ≠ 0 := hN_den.ne'
  have hden_ne : α ^ 2 + α * ((toEuclideanLin M).singularValues (n - 1) +
      (toEuclideanLin N).singularValues (n - 1)) +
      (toEuclideanLin M).singularValues (n - 1) *
        (toEuclideanLin N).singularValues (n - 1) ≠ 0 := by
    nlinarith
  field_simp
  ring

end PsdHatKappa

/-! ### Unconditional Asymptotic Limit `lim_{α → ∞} hatKappa(H, S) = 4` -/

section AsymptoticLimit

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma l2_opNorm_one_eq_one : ‖(1 : Matrix ι ι 𝕜)‖ = 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle := norm_le_pi_norm (1 : ι → 𝕜) i₀
  rwa [Pi.one_apply, norm_one] at hle

private lemma tendsto_l2_opNorm_one_add_inv_smul (U : Matrix ι ι 𝕜) :
    Tendsto (fun α : ℝ ↦ ‖(1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U‖) atTop (nhds 1) := by
  have hE_tend : Tendsto (fun α : ℝ ↦ ‖((α⁻¹ : ℝ) : 𝕜) • U‖) atTop (nhds 0) := by
    have h0 : Tendsto (fun α : ℝ ↦ |α⁻¹| * ‖U‖) atTop (nhds (|0| * ‖U‖)) :=
      ((tendsto_inv_atTop_zero.abs).mul_const ‖U‖)
    simpa only [norm_smul, RCLike.norm_ofReal, abs_zero, zero_mul] using h0
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hE_tend
  refine Eventually.of_forall fun α ↦ ?_
  calc
    ‖‖(1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U‖ - 1‖
      = |‖(1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U‖ - ‖(1 : Matrix ι ι 𝕜)‖| := by
        rw [l2_opNorm_one_eq_one, Real.norm_eq_abs]
    _ ≤ ‖((1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U) - 1‖ := abs_norm_sub_norm_le _ _
    _ = ‖((α⁻¹ : ℝ) : 𝕜) • U‖ := by rw [add_sub_cancel_left]

private lemma tendsto_l2_opNorm_inv_one_add_inv_smul (U : Matrix ι ι 𝕜) :
    Tendsto (fun α : ℝ ↦ ‖((1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U)⁻¹‖) atTop (nhds 1) := by
  have hbound_tend : Tendsto (fun α : ℝ ↦ (α⁻¹ * ‖U‖) / (1 - α⁻¹ * ‖U‖)) atTop (nhds 0) := by
    have ht : Tendsto (fun α : ℝ ↦ (α⁻¹ * ‖U‖) / (1 - α⁻¹ * ‖U‖)) atTop
        (nhds ((0 * ‖U‖) / (1 - 0 * ‖U‖))) :=
      (tendsto_inv_atTop_zero.mul_const ‖U‖).div
        (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul_const ‖U‖)) (by norm_num)
    simpa only [zero_mul, sub_zero, zero_div] using ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tend
  filter_upwards [eventually_gt_atTop ‖U‖] with α hα_gt
  have hα_pos : 0 < α := (norm_nonneg U).trans_lt hα_gt
  let E : Matrix ι ι 𝕜 := ((α⁻¹ : ℝ) : 𝕜) • U
  have hE_norm : ‖E‖ = α⁻¹ * ‖U‖ := by
    simp only [E, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hα_pos)]
  have hE_lt : ‖(1 : Matrix ι ι 𝕜)⁻¹‖ * ‖E‖ < 1 := by
    rw [inv_one, l2_opNorm_one_eq_one, one_mul, hE_norm, inv_mul_eq_div, div_lt_one hα_pos]
    exact hα_gt
  obtain ⟨hK_unit, hK_inv⟩ := isUnit_add_and_l2_opNorm_inv_le isUnit_one hE_lt
  rw [inv_one, l2_opNorm_one_eq_one, one_mul, hE_norm] at hK_inv
  have hdetK : IsUnit (1 + E).det := (1 + E).isUnit_iff_isUnit_det.mp hK_unit
  have hsub : (1 + E)⁻¹ - 1 = -((1 + E)⁻¹ * E) := by
    have hmul := nonsing_inv_mul (1 + E) hdetK
    rw [Matrix.mul_add, Matrix.mul_one] at hmul
    refine eq_neg_of_add_eq_zero_left ?_
    calc
      (1 + E)⁻¹ - 1 + (1 + E)⁻¹ * E = (1 + E)⁻¹ + (1 + E)⁻¹ * E - 1 := by abel
      _ = 1 - 1 := by rw [hmul]
      _ = 0 := sub_self 1
  have hden_pos : 0 < 1 - α⁻¹ * ‖U‖ := sub_pos.mpr (by
    simpa [hE_norm, l2_opNorm_one_eq_one] using hE_lt)
  have hsub_le : ‖(1 + E)⁻¹ - 1‖ ≤ (α⁻¹ * ‖U‖) / (1 - α⁻¹ * ‖U‖) := by
    rw [hsub, norm_neg]
    calc
      ‖(1 + E)⁻¹ * E‖ ≤ ‖(1 + E)⁻¹‖ * ‖E‖ := norm_mul_le _ _
      _ ≤ (1 / (1 - α⁻¹ * ‖U‖)) * (α⁻¹ * ‖U‖) :=
        mul_le_mul hK_inv hE_norm.le (norm_nonneg E) (div_nonneg zero_le_one hden_pos.le)
      _ = (α⁻¹ * ‖U‖) / (1 - α⁻¹ * ‖U‖) := by ring
  calc
    ‖‖(1 + E)⁻¹‖ - 1‖ = |‖(1 + E)⁻¹‖ - ‖(1 : Matrix ι ι 𝕜)‖| := by
      rw [l2_opNorm_one_eq_one, Real.norm_eq_abs]
    _ ≤ ‖(1 + E)⁻¹ - 1‖ := abs_norm_sub_norm_le _ _
    _ ≤ (α⁻¹ * ‖U‖) / (1 - α⁻¹ * ‖U‖) := hsub_le

private lemma tendsto_l2CondNumber_smul_one_add (U : Matrix ι ι 𝕜) :
    Tendsto (fun α : ℝ ↦ ((α : 𝕜) • 1 + U).l2CondNumber) atTop (nhds 1) := by
  have hprod : Tendsto (fun α : ℝ ↦
      ‖(1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U‖ *
        ‖((1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U)⁻¹‖) atTop (nhds (1 * 1)) :=
    (tendsto_l2_opNorm_one_add_inv_smul U).mul (tendsto_l2_opNorm_inv_one_add_inv_smul U)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hαk : (α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hα.ne'
  have hfac : (α : 𝕜) • (1 : Matrix ι ι 𝕜) + U =
      (α : 𝕜) • ((1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U) := by
    rw [smul_add, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hα.ne', RCLike.ofReal_one,
      one_smul]
  rw [hfac, l2CondNumber_smul_of_ne_zero _ hαk, l2CondNumber_def]

private lemma tendsto_inv_mul_l2_opNorm_smul_one_add (U : Matrix ι ι 𝕜) :
    Tendsto (fun α : ℝ ↦ α⁻¹ * ‖(α : 𝕜) • 1 + U‖) atTop (nhds 1) := by
  refine (tendsto_l2_opNorm_one_add_inv_smul U).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hfac : (α : 𝕜) • (1 : Matrix ι ι 𝕜) + U =
      (α : 𝕜) • ((1 : Matrix ι ι 𝕜) + ((α⁻¹ : ℝ) : 𝕜) • U) := by
    rw [smul_add, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hα.ne', RCLike.ofReal_one,
      one_smul]
  rw [hfac, norm_smul, RCLike.norm_ofReal, abs_of_pos hα, ← mul_assoc, inv_mul_cancel₀ hα.ne',
    one_mul]

/-- **Unconditional asymptotic limit**: for any square matrices `M, N : Matrix ι ι 𝕜` on a nonempty
finite index type, `gadiHatKappa ((α : 𝕜) • 1 + M) ((α : 𝕜) • 1 + N) α` converges to `4` as
`α → Filter.atTop`. -/
theorem tendsto_gadiHatKappa_atTop (M N : Matrix ι ι 𝕜) :
    Tendsto (fun α : ℝ ↦ gadiHatKappa ((α : 𝕜) • 1 + M) ((α : 𝕜) • 1 + N) α)
      atTop (nhds 4) := by
  have hκM := tendsto_l2CondNumber_smul_one_add (𝕜 := 𝕜) M
  have hκN := tendsto_l2CondNumber_smul_one_add (𝕜 := 𝕜) N
  have hM_norm := tendsto_inv_mul_l2_opNorm_smul_one_add (𝕜 := 𝕜) M
  have hN_norm := tendsto_inv_mul_l2_opNorm_smul_one_add (𝕜 := 𝕜) N
  have hnum : Tendsto (fun α : ℝ ↦
      α⁻¹ * ‖(α : 𝕜) • 1 + M‖ + α⁻¹ * ‖(α : 𝕜) • 1 + N‖ + 2) atTop (nhds (1 + 1 + 2)) :=
    (hM_norm.add hN_norm).add tendsto_const_nhds
  have hden : Tendsto (fun α : ℝ ↦
      (α⁻¹ * ‖(α : 𝕜) • 1 + M‖) * (α⁻¹ * ‖(α : 𝕜) • 1 + N‖)) atTop (nhds (1 * 1)) :=
    hM_norm.mul hN_norm
  have hlim : Tendsto (fun α : ℝ ↦
      ((α : 𝕜) • 1 + M).l2CondNumber * ((α : 𝕜) • 1 + N).l2CondNumber *
        ((α⁻¹ * ‖(α : 𝕜) • 1 + M‖ + α⁻¹ * ‖(α : 𝕜) • 1 + N‖ + 2) /
          ((α⁻¹ * ‖(α : 𝕜) • 1 + M‖) * (α⁻¹ * ‖(α : 𝕜) • 1 + N‖)))) atTop
      (nhds (1 * 1 * ((1 + 1 + 2) / (1 * 1)))) :=
    (hκM.mul hκN).mul (hnum.div hden (by norm_num))
  rw [show (1 * 1 * ((1 + 1 + 2) / (1 * 1)) : ℝ) = 4 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [gadiHatKappa_def]
  have hα_ne : α ≠ 0 := hα.ne'
  congr 1
  field_simp

end AsymptoticLimit

/-! ### Section 3.2 Precision Monotonicity (Eq. (3.5)–(3.6)) -/

section PrecisionMonotonicity

/-- Backward-error contraction factor `α_B` expressed as a function of the precision unit roundoffs
`(u_r, u_f)` via `gadiAlphaB` and `gadiPerturbBound`. -/
noncomputable def gadiAlphaBPrecision (γ lam hatK φ_H κ_H φ_S κ_S ω u_r u_f : ℝ) : ℝ :=
  gadiAlphaB γ lam
    (gadiPerturbBound φ_S κ_S u_r + gadiPerturbBound φ_H κ_H u_r +
      gadiPerturbBound φ_S κ_S u_r * gadiPerturbBound φ_H κ_H u_r)
    hatK u_r u_f ω

/-- Definitional expansion of `gadiAlphaBPrecision`. -/
theorem gadiAlphaBPrecision_def (γ lam hatK φ_H κ_H φ_S κ_S ω u_r u_f : ℝ) :
    gadiAlphaBPrecision γ lam hatK φ_H κ_H φ_S κ_S ω u_r u_f =
      gadiAlphaB γ lam
        (gadiPerturbBound φ_S κ_S u_r + gadiPerturbBound φ_H κ_H u_r +
          gadiPerturbBound φ_S κ_S u_r * gadiPerturbBound φ_H κ_H u_r)
        hatK u_r u_f ω := by
  rfl

/-- Nonnegativity of `gadiAlphaBPrecision` under nonnegative parameters, `ω ≤ 2`,
`φ_H * κ_H * u_r < 1`, and `φ_S * κ_S * u_r < 1`. -/
theorem gadiAlphaBPrecision_nonneg {γ lam hatK φ_H κ_H φ_S κ_S ω u_r u_f : ℝ}
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hhatK : 0 ≤ hatK)
    (hφH : 0 ≤ φ_H) (hκH : 0 ≤ κ_H) (hφS : 0 ≤ φ_S) (hκS : 0 ≤ κ_S)
    (hur : 0 ≤ u_r) (huf : 0 ≤ u_f) (hω : ω ≤ 2)
    (hH_lt : φ_H * κ_H * u_r < 1) (hS_lt : φ_S * κ_S * u_r < 1) :
    0 ≤ gadiAlphaBPrecision γ lam hatK φ_H κ_H φ_S κ_S ω u_r u_f := by
  have hS_nn : 0 ≤ gadiPerturbBound φ_S κ_S u_r :=
    gadiPerturbBound_nonneg (mul_nonneg (mul_nonneg hφS hκS) hur) hS_lt
  have hH_nn : 0 ≤ gadiPerturbBound φ_H κ_H u_r :=
    gadiPerturbBound_nonneg (mul_nonneg (mul_nonneg hφH hκH) hur) hH_lt
  have hη_nn : 0 ≤ gadiPerturbBound φ_S κ_S u_r + gadiPerturbBound φ_H κ_H u_r +
      gadiPerturbBound φ_S κ_S u_r * gadiPerturbBound φ_H κ_H u_r := by
    nlinarith
  rw [gadiAlphaBPrecision_def]
  exact gadiAlphaB_nonneg hγ hlam hη_nn hhatK hur huf hω

private lemma gadiPerturbBound_mono_u_r {φ κ u₁ u₂ : ℝ} (hφ : 0 ≤ φ) (hκ : 0 ≤ κ)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hlt : φ * κ * u₂ < 1 / 2) :
    0 ≤ gadiPerturbBound φ κ u₁ ∧ gadiPerturbBound φ κ u₁ ≤ gadiPerturbBound φ κ u₂ := by
  have ha₁ : 0 ≤ φ * κ * u₁ := mul_nonneg (mul_nonneg hφ hκ) hu₁
  have ha₁₂ : φ * κ * u₁ ≤ φ * κ * u₂ := mul_le_mul_of_nonneg_left hu₁₂ (mul_nonneg hφ hκ)
  have hlt₁ : φ * κ * u₁ < 1 := ha₁₂.trans_lt (hlt.trans (by norm_num))
  have hlt₂ : φ * κ * u₂ < 1 := hlt.trans (by norm_num)
  refine ⟨gadiPerturbBound_nonneg ha₁ hlt₁, ?_⟩
  rw [gadiPerturbBound_def, gadiPerturbBound_def, div_le_div_iff₀ (sub_pos.mpr hlt₁)
    (sub_pos.mpr hlt₂)]
  nlinarith

/-- **Section 3.2 precision monotonicity**: with fixed `γ, lam, hatK, φ_H, κ_H, φ_S, κ_S, ω`
satisfying nonnegativity and `ω ≤ 2`, `gadiAlphaBPrecision` is monotonically nondecreasing in both
`u_r` and `u_f` on `0 ≤ u_r₁ ≤ u_r₂`, `0 ≤ u_f₁ ≤ u_f₂`, provided `φ_H * κ_H * u_r₂ < 1 / 2` and
`φ_S * κ_S * u_r₂ < 1 / 2`. -/
theorem gadiAlphaBPrecision_mono {γ lam hatK φ_H κ_H φ_S κ_S ω u_r₁ u_r₂ u_f₁ u_f₂ : ℝ}
    (hγ : 0 ≤ γ) (hhatK : 0 ≤ hatK)
    (hφH : 0 ≤ φ_H) (hκH : 0 ≤ κ_H) (hφS : 0 ≤ φ_S) (hκS : 0 ≤ κ_S) (hω : ω ≤ 2)
    (hur₁ : 0 ≤ u_r₁) (hur₁₂ : u_r₁ ≤ u_r₂) (huf₁ : 0 ≤ u_f₁) (huf₁₂ : u_f₁ ≤ u_f₂)
    (hH_lt : φ_H * κ_H * u_r₂ < 1 / 2) (hS_lt : φ_S * κ_S * u_r₂ < 1 / 2) :
    gadiAlphaBPrecision γ lam hatK φ_H κ_H φ_S κ_S ω u_r₁ u_f₁ ≤
      gadiAlphaBPrecision γ lam hatK φ_H κ_H φ_S κ_S ω u_r₂ u_f₂ := by
  obtain ⟨hpS_nn, hpS_le⟩ := gadiPerturbBound_mono_u_r hφS hκS hur₁ hur₁₂ hS_lt
  obtain ⟨hpH_nn, hpH_le⟩ := gadiPerturbBound_mono_u_r hφH hκH hur₁ hur₁₂ hH_lt
  have hprod_le : gadiPerturbBound φ_S κ_S u_r₁ * gadiPerturbBound φ_H κ_H u_r₁ ≤
      gadiPerturbBound φ_S κ_S u_r₂ * gadiPerturbBound φ_H κ_H u_r₂ :=
    mul_le_mul hpS_le hpH_le hpH_nn (hpS_nn.trans hpS_le)
  have hη_le :
      gadiPerturbBound φ_S κ_S u_r₁ + gadiPerturbBound φ_H κ_H u_r₁ +
          gadiPerturbBound φ_S κ_S u_r₁ * gadiPerturbBound φ_H κ_H u_r₁ ≤
        gadiPerturbBound φ_S κ_S u_r₂ + gadiPerturbBound φ_H κ_H u_r₂ +
          gadiPerturbBound φ_S κ_S u_r₂ * gadiPerturbBound φ_H κ_H u_r₂ := by
    linarith
  have h2ω : 0 ≤ 2 - ω := sub_nonneg.mpr hω
  have huf_prod : (1 + u_r₁) * u_f₁ ≤ (1 + u_r₂) * u_f₂ :=
    mul_le_mul (by linarith) huf₁₂ huf₁ (by linarith)
  rw [gadiAlphaBPrecision_def, gadiAlphaBPrecision_def, gadiAlphaB_def, gadiAlphaB_def]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  have hterm1 : (2 - ω) *
      (gadiPerturbBound φ_S κ_S u_r₁ + gadiPerturbBound φ_H κ_H u_r₁ +
        gadiPerturbBound φ_S κ_S u_r₁ * gadiPerturbBound φ_H κ_H u_r₁) * hatK ≤
      (2 - ω) *
      (gadiPerturbBound φ_S κ_S u_r₂ + gadiPerturbBound φ_H κ_H u_r₂ +
        gadiPerturbBound φ_S κ_S u_r₂ * gadiPerturbBound φ_H κ_H u_r₂) * hatK :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le h2ω) hhatK
  have hterm2 : 4 * (2 - ω) * hatK * u_r₁ ≤ 4 * (2 - ω) * hatK * u_r₂ :=
    mul_le_mul_of_nonneg_left hur₁₂ (by positivity)
  have hterm3 : 4 * (2 - ω) * hatK * (1 + u_r₁) * u_f₁ ≤
      4 * (2 - ω) * hatK * (1 + u_r₂) * u_f₂ := by
    calc
      4 * (2 - ω) * hatK * (1 + u_r₁) * u_f₁
        = 4 * (2 - ω) * hatK * ((1 + u_r₁) * u_f₁) := by ring
      _ ≤ 4 * (2 - ω) * hatK * ((1 + u_r₂) * u_f₂) :=
        mul_le_mul_of_nonneg_left huf_prod (by positivity)
      _ = 4 * (2 - ω) * hatK * (1 + u_r₂) * u_f₂ := by ring
  linarith

/-- Mixed-precision GADI-IR backward-error bound expressed directly in terms of
`gadiAlphaBPrecision`. -/
theorem div_norm_residual_gadiIR_le_precision
    {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A M N : Matrix ι ι 𝕜} (hsum : A = M + N) (hA : IsUnit A)
    {b xk xk1 rk zk yk dxk drk : EuclideanSpace 𝕜 ι}
    {α ω φ ψ φ₂ u u_r u_f γ : ℝ}
    (hα : 0 < α) (hω : ω ≤ 2) (hφ₂ : 0 ≤ φ₂) (hu : 0 ≤ u) (hφ₂u : φ₂ * u < 1)
    (hu_r : 0 ≤ u_r) (hu_f : 0 ≤ u_f)
    (hH : IsUnit (gadiH M (α : 𝕜))) (hS : IsUnit (gadiS N (α : 𝕜)))
    {G_k F_k : Matrix ι ι 𝕜}
    (hGk_norm : ‖G_k‖ ≤ φ * u_r * ‖gadiH M (α : 𝕜)‖)
    (hGk_cond : φ * u_r * (gadiH M (α : 𝕜)).l2CondNumber < 1 / 2)
    (hFk_norm : ‖F_k‖ ≤ ψ * u_r * ‖gadiS N (α : 𝕜)‖)
    (hFk_cond : ψ * u_r * (gadiS N (α : 𝕜)).l2CondNumber < 1 / 2)
    (hxk_ne : xk ≠ 0) (hxk1_ne : xk1 ≠ 0) (hγ : ‖xk‖ ≤ γ * ‖xk1‖)
    (hrk : rk = b - A.toEuclideanLin xk + drk)
    (hdrk : ‖drk‖ ≤ u_r * ‖b - A.toEuclideanLin xk‖ + (1 + u_r) * u_f * (‖A‖ * ‖xk‖ + ‖b‖))
    (hzk : (gadiH M (α : 𝕜) + G_k).toEuclideanLin zk = rk)
    (hyk : (gadiS N (α : 𝕜) + F_k).toEuclideanLin yk = (((2 - ω) * α : ℝ) : 𝕜) • zk)
    (hxk1 : xk1 = xk + yk + dxk)
    (hdxk : ‖dxk‖ ≤ φ₂ * u * (‖xk‖ + ‖yk‖)) :
    let H := gadiH M (α : 𝕜)
    let S := gadiS N (α : 𝕜)
    let lam := ‖A * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * A⁻¹‖
    let hatK := gadiHatKappa H S α
    ‖b - A.toEuclideanLin xk1‖ / (‖A‖ * ‖xk1‖) ≤
      gadiAlphaBPrecision γ lam hatK φ H.l2CondNumber ψ S.l2CondNumber ω u_r u_f *
          (‖b - A.toEuclideanLin xk‖ / (‖A‖ * ‖xk‖)) +
        gadiBetaB γ hatK φ₂ u u_r u_f ω := by
  have hη := gadiEta_rightPerturbFactor_le hH hGk_norm hGk_cond hS hFk_norm hFk_cond
  have hres := div_norm_residual_gadiIR_le_of_bound hsum hA hα hω hφ₂ hu hφ₂u hu_r hu_f hH hS
    hGk_norm hGk_cond hFk_norm hFk_cond hxk_ne hxk1_ne hγ hrk hdrk hzk hyk hxk1 hdxk le_rfl hη
  simpa only [gadiAlphaBPrecision_def] using hres.2.2

end PrecisionMonotonicity

/-! ### Note 6 Counterexamples -/

section Note6Counterexamples

private lemma singularValues_eq_of_conjTranspose_mul_self_diagonal {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd_anti : Antitone d)
    (hMM : Mᴴ * M = diagonal d) (k : Fin n) :
    (toEuclideanLin M).singularValues k ^ 2 = d k := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hgram : ∀ i : Fin n,
      (LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M) (e i) = d i • e i := by
    intro i
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toLpLin_mul_same,
      show toLpLin 2 2 (Mᴴ * M) = toEuclideanLin (Mᴴ * M) from rfl,
      hMM, toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e d i
  exact (toEuclideanLin M).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hd_anti
    (fun i ↦ by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hgram i) k

/-- **Note 6 counterexample (skew-Hermitian accretive matrix on `Fin 3`)**: the matrix
`U = Matrix.of ![![0, -2, 0], ![2, 0, 0], ![0, 0, 0]]` satisfies `Uᴴ = -U` and `U.IsAccretive`,
yet at `α = 1`, `((1 : ℝ) • 1 + U).l2CondNumber = Real.sqrt 5 ≠ 3 =
(1 + σ_0(U)) / (1 + σ_2(U))`. -/
theorem not_eq_l2CondNumber_smul_one_add_skewHermitian_fin_three :
    let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -2, 0], ![2, 0, 0], ![0, 0, 0]]
    Uᴴ = -U ∧ U.IsAccretive ∧
      ((1 : ℝ) • 1 + U).l2CondNumber = Real.sqrt 5 ∧
      (1 + (toEuclideanLin U).singularValues 0) /
        (1 + (toEuclideanLin U).singularValues 2) = 3 ∧
      ((1 : ℝ) • 1 + U).l2CondNumber ≠
        (1 + (toEuclideanLin U).singularValues 0) /
          (1 + (toEuclideanLin U).singularValues 2) := by
  dsimp only
  set U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -2, 0], ![2, 0, 0], ![0, 0, 0]]
  have hU_skew : Uᴴ = -U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]
  have hU_acc : U.IsAccretive := by
    rw [isAccretive_iff_dotProduct]
    intro v
    have hdot : RCLike.re (star v ⬝ᵥ U *ᵥ v) = 0 := by
      simp [U, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [hdot]
  let dU : Fin 3 → ℝ := ![4, 4, 0]
  have hdU_anti : Antitone dU := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [dU] at hij ⊢
  have hUU : Uᴴ * U = diagonal dU := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, dU, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hσU0 : (toEuclideanLin U).singularValues 0 = 2 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal U dU hdU_anti hUU 0
    have hnn := (toEuclideanLin U).singularValues_nonneg 0
    change (toEuclideanLin U).singularValues 0 ^ 2 = 4 at hsq
    nlinarith
  have hσU2 : (toEuclideanLin U).singularValues 2 = 0 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal U dU hdU_anti hUU 2
    change (toEuclideanLin U).singularValues 2 ^ 2 = 0 at hsq
    exact sq_eq_zero_iff.mp hsq
  let H := (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + U
  let dH : Fin 3 → ℝ := ![5, 5, 1]
  have hdH_anti : Antitone dH := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [dH] at hij ⊢
  have hHH : Hᴴ * H = diagonal dH := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, U, dH, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hH_unit : IsUnit H := by
    refine H.isUnit_iff_isUnit_det.mpr ?_
    have hdet : H.det = 5 := by
      simp [H, U, det_fin_three]
      norm_num
    rw [hdet]
    exact (by norm_num : (5 : ℝ) ≠ 0).isUnit
  have hσH0 : (toEuclideanLin H).singularValues 0 = Real.sqrt 5 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal H dH hdH_anti hHH 0
    have hnn := (toEuclideanLin H).singularValues_nonneg 0
    change (toEuclideanLin H).singularValues 0 ^ 2 = 5 at hsq
    rw [← hsq, Real.sqrt_sq hnn]
  have hσH2 : (toEuclideanLin H).singularValues 2 = 1 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal H dH hdH_anti hHH 2
    have hnn := (toEuclideanLin H).singularValues_nonneg 2
    change (toEuclideanLin H).singularValues 2 ^ 2 = 1 at hsq
    nlinarith
  have hcond : H.l2CondNumber = Real.sqrt 5 := by
    rw [l2CondNumber_eq_div_singularValues hH_unit, show (3 - 1 : ℕ) = 2 by rfl, hσH0, hσH2,
      div_one]
  have hrhs : (1 + (toEuclideanLin U).singularValues 0) /
      (1 + (toEuclideanLin U).singularValues 2) = 3 := by
    rw [hσU0, hσU2]
    norm_num
  have hne : Real.sqrt 5 ≠ 3 := fun heq ↦ by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hU_skew, hU_acc, hcond, hrhs, by rw [hcond, hrhs]; exact hne⟩

/-- **Note 6 counterexample (singular shift of indefinite symmetric matrix on `Fin 2`)**: the
matrix `U = diagonal ![1, -1]` is symmetric and invertible with `U.l2CondNumber = 1`, yet at
`α = 1`, `(1 : ℝ) • 1 + U` is singular (`¬ IsUnit ((1 : ℝ) • 1 + U)` and smallest singular value
`0`), whereas `(1 + σ_0(U)) / (1 + σ_1(U)) = 1`. -/
theorem not_eq_l2CondNumber_smul_one_add_indefinite_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    U.IsSymm ∧ IsUnit U ∧ U.l2CondNumber = 1 ∧
      ¬ IsUnit ((1 : ℝ) • 1 + U) ∧
      (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues 1 = 0 ∧
      (1 + (toEuclideanLin U).singularValues 0) /
        (1 + (toEuclideanLin U).singularValues 1) = 1 := by
  dsimp only
  set U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have hU_symm : U.IsSymm := diagonal_transpose _
  have hU_sq : U * U = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin 2 ↦ (![(1 : ℝ), -1] i) * (![(1 : ℝ), -1] i)) = 1 := funext fun i ↦ by
      fin_cases i <;> simp
    rw [h1]
    exact diagonal_one
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨U, hU_sq⟩
  have hU_inv : U⁻¹ = U := Matrix.inv_eq_right_inv hU_sq
  have hU_norm : ‖U‖ = 1 := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![(1 : ℝ), -1]) 0
  have hU_cond : U.l2CondNumber = 1 := by
    rw [l2CondNumber_def, hU_inv, hU_norm, mul_one]
  have hUU : Uᴴ * U = diagonal ![1, 1] := by
    rw [conjTranspose_eq_transpose_of_trivial, hU_symm, hU_sq, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ by fin_cases i <;> rfl)
  have hσU0 : (toEuclideanLin U).singularValues 0 = 1 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal U ![1, 1]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp) hUU 0
    have hnn := (toEuclideanLin U).singularValues_nonneg 0
    change (toEuclideanLin U).singularValues 0 ^ 2 = 1 at hsq
    nlinarith
  have hσU1 : (toEuclideanLin U).singularValues 1 = 1 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal U ![1, 1]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp) hUU 1
    have hnn := (toEuclideanLin U).singularValues_nonneg 1
    change (toEuclideanLin U).singularValues 1 ^ 2 = 1 at hsq
    nlinarith
  have hshift_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + U = diagonal ![2, 0] := by
    rw [one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]; norm_num
  have hdet0 : ((1 : ℝ) • 1 + U).det = 0 := by
    rw [hshift_eq, det_diagonal, Fin.prod_univ_two]
    norm_num
  have hnot_unit : ¬ IsUnit ((1 : ℝ) • 1 + U) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  have hσ_shift1 : (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues 1 = 0 := by
    have hHH : ((1 : ℝ) • 1 + U)ᴴ * ((1 : ℝ) • 1 + U) = diagonal ![4, 0] := by
      rw [hshift_eq, conjTranspose_eq_transpose_of_trivial, diagonal_transpose,
        diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> norm_num
    have hd_anti : Antitone (![4, 0] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal ((1 : ℝ) • 1 + U) ![4, 0]
      hd_anti hHH 1
    change (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues 1 ^ 2 = 0 at hsq
    exact sq_eq_zero_iff.mp hsq
  have hrhs : (1 + (toEuclideanLin U).singularValues 0) /
      (1 + (toEuclideanLin U).singularValues 1) = 1 := by
    rw [hσU0, hσU1]
    norm_num
  exact ⟨hU_symm, hU_unit, hU_cond, hnot_unit, hσ_shift1, hrhs⟩

/-- **Note 6 counterexample (nonsingular indefinite symmetric matrix on `Fin 2`)**: the matrix
`U = diagonal ![1, -(1 / 2)]` is symmetric and invertible, and at `α = 1`, `(1 : ℝ) • 1 + U =
diagonal ![2, 1 / 2]` is also invertible with `((1 : ℝ) • 1 + U).l2CondNumber = 4 ≠ 4 / 3 =
(1 + σ_0(U)) / (1 + σ_1(U))`. -/
theorem not_eq_l2CondNumber_smul_one_add_indefinite_nonsingular_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -(1 / 2 : ℝ)]
    U.IsSymm ∧ IsUnit U ∧ IsUnit ((1 : ℝ) • 1 + U) ∧
      ((1 : ℝ) • 1 + U).l2CondNumber = 4 ∧
      (1 + (toEuclideanLin U).singularValues 0) /
        (1 + (toEuclideanLin U).singularValues 1) = 4 / 3 ∧
      ((1 : ℝ) • 1 + U).l2CondNumber ≠
        (1 + (toEuclideanLin U).singularValues 0) /
          (1 + (toEuclideanLin U).singularValues 1) := by
  dsimp only
  set U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -(1 / 2 : ℝ)]
  have hU_symm : U.IsSymm := diagonal_transpose _
  have hU_unit : IsUnit U := by
    refine isUnit_iff_exists_inv.mpr ⟨diagonal ![1, -2], ?_⟩
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin 2 ↦ (![(1 : ℝ), -(1 / 2)] i) * (![(1 : ℝ), -2] i)) = 1 :=
      funext fun i ↦ by fin_cases i <;> norm_num
    rw [h1]
    exact diagonal_one
  have hshift_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + U = diagonal ![2, 1 / 2] := by
    rw [one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U] <;> norm_num
  have hshift_unit : IsUnit ((1 : ℝ) • 1 + U) := by
    rw [hshift_eq]
    refine isUnit_iff_exists_inv.mpr ⟨diagonal ![1 / 2, 2], ?_⟩
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin 2 ↦ (![(2 : ℝ), 1 / 2] i) * (![(1 / 2 : ℝ), 2] i)) = 1 :=
      funext fun i ↦ by fin_cases i <;> norm_num
    rw [h1]
    exact diagonal_one
  have hUU : Uᴴ * U = diagonal ![1, 1 / 4] := by
    rw [conjTranspose_eq_transpose_of_trivial, hU_symm]
    dsimp [U]
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have hdU_anti : Antitone (![1, 1 / 4] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have hσU0 : (toEuclideanLin U).singularValues 0 = 1 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal U ![1, 1 / 4] hdU_anti hUU 0
    have hnn := (toEuclideanLin U).singularValues_nonneg 0
    change (toEuclideanLin U).singularValues 0 ^ 2 = 1 at hsq
    nlinarith
  have hσU1 : (toEuclideanLin U).singularValues 1 = 1 / 2 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal U ![1, 1 / 4] hdU_anti hUU 1
    have hnn := (toEuclideanLin U).singularValues_nonneg 1
    change (toEuclideanLin U).singularValues 1 ^ 2 = 1 / 4 at hsq
    nlinarith
  have hHH : ((1 : ℝ) • 1 + U)ᴴ * ((1 : ℝ) • 1 + U) = diagonal ![4, 1 / 4] := by
    rw [hshift_eq, conjTranspose_eq_transpose_of_trivial, diagonal_transpose,
      diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have hdH_anti : Antitone (![4, 1 / 4] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have hσH0 : (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues 0 = 2 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal
      ((1 : ℝ) • 1 + U) ![4, 1 / 4] hdH_anti hHH 0
    have hnn := (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues_nonneg 0
    change (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues 0 ^ 2 = 4 at hsq
    nlinarith
  have hσH1 : (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues 1 = 1 / 2 := by
    have hsq := singularValues_eq_of_conjTranspose_mul_self_diagonal
      ((1 : ℝ) • 1 + U) ![4, 1 / 4] hdH_anti hHH 1
    have hnn := (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues_nonneg 1
    change (toEuclideanLin ((1 : ℝ) • 1 + U)).singularValues 1 ^ 2 = 1 / 4 at hsq
    nlinarith
  have hcond : ((1 : ℝ) • 1 + U).l2CondNumber = 4 := by
    rw [l2CondNumber_eq_div_singularValues hshift_unit, show (2 - 1 : ℕ) = 1 by rfl,
      hσH0, hσH1]
    norm_num
  have hrhs : (1 + (toEuclideanLin U).singularValues 0) /
      (1 + (toEuclideanLin U).singularValues 1) = 4 / 3 := by
    rw [hσU0, hσU1]
    norm_num
  exact ⟨hU_symm, hU_unit, hshift_unit, hcond, hrhs, by rw [hcond, hrhs]; norm_num⟩

/-- **Note 6 counterexample (`gadiHatKappa` is not antitone in `α`)**: on
`Matrix (Fin 2) (Fin 2) ℝ`, for positive-definite `M = 1` and `N = 1`,
`gadiHatKappa ((1 : ℝ) • 1 + M) ((1 : ℝ) • 1 + N) 1 = 3 / 2 < 20 / 9 =
gadiHatKappa ((2 : ℝ) • 1 + M) ((2 : ℝ) • 1 + N) 2`. -/
theorem not_antitone_gadiHatKappa_one :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := 1
    M.PosDef ∧ N.PosDef ∧
      gadiHatKappa ((1 : ℝ) • 1 + M) ((1 : ℝ) • 1 + N) 1 = 3 / 2 ∧
      gadiHatKappa ((2 : ℝ) • 1 + M) ((2 : ℝ) • 1 + N) 2 = 20 / 9 ∧
      gadiHatKappa ((1 : ℝ) • 1 + M) ((1 : ℝ) • 1 + N) 1 <
        gadiHatKappa ((2 : ℝ) • 1 + M) ((2 : ℝ) • 1 + N) 2 ∧
      ¬ Antitone (fun α : ℝ ↦ gadiHatKappa ((α : ℝ) • 1 + M) ((α : ℝ) • 1 + N) α) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := 1
  have h1_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 := by
    rw [one_smul, ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
  have h2_eq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (3 : ℝ) • 1 := by
    rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hnorm2 : ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), l2_opNorm_one_eq_one, mul_one]
  have hcond2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).l2CondNumber = 1 := by
    rw [l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  have hnorm3 : ‖(3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), l2_opNorm_one_eq_one, mul_one]
  have hcond3 : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).l2CondNumber = 1 := by
    rw [l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  have h1 : gadiHatKappa ((1 : ℝ) • 1 + M) ((1 : ℝ) • 1 + N) 1 = 3 / 2 := by
    dsimp [M, N]
    rw [gadiHatKappa_def, h1_eq, hcond2, hnorm2]
    norm_num
  have h2 : gadiHatKappa ((2 : ℝ) • 1 + M) ((2 : ℝ) • 1 + N) 2 = 20 / 9 := by
    dsimp [M, N]
    rw [gadiHatKappa_def, h2_eq, hcond3, hnorm3]
    norm_num
  have hlt : gadiHatKappa ((1 : ℝ) • 1 + M) ((1 : ℝ) • 1 + N) 1 <
      gadiHatKappa ((2 : ℝ) • 1 + M) ((2 : ℝ) • 1 + N) 2 := by
    rw [h1, h2]
    norm_num
  have hnot : ¬ Antitone (fun α : ℝ ↦ gadiHatKappa ((α : ℝ) • 1 + M) ((α : ℝ) • 1 + N) α) :=
    fun hanti ↦ hlt.not_ge (hanti (by norm_num : (1 : ℝ) ≤ 2))
  exact ⟨PosDef.one, PosDef.one, h1, h2, hlt, hnot⟩

/-- **Note 6 counterexample (`f(α, u_r, u_f)` is not antitone in `α`)**: for positive-definite
`M = 1` and `N = 1`, `0 < γ`, `ω < 2`, `0 ≤ φ_H`, `0 ≤ φ_S`, `0 < u_r`, `0 ≤ u_f`, and
`φ_H * u_r < 1 / 2`, `φ_S * u_r < 1 / 2`, `gadiAlphaBPrecision` evaluated on the shifted factors
`((α : ℝ) • 1 + M)` and `((α : ℝ) • 1 + N)` strictly increases from `α = 1` to `α = 2`. -/
theorem not_antitone_gadiAlphaBPrecision_alpha_one {γ lam ω φ_H φ_S u_r u_f : ℝ}
    (hγ : 0 < γ) (hω : ω < 2) (hφH : 0 ≤ φ_H) (hφS : 0 ≤ φ_S)
    (hur : 0 < u_r) (huf : 0 ≤ u_f) (hH_lt : φ_H * u_r < 1 / 2) (hS_lt : φ_S * u_r < 1 / 2) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : ℝ → ℝ := fun α ↦ gadiAlphaBPrecision γ lam
      (gadiHatKappa ((α : ℝ) • 1 + M) ((α : ℝ) • 1 + N) α)
      φ_H ((α : ℝ) • 1 + M).l2CondNumber φ_S ((α : ℝ) • 1 + N).l2CondNumber ω u_r u_f
    f 1 < f 2 ∧ ¬ Antitone f := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := 1
  let f : ℝ → ℝ := fun α ↦ gadiAlphaBPrecision γ lam
    (gadiHatKappa ((α : ℝ) • 1 + M) ((α : ℝ) • 1 + N) α)
    φ_H ((α : ℝ) • 1 + M).l2CondNumber φ_S ((α : ℝ) • 1 + N).l2CondNumber ω u_r u_f
  have hcond1 : ((1 : ℝ) • 1 + M).l2CondNumber = 1 := by
    dsimp [M]
    rw [one_smul, ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ),
      l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  have hcond2 : ((2 : ℝ) • 1 + M).l2CondNumber = 1 := by
    dsimp [M]
    rw [show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (3 : ℝ) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num,
      l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  obtain ⟨-, -, -, -, hhat_lt, -⟩ := not_antitone_gadiHatKappa_one
  have hS_nn : 0 ≤ gadiPerturbBound φ_S 1 u_r :=
    gadiPerturbBound_nonneg (by nlinarith) (by linarith)
  have hH_nn : 0 ≤ gadiPerturbBound φ_H 1 u_r :=
    gadiPerturbBound_nonneg (by nlinarith) (by linarith)
  have h2ω_pos : 0 < 2 - ω := sub_pos.mpr hω
  have hcoef_pos : 0 < (2 - ω) *
      (gadiPerturbBound φ_S 1 u_r + gadiPerturbBound φ_H 1 u_r +
        gadiPerturbBound φ_S 1 u_r * gadiPerturbBound φ_H 1 u_r) +
      4 * (2 - ω) * u_r + 4 * (2 - ω) * (1 + u_r) * u_f := by
    have hp : 0 ≤ gadiPerturbBound φ_S 1 u_r * gadiPerturbBound φ_H 1 u_r :=
      mul_nonneg hS_nn hH_nn
    have h4 : 0 < 4 * (2 - ω) * u_r := by positivity
    have h5 : 0 ≤ 4 * (2 - ω) * (1 + u_r) * u_f := by positivity
    nlinarith
  have hlt : f 1 < f 2 := by
    dsimp [f]
    rw [gadiAlphaBPrecision_def, gadiAlphaBPrecision_def, gadiAlphaB_def, gadiAlphaB_def]
    rw [hcond1, hcond2]
    refine mul_lt_mul_of_pos_left ?_ hγ
    set c := gadiPerturbBound φ_S 1 u_r + gadiPerturbBound φ_H 1 u_r +
      gadiPerturbBound φ_S 1 u_r * gadiPerturbBound φ_H 1 u_r
    set K1 := gadiHatKappa ((1 : ℝ) • 1 + M) ((1 : ℝ) • 1 + N) 1
    set K2 := gadiHatKappa ((2 : ℝ) • 1 + M) ((2 : ℝ) • 1 + N) 2
    have hdiff : (lam + (2 - ω) * c * K2 + 4 * (2 - ω) * K2 * u_r +
          4 * (2 - ω) * K2 * (1 + u_r) * u_f) -
        (lam + (2 - ω) * c * K1 + 4 * (2 - ω) * K1 * u_r +
          4 * (2 - ω) * K1 * (1 + u_r) * u_f) =
        (K2 - K1) * ((2 - ω) * c + 4 * (2 - ω) * u_r + 4 * (2 - ω) * (1 + u_r) * u_f) := by
      ring
    have hprod_pos : 0 < (K2 - K1) *
        ((2 - ω) * c + 4 * (2 - ω) * u_r + 4 * (2 - ω) * (1 + u_r) * u_f) :=
      mul_pos (sub_pos.mpr hhat_lt) hcoef_pos
    linarith
  exact ⟨hlt, fun hanti ↦ hlt.not_ge (hanti (by norm_num : (1 : ℝ) ≤ 2))⟩

end Note6Counterexamples

end Papers.arxiv_2501_04229
