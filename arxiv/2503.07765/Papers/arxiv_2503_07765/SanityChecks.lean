module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nelson, Behrouz Farhang-Boroujeny,
   "Theoretical Analysis of Multi-coding with Arbitrary Correlations Among the Codes",
   arXiv:2503.07765 (v3), https://arxiv.org/abs/2503.07765. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07765.Asymptotics
public import Papers.arxiv_2503_07765.UpperBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intended-Domain Non-Vacuity Witnesses and Sanity Checks

This module instantiates the core definitions and theorems of `Papers.arxiv_2503_07765` on
concrete non-orthogonal, linearly independent unit-norm code alphabets matching the paper's
examples:
- A 2-symbol correlated alphabet in $\mathbb{R}^2$ with $\kappa = \frac{1}{4}$, matching
  Figure 2 (`biortho_constellation.pgf`, rotation angle $\theta \approx 7.2^\circ$).
- The 3-symbol simplex alphabet in $\mathbb{R}^2$ (`simplex3Vec`) with pairwise correlation
  $\eta = -\frac{1}{2}$, matching Figure 3 (`simplexD3.pdf`) and verifying non-vacuity of the
  $\kappa$-sensitivity results in Section VI and Appendix A.

## Main declarations

- `Papers.arxiv_2503_07765.corrQuarterCode`: concrete 2-symbol correlated unit-norm code in
  $\mathbb{R}^2$ with inner product $\frac{1}{4}$.
- `Papers.arxiv_2503_07765.isUnitLinearIndepCode_corrQuarterCode`: proof that
  `corrQuarterCode` satisfies `IsUnitLinearIndepCode`.
- `Papers.arxiv_2503_07765.corrQuarter_inner`,
  `Papers.arxiv_2503_07765.corrQuarter_rho_sq_sum`, and
  `Papers.arxiv_2503_07765.corrQuarter_angle_eq`: sanity checks for Section V and Figure 2.
- `Papers.arxiv_2503_07765.simplex3_corr_eq` and
  `Papers.arxiv_2503_07765.symmUnionBound_mills_nonvacuous`: non-vacuity checks for
  Section VI and Appendix A on $M = 3$ and $\gamma = 1$.

## Source correspondence

Exercises concrete numerical and geometric examples from Figures 1–3 and Sections V–VI / Appendix A
in `non_ortho.tex` (`arXiv:2503.07765v3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07765

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

/-! ### Concrete 2-symbol code with cross-correlation $\kappa = 0.25$ (Figure 2) -/

/-- A concrete 2-symbol non-orthogonal unit-norm code in $\mathbb{R}^2$ with cross-correlation
$\langle \mathbf{s}_0, \mathbf{s}_1 \rangle = \frac{1}{4}$, matching the $\kappa = 0.25$
constellation in Figure 2:
$\mathbf{s}_0 = (1, 0)^{\mathsf{T}}$ and
$\mathbf{s}_1 = (\frac{1}{4}, \frac{\sqrt{15}}{4})^{\mathsf{T}}$. -/
noncomputable def corrQuarterCode : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1 / 4, √15 / 4]

lemma corrQuarterCode_norm (i : Fin 2) : ‖corrQuarterCode i‖ = 1 := by
  have h15 : √15 * √15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hsq : ‖corrQuarterCode i‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i
    · simp [corrQuarterCode, Fin.sum_univ_two, dotProduct]
    · simp [corrQuarterCode, Fin.sum_univ_two, dotProduct]; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma corrQuarter_inner : ⟪corrQuarterCode 0, corrQuarterCode 1⟫_ℝ = 1 / 4 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [corrQuarterCode, Fin.sum_univ_two, dotProduct]

/-- The 2-symbol code `corrQuarterCode` is unit-norm and linearly independent, witnessing joint
non-vacuity of `IsUnitLinearIndepCode` on a non-orthogonal code with $\kappa = \frac{1}{4}$. -/
theorem isUnitLinearIndepCode_corrQuarterCode : IsUnitLinearIndepCode corrQuarterCode := by
  refine ⟨corrQuarterCode_norm, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (c 0 • corrQuarterCode 0 + c 1 • corrQuarterCode 1).ofLp 0 = 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hc
    simpa [Fin.sum_univ_two] using this
  have h1 : (c 0 • corrQuarterCode 0 + c 1 • corrQuarterCode 1).ofLp 1 = 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hc
    simpa [Fin.sum_univ_two] using this
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, corrQuarterCode, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_add] at h0 h1
  have h15_pos : (0 : ℝ) < √15 := Real.sqrt_pos.mpr (by norm_num)
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * (√15 / 4) = 0 := h1
    rcases mul_eq_zero.mp hmul with hc1' | hrad
    · exact hc1'
    · exfalso; linarith
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_mul, add_zero] at h0
    linarith
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

private lemma corrQuarter_ne : corrQuarterCode 0 ≠ corrQuarterCode 1 :=
  fun h ↦ by cases isUnitLinearIndepCode_corrQuarterCode.2.injective h

private lemma corrQuarter_ne_neg : corrQuarterCode 0 ≠ -corrQuarterCode 1 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
  simp only [corrQuarterCode, PiLp.neg_apply, Matrix.cons_val_zero] at h0
  norm_num at h0

lemma corrQuarter_rho_sq_sum :
    ⟪biorthoBoundaryVec0 (corrQuarterCode 0) (corrQuarterCode 1), corrQuarterCode 0⟫_ℝ ^ 2 +
      ⟪biorthoBoundaryVec1 (corrQuarterCode 0) (corrQuarterCode 1), corrQuarterCode 0⟫_ℝ ^ 2 = 1 :=
  biorthoBoundary_rho_sq_sum (corrQuarterCode_norm 0) (corrQuarterCode_norm 1)
    corrQuarter_ne corrQuarter_ne_neg

lemma corrQuarter_angle_eq :
    biorthoConstellationAngle (corrQuarterCode 0) (corrQuarterCode 1) =
      Real.arccos ((√(3 / 4) + √(5 / 4)) / 2) := by
  rw [biorthoConstellationAngle_eq (corrQuarterCode_norm 0) (corrQuarterCode_norm 1)
    corrQuarter_ne corrQuarter_ne_neg, corrQuarter_inner]
  norm_num

/-! ### Non-vacuity of Section VI & Appendix A hypotheses -/

lemma simplex3_corr_eq : simplexCorr 3 = -(1 / 2 : ℝ) := by
  have h := simplex_eigval0 (M := 3) (by decide)
  norm_num at h
  linarith

/-- Non-vacuity witness for the Appendix A Mills' ratio bound `symmUnionBound_zero_lt_mills`:
at $M = 3$ and $\gamma = 1$, $\frac{1}{\sqrt{\gamma}}f(\sqrt{\gamma}) =
\frac{e^{-1/2}}{\sqrt{2\pi}} < 1$. -/
theorem symmUnionBound_mills_nonvacuous :
    (√(1 : ℝ))⁻¹ * stdNormalPDF (√(1 : ℝ)) ≤ 1 ∧
      symmUnionBound 3 1 0 <
        ((3 : ℝ) - 1) *
          ((2 / √(1 : ℝ)) * stdNormalPDF (√(1 : ℝ)) -
            (1 / (1 : ℝ)) * stdNormalPDF (√(1 : ℝ)) ^ 2) := by
  have hu : (√(1 : ℝ))⁻¹ * stdNormalPDF (√(1 : ℝ)) ≤ 1 := by
    have hpi : (2 : ℝ) < √(2 * π) := by
      have h4 : (4 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
      calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = √4 := by norm_num
        _ < √(2 * π) := Real.sqrt_lt_sqrt (by norm_num) h4
    have hexp : rexp (-(1 : ℝ) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hpos_pi : 0 < √(2 * π) := by positivity
    rw [Real.sqrt_one, inv_one, one_mul, stdNormalPDF_eq]
    calc (√(2 * π))⁻¹ * rexp (-1 ^ 2 / 2)
        ≤ (√(2 * π))⁻¹ * 1 := by gcongr
      _ = (√(2 * π))⁻¹ := mul_one _
      _ ≤ 1 := (inv_le_one₀ hpos_pi).mpr (by linarith)
  exact ⟨hu, symmUnionBound_zero_lt_mills (M := 3) (by norm_num) one_pos hu⟩

/-- In Section VI (eq. 82), `alpha` is strictly positive for `M ≥ 1` and `snr > 0`, so omitting
the `1 / 2!` Taylor prefactor (`α * κ^2` instead of `(1 / 2) * α * κ^2`) doubles the quadratic
term whenever `κ ≠ 0` (`README.md#formalization-notes`). -/
theorem errata_eq82_taylorCurvatureAlpha_pos {M : ℕ} (hM : 1 ≤ M) {snr : ℝ} (hsnr : 0 < snr) :
    0 < taylorCurvatureAlpha M snr := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsqrt : 0 < √snr := Real.sqrt_pos.mpr hsnr
  have hpdf : 0 < stdNormalPDF (√snr) := stdNormalPDF_pos (√snr)
  have hcdf : 0 < stdNormalCDF (√snr) := stdNormalCDF_pos (√snr)
  have h1 : 0 < √snr * stdNormalPDF (√snr) ^ 2 +
      stdNormalPDF (√snr) * stdNormalCDF (√snr) * (snr + 1) := by positivity
  rw [taylorCurvatureAlpha_def]
  positivity

theorem errata_eq82_prefactor_counterexample {M : ℕ} (hM : 1 ≤ M) {snr κ : ℝ}
    (hsnr : 0 < snr) (hκ : κ ≠ 0) :
    (1 / 2 : ℝ) * taylorCurvatureAlpha M snr * κ ^ 2 ≠
      taylorCurvatureAlpha M snr * κ ^ 2 := by
  have hα := errata_eq82_taylorCurvatureAlpha_pos hM hsnr
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  linarith [mul_pos hα hκ2]

end Papers.arxiv_2503_07765
