module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Apetrii, Emilian Bulgariu,
   Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, "Propagation of Love waves in linear
   elastic isotropic Cosserat materials", arXiv:2505.11103, https://arxiv.org/abs/2505.11103,
   DOI: https://doi.org/10.1098/rspa.2025.0433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ImpedanceMonotonicity
public import PaperLib.Analysis.Matrix.StrohPencil
public import PaperLib.Analysis.Matrix.SurfaceImpedance
public import Papers.arxiv_2505_11103.CosseratModel
public import Papers.arxiv_2505_11103.LimitingSpeed

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Algebraic Riccati Analysis, Secular Uniqueness, and Love-Wave Reconstruction

Formalizes Subsection 4.2 (Theorem 4.4, lines 710–795) and the Love-wave reconstruction and
material specialization of Section 5 (lines 799–896) of `arXiv:2505.11103v2`, proved
under standard Lean axioms.

## Main declarations

- **Surface-impedance & decay-generator definitions (Eqs. (4.25), (4.30), (4.31))**:
  `loveImpedanceMatrix`, `loveDecayGenerator`, `loveRotatedX`, `loveRotatedY`,
  `loveRotatedShiftedZ`, `loveImpedanceMatrix_eq_integral`, `loveDecayGenerator_eq_inv_mul`,
  `loveImpedanceMatrix_eq_mul_decayGenerator`, `loveImpedanceMatrix_eq_neg_mul_decayGenerator`.
- **Theorem 4.4(1)–(2) & 4.4(3)(a)–(c) (Eqs. (4.28), (4.29))**:
  `thm_love_quadratic_matrix_eq_unique`, `thm_love_riccati_eq_unique`,
  `thm_loveImpedanceMatrix_isHermitian`, `thm_loveImpedanceMatrix_deriv_negDef_pos`,
  `loveImpedanceMatrix_deriv_zero`, `counterexample_loveImpedanceMatrix_deriv_zero`,
  `thm_loveImpedanceMatrix_trace_and_real_quad_nonneg`.
- **Static Schur positivity, `Foam@0.18mm`, & secular root criterion (Eq. (4.32))**:
  `loveStaticSchur_posDef_of_planarStatic`, `thm_loveImpedanceMatrix_zero_posDef_of_planarStatic`,
  `foamCosseratMaterial_loveImpedanceMatrix_zero_posDef`, `waveOnlyCosseratMaterial`,
  `counterexample_waveOnly_staticSchur_not_posDef`, `thm_love_secular_unique_and_iff`.
- **Counterexample to unconditional subsonic Love-wave existence (Theorem 4.4(4))**:
  `counterexample_unitCosseratMaterial_no_subsonic_love_wave`.
- **Exponential depth decay & Love-wave reconstruction (Eqs. (4.23), (3.2), Subsection 5.1)**:
  `loveDepthProfileY`, `loveDepthProfileZ`, `loveWaveU3`, `loveWaveTheta1`, `loveWaveTheta2`,
  `tendsto_loveDepthProfileY_atTop_zero`, `tendsto_loveDepthProfileZ_atTop_zero`,
  `tendsto_deriv_loveDepthProfileZ_atTop_zero`,
  `satisfiesLovePDE_and_BC_loveAnsatz_of_impedance_ker`,
  `thm_love_wave_reconstructed_solution`, `thm_love_wave_from_secular_root`.

## Source correspondence

- `Revised-Nou-Love_waves-CosseratMilkeMethod.tex` (`arXiv:2505.11103v2`):
  Subsection 4.2 (Eqs. (4.23)–(4.32), Theorem 4.4) and Section 5
  (Eq. (5.1), Subsection 5.1, lines 799–896).

## Formalization Notes

1. **Theorem 4.4(3)(b) at `v = 0` (`arXiv:2505.11103v2`, lines 775, 778)**:
   Because `\widetilde{\boldsymbol{\mathcal{Z}}} = \boldsymbol{\mathcal{Z}} - k^2 v^2 \mathrm{id}`
   depends quadratically on `v`, `d\boldsymbol{\mathcal{M}}_v / dv` vanishes at `v = 0`
   (`loveImpedanceMatrix_deriv_zero`, `counterexample_loveImpedanceMatrix_deriv_zero`) and is
   strictly negative definite on the open interval `0 < v < \widehat{v}`
   (`thm_loveImpedanceMatrix_deriv_negDef_pos`).
2. **Theorem 4.4(3)(c) endpoint (`arXiv:2505.11103v2`, line 779)**:
   Part 3(c) is proved on the subsonic range `0 ≤ v < \widehat{v}` matching the outer premise
   (line 775), excluding the singular endpoint `v = \widehat{v}` where `\mathcal{X}_θ` fails
   positive definiteness (`thm_loveImpedanceMatrix_trace_and_real_quad_nonneg`).
3. **Theorem 4.4(3)(d) & 4.4(4) (`arXiv:2505.11103v2`, lines 780–787)**:
   Positive definiteness of `\boldsymbol{\mathcal{M}}_v` on `[0, \widehat{v})` (`\det \neq 0`) and
   existence of a root `\det \boldsymbol{\mathcal{M}}_v = 0` on `[0, \widehat{v})` cannot hold
   simultaneously at the root `v_*`: whenever `\det \boldsymbol{\mathcal{M}}_{v_*} = 0`,
   `\boldsymbol{\mathcal{M}}_v` is positive definite if and only if `0 \le v < v_*`
   (`thm_love_secular_unique_and_iff`). Subsonic uniqueness holds unconditionally, static
   positivity `\boldsymbol{\mathcal{M}}_0 \succ 0` holds under `HasPlanarStaticPositivity`
   (`thm_loveImpedanceMatrix_zero_posDef_of_planarStatic`), and `unitCosseratMaterial` at `k = 1`
   satisfies all strict 3D positivity hypotheses while having `\boldsymbol{\mathcal{M}}_v \succ 0`
   and `\det \boldsymbol{\mathcal{M}}_v \neq 0` across all `v \in [0, \widehat{v})`
   (`counterexample_unitCosseratMaterial_no_subsonic_love_wave`).
-/

public section

namespace Papers.arxiv_2505_11103

open Filter MeasureTheory Topology Matrix
open scoped ComplexOrder

/-! ### Subsection 4.2 (Eqs. (4.25), (4.30), (4.31)): Surface Impedance -/

/-- Love-wave `3 × 3` complex surface-impedance matrix `𝓜_v` associated with `(𝒳, 𝒴, 𝒵̃)`. -/
@[nolint defsWithUnderscore]
noncomputable def loveImpedanceMatrix (M : CosseratMaterial) (k v : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v)

theorem loveImpedanceMatrix_def (M : CosseratMaterial) (k v : ℝ) :
    loveImpedanceMatrix M k v =
      Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) := by rfl

/-- Love-wave `3 × 3` complex depth-decay generator `ℰ_v` associated with `(𝒳, 𝒴, 𝒵̃)`. -/
@[nolint defsWithUnderscore]
noncomputable def loveDecayGenerator (M : CosseratMaterial) (k v : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.surfaceDecayGenerator (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v)

theorem loveDecayGenerator_def (M : CosseratMaterial) (k v : ℝ) : loveDecayGenerator M k v =
    Matrix.surfaceDecayGenerator (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) := by rfl

/-- Rotated leading matrix `𝒳_θ = cos² θ 𝒳 - sin θ cos θ (𝒴 + 𝒴ᵀ) + sin² θ 𝒵̃`. -/
@[nolint defsWithUnderscore]
noncomputable def loveRotatedX (M : CosseratMaterial) (k v θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.strohRotatedT (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) θ

theorem loveRotatedX_def (M : CosseratMaterial) (k v θ : ℝ) :
    loveRotatedX M k v θ =
      Matrix.strohRotatedT (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) θ := by rfl

@[simp, grind =]
theorem loveRotatedX_apply (M : CosseratMaterial) (k v θ : ℝ) (i j : Fin 3) :
    loveRotatedX M k v θ i j =
      Real.cos θ ^ 2 * loveMatrixX M k i j -
        Real.sin θ * Real.cos θ * (loveMatrixY M k i j + loveMatrixY M k j i) +
        Real.sin θ ^ 2 * loveShiftedZ M k v i j := by
  rw [loveRotatedX_def M, Matrix.strohRotatedT_apply]

@[simp]
theorem loveRotatedX_zero (M : CosseratMaterial) (k v : ℝ) :
    loveRotatedX M k v 0 = loveMatrixX M k := by
  rw [loveRotatedX_def M, Matrix.strohRotatedT_zero]

@[simp]
theorem loveRotatedX_pi_div_two (M : CosseratMaterial) (k v : ℝ) :
    loveRotatedX M k v (Real.pi / 2) = loveShiftedZ M k v := by
  rw [loveRotatedX_def M, Matrix.strohRotatedT_pi_div_two]

theorem isSymm_loveRotatedX (M : CosseratMaterial) (k v θ : ℝ) :
    (loveRotatedX M k v θ).IsSymm := by
  rw [loveRotatedX_def]
  exact Matrix.isSymm_strohRotatedT (isSymm_loveMatrixX M k) (isSymm_loveShiftedZ M k v) θ

/-- Rotated coupling matrix `𝒴_θ = cos² θ 𝒴 + sin θ cos θ (𝒳 - 𝒵̃) - sin² θ 𝒴ᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def loveRotatedY (M : CosseratMaterial) (k v θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.strohRotatedR (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) θ

theorem loveRotatedY_def (M : CosseratMaterial) (k v θ : ℝ) :
    loveRotatedY M k v θ =
      Matrix.strohRotatedR (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) θ := by rfl

@[simp, grind =]
theorem loveRotatedY_apply (M : CosseratMaterial) (k v θ : ℝ) (i j : Fin 3) :
    loveRotatedY M k v θ i j =
      Real.cos θ ^ 2 * loveMatrixY M k i j +
        Real.sin θ * Real.cos θ * (loveMatrixX M k i j - loveShiftedZ M k v i j) -
        Real.sin θ ^ 2 * loveMatrixY M k j i := by
  rw [loveRotatedY_def M, Matrix.strohRotatedR_apply]

@[simp]
theorem loveRotatedY_zero (M : CosseratMaterial) (k v : ℝ) :
    loveRotatedY M k v 0 = loveMatrixY M k := by
  rw [loveRotatedY_def M, Matrix.strohRotatedR_zero]

@[simp]
theorem loveRotatedY_pi_div_two (M : CosseratMaterial) (k v : ℝ) :
    loveRotatedY M k v (Real.pi / 2) = -(loveMatrixY M k)ᵀ := by
  rw [loveRotatedY_def M, Matrix.strohRotatedR_pi_div_two]

/-- Rotated shifted stiffness matrix `𝒵̃_θ = cos² θ 𝒵̃ + sin θ cos θ (𝒴 + 𝒴ᵀ) + sin² θ 𝒳`. -/
@[nolint defsWithUnderscore]
noncomputable def loveRotatedShiftedZ (M : CosseratMaterial) (k v θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.strohRotatedQ (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) θ

theorem loveRotatedShiftedZ_def (M : CosseratMaterial) (k v θ : ℝ) :
    loveRotatedShiftedZ M k v θ =
      Matrix.strohRotatedQ (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) θ := by rfl

@[simp, grind =]
theorem loveRotatedShiftedZ_apply (M : CosseratMaterial) (k v θ : ℝ) (i j : Fin 3) :
    loveRotatedShiftedZ M k v θ i j =
      Real.cos θ ^ 2 * loveShiftedZ M k v i j +
        Real.sin θ * Real.cos θ * (loveMatrixY M k i j + loveMatrixY M k j i) +
        Real.sin θ ^ 2 * loveMatrixX M k i j := by
  rw [loveRotatedShiftedZ_def M, Matrix.strohRotatedQ_apply]

@[simp]
theorem loveRotatedShiftedZ_zero (M : CosseratMaterial) (k v : ℝ) :
    loveRotatedShiftedZ M k v 0 = loveShiftedZ M k v := by
  rw [loveRotatedShiftedZ_def M, Matrix.strohRotatedQ_zero]

@[simp]
theorem loveRotatedShiftedZ_pi_div_two (M : CosseratMaterial) (k v : ℝ) :
    loveRotatedShiftedZ M k v (Real.pi / 2) = loveMatrixX M k := by
  rw [loveRotatedShiftedZ_def M, Matrix.strohRotatedQ_pi_div_two]

theorem isSymm_loveRotatedShiftedZ (M : CosseratMaterial) (k v θ : ℝ) :
    (loveRotatedShiftedZ M k v θ).IsSymm := by
  rw [loveRotatedShiftedZ_def]
  exact Matrix.isSymm_strohRotatedQ (isSymm_loveMatrixX M k) (isSymm_loveShiftedZ M k v) θ

/-- `loveRotatedShiftedZ` agrees with the directional matrix `loveDirectionalShiftedZ`. -/
theorem loveRotatedShiftedZ_eq_loveDirectionalShiftedZ (M : CosseratMaterial) (k v θ : ℝ) :
    loveRotatedShiftedZ M k v θ = loveDirectionalShiftedZ M k v θ := by
  rw [loveDirectionalShiftedZ_eq_strohRotatedT M, loveRotatedShiftedZ_def M,
    Matrix.strohRotatedQ_eq_strohRotatedT_add_pi_div_two]

section IntegralFormula

open scoped Matrix.Norms.Elementwise

/-- Explicit Barnett–Lothe angular integral representation of `loveImpedanceMatrix` over `[0, π]`
in terms of `(loveRotatedX M k v θ)⁻¹` and `(loveRotatedY M k v θ)ᵀ`. -/
theorem loveImpedanceMatrix_eq_integral (M : CosseratMaterial) (k v : ℝ) :
    loveImpedanceMatrix M k v =
      (((∫ θ in (0 : ℝ)..Real.pi, (loveRotatedX M k v θ)⁻¹)⁻¹).map (algebraMap ℝ ℂ)) *
        (Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          Complex.I • (∫ θ in (0 : ℝ)..Real.pi,
            (loveRotatedX M k v θ)⁻¹ * (loveRotatedY M k v θ)ᵀ).map (algebraMap ℝ ℂ)) := by
  rw [loveImpedanceMatrix_def M, Matrix.surfaceImpedance_def, Matrix.barnettLotheH_def,
    Matrix.barnettLotheS_def]
  simp_rw [← loveRotatedX_def, ← loveRotatedY_def]

end IntegralFormula

open scoped Matrix.Norms.L2Operator

/-- Expression of the decay generator `ℰ_v = 𝒳⁻¹ (𝓜_v + i 𝒴ᵀ)` in terms of `𝓜_v`. -/
theorem loveDecayGenerator_eq_inv_mul (M : CosseratMaterial) (k v : ℝ) :
    loveDecayGenerator M k v =
      ((loveMatrixX M k)⁻¹).map (algebraMap ℝ ℂ) *
        (loveImpedanceMatrix M k v + Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) := by
  rw [loveDecayGenerator_def M, Matrix.surfaceDecayGenerator_def, loveImpedanceMatrix_def M]

/-- Recovery of `𝓜_v = 𝒳 ℰ_v - i 𝒴ᵀ` from `loveDecayGenerator` when `k ≠ 0`. -/
theorem loveImpedanceMatrix_eq_mul_decayGenerator {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) (v : ℝ) :
    loveImpedanceMatrix M k v =
      (loveMatrixX M k).map (algebraMap ℝ ℂ) * loveDecayGenerator M k v -
        Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ) := by
  rw [loveImpedanceMatrix_def, loveDecayGenerator_def]
  exact Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator (lemma_loveMatrixX_posDef hI hW hk)

/-- Equivalent double-negated form `𝓜_v = -(-𝒳 ℰ_v + i 𝒴ᵀ)` matching the boundary operator. -/
theorem loveImpedanceMatrix_eq_neg_mul_decayGenerator {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) (v : ℝ) :
    loveImpedanceMatrix M k v =
      -(-(loveMatrixX M k).map (algebraMap ℝ ℂ) * loveDecayGenerator M k v +
        Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) := by
  rw [loveImpedanceMatrix_eq_mul_decayGenerator hI hW hk v, Matrix.neg_mul]
  abel

/-! ### Theorem 4.4(1)–(2) & 4.4(3)(a)–(c): Riccati Analysis & Monotonicity -/

private lemma sub_map_loveShiftedZ (M : CosseratMaterial) (k v : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A - (loveShiftedZ M k v).map (algebraMap ℝ ℂ) =
      A - (loveMatrixZ M k).map (algebraMap ℝ ℂ) +
        ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [loveShiftedZ_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.one_apply, Complex.coe_algebraMap, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

private lemma sub_map_loveShiftedZ_mulVec (M : CosseratMaterial) (k v : ℝ)
    (u w : Fin 3 → ℂ) :
    u - (loveShiftedZ M k v).map (algebraMap ℝ ℂ) *ᵥ w =
      u - (loveMatrixZ M k).map (algebraMap ℝ ℂ) *ᵥ w +
        (((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ w := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Fin.isValue, loveShiftedZ_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.coe_algebraMap, smul_eq_mul]
  fin_cases i <;> simp <;> ring

/-- Subsonic quadratic matrix equation uniqueness and Hermiticity: for `0 < k` and
`0 ≤ v < limitingSpeed M k`, `loveDecayGenerator M k v` is the unique complex `3 × 3` matrix `E`
with spectrum in `{Re > 0}` solving `𝒳 E² - i (𝒴 + 𝒴ᵀ) E - 𝒵 + k² v² 1 = 0`, and
`loveImpedanceMatrix M k v = -(-𝒳 ℰ_v + i 𝒴ᵀ)` is Hermitian. -/
theorem thm_love_quadratic_matrix_eq_unique {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) :
    ((∀ μ ∈ spectrum ℂ (loveDecayGenerator M k v), 0 < μ.re) ∧
      (loveMatrixX M k).map (algebraMap ℝ ℂ) * loveDecayGenerator M k v ^ 2 -
        Complex.I • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ) *
          loveDecayGenerator M k v -
        (loveMatrixZ M k).map (algebraMap ℝ ℂ) +
        ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0) ∧
    (∃! E : Matrix (Fin 3) (Fin 3) ℂ,
      (∀ μ ∈ spectrum ℂ E, 0 < μ.re) ∧
        (loveMatrixX M k).map (algebraMap ℝ ℂ) * E ^ 2 -
          Complex.I • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ) * E -
          (loveMatrixZ M k).map (algebraMap ℝ ℂ) +
          ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0) ∧
    (loveImpedanceMatrix M k v).IsHermitian := by
  have hrot := isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' hv0 hv
  have hquad_gen : (loveMatrixX M k).map (algebraMap ℝ ℂ) * loveDecayGenerator M k v ^ 2 -
      Complex.I • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ) *
        loveDecayGenerator M k v -
      (loveMatrixZ M k).map (algebraMap ℝ ℂ) +
      ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
    rw [← sub_map_loveShiftedZ, loveDecayGenerator_def]
    exact hrot.quadratic_eq_surfaceDecayGenerator
  have hspec_gen : ∀ μ ∈ spectrum ℂ (loveDecayGenerator M k v), 0 < μ.re := by
    rw [loveDecayGenerator_def]
    exact hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator
  refine ⟨⟨hspec_gen, hquad_gen⟩, ⟨loveDecayGenerator M k v, ⟨hspec_gen, hquad_gen⟩, ?_⟩, ?_⟩
  · intro E ⟨hE_spec, hE_quad⟩
    rw [← sub_map_loveShiftedZ] at hE_quad
    rw [loveDecayGenerator_def]
    exact hrot.eq_surfaceDecayGenerator_of_quadratic_eq hE_spec hE_quad
  · rw [loveImpedanceMatrix_def]
    exact hrot.isHermitian_surfaceImpedance

/-- Subsonic algebraic Riccati uniqueness and initial-value equivalence: for `0 < k` and
`0 ≤ v < limitingSpeed M k`, `loveImpedanceMatrix M k v` (given by the angular integral) is
the unique `3 × 3` complex matrix `𝓜` solving `(𝓜 - i 𝒴) 𝒳⁻¹ (𝓜 + i 𝒴ᵀ) - 𝒵 + k² v² 1 = 0` whose
associated generator `𝒳⁻¹ (𝓜 + i 𝒴ᵀ)` has spectrum in `{Re > 0}`, and for every `y₀ : Fin 3 → ℂ`
the exponential profile `x₂ ↦ exp((-k * x₂) • loveDecayGenerator M k v) *ᵥ y₀` solves
`SatisfiesRescaledDepthSystem M k v` if and only if `loveImpedanceMatrix M k v *ᵥ y₀ = 0`. -/
theorem thm_love_riccati_eq_unique {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) :
    ((∀ μ ∈ spectrum ℂ (((loveMatrixX M k)⁻¹).map (algebraMap ℝ ℂ) *
        (loveImpedanceMatrix M k v + Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ))),
        0 < μ.re) ∧
      (loveImpedanceMatrix M k v - Complex.I • (loveMatrixY M k).map (algebraMap ℝ ℂ)) *
        ((loveMatrixX M k)⁻¹).map (algebraMap ℝ ℂ) *
        (loveImpedanceMatrix M k v + Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) -
        (loveMatrixZ M k).map (algebraMap ℝ ℂ) +
        ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0) ∧
    (∃! 𝓜 : Matrix (Fin 3) (Fin 3) ℂ,
      (∀ μ ∈ spectrum ℂ (((loveMatrixX M k)⁻¹).map (algebraMap ℝ ℂ) *
          (𝓜 + Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ))), 0 < μ.re) ∧
        (𝓜 - Complex.I • (loveMatrixY M k).map (algebraMap ℝ ℂ)) *
          ((loveMatrixX M k)⁻¹).map (algebraMap ℝ ℂ) *
          (𝓜 + Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) -
          (loveMatrixZ M k).map (algebraMap ℝ ℂ) +
          ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0) ∧
    ∀ y₀ : Fin 3 → ℂ,
      SatisfiesRescaledDepthSystem M k v
          (fun x₂ ↦ NormedSpace.exp ((-k * x₂) • loveDecayGenerator M k v) *ᵥ y₀) ↔
        loveImpedanceMatrix M k v *ᵥ y₀ = 0 := by
  have hrot := isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' hv0 hv
  have hspec : ∀ μ ∈ spectrum ℂ (((loveMatrixX M k)⁻¹).map (algebraMap ℝ ℂ) *
      (loveImpedanceMatrix M k v + Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ))),
      0 < μ.re := by
    rw [← loveDecayGenerator_eq_inv_mul, loveDecayGenerator_def]
    exact hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator
  have hric : (loveImpedanceMatrix M k v - Complex.I • (loveMatrixY M k).map (algebraMap ℝ ℂ)) *
      ((loveMatrixX M k)⁻¹).map (algebraMap ℝ ℂ) *
      (loveImpedanceMatrix M k v + Complex.I • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) -
      (loveMatrixZ M k).map (algebraMap ℝ ℂ) +
      ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
    rw [← sub_map_loveShiftedZ, loveImpedanceMatrix_def]
    exact hrot.riccati_eq_surfaceImpedance
  refine ⟨⟨hspec, hric⟩, ⟨loveImpedanceMatrix M k v, ⟨hspec, hric⟩, ?_⟩, fun y₀ ↦ ?_⟩
  · intro 𝓜 ⟨h𝓜_spec, h𝓜_ric⟩
    rw [← sub_map_loveShiftedZ] at h𝓜_ric
    rw [loveImpedanceMatrix_def]
    exact hrot.eq_surfaceImpedance_of_riccati_eq h𝓜_spec h𝓜_ric
  · rw [satisfiesRescaledDepthSystem_iff, loveDecayGenerator_def, loveImpedanceMatrix_def]
    have hbc_iff := hrot.boundary_traction_eq_zero_iff hk.ne' y₀
    dsimp only at hbc_iff
    rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec] at hbc_iff
    refine ⟨fun ⟨_, hbc⟩ ↦ hbc_iff.mp hbc, fun hker ↦ ⟨fun x₂ _ ↦ ?_, hbc_iff.mpr hker⟩⟩
    rw [← sub_map_loveShiftedZ_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    exact hrot.halfSpace_ode_surfaceDecayGenerator hk.ne' y₀ x₂

/-- Hermiticity of the Love surface-impedance matrix `𝓜_v` on `[0, limitingSpeed M k)`. -/
theorem thm_loveImpedanceMatrix_isHermitian {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) :
    (loveImpedanceMatrix M k v).IsHermitian := by
  rw [loveImpedanceMatrix_def]
  exact (isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' hv0 hv
    |>.isHermitian_surfaceImpedance)

/-- Strict negative definiteness of `d𝓜_v / dv` on the open subsonic interval
`0 < v < limitingSpeed M k`. -/
theorem thm_loveImpedanceMatrix_deriv_negDef_pos {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 < v) (hv : v < limitingSpeed M k) :
    (-deriv (loveImpedanceMatrix M k) v).PosDef := by
  have hrot := isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' hv0.le hv
  rw [loveShiftedZ_def] at hrot
  have hfun : loveImpedanceMatrix M k = fun u : ℝ ↦
      Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
        (loveMatrixZ M k - (k ^ 2 * u ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    ext u i j; rw [loveImpedanceMatrix_def, loveShiftedZ_def]
  rw [hfun]
  exact Matrix.posDef_neg_deriv_surfaceImpedance_speed Matrix.PosDef.one hk.ne' hv0 hrot

/-- Vanishing of the speed derivative `d𝓜_v / dv` at `v = 0` for every `k > 0`. -/
theorem loveImpedanceMatrix_deriv_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k : ℝ} (hk : 0 < k) :
    deriv (loveImpedanceMatrix M k) 0 = 0 := by
  have hlim_pos := (limitingSpeed_pos_and_attained hI hW hk.ne').1
  have hrot0 := isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' le_rfl hlim_pos
  have hZ0 : loveShiftedZ M k 0 = loveMatrixZ M k := by
    ext i j; simp [loveShiftedZ_apply]
  rw [hZ0] at hrot0
  have hfun : loveImpedanceMatrix M k = fun u : ℝ ↦
      Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
        (loveMatrixZ M k - (k ^ 2 * u ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    ext u i j; rw [loveImpedanceMatrix_def, loveShiftedZ_def]
  rw [hfun]
  exact Matrix.deriv_surfaceImpedance_speed_zero k Matrix.isSymm_one hrot0

/-- Genuine-carrier counterexample at `v = 0`: `unitCosseratMaterial` at `k = 1` satisfies
all strict 3D and planar positivity assumptions and `0 ∈ [0, limitingSpeed)`, yet
`deriv (loveImpedanceMatrix unitCosseratMaterial 1) 0 = 0`, so `d𝓜_v / dv` is not negative
definite at `v = 0`. -/
theorem counterexample_loveImpedanceMatrix_deriv_zero :
    unitCosseratMaterial.HasPositiveInertia ∧
    unitCosseratMaterial.HasPositiveEnergy ∧
    unitCosseratMaterial.HasWaveConditions ∧
    (0 : ℝ) ∈ Set.Ico 0 (limitingSpeed unitCosseratMaterial 1) ∧
    deriv (loveImpedanceMatrix unitCosseratMaterial 1) 0 = 0 ∧
    ¬ (-deriv (loveImpedanceMatrix unitCosseratMaterial 1) 0).PosDef := by
  have hI := unitCosseratMaterial_hasPositiveInertia
  have hE := unitCosseratMaterial_hasPositiveEnergy
  have hW := unitCosseratMaterial_hasWaveConditions
  have hlim := (limitingSpeed_pos_and_attained hI hW one_ne_zero).1
  have hd0 := loveImpedanceMatrix_deriv_zero hI hW zero_lt_one
  refine ⟨hI, hE, hW, ⟨le_rfl, hlim⟩, hd0, ?_⟩
  rw [hd0, neg_zero]
  intro hpd
  have he0 : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 0)
  have hpos := hpd.dotProduct_mulVec_pos he0
  simp at hpos

/-- Positivity of `tr(𝓜_v)` and of real quadratic forms `⟪w, 𝓜_v w⟫` across the subsonic range
`0 ≤ v < limitingSpeed M k`. -/
theorem thm_loveImpedanceMatrix_trace_and_real_quad_nonneg {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) :
    ((loveImpedanceMatrix M k v).trace).im = 0 ∧
    0 < ((loveImpedanceMatrix M k v).trace).re ∧
    0 ≤ ((loveImpedanceMatrix M k v).trace).re ∧
    (∀ w : Fin 3 → ℝ,
      (star (fun i ↦ (w i : ℂ)) ⬝ᵥ (loveImpedanceMatrix M k v *ᵥ fun i ↦ (w i : ℂ))).im = 0 ∧
      0 ≤ (star (fun i ↦ (w i : ℂ)) ⬝ᵥ (loveImpedanceMatrix M k v *ᵥ fun i ↦ (w i : ℂ))).re) ∧
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      0 < (star (fun i ↦ (w i : ℂ)) ⬝ᵥ (loveImpedanceMatrix M k v *ᵥ fun i ↦ (w i : ℂ))).re) := by
  have hrot := isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' hv0 hv
  rw [loveImpedanceMatrix_def]
  have htr_pos : 0 < (Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
      (loveShiftedZ M k v)).trace.re := Matrix.re_trace_surfaceImpedance_pos hrot
  exact ⟨Matrix.im_trace_surfaceImpedance_eq_zero hrot, htr_pos, htr_pos.le,
    fun w ↦ ⟨Matrix.im_dotProduct_surfaceImpedance_real_eq_zero hrot w,
      Matrix.re_dotProduct_surfaceImpedance_real_nonneg hrot w⟩,
    fun _ hw ↦ Matrix.re_dotProduct_surfaceImpedance_real_pos hrot hw⟩

/-! ### Static Positivity via Schur Complement, `Foam@0.18mm`, & Secular Uniqueness -/

private lemma loveRawX_inv_eq {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) :
    (loveRawX M k)⁻¹ = Matrix.diagonal
      ![(k ^ 2 * (M.μ_e + M.μ_c))⁻¹,
        (k ^ 2 * (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂)))⁻¹,
        (k ^ 2 * (M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃)))⁻¹] := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨_, _, hL, _⟩
  rcases (CosseratMaterial.hasWaveConditions_iff M).mp hW with ⟨hμe, hμc, hα₁₂, hα₁₃⟩
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hd0 : k ^ 2 * (M.μ_e + M.μ_c) ≠ 0 := by positivity
  have hd1 : k ^ 2 * (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂)) ≠ 0 := by positivity
  have hd2 : k ^ 2 * (M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃)) ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  rw [loveRawX_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i
  · exact mul_inv_cancel₀ hd0
  · exact mul_inv_cancel₀ hd1
  · exact mul_inv_cancel₀ hd2

private lemma loveMatrixX_inv_eq_congruence {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) :
    (loveMatrixX M k)⁻¹ = inertiaSqrtMatrix M * (loveRawX M k)⁻¹ * inertiaSqrtMatrix M := by
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  have hraw_det : IsUnit (loveRawX M k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (lemma_loveRawX_posDef hI hW hk).isUnit
  refine Matrix.inv_eq_right_inv ?_
  calc loveMatrixX M k * (inertiaSqrtMatrix M * (loveRawX M k)⁻¹ * inertiaSqrtMatrix M)
      = inertiaInvSqrtMatrix M * loveRawX M k *
          (inertiaInvSqrtMatrix M * inertiaSqrtMatrix M) *
          (loveRawX M k)⁻¹ * inertiaSqrtMatrix M := by
        rw [loveMatrixX_eq_congruence hI hμe k]; simp only [Matrix.mul_assoc]
    _ = inertiaInvSqrtMatrix M * (loveRawX M k * (loveRawX M k)⁻¹) * inertiaSqrtMatrix M := by
        rw [inertiaInvSqrtMatrix_mul_sqrt hI hμe]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hraw_det, Matrix.mul_one,
          inertiaInvSqrtMatrix_mul_sqrt hI hμe]

private lemma loveStaticSchur_eq_congruence {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) :
    loveMatrixZ M k - loveMatrixY M k * (loveMatrixX M k)⁻¹ * (loveMatrixY M k)ᵀ =
      inertiaInvSqrtMatrix M *
        (loveRawZ M k - loveRawY M k * (loveRawX M k)⁻¹ * (loveRawY M k)ᵀ) *
        inertiaInvSqrtMatrix M := by
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  have hYt : (loveMatrixY M k)ᵀ =
      inertiaInvSqrtMatrix M * (loveRawY M k)ᵀ * inertiaInvSqrtMatrix M := by
    rw [loveMatrixY_eq_congruence hI hμe k, Matrix.transpose_mul, Matrix.transpose_mul,
      (isSymm_inertiaInvSqrtMatrix M).eq, Matrix.mul_assoc]
  have hprod : loveMatrixY M k * (loveMatrixX M k)⁻¹ * (loveMatrixY M k)ᵀ =
      inertiaInvSqrtMatrix M * (loveRawY M k * (loveRawX M k)⁻¹ * (loveRawY M k)ᵀ) *
        inertiaInvSqrtMatrix M := by
    calc loveMatrixY M k * (loveMatrixX M k)⁻¹ * (loveMatrixY M k)ᵀ
        = inertiaInvSqrtMatrix M * loveRawY M k *
            (inertiaInvSqrtMatrix M * inertiaSqrtMatrix M) * (loveRawX M k)⁻¹ *
            (inertiaSqrtMatrix M * inertiaInvSqrtMatrix M) * (loveRawY M k)ᵀ *
            inertiaInvSqrtMatrix M := by
          rw [hYt, loveMatrixY_eq_congruence hI hμe k, loveMatrixX_inv_eq_congruence hI hW hk]
          simp only [Matrix.mul_assoc]
      _ = inertiaInvSqrtMatrix M * (loveRawY M k * (loveRawX M k)⁻¹ * (loveRawY M k)ᵀ) *
            inertiaInvSqrtMatrix M := by
          rw [inertiaInvSqrtMatrix_mul_sqrt hI hμe, inertiaSqrtMatrix_mul_invSqrt hI hμe]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [loveMatrixZ_eq_congruence hI hμe k, hprod, ← Matrix.sub_mul, ← Matrix.mul_sub]

/-- Under `HasPositiveInertia`, `HasPlanarStaticPositivity`, and `0 < k`, the static Schur
complement `𝒵 - 𝒴 𝒳⁻¹ 𝒴ᵀ` is symmetric positive definite. -/
theorem loveStaticSchur_posDef_of_planarStatic {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hP : M.HasPlanarStaticPositivity) {k : ℝ} (hk : 0 < k) :
    (loveMatrixZ M k - loveMatrixY M k * (loveMatrixX M k)⁻¹ * (loveMatrixY M k)ᵀ).PosDef := by
  have hW := hP.hasWaveConditions
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, hL, hτ⟩
  rcases (CosseratMaterial.hasPlanarStaticPositivity_iff M).mp hP with
    ⟨hμe, hμc, hα₁, hα₂, hα₁₃⟩
  have hα12_pos : 0 < M.α₁ + M.α₂ := by linarith
  have h2α13_pos : 0 < 2 * M.α₁ + M.α₃ := by linarith
  have hμec_pos : 0 < M.μ_e + M.μ_c := by linarith
  let Sraw := loveRawZ M k - loveRawY M k * (loveRawX M k)⁻¹ * (loveRawY M k)ᵀ
  have hSraw_symm : Sraw.IsSymm := by
    dsimp only [Sraw]
    rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_loveRawZ M k).eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      (isSymm_loveRawX M k).eq, Matrix.mul_assoc]
  have hSraw_pd : Sraw.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSraw_symm) fun w hw ↦ ?_
    rw [star_trivial]
    set c₁ : ℝ := 4 * k ^ 2 * M.μ_e * M.L_c ^ 2 * M.α₁ * (M.α₁ + M.α₃) / (2 * M.α₁ + M.α₃) +
      4 * M.μ_e * M.μ_c / (M.μ_e + M.μ_c)
    set c₂ : ℝ := 4 * k ^ 2 * M.μ_e * M.L_c ^ 2 * M.α₁ * M.α₂ / (M.α₁ + M.α₂)
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
    have hquad : w ⬝ᵥ Sraw *ᵥ w =
        k ^ 2 * M.μ_e * w 0 ^ 2 + M.μ_c * (k * w 0 + 2 * w 2) ^ 2 +
          c₁ * w 1 ^ 2 + c₂ * w 2 ^ 2 := by
      dsimp only [Sraw, c₁, c₂]
      rw [loveRawX_inv_eq hI hW hk.ne']
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue,
        loveRawZ_apply_00, loveRawZ_apply_01, loveRawZ_apply_02, loveRawZ_apply_10,
        loveRawZ_apply_11, loveRawZ_apply_12, loveRawZ_apply_20, loveRawZ_apply_21,
        loveRawZ_apply_22, loveRawY_apply_00, loveRawY_apply_01, loveRawY_apply_02,
        loveRawY_apply_10, loveRawY_apply_11, loveRawY_apply_12, loveRawY_apply_20,
        loveRawY_apply_21, loveRawY_apply_22, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, ← one_div]
      field_simp (discharger := first | positivity | linarith)
      ring
    rw [hquad]
    have ht0 : 0 ≤ k ^ 2 * M.μ_e * w 0 ^ 2 := by positivity
    have ht_mid : 0 ≤ M.μ_c * (k * w 0 + 2 * w 2) ^ 2 := by positivity
    have ht1 : 0 ≤ c₁ * w 1 ^ 2 := mul_nonneg hc₁_pos.le (sq_nonneg _)
    have ht2 : 0 ≤ c₂ * w 2 ^ 2 := mul_nonneg hc₂_pos.le (sq_nonneg _)
    by_cases hw0 : w 0 ≠ 0
    · linarith [mul_pos (by positivity : 0 < k ^ 2 * M.μ_e) (sq_pos_of_ne_zero hw0)]
    · push Not at hw0
      by_cases hw1 : w 1 ≠ 0
      · linarith [mul_pos hc₁_pos (sq_pos_of_ne_zero hw1)]
      · push Not at hw1
        have hw2 : w 2 ≠ 0 := fun h2 ↦ hw (by ext i; fin_cases i <;> simp [hw0, hw1, h2])
        linarith [mul_pos hc₂_pos (sq_pos_of_ne_zero hw2)]
  rw [loveStaticSchur_eq_congruence hI hW hk.ne']
  have hSinv_symm := isSymm_inertiaInvSqrtMatrix M
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm.eq,
        hSraw_symm.eq, Matrix.mul_assoc]))
    fun x hx ↦ ?_
  have hSx_ne : inertiaInvSqrtMatrix M *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have h1 : inertiaSqrtMatrix M *ᵥ (inertiaInvSqrtMatrix M *ᵥ x) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, inertiaSqrtMatrix_mul_invSqrt hI hμe, Matrix.one_mulVec] at h1)
  have hquad : x ⬝ᵥ (inertiaInvSqrtMatrix M * Sraw * inertiaInvSqrtMatrix M) *ᵥ x =
      (inertiaInvSqrtMatrix M *ᵥ x) ⬝ᵥ Sraw *ᵥ (inertiaInvSqrtMatrix M *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hSinv_symm.eq]
  rw [star_trivial]
  dsimp only [Sraw] at hquad
  rw [hquad]
  simpa only [star_trivial] using hSraw_pd.dotProduct_mulVec_pos hSx_ne

/-- Static surface-impedance positivity: under `HasPositiveInertia`, `HasPlanarStaticPositivity`
(in particular under `HasPositiveEnergy`), and `0 < k`, `loveImpedanceMatrix M k 0` is positive
definite and `0 < ((loveImpedanceMatrix M k 0).det).re`. -/
theorem thm_loveImpedanceMatrix_zero_posDef_of_planarStatic {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hP : M.HasPlanarStaticPositivity) {k : ℝ} (hk : 0 < k) :
    (loveImpedanceMatrix M k 0).PosDef ∧ 0 < ((loveImpedanceMatrix M k 0).det).re := by
  have hW := hP.hasWaveConditions
  have hlim := (limitingSpeed_pos_and_attained hI hW hk.ne').1
  have hrot0 := isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' le_rfl hlim
  have hZ0 : loveShiftedZ M k 0 = loveMatrixZ M k := by ext i j; simp [loveShiftedZ_apply]
  have hpd : (loveImpedanceMatrix M k 0).PosDef := by
    rw [loveImpedanceMatrix_def]
    refine hrot0.posDef_surfaceImpedance_of_posDef_schur ?_
    rw [hZ0]
    exact loveStaticSchur_posDef_of_planarStatic hI hP hk
  refine ⟨hpd, ?_⟩
  rw [loveImpedanceMatrix_def] at hpd ⊢
  exact hrot0.posDef_surfaceImpedance_iff_re_det_pos_fin3.mp hpd

/-- Experimental Lakes dense polyurethane `Foam@0.18mm` at wavenumber `k = 1 / 2` has a strictly
positive-definite static impedance `loveImpedanceMatrix foamCosseratMaterial (1 / 2) 0`
despite violating 3D `HasPositiveEnergy`. -/
theorem foamCosseratMaterial_loveImpedanceMatrix_zero_posDef :
    (loveImpedanceMatrix foamCosseratMaterial (1 / 2) 0).PosDef ∧
      0 < ((loveImpedanceMatrix foamCosseratMaterial (1 / 2) 0).det).re :=
  thm_loveImpedanceMatrix_zero_posDef_of_planarStatic
    foamCosseratMaterial_hasPositiveInertia foamCosseratMaterial_hasPlanarStaticPositivity
    (by norm_num)

/-- Concrete Cosserat material satisfying `HasPositiveInertia` and `HasWaveConditions` while
violating `HasPlanarStaticPositivity` (`α₁ = -1 < 0`, `α₁ + α₂ = 1 > 0`, `2 α₁ + α₃ = 1 > 0`). -/
@[nolint defsWithUnderscore]
def waveOnlyCosseratMaterial : CosseratMaterial := ⟨1, 1, 1, 1, -1, 2, 3, 1, 1, 1⟩

theorem waveOnlyCosseratMaterial_def :
    waveOnlyCosseratMaterial = ⟨1, 1, 1, 1, -1, 2, 3, 1, 1, 1⟩ := by rfl

/-- Under `HasWaveConditions` alone without `HasPlanarStaticPositivity`, the static Schur
complement `𝒵 - 𝒴 𝒳⁻¹ 𝒴ᵀ` can fail to be `PosDef`, witnessed by `waveOnlyCosseratMaterial`
at `k = 2`. -/
theorem counterexample_waveOnly_staticSchur_not_posDef :
    waveOnlyCosseratMaterial.HasPositiveInertia ∧
    waveOnlyCosseratMaterial.HasWaveConditions ∧
    ¬ waveOnlyCosseratMaterial.HasPlanarStaticPositivity ∧
    ¬ (loveMatrixZ waveOnlyCosseratMaterial 2 -
        loveMatrixY waveOnlyCosseratMaterial 2 *
          (loveMatrixX waveOnlyCosseratMaterial 2)⁻¹ *
          (loveMatrixY waveOnlyCosseratMaterial 2)ᵀ).PosDef := by
  have hI : waveOnlyCosseratMaterial.HasPositiveInertia := by
    norm_num [CosseratMaterial.hasPositiveInertia_iff, waveOnlyCosseratMaterial_def]
  have hW : waveOnlyCosseratMaterial.HasWaveConditions := by
    norm_num [CosseratMaterial.hasWaveConditions_iff, waveOnlyCosseratMaterial_def]
  have hnP : ¬ waveOnlyCosseratMaterial.HasPlanarStaticPositivity := by
    norm_num [CosseratMaterial.hasPlanarStaticPositivity_iff, waveOnlyCosseratMaterial_def]
  refine ⟨hI, hW, hnP, fun hpd ↦ ?_⟩
  have hk2 : (2 : ℝ) ≠ 0 := by norm_num
  have hSinv1 : inertiaInvSqrtMatrix waveOnlyCosseratMaterial = 1 := by
    rw [inertiaInvSqrtMatrix_def, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num [waveOnlyCosseratMaterial_def]
  rw [loveStaticSchur_eq_congruence hI hW hk2, hSinv1, Matrix.one_mul,
    Matrix.mul_one, loveRawX_inv_eq hI hW hk2] at hpd
  let e₁ : Fin 3 → ℝ := ![0, 1, 0]
  have he₁ : e₁ ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [e₁] using congrFun h0 1)
  have hpos := hpd.dotProduct_mulVec_pos he₁
  simp only [e₁, star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue,
    waveOnlyCosseratMaterial_def, loveRawZ_def, loveRawY_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at hpos
  norm_num at hpos

/-- Unconditional subsonic Love-wave uniqueness, sharp secular root existence criterion, and
subcritical positive-definiteness characterization on `[0, limitingSpeed M k)`. -/
theorem thm_love_secular_unique_and_iff {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k : ℝ} (hk : 0 < k) :
    (∀ u ∈ Set.Ico 0 (limitingSpeed M k), ∀ v ∈ Set.Ico 0 (limitingSpeed M k),
      (loveImpedanceMatrix M k u).det = 0 → (loveImpedanceMatrix M k v).det = 0 → u = v) ∧
    ((∃! v : ℝ, v ∈ Set.Ico 0 (limitingSpeed M k) ∧ (loveImpedanceMatrix M k v).det = 0) ↔
      0 ≤ ((loveImpedanceMatrix M k 0).det).re ∧
        ∃ v₁ ∈ Set.Ico 0 (limitingSpeed M k), ((loveImpedanceMatrix M k v₁).det).re ≤ 0) ∧
    (M.HasPlanarStaticPositivity →
      ((∃! v : ℝ, v ∈ Set.Ioo 0 (limitingSpeed M k) ∧ (loveImpedanceMatrix M k v).det = 0) ↔
        ∃ v₁ ∈ Set.Ico 0 (limitingSpeed M k), ((loveImpedanceMatrix M k v₁).det).re ≤ 0)) ∧
    (∀ vStar ∈ Set.Ico 0 (limitingSpeed M k), (loveImpedanceMatrix M k vStar).det = 0 →
      ∀ v ∈ Set.Ico 0 (limitingSpeed M k),
        ((loveImpedanceMatrix M k v).PosDef ↔ v < vStar) ∧
          (vStar < v → ((loveImpedanceMatrix M k v).det).re < 0)) := by
  have hvHat : 0 < limitingSpeed M k := (limitingSpeed_pos_and_attained hI hW hk.ne').1
  have hrot : ∀ v ∈ Set.Ico 0 (limitingSpeed M k),
      Matrix.IsRotationalPosDef (loveMatrixX M k) (loveMatrixY M k)
        (loveMatrixZ M k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun v hv ↦ by
    rw [← loveShiftedZ_def]
    exact isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' hv.1 hv.2
  have hM_eq : ∀ v : ℝ, loveImpedanceMatrix M k v =
      Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
        (loveMatrixZ M k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun v ↦ by
    rw [loveImpedanceMatrix_def, loveShiftedZ_def]
  have huniq : ∀ u ∈ Set.Ico 0 (limitingSpeed M k), ∀ v ∈ Set.Ico 0 (limitingSpeed M k),
      (loveImpedanceMatrix M k u).det = 0 → (loveImpedanceMatrix M k v).det = 0 → u = v := by
    intro u hu v hv hdu hdv
    rw [hM_eq] at hdu hdv
    exact Matrix.subsingleton_secular_roots_fin3 hk.ne' Matrix.PosDef.one hrot hu hv hdu hdv
  have hiff_ico :
      (∃! v : ℝ, v ∈ Set.Ico 0 (limitingSpeed M k) ∧ (loveImpedanceMatrix M k v).det = 0) ↔
        0 ≤ ((loveImpedanceMatrix M k 0).det).re ∧
          ∃ v₁ ∈ Set.Ico 0 (limitingSpeed M k), ((loveImpedanceMatrix M k v₁).det).re ≤ 0 := by
    simp_rw [hM_eq]
    exact Matrix.existsUnique_secular_root_fin3_iff hvHat hk.ne' Matrix.PosDef.one hrot
  refine ⟨huniq, hiff_ico, fun hP ↦ ?_, fun vStar hvStar hdetStar v hv ↦ ?_⟩
  · obtain ⟨hpd0, hd0_pos⟩ := thm_loveImpedanceMatrix_zero_posDef_of_planarStatic hI hP hk
    have hd0_ne : (loveImpedanceMatrix M k 0).det ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hd0_pos; exact lt_irrefl 0 hd0_pos
    constructor
    · rintro ⟨vStar, ⟨hvStar, hdetStar⟩, _⟩
      exact ⟨vStar, ⟨hvStar.1.le, hvStar.2⟩, by rw [hdetStar, Complex.zero_re]⟩
    · intro hex
      obtain ⟨vStar, ⟨hvStar, hdetStar⟩, hvStar_uniq⟩ := hiff_ico.mpr ⟨hd0_pos.le, hex⟩
      have hv_pos : 0 < vStar := lt_of_le_of_ne hvStar.1 fun h0 ↦ hd0_ne (h0 ▸ hdetStar)
      exact ⟨vStar, ⟨⟨hv_pos, hvStar.2⟩, hdetStar⟩, fun u ⟨hu_ioo, hu_det⟩ ↦
        hvStar_uniq u ⟨⟨hu_ioo.1.le, hu_ioo.2⟩, hu_det⟩⟩
  · rw [hM_eq vStar] at hdetStar
    rw [hM_eq v]
    exact ⟨Matrix.posDef_surfaceImpedance_iff_lt_secular_root_fin3 hk.ne' Matrix.PosDef.one hrot
        hvStar hdetStar hv,
      Matrix.re_det_surfaceImpedance_lt_zero_of_gt_secular_root_fin3 hk.ne' Matrix.PosDef.one hrot
        hvStar hdetStar hv⟩

/-! ### Genuine-Carrier Counterexample to Unconditional Existence (Theorem 4.4(4)) -/

/-- On `unitCosseratMaterial` at wavenumber `k = 1`, all strict 3D and planar Cosserat positivity
conditions (`HasPositiveInertia`, `HasPositiveEnergy`, `HasWaveConditions`) hold, yet for every
subsonic speed `v ∈ [0, limitingSpeed unitCosseratMaterial 1)`, `loveImpedanceMatrix` is strictly
positive definite and nonsingular, so no subsonic Love wave exists. -/
theorem counterexample_unitCosseratMaterial_no_subsonic_love_wave :
    unitCosseratMaterial.HasPositiveInertia ∧
    unitCosseratMaterial.HasPositiveEnergy ∧
    unitCosseratMaterial.HasWaveConditions ∧
    (∀ v ∈ Set.Ico 0 (limitingSpeed unitCosseratMaterial 1),
      (loveImpedanceMatrix unitCosseratMaterial 1 v).PosDef ∧
        (loveImpedanceMatrix unitCosseratMaterial 1 v).det ≠ 0) ∧
    ¬ ∃ v ∈ Set.Ico 0 (limitingSpeed unitCosseratMaterial 1),
        (loveImpedanceMatrix unitCosseratMaterial 1 v).det = 0 := by
  have hI := unitCosseratMaterial_hasPositiveInertia
  have hE := unitCosseratMaterial_hasPositiveEnergy
  have hW := unitCosseratMaterial_hasWaveConditions
  have hX_inv : (loveMatrixX unitCosseratMaterial 1)⁻¹ =
      Matrix.diagonal ![1 / 2, 1 / 4, 1 / 5] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [loveMatrixX_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hall : ∀ v ∈ Set.Ico 0 (limitingSpeed unitCosseratMaterial 1),
      (loveImpedanceMatrix unitCosseratMaterial 1 v).PosDef ∧
        (loveImpedanceMatrix unitCosseratMaterial 1 v).det ≠ 0 := by
    intro v hv
    have hrot := isRotationalPosDef_love_of_lt_limitingSpeed hI hW one_ne_zero hv.1 hv.2
    have hθ0 : (0 : ℝ) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
      have hpi := Real.pi_pos; constructor <;> linarith
    have hZdir_pd := prop_loveDirectionalShiftedZ_posDef hI hW one_ne_zero hv.1 hv.2 hθ0
    have hZdir_eq : loveDirectionalShiftedZ unitCosseratMaterial 1 v 0 =
        loveShiftedZ unitCosseratMaterial 1 v := by
      rw [← loveRotatedShiftedZ_eq_loveDirectionalShiftedZ, loveRotatedShiftedZ_zero]
    rw [hZdir_eq] at hZdir_pd
    have hv_sq_lt : v ^ 2 < 2 := by
      let e₀ : Fin 3 → ℝ := ![1, 0, 0]
      have he₀ : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [e₀] using congrFun h0 0)
      have hq := hZdir_pd.dotProduct_mulVec_pos he₀
      simp only [e₀, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
        loveShiftedZ_apply, loveMatrixZ_apply_00, loveMatrixZ_apply_01, loveMatrixZ_apply_02,
        unitCosseratMaterial_μ_e, unitCosseratMaterial_μ_c, unitCosseratMaterial_ρ,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte] at hq
      linarith
    let S := loveShiftedZ unitCosseratMaterial 1 v -
      loveMatrixY unitCosseratMaterial 1 * (loveMatrixX unitCosseratMaterial 1)⁻¹ *
        (loveMatrixY unitCosseratMaterial 1)ᵀ
    have hS_symm : S.IsSymm := by
      dsimp only [S]
      rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_loveShiftedZ _ _ _).eq,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, (isSymm_loveMatrixX _ _).eq, Matrix.mul_assoc]
    have hS_pd : S.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS_symm) fun w hw ↦ ?_
      rw [star_trivial]
      let w' : Fin 3 → ℝ := ![w 0, 0, w 2]
      have hsplit : w ⬝ᵥ S *ᵥ w =
          w' ⬝ᵥ loveShiftedZ unitCosseratMaterial 1 v *ᵥ w' + (34 / 5 - v ^ 2) * w 1 ^ 2 := by
        dsimp only [S, w']
        rw [hX_inv]
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue,
          loveShiftedZ_apply, loveMatrixZ_apply_00, loveMatrixZ_apply_01, loveMatrixZ_apply_02,
          loveMatrixZ_apply_10, loveMatrixZ_apply_11, loveMatrixZ_apply_12, loveMatrixZ_apply_20,
          loveMatrixZ_apply_21, loveMatrixZ_apply_22, loveMatrixY_apply_00, loveMatrixY_apply_01,
          loveMatrixY_apply_02, loveMatrixY_apply_10, loveMatrixY_apply_11, loveMatrixY_apply_12,
          loveMatrixY_apply_20, loveMatrixY_apply_21, loveMatrixY_apply_22,
          unitCosseratMaterial_μ_e, unitCosseratMaterial_μ_c, unitCosseratMaterial_L_c,
          unitCosseratMaterial_α₁, unitCosseratMaterial_α₂, unitCosseratMaterial_α₃,
          unitCosseratMaterial_ρ, unitCosseratMaterial_j, unitCosseratMaterial_τ_c,
          Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte, mul_one, Real.sqrt_one]
        ring
      rw [hsplit]
      by_cases hw' : w' = 0
      · have hw0 : w 0 = 0 := by simpa [w'] using congrFun hw' 0
        have hw2 : w 2 = 0 := by simpa [w'] using congrFun hw' 2
        have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (by ext i; fin_cases i <;> simp [hw0, h1, hw2])
        rw [hw', zero_dotProduct, zero_add]
        exact mul_pos (by linarith) (sq_pos_of_ne_zero hw1)
      · have hp := hZdir_pd.dotProduct_mulVec_pos hw'
        rw [star_trivial] at hp
        have hnn : 0 ≤ (34 / 5 - v ^ 2) * w 1 ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        linarith
    have hM_pd : (loveImpedanceMatrix unitCosseratMaterial 1 v).PosDef := by
      rw [loveImpedanceMatrix_def]
      exact hrot.posDef_surfaceImpedance_of_posDef_schur hS_pd
    have hdet_pos : 0 < ((loveImpedanceMatrix unitCosseratMaterial 1 v).det).re := by
      rw [loveImpedanceMatrix_def] at hM_pd ⊢
      exact hrot.posDef_surfaceImpedance_iff_re_det_pos_fin3.mp hM_pd
    refine ⟨hM_pd, fun hdet0 ↦ ?_⟩
    rw [hdet0, Complex.zero_re] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  exact ⟨hI, hE, hW, hall, fun ⟨v, hv, hdet0⟩ ↦ (hall v hv).2 hdet0⟩

/-! ### Exponential Depth Decay & Reconstructed Love-Wave Solution (Eq. (4.23), §5.1) -/

/-- Inertia-normalized exponential depth profile `y(x₂) = exp((-k * x₂) • ℰ_v) *ᵥ y₀`. -/
@[nolint defsWithUnderscore]
noncomputable def loveDepthProfileY (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ)
    (x₂ : ℝ) : Fin 3 → ℂ :=
  NormedSpace.exp ((-k * x₂) • loveDecayGenerator M k v) *ᵥ y₀

theorem loveDepthProfileY_def (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) (x₂ : ℝ) :
    loveDepthProfileY M k v y₀ x₂ =
      NormedSpace.exp ((-k * x₂) • loveDecayGenerator M k v) *ᵥ y₀ := by rfl

@[simp, grind =]
theorem loveDepthProfileY_zero (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    loveDepthProfileY M k v y₀ 0 = y₀ := by
  simp [loveDepthProfileY_def M]

/-- Unrescaled exponential depth profile `z(x₂) = Î^{-1/2} y(x₂)` in ordering `(z₃, z₁, z₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def loveDepthProfileZ (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ)
    (x₂ : ℝ) : Fin 3 → ℂ :=
  (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) *ᵥ loveDepthProfileY M k v y₀ x₂

theorem loveDepthProfileZ_def (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) (x₂ : ℝ) :
    loveDepthProfileZ M k v y₀ x₂ =
      (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) *ᵥ loveDepthProfileY M k v y₀ x₂ := by rfl

@[simp, grind =]
theorem loveDepthProfileZ_zero (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    loveDepthProfileZ M k v y₀ 0 = (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) *ᵥ y₀ := by
  rw [loveDepthProfileZ_def M, loveDepthProfileY_zero M]

/-- Reconstructed real Love-wave displacement `u₃(x₁, x₂, t) = Re(i z₃(x₂) exp(i k (x₁ - v t)))`
associated with initial amplitude `y₀`. -/
@[nolint defsWithUnderscore]
noncomputable def loveWaveU3 (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ)
    (x₁ x₂ t : ℝ) : ℝ :=
  (Complex.I * loveDepthProfileZ M k v y₀ x₂ 0 *
    Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re

theorem loveWaveU3_def (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    loveWaveU3 M k v y₀ = fun x₁ x₂ t : ℝ ↦
      (Complex.I * loveDepthProfileZ M k v y₀ x₂ 0 *
        Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re := by rfl

@[simp, grind =]
theorem loveWaveU3_apply (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) (x₁ x₂ t : ℝ) :
    loveWaveU3 M k v y₀ x₁ x₂ t =
      (Complex.I * loveDepthProfileZ M k v y₀ x₂ 0 *
        Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re := by rfl

/-- Reconstructed Love-wave microrotation `ϑ₁(x₁, x₂, t) = Re(z₁(x₂) exp(i k (x₁ - v t)))`. -/
@[nolint defsWithUnderscore]
noncomputable def loveWaveTheta1 (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ)
    (x₁ x₂ t : ℝ) : ℝ :=
  (loveDepthProfileZ M k v y₀ x₂ 1 *
    Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re

theorem loveWaveTheta1_def (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    loveWaveTheta1 M k v y₀ = fun x₁ x₂ t : ℝ ↦
      (loveDepthProfileZ M k v y₀ x₂ 1 *
        Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re := by rfl

@[simp, grind =]
theorem loveWaveTheta1_apply (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) (x₁ x₂ t : ℝ) :
    loveWaveTheta1 M k v y₀ x₁ x₂ t =
      (loveDepthProfileZ M k v y₀ x₂ 1 *
        Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re := by rfl

/-- Reconstructed Love-wave microrotation `ϑ₂(x₁, x₂, t) = Re(z₂(x₂) exp(i k (x₁ - v t)))`. -/
@[nolint defsWithUnderscore]
noncomputable def loveWaveTheta2 (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ)
    (x₁ x₂ t : ℝ) : ℝ :=
  (loveDepthProfileZ M k v y₀ x₂ 2 *
    Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re

theorem loveWaveTheta2_def (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    loveWaveTheta2 M k v y₀ = fun x₁ x₂ t : ℝ ↦
      (loveDepthProfileZ M k v y₀ x₂ 2 *
        Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re := by rfl

@[simp, grind =]
theorem loveWaveTheta2_apply (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) (x₁ x₂ t : ℝ) :
    loveWaveTheta2 M k v y₀ x₁ x₂ t =
      (loveDepthProfileZ M k v y₀ x₂ 2 *
        Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re := by rfl

private noncomputable def mulVecRealCLM (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) where
  toFun v := A *ᵥ v
  map_add' u v := Matrix.mulVec_add A u v
  map_smul' c v := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  cont := continuous_const.matrix_mulVec continuous_id

private lemma map_inertiaSqrt_mul_invSqrt {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμe : 0 < M.μ_e) :
    (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ) *
      (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) = 1 := by
  have hm : (inertiaSqrtMatrix M * inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) =
      (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ) *
        (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) := by ext i j; simp [Matrix.mul_apply]
  rw [← hm, inertiaSqrtMatrix_mul_invSqrt hI hμe]
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma contDiff_loveDepthProfileY (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    ContDiff ℝ 2 (loveDepthProfileY M k v y₀) := by
  let : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.l2OpNormedAlgebraReal
  let evalY₀ : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] (Fin 3 → ℂ) :=
    { toFun := fun A ↦ A *ᵥ y₀
      map_add' := fun A B ↦ Matrix.add_mulVec A B y₀
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A y₀
      cont := continuous_id.matrix_mulVec continuous_const }
  have hexp : ContDiff ℝ 2
      (fun x₂ : ℝ ↦ NormedSpace.exp ((-k * x₂) • loveDecayGenerator M k v)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 2)).comp
      ((contDiff_const.mul contDiff_id).smul contDiff_const)
  exact evalY₀.contDiff.comp hexp

private lemma contDiff_loveDepthProfileZ (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ) :
    ContDiff ℝ 2 (loveDepthProfileZ M k v y₀) := by
  change ContDiff ℝ 2 (mulVecRealCLM ((inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ)) ∘
    loveDepthProfileY M k v y₀)
  exact (mulVecRealCLM ((inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ))).contDiff.comp
    (contDiff_loveDepthProfileY M k v y₀)

private lemma deriv_loveDepthProfileZ (M : CosseratMaterial) (k v : ℝ) (y₀ : Fin 3 → ℂ)
    (x₂ : ℝ) :
    deriv (loveDepthProfileZ M k v y₀) x₂ =
      (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) *ᵥ
        ((-k) • (loveDecayGenerator M k v *ᵥ loveDepthProfileY M k v y₀ x₂)) := by
  have hdY := Matrix.hasDerivAt_exp_neg_mul_smul_mulVec (loveDecayGenerator M k v) k y₀ x₂
  exact (((mulVecRealCLM ((inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ))).hasFDerivAt
    |>.comp_hasDerivAt x₂ hdY)).deriv

/-- Exponential depth decay `loveDepthProfileY M k v y₀ x₂ → 0` as `x₂ → +∞` for `0 < k` and
`0 ≤ v < limitingSpeed M k`. -/
theorem tendsto_loveDepthProfileY_atTop_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) (y₀ : Fin 3 → ℂ) :
    Tendsto (loveDepthProfileY M k v y₀) atTop (𝓝 0) := by
  have hrot := isRotationalPosDef_love_of_lt_limitingSpeed hI hW hk.ne' hv0 hv
  have hspec : ∀ μ ∈ spectrum ℂ (loveDecayGenerator M k v), 0 < μ.re := by
    rw [loveDecayGenerator_def]; exact hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator
  exact Matrix.tendsto_exp_neg_mul_smul_mulVec_atTop_zero hspec hk y₀

/-- Exponential depth decay `loveDepthProfileZ M k v y₀ x₂ → 0` as `x₂ → +∞`. -/
theorem tendsto_loveDepthProfileZ_atTop_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) (y₀ : Fin 3 → ℂ) :
    Tendsto (loveDepthProfileZ M k v y₀) atTop (𝓝 0) := by
  have hY := tendsto_loveDepthProfileY_atTop_zero hI hW hk hv0 hv y₀
  have hL := (mulVecRealCLM ((inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ))).continuous.tendsto 0
  rw [map_zero] at hL
  exact (hL.comp hY).congr fun _ ↦ rfl

/-- Exponential depth decay `deriv (loveDepthProfileZ M k v y₀) x₂ → 0` as `x₂ → +∞`. -/
theorem tendsto_deriv_loveDepthProfileZ_atTop_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) (y₀ : Fin 3 → ℂ) :
    Tendsto (deriv (loveDepthProfileZ M k v y₀)) atTop (𝓝 0) := by
  have hY := tendsto_loveDepthProfileY_atTop_zero hI hW hk hv0 hv y₀
  let L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    (mulVecRealCLM ((inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ))).comp
      ((-k) • mulVecRealCLM (loveDecayGenerator M k v))
  have hL := L.continuous.tendsto 0
  rw [map_zero] at hL
  exact (hL.comp hY).congr fun x₂ ↦ (deriv_loveDepthProfileZ M k v y₀ x₂).symm

/-- Whenever `0 < k`, `0 ≤ v < limitingSpeed M k`, and `loveImpedanceMatrix M k v *ᵥ y₀ = 0`,
`loveDepthProfileZ M k v y₀` solves `SatisfiesRawDepthSystem` and the `LimitingSpeed` ansatz
`(loveAnsatzU3, loveAnsatzTheta1, loveAnsatzTheta2)` satisfies `SatisfiesLovePDE` and
`SatisfiesLoveBC`. -/
theorem satisfiesLovePDE_and_BC_loveAnsatz_of_impedance_ker {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) {y₀ : Fin 3 → ℂ}
    (hker : loveImpedanceMatrix M k v *ᵥ y₀ = 0) :
    let z := loveDepthProfileZ M k v y₀
    SatisfiesRawDepthSystem M k v z ∧
      SatisfiesLovePDE M (loveAnsatzU3 k v z) (loveAnsatzTheta1 k v z)
        (loveAnsatzTheta2 k v z) ∧
      SatisfiesLoveBC M (loveAnsatzU3 k v z) (loveAnsatzTheta1 k v z)
        (loveAnsatzTheta2 k v z) := by
  intro z
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  have hz : ∀ x₂ : ℝ, ContDiffAt ℝ 2 z x₂ := fun _ ↦
    (contDiff_loveDepthProfileZ M k v y₀).contDiffAt
  have hres : SatisfiesRescaledDepthSystem M k v (loveDepthProfileY M k v y₀) :=
    ((thm_love_riccati_eq_unique hI hW hk hv0 hv).2.2 y₀).mpr hker
  have hSz : (fun x₂ ↦ (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ) *ᵥ z x₂) =
      loveDepthProfileY M k v y₀ := by
    funext x₂; dsimp only [z]
    rw [loveDepthProfileZ_def, Matrix.mulVec_mulVec, map_inertiaSqrt_mul_invSqrt hI hμe,
      Matrix.one_mulVec]
  have hraw : SatisfiesRawDepthSystem M k v z :=
    (rescaledDepthSystem_iff_rawDepthSystem hI hμe k v hz).mp (hSz ▸ hres)
  exact ⟨hraw, satisfiesLovePDE_and_BC_of_rawDepthSystem hk.ne' hz hraw⟩

private noncomputable def wavePhase (k v x₁ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))

private lemma hasDerivAt_wavePhase_x1 (k v x₁ t : ℝ) :
    HasDerivAt (fun s ↦ wavePhase k v s t) ((Complex.I * (k : ℂ)) * wavePhase k v x₁ t) x₁ := by
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * ((s : ℂ) - (v : ℂ) * (t : ℂ)))
      (Complex.I * (k : ℂ)) x₁ := by
    simpa [mul_one] using (((hasDerivAt_id' x₁).ofReal_comp.sub_const
      ((v : ℂ) * (t : ℂ))).const_mul (Complex.I * (k : ℂ)))
  have hexp := harg.cexp
  dsimp only [Function.comp_def, wavePhase] at hexp ⊢
  convert hexp using 1; ring

private lemma hasDerivAt_wavePhase_t (k v x₁ t : ℝ) :
    HasDerivAt (fun τ ↦ wavePhase k v x₁ τ)
      ((-Complex.I * (k : ℂ) * (v : ℂ)) * wavePhase k v x₁ t) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (τ : ℂ)))
      (-Complex.I * (k : ℂ) * (v : ℂ)) t := by
    have h1 := (((hasDerivAt_id' t).ofReal_comp.const_mul (v : ℂ)).const_sub
      (x₁ : ℂ)).const_mul (Complex.I * (k : ℂ))
    convert h1 using 1; push_cast; ring
  have hexp := harg.cexp
  dsimp only [Function.comp_def, wavePhase] at hexp ⊢
  convert hexp using 1; ring

private lemma deriv_re_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    deriv (fun s ↦ (f s).re) x = f'.re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf).deriv

private lemma deriv_re_mul_wavePhase_x1 (c : ℂ) (k v x₁ t : ℝ) :
    deriv (fun s ↦ (c * wavePhase k v s t).re) x₁ =
      ((Complex.I * (k : ℂ) * c) * wavePhase k v x₁ t).re := by
  rw [deriv_re_of_hasDerivAt ((hasDerivAt_wavePhase_x1 k v x₁ t).const_mul c)]; congr 1; ring

private lemma deriv_re_mul_wavePhase_t (c : ℂ) (k v x₁ t : ℝ) :
    deriv (fun τ ↦ (c * wavePhase k v x₁ τ).re) t =
      ((-Complex.I * (k : ℂ) * (v : ℂ) * c) * wavePhase k v x₁ t).re := by
  rw [deriv_re_of_hasDerivAt ((hasDerivAt_wavePhase_t k v x₁ t).const_mul c)]; congr 1; ring

private lemma deriv2_re_mul_wavePhase_x1 (c : ℂ) (k v x₁ t : ℝ) :
    deriv (deriv (fun s ↦ (c * wavePhase k v s t).re)) x₁ =
      ((-(k : ℂ) ^ 2 * c) * wavePhase k v x₁ t).re := by
  have hfun : deriv (fun s ↦ (c * wavePhase k v s t).re) =
      fun s ↦ ((Complex.I * (k : ℂ) * c) * wavePhase k v s t).re :=
    funext fun s ↦ deriv_re_mul_wavePhase_x1 c k v s t
  rw [hfun, deriv_re_mul_wavePhase_x1]; congr 1
  calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * c) * wavePhase k v x₁ t
      = ((Complex.I * Complex.I) * (k : ℂ) ^ 2 * c) * wavePhase k v x₁ t := by ring
    _ = (-(k : ℂ) ^ 2 * c) * wavePhase k v x₁ t := by rw [Complex.I_mul_I]; ring

private lemma deriv2_re_mul_wavePhase_t (c : ℂ) (k v x₁ t : ℝ) :
    deriv (deriv (fun τ ↦ (c * wavePhase k v x₁ τ).re)) t =
      ((-(k : ℂ) ^ 2 * (v : ℂ) ^ 2 * c) * wavePhase k v x₁ t).re := by
  have hfun : deriv (fun τ ↦ (c * wavePhase k v x₁ τ).re) =
      fun τ ↦ ((-Complex.I * (k : ℂ) * (v : ℂ) * c) * wavePhase k v x₁ τ).re :=
    funext fun τ ↦ deriv_re_mul_wavePhase_t c k v x₁ τ
  rw [hfun, deriv_re_mul_wavePhase_t]; congr 1
  calc (-Complex.I * (k : ℂ) * (v : ℂ) * (-Complex.I * (k : ℂ) * (v : ℂ) * c)) *
        wavePhase k v x₁ t
      = ((Complex.I * Complex.I) * (k : ℂ) ^ 2 * (v : ℂ) ^ 2 * c) * wavePhase k v x₁ t := by ring
    _ = (-(k : ℂ) ^ 2 * (v : ℂ) ^ 2 * c) * wavePhase k v x₁ t := by rw [Complex.I_mul_I]; ring

private lemma contDiff_re_profile_mul_phase {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (k v t : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (g p.2 * wavePhase k v p.1 t).re) := by
  have harg : ContDiff ℝ 2
      (fun p : ℝ × ℝ ↦ Complex.I * (k : ℂ) * ((p.1 : ℂ) - (v : ℂ) * (t : ℂ))) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub contDiff_const)
  exact Complex.reCLM.contDiff.comp ((hg.comp contDiff_snd).mul (Complex.contDiff_exp.comp harg))

private lemma exists_x1_re_mul_wavePhase_ne_zero {w : ℂ} (hw : w ≠ 0) {k : ℝ} (hk : k ≠ 0)
    (v : ℝ) : ∃ x₁ : ℝ, (w * wavePhase k v x₁ 0).re ≠ 0 := by
  by_cases hre : w.re ≠ 0
  · exact ⟨0, by simpa [wavePhase] using hre⟩
  · push Not at hre
    have him : w.im ≠ 0 := fun him0 ↦ hw (Complex.ext hre him0)
    refine ⟨Real.pi / (2 * k), ?_⟩
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have harg : Complex.I * (k : ℂ) *
        (((Real.pi / (2 * k) : ℝ) : ℂ) - (v : ℂ) * ((0 : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hkC]; ring
    have hexp : wavePhase k v (Real.pi / (2 * k)) 0 = Complex.I := by
      dsimp only [wavePhase]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp, Complex.mul_I_re]
    exact neg_ne_zero.mpr him

/-- Complete reconstruction theorem for the real Love-wave fields
`(loveWaveU3, loveWaveTheta1, loveWaveTheta2)` from any nonzero kernel vector
`y₀ ∈ ker(loveImpedanceMatrix M k v)` (`0 < k`, `0 ≤ v < limitingSpeed M k`): spatial `C²`
regularity, `SatisfiesLovePDE`, `SatisfiesLoveBC`, non-triviality at `x₂ = 0`, and asymptotic
exponential decay of `(u₃, ϑ₁, ϑ₂)` and their first spatial derivatives as `x₂ → +∞`. -/
theorem thm_love_wave_reconstructed_solution {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) {y₀ : Fin 3 → ℂ} (hy₀ : y₀ ≠ 0)
    (hker : loveImpedanceMatrix M k v *ᵥ y₀ = 0) :
    let u₃ := loveWaveU3 M k v y₀
    let ϑ₁ := loveWaveTheta1 M k v y₀
    let ϑ₂ := loveWaveTheta2 M k v y₀
    (∀ x₁ x₂ t : ℝ, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u₃ p.1 p.2 t) (x₁, x₂) ∧
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ϑ₁ p.1 p.2 t) (x₁, x₂) ∧
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ϑ₂ p.1 p.2 t) (x₁, x₂)) ∧
    SatisfiesLovePDE M u₃ ϑ₁ ϑ₂ ∧
    SatisfiesLoveBC M u₃ ϑ₁ ϑ₂ ∧
    (∃ x₁ t : ℝ, u₃ x₁ 0 t ≠ 0 ∨ ϑ₁ x₁ 0 t ≠ 0 ∨ ϑ₂ x₁ 0 t ≠ 0) ∧
    ∀ x₁ t : ℝ,
      Tendsto (fun x₂ ↦ u₃ x₁ x₂ t) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ ϑ₁ x₁ x₂ t) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ ϑ₂ x₁ x₂ t) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ deriv (fun s ↦ u₃ s x₂ t) x₁) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ deriv (fun s ↦ u₃ x₁ s t) x₂) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ deriv (fun s ↦ ϑ₁ s x₂ t) x₁) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ deriv (fun s ↦ ϑ₁ x₁ s t) x₂) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ deriv (fun s ↦ ϑ₂ s x₂ t) x₁) atTop (𝓝 0) ∧
      Tendsto (fun x₂ ↦ deriv (fun s ↦ ϑ₂ x₁ s t) x₂) atTop (𝓝 0) := by
  intro u₃ ϑ₁ ϑ₂
  set z := loveDepthProfileZ M k v y₀
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hz_cd : ContDiff ℝ 2 z := contDiff_loveDepthProfileZ M k v y₀
  have hraw : SatisfiesRawDepthSystem M k v z :=
    (satisfiesLovePDE_and_BC_loveAnsatz_of_impedance_ker hI hW hk hv0 hv hker).1
  rw [satisfiesRawDepthSystem_iff] at hraw
  have hcoord_cd : ∀ i : Fin 3, ContDiff ℝ 2 (fun s ↦ z s i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).contDiff.comp hz_cd
  have hz₁ : Differentiable ℝ z := hz_cd.differentiable (by norm_num)
  have hz₂ : Differentiable ℝ (deriv z) := by
    let L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
      (mulVecRealCLM ((inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ))).comp
        ((-k) • mulVecRealCLM (loveDecayGenerator M k v))
    have hcd : ContDiff ℝ 2 (L ∘ loveDepthProfileY M k v y₀) :=
      L.contDiff.comp (contDiff_loveDepthProfileY M k v y₀)
    have hfun : deriv z = L ∘ loveDepthProfileY M k v y₀ :=
      funext fun x₂ ↦ deriv_loveDepthProfileZ M k v y₀ x₂
    rw [hfun]
    exact hcd.differentiable (by norm_num)
  have hpi_d1 : ∀ (i : Fin 3) (s : ℝ), deriv (fun r ↦ z r i) s = deriv z s i := fun i s ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
      s (hz₁ s).hasDerivAt).deriv
  have hpi_d2 : ∀ (i : Fin 3) (s : ℝ), deriv (deriv (fun r ↦ z r i)) s = deriv (deriv z) s i := by
    intro i s
    rw [show deriv (fun r ↦ z r i) = fun r ↦ deriv z r i from funext (hpi_d1 i)]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ)
      i).hasFDerivAt.comp_hasDerivAt s (hz₂ s).hasDerivAt).deriv
  have hcoord₁ : ∀ (i : Fin 3) (s : ℝ), DifferentiableAt ℝ (fun r ↦ z r i) s := fun i s ↦
    (hcoord_cd i).differentiable (by norm_num) s
  have hcoord₂ : ∀ (i : Fin 3) (s : ℝ), DifferentiableAt ℝ (deriv (fun r ↦ z r i)) s := by
    intro i s
    rw [show deriv (fun r ↦ z r i) = fun r ↦ deriv z r i from funext (hpi_d1 i)]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ)
      i).hasFDerivAt.comp_hasDerivAt s (hz₂ s).hasDerivAt).differentiableAt
  have hd_x2 : ∀ {g : ℝ → ℂ} {s : ℝ}, DifferentiableAt ℝ g s → ∀ c : ℂ,
      deriv (fun r ↦ (g r * c).re) s = (deriv g s * c).re := fun hg c ↦
    deriv_re_of_hasDerivAt (hg.hasDerivAt.mul_const c)
  have hd2_x2 : ∀ {g : ℝ → ℂ}, (∀ r, DifferentiableAt ℝ g r) →
      ∀ {s : ℝ}, DifferentiableAt ℝ (deriv g) s → ∀ c : ℂ,
      deriv (deriv (fun r ↦ (g r * c).re)) s = (deriv (deriv g) s * c).re := by
    intro g hg1 s hg2 c
    rw [show deriv (fun r ↦ (g r * c).re) = fun r ↦ (deriv g r * c).re from
      funext fun r ↦ hd_x2 (hg1 r) c]
    exact hd_x2 hg2 c
  have hIz_d1 : ∀ s : ℝ, deriv (fun r ↦ Complex.I * z r 0) s = Complex.I * deriv z s 0 :=
    fun s ↦ by rw [deriv_const_mul Complex.I (hcoord₁ 0 s), hpi_d1 0 s]
  have hIz_d2 : ∀ s : ℝ,
      deriv (deriv (fun r ↦ Complex.I * z r 0)) s = Complex.I * deriv (deriv z) s 0 := by
    intro s
    rw [show deriv (fun r ↦ Complex.I * z r 0) = fun r ↦ Complex.I * deriv (fun q ↦ z q 0) r from
      funext fun r ↦ deriv_const_mul Complex.I (hcoord₁ 0 r)]
    rw [deriv_const_mul Complex.I (hcoord₂ 0 s), hpi_d2 0 s]
  have hmix : ∀ (i : Fin 3) (x₁ x₂ t : ℝ),
      deriv (fun s₁ ↦ deriv (fun s₂ ↦ (z s₂ i * wavePhase k v s₁ t).re) x₂) x₁ =
        ((Complex.I * (k : ℂ) * deriv z x₂ i) * wavePhase k v x₁ t).re := by
    intro i x₁ x₂ t
    have hfun : (fun s₁ ↦ deriv (fun s₂ ↦ (z s₂ i * wavePhase k v s₁ t).re) x₂) =
        fun s₁ ↦ (deriv z x₂ i * wavePhase k v s₁ t).re := by
      ext s₁; rw [hd_x2 (hcoord₁ i x₂), hpi_d1 i x₂]
    rw [hfun, deriv_re_mul_wavePhase_x1]
  have hre_sub_zero : ∀ {a b : ℂ}, a - b = 0 → a.re = b.re := fun h ↦
    sub_eq_zero.mp (by rw [← Complex.sub_re, h, Complex.zero_re])
  have hph_eq : ∀ a b : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * ((a : ℂ) - (v : ℂ) * (b : ℂ))) = wavePhase k v a b :=
    fun _ _ ↦ rfl
  have hreg : ∀ x₁ x₂ t : ℝ, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u₃ p.1 p.2 t) (x₁, x₂) ∧
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ϑ₁ p.1 p.2 t) (x₁, x₂) ∧
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ϑ₂ p.1 p.2 t) (x₁, x₂) := fun x₁ x₂ t ↦
    ⟨(contDiff_re_profile_mul_phase (contDiff_const.mul (hcoord_cd 0)) k v t).contDiffAt,
      (contDiff_re_profile_mul_phase (hcoord_cd 1) k v t).contDiffAt,
      (contDiff_re_profile_mul_phase (hcoord_cd 2) k v t).contDiffAt⟩
  have hpde : SatisfiesLovePDE M u₃ ϑ₁ ϑ₂ := by
    rw [satisfiesLovePDE_iff]
    intro x₁ x₂ t hx₂
    have hrow0 := congrFun (hraw.1 x₂ hx₂) 0
    have hrow1 := congrFun (hraw.1 x₂ hx₂) 1
    have hrow2 := congrFun (hraw.1 x₂ hx₂) 2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.smul_mulVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.map_apply, Complex.coe_algebraMap,
      Matrix.add_apply, Matrix.transpose_apply, loveRawX_apply_00, loveRawX_apply_11,
      loveRawX_apply_22, loveRawX_apply_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
      loveRawY_apply_00, loveRawY_apply_01, loveRawY_apply_02, loveRawY_apply_10,
      loveRawY_apply_11, loveRawY_apply_12, loveRawY_apply_20, loveRawY_apply_21,
      loveRawY_apply_22, loveRawZ_apply_00, loveRawZ_apply_01, loveRawZ_apply_02,
      loveRawZ_apply_10, loveRawZ_apply_11, loveRawZ_apply_12, loveRawZ_apply_20,
      loveRawZ_apply_21, loveRawZ_apply_22, inertiaMatrixHat_apply_00, inertiaMatrixHat_apply_11,
      inertiaMatrixHat_apply_22, inertiaMatrixHat_apply_of_ne, Pi.smul_apply, smul_eq_mul]
      at hrow0 hrow1 hrow2
    dsimp only [z] at hrow0 hrow1 hrow2
    push_cast at hrow0 hrow1 hrow2
    simp only [zero_mul, add_zero, zero_add] at hrow0 hrow1 hrow2
    simp only [u₃, ϑ₁, ϑ₂, loveWaveU3_apply, loveWaveTheta1_apply, loveWaveTheta2_apply, hph_eq]
    rw [deriv2_re_mul_wavePhase_t, deriv2_re_mul_wavePhase_x1,
      hd2_x2 (fun r ↦ (hcoord₁ 0 r).const_mul Complex.I)
        (by rw [funext hIz_d1]; exact ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 ↦ ℂ) 0).hasFDerivAt.comp_hasDerivAt x₂
          (hz₂ x₂).hasDerivAt).differentiableAt.const_mul Complex.I),
      hIz_d2, deriv_re_mul_wavePhase_x1, hd_x2 (hcoord₁ 1 x₂), hpi_d1 1 x₂,
      deriv2_re_mul_wavePhase_t, deriv2_re_mul_wavePhase_x1, hd2_x2 (hcoord₁ 1) (hcoord₂ 1 x₂),
      hpi_d2 1 x₂, hmix 2, hd_x2 ((hcoord₁ 0 x₂).const_mul Complex.I), hIz_d1,
      deriv2_re_mul_wavePhase_t, deriv2_re_mul_wavePhase_x1, hd2_x2 (hcoord₁ 2) (hcoord₂ 2 x₂),
      hpi_d2 2 x₂, hmix 1, deriv_re_mul_wavePhase_x1]
    dsimp only [z]
    simp only [show ∀ (a : ℝ) (w : ℂ), a * w.re = ((a : ℂ) * w).re from fun a w ↦ by simp,
      ← Complex.add_re, ← Complex.sub_re]
    push_cast
    refine ⟨hre_sub_zero ?_, hre_sub_zero ?_, hre_sub_zero ?_⟩
    · have hm := mul_eq_zero_of_right (-Complex.I * wavePhase k v x₁ t) hrow0
      rw [← hm]; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
    · have hm := mul_eq_zero_of_right (-wavePhase k v x₁ t) hrow1
      rw [← hm]; field_simp [hkC]; ring
    · have hm := mul_eq_zero_of_right (-wavePhase k v x₁ t) hrow2
      rw [← hm]; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
  have hbc : SatisfiesLoveBC M u₃ ϑ₁ ϑ₂ := by
    rw [satisfiesLoveBC_iff]
    intro x₁ t
    have hbc0 := congrFun hraw.2 0
    have hbc1 := congrFun hraw.2 1
    have hbc2 := congrFun hraw.2 2
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.map_apply, Complex.coe_algebraMap,
      Matrix.transpose_apply, loveRawX_apply_00, loveRawX_apply_11, loveRawX_apply_22,
      loveRawX_apply_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, loveRawY_apply_00,
      loveRawY_apply_01, loveRawY_apply_02, loveRawY_apply_10, loveRawY_apply_11,
      loveRawY_apply_12, loveRawY_apply_20, loveRawY_apply_21, loveRawY_apply_22, Pi.smul_apply,
      smul_eq_mul] at hbc0 hbc1 hbc2
    dsimp only [z] at hbc0 hbc1 hbc2
    push_cast at hbc0 hbc1 hbc2
    simp only [zero_mul, add_zero, zero_add] at hbc0 hbc1 hbc2
    simp only [u₃, ϑ₁, ϑ₂, loveWaveU3_apply, loveWaveTheta1_apply, loveWaveTheta2_apply, hph_eq]
    rw [hd_x2 ((hcoord₁ 0 0).const_mul Complex.I), hIz_d1 0, hd_x2 (hcoord₁ 1 0), hpi_d1 1 0,
      deriv_re_mul_wavePhase_x1, deriv_re_mul_wavePhase_x1, hd_x2 (hcoord₁ 2 0), hpi_d1 2 0]
    dsimp only [z]
    simp only [show ∀ (a : ℝ) (w : ℂ), a * w.re = ((a : ℂ) * w).re from fun a w ↦ by simp,
      ← Complex.add_re]
    push_cast
    have hre_zero : ∀ {a : ℂ}, a = 0 → a.re = 0 := fun h ↦ by rw [h, Complex.zero_re]
    refine ⟨hre_zero ?_, hre_zero ?_, hre_zero ?_⟩
    · have hm := mul_eq_zero_of_right (Complex.I * wavePhase k v x₁ t) hbc0
      rw [← hm]; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
    · have hm := mul_eq_zero_of_right (wavePhase k v x₁ t) hbc1
      rw [← hm]; field_simp [hkC]
    · have hm := mul_eq_zero_of_right (wavePhase k v x₁ t) hbc2
      rw [← hm]; field_simp [hkC]; ring
  have hz0_ne : z 0 ≠ 0 := fun hz0 ↦ hy₀ (by
    have h1 : (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ) *ᵥ z 0 = 0 := by
      rw [hz0, Matrix.mulVec_zero]
    dsimp only [z] at h1
    rwa [loveDepthProfileZ_zero, Matrix.mulVec_mulVec, map_inertiaSqrt_mul_invSqrt hI hμe,
      Matrix.one_mulVec] at h1)
  have hnonzero : ∃ x₁ t : ℝ, u₃ x₁ 0 t ≠ 0 ∨ ϑ₁ x₁ 0 t ≠ 0 ∨ ϑ₂ x₁ 0 t ≠ 0 := by
    by_cases hz00 : z 0 0 ≠ 0
    · obtain ⟨x₁, hx₁⟩ := exists_x1_re_mul_wavePhase_ne_zero
        (mul_ne_zero Complex.I_ne_zero hz00) hk.ne' v
      exact ⟨x₁, 0, Or.inl hx₁⟩
    · push Not at hz00
      by_cases hz01 : z 0 1 ≠ 0
      · obtain ⟨x₁, hx₁⟩ := exists_x1_re_mul_wavePhase_ne_zero hz01 hk.ne' v
        exact ⟨x₁, 0, Or.inr (Or.inl hx₁)⟩
      · push Not at hz01
        have hz02 : z 0 2 ≠ 0 := fun h2 ↦ hz0_ne (by ext i; fin_cases i <;> simp [hz00, hz01, h2])
        obtain ⟨x₁, hx₁⟩ := exists_x1_re_mul_wavePhase_ne_zero hz02 hk.ne' v
        exact ⟨x₁, 0, Or.inr (Or.inr hx₁)⟩
  have hz_lim := tendsto_loveDepthProfileZ_atTop_zero hI hW hk hv0 hv y₀
  have hdz_lim := tendsto_deriv_loveDepthProfileZ_atTop_zero hI hW hk hv0 hv y₀
  have hcoord_lim : ∀ (i : Fin 3) (c : ℂ),
      Tendsto (fun x₂ ↦ (c * z x₂ i).re) atTop (𝓝 0) := fun i c ↦ by
    have hi : Tendsto (fun x₂ ↦ z x₂ i) atTop (𝓝 0) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).continuous.tendsto 0).comp
        hz_lim).congr fun _ ↦ rfl
    have hc : Tendsto (fun x₂ ↦ c * z x₂ i) atTop (𝓝 0) := by simpa using hi.const_mul c
    exact ((Complex.reCLM.continuous.tendsto 0).comp hc).congr fun _ ↦ rfl
  have hdcoord_lim : ∀ (i : Fin 3) (c : ℂ),
      Tendsto (fun x₂ ↦ (c * deriv z x₂ i).re) atTop (𝓝 0) := fun i c ↦ by
    have hi : Tendsto (fun x₂ ↦ deriv z x₂ i) atTop (𝓝 0) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).continuous.tendsto 0).comp
        hdz_lim).congr fun _ ↦ rfl
    have hc : Tendsto (fun x₂ ↦ c * deriv z x₂ i) atTop (𝓝 0) := by simpa using hi.const_mul c
    exact ((Complex.reCLM.continuous.tendsto 0).comp hc).congr fun _ ↦ rfl
  refine ⟨hreg, hpde, hbc, hnonzero, fun x₁ t ↦ ?_⟩
  simp only [u₃, ϑ₁, ϑ₂, loveWaveU3_apply, loveWaveTheta1_apply, loveWaveTheta2_apply, hph_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hcoord_lim 0 (Complex.I * wavePhase k v x₁ t)).congr fun x₂ ↦ by congr 1; ring
  · exact (hcoord_lim 1 (wavePhase k v x₁ t)).congr fun x₂ ↦ by congr 1; ring
  · exact (hcoord_lim 2 (wavePhase k v x₁ t)).congr fun x₂ ↦ by congr 1; ring
  · refine (hcoord_lim 0 (-(k : ℂ) * wavePhase k v x₁ t)).congr fun x₂ ↦ ?_
    rw [deriv_re_mul_wavePhase_x1]; congr 1; dsimp only [z]
    calc -(k : ℂ) * wavePhase k v x₁ t * loveDepthProfileZ M k v y₀ x₂ 0
        = (Complex.I * Complex.I) * (k : ℂ) * loveDepthProfileZ M k v y₀ x₂ 0 *
            wavePhase k v x₁ t := by rw [Complex.I_mul_I]; ring
      _ = Complex.I * (k : ℂ) * (Complex.I * loveDepthProfileZ M k v y₀ x₂ 0) *
            wavePhase k v x₁ t := by ring
  · refine (hdcoord_lim 0 (Complex.I * wavePhase k v x₁ t)).congr fun x₂ ↦ ?_
    rw [hd_x2 ((hcoord₁ 0 x₂).const_mul Complex.I), hIz_d1]; congr 1; ring
  · refine (hcoord_lim 1 (Complex.I * (k : ℂ) * wavePhase k v x₁ t)).congr fun x₂ ↦ ?_
    rw [deriv_re_mul_wavePhase_x1]; congr 1; ring
  · refine (hdcoord_lim 1 (wavePhase k v x₁ t)).congr fun x₂ ↦ ?_
    rw [hd_x2 (hcoord₁ 1 x₂), hpi_d1 1 x₂]; congr 1; ring
  · refine (hcoord_lim 2 (Complex.I * (k : ℂ) * wavePhase k v x₁ t)).congr fun x₂ ↦ ?_
    rw [deriv_re_mul_wavePhase_x1]; congr 1; ring
  · refine (hdcoord_lim 2 (wavePhase k v x₁ t)).congr fun x₂ ↦ ?_
    rw [hd_x2 (hcoord₁ 2 x₂), hpi_d1 2 x₂]; congr 1; ring

/-- Whenever a subsonic speed `0 ≤ v < limitingSpeed M k` (`0 < k`) solves the secular equation
`(loveImpedanceMatrix M k v).det = 0`, there exists a nonzero amplitude `y₀ ∈ ker(𝓜_v)` whose
reconstructed Love-wave fields satisfy `SatisfiesLovePDE`, `SatisfiesLoveBC`, spatial `C²`
regularity, non-triviality at `x₂ = 0`, and asymptotic exponential depth decay as `x₂ → +∞`. -/
theorem thm_love_wave_from_secular_root {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k)
    (hdet : (loveImpedanceMatrix M k v).det = 0) :
    ∃ y₀ : Fin 3 → ℂ, y₀ ≠ 0 ∧ loveImpedanceMatrix M k v *ᵥ y₀ = 0 ∧
      SatisfiesRawDepthSystem M k v (loveDepthProfileZ M k v y₀) ∧
      SatisfiesLovePDE M (loveAnsatzU3 k v (loveDepthProfileZ M k v y₀))
        (loveAnsatzTheta1 k v (loveDepthProfileZ M k v y₀))
        (loveAnsatzTheta2 k v (loveDepthProfileZ M k v y₀)) ∧
      SatisfiesLoveBC M (loveAnsatzU3 k v (loveDepthProfileZ M k v y₀))
        (loveAnsatzTheta1 k v (loveDepthProfileZ M k v y₀))
        (loveAnsatzTheta2 k v (loveDepthProfileZ M k v y₀)) ∧
      (∀ x₁ x₂ t : ℝ,
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ loveWaveU3 M k v y₀ p.1 p.2 t) (x₁, x₂) ∧
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ loveWaveTheta1 M k v y₀ p.1 p.2 t) (x₁, x₂) ∧
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ loveWaveTheta2 M k v y₀ p.1 p.2 t) (x₁, x₂)) ∧
      SatisfiesLovePDE M (loveWaveU3 M k v y₀) (loveWaveTheta1 M k v y₀)
        (loveWaveTheta2 M k v y₀) ∧
      SatisfiesLoveBC M (loveWaveU3 M k v y₀) (loveWaveTheta1 M k v y₀)
        (loveWaveTheta2 M k v y₀) ∧
      (∃ x₁ t : ℝ, loveWaveU3 M k v y₀ x₁ 0 t ≠ 0 ∨
        loveWaveTheta1 M k v y₀ x₁ 0 t ≠ 0 ∨ loveWaveTheta2 M k v y₀ x₁ 0 t ≠ 0) ∧
      ∀ x₁ t : ℝ,
        Tendsto (fun x₂ ↦ loveWaveU3 M k v y₀ x₁ x₂ t) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ loveWaveTheta1 M k v y₀ x₁ x₂ t) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ loveWaveTheta2 M k v y₀ x₁ x₂ t) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ deriv (fun s ↦ loveWaveU3 M k v y₀ s x₂ t) x₁) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ deriv (fun s ↦ loveWaveU3 M k v y₀ x₁ s t) x₂) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ deriv (fun s ↦ loveWaveTheta1 M k v y₀ s x₂ t) x₁) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ deriv (fun s ↦ loveWaveTheta1 M k v y₀ x₁ s t) x₂) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ deriv (fun s ↦ loveWaveTheta2 M k v y₀ s x₂ t) x₁) atTop (𝓝 0) ∧
        Tendsto (fun x₂ ↦ deriv (fun s ↦ loveWaveTheta2 M k v y₀ x₁ s t) x₂) atTop (𝓝 0) := by
  obtain ⟨y₀, hy₀_ne, hy₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨hraw, hpde_ans, hbc_ans⟩ :=
    satisfiesLovePDE_and_BC_loveAnsatz_of_impedance_ker hI hW hk hv0 hv hy₀_ker
  obtain ⟨hreg, hpde, hbc, hnz, hlim⟩ :=
    thm_love_wave_reconstructed_solution hI hW hk hv0 hv hy₀_ne hy₀_ker
  exact ⟨y₀, hy₀_ne, hy₀_ker, hraw, hpde_ans, hbc_ans, hreg, hpde, hbc, hnz, hlim⟩

end Papers.arxiv_2505_11103
