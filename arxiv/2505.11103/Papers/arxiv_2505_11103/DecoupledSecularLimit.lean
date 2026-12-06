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

public import Papers.arxiv_2505_11103.DecoupledImpedance

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Decoupled Secular Determinant, Barnett–Lothe Tensor `H`, and `L_c → ∞` Limit

Formalizes the remainder of Subsection 6.2 (lines 1162–1199) of
`arXiv:2505.11103v2` under standard Lean axioms, building on `DecoupledImpedance`: the exact
real determinant `((decoupledMicroImpedanceN M k v).det).re`, the exact diagonal integral tensor
`Matrix.barnettLotheH` (Eq. (6.22)), the non-Hermiticity witness for printed
display Eq. (6.21), the subsonic negative-determinant `μ_c = 0` anchor `decoupledWitnessMaterial`
for the coupled Love-wave continuation theorem, and the `L_c → +∞` (`c → +∞`) asymptotic limit
of `((decoupledMicroImpedanceN _ k v).det).re`.

## Main declarations

- **Secular determinant & Barnett–Lothe tensor `H` (Eqs. (6.21)–(6.22) repaired)**:
  `re_det_decoupledMicroImpedanceN_eq`, `barnettLotheH_decoupledMicro_eq_diagonal`,
  `printedMicroImpedance620`, `not_isHermitian_printedMicroImpedance620`.
- **Negative-determinant `μ_c = 0` anchor and no-Love-wave counterexample**:
  `decoupledWitnessMaterial`, `decoupledWitnessMaterial_hasPositiveInertia`,
  `decoupledWitnessMaterial_hasDecoupledWaveConditions`,
  `re_det_surfaceImpedance_decoupledWitnessMaterial_neg`,
  `exists_subsonic_re_det_surfaceImpedance_decoupledWitnessMaterial_neg`,
  `counterexample_decoupled_no_subsonic_love_wave`.
- **`L_c → +∞` (`c → +∞`) asymptotic limit (lines 1197–1198)**:
  `tendsto_re_det_decoupledMicroImpedanceN_atTop`,
  `tendsto_re_det_decoupledMicroImpedanceN_atTop_of_hasPlanarStaticPositivity`,
  `tendsto_re_det_decoupledMicroImpedanceN_atBot_counterexample`.

## Source correspondence

- `Revised-Nou-Love_waves-CosseratMilkeMethod.tex` (`arXiv:2505.11103v2`):
  Section 6 (Eqs. (6.20), (6.21), (6.22), (6.23), (6.24), and lines 1156–1199).

## Formalization Notes

1. **Displayed matrix (6.21) (`arXiv:2505.11103v2`, Section 6, lines 1163–1170)**: Entry
   `(1,2)` of `\boldsymbol{\mathcal{N}}` misplaces `2 α₁` outside `(c^2 - √(...) - v^2)`
   instead of multiplying `c^2 - √(...)` alone (with `k = 1`), making the printed matrix
   non-Hermitian at `c = 1, α₁ = 3, α₂ = 1, α₃ = 2, v = 3 / 2`
   (`not_isHermitian_printedMicroImpedance620`).
2. **Unconditional existence of a subsonic secular root at `μ_c = 0` (`arXiv:2505.11103v2`,
   Section 6, lines 1156–1160)**: On `M₀ = { unitCosseratMaterial with μ_c := 0 }` (which
   satisfies `HasPositiveInertia`, `HasDecoupledWaveConditions`, and strict curvature positivity
   `0 < α₁`, `0 < α₂`, `0 < 2 * α₁ + 3 * α₃`), `Matrix.surfaceImpedance` is strictly positive
   definite and nonsingular across the entire subsonic interval `[0, decoupledLimitingSpeed M₀)`
   (`counterexample_decoupled_no_subsonic_love_wave`).
3. **Asymptotic limit `\lim_{c → ∞} f_c(v) = +∞` (`arXiv:2505.11103v2`, Section 6, lines
   1197–1198)**: Under Eq. (6.23) / Eq. (2.11) alone, `\lim_{c → ∞} \det \mathcal{N}(v)`
   need not be `+∞`: at `(α₁, α₂, α₃) = (-5, 6, 11)` and subsonic `v = 1 / 2` it tends to `-∞`
   (`tendsto_re_det_decoupledMicroImpedanceN_atBot_counterexample`), whereas it tends to `+∞`
   whenever `0 < α₁ * (2 * (α₁ + α₂) * (2 * α₁ + α₃) - (3 * α₁ + α₂ + α₃) * α₁)`, including under
   planar static or 3D energy positivity (`tendsto_re_det_decoupledMicroImpedanceN_atTop`).
-/

public section

namespace Papers.arxiv_2505_11103

open Filter Matrix Topology
open scoped ComplexOrder

/-! ### 1. Exact Secular Determinant & Diagonal Barnett–Lothe `H` -/

/-- Exact real determinant of the `2 × 2` decoupled microrotation impedance
`\boldsymbol{\mathcal{N}}(v)` for `k ≠ 0` and `0 < v < min (c √(α₁ + α₂)) (c √(2 α₁ + α₃))`. -/
theorem re_det_decoupledMicroImpedanceN_eq {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hα₁₂ : 0 < M.α₁ + M.α₂) (hα₁₃ : 0 < 2 * M.α₁ + M.α₃) {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 < v)
    (hv : v < min (decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂))
      (decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃))) :
    ((decoupledMicroImpedanceN M k v).det).re =
      (k ^ 4 / decoupledMicroDenom M v ^ 2) *
        (decoupledMicroSpeedC M ^ 2 * v ^ 4 * decoupledMicroRadA M v * decoupledMicroRadB M v -
          decoupledMicroSpeedC M ^ 4 *
            (2 * M.α₁ * decoupledMicroDenom M v - v ^ 2) ^ 2) := by
  set c := decoupledMicroSpeedC M
  set rA := decoupledMicroRadA M v
  set rB := decoupledMicroRadB M v
  set d := decoupledMicroDenom M v
  set q : ℝ := k ^ 2 / d
  set y : ℝ := c ^ 2 * (2 * M.α₁ * d - v ^ 2)
  have hdetC :
      ((q : ℂ) •
          Matrix.of ![![((c * v ^ 2 * rB : ℝ) : ℂ), -Complex.I * (y : ℂ)],
            ![Complex.I * (y : ℂ), ((c * v ^ 2 * rA : ℝ) : ℂ)]]).det =
        ((q ^ 2 * (c ^ 2 * v ^ 4 * rA * rB - y ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    push_cast
    linear_combination (q : ℂ) ^ 2 * (y : ℂ) ^ 2 * Complex.I_sq
  have hclosed := decoupledMicroImpedanceN_eq_closedForm hI hα₁₂ hα₁₃ hk hv0 hv
  rw [hclosed]
  have hmat : ((q : ℂ) •
      Matrix.of ![![((c * v ^ 2 * rB : ℝ) : ℂ), -Complex.I * (y : ℂ)],
        ![Complex.I * (y : ℂ), ((c * v ^ 2 * rA : ℝ) : ℂ)]]) =
      ((k ^ 2 / decoupledMicroDenom M v : ℝ) : ℂ) •
        Matrix.of ![![((decoupledMicroSpeedC M * v ^ 2 * decoupledMicroRadB M v : ℝ) : ℂ),
            -Complex.I * ((decoupledMicroSpeedC M ^ 2 *
              (2 * M.α₁ * decoupledMicroDenom M v - v ^ 2) : ℝ) : ℂ)],
          ![Complex.I * ((decoupledMicroSpeedC M ^ 2 *
              (2 * M.α₁ * decoupledMicroDenom M v - v ^ 2) : ℝ) : ℂ),
            ((decoupledMicroSpeedC M * v ^ 2 * decoupledMicroRadA M v : ℝ) : ℂ)]] := by
    rfl
  rw [← hmat, hdetC, Complex.ofReal_re]
  dsimp only [q, y]
  ring

/-- Exact closed-form diagonal Barnett–Lothe tensor `barnettLotheH` (`\int_0^π A_θ⁻¹ dθ`,
repaired with the `k⁻²` wavenumber factor; Eq. (6.22)). -/
theorem barnettLotheH_decoupledMicro_eq_diagonal {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hα₁₂ : 0 < M.α₁ + M.α₂) (hα₁₃ : 0 < 2 * M.α₁ + M.α₃)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 < v)
    (hv : v < min (decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂))
      (decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃))) :
    Matrix.barnettLotheH (decoupledMicroT M k) (decoupledMicroR M k) (decoupledMicroQ M k v) =
      Matrix.diagonal
        ![(Real.pi * decoupledMicroDenom M v) /
            (k ^ 2 * decoupledMicroSpeedC M * v ^ 2 * decoupledMicroRadB M v),
          (Real.pi * decoupledMicroDenom M v) /
            (k ^ 2 * decoupledMicroSpeedC M * v ^ 2 * decoupledMicroRadA M v)] := by
  have hrot := isRotationalPosDef_decoupledMicro hI hα₁₂ hα₁₃ hk hv0.le hv
  obtain ⟨_, _, hrA_pos, hrB_pos, hd_pos⟩ :=
    decoupledMicroRadicands_pos_and_prod_lt hI hα₁₂ hα₁₃ hv0 hv
  have hc_pos : 0 < decoupledMicroSpeedC M := decoupledMicroSpeedC_pos hI
  set c := decoupledMicroSpeedC M
  set rA := decoupledMicroRadA M v
  set rB := decoupledMicroRadB M v
  set d := decoupledMicroDenom M v
  set H :=
    Matrix.barnettLotheH (decoupledMicroT M k) (decoupledMicroR M k) (decoupledMicroQ M k v)
  have hHu : IsUnit H := hrot.isUnit_barnettLotheH
  have hre : ∀ i j : Fin 2,
      Real.pi * H⁻¹ i j = (decoupledMicroImpedanceN M k v i j).re := fun i j ↦ by
    have h1 := congrArg Complex.re
      (congrFun (congrFun (Matrix.surfaceImpedance_eq_real_sub_I_skew (decoupledMicroT M k)
        (decoupledMicroR M k) (decoupledMicroQ M k v)) i) j)
    rw [← decoupledMicroImpedanceN_def] at h1
    simpa [H, Matrix.map_apply, Complex.sub_re, Complex.ofReal_re, Complex.smul_re] using h1.symm
  have hclosed := decoupledMicroImpedanceN_eq_closedForm hI hα₁₂ hα₁₃ hk hv0 hv
  have hN00 : (decoupledMicroImpedanceN M k v 0 0).re = k ^ 2 / d * (c * v ^ 2 * rB) := by
    rw [hclosed]
    change (((k ^ 2 / d : ℝ) : ℂ) * ((c * v ^ 2 * rB : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hN11 : (decoupledMicroImpedanceN M k v 1 1).re = k ^ 2 / d * (c * v ^ 2 * rA) := by
    rw [hclosed]
    change (((k ^ 2 / d : ℝ) : ℂ) * ((c * v ^ 2 * rA : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hN01 : (decoupledMicroImpedanceN M k v 0 1).re = 0 := by
    rw [hclosed]
    change (((k ^ 2 / d : ℝ) : ℂ) *
      (-Complex.I * ((c ^ 2 * (2 * M.α₁ * d - v ^ 2) : ℝ) : ℂ))).re = 0
    rw [Complex.re_ofReal_mul, neg_mul, Complex.neg_re, mul_comm Complex.I _,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, neg_zero, mul_zero]
  have hN10 : (decoupledMicroImpedanceN M k v 1 0).re = 0 := by
    rw [hclosed]
    change (((k ^ 2 / d : ℝ) : ℂ) *
      (Complex.I * ((c ^ 2 * (2 * M.α₁ * d - v ^ 2) : ℝ) : ℂ))).re = 0
    rw [Complex.re_ofReal_mul, mul_comm Complex.I _, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, mul_zero]
  have hpi_d : Real.pi * d ≠ 0 := mul_ne_zero Real.pi_ne_zero hd_pos.ne'
  have hHinv_eq : H⁻¹ =
      Matrix.diagonal ![k ^ 2 * c * v ^ 2 * rB / (Real.pi * d),
        k ^ 2 * c * v ^ 2 * rA / (Real.pi * d)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · have hij := hre 0 0; rw [hN00] at hij
      exact (eq_div_iff hpi_d).mpr (by
        calc H⁻¹ 0 0 * (Real.pi * d) = (Real.pi * H⁻¹ 0 0) * d := by ring
          _ = (k ^ 2 / d * (c * v ^ 2 * rB)) * d := by rw [hij]
          _ = k ^ 2 * c * v ^ 2 * rB := by field_simp [hd_pos.ne'])
    · have hij := hre 0 1; rw [hN01] at hij
      exact (mul_eq_zero.mp hij).resolve_left Real.pi_ne_zero
    · have hij := hre 1 0; rw [hN10] at hij
      exact (mul_eq_zero.mp hij).resolve_left Real.pi_ne_zero
    · have hij := hre 1 1; rw [hN11] at hij
      exact (eq_div_iff hpi_d).mpr (by
        calc H⁻¹ 1 1 * (Real.pi * d) = (Real.pi * H⁻¹ 1 1) * d := by ring
          _ = (k ^ 2 / d * (c * v ^ 2 * rA)) * d := by rw [hij]
          _ = k ^ 2 * c * v ^ 2 * rA := by field_simp [hd_pos.ne'])
  have hmul : Matrix.diagonal ![k ^ 2 * c * v ^ 2 * rB / (Real.pi * d),
        k ^ 2 * c * v ^ 2 * rA / (Real.pi * d)] *
      Matrix.diagonal ![(Real.pi * d) / (k ^ 2 * c * v ^ 2 * rB),
        (Real.pi * d) / (k ^ 2 * c * v ^ 2 * rA)] = 1 := by
    ext i j
    have ha0 : k ^ 2 * c * v ^ 2 * rB ≠ 0 := by positivity
    have hb0 : k ^ 2 * c * v ^ 2 * rA ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [ha0, hb0, hpi_d]
  have hH_eq : H = (H⁻¹)⁻¹ :=
    (Matrix.nonsing_inv_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hHu)).symm
  rw [hH_eq, hHinv_eq]
  exact Matrix.inv_eq_right_inv hmul

/-- As-printed `2 × 2` microrotation matrix in Eq. (6.21) (`arXiv:2505.11103v2`, Section 6,
lines 1163–1170, at `k = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def printedMicroImpedance620 (c α₁ α₂ α₃ v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let rA := Real.sqrt (c ^ 2 - v ^ 2 / (α₁ + α₂))
  let rB := Real.sqrt (c ^ 2 - v ^ 2 / (2 * α₁ + α₃))
  let d := c ^ 2 - rA * rB
  ((1 / d : ℝ) : ℂ) •
    Matrix.of
      ![![((c * v ^ 2 * rB : ℝ) : ℂ),
          -Complex.I * ((c ^ 2 * (2 * α₁ * (d - v ^ 2)) : ℝ) : ℂ)],
        ![Complex.I * ((c ^ 2 * (2 * α₁ * d - v ^ 2) : ℝ) : ℂ),
          ((c * v ^ 2 * rA : ℝ) : ℂ)]]

theorem printedMicroImpedance620_def (c α₁ α₂ α₃ v : ℝ) :
    printedMicroImpedance620 c α₁ α₂ α₃ v =
      let rA := Real.sqrt (c ^ 2 - v ^ 2 / (α₁ + α₂))
      let rB := Real.sqrt (c ^ 2 - v ^ 2 / (2 * α₁ + α₃))
      let d := c ^ 2 - rA * rB
      ((1 / d : ℝ) : ℂ) •
        Matrix.of
          ![![((c * v ^ 2 * rB : ℝ) : ℂ),
              -Complex.I * ((c ^ 2 * (2 * α₁ * (d - v ^ 2)) : ℝ) : ℂ)],
            ![Complex.I * ((c ^ 2 * (2 * α₁ * d - v ^ 2) : ℝ) : ℂ),
              ((c * v ^ 2 * rA : ℝ) : ℂ)]] := by rfl

/-- Witness for displayed matrix (6.21) (`arXiv:2505.11103v2`, Section 6, lines 1163–1170): at
`c = 1, α₁ = 3, α₂ = 1, α₃ = 2, v = 3 / 2`, the printed Eq. (6.21) matrix is not Hermitian
(`N_{1,0} ≠ star N_{0,1}`). -/
theorem not_isHermitian_printedMicroImpedance620 :
    ¬ (printedMicroImpedance620 1 3 1 2 (3 / 2)).IsHermitian := by
  intro hH
  have h10 := congrFun (congrFun hH.eq 1) 0
  simp only [Matrix.conjTranspose_apply, printedMicroImpedance620_def] at h10
  dsimp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, cons_val_zero,
    cons_val_one, star_mul, Complex.star_def] at h10
  have him := congrArg Complex.im h10
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    add_zero, neg_zero] at him
  set rA := Real.sqrt (1 ^ 2 - (3 / 2 : ℝ) ^ 2 / (3 + 1))
  set rB := Real.sqrt (1 ^ 2 - (3 / 2 : ℝ) ^ 2 / (2 * 3 + 2))
  set d := 1 ^ 2 - rA * rB
  have hrA_pos : 0 < rA := Real.sqrt_pos.mpr (by norm_num)
  have hrB_pos : 0 < rB := Real.sqrt_pos.mpr (by norm_num)
  have hrA_lt : rA < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrB_lt : rB < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd_pos : 0 < d := by nlinarith
  have hd_ne : (1 / d : ℝ) ≠ 0 := div_ne_zero one_ne_zero hd_pos.ne'
  have hc : 1 / d * (1 ^ 2 * (2 * 3 * d - (3 / 2 : ℝ) ^ 2)) =
      1 / d * (1 ^ 2 * (2 * 3 * (d - (3 / 2 : ℝ) ^ 2))) := by
    linarith [him]
  have hc' := mul_left_cancel₀ hd_ne hc
  linarith [hc']

/-! ### 2. Subsonic Negative-Determinant `μ_c = 0` Anchor for Coupled Continuation -/

/-- Decoupled reference Cosserat material `M₀` with `μ_e = 10`, `λ_e = 1`, `μ_c = 0`, `L_c = 1`,
`α₁ = 2`, `α₂ = 1`, `α₃ = 1`, `ρ = 1`, `j = 1`, `τ_c = 1` (decoupled limiting speed `√3`). -/
@[nolint defsWithUnderscore]
def decoupledWitnessMaterial : CosseratMaterial :=
  ⟨10, 1, 0, 1, 2, 1, 1, 1, 1, 1⟩

theorem decoupledWitnessMaterial_def :
    decoupledWitnessMaterial = ⟨10, 1, 0, 1, 2, 1, 1, 1, 1, 1⟩ := by rfl

@[simp, grind =] theorem decoupledWitnessMaterial_μ_e :
    decoupledWitnessMaterial.μ_e = 10 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_lambda_e :
    decoupledWitnessMaterial.«λ_e» = 1 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_μ_c :
    decoupledWitnessMaterial.μ_c = 0 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_L_c :
    decoupledWitnessMaterial.L_c = 1 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_α₁ :
    decoupledWitnessMaterial.α₁ = 2 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_α₂ :
    decoupledWitnessMaterial.α₂ = 1 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_α₃ :
    decoupledWitnessMaterial.α₃ = 1 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_ρ :
    decoupledWitnessMaterial.ρ = 1 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_j :
    decoupledWitnessMaterial.j = 1 := by rw [decoupledWitnessMaterial_def]
@[simp, grind =] theorem decoupledWitnessMaterial_τ_c :
    decoupledWitnessMaterial.τ_c = 1 := by rw [decoupledWitnessMaterial_def]

theorem decoupledWitnessMaterial_hasPositiveInertia :
    decoupledWitnessMaterial.HasPositiveInertia := by
  norm_num [CosseratMaterial.hasPositiveInertia_iff]

theorem decoupledWitnessMaterial_hasDecoupledWaveConditions :
    decoupledWitnessMaterial.HasDecoupledWaveConditions := by
  norm_num [CosseratMaterial.hasDecoupledWaveConditions_iff]

private lemma decoupledWitnessMaterial_limitingSpeed_eq :
    decoupledLimitingSpeed decoupledWitnessMaterial = Real.sqrt 3 := by
  rw [decoupledLimitingSpeed_def, classicShearSpeed_def, decoupledMicroSpeedC_def]
  simp only [decoupledWitnessMaterial_μ_e, decoupledWitnessMaterial_ρ,
    decoupledWitnessMaterial_L_c, decoupledWitnessMaterial_j, decoupledWitnessMaterial_τ_c,
    decoupledWitnessMaterial_α₁, decoupledWitnessMaterial_α₂, decoupledWitnessMaterial_α₃]
  have h1 : Real.sqrt ((1 : ℝ) ^ 2 / (1 * 1 * 1 ^ 2)) = 1 := by norm_num
  have h3_10 : Real.sqrt (3 : ℝ) ≤ Real.sqrt (10 / 1) := Real.sqrt_le_sqrt (by norm_num)
  have h3_5 : Real.sqrt (2 + 1 : ℝ) ≤ Real.sqrt (2 * 2 + 1) := Real.sqrt_le_sqrt (by norm_num)
  rw [h1, one_mul, one_mul, min_eq_left h3_5]
  rw [show (2 : ℝ) + 1 = 3 by norm_num]
  exact min_eq_right h3_10

/-- At `M₀ = decoupledWitnessMaterial` (`μ_c = 0`), `k = 1`, and subsonic speed `v₁ = 173 / 100`
(`v₁² = 2.9929 < 3 = decoupledLimitingSpeed M₀ ^ 2`), the real part of the `3 × 3` surface
impedance determinant is strictly negative (`≈ -4.501 < 0`). -/
theorem re_det_surfaceImpedance_decoupledWitnessMaterial_neg :
    (173 / 100 : ℝ) < decoupledLimitingSpeed decoupledWitnessMaterial ∧
      ((Matrix.surfaceImpedance (loveMatrixX decoupledWitnessMaterial 1)
          (loveMatrixY decoupledWitnessMaterial 1)
          (loveShiftedZ decoupledWitnessMaterial 1 (173 / 100))).det).re < 0 := by
  have hI := decoupledWitnessMaterial_hasPositiveInertia
  have hDW := decoupledWitnessMaterial_hasDecoupledWaveConditions
  have hlim_eq := decoupledWitnessMaterial_limitingSpeed_eq
  have hv_lt : (173 / 100 : ℝ) < decoupledLimitingSpeed decoupledWitnessMaterial := by
    rw [hlim_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hv_lt, ?_⟩
  have hcT_lt : (173 / 100 : ℝ) < classicShearSpeed decoupledWitnessMaterial :=
    hv_lt.trans_le (decoupledLimitingSpeed_le_classicShearSpeed _)
  have hblock := surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero hI hDW rfl
    (one_ne_zero : (1 : ℝ) ≠ 0) (by norm_num) hv_lt
  have hmacro := surfaceImpedance_decoupledMacro_eq
    (by norm_num : 0 < decoupledWitnessMaterial.μ_e)
    (by norm_num : 0 < decoupledWitnessMaterial.ρ)
    (one_ne_zero : (1 : ℝ) ≠ 0) (by norm_num) hcT_lt
  have hv_micro : (173 / 100 : ℝ) <
      min (decoupledMicroSpeedC decoupledWitnessMaterial *
          Real.sqrt (decoupledWitnessMaterial.α₁ + decoupledWitnessMaterial.α₂))
        (decoupledMicroSpeedC decoupledWitnessMaterial *
          Real.sqrt (2 * decoupledWitnessMaterial.α₁ + decoupledWitnessMaterial.α₃)) := by
    rw [decoupledLimitingSpeed_def, lt_min_iff] at hv_lt
    exact hv_lt.2
  have hN_det := re_det_decoupledMicroImpedanceN_eq hI (by norm_num) (by norm_num)
    (one_ne_zero : (1 : ℝ) ≠ 0) (by norm_num) hv_micro
  set M₀ := decoupledWitnessMaterial
  set s := Real.sqrt (10 * (10 - 1 * (173 / 100 : ℝ) ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hdet_eq : (Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 (173 / 100))).det =
      (s : ℂ) * (decoupledMicroImpedanceN M₀ 1 (173 / 100)).det := by
    rw [hblock, blockDiag12_det, hmacro, Matrix.det_fin_one, Matrix.of_apply, cons_val_zero]
    simp [M₀, s]
  have hre_eq : ((Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 (173 / 100))).det).re =
      s * ((decoupledMicroImpedanceN M₀ 1 (173 / 100)).det).re := by
    rw [hdet_eq, Complex.re_ofReal_mul]
  have hc_one : decoupledMicroSpeedC M₀ = 1 := by
    rw [decoupledMicroSpeedC_def]; norm_num [M₀]
  set rA := decoupledMicroRadA M₀ (173 / 100)
  set rB := decoupledMicroRadB M₀ (173 / 100)
  set d := decoupledMicroDenom M₀ (173 / 100)
  have hrA_lt : rA < 1 / 20 := by
    change decoupledMicroRadA M₀ (173 / 100) < 1 / 20
    rw [decoupledMicroRadA_def, hc_one, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    exact Real.sqrt_lt_sqrt (by norm_num [M₀]) (by norm_num [M₀])
  have hrB_lt : rB < 1 := by
    change decoupledMicroRadB M₀ (173 / 100) < 1
    rw [decoupledMicroRadB_def, hc_one, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num [M₀]) (by norm_num [M₀])
  have hrA_nn : 0 ≤ rA := by rw [show rA = decoupledMicroRadA M₀ (173 / 100) from rfl,
    decoupledMicroRadA_def]; exact Real.sqrt_nonneg _
  have hrB_nn : 0 ≤ rB := by rw [show rB = decoupledMicroRadB M₀ (173 / 100) from rfl,
    decoupledMicroRadB_def]; exact Real.sqrt_nonneg _
  have hd_eq : d = 1 - rA * rB := by
    change decoupledMicroDenom M₀ (173 / 100) = 1 - rA * rB
    rw [decoupledMicroDenom_def, hc_one, one_pow]
  have hrAB_lt : rA * rB < 1 / 20 := by nlinarith
  have hd_gt : 19 / 20 < d := by linarith
  have h_pos_num : (173 / 100 : ℝ) ^ 4 * (rA * rB) < 9 / 20 := by
    have hpow : (173 / 100 : ℝ) ^ 4 < 9 := by norm_num
    have hmul : (173 / 100 : ℝ) ^ 4 * (rA * rB) < 9 * (1 / 20) :=
      mul_lt_mul' hpow.le hrAB_lt (mul_nonneg hrA_nn hrB_nn) (by norm_num)
    linarith
  have h_neg_base : (4 : ℝ) / 5 < 2 * M₀.α₁ * d - (173 / 100 : ℝ) ^ 2 := by
    have hα : M₀.α₁ = 2 := by simp [M₀]
    rw [hα]; linarith
  have h_neg_sq : (16 : ℝ) / 25 < (2 * M₀.α₁ * d - (173 / 100 : ℝ) ^ 2) ^ 2 := by
    have h := pow_lt_pow_left₀ h_neg_base (by norm_num) (by norm_num : 2 ≠ 0)
    linarith
  have hnum_neg : 1 ^ 2 * (173 / 100 : ℝ) ^ 4 * rA * rB -
      1 ^ 4 * (2 * M₀.α₁ * d - (173 / 100 : ℝ) ^ 2) ^ 2 < 0 := by
    have hprod_eq : 1 ^ 2 * (173 / 100 : ℝ) ^ 4 * rA * rB =
        (173 / 100 : ℝ) ^ 4 * (rA * rB) := by ring
    linarith
  have hN_neg : ((decoupledMicroImpedanceN M₀ 1 (173 / 100)).det).re < 0 := by
    rw [hN_det, hc_one]
    have hfac : 0 < (1 : ℝ) ^ 4 / d ^ 2 := div_pos (by norm_num) (sq_pos_of_pos (by linarith))
    exact mul_neg_of_pos_of_neg hfac hnum_neg
  rw [hre_eq]
  exact mul_neg_of_pos_of_neg hs_pos hN_neg

/-- Convenience existential form of `re_det_surfaceImpedance_decoupledWitnessMaterial_neg`. -/
theorem exists_subsonic_re_det_surfaceImpedance_decoupledWitnessMaterial_neg :
    ∃ v : ℝ, 0 < v ∧ v < decoupledLimitingSpeed decoupledWitnessMaterial ∧
      ((Matrix.surfaceImpedance (loveMatrixX decoupledWitnessMaterial 1)
          (loveMatrixY decoupledWitnessMaterial 1)
          (loveShiftedZ decoupledWitnessMaterial 1 v)).det).re < 0 :=
  ⟨173 / 100, by norm_num, re_det_surfaceImpedance_decoupledWitnessMaterial_neg.1,
    re_det_surfaceImpedance_decoupledWitnessMaterial_neg.2⟩

/-! ### 3. `L_c → +∞` (`c → +∞`) Asymptotic Limit of `det N(v)` (lines 1197–1198) -/

private lemma decoupledMicroSpeedC_with_L_c (M : CosseratMaterial) (hρ : 0 < M.ρ) (hj : 0 < M.j)
    (hτ : 0 < M.τ_c) {L_c : ℝ} (hL : 0 ≤ L_c) :
    decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c } =
      L_c / Real.sqrt (M.ρ * M.j * M.τ_c ^ 2) := by
  rw [decoupledMicroSpeedC_def]
  have hden : 0 < M.ρ * M.j * M.τ_c ^ 2 := by positivity
  simp only [Real.sqrt_div (sq_nonneg L_c), Real.sqrt_sq hL]

private lemma tendsto_decoupledMicroSpeedC_atTop (M : CosseratMaterial) (hρ : 0 < M.ρ)
    (hj : 0 < M.j) (hτ : 0 < M.τ_c) :
    Tendsto (fun L_c : ℝ ↦ decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c })
      atTop atTop := by
  have hden : 0 < Real.sqrt (M.ρ * M.j * M.τ_c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : Tendsto (fun L_c : ℝ ↦ L_c / Real.sqrt (M.ρ * M.j * M.τ_c ^ 2)) atTop atTop :=
    Tendsto.atTop_div_const hden tendsto_id
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L_c hL
  exact (decoupledMicroSpeedC_with_L_c M hρ hj hτ hL).symm

private lemma hasPositiveInertia_with_L_c {M : CosseratMaterial} (hρ : 0 < M.ρ) (hj : 0 < M.j)
    (hτ : 0 < M.τ_c) {L_c : ℝ} (hL : 0 < L_c) :
    ({ M with μ_c := 0, L_c := L_c } : CosseratMaterial).HasPositiveInertia := by
  rw [CosseratMaterial.hasPositiveInertia_iff]
  exact ⟨hρ, hj, hL, hτ⟩

private lemma tendsto_sqrt_one_sub_const_div_sq (a : ℝ) :
    Tendsto (fun c : ℝ ↦ Real.sqrt (1 - a / c ^ 2)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun c : ℝ ↦ a / c ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have h1 : Tendsto (fun c : ℝ ↦ 1 - a / c ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero
  simpa using h1.sqrt

private lemma tendsto_c_sq_sub_rA_rB (a b : ℝ) :
    Tendsto (fun c : ℝ ↦ c ^ 2 * (1 - Real.sqrt (1 - a / c ^ 2) * Real.sqrt (1 - b / c ^ 2)))
      atTop (𝓝 ((a + b) / 2)) := by
  have htA := tendsto_sqrt_one_sub_const_div_sq a
  have htB := tendsto_sqrt_one_sub_const_div_sq b
  have hsum : Tendsto (fun c : ℝ ↦ 1 + Real.sqrt (1 - a / c ^ 2) * Real.sqrt (1 - b / c ^ 2))
      atTop (𝓝 2) := by
    simpa [one_add_one_eq_two] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (htA.mul htB)
  have hnum : Tendsto (fun c : ℝ ↦ a + b - (a * b) / c ^ 2) atTop (𝓝 (a + b)) := by
    have h0 : Tendsto (fun c : ℝ ↦ (a * b) / c ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using tendsto_const_nhds.sub h0
  have hlim : Tendsto (fun c : ℝ ↦ (a + b - (a * b) / c ^ 2) /
      (1 + Real.sqrt (1 - a / c ^ 2) * Real.sqrt (1 - b / c ^ 2))) atTop (𝓝 ((a + b) / 2)) :=
    hnum.div hsum (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max (Real.sqrt |a|) (Real.sqrt |b|) + 1)] with c hc
  have hca : |a| < c ^ 2 := by
    have h1 : Real.sqrt |a| < c := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (abs_nonneg _)] at h2
  have hcb : |b| < c ^ 2 := by
    have h1 : Real.sqrt |b| < c := lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (abs_nonneg _)] at h2
  have hc_pos : 0 < c := lt_of_le_of_lt
    (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) (by linarith)
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have ha1 : 0 ≤ 1 - a / c ^ 2 := by
    rw [sub_nonneg, div_le_one hc2_pos]; exact (le_abs_self a).trans hca.le
  have hb1 : 0 ≤ 1 - b / c ^ 2 := by
    rw [sub_nonneg, div_le_one hc2_pos]; exact (le_abs_self b).trans hcb.le
  set sA := Real.sqrt (1 - a / c ^ 2)
  set sB := Real.sqrt (1 - b / c ^ 2)
  have hsA2 : sA ^ 2 = 1 - a / c ^ 2 := Real.sq_sqrt ha1
  have hsB2 : sB ^ 2 = 1 - b / c ^ 2 := Real.sq_sqrt hb1
  have hden_pos : 0 < 1 + sA * sB := by positivity
  rw [div_eq_iff hden_pos.ne']
  have hid : (1 - sA * sB) * (1 + sA * sB) = 1 - sA ^ 2 * sB ^ 2 := by ring
  calc a + b - a * b / c ^ 2
      = c ^ 2 * (1 - (1 - a / c ^ 2) * (1 - b / c ^ 2)) := by
        field_simp [hc2_pos.ne']; ring
    _ = c ^ 2 * (1 - sA ^ 2 * sB ^ 2) := by rw [hsA2, hsB2]
    _ = c ^ 2 * (1 - sA * sB) * (1 + sA * sB) := by rw [← hid]; ring

private lemma re_det_decoupledMicroImpedanceN_scaled_tendsto {M : CosseratMaterial}
    (hρ : 0 < M.ρ) (hj : 0 < M.j) (hτ : 0 < M.τ_c)
    (hα₁₂ : 0 < M.α₁ + M.α₂) (hα₁₃ : 0 < 2 * M.α₁ + M.α₃) {k v : ℝ} (hk : k ≠ 0) (hv : 0 < v) :
    let coeff := 2 * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁
    Tendsto (fun L_c : ℝ ↦
        ((decoupledMicroImpedanceN { M with μ_c := 0, L_c := L_c } k v).det).re /
          decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c } ^ 4)
      atTop (𝓝 (4 * k ^ 4 * (M.α₁ * coeff) / (3 * M.α₁ + M.α₂ + M.α₃))) := by
  set a := v ^ 2 / (M.α₁ + M.α₂)
  set b := v ^ 2 / (2 * M.α₁ + M.α₃)
  have ha_pos : 0 < a := div_pos (sq_pos_of_pos hv) hα₁₂
  have hb_pos : 0 < b := div_pos (sq_pos_of_pos hv) hα₁₃
  have hab_pos : 0 < (a + b) / 2 := by positivity
  have hden_pos : 0 < Real.sqrt (M.ρ * M.j * M.τ_c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc_top := tendsto_decoupledMicroSpeedC_atTop M hρ hj hτ
  have hsub_lim : Tendsto (fun c : ℝ ↦ c ^ 2 * (1 - Real.sqrt (1 - a / c ^ 2) *
      Real.sqrt (1 - b / c ^ 2))) atTop (𝓝 ((a + b) / 2)) := tendsto_c_sq_sub_rA_rB a b
  have hmain_c : Tendsto (fun c : ℝ ↦
      (k ^ 4 / (c ^ 2 * (1 - Real.sqrt (1 - a / c ^ 2) * Real.sqrt (1 - b / c ^ 2))) ^ 2) *
        (v ^ 4 * Real.sqrt (1 - a / c ^ 2) * Real.sqrt (1 - b / c ^ 2) -
          (2 * M.α₁ * (c ^ 2 * (1 - Real.sqrt (1 - a / c ^ 2) * Real.sqrt (1 - b / c ^ 2))) -
            v ^ 2) ^ 2))
      atTop
      (𝓝 ((k ^ 4 / ((a + b) / 2) ^ 2) *
        (v ^ 4 * 1 * 1 - (2 * M.α₁ * ((a + b) / 2) - v ^ 2) ^ 2))) := by
    refine ((tendsto_const_nhds.div (hsub_lim.pow 2) (pow_ne_zero 2 hab_pos.ne')).mul
      (((tendsto_const_nhds.mul (tendsto_sqrt_one_sub_const_div_sq a)).mul
        (tendsto_sqrt_one_sub_const_div_sq b)).sub
        (((tendsto_const_nhds.mul hsub_lim).sub tendsto_const_nhds).pow 2)))
  have hid_lim : (k ^ 4 / ((a + b) / 2) ^ 2) *
        (v ^ 4 * 1 * 1 - (2 * M.α₁ * ((a + b) / 2) - v ^ 2) ^ 2) =
      4 * k ^ 4 * (M.α₁ * (2 * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) -
        (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁)) / (3 * M.α₁ + M.α₂ + M.α₃) := by
    set u : ℝ := M.α₁ + M.α₂
    set w : ℝ := 2 * M.α₁ + M.α₃
    set s : ℝ := a + b
    have hu : u ≠ 0 := hα₁₂.ne'
    have hw : w ≠ 0 := hα₁₃.ne'
    have huw : u * w ≠ 0 := mul_ne_zero hu hw
    have hu_add_w : u + w = 3 * M.α₁ + M.α₂ + M.α₃ := by dsimp [u, w]; ring
    have hsum_pos : 0 < 3 * M.α₁ + M.α₂ + M.α₃ := hu_add_w ▸ add_pos hα₁₂ hα₁₃
    have hs : s ≠ 0 := by positivity
    have hs2 : (s / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hs two_ne_zero)
    have hs_eq : s = v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃) / (u * w) := by
      dsimp only [s, a, b, u, w]
      rw [div_add_div _ _ hu hw]
      congr 1; ring
    have h1 : (k ^ 4 / (s / 2) ^ 2) * (v ^ 4 * 1 * 1 - (2 * M.α₁ * (s / 2) - v ^ 2) ^ 2) =
        4 * k ^ 4 * M.α₁ * (2 * v ^ 2 - M.α₁ * s) / s := by
      rw [div_mul_eq_mul_div, eq_div_iff hs]
      have hl : k ^ 4 * (v ^ 4 * 1 * 1 - (2 * M.α₁ * (s / 2) - v ^ 2) ^ 2) * s =
          (s / 2) ^ 2 * (4 * k ^ 4 * M.α₁ * (2 * v ^ 2 - M.α₁ * s)) := by ring
      rw [div_mul_eq_mul_div, hl, mul_div_cancel_left₀ _ hs2]
    rw [h1, hs_eq, div_div_eq_mul_div, eq_div_iff hsum_pos.ne']
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv.ne'
    have hd_ne : u * w ≠ 0 := huw
    have hnum_mul : (2 * v ^ 2 - M.α₁ * (v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃) / (u * w))) *
          (u * w) =
        v ^ 2 * (2 * u * w - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁) := by
      rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hd_ne]; ring
    calc 4 * k ^ 4 * M.α₁ *
            (2 * v ^ 2 - M.α₁ * (v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃) / (u * w))) * (u * w) /
          (v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃)) * (3 * M.α₁ + M.α₂ + M.α₃)
        = 4 * k ^ 4 * M.α₁ *
            ((2 * v ^ 2 - M.α₁ * (v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃) / (u * w))) * (u * w)) /
          (v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃)) * (3 * M.α₁ + M.α₂ + M.α₃) := by
          congr 2; ring
      _ = 4 * k ^ 4 * M.α₁ * (v ^ 2 * (2 * u * w - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁)) /
            (v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃)) * (3 * M.α₁ + M.α₂ + M.α₃) := by rw [hnum_mul]
      _ = v ^ 2 * (4 * k ^ 4 * (M.α₁ * (2 * u * w - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁))) /
            (v ^ 2 * (3 * M.α₁ + M.α₂ + M.α₃)) * (3 * M.α₁ + M.α₂ + M.α₃) := by
          congr 2; ring
      _ = 4 * k ^ 4 * (M.α₁ * (2 * u * w - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁)) /
            (3 * M.α₁ + M.α₂ + M.α₃) * (3 * M.α₁ + M.α₂ + M.α₃) := by
          rw [mul_div_mul_left _ _ hv2]
      _ = 4 * k ^ 4 * (M.α₁ * (2 * u * w - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁)) :=
          div_mul_cancel₀ _ hsum_pos.ne'
  rw [hid_lim] at hmain_c
  have hcomp := hmain_c.comp hc_top
  refine hcomp.congr' ?_
  set m₀ := max (v / Real.sqrt (M.α₁ + M.α₂)) (v / Real.sqrt (2 * M.α₁ + M.α₃))
  set L₀ := (m₀ + 1) * Real.sqrt (M.ρ * M.j * M.τ_c ^ 2)
  filter_upwards [eventually_gt_atTop (max L₀ 0)] with L_c hL
  have hL_pos : 0 < L_c := lt_of_le_of_lt (le_max_right _ _) hL
  have hL_gt : L₀ < L_c := lt_of_le_of_lt (le_max_left _ _) hL
  have hmA : v / Real.sqrt (M.α₁ + M.α₂) < m₀ + 1 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_one m₀)
  have hmB : v / Real.sqrt (2 * M.α₁ + M.α₃) < m₀ + 1 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one m₀)
  have hc_val : decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c } =
      L_c / Real.sqrt (M.ρ * M.j * M.τ_c ^ 2) :=
    decoupledMicroSpeedC_with_L_c M hρ hj hτ hL_pos.le
  have hc_ltA : v < decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c } *
      Real.sqrt (M.α₁ + M.α₂) := by
    rw [hc_val]
    have h1 : v / Real.sqrt (M.α₁ + M.α₂) < L_c / Real.sqrt (M.ρ * M.j * M.τ_c ^ 2) := by
      rw [lt_div_iff₀ hden_pos]
      exact lt_trans (mul_lt_mul_of_pos_right hmA hden_pos) hL_gt
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr hα₁₂)).mp h1
  have hc_ltB : v < decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c } *
      Real.sqrt (2 * M.α₁ + M.α₃) := by
    rw [hc_val]
    have h1 : v / Real.sqrt (2 * M.α₁ + M.α₃) < L_c / Real.sqrt (M.ρ * M.j * M.τ_c ^ 2) := by
      rw [lt_div_iff₀ hden_pos]
      exact lt_trans (mul_lt_mul_of_pos_right hmB hden_pos) hL_gt
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr hα₁₃)).mp h1
  have hI' := hasPositiveInertia_with_L_c hρ hj hτ hL_pos
  have hc_pos : 0 < decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c } :=
    decoupledMicroSpeedC_pos hI'
  set c := decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c }
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have hrA_eq : decoupledMicroRadA { M with μ_c := 0, L_c := L_c } v =
      c * Real.sqrt (1 - a / c ^ 2) := by
    rw [decoupledMicroRadA_def]
    calc Real.sqrt (c ^ 2 - v ^ 2 / (M.α₁ + M.α₂))
        = Real.sqrt (c ^ 2 * (1 - a / c ^ 2)) := by
          congr 1; dsimp [a]; field_simp [hc2_pos.ne']
      _ = Real.sqrt (c ^ 2) * Real.sqrt (1 - a / c ^ 2) := Real.sqrt_mul hc2_pos.le _
      _ = c * Real.sqrt (1 - a / c ^ 2) := by rw [Real.sqrt_sq hc_pos.le]
  have hrB_eq : decoupledMicroRadB { M with μ_c := 0, L_c := L_c } v =
      c * Real.sqrt (1 - b / c ^ 2) := by
    rw [decoupledMicroRadB_def]
    calc Real.sqrt (c ^ 2 - v ^ 2 / (2 * M.α₁ + M.α₃))
        = Real.sqrt (c ^ 2 * (1 - b / c ^ 2)) := by
          congr 1; dsimp [b]; field_simp [hc2_pos.ne']
      _ = Real.sqrt (c ^ 2) * Real.sqrt (1 - b / c ^ 2) := Real.sqrt_mul hc2_pos.le _
      _ = c * Real.sqrt (1 - b / c ^ 2) := by rw [Real.sqrt_sq hc_pos.le]
  have hd_eq : decoupledMicroDenom { M with μ_c := 0, L_c := L_c } v =
      c ^ 2 * (1 - Real.sqrt (1 - a / c ^ 2) * Real.sqrt (1 - b / c ^ 2)) := by
    rw [decoupledMicroDenom_def, hrA_eq, hrB_eq]; ring
  set sA := Real.sqrt (1 - a / c ^ 2)
  set sB := Real.sqrt (1 - b / c ^ 2)
  dsimp only [Function.comp_def]
  rw [re_det_decoupledMicroImpedanceN_eq hI' hα₁₂ hα₁₃ hk hv (lt_min hc_ltA hc_ltB)]
  change _ = _ / c ^ 4
  rw [hrA_eq, hrB_eq, hd_eq]
  have hd_pos := (decoupledMicroRadicands_pos_and_prod_lt hI' hα₁₂ hα₁₃ hv
    (lt_min hc_ltA hc_ltB)).2.2.2.2
  have hden0 : 1 - sA * sB ≠ 0 := by
    intro h0
    have hd_zero : decoupledMicroDenom { M with μ_c := 0, L_c := L_c } v = 0 := by
      rw [hd_eq, h0, mul_zero]
    exact hd_pos.ne' hd_zero
  change (k ^ 4 / (c ^ 2 * (1 - sA * sB)) ^ 2) *
      (v ^ 4 * sA * sB - (2 * M.α₁ * (c ^ 2 * (1 - sA * sB)) - v ^ 2) ^ 2) =
    (k ^ 4 / (c ^ 2 * (1 - sA * sB)) ^ 2) *
      (c ^ 2 * v ^ 4 * (c * sA) * (c * sB) -
        c ^ 4 * (2 * M.α₁ * (c ^ 2 * (1 - sA * sB)) - v ^ 2) ^ 2) / c ^ 4
  field_simp [hc_pos.ne', hden0]

/-- **`L_c → +∞` (`c → +∞`) classical-limit divergence (lines 1197–1198)**: for fixed `k ≠ 0`,
`v > 0`, positive inertia `(ρ, j, τ_c)`, `α₁ + α₂ > 0`, `2 α₁ + α₃ > 0`, and positive asymptotic
factor `α₁ * (2 (α₁ + α₂)(2 α₁ + α₃) - (3 α₁ + α₂ + α₃) α₁) > 0`, the decoupled microrotation
secular determinant tends to `+∞` as `L_c → +∞`. -/
theorem tendsto_re_det_decoupledMicroImpedanceN_atTop {M : CosseratMaterial} (hρ : 0 < M.ρ)
    (hj : 0 < M.j) (hτ : 0 < M.τ_c) (hα₁₂ : 0 < M.α₁ + M.α₂) (hα₁₃ : 0 < 2 * M.α₁ + M.α₃)
    (hpos : 0 < M.α₁ *
      (2 * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁))
    {k v : ℝ} (hk : k ≠ 0) (hv : 0 < v) :
    Tendsto (fun L_c : ℝ ↦
        ((decoupledMicroImpedanceN { M with μ_c := 0, L_c := L_c } k v).det).re)
      atTop atTop := by
  set c_fn := fun L_c : ℝ ↦ decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c }
  set L : ℝ := 4 * k ^ 4 * (M.α₁ *
    (2 * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁)) /
    (3 * M.α₁ + M.α₂ + M.α₃)
  have hsum_pos : 0 < 3 * M.α₁ + M.α₂ + M.α₃ := by linarith
  have hL_pos : 0 < L := by
    have hk4 : 0 < k ^ 4 := by positivity
    exact div_pos (mul_pos (mul_pos (by norm_num) hk4) hpos) hsum_pos
  have hscaled := re_det_decoupledMicroImpedanceN_scaled_tendsto hρ hj hτ hα₁₂ hα₁₃ hk hv
  have hc4_top : Tendsto (fun L_c : ℝ ↦ c_fn L_c ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp (tendsto_decoupledMicroSpeedC_atTop M hρ hj hτ)
  have hprod : Tendsto (fun L_c : ℝ ↦
      (((decoupledMicroImpedanceN { M with μ_c := 0, L_c := L_c } k v).det).re /
        c_fn L_c ^ 4) * c_fn L_c ^ 4) atTop atTop :=
    hscaled.pos_mul_atTop hL_pos hc4_top
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L_c hL
  have hc_pos := decoupledMicroSpeedC_pos (hasPositiveInertia_with_L_c hρ hj hτ hL)
  exact div_mul_cancel₀ _ (pow_ne_zero 4 hc_pos.ne')

/-- Under `M.HasPlanarStaticPositivity` (or `M.HasPositiveEnergy`), the asymptotic curvature
coefficient in `tendsto_re_det_decoupledMicroImpedanceN_atTop` is strictly positive, so
`det(decoupledMicroImpedanceN {M with μ_c := 0, L_c := L_c} k v).re → +∞` as `L_c → +∞`. -/
theorem tendsto_re_det_decoupledMicroImpedanceN_atTop_of_hasPlanarStaticPositivity
    {M : CosseratMaterial} (hρ : 0 < M.ρ) (hj : 0 < M.j) (hτ : 0 < M.τ_c)
    (hP : M.HasPlanarStaticPositivity) {k v : ℝ} (hk : k ≠ 0) (hv : 0 < v) :
    Tendsto (fun L_c : ℝ ↦
        ((decoupledMicroImpedanceN { M with μ_c := 0, L_c := L_c } k v).det).re)
      atTop atTop := by
  rcases (CosseratMaterial.hasPlanarStaticPositivity_iff M).mp hP with
    ⟨_, _, hα₁, hα₂, hα₁₃⟩
  have hα₁₂_sum : 0 < M.α₁ + M.α₂ := add_pos hα₁ hα₂
  have hα₁₃_sum : 0 < 2 * M.α₁ + M.α₃ := by linarith
  have hpoly : 2 * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁ =
      M.α₁ * (M.α₁ + M.α₃) + 2 * M.α₂ * (M.α₁ + M.α₃) + M.α₁ * M.α₂ := by ring
  have hcoeff : 0 < 2 * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) -
      (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁ := by
    rw [hpoly]; positivity
  exact tendsto_re_det_decoupledMicroImpedanceN_atTop hρ hj hτ hα₁₂_sum hα₁₃_sum
    (mul_pos hα₁ hcoeff) hk hv

/-- **Witness for lines 1156–1160 (`arXiv:2505.11103v2`, Section 6)**: unconditional
existence of a subsonic secular root `v ∈ [0, decoupledLimitingSpeed M)` fails in the decoupled
limit `μ_c = 0`: on `M₀ = { unitCosseratMaterial with μ_c := 0 }` (which satisfies
`HasPositiveInertia`, `HasDecoupledWaveConditions`, and strict curvature positivity `0 < α₁`,
`0 < α₂`, `0 < 2 * α₁ + 3 * α₃`) at `k = 1`, `Matrix.surfaceImpedance` is strictly positive
definite and nonsingular (and `det(decoupledMicroImpedanceN M₀ 1 v) ≠ 0`) across the entire
subsonic interval `[0, decoupledLimitingSpeed M₀)`. -/
theorem counterexample_decoupled_no_subsonic_love_wave :
    let M₀ : CosseratMaterial := { unitCosseratMaterial with μ_c := 0 }
    M₀.HasPositiveInertia ∧
    M₀.HasDecoupledWaveConditions ∧
    0 < M₀.α₁ ∧
    0 < M₀.α₂ ∧
    0 < 2 * M₀.α₁ + 3 * M₀.α₃ ∧
    M₀.μ_c = 0 ∧
    (∀ v ∈ Set.Ico 0 (decoupledLimitingSpeed M₀),
      (Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 v)).PosDef ∧
      (Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 v)).det ≠ 0 ∧
      (decoupledMicroImpedanceN M₀ 1 v).det ≠ 0) ∧
    (¬ ∃ v ∈ Set.Ico 0 (decoupledLimitingSpeed M₀),
      (Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 v)).det = 0) := by
  dsimp only
  set M₀ : CosseratMaterial := { unitCosseratMaterial with μ_c := 0 }
  have hI : M₀.HasPositiveInertia := by
    dsimp only [M₀]
    norm_num [CosseratMaterial.hasPositiveInertia_iff]
  have hDW : M₀.HasDecoupledWaveConditions := by
    dsimp only [M₀]
    norm_num [CosseratMaterial.hasDecoupledWaveConditions_iff]
  have hα₁ : 0 < M₀.α₁ := by dsimp only [M₀]; norm_num
  have hα₂ : 0 < M₀.α₂ := by dsimp only [M₀]; norm_num
  have hαbulk : 0 < 2 * M₀.α₁ + 3 * M₀.α₃ := by dsimp only [M₀]; norm_num
  have hX_inv : (loveMatrixX M₀ 1)⁻¹ = Matrix.diagonal ![1, 1 / 4, 1 / 5] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [loveMatrixX_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num [M₀, unitCosseratMaterial_def]
  have hlim_le : decoupledLimitingSpeed M₀ ≤ 1 := by
    calc decoupledLimitingSpeed M₀
        ≤ classicShearSpeed M₀ := decoupledLimitingSpeed_le_classicShearSpeed M₀
      _ = 1 := by rw [classicShearSpeed_def]; norm_num [M₀]
  have hall : ∀ v ∈ Set.Ico 0 (decoupledLimitingSpeed M₀),
      (Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 v)).PosDef ∧
      (Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 v)).det ≠ 0 ∧
      (decoupledMicroImpedanceN M₀ 1 v).det ≠ 0 := by
    intro v hv
    have hv1 : v < 1 := hv.2.trans_le hlim_le
    have hv_sq : v ^ 2 < 1 := by nlinarith [hv.1]
    have hrot := isRotationalPosDef_love_of_lt_decoupledLimitingSpeed hI hDW rfl one_ne_zero
      hv.1 hv.2
    let S := loveShiftedZ M₀ 1 v -
      loveMatrixY M₀ 1 * (loveMatrixX M₀ 1)⁻¹ * (loveMatrixY M₀ 1)ᵀ
    have hS_symm : S.IsSymm := by
      dsimp only [S]
      rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_loveShiftedZ _ _ _).eq,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, (isSymm_loveMatrixX _ _).eq, Matrix.mul_assoc]
    have hS_pd : S.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS_symm) fun w hw ↦ ?_
      rw [star_trivial]
      have hquad : w ⬝ᵥ S *ᵥ w =
          (1 - v ^ 2) * w 0 ^ 2 + (24 / 5 - v ^ 2) * w 1 ^ 2 + (4 - v ^ 2) * w 2 ^ 2 := by
        dsimp only [S]; rw [hX_inv]
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue,
          loveShiftedZ_apply, loveMatrixZ_apply_00, loveMatrixZ_apply_01, loveMatrixZ_apply_02,
          loveMatrixZ_apply_10, loveMatrixZ_apply_11, loveMatrixZ_apply_12,
          loveMatrixZ_apply_20, loveMatrixZ_apply_21, loveMatrixZ_apply_22,
          loveMatrixY_apply_00, loveMatrixY_apply_01, loveMatrixY_apply_02,
          loveMatrixY_apply_10, loveMatrixY_apply_11, loveMatrixY_apply_12,
          loveMatrixY_apply_20, loveMatrixY_apply_21, loveMatrixY_apply_22,
          Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte, M₀, unitCosseratMaterial_def]
        ring
      rw [hquad]
      have h0_nn : 0 ≤ (1 - v ^ 2) * w 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h1_nn : 0 ≤ (24 / 5 - v ^ 2) * w 1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h2_nn : 0 ≤ (4 - v ^ 2) * w 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      by_cases hw0 : w 0 ≠ 0
      · linarith [mul_pos (by linarith : 0 < 1 - v ^ 2) (sq_pos_of_ne_zero hw0)]
      · push Not at hw0
        by_cases hw1 : w 1 ≠ 0
        · linarith [mul_pos (by linarith : 0 < 24 / 5 - v ^ 2) (sq_pos_of_ne_zero hw1)]
        · push Not at hw1
          have hw2 : w 2 ≠ 0 := fun h2 ↦ hw (by ext i; fin_cases i <;> simp [hw0, hw1, h2])
          linarith [mul_pos (by linarith : 0 < 4 - v ^ 2) (sq_pos_of_ne_zero hw2)]
    have hM_pd := hrot.posDef_surfaceImpedance_of_posDef_schur hS_pd
    have hdet_pos : 0 < ((Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 v)).det).re :=
      hrot.posDef_surfaceImpedance_iff_re_det_pos_fin3.mp hM_pd
    have hdet_ne : (Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
        (loveShiftedZ M₀ 1 v)).det ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hdet_pos; exact lt_irrefl 0 hdet_pos
    have hN_ne : (decoupledMicroImpedanceN M₀ 1 v).det ≠ 0 :=
      mt (surfaceImpedance_love_det_eq_zero_iff_of_μ_c_eq_zero hI hDW rfl one_ne_zero
        hv.1 hv.2).mpr hdet_ne
    exact ⟨hM_pd, hdet_ne, hN_ne⟩
  exact ⟨hI, hDW, hα₁, hα₂, hαbulk, rfl, hall, fun ⟨v, hv, hdet0⟩ ↦ (hall v hv).2.1 hdet0⟩

/-- **Witness for lines 1197–1198 (`arXiv:2505.11103v2`, Section 6)**: under Eq. (6.23) /
Eq. (2.11) alone (`α₁ + α₂ > 0` and `2 α₁ + α₃ > 0`), the `L_c → +∞` (`c → +∞`) limit of
`((decoupledMicroImpedanceN {M with μ_c := 0, L_c := L_c} k v).det).re` need not be `+∞`: for
`M` with `(α₁, α₂, α₃) = (-5, 6, 11)` (where `α₁ + α₂ = 1 > 0` and `2 α₁ + α₃ = 1 > 0`) at
subsonic speed `v = 1 / 2` (which lies in `[0, decoupledLimitingSpeed { M with L_c := L_c })` for
all `L_c ≥ 1`), the real determinant tends to `-∞` (`Filter.atBot`). -/
theorem tendsto_re_det_decoupledMicroImpedanceN_atBot_counterexample :
    let M : CosseratMaterial :=
      { unitCosseratMaterial with μ_c := 0, α₁ := -5, α₂ := 6, α₃ := 11 }
    M.HasPositiveInertia ∧
      M.HasDecoupledWaveConditions ∧
      (∀ᶠ L_c : ℝ in atTop,
        (1 / 2 : ℝ) ∈ Set.Ico 0 (decoupledLimitingSpeed { M with L_c := L_c })) ∧
      Tendsto (fun L_c : ℝ ↦
          ((decoupledMicroImpedanceN { M with L_c := L_c } 1 (1 / 2)).det).re)
        atTop atBot := by
  dsimp only
  set M : CosseratMaterial :=
    { unitCosseratMaterial with μ_c := 0, α₁ := -5, α₂ := 6, α₃ := 11 }
  have hI : M.HasPositiveInertia := by
    dsimp only [M]
    norm_num [CosseratMaterial.hasPositiveInertia_iff]
  have hDW : M.HasDecoupledWaveConditions := by
    dsimp only [M]
    norm_num [CosseratMaterial.hasDecoupledWaveConditions_iff]
  have hsub : ∀ᶠ L_c : ℝ in atTop,
      (1 / 2 : ℝ) ∈ Set.Ico 0 (decoupledLimitingSpeed { M with L_c := L_c }) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L_c hL
    refine ⟨by norm_num, ?_⟩
    rw [decoupledLimitingSpeed_def, lt_min_iff, lt_min_iff]
    have hc_eq : decoupledMicroSpeedC { M with L_c := L_c } = L_c := by
      rw [decoupledMicroSpeedC_def]
      have harg : ({ M with L_c := L_c }.L_c ^ 2 /
          ({ M with L_c := L_c }.ρ * { M with L_c := L_c }.j *
            { M with L_c := L_c }.τ_c ^ 2)) = L_c ^ 2 := by
        norm_num [M]
      rw [harg, Real.sqrt_sq (by linarith)]
    have hsqrt1 : Real.sqrt ({ M with L_c := L_c }.α₁ + { M with L_c := L_c }.α₂) = 1 := by
      norm_num [M]
    have hsqrt2 : Real.sqrt (2 * { M with L_c := L_c }.α₁ + { M with L_c := L_c }.α₃) = 1 := by
      norm_num [M]
    refine ⟨?_, ?_, ?_⟩
    · rw [classicShearSpeed_def]; norm_num [M]
    · rw [hc_eq, hsqrt1, mul_one]; linarith
    · rw [hc_eq, hsqrt2, mul_one]; linarith
  refine ⟨hI, hDW, hsub, ?_⟩
  have hρ : 0 < M.ρ := by norm_num [M]
  have hj : 0 < M.j := by norm_num [M]
  have hτ : 0 < M.τ_c := by norm_num [M]
  have hα₁₂ : 0 < M.α₁ + M.α₂ := by norm_num [M]
  have hα₁₃ : 0 < 2 * M.α₁ + M.α₃ := by norm_num [M]
  have hscaled := re_det_decoupledMicroImpedanceN_scaled_tendsto hρ hj hτ hα₁₂ hα₁₃
    (one_ne_zero : (1 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) < 1 / 2)
  have hL_neg :
      4 * (1 : ℝ) ^ 4 * (M.α₁ *
        (2 * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) - (3 * M.α₁ + M.α₂ + M.α₃) * M.α₁)) /
        (3 * M.α₁ + M.α₂ + M.α₃) < 0 := by
    norm_num [M]
  set c_fn := fun L_c : ℝ ↦ decoupledMicroSpeedC { M with μ_c := 0, L_c := L_c }
  have hc4_top : Tendsto (fun L_c : ℝ ↦ c_fn L_c ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp (tendsto_decoupledMicroSpeedC_atTop M hρ hj hτ)
  have hprod := hscaled.neg_mul_atTop hL_neg hc4_top
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L_c hL
  have hc_pos := decoupledMicroSpeedC_pos (hasPositiveInertia_with_L_c hρ hj hτ hL)
  have hMeq : ({ M with μ_c := 0, L_c := L_c } : CosseratMaterial) = { M with L_c := L_c } := rfl
  rw [hMeq]
  exact div_mul_cancel₀ _ (pow_ne_zero 4 hc_pos.ne')

end Papers.arxiv_2505_11103
