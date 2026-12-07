module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09075.Equilibria
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Next-Generation Matrices, Reproductive Ratio, and Sensitivity Analysis

Next-generation matrices $(F, V)$ and spectral-radius reproductive ratio $\mathscr{R}_0(s, s^*)$,
and control/composition monotonicity (Proposition 2.2) for Section 2 (`\label{sec:OurModel}`) of
Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`), formalized under standard Lean axioms.

## Main declarations

* `nextGenF`, `nextGenV`, `reprodRatio`, `printedReprodRatio`: next-generation matrices, spectral
  radius $\rho(F V^{-1})$, and literal printed display.
* `trace_nextGenF_mul_inv_nextGenV`, `charpoly_nextGenF_mul_inv_nextGenV`,
  `norm_eigenvalue_le_reprodRatio`, `reprodRatio_eq_nested_fraction`, `reprodRatio_worstCase`,
  `reprodRatio_bestCase`: spectral characterization and boundary specializations.
* `antitoneOn_reprodRatio_alpha`, `antitoneOn_reprodRatio_eta`, `antitoneOn_reprodRatio_mu`,
  `antitoneOn_reprodRatio_nu`, `monotoneOn_reprodRatio_dfeSlice`,
  `monotoneOn_reprodRatio_dfe3_xi`: Proposition 2.2 (`\label{prop:sanity}`) and
  $\xi$-monotonicity.

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 2
  (`\label{sec:OurModel}`): `\eqref{eq:Rnot}` (lines 267–270), `\label{prop:sanity}`
  (lines 273–280), and lines 306–311.

## Formalization notes

* Statement discrepancy note (`\eqref{eq:Rnot}`, line 268): the first nested fraction prints
  `\alpha \mu s^* / (1 - \alpha) - \eta` instead of `\alpha (\mu^* - \mu) s^* / (1 - \alpha) - \eta`
  (`\omu` macro). Both `reprodRatio` and `printedReprodRatio` are defined here and coincide
  whenever $s^* = 0$ or $\mu^* = 2 \mu$. See `README.md#formalization-notes`.
-/

public section

open Filter Function Matrix Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Next-Generation Matrices, Reproductive Ratio, and Spectral Radius -/

private lemma le_of_sub_eq_nonneg {x y z : ℝ} (heq : y - x = z) (hz : 0 ≤ z) : x ≤ y := by
  linarith

/-- The $2 \times 2$ new-infection Jacobian matrix $F$ on $(I, I^*)$ at $(s, 0, 0, s^*, 0, 0)$. -/
def nextGenF (β α s sStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![β * (1 - α) ^ 2 * s, β * (1 - α) * s], ![β * (1 - α) * sStar, β * sStar]]
theorem nextGenF_def (β α s sStar : ℝ) : nextGenF β α s sStar =
    Matrix.of ![![β * (1 - α) ^ 2 * s, β * (1 - α) * s], ![β * (1 - α) * sStar, β * sStar]] := by
  rfl
@[simp] theorem nextGenF_apply_00 (β α s sStar : ℝ) :
    nextGenF β α s sStar 0 0 = β * (1 - α) ^ 2 * s := by rfl
@[simp] theorem nextGenF_apply_01 (β α s sStar : ℝ) :
    nextGenF β α s sStar 0 1 = β * (1 - α) * s := by rfl
@[simp] theorem nextGenF_apply_10 (β α s sStar : ℝ) :
    nextGenF β α s sStar 1 0 = β * (1 - α) * sStar := by rfl
@[simp] theorem nextGenF_apply_11 (β α s sStar : ℝ) :
    nextGenF β α s sStar 1 1 = β * sStar := by rfl

/-- Rank-at-most-one property of the new-infection matrix: $\det F = 0$. -/
@[simp] theorem det_nextGenF (β α s sStar : ℝ) : (nextGenF β α s sStar).det = 0 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- The $2 \times 2$ transition matrix $V$ on $(I, I^*)$ at $(s, 0, 0, s^*, 0, 0)$. -/
def nextGenV (γ δ μStar η μ ν sStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![γ + η + δ + (μStar - μ) * sStar, -ν], ![-(μStar - μ) * sStar, γ + ν + δ]]
theorem nextGenV_def (γ δ μStar η μ ν sStar : ℝ) : nextGenV γ δ μStar η μ ν sStar =
    Matrix.of ![![γ + η + δ + (μStar - μ) * sStar, -ν], ![-(μStar - μ) * sStar, γ + ν + δ]] := by
  rfl
@[simp] theorem nextGenV_apply_00 (γ δ μStar η μ ν sStar : ℝ) :
    nextGenV γ δ μStar η μ ν sStar 0 0 = γ + η + δ + (μStar - μ) * sStar := by rfl
@[simp] theorem nextGenV_apply_01 (γ δ μStar η μ ν sStar : ℝ) :
    nextGenV γ δ μStar η μ ν sStar 0 1 = -ν := by rfl
@[simp] theorem nextGenV_apply_10 (γ δ μStar η μ ν sStar : ℝ) :
    nextGenV γ δ μStar η μ ν sStar 1 0 = -(μStar - μ) * sStar := by rfl
@[simp] theorem nextGenV_apply_11 (γ δ μStar η μ ν sStar : ℝ) :
    nextGenV γ δ μStar η μ ν sStar 1 1 = γ + ν + δ := by rfl

/-- Factored determinant of the transition matrix $V$. -/
theorem det_nextGenV (γ δ μStar η μ ν sStar : ℝ) :
    (nextGenV γ δ μStar η μ ν sStar).det =
      (γ + δ) * (γ + η + ν + δ + (μStar - μ) * sStar) + η * ν := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Strict positivity of $\det V$ under biological parameter signs. -/
theorem det_nextGenV_pos {γ δ μStar η μ ν sStar : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 ≤ η) (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hsStar : 0 ≤ sStar) :
    0 < (nextGenV γ δ μStar η μ ν sStar).det := by
  rw [det_nextGenV]
  have hms : 0 ≤ (μStar - μ) * sStar := mul_nonneg (sub_nonneg.mpr hμ) hsStar
  nlinarith [mul_pos (show 0 < γ + δ by linarith) (show 0 < γ + η + ν + δ + (μStar - μ) * sStar
    by linarith)]

/-- Next-generation reproductive ratio $\mathscr{R}_0(s, s^*) = \rho(F V^{-1})$, written with
cleared $(1 - \alpha)$ factor so that $\alpha = 1$ has no removable $0 / 0$ singularity. -/
noncomputable def reprodRatio (β γ δ μStar α η μ ν s sStar : ℝ) : ℝ :=
  (β * ((1 - α) * ((1 - α) * (γ + ν + δ) + (μStar - μ) * sStar) * s +
    (γ + η + (1 - α) * ν + δ + (μStar - μ) * sStar) * sStar)) /
    ((γ + δ) * (γ + η + ν + δ + (μStar - μ) * sStar) + η * ν)
theorem reprodRatio_def (β γ δ μStar α η μ ν s sStar : ℝ) :
    reprodRatio β γ δ μStar α η μ ν s sStar =
      (β * ((1 - α) * ((1 - α) * (γ + ν + δ) + (μStar - μ) * sStar) * s +
        (γ + η + (1 - α) * ν + δ + (μStar - μ) * sStar) * sStar)) /
        ((γ + δ) * (γ + η + ν + δ + (μStar - μ) * sStar) + η * ν) := by rfl

/-- Nonnegativity of `reprodRatio` under biological parameter signs. -/
theorem reprodRatio_nonneg {β γ δ μStar α η μ ν s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η)
    (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    0 ≤ reprodRatio β γ δ μStar α η μ ν s sStar := by
  rw [reprodRatio_def]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hms : 0 ≤ (μStar - μ) * sStar := mul_nonneg (sub_nonneg.mpr hμ) hsStar
  have hden : 0 < (γ + δ) * (γ + η + ν + δ + (μStar - μ) * sStar) + η * ν := by
    rw [← det_nextGenV]; exact det_nextGenV_pos hγ hδ hη hμ hν hsStar
  exact div_nonneg (mul_nonneg hβ (add_nonneg
    (mul_nonneg (mul_nonneg h1α (add_nonneg (mul_nonneg h1α (by linarith)) hms)) hs)
    (mul_nonneg (by nlinarith) hsStar))) hden.le

/-- `reprodRatio` equals the trace of the next-generation matrix $F V^{-1}$. -/
theorem trace_nextGenF_mul_inv_nextGenV (β γ δ μStar α η μ ν s sStar : ℝ) :
    (nextGenF β α s sStar * (nextGenV γ δ μStar η μ ν sStar)⁻¹).trace =
      reprodRatio β γ δ μStar α η μ ν s sStar := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp only [nextGenF_apply_00, nextGenF_apply_01, nextGenF_apply_10, nextGenF_apply_11,
    det_nextGenV, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, nextGenV_apply_00, nextGenV_apply_01, nextGenV_apply_10,
    nextGenV_apply_11, smul_eq_mul, reprodRatio_def, div_eq_inv_mul]; ring

/-- The next-generation matrix $F V^{-1}$ has determinant zero. -/
theorem det_nextGenF_mul_inv_nextGenV (β γ δ μStar α η μ ν s sStar : ℝ) :
    (nextGenF β α s sStar * (nextGenV γ δ μStar η μ ν sStar)⁻¹).det = 0 := by
  rw [Matrix.det_mul, det_nextGenF, zero_mul]

/-- Characteristic polynomial of $F V^{-1}$ equals $X (X - \mathscr{R}_0(s, s^*))$. -/
theorem charpoly_nextGenF_mul_inv_nextGenV (β γ δ μStar α η μ ν s sStar : ℝ) :
    (nextGenF β α s sStar * (nextGenV γ δ μStar η μ ν sStar)⁻¹).charpoly =
      X * (X - C (reprodRatio β γ δ μStar α η μ ν s sStar)) := by
  rw [Matrix.charpoly_fin_two, trace_nextGenF_mul_inv_nextGenV, det_nextGenF_mul_inv_nextGenV,
    map_zero, add_zero]; ring

/-- Complex eigenvalues of $F V^{-1}$ are precisely $0$ and $\mathscr{R}_0(s, s^*)$. -/
theorem aeval_charpoly_nextGenF_mul_inv_nextGenV_eq_zero_iff
    (β γ δ μStar α η μ ν s sStar : ℝ) {z : ℂ} :
    aeval z (nextGenF β α s sStar * (nextGenV γ δ μStar η μ ν sStar)⁻¹).charpoly = 0 ↔
      z = 0 ∨ z = (reprodRatio β γ δ μStar α η μ ν s sStar : ℂ) := by
  rw [charpoly_nextGenF_mul_inv_nextGenV, map_mul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, mul_eq_zero, sub_eq_zero]; simp

/-- Spectral-radius characterization: `reprodRatio` is an eigenvalue of $F V^{-1}$ and dominates
every complex eigenvalue in modulus whenever `0 ≤ reprodRatio`. -/
theorem norm_eigenvalue_le_reprodRatio {β γ δ μStar α η μ ν s sStar : ℝ}
    (hR : 0 ≤ reprodRatio β γ δ μStar α η μ ν s sStar) :
    aeval (reprodRatio β γ δ μStar α η μ ν s sStar : ℂ)
        (nextGenF β α s sStar * (nextGenV γ δ μStar η μ ν sStar)⁻¹).charpoly = 0 ∧
      ∀ z : ℂ,
        aeval z (nextGenF β α s sStar * (nextGenV γ δ μStar η μ ν sStar)⁻¹).charpoly = 0 →
        ‖z‖ ≤ reprodRatio β γ δ μStar α η μ ν s sStar := by
  refine ⟨(aeval_charpoly_nextGenF_mul_inv_nextGenV_eq_zero_iff ..).mpr (Or.inr rfl), ?_⟩
  intro z hz
  rcases (aeval_charpoly_nextGenF_mul_inv_nextGenV_eq_zero_iff ..).mp hz with rfl | rfl
  · simpa using hR
  · simp [abs_of_nonneg hR]

/-- Equivalence of `reprodRatio` with the nested-fraction display (using $\mu^* - \mu$ in both
behavioral contagion terms) whenever $\gamma + \eta + \nu + \delta + (\mu^* - \mu) s^* \ne 0$. -/
theorem reprodRatio_eq_nested_fraction {β γ δ μStar α η μ ν s sStar : ℝ}
    (hD : γ + η + ν + δ + (μStar - μ) * sStar ≠ 0) :
    reprodRatio β γ δ μStar α η μ ν s sStar =
      (β * ((1 - α) ^ 2 * (1 + (α * (μStar - μ) * sStar / (1 - α) - η) /
          (γ + η + ν + δ + (μStar - μ) * sStar)) * s +
        (1 - α * ν / (γ + η + ν + δ + (μStar - μ) * sStar)) * sStar)) /
        (γ + δ + η * ν / (γ + η + ν + δ + (μStar - μ) * sStar)) := by
  set D := γ + η + ν + δ + (μStar - μ) * sStar
  have hden : γ + δ + η * ν / D = ((γ + δ) * D + η * ν) / D := by field_simp [hD]
  by_cases hα : 1 - α = 0
  · have hα1 : α = 1 := by linarith
    subst hα1; rw [reprodRatio_def, hden]
    have hnum : (β * ((1 - 1) ^ 2 * (1 + (1 * (μStar - μ) * sStar / (1 - 1) - η) / D) * s +
        (1 - 1 * ν / D) * sStar)) = (β * ((D - ν) * sStar)) / D := by field_simp [hD]; ring
    rw [hnum, div_div_div_cancel_right₀ hD]; dsimp [D]; ring_nf
  · rw [reprodRatio_def, hden]
    have hnum : (β * ((1 - α) ^ 2 * (1 + (α * (μStar - μ) * sStar / (1 - α) - η) / D) * s +
        (1 - α * ν / D) * sStar)) =
        (β * ((1 - α) * ((1 - α) * (γ + ν + δ) + (μStar - μ) * sStar) * s +
          (γ + η + (1 - α) * ν + δ + (μStar - μ) * sStar) * sStar)) / D := by
      field_simp [hD, hα]; dsimp [D]; ring
    rw [hnum, div_div_div_cancel_right₀ hD]

/-- Literal printed display for $\mathscr{R}_0(s, s^*)$, retaining the printed numerator factor
$\alpha \mu s^* / (1 - \alpha) - \eta$ in the first nested fraction. -/
noncomputable def printedReprodRatio (β γ δ μStar α η μ ν s sStar : ℝ) : ℝ :=
  (β * ((1 - α) ^ 2 * (1 + (α * μ * sStar / (1 - α) - η) /
      (γ + η + ν + δ + (μStar - μ) * sStar)) * s +
    (1 - α * ν / (γ + η + ν + δ + (μStar - μ) * sStar)) * sStar)) /
    (γ + δ + η * ν / (γ + η + ν + δ + (μStar - μ) * sStar))
theorem printedReprodRatio_def (β γ δ μStar α η μ ν s sStar : ℝ) :
    printedReprodRatio β γ δ μStar α η μ ν s sStar =
      (β * ((1 - α) ^ 2 * (1 + (α * μ * sStar / (1 - α) - η) /
          (γ + η + ν + δ + (μStar - μ) * sStar)) * s +
        (1 - α * ν / (γ + η + ν + δ + (μStar - μ) * sStar)) * sStar)) /
        (γ + δ + η * ν / (γ + η + ν + δ + (μStar - μ) * sStar)) := by rfl

/-- Agreement of `printedReprodRatio` and `reprodRatio` when $s^* = 0$. -/
theorem printedReprodRatio_eq_reprodRatio_of_sStar_eq_zero
    {β γ δ μStar α η μ ν s : ℝ} (hD : γ + η + ν + δ ≠ 0) :
    printedReprodRatio β γ δ μStar α η μ ν s 0 = reprodRatio β γ δ μStar α η μ ν s 0 := by
  rw [reprodRatio_eq_nested_fraction (by simpa using hD), printedReprodRatio_def]; simp

/-- Agreement of `printedReprodRatio` and `reprodRatio` when $\mu^* = 2 \mu$. -/
theorem printedReprodRatio_eq_reprodRatio_of_muStar_eq_two_mul
    {β γ δ μStar α η μ ν s sStar : ℝ} (hμ : μStar = 2 * μ)
    (hD : γ + η + ν + δ + (μStar - μ) * sStar ≠ 0) :
    printedReprodRatio β γ δ μStar α η μ ν s sStar = reprodRatio β γ δ μStar α η μ ν s sStar := by
  rw [reprodRatio_eq_nested_fraction hD, printedReprodRatio_def, show μStar - μ = μ by linarith]

/-- Worst-case reproductive ratio at $(s, s^*) = (0, b / \delta)$ and $\nu = 0$. -/
theorem reprodRatio_worstCase {b β γ δ μStar α η μ : ℝ}
    (hb : 0 ≤ b) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 ≤ η) (hμ : μ ≤ μStar) :
    reprodRatio β γ δ μStar α η μ 0 0 (b / δ) = (b / δ) * (β / (γ + δ)) := by
  rw [reprodRatio_def]
  have hms : 0 ≤ (μStar - μ) * (b / δ) := mul_nonneg (sub_nonneg.mpr hμ) (div_nonneg hb hδ.le)
  field_simp [show γ + η + δ + (μStar - μ) * (b / δ) ≠ 0 by linarith,
    show γ + δ ≠ 0 by linarith]; ring

/-- Best-case reproductive ratio at $(s, s^*) = (b / \delta, 0)$. -/
theorem reprodRatio_bestCase {b β γ δ μStar α η μ ν : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 ≤ η) (hν : 0 ≤ ν) :
    reprodRatio β γ δ μStar α η μ ν (b / δ) 0 =
      (b / δ) * (β * (1 - α) ^ 2 / (γ + η + δ)) := by
  rw [reprodRatio_def, show (γ + δ) * (γ + η + ν + δ + (μStar - μ) * 0) + η * ν =
    (γ + η + δ) * (γ + ν + δ) by ring]
  field_simp [show γ + ν + δ ≠ 0 by linarith, show γ + η + δ ≠ 0 by linarith]; ring

/-! ### 2. Sensitivity and Monotonicity Properties of the Reproductive Ratio -/

/-- Increasing the infectivity-reduction control $\alpha \in [0, 1]$ decreases `reprodRatio`. -/
theorem antitoneOn_reprodRatio_alpha {β γ δ μStar η μ ν s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 ≤ η) (hμ : μ ≤ μStar) (hν : 0 ≤ ν)
    (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    AntitoneOn (fun α ↦ reprodRatio β γ δ μStar α η μ ν s sStar) (Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  dsimp only; rw [reprodRatio_def, reprodRatio_def]
  have hden : 0 < (γ + δ) * (γ + η + ν + δ + (μStar - μ) * sStar) + η * ν := by
    rw [← det_nextGenV]; exact det_nextGenV_pos hγ hδ hη hμ hν hsStar
  have h1α₂ : 0 ≤ 1 - α₂ := sub_nonneg.mpr hα₂.2
  have hms : 0 ≤ (μStar - μ) * sStar := mul_nonneg (sub_nonneg.mpr hμ) hsStar
  have ht1 : (1 - α₂) * ((1 - α₂) * (γ + ν + δ) + (μStar - μ) * sStar) * s ≤
      (1 - α₁) * ((1 - α₁) * (γ + ν + δ) + (μStar - μ) * sStar) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by nlinarith) (by positivity)
      (by linarith)) hs
  have ht2 : (γ + η + (1 - α₂) * ν + δ + (μStar - μ) * sStar) * sStar ≤
      (γ + η + (1 - α₁) * ν + δ + (μStar - μ) * sStar) * sStar :=
    mul_le_mul_of_nonneg_right (by nlinarith) hsStar
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hβ) hden.le

/-- Increasing the compliant treatment-recovery control $\eta \ge 0$ decreases `reprodRatio`. -/
theorem antitoneOn_reprodRatio_eta {β γ δ μStar α μ ν s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ∈ Icc 0 1) (hμ : μ ≤ μStar) (hν : 0 ≤ ν)
    (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    AntitoneOn (fun η ↦ reprodRatio β γ δ μStar α η μ ν s sStar) (Ici 0) := by
  intro η₁ hη₁ η₂ hη₂ hle; dsimp only; rw [reprodRatio_def, reprodRatio_def]
  have hm : 0 ≤ μStar - μ := sub_nonneg.mpr hμ
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hdiff : 0 ≤ η₂ - η₁ := sub_nonneg.mpr hle
  rw [div_le_div_iff₀
    (det_nextGenV γ δ μStar η₂ μ ν sStar ▸ det_nextGenV_pos hγ hδ hη₂ hμ hν hsStar)
    (det_nextGenV γ δ μStar η₁ μ ν sStar ▸ det_nextGenV_pos hγ hδ hη₁ hμ hν hsStar)]
  exact le_of_sub_eq_nonneg (z := β * (η₂ - η₁) *
    ((1 - α) * ((1 - α) * (γ + ν + δ) + (μStar - μ) * sStar) * (γ + δ + ν) * s +
      ν * ((μStar - μ) * sStar + (1 - α) * (γ + δ + ν)) * sStar)) (by ring) (by positivity)

/-- Increasing the information-campaign control $\mu \le \mu^*$ decreases `reprodRatio`. -/
theorem antitoneOn_reprodRatio_mu {β γ δ μStar α η ν s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ∈ Icc 0 1) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    AntitoneOn (fun μ ↦ reprodRatio β γ δ μStar α η μ ν s sStar) (Iic μStar) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle; dsimp only; rw [reprodRatio_def, reprodRatio_def]
  have hα0 : 0 ≤ α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hdiff : 0 ≤ μ₂ - μ₁ := sub_nonneg.mpr hle
  rw [div_le_div_iff₀
    (det_nextGenV γ δ μStar η μ₂ ν sStar ▸ det_nextGenV_pos hγ hδ hη hμ₂ hν hsStar)
    (det_nextGenV γ δ μStar η μ₁ ν sStar ▸ det_nextGenV_pos hγ hδ hη hμ₁ hν hsStar)]
  exact le_of_sub_eq_nonneg (z := β * (μ₂ - μ₁) * sStar *
    ((1 - α) * (η * (γ + δ + ν) + α * (γ + δ) * (γ + ν + δ)) * s +
      (α * (γ + δ) + η) * ν * sStar)) (by ring) (by positivity)

/-- Increasing the educational compliance-recovery control $\nu \ge 0$ decreases `reprodRatio`. -/
theorem antitoneOn_reprodRatio_nu {β γ δ μStar α η μ s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ∈ Icc 0 1) (hη : 0 ≤ η) (hμ : μ ≤ μStar)
    (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    AntitoneOn (fun ν ↦ reprodRatio β γ δ μStar α η μ ν s sStar) (Ici 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hle; dsimp only; rw [reprodRatio_def, reprodRatio_def]
  have hm : 0 ≤ μStar - μ := sub_nonneg.mpr hμ
  have hα0 : 0 ≤ α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hdiff : 0 ≤ ν₂ - ν₁ := sub_nonneg.mpr hle
  rw [div_le_div_iff₀
    (det_nextGenV γ δ μStar η μ ν₂ sStar ▸ det_nextGenV_pos hγ hδ hη hμ hν₂ hsStar)
    (det_nextGenV γ δ μStar η μ ν₁ sStar ▸ det_nextGenV_pos hγ hδ hη hμ hν₁ hsStar)]
  exact le_of_sub_eq_nonneg (z := β * (ν₂ - ν₁) * (α * (γ + δ) + η) * sStar *
    ((1 - α) * (μStar - μ) * s + (γ + η + δ + (μStar - μ) * sStar))) (by ring) (by positivity)

/-- Along the total-population equilibrium slice $s + s^* = b / \delta$, the reproductive ratio
$s^* \mapsto \mathscr{R}_0(b / \delta - s^*, s^*)$ is monotone increasing on $[0, b / \delta]$. -/
theorem monotoneOn_reprodRatio_dfeSlice {b δ β γ μStar α η μ ν : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hβ : 0 ≤ β) (hγ : 0 < γ) (hα : α ∈ Icc 0 1)
    (hη : 0 ≤ η) (hμ : μ ≤ μStar) (hν : 0 ≤ ν) :
    MonotoneOn (fun sStar ↦ reprodRatio β γ δ μStar α η μ ν (b / δ - sStar) sStar)
      (Icc 0 (b / δ)) := by
  intro x hx y hy hxy; dsimp only; rw [reprodRatio_def, reprodRatio_def]
  set B := b / δ; set m := μStar - μ; set d₀ := (γ + δ) * (γ + η + ν + δ) + η * ν
  have hB : 0 ≤ B := div_nonneg hb hδ.le
  have hm : 0 ≤ m := sub_nonneg.mpr hμ
  have hα0 : 0 ≤ α := hα.1; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h2α : 0 ≤ 2 - α := by linarith [hα.2]
  have hx0 : 0 ≤ x := hx.1; have hy0 : 0 ≤ y := hy.1; have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hd₀ : 0 < d₀ := by
    dsimp [d₀]
    nlinarith [mul_pos (show 0 < γ + δ by linarith) (show 0 < γ + η + ν + δ by linarith)]
  rw [div_le_div_iff₀ (det_nextGenV γ δ μStar η μ ν x ▸ det_nextGenV_pos hγ hδ hη hμ hν hx0)
    (det_nextGenV γ δ μStar η μ ν y ▸ det_nextGenV_pos hγ hδ hη hμ hν hy0)]
  exact le_of_sub_eq_nonneg (z := β * (y - x) *
    ((1 - α) * m * B * (η * (γ + δ + ν) + α * (γ + δ) * (γ + ν + δ)) +
      d₀ * (α * (2 - α) * (γ + δ) + η + α * (1 - α) * ν) +
      α * m * d₀ * (x + y) + α * m ^ 2 * (γ + δ) * x * y)) (by dsimp [d₀]; ring) (by positivity)

/-- Increasing the baseline noncompliant influx fraction $\xi \in (0, 1]$ increases the
equilibrium reproductive ratio $\mathscr{R}_0(s_3(\xi), s_3^*(\xi))$. -/
theorem monotoneOn_reprodRatio_dfe3_xi {b δ β γ μStar α η μ ν : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hβ : 0 ≤ β) (hγ : 0 < γ) (hα : α ∈ Icc 0 1)
    (hη : 0 ≤ η) (hμ : μ ≤ μStar) (hν : 0 ≤ ν) :
    MonotoneOn (fun ξ ↦ reprodRatio β γ δ μStar α η μ ν
      (dfe3Compliant b δ μStar μ ν ξ) (dfe3Noncompliant b δ μStar μ ν ξ)) (Ioc 0 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle; dsimp only
  have h1_mem : dfe3Noncompliant b δ μStar μ ν ξ₁ ∈ Icc 0 (b / δ) :=
    ⟨dfe3Noncompliant_nonneg hb hδ hν hμ hξ₁.1.le, by
      linarith [dfe3Compliant_add_dfe3Noncompliant b δ μStar μ ν ξ₁,
        dfe3Compliant_nonneg hb hδ hν hμ ⟨hξ₁.1.le, hξ₁.2⟩]⟩
  have h2_mem : dfe3Noncompliant b δ μStar μ ν ξ₂ ∈ Icc 0 (b / δ) :=
    ⟨dfe3Noncompliant_nonneg hb hδ hν hμ hξ₂.1.le, by
      linarith [dfe3Compliant_add_dfe3Noncompliant b δ μStar μ ν ξ₂,
        dfe3Compliant_nonneg hb hδ hν hμ ⟨hξ₂.1.le, hξ₂.2⟩]⟩
  rw [show dfe3Compliant b δ μStar μ ν ξ₁ = b / δ - dfe3Noncompliant b δ μStar μ ν ξ₁ by
      linarith [dfe3Compliant_add_dfe3Noncompliant b δ μStar μ ν ξ₁],
    show dfe3Compliant b δ μStar μ ν ξ₂ = b / δ - dfe3Noncompliant b δ μStar μ ν ξ₂ by
      linarith [dfe3Compliant_add_dfe3Noncompliant b δ μStar μ ν ξ₂]]
  exact monotoneOn_reprodRatio_dfeSlice hb hδ hβ hγ hα hη hμ hν h1_mem h2_mem
    (monotone_dfe3Noncompliant hb hδ hν hμ hle)

end Papers.arxiv_2509_09075
