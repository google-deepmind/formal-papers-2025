module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Savelii
   Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov, "Variance Reduction Methods Do Not Need to
   Compute Full Gradients: Improved Efficiency through Shuffling", arXiv:2502.14648 (v2),
   https://arxiv.org/abs/2502.14648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arjevani–Carmon Zero-Chain Function and Subset `152`-Smoothness

Formalization of the Arjevani–Carmon non-convex zero-chain hard instance `l` on
`EuclideanSpace ℝ (Fin d)`, its building blocks `Ψ` (`zeroChainPsi`) and `Φ` (`zeroChainPhi`),
progress measure `prog` (`zeroChainProg`), explicit gradient and Hessian directional derivative,
uniform suboptimality and gradient bounds (`Δ₀ = 12`, `G₀ = 23`), non-stationarity whenever the
final coordinate vanishes (`‖∇ l(x)‖_∞ ≥ 1`), zero-chain progress property, and global
`152`-smoothness of every component subset sum `∑ j ∈ S, l_j`.

## Main declarations

* Smooth cutoff `Ψ`: `zeroChainPsi`, `zeroChainPsi_def`, `zeroChainPsiDeriv`,
  `zeroChainPsiDeriv_def`, `zeroChainPsiDeriv2`, `zeroChainPsiDeriv2_def`,
  `zeroChainPsi_of_le`, `zeroChainPsi_of_gt`, `zeroChainPsi_zero`, `zeroChainPsi_one`,
  `zeroChainPsi_nonneg`, `zeroChainPsi_pos_iff`, `zeroChainPsi_eq_zero_iff`,
  `zeroChainPsi_le_exp_one`, `zeroChainPsi_le_bound`, `one_le_zeroChainPsi_of_one_le`,
  `zeroChainPsi_eq_zero_or_neg`, `hasDerivAt_zeroChainPsi`, `hasDerivAt_zeroChainPsiDeriv`,
  `continuous_zeroChainPsi`, `continuous_zeroChainPsiDeriv`, `continuous_zeroChainPsiDeriv2`,
  `zeroChainPsiDeriv_of_le`, `zeroChainPsiDeriv_nonneg`, `zeroChainPsiDeriv_le_bound`,
  `zeroChainPsiDeriv_eq_zero_or_neg`, `zeroChainPsiDeriv2_of_le`, `abs_zeroChainPsiDeriv2_le`,
  `zeroChainPsiDeriv2_eq_zero_or_neg` (all in `Papers.arxiv_2502_14648`).
* Gaussian antiderivative `Φ`: `zeroChainPhi`, `zeroChainPhi_def`, `zeroChainPhiDeriv`,
  `zeroChainPhiDeriv_def`, `zeroChainPhiDeriv2`, `zeroChainPhiDeriv2_def`, `zeroChainPhi_pos`,
  `zeroChainPhi_nonneg`, `zeroChainPhi_le_sqrt`, `zeroChainPhi_le_bound`,
  `hasDerivAt_zeroChainPhi`, `hasDerivAt_zeroChainPhiDeriv`, `continuous_zeroChainPhi`,
  `continuous_zeroChainPhiDeriv`, `continuous_zeroChainPhiDeriv2`, `zeroChainPhiDeriv_pos`,
  `zeroChainPhiDeriv_nonneg`, `zeroChainPhiDeriv_le_exp_half`, `zeroChainPhiDeriv_le_bound`,
  `one_lt_zeroChainPhiDeriv_of_abs_lt_one`, `abs_zeroChainPhiDeriv2_le_one`
  (all in `Papers.arxiv_2502_14648`).
* Zero-chain components, objective, gradients, and progress: `zeroChainComp`,
  `zeroChainComp_def`, `zeroChainComp_zero_apply`, `zeroChainComp_succ_apply`,
  `zeroChainComp_of_ge`, `zeroChainComp_at_zero`, `zeroChain`, `zeroChain_def`,
  `zeroChain_at_zero`, `zeroChainCompGrad`, `zeroChainCompGrad_def`, `zeroChainCompGrad_of_ge`,
  `zeroChainCompGrad_coord`, `zeroChainGrad`, `zeroChainGrad_def`, `zeroChainGrad_coord`,
  `zeroChainProg`, `zeroChainProg_def`, `zeroChainProg_zero`, `zeroChainProg_le`,
  `zeroChainProg_le_iff`, `coord_eq_zero_of_zeroChainProg_le`,
  `last_coord_eq_zero_of_zeroChainProg_lt`, `zeroChainProg_smul`
  (all in `Papers.arxiv_2502_14648`).
* Differentiability and `152`-smoothness: `hasFDerivAt_zeroChainComp`,
  `hasFDerivAt_sum_zeroChainComp`, `hasFDerivAt_zeroChain`,
  `hasLipschitzGrad_sum_zeroChainComp`, `hasLipschitzGrad_zeroChainComp`,
  `hasLipschitzGrad_zeroChain` (all in `Papers.arxiv_2502_14648`).
* Global bounds and zero-chain properties: `zeroChain_zero_sub_le`, `bddBelow_range_zeroChain`,
  `norm_zeroChainGrad_coord_le`, `one_le_norm_zeroChainGrad_of_last_eq_zero`,
  `one_le_norm_zeroChainGrad_norm_of_last_eq_zero`,
  `zeroChainCompGrad_eq_zero_of_zeroChainProg_lt`, `zeroChainCompGrad_coord_eq_zero_of_lt`,
  `zeroChainProg_zeroChainCompGrad_le_of_ne`, `zeroChainProg_zeroChainCompGrad_le`,
  `zeroChainProg_sum_zeroChainCompGrad_le_of_notMem`, `zeroChainProg_sum_zeroChainCompGrad_le`,
  `zeroChainProg_zeroChainGrad_le` (all in `Papers.arxiv_2502_14648`).

## Source correspondence

From `aistats2026.tex`, Appendix Section `\label{sec:lower_bound}`:

* Definitions of `\Psi`, `\Phi`, `l`, `l_j`, and `\text{prog}`:
  `zeroChainPsi`, `zeroChainPhi`, `zeroChain`, `zeroChainComp`, `zeroChainProg`.
* Properties of `l` (`\Delta_0 = 12`, `L_0 = 152`, `G_0 = 23`, `\| \nabla l(x) \|_\infty \ge 1`,
  and zero-chain property):
  `zeroChain_zero_sub_le`, `hasLipschitzGrad_zeroChain`, `norm_zeroChainGrad_coord_le`,
  `one_le_norm_zeroChainGrad_of_last_eq_zero`, `zeroChainProg_zeroChainGrad_le`.
* Lemma `\ref{lemma_L_0-smooth}` and subset smoothness for finite-sum partitioning:
  `hasLipschitzGrad_zeroChainComp`, `hasLipschitzGrad_sum_zeroChainComp`, and
  `zeroChainProg_sum_zeroChainCompGrad_le_of_notMem`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14648

/-! ### Smooth cutoff function `Ψ` and sharp derivative bounds -/

section Psi

/-- Smooth Arjevani–Carmon cutoff `Ψ(z) = exp(1 - (2z - 1)⁻²)` for `z > 1/2` and `0` for
`z ≤ 1/2`. -/
def zeroChainPsi (z : ℝ) : ℝ := if z ≤ 1 / 2 then 0 else Real.exp (1 - (2 * z - 1)⁻¹ ^ 2)

/-- Defining formula for `zeroChainPsi`. -/
theorem zeroChainPsi_def (z : ℝ) :
    zeroChainPsi z = if z ≤ 1 / 2 then 0 else Real.exp (1 - (2 * z - 1)⁻¹ ^ 2) := rfl

/-- Explicit first derivative `Ψ'(z)` of `zeroChainPsi`. -/
def zeroChainPsiDeriv (z : ℝ) : ℝ :=
  if z ≤ 1 / 2 then 0 else 4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * z - 1)⁻¹ ^ 2)

/-- Defining formula for `zeroChainPsiDeriv`. -/
theorem zeroChainPsiDeriv_def (z : ℝ) :
    zeroChainPsiDeriv z =
      if z ≤ 1 / 2 then 0 else 4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * z - 1)⁻¹ ^ 2) := rfl

/-- Explicit second derivative `Ψ''(z)` of `zeroChainPsi`. -/
def zeroChainPsiDeriv2 (z : ℝ) : ℝ :=
  if z ≤ 1 / 2 then 0
  else 8 * (2 * z - 1)⁻¹ ^ 6 * (2 - 3 * (2 * z - 1) ^ 2) * Real.exp (1 - (2 * z - 1)⁻¹ ^ 2)

/-- Defining formula for `zeroChainPsiDeriv2`. -/
theorem zeroChainPsiDeriv2_def (z : ℝ) :
    zeroChainPsiDeriv2 z = if z ≤ 1 / 2 then 0 else 8 * (2 * z - 1)⁻¹ ^ 6 *
      (2 - 3 * (2 * z - 1) ^ 2) * Real.exp (1 - (2 * z - 1)⁻¹ ^ 2) := rfl

/-- For `z ≤ 1/2`, `zeroChainPsi z = 0`. -/
@[grind =] theorem zeroChainPsi_of_le {z : ℝ} (hz : z ≤ 1 / 2) : zeroChainPsi z = 0 :=
  ite_eq_left_iff.2 fun h ↦ absurd hz h

/-- For `1/2 < z`, `zeroChainPsi z = Real.exp (1 - (2 * z - 1)⁻¹ ^ 2)`. -/
theorem zeroChainPsi_of_gt {z : ℝ} (hz : 1 / 2 < z) :
    zeroChainPsi z = Real.exp (1 - (2 * z - 1)⁻¹ ^ 2) :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hz)

/-- Value at `0`: `zeroChainPsi 0 = 0`. -/
@[simp, grind =]
theorem zeroChainPsi_zero : zeroChainPsi 0 = 0 := zeroChainPsi_of_le (by norm_num)

/-- Value at `1`: `zeroChainPsi 1 = 1`. -/
@[simp, grind =]
theorem zeroChainPsi_one : zeroChainPsi 1 = 1 := by rw [zeroChainPsi_of_gt (by norm_num)]; norm_num

/-- Nonnegativity of `zeroChainPsi`. -/
theorem zeroChainPsi_nonneg (z : ℝ) : 0 ≤ zeroChainPsi z := by
  rw [zeroChainPsi_def]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

/-- Positivity characterization: `0 < zeroChainPsi z ↔ 1 / 2 < z`. -/
theorem zeroChainPsi_pos_iff {z : ℝ} : 0 < zeroChainPsi z ↔ 1 / 2 < z := by
  rw [zeroChainPsi_def]; split_ifs with hz
  · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd hz (not_le.2 h)⟩
  · exact ⟨fun _ ↦ not_le.1 hz, fun _ ↦ Real.exp_pos _⟩

/-- Vanishing characterization: `zeroChainPsi z = 0 ↔ z ≤ 1 / 2`. -/
theorem zeroChainPsi_eq_zero_iff {z : ℝ} : zeroChainPsi z = 0 ↔ z ≤ 1 / 2 :=
  ⟨fun h ↦ not_lt.1 fun hgt ↦ (zeroChainPsi_pos_iff.2 hgt).ne' h, zeroChainPsi_of_le⟩

/-- Global upper bound `zeroChainPsi z ≤ Real.exp 1`. -/
theorem zeroChainPsi_le_exp_one (z : ℝ) : zeroChainPsi z ≤ Real.exp 1 := by
  rw [zeroChainPsi_def]; split_ifs <;>
    [exact (Real.exp_pos _).le; exact Real.exp_le_exp.2 (by linarith [sq_nonneg (2 * z - 1)⁻¹])]

/-- Numerical upper bound `zeroChainPsi z ≤ 2.7183`. -/
theorem zeroChainPsi_le_bound (z : ℝ) : zeroChainPsi z ≤ 2.7183 :=
  (zeroChainPsi_le_exp_one z).trans (by linarith [Real.exp_one_lt_d9])

/-- For `1 ≤ z`, `1 ≤ zeroChainPsi z`. -/
theorem one_le_zeroChainPsi_of_one_le {z : ℝ} (hz : 1 ≤ z) : 1 ≤ zeroChainPsi z := by
  rw [zeroChainPsi_of_gt (by linarith)]
  have hinv : (2 * z - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv_nn : 0 ≤ (2 * z - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hsq : (2 * z - 1)⁻¹ ^ 2 ≤ 1 := by nlinarith
  simpa using Real.exp_le_exp.2 (show (0 : ℝ) ≤ 1 - (2 * z - 1)⁻¹ ^ 2 by linarith)

/-- At least one of `zeroChainPsi z` and `zeroChainPsi (-z)` vanishes for every `z : ℝ`. -/
theorem zeroChainPsi_eq_zero_or_neg (z : ℝ) : zeroChainPsi z = 0 ∨ zeroChainPsi (-z) = 0 := by
  rcases le_total z (1 / 2) with hz | hz <;>
    [exact Or.inl (zeroChainPsi_of_le hz); exact Or.inr (zeroChainPsi_of_le (by linarith))]

/-- For `z ≤ 1/2`, `zeroChainPsiDeriv z = 0`. -/
@[grind =] theorem zeroChainPsiDeriv_of_le {z : ℝ} (hz : z ≤ 1 / 2) : zeroChainPsiDeriv z = 0 :=
  ite_eq_left_iff.2 fun h ↦ absurd hz h

/-- Nonnegativity of `zeroChainPsiDeriv`. -/
theorem zeroChainPsiDeriv_nonneg (z : ℝ) : 0 ≤ zeroChainPsiDeriv z := by
  rw [zeroChainPsiDeriv_def]; split_ifs with hz
  · exact le_rfl
  · have hu : 0 < 2 * z - 1 := by linarith [not_le.1 hz]
    positivity

/-- At least one of `zeroChainPsiDeriv z` and `zeroChainPsiDeriv (-z)` vanishes. -/
theorem zeroChainPsiDeriv_eq_zero_or_neg (z : ℝ) :
    zeroChainPsiDeriv z = 0 ∨ zeroChainPsiDeriv (-z) = 0 := by
  rcases le_total z (1 / 2) with hz | hz
  · exact Or.inl (zeroChainPsiDeriv_of_le hz)
  · exact Or.inr (zeroChainPsiDeriv_of_le (by linarith))

/-- Sharp uniform upper bound `zeroChainPsiDeriv z ≤ 4.458`. -/
theorem zeroChainPsiDeriv_le_bound (z : ℝ) : zeroChainPsiDeriv z ≤ 4.458 := by
  rw [zeroChainPsiDeriv_def]; split_ifs with hz
  · norm_num
  · have hu : 0 < 2 * z - 1 := by linarith [not_le.1 hz]
    set w : ℝ := (2 * z - 1)⁻¹ ^ 2; set y : ℝ := 2 * w / 3
    have hy3 : y ^ 3 ≤ Real.exp (2 * w - 3) := by
      have hy_nn : 0 ≤ y := by positivity
      have hy_le : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
      exact (pow_le_pow_left₀ hy_nn hy_le 3).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; simp [y]; ring)
    have hw3 : 8 * w ^ 3 * Real.exp (-2 * w) ≤ 27 * Real.exp (-3) := by
      have hid : 8 * w ^ 3 = 27 * y ^ 3 := by simp [y]; ring
      have h8 : 8 * w ^ 3 ≤ 27 * Real.exp (2 * w - 3) := by linarith
      calc 8 * w ^ 3 * Real.exp (-2 * w) ≤ 27 * Real.exp (2 * w - 3) * Real.exp (-2 * w) :=
            mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
        _ = 27 * Real.exp (-3) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hsq : (4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - w)) ^ 2 ≤ 54 * Real.exp (-1) := by
      have hexp2 : Real.exp (1 - w) ^ 2 = Real.exp 2 * Real.exp (-2 * w) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      have hw_pow : (2 * z - 1)⁻¹ ^ 6 = w ^ 3 := by simp only [w]; ring
      have heq1 : (4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - w)) ^ 2 =
          2 * Real.exp 2 * (8 * w ^ 3 * Real.exp (-2 * w)) := by
        rw [show (4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - w)) ^ 2 =
          16 * (2 * z - 1)⁻¹ ^ 6 * Real.exp (1 - w) ^ 2 by ring, hw_pow, hexp2]; ring
      have heq2 : (2 : ℝ) * Real.exp 2 * (27 * Real.exp (-3)) = 54 * Real.exp (-1) := by
        rw [show (2 : ℝ) * Real.exp 2 * (27 * Real.exp (-3)) =
          54 * (Real.exp 2 * Real.exp (-3)) by ring, ← Real.exp_add]; norm_num
      calc (4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - w)) ^ 2 =
            2 * Real.exp 2 * (8 * w ^ 3 * Real.exp (-2 * w)) := heq1
        _ ≤ 2 * Real.exp 2 * (27 * Real.exp (-3)) := mul_le_mul_of_nonneg_left hw3 (by positivity)
        _ = 54 * Real.exp (-1) := heq2
    have hnum : 54 * Real.exp (-1) ≤ (4.458 : ℝ) ^ 2 := by
      rw [Real.exp_neg]; exact (mul_le_mul_of_nonneg_left
        (inv_anti₀ (by norm_num) Real.exp_one_gt_d9.le) (by norm_num)).trans (by norm_num)
    have hsq' : (4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * z - 1)⁻¹ ^ 2)) ^ 2 ≤ (4.458 : ℝ) ^ 2 :=
      hsq.trans hnum
    nlinarith [show 0 ≤ 4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * z - 1)⁻¹ ^ 2) by positivity]

/-- For `z ≤ 1/2`, `zeroChainPsiDeriv2 z = 0`. -/
@[grind =] theorem zeroChainPsiDeriv2_of_le {z : ℝ} (hz : z ≤ 1 / 2) : zeroChainPsiDeriv2 z = 0 :=
  ite_eq_left_iff.2 fun h ↦ absurd hz h

/-- At least one of `zeroChainPsiDeriv2 z` and `zeroChainPsiDeriv2 (-z)` vanishes. -/
theorem zeroChainPsiDeriv2_eq_zero_or_neg (z : ℝ) :
    zeroChainPsiDeriv2 z = 0 ∨ zeroChainPsiDeriv2 (-z) = 0 := by
  rcases le_total z (1 / 2) with hz | hz
  · exact Or.inl (zeroChainPsiDeriv2_of_le hz)
  · exact Or.inr (zeroChainPsiDeriv2_of_le (by linarith))

private theorem hasDerivAt_psi_aux_h (w : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 * x ^ 3 - 3 * x ^ 2) * Real.exp (-x))
      (w * (-2 * w ^ 2 + 9 * w - 6) * Real.exp (-w)) w := by
  have hp : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 - 3 * x ^ 2) (6 * w ^ 2 - 6 * w) w := by
    convert ((hasDerivAt_pow 3 w).const_mul 2).sub ((hasDerivAt_pow 2 w).const_mul 3) using 1; ring
  convert hp.mul (hasDerivAt_neg w).exp using 1; ring

private theorem aux_h_le_bound {w : ℝ} (hw : 3 / 2 ≤ w) :
    (2 * w ^ 3 - 3 * w ^ 2) * Real.exp (-w) ≤
      (2 * (3.687 : ℝ) ^ 3 - 3 * (3.687 : ℝ) ^ 2) * Real.exp (-3.686) := by
  let h : ℝ → ℝ := fun x ↦ (2 * x ^ 3 - 3 * x ^ 2) * Real.exp (-x)
  have hderiv : ∀ x, HasDerivAt h (x * (-2 * x ^ 2 + 9 * x - 6) * Real.exp (-x)) x :=
    hasDerivAt_psi_aux_h
  have hcont : Continuous h := by dsimp [h]; fun_prop
  rcases le_or_gt w 3.686 with hw1 | hw1
  · have hmono : MonotoneOn h (Icc (3 / 2 : ℝ) 3.686) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
      have hx_icc := interior_subset hx
      have hsq : (4 * x - 9) ^ 2 ≤ 33 := by nlinarith [sq_abs (4 * x - 9), hx_icc.1, hx_icc.2]
      exact mul_nonneg (mul_nonneg (by linarith [hx_icc.1]) (by linarith)) (Real.exp_pos _).le
    exact (hmono ⟨hw, hw1⟩ ⟨by norm_num, le_rfl⟩ hw1).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  · rcases le_or_gt 3.687 w with hw2 | hw2
    · have hanti : AntitoneOn h (Ici (3.687 : ℝ)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hcont.continuousOn
          (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
        have hx_ici : (3.687 : ℝ) ≤ x := interior_subset hx
        have hsq : 33 ≤ (4 * x - 9) ^ 2 := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (Real.exp_pos _).le
      exact (hanti le_rfl hw2 hw2).trans (by dsimp [h]; gcongr; norm_num)
    · have hp1 : w ^ 2 ≤ (3.687 : ℝ) ^ 2 := by nlinarith
      have hp2 : 2 * w - 3 ≤ 2 * (3.687 : ℝ) - 3 := by linarith
      have hpoly : 2 * w ^ 3 - 3 * w ^ 2 ≤ 2 * (3.687 : ℝ) ^ 3 - 3 * (3.687 : ℝ) ^ 2 := by
        rw [show 2 * w ^ 3 - 3 * w ^ 2 = w ^ 2 * (2 * w - 3) by ring,
          show 2 * (3.687 : ℝ) ^ 3 - 3 * (3.687 : ℝ) ^ 2 =
            (3.687 : ℝ) ^ 2 * (2 * 3.687 - 3) by ring]
        exact mul_le_mul hp1 hp2 (by linarith) (by positivity)
      exact mul_le_mul hpoly (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)

/-- Sharp uniform absolute bound `|zeroChainPsiDeriv2 z| ≤ 32.45`. -/
theorem abs_zeroChainPsiDeriv2_le (z : ℝ) : |zeroChainPsiDeriv2 z| ≤ 32.45 := by
  rw [zeroChainPsiDeriv2_def]; split_ifs with hz
  · norm_num
  · have hu : 0 < 2 * z - 1 := by linarith [not_le.1 hz]
    set w : ℝ := (2 * z - 1)⁻¹ ^ 2; have hw : 0 < w := by positivity
    have hrew : 8 * (2 * z - 1)⁻¹ ^ 6 * (2 - 3 * (2 * z - 1) ^ 2) *
          Real.exp (1 - (2 * z - 1)⁻¹ ^ 2) =
        8 * Real.exp 1 * ((2 * w ^ 3 - 3 * w ^ 2) * Real.exp (-w)) := by
      have hw_inv : (2 * z - 1) ^ 2 = w⁻¹ := by simp [w, inv_pow]
      have hw6 : (2 * z - 1)⁻¹ ^ 6 = w ^ 3 := by simp [w]; ring
      have hexp : Real.exp (1 - (2 * z - 1)⁻¹ ^ 2) = Real.exp 1 * Real.exp (-w) := by
        simp only [w]; rw [← Real.exp_add]; congr 1
      rw [hw6, hw_inv, hexp]; field_simp [hw.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    rcases le_or_gt w (3 / 2) with hw_le | hw_gt
    · have hpoly_nonpos : 2 * w ^ 3 - 3 * w ^ 2 ≤ 0 := by
        rw [show 2 * w ^ 3 - 3 * w ^ 2 = w ^ 2 * (2 * w - 3) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) (by linarith)
      have hpoly_abs : |2 * w ^ 3 - 3 * w ^ 2| ≤ 1 := by
        rw [abs_of_nonpos hpoly_nonpos]
        nlinarith [show 0 ≤ (w - 1) ^ 2 * (2 * w + 1) by positivity]
      have habs_prod : |(2 * w ^ 3 - 3 * w ^ 2) * Real.exp (-w)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa using mul_le_mul hpoly_abs (Real.exp_le_one_iff.2 (by linarith))
          (Real.exp_pos _).le zero_le_one
      exact (mul_le_mul_of_nonneg_left habs_prod (by positivity)).trans
        (by linarith [Real.exp_one_lt_d9])
    · have hpoly_nonneg : 0 ≤ (2 * w ^ 3 - 3 * w ^ 2) * Real.exp (-w) := by
        rw [show 2 * w ^ 3 - 3 * w ^ 2 = w ^ 2 * (2 * w - 3) by ring]
        exact mul_nonneg (mul_nonneg (sq_nonneg w) (by linarith)) (Real.exp_pos _).le
      rw [abs_of_nonneg hpoly_nonneg]
      have hsum_pos : 0 < ∑ k ∈ Finset.range 12, (3.686 : ℝ) ^ k / (k ! : ℝ) :=
        (by norm_num : (0 : ℝ) < (3.686 : ℝ) ^ 0 / ((0 : ℕ)! : ℝ)).trans_le
          (Finset.single_le_sum (f := fun k : ℕ ↦ (3.686 : ℝ) ^ k / (k ! : ℝ))
            (fun k _ ↦ by positivity) (by simp : (0 : ℕ) ∈ Finset.range 12))
      have hexp_inv : Real.exp (-3.686) ≤
          (∑ k ∈ Finset.range 12, (3.686 : ℝ) ^ k / (k ! : ℝ))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ hsum_pos (Real.sum_le_exp_of_nonneg (by norm_num) 12)
      have hprod := (aux_h_le_bound hw_gt.le).trans
        (mul_le_mul_of_nonneg_left hexp_inv (by norm_num))
      have h1 := mul_le_mul
        (by linarith [Real.exp_one_lt_d9] : 8 * Real.exp 1 ≤ 8 * 2.7182818286)
        hprod hpoly_nonneg (by norm_num)
      refine h1.trans ?_; norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem tendsto_inv_pow_mul_exp_neg_sq (k : ℕ) :
    Tendsto (fun u : ℝ ↦ u⁻¹ ^ k * Real.exp (-u⁻¹ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun v : ℝ ↦ v ^ k * Real.exp (-v ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_pow_atTop two_ne_zero))
      (eventually_ge_atTop 1 |>.mono fun _ _ ↦ by positivity)
      (eventually_ge_atTop 1 |>.mono fun _ hv ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by nlinarith) k)
          (Real.exp_pos _).le)
  exact hsq.comp tendsto_inv_nhdsGT_zero

private theorem tendsto_two_sub_one_nhdsGT :
    Tendsto (fun y : ℝ ↦ 2 * y - 1) (𝓝[>] (1 / 2 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Tendsto (fun y : ℝ ↦ 2 * y - 1) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (2 * (1 / 2 : ℝ) - 1)) :=
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * y - 1).continuousWithinAt
    simpa only [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num] using hc
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change (0 : ℝ) < 2 * y - 1; linarith [show (1 / 2 : ℝ) < y from hy]

private theorem exp_one_sub_inv_sq (u : ℝ) :
    Real.exp (1 - u⁻¹ ^ 2) = Real.exp 1 * Real.exp (-u⁻¹ ^ 2) := by rw [← Real.exp_add]; ring_nf

private theorem hasDerivAt_psi_exp {z : ℝ} (hu : 2 * z - 1 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (1 - (2 * x - 1)⁻¹ ^ 2))
      (4 * (2 * z - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * z - 1)⁻¹ ^ 2)) z := by
  have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul 2).sub_const 1
  have hinv : HasDerivAt (fun x : ℝ ↦ (2 * x - 1)⁻¹) (-2 / (2 * z - 1) ^ 2) z :=
    ((hinner.inv hu).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hp : HasDerivAt (fun x : ℝ ↦ (2 * x - 1)⁻¹ ^ 2) (-4 * (2 * z - 1)⁻¹ ^ 3) z := by
    refine (hinv.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, inv_pow]; field_simp [hu]; ring
  exact ((hp.const_sub 1).exp).congr_deriv (by ring)

/-- Global differentiability of `zeroChainPsi` with derivative `zeroChainPsiDeriv`. -/
theorem hasDerivAt_zeroChainPsi (z : ℝ) : HasDerivAt zeroChainPsi (zeroChainPsiDeriv z) z := by
  rcases lt_trichotomy z (1 / 2) with hz | rfl | hz
  · rw [zeroChainPsiDeriv_of_le hz.le]
    exact (hasDerivAt_const z 0).congr_of_eventuallyEq
      (gt_mem_nhds hz |>.mono fun y hy ↦ zeroChainPsi_of_le hy.le)
  · rw [zeroChainPsiDeriv_of_le le_rfl, hasDerivAt_iff_tendsto_slope,
      show 𝓝[≠] (1 / 2 : ℝ) = 𝓝[<] (1 / 2 : ℝ) ⊔ 𝓝[>] (1 / 2 : ℝ) by
        rw [← nhdsWithin_union, Iio_union_Ioi], tendsto_sup]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, zeroChainPsi_of_le (le_of_lt hy), zeroChainPsi_of_le le_rfl]; simp
    · have ht := ((tendsto_inv_pow_mul_exp_neg_sq 1).const_mul (2 * Real.exp 1)).comp
        tendsto_two_sub_one_nhdsGT
      rw [mul_zero] at ht; refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_gt : 1 / 2 < y := hy; have hy0 : 2 * y - 1 ≠ 0 := by linarith
      simp only [Function.comp_def, slope_def_field, zeroChainPsi_of_gt hy_gt,
        zeroChainPsi_of_le le_rfl, sub_zero, exp_one_sub_inv_sq, pow_one]
      field_simp [hy0]
  · rw [zeroChainPsiDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hz)]
    exact (hasDerivAt_psi_exp (by linarith)).congr_of_eventuallyEq
      (lt_mem_nhds hz |>.mono fun y hy ↦ zeroChainPsi_of_gt hy)

/-- Global differentiability of `zeroChainPsiDeriv` with derivative `zeroChainPsiDeriv2`. -/
theorem hasDerivAt_zeroChainPsiDeriv (z : ℝ) :
    HasDerivAt zeroChainPsiDeriv (zeroChainPsiDeriv2 z) z := by
  rcases lt_trichotomy z (1 / 2) with hz | rfl | hz
  · rw [zeroChainPsiDeriv2_of_le hz.le]
    exact (hasDerivAt_const z 0).congr_of_eventuallyEq
      (gt_mem_nhds hz |>.mono fun y hy ↦ zeroChainPsiDeriv_of_le hy.le)
  · rw [zeroChainPsiDeriv2_of_le le_rfl, hasDerivAt_iff_tendsto_slope,
      show 𝓝[≠] (1 / 2 : ℝ) = 𝓝[<] (1 / 2 : ℝ) ⊔ 𝓝[>] (1 / 2 : ℝ) by
        rw [← nhdsWithin_union, Iio_union_Ioi], tendsto_sup]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, zeroChainPsiDeriv_of_le (le_of_lt hy), zeroChainPsiDeriv_of_le le_rfl]
      simp
    · have ht := ((tendsto_inv_pow_mul_exp_neg_sq 4).const_mul (8 * Real.exp 1)).comp
        tendsto_two_sub_one_nhdsGT
      rw [mul_zero] at ht; refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_gt : 1 / 2 < y := hy; have hy0 : 2 * y - 1 ≠ 0 := by linarith
      simp only [Function.comp_def, slope_def_field, zeroChainPsiDeriv_def,
        ite_eq_right_iff.2 (fun h ↦ absurd h (not_le.2 hy_gt)),
        ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h), sub_zero, exp_one_sub_inv_sq]
      set u := 2 * y - 1
      rw [show y - 1 / 2 = u / 2 by dsimp [u]; ring]; field_simp [show u ≠ 0 from hy0]; ring
  · rw [zeroChainPsiDeriv2_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hz)]
    have hu : 2 * z - 1 ≠ 0 := by linarith
    have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul 2).sub_const 1
    have hinv : HasDerivAt (fun x : ℝ ↦ (2 * x - 1)⁻¹) (-2 / (2 * z - 1) ^ 2) z :=
      ((hinner.inv hu).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hp3 : HasDerivAt (fun x : ℝ ↦ 4 * (2 * x - 1)⁻¹ ^ 3) (-24 * (2 * z - 1)⁻¹ ^ 4) z := by
      refine ((hinv.fun_pow 3).const_mul 4).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, inv_pow]; field_simp [hu]; ring
    have hprod := hp3.mul (hasDerivAt_psi_exp hu)
    refine hprod.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [lt_mem_nhds hz] with y hy
      dsimp [Pi.mul_apply]
      rw [zeroChainPsiDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hy)]
    · simp only [inv_pow]; field_simp [hu]; ring

/-- Continuity of `zeroChainPsi`. -/
theorem continuous_zeroChainPsi : Continuous zeroChainPsi :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_zeroChainPsi z).continuousAt

/-- Continuity of `zeroChainPsiDeriv`. -/
theorem continuous_zeroChainPsiDeriv : Continuous zeroChainPsiDeriv :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_zeroChainPsiDeriv z).continuousAt

/-- Continuity of `zeroChainPsiDeriv2`. -/
theorem continuous_zeroChainPsiDeriv2 : Continuous zeroChainPsiDeriv2 := by
  rw [continuous_iff_continuousAt]; intro z
  rcases lt_trichotomy z (1 / 2) with hz | rfl | hz
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds hz] with y hy; exact (zeroChainPsiDeriv2_of_le hy.le).symm
  · rw [ContinuousAt, zeroChainPsiDeriv2_of_le le_rfl,
      show 𝓝 (1 / 2 : ℝ) = 𝓝[≤] (1 / 2 : ℝ) ⊔ 𝓝[>] (1 / 2 : ℝ) by
        rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ], tendsto_sup]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy; exact (zeroChainPsiDeriv2_of_le hy).symm
    · have ht6 := ((tendsto_inv_pow_mul_exp_neg_sq 6).const_mul (16 * Real.exp 1)).comp
        tendsto_two_sub_one_nhdsGT
      have ht4 := ((tendsto_inv_pow_mul_exp_neg_sq 4).const_mul (24 * Real.exp 1)).comp
        tendsto_two_sub_one_nhdsGT
      have hsub := ht6.sub ht4; rw [mul_zero, mul_zero, sub_zero] at hsub; refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_gt : 1 / 2 < y := hy; have hy0 : 2 * y - 1 ≠ 0 := by linarith
      simp only [Function.comp_def, zeroChainPsiDeriv2_def,
        ite_eq_right_iff.2 (fun h ↦ absurd h (not_le.2 hy_gt)), exp_one_sub_inv_sq]
      set u := 2 * y - 1; field_simp [show u ≠ 0 from hy0]; ring
  · have hc : ContinuousAt
        (fun x : ℝ ↦ 8 * (2 * x - 1)⁻¹ ^ 6 * (2 - 3 * (2 * x - 1) ^ 2) *
          Real.exp (1 - (2 * x - 1)⁻¹ ^ 2)) z := by
      have hne : 2 * z - 1 ≠ 0 := by linarith
      fun_prop (disch := exact hne)
    refine hc.congr ?_; filter_upwards [lt_mem_nhds hz] with y hy
    rw [zeroChainPsiDeriv2_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hy)]

end Psi

/-! ### Gaussian antiderivative `Φ` and sharp derivative bounds -/

section Phi

/-- Gaussian antiderivative `Φ(z) = √e * ∫_{-∞}^z exp(-t² / 2) dt`. -/
def zeroChainPhi (z : ℝ) : ℝ := Real.exp (1 / 2 : ℝ) * ∫ t in Set.Iic z, Real.exp (-t ^ 2 / 2)

/-- Defining formula for `zeroChainPhi`. -/
theorem zeroChainPhi_def (z : ℝ) :
    zeroChainPhi z = Real.exp (1 / 2 : ℝ) * ∫ t in Set.Iic z, Real.exp (-t ^ 2 / 2) := rfl

/-- Explicit first derivative `Φ'(z) = √e * exp(-z² / 2)`. -/
def zeroChainPhiDeriv (z : ℝ) : ℝ := Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)

/-- Defining formula for `zeroChainPhiDeriv`. -/
theorem zeroChainPhiDeriv_def (z : ℝ) :
    zeroChainPhiDeriv z = Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2) := rfl

/-- Explicit second derivative `Φ''(z) = -z * √e * exp(-z² / 2)`. -/
def zeroChainPhiDeriv2 (z : ℝ) : ℝ := -z * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)

/-- Defining formula for `zeroChainPhiDeriv2`. -/
theorem zeroChainPhiDeriv2_def (z : ℝ) :
    zeroChainPhiDeriv2 z = -z * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2) := rfl

private theorem integrable_exp_neg_half_sq : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) =
      fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ext t; ring_nf
  rw [hfun]; exact integrable_exp_neg_mul_sq (by norm_num)

/-- Strict positivity `0 < zeroChainPhi z`. -/
theorem zeroChainPhi_pos (z : ℝ) : 0 < zeroChainPhi z := by
  rw [zeroChainPhi_def]; refine mul_pos (Real.exp_pos _) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ (Real.exp_pos _).le) integrable_exp_neg_half_sq.integrableOn]
  have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) = univ := by
    ext t; simp [(Real.exp_pos _).ne']
  rw [hsupp, univ_inter]
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (z - 1) z))
    (measure_mono fun t ht ↦ ht.2.le)

/-- Nonnegativity `0 ≤ zeroChainPhi z`. -/
theorem zeroChainPhi_nonneg (z : ℝ) : 0 ≤ zeroChainPhi z := (zeroChainPhi_pos z).le

/-- Exact Gaussian upper bound `zeroChainPhi z ≤ √(2 * π * exp 1)`. -/
theorem zeroChainPhi_le_sqrt (z : ℝ) : zeroChainPhi z ≤ Real.sqrt (2 * Real.pi * Real.exp 1) := by
  rw [zeroChainPhi_def]
  have hint := setIntegral_le_integral (s := Set.Iic z) integrable_exp_neg_half_sq
    (ae_of_all _ fun t ↦ (Real.exp_pos _).le)
  have hgauss : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    have hfun : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) =
        fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ext t; ring_nf
    rw [hfun, integral_gaussian (1 / 2 : ℝ), div_div_eq_mul_div, div_one, mul_comm Real.pi 2]
  have hexp_sqrt : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
  calc Real.exp (1 / 2 : ℝ) * ∫ t in Set.Iic z, Real.exp (-t ^ 2 / 2) ≤
        Real.exp (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi) := by gcongr; simpa [hgauss] using hint
    _ = Real.sqrt (2 * Real.pi * Real.exp 1) := by
      rw [hexp_sqrt, ← Real.sqrt_mul (by positivity), mul_comm (Real.exp 1) (2 * Real.pi)]

/-- Numerical upper bound `zeroChainPhi z ≤ 4.133`. -/
theorem zeroChainPhi_le_bound (z : ℝ) : zeroChainPhi z ≤ 4.133 := by
  refine (zeroChainPhi_le_sqrt z).trans (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
  nlinarith [Real.pi_lt_d4, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1]

/-- Global differentiability of `zeroChainPhi` with derivative `zeroChainPhiDeriv`. -/
theorem hasDerivAt_zeroChainPhi (z : ℝ) : HasDerivAt zeroChainPhi (zeroChainPhiDeriv z) z := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have heq : zeroChainPhi =
      fun u ↦ Real.exp (1 / 2 : ℝ) * ((∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..u, f t) := by
    ext u
    have hsplit := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (a := (0 : ℝ)) (b := u)
      integrable_exp_neg_half_sq.integrableOn integrable_exp_neg_half_sq.integrableOn
    rw [zeroChainPhi_def]; congr 1; exact eq_add_of_sub_eq' hsplit
  have hd_int : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) (f z) z :=
    intervalIntegral.integral_hasDerivAt_right integrable_exp_neg_half_sq.intervalIntegrable
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  rw [heq, zeroChainPhiDeriv_def]
  simpa using ((hasDerivAt_const z (∫ t in Set.Iic (0 : ℝ), f t)).add hd_int).const_mul
    (Real.exp (1 / 2 : ℝ))

/-- Strict positivity `0 < zeroChainPhiDeriv z`. -/
theorem zeroChainPhiDeriv_pos (z : ℝ) : 0 < zeroChainPhiDeriv z := by
  rw [zeroChainPhiDeriv_def]; positivity

/-- Nonnegativity `0 ≤ zeroChainPhiDeriv z`. -/
theorem zeroChainPhiDeriv_nonneg (z : ℝ) : 0 ≤ zeroChainPhiDeriv z := (zeroChainPhiDeriv_pos z).le

/-- Exact upper bound `zeroChainPhiDeriv z ≤ Real.exp (1 / 2 : ℝ)`. -/
theorem zeroChainPhiDeriv_le_exp_half (z : ℝ) : zeroChainPhiDeriv z ≤ Real.exp (1 / 2 : ℝ) := by
  rw [zeroChainPhiDeriv_def]
  simpa using mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg z] : -z ^ 2 / 2 ≤ 0)) (Real.exp_pos _).le

/-- Numerical upper bound `zeroChainPhiDeriv z ≤ 1.649`. -/
theorem zeroChainPhiDeriv_le_bound (z : ℝ) : zeroChainPhiDeriv z ≤ 1.649 := by
  have hsq : (zeroChainPhiDeriv z) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (zeroChainPhiDeriv_nonneg z) (zeroChainPhiDeriv_le_exp_half z) 2
  have hexp1 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hbound : Real.exp 1 ≤ (1.649 : ℝ) ^ 2 := by
    linarith [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) ≤ (1.649 : ℝ) ^ 2 by norm_num]
  nlinarith [zeroChainPhiDeriv_nonneg z]

/-- Strict lower bound `1 < zeroChainPhiDeriv z` whenever `|z| < 1`. -/
theorem one_lt_zeroChainPhiDeriv_of_abs_lt_one {z : ℝ} (hz : |z| < 1) :
    1 < zeroChainPhiDeriv z := by
  rw [zeroChainPhiDeriv_def, ← Real.exp_add]
  refine Real.one_lt_exp_iff.2 ?_
  have hz2 : z ^ 2 < 1 := by nlinarith [sq_abs z, abs_nonneg z]
  linarith

/-- Global differentiability of `zeroChainPhiDeriv` with derivative `zeroChainPhiDeriv2`. -/
theorem hasDerivAt_zeroChainPhiDeriv (z : ℝ) :
    HasDerivAt zeroChainPhiDeriv (zeroChainPhiDeriv2 z) z := by
  have hinner : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-z) z := by
    convert (hasDerivAt_pow 2 z).neg.div_const 2 using 1; ring
  rw [show zeroChainPhiDeriv = fun x : ℝ ↦ Real.exp (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2) from rfl,
    zeroChainPhiDeriv2_def]
  convert hinner.exp.const_mul (Real.exp (1 / 2 : ℝ)) using 1; ring

/-- Global bound `|zeroChainPhiDeriv2 z| ≤ 1`. -/
theorem abs_zeroChainPhiDeriv2_le_one (z : ℝ) : |zeroChainPhiDeriv2 z| ≤ 1 := by
  rw [zeroChainPhiDeriv2_def, abs_mul, abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hz2 : z ^ 2 ≤ Real.exp (z ^ 2 - 1) := by linarith [Real.add_one_le_exp (z ^ 2 - 1)]
  have hexp1 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp2 : (Real.exp (-z ^ 2 / 2)) ^ 2 = Real.exp (-z ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have heq : (|z| * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)) ^ 2 =
      z ^ 2 * Real.exp (1 - z ^ 2) := by
    rw [show (|z| * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)) ^ 2 =
      |z| ^ 2 * (Real.exp (1 / 2 : ℝ)) ^ 2 * (Real.exp (-z ^ 2 / 2)) ^ 2 by ring,
      sq_abs, hexp1, hexp2, mul_assoc, ← Real.exp_add]; ring_nf
  have hsq : (|z| * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)) ^ 2 ≤ 1 := by
    calc (|z| * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)) ^ 2 =
          z ^ 2 * Real.exp (1 - z ^ 2) := heq
      _ ≤ Real.exp (z ^ 2 - 1) * Real.exp (1 - z ^ 2) :=
        mul_le_mul_of_nonneg_right hz2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [show 0 ≤ |z| * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2) by positivity]

/-- Continuity of `zeroChainPhi`. -/
theorem continuous_zeroChainPhi : Continuous zeroChainPhi :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_zeroChainPhi z).continuousAt

/-- Continuity of `zeroChainPhiDeriv`. -/
theorem continuous_zeroChainPhiDeriv : Continuous zeroChainPhiDeriv :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_zeroChainPhiDeriv z).continuousAt

/-- Continuity of `zeroChainPhiDeriv2`. -/
theorem continuous_zeroChainPhiDeriv2 : Continuous zeroChainPhiDeriv2 := by
  change Continuous fun z : ℝ ↦ -z * Real.exp (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2); fun_prop

end Phi

/-! ### Arjevani–Carmon zero-chain function `l`, components `l_j`, gradients, and `prog` -/

section ZeroChainDefs

/-- Zero-based `j`-th component `l_{j+1}(x)` of the Arjevani–Carmon zero-chain function on
`EuclideanSpace ℝ (Fin d)`. For `j ≥ d`, `zeroChainComp d j x = 0`. -/
def zeroChainComp (d j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if j = 0 then if h : 0 < d then -zeroChainPsi 1 * zeroChainPhi (x ⟨0, h⟩) else 0
  else if hj : j < d then
    zeroChainPsi (-(x ⟨j - 1, by omega⟩)) * zeroChainPhi (-(x ⟨j, hj⟩)) -
      zeroChainPsi (x ⟨j - 1, by omega⟩) * zeroChainPhi (x ⟨j, hj⟩)
  else 0

/-- Defining formula for `zeroChainComp`. -/
theorem zeroChainComp_def (d j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainComp d j x =
      if j = 0 then if h : 0 < d then -zeroChainPsi 1 * zeroChainPhi (x ⟨0, h⟩) else 0
      else if hj : j < d then
        zeroChainPsi (-(x ⟨j - 1, by omega⟩)) * zeroChainPhi (-(x ⟨j, hj⟩)) -
          zeroChainPsi (x ⟨j - 1, by omega⟩) * zeroChainPhi (x ⟨j, hj⟩)
      else 0 := rfl

/-- Evaluation of the first component (`j = 0`) when `0 < d`. -/
@[simp, grind =]
theorem zeroChainComp_zero_apply {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainComp d 0 x = -zeroChainPsi 1 * zeroChainPhi (x ⟨0, hd⟩) := by
  simp [zeroChainComp_def, hd]

/-- Evaluation of component `j` for `0 < j` and `j < d`. -/
theorem zeroChainComp_succ_apply {d j : ℕ} (hj0 : 0 < j) (hj : j < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainComp d j x =
      zeroChainPsi (-(x ⟨j - 1, by omega⟩)) * zeroChainPhi (-(x ⟨j, hj⟩)) -
        zeroChainPsi (x ⟨j - 1, by omega⟩) * zeroChainPhi (x ⟨j, hj⟩) := by
  simp [zeroChainComp_def, show j ≠ 0 by omega, hj]

/-- Outside `0 ≤ j < d`, `zeroChainComp d j x = 0`. -/
theorem zeroChainComp_of_ge {d j : ℕ} (hj : d ≤ j) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainComp d j x = 0 := by rw [zeroChainComp_def]; split_ifs <;> first | rfl | omega

/-- Value of `zeroChainComp` at `x = 0`. -/
@[simp, grind =]
theorem zeroChainComp_at_zero (d j : ℕ) :
    zeroChainComp d j 0 = if j = 0 ∧ 0 < d then -zeroChainPhi 0 else 0 := by
  rw [zeroChainComp_def]; split_ifs <;> simp_all [zeroChainPsi_one]

/-- Arjevani–Carmon zero-chain function `l(x) = ∑ j : Fin d, zeroChainComp d j.1 x`. -/
def zeroChain (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ j : Fin d, zeroChainComp d j.1 x

/-- Defining formula for `zeroChain`. -/
theorem zeroChain_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChain d x = ∑ j : Fin d, zeroChainComp d j.1 x := rfl

/-- Value of `zeroChain` at `0`: `0` when `d = 0`, and `-zeroChainPhi 0` when `0 < d`. -/
@[simp, grind =]
theorem zeroChain_at_zero (d : ℕ) : zeroChain d 0 = if 0 < d then -zeroChainPhi 0 else 0 := by
  rw [zeroChain_def]; cases d with | zero => simp | succ m => rw [Fin.sum_univ_succ]; simp

/-- Explicit Euclidean gradient `∇ l_{j+1}(x)` of `zeroChainComp d j`. -/
def zeroChainCompGrad (d j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if j = 0 then if h : 0 < d then (-zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, h⟩)) •
      EuclideanSpace.single (⟨0, h⟩ : Fin d) (1 : ℝ) else 0
  else if hj : j < d then
    (-zeroChainPsiDeriv (-(x ⟨j - 1, by omega⟩)) * zeroChainPhi (-(x ⟨j, hj⟩)) -
      zeroChainPsiDeriv (x ⟨j - 1, by omega⟩) * zeroChainPhi (x ⟨j, hj⟩)) •
        EuclideanSpace.single (⟨j - 1, by omega⟩ : Fin d) (1 : ℝ) +
    (-zeroChainPsi (-(x ⟨j - 1, by omega⟩)) * zeroChainPhiDeriv (-(x ⟨j, hj⟩)) -
      zeroChainPsi (x ⟨j - 1, by omega⟩) * zeroChainPhiDeriv (x ⟨j, hj⟩)) •
        EuclideanSpace.single (⟨j, hj⟩ : Fin d) (1 : ℝ)
  else 0

/-- Defining formula for `zeroChainCompGrad`. -/
theorem zeroChainCompGrad_def (d j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainCompGrad d j x =
      if j = 0 then if h : 0 < d then (-zeroChainPsi 1 * zeroChainPhiDeriv (x ⟨0, h⟩)) •
          EuclideanSpace.single (⟨0, h⟩ : Fin d) (1 : ℝ) else 0
      else if hj : j < d then
        (-zeroChainPsiDeriv (-(x ⟨j - 1, by omega⟩)) * zeroChainPhi (-(x ⟨j, hj⟩)) -
          zeroChainPsiDeriv (x ⟨j - 1, by omega⟩) * zeroChainPhi (x ⟨j, hj⟩)) •
            EuclideanSpace.single (⟨j - 1, by omega⟩ : Fin d) (1 : ℝ) +
        (-zeroChainPsi (-(x ⟨j - 1, by omega⟩)) * zeroChainPhiDeriv (-(x ⟨j, hj⟩)) -
          zeroChainPsi (x ⟨j - 1, by omega⟩) * zeroChainPhiDeriv (x ⟨j, hj⟩)) •
            EuclideanSpace.single (⟨j, hj⟩ : Fin d) (1 : ℝ)
      else 0 := rfl

/-- Outside `0 ≤ j < d`, `zeroChainCompGrad d j x = 0`. -/
theorem zeroChainCompGrad_of_ge {d j : ℕ} (hj : d ≤ j) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainCompGrad d j x = 0 := by rw [zeroChainCompGrad_def]; split_ifs <;> first | rfl | omega

private theorem single_apply_eq_ite {d : ℕ} (i k : Fin d) :
    (EuclideanSpace.single i (1 : ℝ)) k = if i = k then 1 else 0 := by
  simp only [PiLp.single_apply, eq_comm]

private theorem mk_pred_eq_iff {d j : ℕ} (hj0 : 0 < j) (hjd : j < d) (k : Fin d) :
    (⟨j - 1, by omega⟩ : Fin d) = k ↔ j = k.1 + 1 := by simp only [Fin.ext_iff]; omega

private theorem mk_eq_iff {d j : ℕ} (hjd : j < d) (k : Fin d) :
    (⟨j, hjd⟩ : Fin d) = k ↔ j = k.1 := by simp only [Fin.ext_iff]

/-- Explicit `k`-th coordinate of `zeroChainCompGrad d j x`. -/
theorem zeroChainCompGrad_coord (d j : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    zeroChainCompGrad d j x k =
      if j = k.1 then
        if k.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x k)
        else -zeroChainPsi (-(x ⟨k.1 - 1, by omega⟩)) * zeroChainPhiDeriv (-(x k)) -
          zeroChainPsi (x ⟨k.1 - 1, by omega⟩) * zeroChainPhiDeriv (x k)
      else if hj : j = k.1 + 1 ∧ j < d then
        -zeroChainPsiDeriv (-(x k)) * zeroChainPhi (-(x ⟨j, hj.2⟩)) -
          zeroChainPsiDeriv (x k) * zeroChainPhi (x ⟨j, hj.2⟩)
      else 0 := by
  rw [zeroChainCompGrad_def]; by_cases hj0 : j = 0
  · subst hj0; have hd : 0 < d := Fin.pos k
    simp only [↓reduceIte, hd, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, single_apply_eq_ite]
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · simp [hk0, show (⟨0, hd⟩ : Fin d) = k from Fin.ext hk0.symm]
    · simp [Ne.symm hk0, show (⟨0, hd⟩ : Fin d) ≠ k from fun h ↦ hk0 (congrArg Fin.val h).symm]
  · by_cases hj : j < d
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      simp only [hj0, ↓reduceIte, hj, ↓reduceDIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        single_apply_eq_ite, mk_pred_eq_iff hjpos hj, mk_eq_iff]
      by_cases hjk : j = k.1
      · simp [hjk, show k.1 ≠ 0 by omega]
      · by_cases hjk1 : j = k.1 + 1 <;> simp [hjk, hjk1]
    · simp [hj0, hj, show j ≠ k.1 from fun h ↦ hj (h ▸ k.2)]

/-- Explicit gradient `∇ l(x) = ∑ j : Fin d, zeroChainCompGrad d j.1 x`. -/
def zeroChainGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin d, zeroChainCompGrad d j.1 x

/-- Defining formula for `zeroChainGrad`. -/
theorem zeroChainGrad_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainGrad d x = ∑ j : Fin d, zeroChainCompGrad d j.1 x := rfl

private theorem sum_tridiag_coord {d : ℕ} (S : Finset (Fin d))
    (g : Fin d → EuclideanSpace ℝ (Fin d)) (dTerm oTerm : Fin d → ℝ)
    (hg : ∀ j k : Fin d, g j k = (if j = k then dTerm k else 0) +
      if j.1 = k.1 + 1 then oTerm j else 0) (k : Fin d) :
    (∑ j ∈ S, g j) k = (if k ∈ S then dTerm k else 0) +
      (if hk1 : k.1 + 1 < d then
        if (⟨k.1 + 1, hk1⟩ : Fin d) ∈ S then oTerm ⟨k.1 + 1, hk1⟩ else 0
      else 0) := by
  have hproj : (∑ j ∈ S, g j) k = ∑ j ∈ S, g j k := by
    change EuclideanSpace.proj (𝕜 := ℝ) k (∑ j ∈ S, g j) =
      ∑ j ∈ S, EuclideanSpace.proj (𝕜 := ℝ) k (g j)
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) _ S
  rw [hproj, Finset.sum_congr rfl fun j _ ↦ hg j k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1; by_cases hk1 : k.1 + 1 < d
  · simp only [hk1, ↓reduceDIte]
    have hcongr : (∑ j ∈ S, if j.1 = k.1 + 1 then oTerm j else 0) =
        ∑ j ∈ S, if j = (⟨k.1 + 1, hk1⟩ : Fin d) then oTerm ⟨k.1 + 1, hk1⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : j = (⟨k.1 + 1, hk1⟩ : Fin d)
      · subst h; simp
      · simp [h, show j.1 ≠ k.1 + 1 from fun h1 ↦ h (Fin.ext h1)]
    rw [hcongr, Finset.sum_ite_eq']
  · simp only [hk1, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ k.1 + 1 from fun h ↦ hk1 (h ▸ j.2)]

/-- Explicit `k`-th coordinate of `zeroChainGrad d x`. -/
theorem zeroChainGrad_coord (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    zeroChainGrad d x k =
      (if k.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x k)
      else -zeroChainPsi (-(x ⟨k.1 - 1, by omega⟩)) * zeroChainPhiDeriv (-(x k)) -
        zeroChainPsi (x ⟨k.1 - 1, by omega⟩) * zeroChainPhiDeriv (x k)) +
      (if hk1 : k.1 + 1 < d then
        -zeroChainPsiDeriv (-(x k)) * zeroChainPhi (-(x ⟨k.1 + 1, hk1⟩)) -
          zeroChainPsiDeriv (x k) * zeroChainPhi (x ⟨k.1 + 1, hk1⟩)
      else 0) := by
  let dTerm : Fin d → ℝ := fun k ↦ if k.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x k)
    else -zeroChainPsi (-(x ⟨k.1 - 1, by omega⟩)) * zeroChainPhiDeriv (-(x k)) -
      zeroChainPsi (x ⟨k.1 - 1, by omega⟩) * zeroChainPhiDeriv (x k)
  let oTerm : Fin d → ℝ := fun j ↦
    -zeroChainPsiDeriv (-(x ⟨j.1 - 1, by have := j.2; omega⟩)) * zeroChainPhi (-(x j)) -
      zeroChainPsiDeriv (x ⟨j.1 - 1, by have := j.2; omega⟩) * zeroChainPhi (x j)
  have htr : ∀ j k : Fin d, zeroChainCompGrad d j.1 x k =
      (if j = k then dTerm k else 0) + if j.1 = k.1 + 1 then oTerm j else 0 := by
    intro j k; rw [zeroChainCompGrad_coord]; by_cases hjk : j = k
    · simp [hjk, dTerm]
    · have hjv : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      by_cases hj1 : j.1 = k.1 + 1
      · have hj_and : j.1 = k.1 + 1 ∧ j.1 < d := ⟨hj1, j.2⟩
        have heq : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
        rw [ite_eq_right hjv, dite_eq_left hj_and, ite_eq_right hjk, ite_eq_left hj1]
        simp [oTerm, heq]
      · simp [hjk, hjv, hj1]
  rw [zeroChainGrad_def, sum_tridiag_coord Finset.univ (fun j ↦ zeroChainCompGrad d j.1 x)
    dTerm oTerm htr k]
  simp only [Finset.mem_univ, ↓reduceIte, dTerm]; by_cases hk1 : k.1 + 1 < d
  · have heq : (⟨k.1 + 1 - 1, by omega⟩ : Fin d) = k := Fin.ext (Nat.add_sub_cancel k.1 1)
    simp only [hk1, ↓reduceDIte, oTerm, heq]
  · simp only [hk1, ↓reduceDIte]

/-- One-based progress `prog(x)`: `0` if `x = 0`, else `1 + max {j | x j ≠ 0}`. -/
def zeroChainProg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  let s := Finset.univ.filter fun j : Fin d ↦ x j ≠ 0
  if hs : s.Nonempty then (s.max' hs).1 + 1 else 0

/-- Defining formula for `zeroChainProg`. -/
theorem zeroChainProg_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainProg d x =
      let s := Finset.univ.filter fun j : Fin d ↦ x j ≠ 0
      if hs : s.Nonempty then (s.max' hs).1 + 1 else 0 := rfl

/-- Progress of the zero vector is `0`. -/
@[simp, grind =]
theorem zeroChainProg_zero (d : ℕ) : zeroChainProg d 0 = 0 := by rw [zeroChainProg_def]; simp

/-- Progress is always bounded by the ambient dimension: `zeroChainProg d x ≤ d`. -/
theorem zeroChainProg_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : zeroChainProg d x ≤ d := by
  rw [zeroChainProg_def]; let s := Finset.univ.filter fun j : Fin d ↦ x j ≠ 0
  change (if hs : s.Nonempty then (s.max' hs).1 + 1 else 0) ≤ d
  split_ifs with hs <;> [exact (s.max' hs).2; exact Nat.zero_le d]

/-- Characterization `zeroChainProg d x ≤ m ↔ ∀ k : Fin d, m ≤ k.1 → x k = 0`. -/
theorem zeroChainProg_le_iff {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    zeroChainProg d x ≤ m ↔ ∀ k : Fin d, m ≤ k.1 → x k = 0 := by
  rw [zeroChainProg_def]; dsimp only; split_ifs with hs
  · constructor
    · intro hm k hk; by_contra hxk
      have hkv : k.1 ≤ ((Finset.univ.filter (fun j : Fin d ↦ x j ≠ 0)).max' hs).1 :=
        Finset.le_max' _ k (by simp [hxk])
      omega
    · intro hk
      have hne : x ((Finset.univ.filter (fun j : Fin d ↦ x j ≠ 0)).max' hs) ≠ 0 := by
        simpa using (Finset.mem_filter.1 (Finset.max'_mem _ hs)).2
      by_contra hlt; exact hne (hk _ (by omega))
  · exact ⟨fun _ k _ ↦ by by_contra hxk; exact hs ⟨k, by simp [hxk]⟩, fun _ ↦ Nat.zero_le m⟩

/-- Coordinates at index `k.1 ≥ zeroChainProg d x` vanish. -/
theorem coord_eq_zero_of_zeroChainProg_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {k : Fin d}
    (hk : zeroChainProg d x ≤ k.1) : x k = 0 := zeroChainProg_le_iff.1 le_rfl k hk

/-- If `zeroChainProg d x < d`, the final coordinate `x ⟨d - 1, _⟩` is zero. -/
theorem last_coord_eq_zero_of_zeroChainProg_lt {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : zeroChainProg d x < d) :
    x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0 := coord_eq_zero_of_zeroChainProg_le (by simp; omega)

/-- Scaling by a nonzero scalar preserves `zeroChainProg`. -/
theorem zeroChainProg_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainProg d (c • x) = zeroChainProg d x := by
  have hfilter : (Finset.univ.filter fun j : Fin d ↦ (c • x) j ≠ 0) =
      Finset.univ.filter fun j : Fin d ↦ x j ≠ 0 := by ext j; simp [hc]
  simp only [zeroChainProg_def, hfilter]

end ZeroChainDefs

/-! ### Fréchet differentiability and arbitrary-subset `152`-smoothness -/

section Smoothness

private theorem hasFDerivAt_coord_compose {d : ℕ} {u u' : ℝ → ℝ}
    (hu : ∀ z, HasDerivAt u (u' z) z) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ u (y i))
      (u' (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  ((hu (x i)).comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i)).congr_fderiv
    (by ext v; simp)

private theorem hasFDerivAt_neg_coord_compose {d : ℕ} {u u' : ℝ → ℝ}
    (hu : ∀ z, HasDerivAt u (u' z) z) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ u (-(y i)))
      ((-u' (-(x i))) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  ((hu (-(x i))).comp_hasFDerivAt x
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).neg).congr_fderiv (by ext v; simp)

private theorem innerSL_single_one {d : ℕ} (i : Fin d) :
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.proj (𝕜 := ℝ) i := by
  ext v; simp [EuclideanSpace.inner_single_left]

/-- Exact Fréchet derivative of each component `zeroChainComp d j`. -/
theorem hasFDerivAt_zeroChainComp (d j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (zeroChainComp d j) (innerSL ℝ (zeroChainCompGrad d j x)) x := by
  by_cases hj0 : j = 0
  · subst hj0; by_cases hd : 0 < d
    · have hf : zeroChainComp d 0 = fun y ↦ -zeroChainPsi 1 * zeroChainPhi (y ⟨0, hd⟩) := by
        ext y; simp [zeroChainComp_def, hd]
      have hderiv := (hasFDerivAt_coord_compose hasDerivAt_zeroChainPhi ⟨0, hd⟩ x).const_mul
        (-zeroChainPsi 1)
      rw [hf]; refine hderiv.congr_fderiv ?_
      simp only [zeroChainCompGrad_def, ↓reduceIte, hd, ↓reduceDIte, map_smul,
        innerSL_single_one, smul_smul]
    · have hf : zeroChainComp d 0 = 0 := by ext y; simp [zeroChainComp_def, hd]
      have hg : zeroChainCompGrad d 0 x = 0 := by simp [zeroChainCompGrad_def, hd]
      rw [hf, hg, map_zero]; exact hasFDerivAt_const 0 x
  · by_cases hj : j < d
    · let i0 : Fin d := ⟨j - 1, by omega⟩; let i1 : Fin d := ⟨j, hj⟩
      have hf : zeroChainComp d j = fun y ↦
          zeroChainPsi (-(y i0)) * zeroChainPhi (-(y i1)) -
            zeroChainPsi (y i0) * zeroChainPhi (y i1) := by
        ext y; simp [zeroChainComp_def, hj0, hj, i0, i1]
      have h1 := (hasFDerivAt_neg_coord_compose hasDerivAt_zeroChainPsi i0 x).mul
        (hasFDerivAt_neg_coord_compose hasDerivAt_zeroChainPhi i1 x)
      have h2 := (hasFDerivAt_coord_compose hasDerivAt_zeroChainPsi i0 x).mul
        (hasFDerivAt_coord_compose hasDerivAt_zeroChainPhi i1 x)
      rw [hf]; refine (h1.sub h2).congr_fderiv ?_
      simp only [zeroChainCompGrad_def, hj0, ↓reduceIte, hj, ↓reduceDIte, map_add, map_smul,
        innerSL_single_one]
      ext v; simp [i0, i1]; ring
    · have hf : zeroChainComp d j = 0 := by ext y; exact zeroChainComp_of_ge (not_lt.1 hj) y
      have hg : zeroChainCompGrad d j x = 0 := zeroChainCompGrad_of_ge (not_lt.1 hj) x
      rw [hf, hg, map_zero]; exact hasFDerivAt_const 0 x

/-- Exact Fréchet derivative of any subset sum `∑ j ∈ S, zeroChainComp d j.1`. -/
theorem hasFDerivAt_sum_zeroChainComp (d : ℕ) (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ ∑ j ∈ S, zeroChainComp d j.1 y)
      (innerSL ℝ (∑ j ∈ S, zeroChainCompGrad d j.1 x)) x :=
  (HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_zeroChainComp d j.1 x).congr_fderiv
    (map_sum (innerSL ℝ) _ S).symm

/-- Exact Fréchet derivative of the full zero-chain function `zeroChain d`. -/
theorem hasFDerivAt_zeroChain (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (zeroChain d) (innerSL ℝ (zeroChainGrad d x)) x :=
  hasFDerivAt_sum_zeroChainComp d Finset.univ x

private def hessZeroChainComp (d j : ℕ) (z v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if j = 0 then
    if h : 0 < d then
      (-zeroChainPsi 1 * zeroChainPhiDeriv2 (z ⟨0, h⟩) * v ⟨0, h⟩) •
        EuclideanSpace.single (⟨0, h⟩ : Fin d) (1 : ℝ) else 0
  else if hj : j < d then
    let i0 : Fin d := ⟨j - 1, by omega⟩; let i1 : Fin d := ⟨j, hj⟩
    let a := zeroChainPsiDeriv2 (-(z i0)) * zeroChainPhi (-(z i1)) -
      zeroChainPsiDeriv2 (z i0) * zeroChainPhi (z i1)
    let b := zeroChainPsiDeriv (-(z i0)) * zeroChainPhiDeriv (-(z i1)) -
      zeroChainPsiDeriv (z i0) * zeroChainPhiDeriv (z i1)
    let c := zeroChainPsi (-(z i0)) * zeroChainPhiDeriv2 (-(z i1)) -
      zeroChainPsi (z i0) * zeroChainPhiDeriv2 (z i1)
    (a * v i0 + b * v i1) • EuclideanSpace.single i0 (1 : ℝ) +
      (b * v i0 + c * v i1) • EuclideanSpace.single i1 (1 : ℝ)
  else 0

private theorem hasDerivAt_line_coord_compose {d : ℕ} {u u' : ℝ → ℝ}
    (hu : ∀ r, HasDerivAt u (u' r) r) (i : Fin d)
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u ((x + s • v) i)) (u' ((x + t • v) i) * v i) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ (x + s • v) i) (v i) t :=
    (by simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i) :
      HasDerivAt (fun s : ℝ ↦ x i + s * v i) (v i) t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp)
  exact (hu ((x + t • v) i)).comp t hl

private theorem hasDerivAt_line_neg_coord_compose {d : ℕ} {u u' : ℝ → ℝ}
    (hu : ∀ r, HasDerivAt u (u' r) r) (i : Fin d)
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (-((x + s • v) i))) (-u' (-((x + t • v) i)) * v i) t := by
  have hsm : HasDerivAt (fun s : ℝ ↦ x i + s * v i) (v i) t := by
    simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
  have hl : HasDerivAt (fun s : ℝ ↦ -((x + s • v) i)) (-v i) t :=
    hsm.neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
  exact ((hu (-((x + t • v) i))).comp t hl).congr_deriv (by ring)

private theorem hasDerivAt_line_zeroChainCompGrad {d j : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zeroChainCompGrad d j (x + s • v))
      (hessZeroChainComp d j (x + t • v) v) t := by
  by_cases hj0 : j = 0
  · subst hj0; by_cases hd : 0 < d
    · have hfn : (fun s : ℝ ↦ zeroChainCompGrad d 0 (x + s • v)) =
          fun s : ℝ ↦ (-zeroChainPsi 1 * zeroChainPhiDeriv ((x + s • v) ⟨0, hd⟩)) •
            EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
        ext s k; simp [zeroChainCompGrad_def, hd]
      have hsc := (hasDerivAt_line_coord_compose hasDerivAt_zeroChainPhiDeriv ⟨0, hd⟩ x v t)
        |>.const_mul (-zeroChainPsi 1)
      rw [hfn]
      refine (hsc.smul_const (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))).congr_deriv ?_
      simp only [hessZeroChainComp, ↓reduceIte, hd, ↓reduceDIte]; congr 1; ring
    · have hfn : (fun s : ℝ ↦ zeroChainCompGrad d 0 (x + s • v)) = 0 := by
        ext s k; simp [zeroChainCompGrad_def, hd]
      rw [hfn, show hessZeroChainComp d 0 (x + t • v) v = 0 by simp [hessZeroChainComp, hd]]
      exact hasDerivAt_const t 0
  · by_cases hj : j < d
    · let i0 : Fin d := ⟨j - 1, by omega⟩; let i1 : Fin d := ⟨j, hj⟩
      have hfn : (fun s : ℝ ↦ zeroChainCompGrad d j (x + s • v)) = fun s : ℝ ↦
          (-zeroChainPsiDeriv (-((x + s • v) i0)) * zeroChainPhi (-((x + s • v) i1)) -
            zeroChainPsiDeriv ((x + s • v) i0) * zeroChainPhi ((x + s • v) i1)) •
              EuclideanSpace.single i0 (1 : ℝ) +
          (-zeroChainPsi (-((x + s • v) i0)) * zeroChainPhiDeriv (-((x + s • v) i1)) -
            zeroChainPsi ((x + s • v) i0) * zeroChainPhiDeriv ((x + s • v) i1)) •
              EuclideanSpace.single i1 (1 : ℝ) := by
        ext s k; simp [zeroChainCompGrad_def, hj0, hj, i0, i1]
      have h0a := (hasDerivAt_line_neg_coord_compose hasDerivAt_zeroChainPsiDeriv i0 x v t).neg.mul
        (hasDerivAt_line_neg_coord_compose hasDerivAt_zeroChainPhi i1 x v t)
      have h0b := (hasDerivAt_line_coord_compose hasDerivAt_zeroChainPsiDeriv i0 x v t).mul
        (hasDerivAt_line_coord_compose hasDerivAt_zeroChainPhi i1 x v t)
      have h1a := (hasDerivAt_line_neg_coord_compose hasDerivAt_zeroChainPsi i0 x v t).neg.mul
        (hasDerivAt_line_neg_coord_compose hasDerivAt_zeroChainPhiDeriv i1 x v t)
      have h1b := (hasDerivAt_line_coord_compose hasDerivAt_zeroChainPsi i0 x v t).mul
        (hasDerivAt_line_coord_compose hasDerivAt_zeroChainPhiDeriv i1 x v t)
      rw [hfn]
      refine ((h0a.sub h0b).smul_const (EuclideanSpace.single i0 (1 : ℝ)) |>.add
        ((h1a.sub h1b).smul_const (EuclideanSpace.single i1 (1 : ℝ)))).congr_deriv ?_
      simp only [hessZeroChainComp, hj0, ↓reduceIte, hj, ↓reduceDIte]
      dsimp only [Pi.neg_apply]; congr 1 <;> congr 1 <;> ring
    · have hfn : (fun s : ℝ ↦ zeroChainCompGrad d j (x + s • v)) = 0 := by
        ext s k; simp [zeroChainCompGrad_of_ge (not_lt.1 hj)]
      rw [hfn, show hessZeroChainComp d j (x + t • v) v = 0 by simp [hessZeroChainComp, hj0, hj]]
      exact hasDerivAt_const t 0

private theorem hessZeroChainComp_coord {d : ℕ} (j k : Fin d) (z v : EuclideanSpace ℝ (Fin d)) :
    hessZeroChainComp d j.1 z v k =
      (if j = k then
        if k.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv2 (z k) * v k
        else (zeroChainPsiDeriv (-(z ⟨k.1 - 1, by omega⟩)) * zeroChainPhiDeriv (-(z k)) -
            zeroChainPsiDeriv (z ⟨k.1 - 1, by omega⟩) * zeroChainPhiDeriv (z k)) *
            v ⟨k.1 - 1, by omega⟩ +
          (zeroChainPsi (-(z ⟨k.1 - 1, by omega⟩)) * zeroChainPhiDeriv2 (-(z k)) -
            zeroChainPsi (z ⟨k.1 - 1, by omega⟩) * zeroChainPhiDeriv2 (z k)) * v k
      else 0) +
      (if j.1 = k.1 + 1 then
        (zeroChainPsiDeriv2 (-(z k)) * zeroChainPhi (-(z j)) -
          zeroChainPsiDeriv2 (z k) * zeroChainPhi (z j)) * v k +
        (zeroChainPsiDeriv (-(z k)) * zeroChainPhiDeriv (-(z j)) -
          zeroChainPsiDeriv (z k) * zeroChainPhiDeriv (z j)) * v j
      else 0) := by
  rw [hessZeroChainComp]
  by_cases hj0 : j.1 = 0
  · have hd : 0 < d := Fin.pos k
    simp only [hj0, ↓reduceIte, hd, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, single_apply_eq_ite]
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · have hjeq : j = k := Fin.ext (hj0.trans hk0.symm)
      have heq : (⟨0, hd⟩ : Fin d) = k := Fin.ext hk0.symm
      simp [hjeq, hk0, heq]
    · have hjne : j ≠ k := fun h ↦ hk0 ((congrArg Fin.val h).symm.trans hj0)
      have hne : (⟨0, hd⟩ : Fin d) ≠ k := fun h ↦ hk0 (congrArg Fin.val h).symm
      simp [hjne, hne]
  · simp only [hj0, ↓reduceIte, j.2, ↓reduceDIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      single_apply_eq_ite]
    by_cases hjk : j = k
    · have hk0 : k.1 ≠ 0 := by intro h; exact hj0 ((congrArg Fin.val hjk).trans h)
      have hjv1 : j.1 ≠ k.1 + 1 := by have := congrArg Fin.val hjk; omega
      have hne1 : (⟨j.1 - 1, by omega⟩ : Fin d) ≠ k :=
        fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; have := congrArg Fin.val hjk; omega
      have hp : (⟨j.1 - 1, by omega⟩ : Fin d) = ⟨k.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; have := congrArg Fin.val hjk; omega)
      have hjk_mk : (⟨j.1, j.2⟩ : Fin d) = k := hjk
      rw [ite_eq_left hjk, ite_eq_right hk0, ite_eq_right hjv1, ite_eq_right hne1,
        ite_eq_left hjk_mk, hjk_mk, hp]; ring
    · by_cases hjk1 : j.1 = k.1 + 1
      · have hp : (⟨j.1 - 1, by omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
        have hjm : (⟨j.1, j.2⟩ : Fin d) = j := Fin.ext rfl
        have hne2 : (⟨j.1, j.2⟩ : Fin d) ≠ k := fun h ↦ hjk (hjm ▸ h)
        rw [ite_eq_right hjk, ite_eq_left hjk1, ite_eq_left hp, ite_eq_right hne2, hp, hjm]; ring
      · have hne1 : (⟨j.1 - 1, by omega⟩ : Fin d) ≠ k :=
          fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hjk, hjk1, hne1]

private theorem abs_add_prod_le_of_zero_or {a1 a2 b1 b2 Ma Mb : ℝ}
    (ha : a1 = 0 ∨ a2 = 0) (ha1 : |a1| ≤ Ma) (ha2 : |a2| ≤ Ma)
    (hb1 : |b1| ≤ Mb) (hb2 : |b2| ≤ Mb) : |a1 * b1 + a2 * b2| ≤ Ma * Mb := by
  have hMa : 0 ≤ Ma := (abs_nonneg _).trans ha1
  rcases ha with h | h
  · rw [h, zero_mul, zero_add, abs_mul]; exact mul_le_mul ha2 hb2 (abs_nonneg _) hMa
  · rw [h, zero_mul, add_zero, abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) hMa

private theorem abs_sub_prod_le_of_zero_or {a1 a2 b1 b2 Ma Mb : ℝ}
    (ha : a1 = 0 ∨ a2 = 0) (ha1 : |a1| ≤ Ma) (ha2 : |a2| ≤ Ma)
    (hb1 : |b1| ≤ Mb) (hb2 : |b2| ≤ Mb) : |a1 * b1 - a2 * b2| ≤ Ma * Mb := by
  rw [sub_eq_add_neg, ← mul_neg]; exact abs_add_prod_le_of_zero_or ha ha1 ha2 hb1 (by rwa [abs_neg])

private theorem abs_zeroChainPhi_le (w : ℝ) : |zeroChainPhi w| ≤ 4.133 := by
  rw [abs_of_nonneg (zeroChainPhi_nonneg w)]; exact zeroChainPhi_le_bound w

private theorem abs_zeroChainPsi_le (u : ℝ) : |zeroChainPsi u| ≤ 2.7183 := by
  rw [abs_of_nonneg (zeroChainPsi_nonneg u)]; exact zeroChainPsi_le_bound u

private theorem abs_zeroChainPsiDeriv_le (u : ℝ) : |zeroChainPsiDeriv u| ≤ 4.458 := by
  rw [abs_of_nonneg (zeroChainPsiDeriv_nonneg u)]; exact zeroChainPsiDeriv_le_bound u

private theorem abs_zeroChainPhiDeriv_le (w : ℝ) : |zeroChainPhiDeriv w| ≤ 1.649 := by
  rw [abs_of_nonneg (zeroChainPhiDeriv_nonneg w)]; exact zeroChainPhiDeriv_le_bound w

private theorem norm_sum_hessZeroChainComp_le {d : ℕ} (S : Finset (Fin d))
    (z v : EuclideanSpace ℝ (Fin d)) : ‖∑ j ∈ S, hessZeroChainComp d j.1 z v‖ ≤ 152 * ‖v‖ := by
  let aCoeff : ℝ → ℝ → ℝ := fun u w ↦
    zeroChainPsiDeriv2 (-u) * zeroChainPhi (-w) - zeroChainPsiDeriv2 u * zeroChainPhi w
  let bCoeff : ℝ → ℝ → ℝ := fun u w ↦
    zeroChainPsiDeriv (-u) * zeroChainPhiDeriv (-w) - zeroChainPsiDeriv u * zeroChainPhiDeriv w
  let cCoeff : ℝ → ℝ → ℝ := fun u w ↦
    zeroChainPsi (-u) * zeroChainPhiDeriv2 (-w) - zeroChainPsi u * zeroChainPhiDeriv2 w
  have ha_le : ∀ u w, |aCoeff u w| ≤ 134.12085 := fun u w ↦
    le_trans (b := (32.45 * 4.133 : ℝ))
      (abs_sub_prod_le_of_zero_or (zeroChainPsiDeriv2_eq_zero_or_neg u).symm
        (abs_zeroChainPsiDeriv2_le (-u)) (abs_zeroChainPsiDeriv2_le u)
        (abs_zeroChainPhi_le (-w)) (abs_zeroChainPhi_le w)) (by norm_num)
  have hb_le : ∀ u w, |bCoeff u w| ≤ 7.36 := fun u w ↦
    le_trans (b := (4.458 * 1.649 : ℝ))
      (abs_sub_prod_le_of_zero_or (zeroChainPsiDeriv_eq_zero_or_neg u).symm
        (abs_zeroChainPsiDeriv_le (-u)) (abs_zeroChainPsiDeriv_le u)
        (abs_zeroChainPhiDeriv_le (-w)) (abs_zeroChainPhiDeriv_le w)) (by norm_num)
  have hc_le : ∀ u w, |cCoeff u w| ≤ 2.7183 := fun u w ↦
    le_trans (b := (2.7183 * 1 : ℝ))
      (abs_sub_prod_le_of_zero_or (zeroChainPsi_eq_zero_or_neg u).symm
        (abs_zeroChainPsi_le (-u)) (abs_zeroChainPsi_le u)
        (abs_zeroChainPhiDeriv2_le_one (-w)) (abs_zeroChainPhiDeriv2_le_one w)) (by norm_num)
  let c0 : Fin d → ℝ := fun k ↦ if k ∈ S then
    if k.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv2 (z k)
    else cCoeff (z ⟨k.1 - 1, by omega⟩) (z k) else 0
  let a1 : Fin d → ℝ := fun k ↦ if hk1 : k.1 + 1 < d then
    if (⟨k.1 + 1, hk1⟩ : Fin d) ∈ S then aCoeff (z k) (z ⟨k.1 + 1, hk1⟩) else 0 else 0
  let bMinus : Fin d → ℝ := fun k ↦
    if 0 < k.1 then if k ∈ S then bCoeff (z ⟨k.1 - 1, by omega⟩) (z k) else 0 else 0
  let bPlus : Fin d → ℝ := fun k ↦ if hk1 : k.1 + 1 < d then
    if (⟨k.1 + 1, hk1⟩ : Fin d) ∈ S then bCoeff (z k) (z ⟨k.1 + 1, hk1⟩) else 0 else 0
  let vMinus : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun k : Fin d ↦ if 0 < k.1 then bMinus k * v ⟨k.1 - 1, by omega⟩ else 0
  let vDiag : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k : Fin d ↦ (c0 k + a1 k) * v k
  let vPlus : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun k : Fin d ↦ if hk1 : k.1 + 1 < d then bPlus k * v ⟨k.1 + 1, hk1⟩ else 0
  have hdecomp : ∑ j ∈ S, hessZeroChainComp d j.1 z v = vMinus + vDiag + vPlus := by
    let dTerm : Fin d → ℝ := fun k ↦
      if k.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv2 (z k) * v k
      else bCoeff (z ⟨k.1 - 1, by omega⟩) (z k) * v ⟨k.1 - 1, by omega⟩ +
        cCoeff (z ⟨k.1 - 1, by omega⟩) (z k) * v k
    let oTerm : Fin d → ℝ := fun j ↦
      aCoeff (z ⟨j.1 - 1, by have := j.2; omega⟩) (z j) * v ⟨j.1 - 1, by have := j.2; omega⟩ +
        bCoeff (z ⟨j.1 - 1, by have := j.2; omega⟩) (z j) * v j
    have htr : ∀ j k : Fin d, hessZeroChainComp d j.1 z v k =
        (if j = k then dTerm k else 0) + if j.1 = k.1 + 1 then oTerm j else 0 := by
      intro j k; rw [hessZeroChainComp_coord]; congr 1
      by_cases hj1 : j.1 = k.1 + 1 <;> [simp [hj1, oTerm, aCoeff, bCoeff]; simp [hj1]]
    ext k; rw [sum_tridiag_coord S (fun j ↦ hessZeroChainComp d j.1 z v) dTerm oTerm htr k,
      PiLp.add_apply, PiLp.add_apply]
    dsimp [vMinus, vDiag, vPlus, c0, a1, bMinus, bPlus, dTerm, oTerm]
    split_ifs <;> first | omega | ring
  have hc0_le : ∀ k : Fin d, |c0 k| ≤ 2.7183 := fun k ↦ by
    dsimp [c0]; split_ifs
    · rw [zeroChainPsi_one, neg_mul, one_mul, abs_neg]
      exact (abs_zeroChainPhiDeriv2_le_one (z k)).trans (by norm_num)
    · exact hc_le _ _
    · norm_num
  have ha1_le : ∀ k : Fin d, |a1 k| ≤ 134.12085 :=
    fun k ↦ by dsimp [a1]; split_ifs <;> [exact ha_le _ _; norm_num; norm_num]
  have hbMinus_le : ∀ k : Fin d, |bMinus k| ≤ 7.36 :=
    fun k ↦ by dsimp [bMinus]; split_ifs <;> [exact hb_le _ _; norm_num; norm_num]
  have hbPlus_le : ∀ k : Fin d, |bPlus k| ≤ 7.36 :=
    fun k ↦ by dsimp [bPlus]; split_ifs <;> [exact hb_le _ _; norm_num; norm_num]
  have hdiag_norm : ‖vDiag‖ ≤ 136.84 * ‖v‖ := by
    have hsq : ‖vDiag‖ ^ 2 ≤ (136.84 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsq1 : (c0 k + a1 k) ^ 2 ≤ 136.84 ^ 2 := by
        rw [← sq_abs (c0 k + a1 k)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add_le _ _).trans (by linarith [hc0_le k, ha1_le k])) 2
      simpa [vDiag, mul_pow] using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg (v k))
    nlinarith [norm_nonneg vDiag, norm_nonneg v]
  have hminus_norm : ‖vMinus‖ ≤ 7.36 * ‖v‖ := by
    have hsq : ‖vMinus‖ ^ 2 ≤ (7.36 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ ?_ : ∑ k : Fin d, (vMinus k) ^ 2 ≤ ∑ k : Fin d,
          if 0 < k.1 then 7.36 ^ 2 * (v ⟨k.1 - 1, by omega⟩) ^ 2 else 0).trans ?_
      · dsimp [vMinus]; split_ifs with hk0
        · have hb2 : (bMinus k) ^ 2 ≤ 7.36 ^ 2 := by
            rw [← sq_abs (bMinus k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbMinus_le k) 2
          simpa [mul_pow] using mul_le_mul_of_nonneg_right hb2 (sq_nonneg (v ⟨k.1 - 1, by omega⟩))
        · simp
      cases d with | zero => simp | succ m =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
          Nat.zero_lt_succ, Nat.add_sub_cancel]
        have hlast : 0 ≤ 7.36 ^ 2 * (v (Fin.last m)) ^ 2 := by positivity
        have heq : ∑ i : Fin m, (7.36 : ℝ) ^ 2 * (v ⟨i.1, by omega⟩) ^ 2 =
            ∑ i : Fin m, 7.36 ^ 2 * (v i.castSucc) ^ 2 := Finset.sum_congr rfl fun i _ ↦ rfl
        linarith
    nlinarith [norm_nonneg vMinus, norm_nonneg v]
  have hplus_norm : ‖vPlus‖ ≤ 7.36 * ‖v‖ := by
    have hsq : ‖vPlus‖ ^ 2 ≤ (7.36 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ ?_ : ∑ k : Fin d, (vPlus k) ^ 2 ≤ ∑ k : Fin d,
          if hk1 : k.1 + 1 < d then 7.36 ^ 2 * (v ⟨k.1 + 1, hk1⟩) ^ 2 else 0).trans ?_
      · dsimp [vPlus]; split_ifs with hk1
        · have hb2 : (bPlus k) ^ 2 ≤ 7.36 ^ 2 := by
            rw [← sq_abs (bPlus k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbPlus_le k) 2
          simpa [mul_pow] using mul_le_mul_of_nonneg_right hb2 (sq_nonneg (v ⟨k.1 + 1, hk1⟩))
        · simp
      cases d with | zero => simp | succ m =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.is_lt, ↓reduceDIte,
          Fin.val_last, lt_self_iff_false, add_zero]
        have hzero : 0 ≤ 7.36 ^ 2 * (v 0) ^ 2 := by positivity
        have heq : ∑ i : Fin m, (7.36 : ℝ) ^ 2 * (v ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) ^ 2 =
            ∑ i : Fin m, 7.36 ^ 2 * (v i.succ) ^ 2 := Finset.sum_congr rfl fun i _ ↦ rfl
        linarith
    nlinarith [norm_nonneg vPlus, norm_nonneg v]
  rw [hdecomp]
  calc ‖vMinus + vDiag + vPlus‖ ≤ ‖vMinus + vDiag‖ + ‖vPlus‖ := norm_add_le _ _
    _ ≤ ‖vMinus‖ + ‖vDiag‖ + ‖vPlus‖ := by linarith [norm_add_le vMinus vDiag]
    _ ≤ 7.36 * ‖v‖ + 136.84 * ‖v‖ + 7.36 * ‖v‖ := by linarith
    _ ≤ 152 * ‖v‖ := by linarith [norm_nonneg v]

/-- Arbitrary-subset `152`-smoothness: for every dimension `d` and every subset
`S : Finset (Fin d)`, `fun x ↦ ∑ j ∈ S, zeroChainComp d j.1 x` is globally `152`-smooth with
gradient `fun x ↦ ∑ j ∈ S, zeroChainCompGrad d j.1 x`. -/
theorem hasLipschitzGrad_sum_zeroChainComp (d : ℕ) (S : Finset (Fin d)) :
    TauCeti.HasLipschitzGrad 152
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ S, zeroChainComp d j.1 x)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ S, zeroChainCompGrad d j.1 x) := by
  refine ⟨by norm_num, hasFDerivAt_sum_zeroChainComp d S, fun x y ↦ ?_⟩
  let v := x - y
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∑ j ∈ S, zeroChainCompGrad d j.1 (y + t • v)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (∑ j ∈ S, hessZeroChainComp d j.1 (y + t • v) v)
        (Icc (0 : ℝ) 1) t :=
    fun t _ ↦ (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_line_zeroChainCompGrad y v t)
      |>.hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖∑ j ∈ S, hessZeroChainComp d j.1 (y + t • v) v‖ ≤ 152 * ‖v‖ :=
    fun t _ ↦ norm_sum_hessZeroChainComp_le S (y + t • v) v
  simpa [γ, v] using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

/-- Component `152`-smoothness: every component `zeroChainComp d j` is globally `152`-smooth
with gradient `zeroChainCompGrad d j`. -/
theorem hasLipschitzGrad_zeroChainComp (d j : ℕ) :
    TauCeti.HasLipschitzGrad 152 (zeroChainComp d j) (zeroChainCompGrad d j) := by
  by_cases hj : j < d
  · simpa using hasLipschitzGrad_sum_zeroChainComp d {⟨j, hj⟩}
  · refine ⟨by norm_num, hasFDerivAt_zeroChainComp d j, fun x y ↦ ?_⟩
    rw [zeroChainCompGrad_of_ge (not_lt.1 hj) x, zeroChainCompGrad_of_ge (not_lt.1 hj) y,
      sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)

/-- Global `152`-smoothness of the full Arjevani–Carmon zero-chain function `zeroChain d`. -/
theorem hasLipschitzGrad_zeroChain (d : ℕ) :
    TauCeti.HasLipschitzGrad 152 (zeroChain d) (zeroChainGrad d) :=
  hasLipschitzGrad_sum_zeroChainComp d Finset.univ

end Smoothness

/-! ### Value bound, gradient bound, non-stationarity, and zero-chain property -/

section ZeroChainProperties

/-- Uniform value suboptimality bound `zeroChain d 0 - zeroChain d x ≤ 12 * d` (`Δ₀ = 12`). -/
theorem zeroChain_zero_sub_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChain d 0 - zeroChain d x ≤ 12 * (d : ℝ) := by
  rw [zeroChain_def, zeroChain_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin d, zeroChainComp d j.1 0 - zeroChainComp d j.1 x ≤ 12 := by
    intro j; rcases eq_or_ne j.1 0 with hj0 | hj0
    · have hd : 0 < d := Fin.pos j
      rw [zeroChainComp_at_zero, ite_eq_left_iff.2 (fun h ↦ absurd ⟨hj0, hd⟩ h), hj0,
        zeroChainComp_zero_apply hd, zeroChainPsi_one]
      linarith [zeroChainPhi_pos 0, zeroChainPhi_le_bound (x ⟨0, hd⟩)]
    · rw [zeroChainComp_at_zero, ite_eq_right_iff.2 (fun h ↦ absurd h.1 hj0),
        zeroChainComp_succ_apply (Nat.pos_of_ne_zero hj0) j.2]
      have h1 : 0 ≤ zeroChainPsi (-(x ⟨j.1 - 1, by omega⟩)) * zeroChainPhi (-(x j)) :=
        mul_nonneg (zeroChainPsi_nonneg _) (zeroChainPhi_nonneg _)
      have h2 : zeroChainPsi (x ⟨j.1 - 1, by omega⟩) * zeroChainPhi (x j) ≤ 2.7183 * 4.133 :=
        mul_le_mul (zeroChainPsi_le_bound _) (zeroChainPhi_le_bound _)
          (zeroChainPhi_nonneg _) (by norm_num)
      linarith
  calc ∑ j : Fin d, (zeroChainComp d j.1 0 - zeroChainComp d j.1 x) ≤ ∑ _j : Fin d, (12 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 12 * (d : ℝ) := by simp [mul_comm]

/-- `zeroChain d` is globally bounded below (`zeroChain d 0 - 12 * d ≤ zeroChain d x`). -/
theorem bddBelow_range_zeroChain (d : ℕ) : BddBelow (Set.range (zeroChain d)) := by
  refine ⟨zeroChain d 0 - 12 * (d : ℝ), ?_⟩; rintro _ ⟨x, rfl⟩
  linarith [zeroChain_zero_sub_le d x]

/-- Uniform coordinate-wise gradient bound `|zeroChainGrad d x k| ≤ 23` (`G₀ = 23`). -/
theorem norm_zeroChainGrad_coord_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |zeroChainGrad d x k| ≤ 23 := by
  rw [zeroChainGrad_coord]
  have ht1 : |if k.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x k)
      else -zeroChainPsi (-(x ⟨k.1 - 1, by omega⟩)) * zeroChainPhiDeriv (-(x k)) -
        zeroChainPsi (x ⟨k.1 - 1, by omega⟩) * zeroChainPhiDeriv (x k)| ≤ 4.49 := by
    split_ifs with hk0
    · rw [zeroChainPsi_one, neg_mul, one_mul, abs_neg,
        abs_of_nonneg (zeroChainPhiDeriv_nonneg _)]
      exact (zeroChainPhiDeriv_le_bound _).trans (by norm_num)
    · let u := x ⟨k.1 - 1, by omega⟩
      rw [show -zeroChainPsi (-u) * zeroChainPhiDeriv (-x k) -
          zeroChainPsi u * zeroChainPhiDeriv (x k) =
          -(zeroChainPsi (-u) * zeroChainPhiDeriv (-x k) +
            zeroChainPsi u * zeroChainPhiDeriv (x k)) by ring, abs_neg]
      exact (abs_add_prod_le_of_zero_or (zeroChainPsi_eq_zero_or_neg u).symm
        (abs_zeroChainPsi_le (-u)) (abs_zeroChainPsi_le u)
        (abs_zeroChainPhiDeriv_le (-x k)) (abs_zeroChainPhiDeriv_le (x k))).trans (by norm_num)
  have ht2 : |if hk1 : k.1 + 1 < d then
      -zeroChainPsiDeriv (-(x k)) * zeroChainPhi (-(x ⟨k.1 + 1, hk1⟩)) -
        zeroChainPsiDeriv (x k) * zeroChainPhi (x ⟨k.1 + 1, hk1⟩)
      else 0| ≤ 18.43 := by
    split_ifs with hk1
    · let w := x ⟨k.1 + 1, hk1⟩
      rw [show -zeroChainPsiDeriv (-x k) * zeroChainPhi (-w) -
          zeroChainPsiDeriv (x k) * zeroChainPhi w =
          -(zeroChainPsiDeriv (-x k) * zeroChainPhi (-w) +
            zeroChainPsiDeriv (x k) * zeroChainPhi w) by ring, abs_neg]
      exact (abs_add_prod_le_of_zero_or (zeroChainPsiDeriv_eq_zero_or_neg (x k)).symm
        (abs_zeroChainPsiDeriv_le (-x k)) (abs_zeroChainPsiDeriv_le (x k))
        (abs_zeroChainPhi_le (-w)) (abs_zeroChainPhi_le w)).trans (by norm_num)
    · norm_num
  exact (abs_add_le _ _).trans (by linarith)

/-- Non-stationarity whenever the last coordinate vanishes: if `0 < d` and `x ⟨d - 1, _⟩ = 0`,
there exists a coordinate `k : Fin d` with `1 ≤ |zeroChainGrad d x k|`. -/
theorem one_le_norm_zeroChainGrad_of_last_eq_zero {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0) :
    ∃ k : Fin d, 1 ≤ |zeroChainGrad d x k| := by
  let s := Finset.univ.filter fun k : Fin d ↦ |x k| < 1
  have hs : s.Nonempty := ⟨⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, by simp [s, hx]⟩
  let k₀ := s.min' hs; have hk₀_lt : |x k₀| < 1 := (Finset.mem_filter.1 (Finset.min'_mem s hs)).2
  have hk₀_prev : ∀ j : Fin d, j < k₀ → 1 ≤ |x j| := fun j hj ↦ by
    by_contra hlt; exact (not_le.2 hj) (Finset.min'_le s j (by simpa [s] using not_le.1 hlt))
  refine ⟨k₀, ?_⟩
  have ht1 : (if k₀.1 = 0 then -zeroChainPsi 1 * zeroChainPhiDeriv (x k₀)
      else -zeroChainPsi (-(x ⟨k₀.1 - 1, by omega⟩)) * zeroChainPhiDeriv (-(x k₀)) -
        zeroChainPsi (x ⟨k₀.1 - 1, by omega⟩) * zeroChainPhiDeriv (x k₀)) ≤ -1 := by
    split_ifs with hk0
    · rw [zeroChainPsi_one, neg_mul, one_mul]
      linarith [one_lt_zeroChainPhiDeriv_of_abs_lt_one hk₀_lt]
    · have hkpos : 0 < k₀.1 := Nat.pos_of_ne_zero hk0
      let jprev : Fin d := ⟨k₀.1 - 1, by omega⟩
      have hjprev : 1 ≤ |x jprev| := hk₀_prev jprev (by change k₀.1 - 1 < k₀.1; omega)
      have hneg_lt : |-x k₀| < 1 := by simpa [abs_neg] using hk₀_lt
      have hphi_p := one_lt_zeroChainPhiDeriv_of_abs_lt_one hk₀_lt
      have hphi_m := one_lt_zeroChainPhiDeriv_of_abs_lt_one hneg_lt
      have ht_m : -zeroChainPsi (-(x jprev)) * zeroChainPhiDeriv (-x k₀) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (zeroChainPsi_nonneg _))
          (zeroChainPhiDeriv_nonneg _)
      have ht_p : -zeroChainPsi (x jprev) * zeroChainPhiDeriv (x k₀) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (zeroChainPsi_nonneg _))
          (zeroChainPhiDeriv_nonneg _)
      change -zeroChainPsi (-(x jprev)) * zeroChainPhiDeriv (-x k₀) -
        zeroChainPsi (x jprev) * zeroChainPhiDeriv (x k₀) ≤ -1
      rcases le_or_gt 0 (x jprev) with hxj | hxj
      · have h1 : 1 ≤ x jprev := by rw [abs_of_nonneg hxj] at hjprev; exact hjprev
        have hpsi := one_le_zeroChainPsi_of_one_le h1; nlinarith
      · have h1 : 1 ≤ -x jprev := by rw [abs_of_neg hxj] at hjprev; exact hjprev
        have hpsi := one_le_zeroChainPsi_of_one_le h1; nlinarith
  have ht2 : (if hk1 : k₀.1 + 1 < d then
      -zeroChainPsiDeriv (-(x k₀)) * zeroChainPhi (-(x ⟨k₀.1 + 1, hk1⟩)) -
        zeroChainPsiDeriv (x k₀) * zeroChainPhi (x ⟨k₀.1 + 1, hk1⟩)
      else 0) ≤ 0 := by
    split_ifs with hk1
    · linarith [mul_nonneg (zeroChainPsiDeriv_nonneg (-(x k₀)))
        (zeroChainPhi_nonneg (-(x ⟨k₀.1 + 1, hk1⟩))),
        mul_nonneg (zeroChainPsiDeriv_nonneg (x k₀)) (zeroChainPhi_nonneg (x ⟨k₀.1 + 1, hk1⟩))]
    · exact le_rfl
  exact le_trans (by rw [zeroChainGrad_coord]; linarith) (neg_le_abs _)

/-- Euclidean norm non-stationarity: if `0 < d` and `x ⟨d - 1, _⟩ = 0`, then
`1 ≤ ‖zeroChainGrad d x‖`. -/
theorem one_le_norm_zeroChainGrad_norm_of_last_eq_zero {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0) :
    1 ≤ ‖zeroChainGrad d x‖ := by
  obtain ⟨k, hk⟩ := one_le_norm_zeroChainGrad_of_last_eq_zero hd hx
  have hsq : (zeroChainGrad d x k) ^ 2 ≤ ‖zeroChainGrad d x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
  exact hk.trans (by nlinarith [sq_abs (zeroChainGrad d x k), norm_nonneg (zeroChainGrad d x)])

/-- For `j.1 > zeroChainProg d x`, the component gradient `zeroChainCompGrad d j.1 x` vanishes
identically. -/
theorem zeroChainCompGrad_eq_zero_of_zeroChainProg_lt {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (j : Fin d) (hj : zeroChainProg d x < j.1) : zeroChainCompGrad d j.1 x = 0 := by
  have hj0 : j.1 ≠ 0 := by omega
  have hx0 : x ⟨j.1 - 1, by omega⟩ = 0 := coord_eq_zero_of_zeroChainProg_le (by simp; omega)
  have hx1 : x j = 0 := coord_eq_zero_of_zeroChainProg_le (by omega)
  ext k; simp only [zeroChainCompGrad_def, hj0, ↓reduceIte, j.2, ↓reduceDIte, hx0, hx1]
  simp [zeroChainPsiDeriv_of_le (z := 0) (by norm_num)]

/-- Each component gradient `zeroChainCompGrad d j.1 x` vanishes on coordinates `k.1 > j.1`. -/
theorem zeroChainCompGrad_coord_eq_zero_of_lt {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (j k : Fin d) (hjk : j.1 < k.1) : zeroChainCompGrad d j.1 x k = 0 := by
  rw [zeroChainCompGrad_coord]; simp [show j.1 ≠ k.1 by omega, show j.1 ≠ k.1 + 1 by omega]

/-- Any component `j` with `j.1 ≠ zeroChainProg d x` keeps progress at most `zeroChainProg d x`. -/
theorem zeroChainProg_zeroChainCompGrad_le_of_ne {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {j : Fin d} (hj : j.1 ≠ zeroChainProg d x) :
    zeroChainProg d (zeroChainCompGrad d j.1 x) ≤ zeroChainProg d x := by
  rw [zeroChainProg_le_iff]; intro k hk
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact zeroChainCompGrad_coord_eq_zero_of_lt j k (lt_of_lt_of_le hlt hk)
  · rw [zeroChainCompGrad_eq_zero_of_zeroChainProg_lt j hgt]; simp

/-- Every component gradient satisfies `zeroChainProg d (zeroChainCompGrad d j.1 x) ≤
zeroChainProg d x + 1`. -/
theorem zeroChainProg_zeroChainCompGrad_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    zeroChainProg d (zeroChainCompGrad d j.1 x) ≤ zeroChainProg d x + 1 := by
  rw [zeroChainProg_le_iff]; intro k hk
  rcases le_or_gt j.1 (zeroChainProg d x) with hle | hgt
  · exact zeroChainCompGrad_coord_eq_zero_of_lt j k (by omega)
  · rw [zeroChainCompGrad_eq_zero_of_zeroChainProg_lt j hgt]; simp

private theorem sum_compGrad_coord {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin d)) (k : Fin d) :
    (∑ j ∈ S, zeroChainCompGrad d j.1 x) k = ∑ j ∈ S, zeroChainCompGrad d j.1 x k := by
  change EuclideanSpace.proj (𝕜 := ℝ) k (∑ j ∈ S, zeroChainCompGrad d j.1 x) =
    ∑ j ∈ S, EuclideanSpace.proj (𝕜 := ℝ) k (zeroChainCompGrad d j.1 x)
  exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) _ S

/-- Subset zero-chain property: if `S` omits the active block `zeroChainProg d x` (when
`zeroChainProg d x < d`), then summing component gradients over `S` cannot advance progress. -/
theorem zeroChainProg_sum_zeroChainCompGrad_le_of_notMem {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin d))
    (hnot : ∀ h : zeroChainProg d x < d, (⟨zeroChainProg d x, h⟩ : Fin d) ∉ S) :
    zeroChainProg d (∑ j ∈ S, zeroChainCompGrad d j.1 x) ≤ zeroChainProg d x := by
  rw [zeroChainProg_le_iff]; intro k hk; rw [sum_compGrad_coord]
  refine Finset.sum_eq_zero fun j hjS ↦ ?_
  have hjne : j.1 ≠ zeroChainProg d x := fun heq ↦ hnot (heq ▸ j.2)
    (by rwa [show (⟨zeroChainProg d x, heq ▸ j.2⟩ : Fin d) = j from Fin.ext heq.symm])
  exact coord_eq_zero_of_zeroChainProg_le
    ((zeroChainProg_zeroChainCompGrad_le_of_ne x hjne).trans hk)

/-- Any subset gradient sum satisfies `prog(∑ j ∈ S, ∇ l_j(x)) ≤ prog(x) + 1`. -/
theorem zeroChainProg_sum_zeroChainCompGrad_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin d)) :
    zeroChainProg d (∑ j ∈ S, zeroChainCompGrad d j.1 x) ≤ zeroChainProg d x + 1 := by
  rw [zeroChainProg_le_iff]; intro k hk; rw [sum_compGrad_coord]
  exact Finset.sum_eq_zero fun j _ ↦
    coord_eq_zero_of_zeroChainProg_le ((zeroChainProg_zeroChainCompGrad_le x j).trans hk)

/-- Zero-chain property of `zeroChain`: `zeroChainProg d (zeroChainGrad d x) ≤
zeroChainProg d x + 1`. -/
theorem zeroChainProg_zeroChainGrad_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainProg d (zeroChainGrad d x) ≤ zeroChainProg d x + 1 :=
  zeroChainProg_sum_zeroChainCompGrad_le x Finset.univ

end ZeroChainProperties

end Papers.arxiv_2502_14648

end
