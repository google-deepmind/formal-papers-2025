module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v1), https://arxiv.org/abs/2510.25716v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.Operators
public import PaperLib.Optimization.MonotoneEquation.ErrorBound
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence Analysis of Variable-Skew and Frozen-Skew SGA in Hilbert Spaces

This module formalizes the Hilbert-space convergence analysis of Vater, Foglia, Colao, and Borzì,
*A Low-Rank Symplectic Gradient Adjustment Method for Computing Nash Equilibria*
(`arXiv:2510.25716v1`, Section 4.2):

* Lipschitz continuity of the skew-corrected field
  $\Gamma_\tau(z) = (\mathrm{Id} - \tau\mathcal{A}(z))\mathcal{F}(z)$
  (`lem:local-lipschitz-gammatau`).
* Symmetric and skew-adjoint operator decompositions (`MonotoneEquation.symmPart`,
  `MonotoneEquation.skewPart`) and local cocoercivity / strong monotonicity of $\Gamma_\tau$
  under relative perturbation bounds on $D\mathcal{A}(z)[h]\mathcal{F}(z)$
  (`lem:variable-skew-local-cocoercivity-relative`).
* Weak (and finite-dimensional strong) convergence with $O(1/\sqrt{N})$ residual rate and optimal
  stepsize $\eta = \beta_\Gamma$ (`thm:variable-skew-cocoercive-weak-convergence`), plus an
  explicit counterexample showing literal `R : C → C` in `def:metric-operators-hilbert`(iv) fails
  on `thm:variable-skew-cocoercive-weak-convergence` (`skewCorrected_not_averaged_into_self`).
* Local linear convergence under strong monotonicity of $\mathcal{S}(z)$ near a zero $z_*$
  (`thm:local-convergence-cocoercive-sga`).
* Local contractivity and linear convergence of the frozen-skew comparison iteration
  $T_{\eta,\tau}^*(z) = z - \eta(\mathrm{Id} - \tau\mathcal{A}_*)\mathcal{F}(z)$
  (`thm:frozen-skew-local-convergence-hilbert`).

## Source correspondence

* `lem:local-lipschitz-gammatau` (`main.tex:1342-1375`): `lipschitzOn_skewCorrectedOp`.
* `lem:variable-skew-local-cocoercivity-relative` (`main.tex:1503-1870`):
  `cocoerciveOn_skewCorrectedOp_of_relativeBounds`, `exists_ball_relativeBounds_of_symm_strongPos`,
  `stronglyMonotoneOn_skewCorrectedOp_of_symm_strongPos`.
* `thm:variable-skew-cocoercive-weak-convergence` & Remark (`main.tex:1876-1968`):
  `skewCorrected_weak_convergence_and_rate`, `skewCorrected_not_averaged_into_self`,
  `skewCorrected_optimal_stepsize_rate`.
* `thm:local-convergence-cocoercive-sga` (`main.tex:1969-2022`):
  `skewCorrected_local_linear_convergence`.
* `thm:frozen-skew-local-convergence-hilbert` (`main.tex:2024-2108`):
  `frozenSkewOp`, `frozenSkewStepOp`, `frozenSkew_local_contraction`,
  `frozenSkew_local_linear_convergence`.

## Formalization notes

* `def:metric-operators-hilbert`(iv) (`main.tex:1058`) requires `R : C → C` (`Set.MapsTo R C C`)
  instead of `R : C → H`; under literal `R : C → C`,
  `thm:variable-skew-cocoercive-weak-convergence` fails on `U = (-1, 2)`, `C = [0, 1] ⊆ ℝ`,
  `F = id`, `A = 0`, `τ = 3/2`, `η = 1` (`skewCorrected_not_averaged_into_self`).
  `IsAveragedNonexpansiveOnHilbert` follows `Optimization.IsAveragedOn` (`R : H → H`
  nonexpansive on `C`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace Interval

section SkewCorrectedLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma (`lem:local-lipschitz-gammatau`)**: if `F` and `A` are Lipschitz continuous on `U`
with constants `LF` and `LA` and uniformly bounded by `MF ≥ 0` and `MA ≥ 0` on `U`, and `0 ≤ τ`,
then `Γ_τ(z) = (Id - τ A(z)) F(z)` is Lipschitz continuous on `U` with constant
`L_Γ = (1 + τ * MA) * LF + τ * LA * MF`. -/
theorem lipschitzOn_skewCorrectedOp {U : Set H} {F : H → H} {A : H → H →L[ℝ] H}
    {LF LA MF MA τ : ℝ} (hτ : 0 ≤ τ)
    (hF_lip : IsLipschitzOnHilbert U LF F) (hA_lip : IsLipschitzOnHilbert U LA A)
    (hMF : 0 ≤ MF) (hMA : 0 ≤ MA)
    (hF_bd : ∀ z ∈ U, ‖F z‖ ≤ MF) (hA_bd : ∀ z ∈ U, ‖A z‖ ≤ MA) :
    IsLipschitzOnHilbert U ((1 + τ * MA) * LF + τ * LA * MF) (skewCorrectedOp F A τ) := by
  refine ⟨by have := hF_lip.1; have := hA_lip.1; positivity, fun z hz v hv ↦ ?_⟩
  have hsplit : skewCorrectedOp F A τ z - skewCorrectedOp F A τ v =
      ((F z - F v) - τ • A z (F z - F v)) - τ • (A z - A v) (F v) := by
    simp only [skewCorrectedOp_apply, sub_apply, map_sub, smul_sub]
    abel
  have hterm1 : ‖(F z - F v) - τ • A z (F z - F v)‖ ≤ (1 + τ * MA) * LF * ‖z - v‖ := by
    calc ‖(F z - F v) - τ • A z (F z - F v)‖
        ≤ ‖F z - F v‖ + ‖τ • A z (F z - F v)‖ := norm_sub_le _ _
      _ = ‖F z - F v‖ + τ * ‖A z (F z - F v)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      _ ≤ ‖F z - F v‖ + τ * (‖A z‖ * ‖F z - F v‖) := by
          gcongr
          exact (A z).le_opNorm _
      _ ≤ LF * ‖z - v‖ + τ * (MA * (LF * ‖z - v‖)) := by
          have h1 := hF_lip.2 hz hv
          have h2 := hA_bd z hz
          have h3 : MA * ‖F z - F v‖ ≤ MA * (LF * ‖z - v‖) :=
            mul_le_mul_of_nonneg_left h1 hMA
          have h4 : ‖A z‖ * ‖F z - F v‖ ≤ MA * ‖F z - F v‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          nlinarith
      _ = (1 + τ * MA) * LF * ‖z - v‖ := by ring
  have hterm2 : ‖τ • (A z - A v) (F v)‖ ≤ τ * LA * MF * ‖z - v‖ := by
    calc ‖τ • (A z - A v) (F v)‖
        = τ * ‖(A z - A v) (F v)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      _ ≤ τ * (‖A z - A v‖ * ‖F v‖) := by
          gcongr
          exact (A z - A v).le_opNorm _
      _ ≤ τ * ((LA * ‖z - v‖) * MF) := by
          have h1 := hA_lip.2 hz hv
          have h2 := hF_bd v hv
          have h3 : ‖A z - A v‖ * ‖F v‖ ≤ (LA * ‖z - v‖) * MF :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hA_lip.1 (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left h3 hτ
      _ = τ * LA * MF * ‖z - v‖ := by ring
  rw [hsplit]
  calc ‖((F z - F v) - τ • A z (F z - F v)) - τ • (A z - A v) (F v)‖
      ≤ ‖(F z - F v) - τ • A z (F z - F v)‖ + ‖τ • (A z - A v) (F v)‖ := norm_sub_le _ _
    _ ≤ (1 + τ * MA) * LF * ‖z - v‖ + τ * LA * MF * ‖z - v‖ := add_le_add hterm1 hterm2
    _ = ((1 + τ * MA) * LF + τ * LA * MF) * ‖z - v‖ := by ring

end SkewCorrectedLipschitz

section VariableSkewCocoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The directional derivative of a skew-adjoint-valued `C¹` operator field `A` on an open set `U`
is skew-adjoint at every point `z ∈ U`. -/
private lemma adjoint_fderiv_skew {U : Set H} (hU : IsOpen U) {A : H → H →L[ℝ] H}
    (hA_diff : ∀ z ∈ U, DifferentiableAt ℝ A z)
    (hA_skew : ∀ z ∈ U, ContinuousLinearMap.adjoint (A z) = -A z)
    {z : H} (hz : z ∈ U) (h : H) :
    ContinuousLinearMap.adjoint (fderiv ℝ A z h) = -(fderiv ℝ A z h) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
  have hzero_ev : (fun _ : H ↦ (0 : ℝ)) =ᶠ[nhds z]
      fun w ↦ ⟪A w u, v⟫_ℝ + ⟪u, A w v⟫_ℝ := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have h1 : ⟪A w u, v⟫_ℝ = ⟪u, ContinuousLinearMap.adjoint (A w) v⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right (A w) u v).symm
    rw [h1, hA_skew w hw, neg_apply, inner_neg_right, neg_add_cancel]
  have hd1 : HasFDerivAt (fun w ↦ ⟪A w u, v⟫_ℝ)
      ((innerSL ℝ v).comp ((ContinuousLinearMap.apply ℝ H u).comp (fderiv ℝ A z))) z := by
    have hcomp : (fun w ↦ ⟪A w u, v⟫_ℝ) =
        (innerSL ℝ v) ∘ (ContinuousLinearMap.apply ℝ H u) ∘ A := by
      ext w
      exact (real_inner_comm (A w u) v).symm
    rw [hcomp]
    exact (innerSL ℝ v).hasFDerivAt.comp z
      ((ContinuousLinearMap.apply ℝ H u).hasFDerivAt.comp z (hA_diff z hz).hasFDerivAt)
  have hd2 : HasFDerivAt (fun w ↦ ⟪u, A w v⟫_ℝ)
      ((innerSL ℝ u).comp ((ContinuousLinearMap.apply ℝ H v).comp (fderiv ℝ A z))) z := by
    have hcomp : (fun w ↦ ⟪u, A w v⟫_ℝ) =
        (innerSL ℝ u) ∘ (ContinuousLinearMap.apply ℝ H v) ∘ A := rfl
    rw [hcomp]
    exact (innerSL ℝ u).hasFDerivAt.comp z
      ((ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp z (hA_diff z hz).hasFDerivAt)
  have heq0 : ((innerSL ℝ v).comp ((ContinuousLinearMap.apply ℝ H u).comp (fderiv ℝ A z)) +
      (innerSL ℝ u).comp ((ContinuousLinearMap.apply ℝ H v).comp (fderiv ℝ A z))) h =
      (0 : H →L[ℝ] ℝ) h :=
    DFunLike.congr_fun
      ((hd1.add hd2).congr_of_eventuallyEq hzero_ev |>.unique (hasFDerivAt_const (0 : ℝ) z)) h
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, zero_apply] at heq0
  rw [real_inner_comm] at heq0
  linarith

/-- Self-adjoint positive semidefinite operator inequality `‖S h‖² ≤ ‖S‖ * ⟪S h, h⟫_ℝ`. -/
private lemma norm_apply_sq_le_opNorm_mul_inner {S : H →L[ℝ] H}
    (hS_sa : ContinuousLinearMap.adjoint S = S) (hS_psd : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℝ) (h : H) :
    ‖S h‖ ^ 2 ≤ ‖S‖ * ⟪S h, h⟫_ℝ := by
  by_cases hS0 : S = 0
  · simp [hS0]
  · have hSn : 0 < ‖S‖ := norm_pos_iff.mpr hS0
    set t : ℝ := 1 / ‖S‖
    have hnonneg : 0 ≤ ⟪S (h - t • S h), h - t • S h⟫_ℝ := hS_psd _
    have hS_symm : ∀ x y : H, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := fun x y ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right, hS_sa]
    have hexp : ⟪S (h - t • S h), h - t • S h⟫_ℝ =
        ⟪S h, h⟫_ℝ - 2 * t * ‖S h‖ ^ 2 + t ^ 2 * ⟪S (S h), S h⟫_ℝ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hS_symm (S h) h]
      ring
    have hquad_bound : ⟪S (S h), S h⟫_ℝ ≤ ‖S‖ * ‖S h‖ ^ 2 := by
      calc ⟪S (S h), S h⟫_ℝ
          ≤ ‖S (S h)‖ * ‖S h‖ := real_inner_le_norm _ _
        _ ≤ (‖S‖ * ‖S h‖) * ‖S h‖ := by
            gcongr
            exact S.le_opNorm _
        _ = ‖S‖ * ‖S h‖ ^ 2 := by ring
    have ht2 : t ^ 2 * ⟪S (S h), S h⟫_ℝ ≤ t ^ 2 * (‖S‖ * ‖S h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hquad_bound (sq_nonneg t)
    have hcomb : 0 ≤ ⟪S h, h⟫_ℝ - 2 * t * ‖S h‖ ^ 2 + t ^ 2 * (‖S‖ * ‖S h‖ ^ 2) := by
      linarith
    have hsimp : 2 * t * ‖S h‖ ^ 2 - t ^ 2 * (‖S‖ * ‖S h‖ ^ 2) = ‖S h‖ ^ 2 / ‖S‖ := by
      simp only [t]
      field_simp [hSn.ne']
      ring
    have hdiv_le : ‖S h‖ ^ 2 / ‖S‖ ≤ ⟪S h, h⟫_ℝ := by linarith
    linarith [(div_le_iff₀ hSn).mp hdiv_le, mul_comm ‖S‖ ⟪S h, h⟫_ℝ]

/-- Pointwise algebraic lower bound for `M_τ = (Id - τ A) J` when `J = S + A`, `S^* = S ⪰ 0`,
`A^* = -A`, and `0 < τ < 2 / s` with `‖S‖ ≤ s` (or `τ > 0` when `s = 0`). -/
private lemma inner_frozenSkewOp_ge {S A : H →L[ℝ] H} {s τ : ℝ}
    (hS_sa : ContinuousLinearMap.adjoint S = S) (hS_psd : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℝ)
    (hA_skew : ContinuousLinearMap.adjoint A = -A)
    (hS_bd : ‖S‖ ≤ s) (hτ_pos : 0 < τ) (hτ_ub : s = 0 ∨ τ < 2 / s) (h : H) :
    (τ / 2) * ‖(S + A) h‖ ^ 2 ≤ ⟪(S + A) h - τ • A ((S + A) h), h⟫_ℝ := by
  have hA_self : ⟪A h, h⟫_ℝ = 0 := skewAdjoint_inner_self_eq_zero hA_skew h
  have hA2_self : ⟪A (A h), h⟫_ℝ = -‖A h‖ ^ 2 := by
    have h1 : ⟪A (A h), h⟫_ℝ = ⟪A h, ContinuousLinearMap.adjoint A h⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right A (A h) h).symm
    rw [h1, hA_skew, neg_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  have hid : ⟪(S + A) h - τ • A ((S + A) h), h⟫_ℝ =
      ⟪S h, h⟫_ℝ + τ * ⟪S h, A h⟫_ℝ + τ * ‖A h‖ ^ 2 := by
    have h1 : ⟪A (S h), h⟫_ℝ = -⟪S h, A h⟫_ℝ := by
      have h2 : ⟪A (S h), h⟫_ℝ = ⟪S h, ContinuousLinearMap.adjoint A h⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right A (S h) h).symm
      rw [h2, hA_skew, neg_apply, inner_neg_right]
    rw [add_apply, map_add, inner_sub_left, inner_add_left,
      inner_smul_left, inner_add_left, conj_trivial, hA_self, h1, hA2_self]
    ring
  have hnorm_sq : ‖(S + A) h‖ ^ 2 = ‖S h‖ ^ 2 + 2 * ⟪S h, A h⟫_ℝ + ‖A h‖ ^ 2 := by
    rw [add_apply, norm_add_sq_real]
  by_cases hS0 : S = 0
  · rw [hid, hnorm_sq, hS0]
    simp only [zero_apply, inner_zero_left, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    nlinarith [sq_nonneg ‖A h‖]
  · have hSn : 0 < ‖S‖ := norm_pos_iff.mpr hS0
    have hs_pos : 0 < s := lt_of_lt_of_le hSn hS_bd
    have hτ_lt : τ < 2 / s := hτ_ub.resolve_left hs_pos.ne'
    have hτ_lt_norm : τ < 2 / ‖S‖ :=
      lt_of_lt_of_le hτ_lt (div_le_div_of_nonneg_left (by norm_num) hSn hS_bd)
    have hcoeff_nn : 0 ≤ 1 / ‖S‖ - τ / 2 := by
      have h1 : τ * ‖S‖ < 2 := (lt_div_iff₀ hSn).mp hτ_lt_norm
      have h2 : 0 ≤ (2 - τ * ‖S‖) / (2 * ‖S‖) := div_nonneg (by linarith) (by positivity)
      have h3 : 1 / ‖S‖ - τ / 2 = (2 - τ * ‖S‖) / (2 * ‖S‖) := by
        field_simp [hSn.ne']
      linarith
    have hSh_sq := norm_apply_sq_le_opNorm_mul_inner hS_sa hS_psd h
    have hSh_div : ‖S h‖ ^ 2 / ‖S‖ ≤ ⟪S h, h⟫_ℝ :=
      (div_le_iff₀ hSn).mpr (by linarith [mul_comm ‖S‖ ⟪S h, h⟫_ℝ])
    have hdecomp : ⟪S h, h⟫_ℝ + τ * ⟪S h, A h⟫_ℝ + τ * ‖A h‖ ^ 2 - (τ / 2) * ‖(S + A) h‖ ^ 2 =
        (⟪S h, h⟫_ℝ - ‖S h‖ ^ 2 / ‖S‖) + (1 / ‖S‖ - τ / 2) * ‖S h‖ ^ 2 +
          (τ / 2) * ‖A h‖ ^ 2 := by
      rw [hnorm_sq]
      have hdiv_eq : ‖S h‖ ^ 2 / ‖S‖ = (1 / ‖S‖) * ‖S h‖ ^ 2 := by ring
      rw [hdiv_eq]
      ring
    have hpos1 : 0 ≤ ⟪S h, h⟫_ℝ - ‖S h‖ ^ 2 / ‖S‖ := sub_nonneg.mpr hSh_div
    have hpos2 : 0 ≤ (1 / ‖S‖ - τ / 2) * ‖S h‖ ^ 2 := mul_nonneg hcoeff_nn (sq_nonneg _)
    have hpos3 : 0 ≤ (τ / 2) * ‖A h‖ ^ 2 := by positivity
    rw [hid]
    linarith

/-- Hilbert-space Cauchy–Schwarz inequality for interval integrals on `[0, 1]`:
`‖∫ t in (0 : ℝ)..1, φ t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖φ t‖ ^ 2` for `ContinuousOn φ (Set.Icc 0 1)`. -/
private lemma norm_intervalIntegral_sq_le {φ : ℝ → H} (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    ‖∫ t in (0 : ℝ)..1, φ t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖φ t‖ ^ 2 := by
  set m : H := ∫ t in (0 : ℝ)..1, φ t
  have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 1 :=
    hφ.intervalIntegrable_of_Icc zero_le_one
  have hint_norm : IntervalIntegrable (fun t : ℝ ↦ ‖φ t‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hφ.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hint_inner : IntervalIntegrable (fun t : ℝ ↦ ⟪φ t, m⟫_ℝ) MeasureTheory.volume 0 1 :=
    (hφ.inner continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ ‖m‖ ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖φ t - m‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have hexp : ∀ t : ℝ, ‖φ t - m‖ ^ 2 = ‖φ t‖ ^ 2 - 2 * ⟪φ t, m⟫_ℝ + ‖m‖ ^ 2 := fun t ↦
    norm_sub_sq_real (φ t) m
  have hcomm : (∫ t in (0 : ℝ)..1, ⟪φ t, m⟫_ℝ) = ⟪m, m⟫_ℝ := by
    have hlin : (fun t : ℝ ↦ ⟪φ t, m⟫_ℝ) = fun t ↦ (innerSL ℝ m) (φ t) := by
      ext t
      rw [real_inner_comm, innerSL_apply_apply]
    rw [hlin, ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ m) hφ_int,
      innerSL_apply_apply]
  have hint_eq : (∫ t in (0 : ℝ)..1, ‖φ t - m‖ ^ 2) =
      (∫ t in (0 : ℝ)..1, ‖φ t‖ ^ 2) - 2 * (∫ t in (0 : ℝ)..1, ⟪φ t, m⟫_ℝ) +
        ∫ _ in (0 : ℝ)..1, ‖m‖ ^ 2 := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (hint_norm.sub (hint_inner.const_mul 2)) hint_const,
      intervalIntegral.integral_sub hint_norm (hint_inner.const_mul 2),
      intervalIntegral.integral_const_mul]
  rw [hint_eq, hcomm, real_inner_self_eq_norm_sq, intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, smul_eq_mul, one_mul] at hnonneg
  linarith

/-- **Lemma (`lem:variable-skew-local-cocoercivity-relative`, Part 1)**: under the relative
perturbation bounds `(eq:relative-perturbation-inner)` and `(eq:relative-perturbation-norm)` on
an open set `U`, `Γ_τ(z) = (Id - τ A(z)) F(z)` satisfies the `β_Γ`-cocoercivity inequality
along every segment `[v, z] ⊂ U` (and hence is `β_Γ`-cocoercive on every convex subset of `U`). -/
theorem cocoerciveOn_skewCorrectedOp_of_relativeBounds {U : Set H} (hU : IsOpen U)
    {F : H → H} {A : H → H →L[ℝ] H} {sU aU τ θ ρ : ℝ}
    (hF_c1 : ContDiffOn ℝ 1 F U) (hA_c1 : ContDiffOn ℝ 1 A U)
    (hS_psd : ∀ z ∈ U, ∀ h : H, 0 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hA_eq : ∀ z ∈ U, A z = MonotoneEquation.skewPart (fderiv ℝ F z))
    (hS_bd : ∀ z ∈ U, ‖MonotoneEquation.symmPart (fderiv ℝ F z)‖ ≤ sU)
    (hA_bd : ∀ z ∈ U, ‖A z‖ ≤ aU)
    (hτ_pos : 0 < τ) (hτ_ub : sU = 0 ∨ τ < 2 / sU)
    (hθ1 : θ < 1) (hρ : 0 ≤ ρ)
    (hrel_inner : ∀ z ∈ U, ∀ h : H,
      τ * |⟪F z, fderiv ℝ A z h h⟫_ℝ| ≤
        θ * ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ)
    (hrel_norm : ∀ z ∈ U, ∀ h : H,
      τ * ‖fderiv ℝ A z h (F z)‖ ≤
        ρ * ‖fderiv ℝ F z h - τ • A z (fderiv ℝ F z h)‖) :
    let βΓ := ((1 - θ) * τ) / (2 * (1 + ρ) ^ 2 * (1 + τ ^ 2 * aU ^ 2))
    0 < βΓ ∧
      ∀ ⦃z v : H⦄, segment ℝ v z ⊆ U →
        βΓ * ‖skewCorrectedOp F A τ z - skewCorrectedOp F A τ v‖ ^ 2 ≤
          ⟪skewCorrectedOp F A τ z - skewCorrectedOp F A τ v, z - v⟫_ℝ := by
  intro βΓ
  have hβ_pos : 0 < βΓ := by
    have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
    positivity
  refine ⟨hβ_pos, fun z v hseg ↦ ?_⟩
  have hF_diff : ∀ w ∈ U, DifferentiableAt ℝ F w := fun w hw ↦
    (hF_c1.differentiableOn one_ne_zero w hw).differentiableAt (hU.mem_nhds hw)
  have hA_diff : ∀ w ∈ U, DifferentiableAt ℝ A w := fun w hw ↦
    (hA_c1.differentiableOn one_ne_zero w hw).differentiableAt (hU.mem_nhds hw)
  have hA_skew : ∀ w ∈ U, ContinuousLinearMap.adjoint (A w) = -A w := fun w hw ↦ by
    rw [hA_eq w hw]
    exact MonotoneEquation.adjoint_skewPart _
  have hdΓ : ∀ w ∈ U, ∀ h : H,
      fderiv ℝ (skewCorrectedOp F A τ) w h =
        (fderiv ℝ F w h - τ • A w (fderiv ℝ F w h)) - τ • fderiv ℝ A w h (F w) := by
    intro w hw h
    have hprod := (hA_diff w hw).hasFDerivAt.clm_apply (hF_diff w hw).hasFDerivAt
    have htot := (hF_diff w hw).hasFDerivAt.sub (hprod.const_smul τ)
    change fderiv ℝ (F - τ • fun y ↦ A y (F y)) w h = _
    rw [htot.fderiv]
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    module
  have hpt_coco : ∀ w ∈ U, ∀ h : H,
      βΓ * ‖fderiv ℝ (skewCorrectedOp F A τ) w h‖ ^ 2 ≤
        ⟪fderiv ℝ (skewCorrectedOp F A τ) w h, h⟫_ℝ := by
    intro w hw h
    set Mh : H := fderiv ℝ F w h - τ • A w (fderiv ℝ F w h)
    have hJ_split : fderiv ℝ F w = MonotoneEquation.symmPart (fderiv ℝ F w) + A w := by
      rw [hA_eq w hw, MonotoneEquation.symmPart_add_skewPart]
    have hMh_eq : Mh =
        (MonotoneEquation.symmPart (fderiv ℝ F w) + A w) h -
          τ • A w ((MonotoneEquation.symmPart (fderiv ℝ F w) + A w) h) := by
      dsimp only [Mh]
      conv_lhs => rw [hJ_split]
    have hM_inner_J : (τ / 2) * ‖fderiv ℝ F w h‖ ^ 2 ≤ ⟪Mh, h⟫_ℝ := by
      rw [hMh_eq]
      conv_lhs => rw [hJ_split]
      exact inner_frozenSkewOp_ge (MonotoneEquation.adjoint_symmPart _) (hS_psd w hw)
        (hA_skew w hw) (hS_bd w hw) hτ_pos hτ_ub h
    have hM_norm_J : ‖Mh‖ ^ 2 ≤ (1 + τ ^ 2 * aU ^ 2) * ‖fderiv ℝ F w h‖ ^ 2 := by
      have hpyth := norm_sub_smul_skew_sq (hA_skew w hw) τ (fderiv ℝ F w h)
      have ha1 : ‖A w (fderiv ℝ F w h)‖ ≤ aU * ‖fderiv ℝ F w h‖ :=
        le_trans ((A w).le_opNorm _) (mul_le_mul_of_nonneg_right (hA_bd w hw) (norm_nonneg _))
      have ha2 : ‖A w (fderiv ℝ F w h)‖ ^ 2 ≤ aU ^ 2 * ‖fderiv ℝ F w h‖ ^ 2 := by
        nlinarith [norm_nonneg (A w (fderiv ℝ F w h))]
      have htau2 : τ ^ 2 * ‖A w (fderiv ℝ F w h)‖ ^ 2 ≤
          τ ^ 2 * (aU ^ 2 * ‖fderiv ℝ F w h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ha2 (sq_nonneg τ)
      change ‖fderiv ℝ F w h - τ • A w (fderiv ℝ F w h)‖ ^ 2 ≤ _
      linarith
    have hM_inner_M : (τ / (2 * (1 + τ ^ 2 * aU ^ 2))) * ‖Mh‖ ^ 2 ≤ ⟪Mh, h⟫_ℝ := by
      have hden_pos : 0 < 1 + τ ^ 2 * aU ^ 2 := by positivity
      calc (τ / (2 * (1 + τ ^ 2 * aU ^ 2))) * ‖Mh‖ ^ 2
          ≤ (τ / (2 * (1 + τ ^ 2 * aU ^ 2))) * ((1 + τ ^ 2 * aU ^ 2) * ‖fderiv ℝ F w h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hM_norm_J (by positivity)
        _ = (τ / 2) * ‖fderiv ℝ F w h‖ ^ 2 := by field_simp [hden_pos.ne']
        _ ≤ ⟪Mh, h⟫_ℝ := hM_inner_J
    have hDA_skew := adjoint_fderiv_skew hU hA_diff hA_skew hw h
    have hinner_dΓ : (1 - θ) * ⟪Mh, h⟫_ℝ ≤ ⟪fderiv ℝ (skewCorrectedOp F A τ) w h, h⟫_ℝ := by
      rw [hdΓ w hw h]
      have hsub : ⟪Mh - τ • fderiv ℝ A w h (F w), h⟫_ℝ =
          ⟪Mh, h⟫_ℝ - τ * ⟪fderiv ℝ A w h (F w), h⟫_ℝ := by
        rw [inner_sub_left, inner_smul_left, conj_trivial]
      have hadj : ⟪fderiv ℝ A w h (F w), h⟫_ℝ = -⟪F w, fderiv ℝ A w h h⟫_ℝ := by
        have h1 : ⟪fderiv ℝ A w h (F w), h⟫_ℝ =
            ⟪F w, ContinuousLinearMap.adjoint (fderiv ℝ A w h) h⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right (fderiv ℝ A w h) (F w) h).symm
        rw [h1, hDA_skew, neg_apply, inner_neg_right]
      have habs : τ * |⟪F w, fderiv ℝ A w h h⟫_ℝ| ≤ θ * ⟪Mh, h⟫_ℝ := hrel_inner w hw h
      have hle_abs : τ * -⟪F w, fderiv ℝ A w h h⟫_ℝ ≤ τ * |⟪F w, fderiv ℝ A w h h⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) hτ_pos.le
      change (1 - θ) * ⟪Mh, h⟫_ℝ ≤ ⟪Mh - τ • fderiv ℝ A w h (F w), h⟫_ℝ
      rw [hsub, hadj]
      linarith
    have hnorm_dΓ : ‖fderiv ℝ (skewCorrectedOp F A τ) w h‖ ≤ (1 + ρ) * ‖Mh‖ := by
      rw [hdΓ w hw h]
      calc ‖Mh - τ • fderiv ℝ A w h (F w)‖
          ≤ ‖Mh‖ + ‖τ • fderiv ℝ A w h (F w)‖ := norm_sub_le _ _
        _ = ‖Mh‖ + τ * ‖fderiv ℝ A w h (F w)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos]
        _ ≤ ‖Mh‖ + ρ * ‖Mh‖ := add_le_add_right (hrel_norm w hw h) _
        _ = (1 + ρ) * ‖Mh‖ := by ring
    have hnorm_dΓ_sq : ‖fderiv ℝ (skewCorrectedOp F A τ) w h‖ ^ 2 ≤ (1 + ρ) ^ 2 * ‖Mh‖ ^ 2 := by
      nlinarith [norm_nonneg (fderiv ℝ (skewCorrectedOp F A τ) w h), norm_nonneg Mh]
    calc βΓ * ‖fderiv ℝ (skewCorrectedOp F A τ) w h‖ ^ 2
        ≤ βΓ * ((1 + ρ) ^ 2 * ‖Mh‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_dΓ_sq hβ_pos.le
      _ = (1 - θ) * ((τ / (2 * (1 + τ ^ 2 * aU ^ 2))) * ‖Mh‖ ^ 2) := by
          simp only [βΓ]
          field_simp [(by positivity : 0 < 1 + ρ), (by positivity : 0 < 1 + τ ^ 2 * aU ^ 2)]
      _ ≤ (1 - θ) * ⟪Mh, h⟫_ℝ := mul_le_mul_of_nonneg_left hM_inner_M (sub_nonneg.mpr hθ1.le)
      _ ≤ ⟪fderiv ℝ (skewCorrectedOp F A τ) w h, h⟫_ℝ := hinner_dΓ
  -- Integrate along `γ(t) = v + t • (z - v)` for `t ∈ [0, 1]`
  set h : H := z - v
  let γ : ℝ → H := fun t ↦ v + t • h
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hseg (segment_eq_image' ℝ v z ▸ ⟨t, ht, rfl⟩)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hdΓ_cont_U : ContinuousOn (fderiv ℝ (skewCorrectedOp F A τ)) U := by
    have hΓ_c1 : ContDiffOn ℝ 1 (skewCorrectedOp F A τ) U :=
      hF_c1.sub (hA_c1.clm_apply hF_c1 |>.const_smul τ)
    exact hΓ_c1.continuousOn_fderiv_of_isOpen hU le_rfl
  let φ : ℝ → H := fun t ↦ fderiv ℝ (skewCorrectedOp F A τ) (γ t) h
  have hφ_on : ContinuousOn φ (Set.Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ H h).continuous.comp_continuousOn
      (hdΓ_cont_U.comp hγ_cont.continuousOn hγ_mem)
  have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 1 :=
    hφ_on.intervalIntegrable_of_Icc zero_le_one
  have hftc : (∫ t in (0 : ℝ)..1, φ t) = skewCorrectedOp F A τ z - skewCorrectedOp F A τ v := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ skewCorrectedOp F A τ (γ s)) (φ t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hΓ_diff : DifferentiableAt ℝ (skewCorrectedOp F A τ) (γ t) :=
        ((hF_c1.sub (hA_c1.clm_apply hF_c1 |>.const_smul τ)).differentiableOn one_ne_zero _
          (hγ_mem t ht)).differentiableAt (hU.mem_nhds (hγ_mem t ht))
      have hγ_deriv : HasDerivAt γ h t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const h).const_add v
      exact hΓ_diff.hasFDerivAt.comp_hasDerivAt t hγ_deriv
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hφ_int
    simpa [γ, h] using heq
  have hinner_int :
      ⟪skewCorrectedOp F A τ z - skewCorrectedOp F A τ v, h⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪φ t, h⟫_ℝ := by
    rw [← hftc]
    have hlin : (fun t : ℝ ↦ ⟪φ t, h⟫_ℝ) = fun t ↦ (innerSL ℝ h) (φ t) := by
      ext t
      rw [real_inner_comm, innerSL_apply_apply]
    rw [hlin, ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ h) hφ_int,
      innerSL_apply_apply, real_inner_comm]
  rw [hinner_int, ← hftc]
  calc βΓ * ‖∫ t in (0 : ℝ)..1, φ t‖ ^ 2
      ≤ βΓ * ∫ t in (0 : ℝ)..1, ‖φ t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_intervalIntegral_sq_le hφ_on) hβ_pos.le
    _ = ∫ t in (0 : ℝ)..1, βΓ * ‖φ t‖ ^ 2 := (intervalIntegral.integral_const_mul βΓ _).symm
    _ ≤ ∫ t in (0 : ℝ)..1, ⟪φ t, h⟫_ℝ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hφ_on.norm.pow 2).const_mul βΓ |>.intervalIntegrable_of_Icc zero_le_one)
          ((hφ_on.inner continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
          fun t ht ↦ hpt_coco (γ t) (hγ_mem t ht) h

/-- **Lemma (`lem:variable-skew-local-cocoercivity-relative`, Part 2a)**: if `F z_* = 0` (`z_* ∈ U`)
and `S(z)` is uniformly strongly positive on a ball around `z_*`, then on a sufficiently small ball
`Metric.ball z_* r ⊆ U` both relative perturbation conditions hold and `Γ_τ` is cocoercive there. -/
theorem exists_ball_relativeBounds_of_symm_strongPos {U : Set H} (hU : IsOpen U)
    {F : H → H} {A : H → H →L[ℝ] H} {zStar : H} {r₀ μr sU τ : ℝ}
    (hzStar : zStar ∈ U) (hFzStar : F zStar = 0)
    (hr₀ : 0 < r₀) (hball₀ : Metric.ball zStar r₀ ⊆ U)
    (hF_c1 : ContDiffOn ℝ 1 F U) (hA_c1 : ContDiffOn ℝ 1 A U)
    (hS_psd : ∀ z ∈ U, ∀ h : H, 0 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hA_eq : ∀ z ∈ U, A z = MonotoneEquation.skewPart (fderiv ℝ F z))
    (hS_bd : ∀ z ∈ U, ‖MonotoneEquation.symmPart (fderiv ℝ F z)‖ ≤ sU)
    (hμr : 0 < μr)
    (hS_strong : ∀ z ∈ Metric.ball zStar r₀, ∀ h : H,
      μr * ‖h‖ ^ 2 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hτ_pos : 0 < τ) (hτ_ub : sU = 0 ∨ τ < 2 / sU) :
    ∃ (r βΓ θ ρ : ℝ), 0 < r ∧ r ≤ r₀ ∧ 0 < βΓ ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ ρ ∧
      (∀ z ∈ Metric.ball zStar r, ∀ h : H,
        τ * |⟪F z, fderiv ℝ A z h h⟫_ℝ| ≤
          θ * ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ) ∧
      (∀ z ∈ Metric.ball zStar r, ∀ h : H,
        τ * ‖fderiv ℝ A z h (F z)‖ ≤
          ρ * ‖fderiv ℝ F z h - τ • A z (fderiv ℝ F z h)‖) ∧
      ∀ ⦃z v : H⦄, z ∈ Metric.ball zStar r → v ∈ Metric.ball zStar r →
        βΓ * ‖skewCorrectedOp F A τ z - skewCorrectedOp F A τ v‖ ^ 2 ≤
          ⟪skewCorrectedOp F A τ z - skewCorrectedOp F A τ v, z - v⟫_ℝ := by
  have hDF_cont : ContinuousAt (fderiv ℝ F) zStar :=
    (hF_c1.continuousOn_fderiv_of_isOpen hU le_rfl zStar hzStar).continuousAt
      (hU.mem_nhds hzStar)
  have hA_cont : ContinuousAt A zStar :=
    (hA_c1.continuousOn zStar hzStar).continuousAt (hU.mem_nhds hzStar)
  have hDA_cont : ContinuousAt (fderiv ℝ A) zStar :=
    (hA_c1.continuousOn_fderiv_of_isOpen hU le_rfl zStar hzStar).continuousAt
      (hU.mem_nhds hzStar)
  -- Uniform local bounds on `‖fderiv ℝ F u‖`, `‖A u‖`, `‖fderiv ℝ A u‖` near `zStar`
  obtain ⟨δ₁, hδ₁, hDF_ev⟩ := Metric.eventually_nhds_iff.mp
    (hDF_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ F zStar‖)))
  obtain ⟨δ₂, hδ₂, hA_ev⟩ := Metric.eventually_nhds_iff.mp
    (hA_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖A zStar‖)))
  obtain ⟨δ₃, hδ₃, hDA_ev⟩ := Metric.eventually_nhds_iff.mp
    (hDA_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ A zStar‖)))
  set Mr : ℝ := ‖fderiv ℝ F zStar‖ + 1
  set ar : ℝ := ‖A zStar‖ + 1
  set Lr : ℝ := ‖fderiv ℝ A zStar‖ + 1
  have hMr_pos : 0 < Mr := by positivity
  have har_nn : 0 ≤ ar := by positivity
  have hLr_pos : 0 < Lr := by positivity
  -- Choose `r > 0` small enough so `r ≤ min r₀ (min δ₁ (min δ₂ δ₃))` and `θ_r < 1 / 2`
  set Cθ : ℝ := 2 * (1 + τ ^ 2 * ar ^ 2) * Lr * Mr / μr ^ 2
  have hCθ_nn : 0 ≤ Cθ := by positivity
  set r₁ : ℝ := min r₀ (min δ₁ (min δ₂ δ₃))
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  set r : ℝ := min r₁ (1 / (2 * (Cθ + 1)))
  have hr_pos : 0 < r := lt_min hr₁_pos (by positivity)
  have hr_le_r₀ : r ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hball_sub : Metric.ball zStar r ⊆ U :=
    (Metric.ball_subset_ball hr_le_r₀).trans hball₀
  have hDF_ball : ∀ u ∈ Metric.ball zStar r, ‖fderiv ℝ F u‖ ≤ Mr := by
    intro u hu
    rw [Metric.mem_ball] at hu
    have h1 : dist u zStar < δ₁ :=
      lt_of_lt_of_le hu (le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    exact (hDF_ev h1).le
  have hA_ball : ∀ u ∈ Metric.ball zStar r, ‖A u‖ ≤ ar := by
    intro u hu
    rw [Metric.mem_ball] at hu
    have h1 : dist u zStar < δ₂ :=
      lt_of_lt_of_le hu (le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    exact (hA_ev h1).le
  have hDA_ball : ∀ u ∈ Metric.ball zStar r, ‖fderiv ℝ A u‖ ≤ Lr := by
    intro u hu
    rw [Metric.mem_ball] at hu
    have h1 : dist u zStar < δ₃ :=
      lt_of_lt_of_le hu (le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    exact (hDA_ev h1).le
  have hF_ball : ∀ z ∈ Metric.ball zStar r, ‖F z‖ ≤ Mr * r := by
    intro z hz
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ (hF_c1.differentiableOn one_ne_zero u (hball_sub hu)).differentiableAt
        (hU.mem_nhds (hball_sub hu)))
      hDF_ball (convex_ball zStar r) (Metric.mem_ball_self hr_pos) hz
    rw [hFzStar, sub_zero] at hlip
    have hd : ‖z - zStar‖ ≤ r := by
      simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hz).le
    exact hlip.trans (mul_le_mul_of_nonneg_left hd hMr_pos.le)
  have hJ_lb : ∀ z ∈ Metric.ball zStar r, ∀ h : H, μr * ‖h‖ ≤ ‖fderiv ℝ F z h‖ := by
    intro z hz h
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hz₀ : z ∈ Metric.ball zStar r₀ := Metric.ball_subset_ball hr_le_r₀ hz
      have hA_skew_z : ContinuousLinearMap.adjoint (A z) = -A z := by
        rw [hA_eq z (hball_sub hz)]
        exact MonotoneEquation.adjoint_skewPart _
      have h1 : ⟪fderiv ℝ F z h, h⟫_ℝ = ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ := by
        have hJ_split : fderiv ℝ F z = MonotoneEquation.symmPart (fderiv ℝ F z) + A z := by
          rw [hA_eq z (hball_sub hz), MonotoneEquation.symmPart_add_skewPart]
        conv_lhs => rw [hJ_split]
        rw [add_apply, inner_add_left, skewAdjoint_inner_self_eq_zero hA_skew_z h, add_zero]
      have h2 : μr * ‖h‖ ^ 2 ≤ ‖fderiv ℝ F z h‖ * ‖h‖ := by
        calc μr * ‖h‖ ^ 2
            ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ := hS_strong z hz₀ h
          _ = ⟪fderiv ℝ F z h, h⟫_ℝ := h1.symm
          _ ≤ ‖fderiv ℝ F z h‖ * ‖h‖ := real_inner_le_norm _ _
      nlinarith
  set θr : ℝ := Cθ * r
  set ρr : ℝ := τ * Lr * Mr * r / μr
  have hθr_lt : θr < 1 := by
    have hr_ub : r ≤ 1 / (2 * (Cθ + 1)) := min_le_right _ _
    have hpos_den : 0 < 2 * (Cθ + 1) := by positivity
    have hmul : r * (2 * (Cθ + 1)) ≤ 1 := (le_div_iff₀ hpos_den).mp hr_ub
    dsimp only [θr]
    nlinarith
  have hρr_nn : 0 ≤ ρr := by positivity
  have hrel1 : ∀ z ∈ Metric.ball zStar r, ∀ h : H,
      τ * |⟪F z, fderiv ℝ A z h h⟫_ℝ| ≤
        θr * ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ := by
    intro z hz h
    have hDA_bd : ‖fderiv ℝ A z h h‖ ≤ Lr * ‖h‖ ^ 2 := by
      calc ‖fderiv ℝ A z h h‖
          ≤ ‖fderiv ℝ A z h‖ * ‖h‖ := (fderiv ℝ A z h).le_opNorm h
        _ ≤ (‖fderiv ℝ A z‖ * ‖h‖) * ‖h‖ := by
            gcongr
            exact (fderiv ℝ A z).le_opNorm h
        _ ≤ (Lr * ‖h‖) * ‖h‖ := by gcongr; exact hDA_ball z hz
        _ = Lr * ‖h‖ ^ 2 := by ring
    have hnum : |⟪F z, fderiv ℝ A z h h⟫_ℝ| ≤ Lr * Mr * r * ‖h‖ ^ 2 := by
      calc |⟪F z, fderiv ℝ A z h h⟫_ℝ|
          ≤ ‖F z‖ * ‖fderiv ℝ A z h h‖ := abs_real_inner_le_norm _ _
        _ ≤ (Mr * r) * (Lr * ‖h‖ ^ 2) :=
            mul_le_mul (hF_ball z hz) hDA_bd (norm_nonneg _) (by positivity)
        _ = Lr * Mr * r * ‖h‖ ^ 2 := by ring
    have hJ_sq : μr ^ 2 * ‖h‖ ^ 2 ≤ ‖fderiv ℝ F z h‖ ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity : 0 ≤ μr * ‖h‖) (hJ_lb z hz h)
      linarith [show (μr * ‖h‖) * (μr * ‖h‖) = μr ^ 2 * ‖h‖ ^ 2 by ring,
        show ‖fderiv ℝ F z h‖ * ‖fderiv ℝ F z h‖ = ‖fderiv ℝ F z h‖ ^ 2 by ring]
    have hM_inner : (τ / (2 * (1 + τ ^ 2 * ar ^ 2))) * ‖fderiv ℝ F z h‖ ^ 2 ≤
        ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ := by
      have h1 : (τ / 2) * ‖fderiv ℝ F z h‖ ^ 2 ≤
          ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ := by
        have hJ_split : fderiv ℝ F z = MonotoneEquation.symmPart (fderiv ℝ F z) + A z := by
          rw [hA_eq z (hball_sub hz), MonotoneEquation.symmPart_add_skewPart]
        have hMh_eq : fderiv ℝ F z h - τ • A z (fderiv ℝ F z h) =
            (MonotoneEquation.symmPart (fderiv ℝ F z) + A z) h -
              τ • A z ((MonotoneEquation.symmPart (fderiv ℝ F z) + A z) h) := by
          conv_lhs => rw [hJ_split]
        rw [hMh_eq]
        conv_lhs => rw [hJ_split]
        exact inner_frozenSkewOp_ge (MonotoneEquation.adjoint_symmPart _)
          (hS_psd z (hball_sub hz))
          (by rw [hA_eq z (hball_sub hz)]; exact MonotoneEquation.adjoint_skewPart _)
          (hS_bd z (hball_sub hz)) hτ_pos hτ_ub h
      have hden_ge : (1 : ℝ) ≤ 1 + τ ^ 2 * ar ^ 2 := by nlinarith [sq_nonneg τ, sq_nonneg ar]
      have hfrac : τ / (2 * (1 + τ ^ 2 * ar ^ 2)) ≤ τ / 2 :=
        div_le_div_of_nonneg_left hτ_pos.le (by norm_num) (by linarith)
      exact (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)).trans h1
    have hM_nn : 0 ≤ ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ :=
      le_trans (by positivity) hM_inner
    have h1 : τ * |⟪F z, fderiv ℝ A z h h⟫_ℝ| ≤ τ * (Lr * Mr * r * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnum hτ_pos.le
    have h2 : μr ^ 2 * (τ * (Lr * Mr * r * ‖h‖ ^ 2)) ≤
        (2 * (1 + τ ^ 2 * ar ^ 2) * Lr * Mr * r) *
          ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ := by
      have h3 := mul_le_mul_of_nonneg_left hJ_sq
        (show 0 ≤ τ * Lr * Mr * r by positivity)
      have h4 := mul_le_mul_of_nonneg_left hM_inner
        (show 0 ≤ 2 * (1 + τ ^ 2 * ar ^ 2) * Lr * Mr * r by positivity)
      have hden : 0 < 2 * (1 + τ ^ 2 * ar ^ 2) := by positivity
      have halg : (2 * (1 + τ ^ 2 * ar ^ 2) * Lr * Mr * r) *
          ((τ / (2 * (1 + τ ^ 2 * ar ^ 2))) * ‖fderiv ℝ F z h‖ ^ 2) =
          (τ * Lr * Mr * r) * ‖fderiv ℝ F z h‖ ^ 2 := by
        field_simp [hden.ne']
      linarith
    have hμ_sq_pos : 0 < μr ^ 2 := sq_pos_of_pos hμr
    have hθr_eq : θr * ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ =
        ((2 * (1 + τ ^ 2 * ar ^ 2) * Lr * Mr * r) *
          ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ) / μr ^ 2 := by
      simp only [θr, Cθ]
      ring
    rw [hθr_eq, le_div_iff₀ hμ_sq_pos]
    linarith [mul_le_mul_of_nonneg_right h1 hμ_sq_pos.le]
  have hrel2 : ∀ z ∈ Metric.ball zStar r, ∀ h : H,
      τ * ‖fderiv ℝ A z h (F z)‖ ≤
        ρr * ‖fderiv ℝ F z h - τ • A z (fderiv ℝ F z h)‖ := by
    intro z hz h
    have hnorm1 : ‖fderiv ℝ A z h (F z)‖ ≤ Lr * Mr * r * ‖h‖ := by
      calc ‖fderiv ℝ A z h (F z)‖
          ≤ ‖fderiv ℝ A z h‖ * ‖F z‖ := (fderiv ℝ A z h).le_opNorm _
        _ ≤ (‖fderiv ℝ A z‖ * ‖h‖) * ‖F z‖ := by
            gcongr
            exact (fderiv ℝ A z).le_opNorm h
        _ ≤ (Lr * ‖h‖) * (Mr * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hDA_ball z hz) (norm_nonneg _))
              (hF_ball z hz) (norm_nonneg _) (by positivity)
        _ = Lr * Mr * r * ‖h‖ := by ring
    have hM_ge_J : ‖fderiv ℝ F z h‖ ≤ ‖fderiv ℝ F z h - τ • A z (fderiv ℝ F z h)‖ := by
      have hA_skew_z : ContinuousLinearMap.adjoint (A z) = -A z := by
        rw [hA_eq z (hball_sub hz)]
        exact MonotoneEquation.adjoint_skewPart _
      have hpyth := norm_sub_smul_skew_sq hA_skew_z τ (fderiv ℝ F z h)
      have hnn : 0 ≤ τ ^ 2 * ‖A z (fderiv ℝ F z h)‖ ^ 2 := by positivity
      nlinarith [norm_nonneg (fderiv ℝ F z h),
        norm_nonneg (fderiv ℝ F z h - τ • A z (fderiv ℝ F z h))]
    calc τ * ‖fderiv ℝ A z h (F z)‖
        ≤ τ * (Lr * Mr * r * ‖h‖) := mul_le_mul_of_nonneg_left hnorm1 hτ_pos.le
      _ = (τ * Lr * Mr / μr * r) * (μr * ‖h‖) := by field_simp [hμr.ne']
      _ ≤ (τ * Lr * Mr / μr * r) * ‖fderiv ℝ F z h‖ :=
          mul_le_mul_of_nonneg_left (hJ_lb z hz h) (by positivity)
      _ ≤ ρr * ‖fderiv ℝ F z h - τ • A z (fderiv ℝ F z h)‖ := by
          have hρeq : ρr = τ * Lr * Mr / μr * r := by simp only [ρr]; ring
          rw [hρeq]
          exact mul_le_mul_of_nonneg_left hM_ge_J (by positivity)
  obtain ⟨hβ_pos, hcoco⟩ := cocoerciveOn_skewCorrectedOp_of_relativeBounds Metric.isOpen_ball
    (hF_c1.mono hball_sub) (hA_c1.mono hball_sub)
    (fun z hz ↦ hS_psd z (hball_sub hz))
    (fun z hz ↦ hA_eq z (hball_sub hz))
    (fun z hz ↦ hS_bd z (hball_sub hz))
    hA_ball
    hτ_pos hτ_ub hθr_lt hρr_nn hrel1 hrel2
  have hθr_nn : 0 ≤ θr := by positivity
  refine ⟨r, _, θr, ρr, hr_pos, hr_le_r₀, hβ_pos, hθr_nn, hθr_lt, hρr_nn, hrel1, hrel2,
    fun z v hz hv ↦ ?_⟩
  exact hcoco ((convex_ball zStar r).segment_subset hv hz)

/-- **Lemma (`lem:variable-skew-local-cocoercivity-relative`, Part 2b)**: explicit coercivity
(strong monotonicity) estimate `m_{Γ,r} = τ * (μ_r² / 2 - L_r * M_r * r) > 0` on `Metric.ball z_* r`
when `L_r * M_r * r < μ_r² / 2`. -/
theorem stronglyMonotoneOn_skewCorrectedOp_of_symm_strongPos {U : Set H} (hU : IsOpen U)
    {F : H → H} {A : H → H →L[ℝ] H} {zStar : H} {r μr Mr Lr sU τ : ℝ}
    (hFzStar : F zStar = 0)
    (hr : 0 < r) (hball : Metric.ball zStar r ⊆ U)
    (hF_c1 : ContDiffOn ℝ 1 F U) (hA_c1 : ContDiffOn ℝ 1 A U)
    (hS_psd : ∀ z ∈ U, ∀ h : H, 0 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hA_eq : ∀ z ∈ U, A z = MonotoneEquation.skewPart (fderiv ℝ F z))
    (hS_bd : ∀ z ∈ U, ‖MonotoneEquation.symmPart (fderiv ℝ F z)‖ ≤ sU)
    (hμr : 0 < μr)
    (hS_strong : ∀ z ∈ Metric.ball zStar r, ∀ h : H,
      μr * ‖h‖ ^ 2 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hDF_bd : ∀ z ∈ Metric.ball zStar r, ‖fderiv ℝ F z‖ ≤ Mr)
    (hDA_bd : ∀ z ∈ Metric.ball zStar r, ‖fderiv ℝ A z‖ ≤ Lr)
    (hτ_pos : 0 < τ) (hτ_ub : sU = 0 ∨ τ < 2 / sU)
    (hsmall : Lr * Mr * r < μr ^ 2 / 2) :
    IsStronglyMonotoneOnHilbert (Metric.ball zStar r) (τ * (μr ^ 2 / 2 - Lr * Mr * r))
      (skewCorrectedOp F A τ) := by
  have hm_pos : 0 < τ * (μr ^ 2 / 2 - Lr * Mr * r) := mul_pos hτ_pos (sub_pos.mpr hsmall)
  refine ⟨hm_pos, fun z hz v hv ↦ ?_⟩
  have hMr_nn : 0 ≤ Mr := le_trans (norm_nonneg _) (hDF_bd z hz)
  have hLr_nn : 0 ≤ Lr := le_trans (norm_nonneg _) (hDA_bd z hz)
  have hF_ball : ∀ w ∈ Metric.ball zStar r, ‖F w‖ ≤ Mr * r := by
    intro w hw
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ (hF_c1.differentiableOn one_ne_zero u (hball hu)).differentiableAt
        (hU.mem_nhds (hball hu)))
      hDF_bd (convex_ball zStar r) (Metric.mem_ball_self hr) hw
    rw [hFzStar, sub_zero] at hlip
    have hd : ‖w - zStar‖ ≤ r := by
      simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hw).le
    exact hlip.trans (mul_le_mul_of_nonneg_left hd hMr_nn)
  have hJ_lb : ∀ w ∈ Metric.ball zStar r, ∀ h : H, μr * ‖h‖ ≤ ‖fderiv ℝ F w h‖ := by
    intro w hw h
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have h1 : ⟪fderiv ℝ F w h, h⟫_ℝ = ⟪MonotoneEquation.symmPart (fderiv ℝ F w) h, h⟫_ℝ := by
        have hJ_split : fderiv ℝ F w = MonotoneEquation.symmPart (fderiv ℝ F w) + A w := by
          rw [hA_eq w (hball hw), MonotoneEquation.symmPart_add_skewPart]
        have hA_skew_w : ContinuousLinearMap.adjoint (A w) = -A w := by
          rw [hA_eq w (hball hw)]
          exact MonotoneEquation.adjoint_skewPart _
        conv_lhs => rw [hJ_split]
        rw [add_apply, inner_add_left, skewAdjoint_inner_self_eq_zero hA_skew_w h, add_zero]
      have h2 : μr * ‖h‖ ^ 2 ≤ ‖fderiv ℝ F w h‖ * ‖h‖ := by
        calc μr * ‖h‖ ^ 2
            ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F w) h, h⟫_ℝ := hS_strong w hw h
          _ = ⟪fderiv ℝ F w h, h⟫_ℝ := h1.symm
          _ ≤ ‖fderiv ℝ F w h‖ * ‖h‖ := real_inner_le_norm _ _
      nlinarith
  have hdΓ : ∀ w ∈ U, ∀ h : H,
      fderiv ℝ (skewCorrectedOp F A τ) w h =
        (fderiv ℝ F w h - τ • A w (fderiv ℝ F w h)) - τ • fderiv ℝ A w h (F w) := by
    intro w hw h
    have hF_diff : DifferentiableAt ℝ F w :=
      (hF_c1.differentiableOn one_ne_zero w hw).differentiableAt (hU.mem_nhds hw)
    have hA_diff : DifferentiableAt ℝ A w :=
      (hA_c1.differentiableOn one_ne_zero w hw).differentiableAt (hU.mem_nhds hw)
    have hprod := hA_diff.hasFDerivAt.clm_apply hF_diff.hasFDerivAt
    have htot : HasFDerivAt (skewCorrectedOp F A τ)
        (fderiv ℝ F w - τ • ((A w).comp (fderiv ℝ F w) + (fderiv ℝ A w).flip (F w))) w := by
      exact hF_diff.hasFDerivAt.sub (hprod.const_smul τ)
    rw [htot.fderiv]
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    module
  have hpt_coerc : ∀ w ∈ Metric.ball zStar r, ∀ h : H,
      τ * (μr ^ 2 / 2 - Lr * Mr * r) * ‖h‖ ^ 2 ≤
        ⟪fderiv ℝ (skewCorrectedOp F A τ) w h, h⟫_ℝ := by
    intro w hw h
    have hM_inner : (τ / 2) * ‖fderiv ℝ F w h‖ ^ 2 ≤
        ⟪fderiv ℝ F w h - τ • A w (fderiv ℝ F w h), h⟫_ℝ := by
      have hJ_split : fderiv ℝ F w = MonotoneEquation.symmPart (fderiv ℝ F w) + A w := by
        rw [hA_eq w (hball hw), MonotoneEquation.symmPart_add_skewPart]
      have hMh_eq : fderiv ℝ F w h - τ • A w (fderiv ℝ F w h) =
          (MonotoneEquation.symmPart (fderiv ℝ F w) + A w) h -
            τ • A w ((MonotoneEquation.symmPart (fderiv ℝ F w) + A w) h) := by
        conv_lhs => rw [hJ_split]
      rw [hMh_eq]
      conv_lhs => rw [hJ_split]
      exact inner_frozenSkewOp_ge (MonotoneEquation.adjoint_symmPart _) (hS_psd w (hball hw))
        (by rw [hA_eq w (hball hw)]; exact MonotoneEquation.adjoint_skewPart _)
        (hS_bd w (hball hw)) hτ_pos hτ_ub h
    have hJ_sq : μr ^ 2 * ‖h‖ ^ 2 ≤ ‖fderiv ℝ F w h‖ ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity : 0 ≤ μr * ‖h‖) (hJ_lb w hw h)
      linarith [show (μr * ‖h‖) * (μr * ‖h‖) = μr ^ 2 * ‖h‖ ^ 2 by ring,
        show ‖fderiv ℝ F w h‖ * ‖fderiv ℝ F w h‖ = ‖fderiv ℝ F w h‖ ^ 2 by ring]
    have hpert_bd : |⟪fderiv ℝ A w h (F w), h⟫_ℝ| ≤ Lr * Mr * r * ‖h‖ ^ 2 := by
      calc |⟪fderiv ℝ A w h (F w), h⟫_ℝ|
          ≤ ‖fderiv ℝ A w h (F w)‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ A w h‖ * ‖F w‖) * ‖h‖ := by
            gcongr
            exact (fderiv ℝ A w h).le_opNorm _
        _ ≤ ((‖fderiv ℝ A w‖ * ‖h‖) * (Mr * r)) * ‖h‖ := by
            gcongr
            · exact (fderiv ℝ A w).le_opNorm h
            · exact hF_ball w hw
        _ ≤ ((Lr * ‖h‖) * (Mr * r)) * ‖h‖ := by
            gcongr
            exact hDA_bd w hw
        _ = Lr * Mr * r * ‖h‖ ^ 2 := by ring
    rw [hdΓ w (hball hw) h, inner_sub_left, inner_smul_left, conj_trivial]
    have h1 := le_abs_self ⟪fderiv ℝ A w h (F w), h⟫_ℝ
    have h2 : τ * ⟪fderiv ℝ A w h (F w), h⟫_ℝ ≤ τ * (Lr * Mr * r * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (h1.trans hpert_bd) hτ_pos.le
    have h3 : (τ / 2) * (μr ^ 2 * ‖h‖ ^ 2) ≤ (τ / 2) * ‖fderiv ℝ F w h‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hJ_sq (by positivity)
    linarith
  set h : H := z - v
  let γ : ℝ → H := fun t ↦ v + t • h
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball zStar r := fun t ht ↦
    (convex_ball zStar r).segment_subset hv hz (segment_eq_image' ℝ v z ▸ ⟨t, ht, rfl⟩)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hdΓ_cont_U : ContinuousOn (fderiv ℝ (skewCorrectedOp F A τ)) U := by
    have hΓ_c1 : ContDiffOn ℝ 1 (skewCorrectedOp F A τ) U :=
      hF_c1.sub (hA_c1.clm_apply hF_c1 |>.const_smul τ)
    exact hΓ_c1.continuousOn_fderiv_of_isOpen hU le_rfl
  let φ : ℝ → H := fun t ↦ fderiv ℝ (skewCorrectedOp F A τ) (γ t) h
  have hφ_on : ContinuousOn φ (Set.Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ H h).continuous.comp_continuousOn
      (hdΓ_cont_U.comp hγ_cont.continuousOn fun t ht ↦ hball (hγ_mem t ht))
  have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 1 :=
    hφ_on.intervalIntegrable_of_Icc zero_le_one
  have hftc : (∫ t in (0 : ℝ)..1, φ t) = skewCorrectedOp F A τ z - skewCorrectedOp F A τ v := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ skewCorrectedOp F A τ (γ s)) (φ t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmemU := hball (hγ_mem t ht)
      have hΓ_diff : DifferentiableAt ℝ (skewCorrectedOp F A τ) (γ t) :=
        ((hF_c1.sub (hA_c1.clm_apply hF_c1 |>.const_smul τ)).differentiableOn one_ne_zero _
          hmemU).differentiableAt (hU.mem_nhds hmemU)
      have hγ_deriv : HasDerivAt γ h t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const h).const_add v
      exact hΓ_diff.hasFDerivAt.comp_hasDerivAt t hγ_deriv
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hφ_int
    simpa [γ, h] using heq
  have hinner_int :
      ⟪skewCorrectedOp F A τ z - skewCorrectedOp F A τ v, h⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪φ t, h⟫_ℝ := by
    rw [← hftc]
    have hlin : (fun t : ℝ ↦ ⟪φ t, h⟫_ℝ) = fun t ↦ (innerSL ℝ h) (φ t) := by
      ext t
      rw [real_inner_comm, innerSL_apply_apply]
    rw [hlin, ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ h) hφ_int,
      innerSL_apply_apply, real_inner_comm]
  rw [hinner_int]
  calc τ * (μr ^ 2 / 2 - Lr * Mr * r) * ‖h‖ ^ 2
      = ∫ _ in (0 : ℝ)..1, τ * (μr ^ 2 / 2 - Lr * Mr * r) * ‖h‖ ^ 2 := by
          rw [intervalIntegral.integral_const]
          simp
    _ ≤ ∫ t in (0 : ℝ)..1, ⟪φ t, h⟫_ℝ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            intervalIntegrable_const
            ((hφ_on.inner continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
            fun t ht ↦ hpt_coerc (γ t) (hγ_mem t ht) h

/-- **Theorem (`thm:variable-skew-cocoercive-weak-convergence`)**: under the relative perturbation
hypotheses of `lem:variable-skew-local-cocoercivity-relative` on an open set `U`, let `C ⊆ U`
be nonempty, closed, and convex with `zeroSetOn C F` nonempty. For any `0 < η < 2 * β_Γ` such
that `sgaStepOp F A η τ` maps `C` into `C`:
1. `sgaStepOp F A η τ` is `(η / (2 * β_Γ))`-averaged nonexpansive on `C`;
2. From every `z₀ ∈ C`, the SGA iterates `(sgaStepOp F A η τ)^[k] z₀` converge weakly (and
   strongly when `FiniteDimensional ℝ H`) to a point `zBar ∈ zeroSetOn C F`;
3. For every `N ≥ 1`, `‖F ((sgaStepOp F A η τ)^[N] z₀)‖` is bounded by
   `2 * Metric.infDist z₀ (zeroSetOn C F) / √(η * π * (2 * β_Γ - η) * N)`. -/
theorem skewCorrected_weak_convergence_and_rate {U C : Set H} (hU : IsOpen U)
    (hC_sub : C ⊆ U) (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} {A : H → H →L[ℝ] H} {sU aU τ θ ρ η : ℝ}
    (hF_c1 : ContDiffOn ℝ 1 F U) (hA_c1 : ContDiffOn ℝ 1 A U)
    (hS_psd : ∀ z ∈ U, ∀ h : H, 0 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hA_eq : ∀ z ∈ U, A z = MonotoneEquation.skewPart (fderiv ℝ F z))
    (hS_bd : ∀ z ∈ U, ‖MonotoneEquation.symmPart (fderiv ℝ F z)‖ ≤ sU)
    (hA_bd : ∀ z ∈ U, ‖A z‖ ≤ aU)
    (hτ_pos : 0 < τ) (hτ_ub : sU = 0 ∨ τ < 2 / sU)
    (hθ1 : θ < 1) (hρ : 0 ≤ ρ)
    (hrel_inner : ∀ z ∈ U, ∀ h : H,
      τ * |⟪F z, fderiv ℝ A z h h⟫_ℝ| ≤
        θ * ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ)
    (hrel_norm : ∀ z ∈ U, ∀ h : H,
      τ * ‖fderiv ℝ A z h (F z)‖ ≤
        ρ * ‖fderiv ℝ F z h - τ • A z (fderiv ℝ F z h)‖)
    (hzer : (zeroSetOn C F).Nonempty)
    (hη0 : 0 < η)
    (hη2 : η < 2 * (((1 - θ) * τ) / (2 * (1 + ρ) ^ 2 * (1 + τ ^ 2 * aU ^ 2))))
    (hMaps : Set.MapsTo (sgaStepOp F A η τ) C C) :
    let βΓ := ((1 - θ) * τ) / (2 * (1 + ρ) ^ 2 * (1 + τ ^ 2 * aU ^ 2))
    IsAveragedNonexpansiveOnHilbert C (η / (2 * βΓ)) (sgaStepOp F A η τ) ∧
      ∀ z₀ ∈ C,
        (∃ zBar ∈ zeroSetOn C F,
          Tendsto (fun k ↦ toWeakSpace ℝ H ((sgaStepOp F A η τ)^[k] z₀)) atTop
            (𝓝 (toWeakSpace ℝ H zBar)) ∧
          (FiniteDimensional ℝ H →
            Tendsto (fun k ↦ (sgaStepOp F A η τ)^[k] z₀) atTop (𝓝 zBar))) ∧
        (∀ N : ℕ, 1 ≤ N →
          ‖F ((sgaStepOp F A η τ)^[N] z₀)‖ ≤
            (2 * Metric.infDist z₀ (zeroSetOn C F)) /
              Real.sqrt (η * Real.pi * (2 * βΓ - η) * (N : ℝ))) := by
  intro βΓ
  obtain ⟨hβ_pos, hcoco⟩ := cocoerciveOn_skewCorrectedOp_of_relativeBounds hU hF_c1 hA_c1
    hS_psd hA_eq hS_bd hA_bd hτ_pos hτ_ub hθ1 hρ hrel_inner hrel_norm
  have hβ_pos' : 0 < βΓ := hβ_pos
  have hΓ_coco : IsCocoerciveOnHilbert C βΓ (skewCorrectedOp F A τ) := by
    rw [isCocoerciveOnHilbert_iff]
    exact ⟨hβ_pos', fun z v hz hv ↦ hcoco ((hconv.segment_subset hv hz).trans hC_sub)⟩
  have havg : IsAveragedNonexpansiveOnHilbert C (η / (2 * βΓ)) (sgaStepOp F A η τ) :=
    cocoercive_forwardStep_isAveraged hΓ_coco hη0 hη2
  have hA_skew_C : ∀ z ∈ C, ContinuousLinearMap.adjoint (A z) = -A z := fun z hz ↦ by
    rw [hA_eq z (hC_sub hz)]
    exact MonotoneEquation.adjoint_skewPart _
  have hfix_eq : fixedPointsOn C (sgaStepOp F A η τ) = zeroSetOn C F := by
    change fixedPointsOn C (forwardStepOp (skewCorrectedOp F A τ) η) = zeroSetOn C F
    rw [fixedPointsOn_forwardStep_eq_zeroSet hη0.ne' _, zeroSetOn_skewCorrectedOp_eq hA_skew_C τ]
  have hfix_ne : (fixedPointsOn C (sgaStepOp F A η τ)).Nonempty := by
    rwa [hfix_eq]
  refine ⟨havg, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨⟨zBar, hzBar_fix, hw_lim, hfin_lim⟩, hrate⟩ :=
    averaged_weak_convergence_and_rate hne hcl hconv havg hMaps hfix_ne hz₀
  rw [hfix_eq] at hzBar_fix
  refine ⟨⟨zBar, hzBar_fix, hw_lim, hfin_lim⟩, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hsub_pos : 0 < 2 * βΓ - η := sub_pos.mpr hη2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hstep_norm : ‖(sgaStepOp F A η τ)^[N] z₀ - sgaStepOp F A η τ ((sgaStepOp F A η τ)^[N] z₀)‖ =
      η * ‖skewCorrectedOp F A τ ((sgaStepOp F A η τ)^[N] z₀)‖ := by
    simp only [sgaStepOp_apply, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
  have hF_le_Γ : ‖F ((sgaStepOp F A η τ)^[N] z₀)‖ ≤
      ‖skewCorrectedOp F A τ ((sgaStepOp F A η τ)^[N] z₀)‖ := by
    have hN_mem : (sgaStepOp F A η τ)^[N] z₀ ∈ C := hMaps.iterate N hz₀
    have hsq : ‖F ((sgaStepOp F A η τ)^[N] z₀)‖ ^ 2 ≤
        ‖skewCorrectedOp F A τ ((sgaStepOp F A η τ)^[N] z₀)‖ ^ 2 := by
      rw [skewCorrectedOp_apply, norm_sub_smul_skew_sq (hA_skew_C _ hN_mem)]
      have : 0 ≤ τ ^ 2 *
          ‖A ((sgaStepOp F A η τ)^[N] z₀) (F ((sgaStepOp F A η τ)^[N] z₀))‖ ^ 2 := by
        positivity
      linarith
    nlinarith [norm_nonneg (F ((sgaStepOp F A η τ)^[N] z₀)),
      norm_nonneg (skewCorrectedOp F A τ ((sgaStepOp F A η τ)^[N] z₀))]
  have hr := hrate N hN
  rw [hstep_norm, hfix_eq] at hr
  have hβ_ne : βΓ ≠ 0 := hβ_pos'.ne'
  have h2β_ne : 2 * βΓ ≠ 0 := mul_ne_zero two_ne_zero hβ_ne
  have h1_sub : 1 - η / (2 * βΓ) = (2 * βΓ - η) / (2 * βΓ) := by
    rw [sub_div, div_self h2β_ne]
  have hrad_eq : (N : ℝ) * (η / (2 * βΓ)) * (1 - η / (2 * βΓ)) =
      (η * (2 * βΓ - η) * (N : ℝ)) / (4 * βΓ ^ 2) := by
    rw [h1_sub]
    field_simp [h2β_ne]
    norm_num
  have hsqrt_eq : Real.sqrt ((N : ℝ) * (η / (2 * βΓ)) * (1 - η / (2 * βΓ))) =
      Real.sqrt (η * (2 * βΓ - η) * (N : ℝ)) / (2 * βΓ) := by
    rw [hrad_eq, Real.sqrt_div (by positivity),
      show 4 * βΓ ^ 2 = (2 * βΓ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hbig_sqrt : Real.sqrt (η * Real.pi * (2 * βΓ - η) * (N : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt (η * (2 * βΓ - η) * (N : ℝ)) := by
    rw [show η * Real.pi * (2 * βΓ - η) * (N : ℝ) =
      Real.pi * (η * (2 * βΓ - η) * (N : ℝ)) by ring, Real.sqrt_mul hpi_pos.le]
  rw [hsqrt_eq] at hr
  have hrhs_simpl : (2 / Real.sqrt Real.pi) *
      ((η / (2 * βΓ)) * Metric.infDist z₀ (zeroSetOn C F)) /
      (Real.sqrt (η * (2 * βΓ - η) * (N : ℝ)) / (2 * βΓ)) =
      η * ((2 * Metric.infDist z₀ (zeroSetOn C F)) /
        (Real.sqrt Real.pi * Real.sqrt (η * (2 * βΓ - η) * (N : ℝ)))) := by
    have hs1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    have hs2 : 0 < Real.sqrt (η * (2 * βΓ - η) * (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    field_simp [h2β_ne, hs1.ne', hs2.ne']
  rw [hrhs_simpl] at hr
  have hdiv : ‖skewCorrectedOp F A τ ((sgaStepOp F A η τ)^[N] z₀)‖ ≤
      (2 * Metric.infDist z₀ (zeroSetOn C F)) /
        (Real.sqrt Real.pi * Real.sqrt (η * (2 * βΓ - η) * (N : ℝ))) :=
    (mul_le_mul_iff_of_pos_left hη0).mp hr
  rw [hbig_sqrt]
  exact hF_le_Γ.trans hdiv

/-- **Counterexample for literal `Def 4.1(iv)` (`R : C → C`) in `Thm 4.10`**:
on `U = (-1, 2) ⊆ ℝ` and `C = [0, 1] ⊆ U`, for `F = id`, `A = 0`, `sU = 1`, `aU = 0`,
`τ = 3 / 2`, `θ = 0`, `ρ = 0`, and `η = 1 < 2 * β_Γ = 3 / 2`, all hypotheses of
`thm:variable-skew-cocoercive-weak-convergence` hold (including `sgaStepOp F A η τ (C) ⊆ C`),
yet for every `α ∈ (0, 1)`, no nonexpansive operator `R : ℝ → ℝ` representing
`sgaStepOp F A η τ` on `C` as `(1 - α) • Id + α • R` maps `C` into `C`. -/
theorem skewCorrected_not_averaged_into_self :
    let U : Set ℝ := Set.Ioo (-1) 2
    let C : Set ℝ := Set.Icc 0 1
    let F : ℝ → ℝ := id
    let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
    let sU : ℝ := 1
    let aU : ℝ := 0
    let τ : ℝ := 3 / 2
    let θ : ℝ := 0
    let ρ : ℝ := 0
    let η : ℝ := 1
    IsOpen U ∧ C ⊆ U ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      ContDiffOn ℝ 1 F U ∧ ContDiffOn ℝ 1 A U ∧
      (∀ z ∈ U, ∀ h : ℝ, 0 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ) ∧
      (∀ z ∈ U, A z = MonotoneEquation.skewPart (fderiv ℝ F z)) ∧
      (∀ z ∈ U, ‖MonotoneEquation.symmPart (fderiv ℝ F z)‖ ≤ sU) ∧
      (∀ z ∈ U, ‖A z‖ ≤ aU) ∧
      (0 < τ ∧ (sU = 0 ∨ τ < 2 / sU)) ∧ (0 ≤ θ ∧ θ < 1) ∧ 0 ≤ ρ ∧
      (∀ z ∈ U, ∀ h : ℝ,
        τ * |⟪F z, fderiv ℝ A z h h⟫_ℝ| ≤
          θ * ⟪fderiv ℝ F z h - τ • A z (fderiv ℝ F z h), h⟫_ℝ) ∧
      (∀ z ∈ U, ∀ h : ℝ,
        τ * ‖fderiv ℝ A z h (F z)‖ ≤
          ρ * ‖fderiv ℝ F z h - τ • A z (fderiv ℝ F z h)‖) ∧
      (zeroSetOn C F).Nonempty ∧
      (0 < η ∧ η < 2 * (((1 - θ) * τ) / (2 * (1 + ρ) ^ 2 * (1 + τ ^ 2 * aU ^ 2)))) ∧
      Set.MapsTo (sgaStepOp F A η τ) C C ∧
      ¬ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ R : ℝ → ℝ,
        Set.MapsTo R C C ∧ IsNonexpansiveOn C R ∧
          ∀ ⦃z⦄, z ∈ C → sgaStepOp F A η τ z = (1 - α) • z + α • R z := by
  intro U C F A sU aU τ θ ρ η
  have hid_adj : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      rfl
  have hsymm : ∀ z : ℝ,
      MonotoneEquation.symmPart (fderiv ℝ F z) = ContinuousLinearMap.id ℝ ℝ := by
    intro z
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [F, MonotoneEquation.symmPart_apply, hid_adj]
    ring
  have hskew : ∀ z : ℝ, MonotoneEquation.skewPart (fderiv ℝ F z) = 0 := by
    intro z
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [F, MonotoneEquation.skewPart_apply, hid_adj]
  refine ⟨isOpen_Ioo, Set.Icc_subset_Ioo (by norm_num) (by norm_num), ⟨0, by simp [C]⟩,
    isClosed_Icc, convex_Icc 0 1, contDiffOn_id, contDiffOn_const, ?_, ?_, ?_, ?_, ?_,
    ⟨le_rfl, zero_lt_one⟩, le_rfl, ?_, ?_, ⟨0, by simp [C, F]⟩, ?_, ?_, ?_⟩
  · intro z _ h
    rw [hsymm z]
    exact real_inner_self_nonneg
  · intro z _
    exact (hskew z).symm
  · intro z _
    rw [hsymm z]
    exact ContinuousLinearMap.norm_id_le
  · intro z _
    simp [A, aU]
  · exact ⟨by norm_num, Or.inr (by norm_num [τ, sU])⟩
  · intro z _ h
    have hdA : fderiv ℝ A z = 0 := (hasFDerivAt_const (0 : ℝ →L[ℝ] ℝ) z).fderiv
    simp [hdA, θ]
  · intro z _ h
    have hdA : fderiv ℝ A z = 0 := (hasFDerivAt_const (0 : ℝ →L[ℝ] ℝ) z).fderiv
    simp [hdA, ρ]
  · norm_num [η, θ, τ, ρ, aU]
  · intro x _
    simp only [sgaStepOp_apply, skewCorrectedOp_apply, F, A, id_eq, zero_apply, η, C, Set.mem_Icc]
    norm_num
  · rintro ⟨α, ⟨hα0, hα1⟩, R, hRmaps, -, hTR⟩
    have h1C : (1 : ℝ) ∈ C := by simp [C]
    have hR1_mem : R 1 ∈ C := hRmaps h1C
    have hEq := hTR h1C
    simp only [sgaStepOp_apply, skewCorrectedOp_apply, F, A, id_eq, zero_apply, η] at hEq
    norm_num at hEq
    have hneg : 0 < 1 - α := sub_pos.mpr hα1
    have hR1_nonneg : 0 ≤ R 1 := hR1_mem.1
    nlinarith

/-- **Remark (`main.tex:1954-1968`)**: the residual bound `(eq:residual)` is minimized over
`η ∈ (0, 2 β_Γ)` at `η = β_Γ`, where it simplifies to
`(2 * d₀) / (β_Γ * √(π * N))`. -/
theorem skewCorrected_optimal_stepsize_rate {βΓ N d₀ η : ℝ} (hβ : 0 < βΓ) (hN : 0 < N)
    (hd₀ : 0 ≤ d₀) (hη0 : 0 < η) (hη2 : η < 2 * βΓ) :
    (2 * d₀) / Real.sqrt (βΓ * Real.pi * (2 * βΓ - βΓ) * N) =
      (2 * d₀) / (βΓ * Real.sqrt (Real.pi * N)) ∧
    (2 * d₀) / (βΓ * Real.sqrt (Real.pi * N)) ≤
      (2 * d₀) / Real.sqrt (η * Real.pi * (2 * βΓ - η) * N) := by
  have h1 : βΓ * Real.pi * (2 * βΓ - βΓ) * N = βΓ ^ 2 * (Real.pi * N) := by ring
  have heq : (2 * d₀) / Real.sqrt (βΓ * Real.pi * (2 * βΓ - βΓ) * N) =
      (2 * d₀) / (βΓ * Real.sqrt (Real.pi * N)) := by
    rw [h1, Real.sqrt_mul (sq_nonneg βΓ), Real.sqrt_sq hβ.le]
  refine ⟨heq, ?_⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsub_pos : 0 < 2 * βΓ - η := sub_pos.mpr hη2
  have hrad_pos : 0 < η * Real.pi * (2 * βΓ - η) * N := by positivity
  have hsqrt_pos : 0 < Real.sqrt (η * Real.pi * (2 * βΓ - η) * N) := Real.sqrt_pos.mpr hrad_pos
  have hquad : η * (2 * βΓ - η) ≤ βΓ ^ 2 := by nlinarith [sq_nonneg (βΓ - η)]
  have hmul : η * Real.pi * (2 * βΓ - η) * N ≤ βΓ ^ 2 * (Real.pi * N) := by
    have hpn : 0 ≤ Real.pi * N := by positivity
    calc η * Real.pi * (2 * βΓ - η) * N
        = (η * (2 * βΓ - η)) * (Real.pi * N) := by ring
      _ ≤ βΓ ^ 2 * (Real.pi * N) := mul_le_mul_of_nonneg_right hquad hpn
  have hsqrt_le : Real.sqrt (η * Real.pi * (2 * βΓ - η) * N) ≤ βΓ * Real.sqrt (Real.pi * N) := by
    calc Real.sqrt (η * Real.pi * (2 * βΓ - η) * N)
        ≤ Real.sqrt (βΓ ^ 2 * (Real.pi * N)) := Real.sqrt_le_sqrt hmul
      _ = βΓ * Real.sqrt (Real.pi * N) := by
          rw [Real.sqrt_mul (sq_nonneg βΓ), Real.sqrt_sq hβ.le]
  exact div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le

/-- **Theorem (`thm:local-convergence-cocoercive-sga`)**: under the local coercivity alternative
of `lem:variable-skew-local-cocoercivity-relative` at `z_*` with `m_{Γ,r} > 0`, on any nonempty
closed convex subset `C ⊆ Metric.ball z_* r` on which `Γ_τ` is `L_Γ`-Lipschitz and
invariant under `T_{η,τ}` for `0 < η < 2 * m_{Γ,r} / L_Γ²`, `T_{η,τ}` is a contraction on `C`
and its iterates converge strongly and linearly to `z_*` (the unique zero of `F` in `C`). -/
theorem skewCorrected_local_linear_convergence {U C : Set H} (hU : IsOpen U)
    {F : H → H} {A : H → H →L[ℝ] H} {zStar : H} {r μr Mr Lr sU τ LΓ η : ℝ}
    (hne : C.Nonempty) (hFzStar : F zStar = 0)
    (hr : 0 < r) (hC_ball : C ⊆ Metric.ball zStar r) (hball_U : Metric.ball zStar r ⊆ U)
    (hcl : IsClosed C)
    (hF_c1 : ContDiffOn ℝ 1 F U) (hA_c1 : ContDiffOn ℝ 1 A U)
    (hS_psd : ∀ z ∈ U, ∀ h : H, 0 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hA_eq : ∀ z ∈ U, A z = MonotoneEquation.skewPart (fderiv ℝ F z))
    (hS_bd : ∀ z ∈ U, ‖MonotoneEquation.symmPart (fderiv ℝ F z)‖ ≤ sU)
    (hμr : 0 < μr)
    (hS_strong : ∀ z ∈ Metric.ball zStar r, ∀ h : H,
      μr * ‖h‖ ^ 2 ≤ ⟪MonotoneEquation.symmPart (fderiv ℝ F z) h, h⟫_ℝ)
    (hDF_bd : ∀ z ∈ Metric.ball zStar r, ‖fderiv ℝ F z‖ ≤ Mr)
    (hDA_bd : ∀ z ∈ Metric.ball zStar r, ‖fderiv ℝ A z‖ ≤ Lr)
    (hτ_pos : 0 < τ) (hτ_ub : sU = 0 ∨ τ < 2 / sU)
    (hsmall : Lr * Mr * r < μr ^ 2 / 2)
    (hLΓ : IsLipschitzOnHilbert C LΓ (skewCorrectedOp F A τ))
    (hη0 : 0 < η) (hη : η < 2 * (τ * (μr ^ 2 / 2 - Lr * Mr * r)) / LΓ ^ 2)
    (hMaps : Set.MapsTo (sgaStepOp F A η τ) C C) :
    zStar ∈ zeroSetOn C F ∧
      (∀ z ∈ zeroSetOn C F, z = zStar) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ z₀ ∈ C,
          (∀ k : ℕ, ‖(sgaStepOp F A η τ)^[k] z₀ - zStar‖ ≤ q ^ k * ‖z₀ - zStar‖) ∧
          Tendsto (fun k ↦ (sgaStepOp F A η τ)^[k] z₀) atTop (𝓝 zStar) := by
  have hstrong_ball := stronglyMonotoneOn_skewCorrectedOp_of_symm_strongPos hU hFzStar hr hball_U
    hF_c1 hA_c1 hS_psd hA_eq hS_bd hμr hS_strong hDF_bd hDA_bd hτ_pos hτ_ub hsmall
  have hstrong_C : IsStronglyMonotoneOnHilbert C (τ * (μr ^ 2 / 2 - Lr * Mr * r))
      (skewCorrectedOp F A τ) :=
    ⟨hstrong_ball.1, fun z hz v hv ↦ hstrong_ball.2 z (hC_ball hz) v (hC_ball hv)⟩
  obtain ⟨p, hp_zero, hp_uniq, q, hq0, hq1, hconv_p⟩ :=
    stronglyMonotone_forwardStep_tendsto hne hcl hLΓ hstrong_C hη0 hη hMaps
  have hA_skew_C : ∀ z ∈ C, ContinuousLinearMap.adjoint (A z) = -A z := fun z hz ↦ by
    rw [hA_eq z (hball_U (hC_ball hz))]
    exact MonotoneEquation.adjoint_skewPart _
  have hzero_eq : zeroSetOn C (skewCorrectedOp F A τ) = zeroSetOn C F :=
    zeroSetOn_skewCorrectedOp_eq hA_skew_C τ
  rw [hzero_eq] at hp_zero hp_uniq
  have hp_eq_zStar : p = zStar := by
    have hmono := hstrong_ball.2 p (hC_ball hp_zero.1) zStar (Metric.mem_ball_self hr)
    have hΓp : skewCorrectedOp F A τ p = 0 := by simp [skewCorrectedOp_apply, hp_zero.2]
    have hΓz : skewCorrectedOp F A τ zStar = 0 := by simp [skewCorrectedOp_apply, hFzStar]
    rw [hΓp, hΓz, sub_zero, inner_zero_left] at hmono
    have hnorm0 : ‖p - zStar‖ = 0 := by
      by_contra hne0
      have hpos : 0 < ‖p - zStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
      exact absurd (mul_pos hstrong_ball.1 (sq_pos_of_pos hpos)) (not_lt.mpr hmono)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  subst hp_eq_zStar
  exact ⟨hp_zero, hp_uniq, q, hq0, hq1, hconv_p⟩

end VariableSkewCocoercivity

section FrozenSkewConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Frozen-skew operator `Γ_{τ,*}(z) = (Id - τ A_*) F(z)` with fixed skew operator `A_*`. -/
@[nolint defsWithUnderscore, expose]
def frozenSkewOp (F : H → H) (AStar : H →L[ℝ] H) (τ : ℝ) (z : H) : H :=
  F z - τ • AStar (F z)

omit [CompleteSpace H] in
theorem frozenSkewOp_def (F : H → H) (AStar : H →L[ℝ] H) (τ : ℝ) :
    frozenSkewOp F AStar τ = fun z ↦ F z - τ • AStar (F z) :=
  rfl

omit [CompleteSpace H] in
@[simp]
theorem frozenSkewOp_apply (F : H → H) (AStar : H →L[ℝ] H) (τ : ℝ) (z : H) :
    frozenSkewOp F AStar τ z = F z - τ • AStar (F z) :=
  rfl

/-- Frozen-skew fixed-point iteration `T^*_{η,τ}(z) = z - η Γ_{τ,*}(z)`. -/
@[nolint defsWithUnderscore, expose]
def frozenSkewStepOp (F : H → H) (AStar : H →L[ℝ] H) (η τ : ℝ) (z : H) : H :=
  z - η • frozenSkewOp F AStar τ z

omit [CompleteSpace H] in
theorem frozenSkewStepOp_def (F : H → H) (AStar : H →L[ℝ] H) (η τ : ℝ) :
    frozenSkewStepOp F AStar η τ = fun z ↦ z - η • frozenSkewOp F AStar τ z :=
  rfl

omit [CompleteSpace H] in
@[simp]
theorem frozenSkewStepOp_apply (F : H → H) (AStar : H →L[ℝ] H) (η τ : ℝ) (z : H) :
    frozenSkewStepOp F AStar η τ z = z - η • frozenSkewOp F AStar τ z :=
  rfl

omit [CompleteSpace H] in
theorem frozenSkewOp_eq_skewCorrectedOp (F : H → H) (AStar : H →L[ℝ] H) (τ : ℝ) :
    frozenSkewOp F AStar τ = skewCorrectedOp F (fun _ ↦ AStar) τ := rfl

omit [CompleteSpace H] in
theorem frozenSkewStepOp_eq_sgaStepOp (F : H → H) (AStar : H →L[ℝ] H) (η τ : ℝ) :
    frozenSkewStepOp F AStar η τ = sgaStepOp F (fun _ ↦ AStar) η τ := rfl

omit [CompleteSpace H] in
/-- Derivative formula `D T^*_{η,τ}(z) = Id - η (Id - τ A_*) D F(z)`. -/
theorem hasFDerivAt_frozenSkewStepOp {F : H → H} {z : H}
    (hF : DifferentiableAt ℝ F z) (AStar : H →L[ℝ] H) (η τ : ℝ) :
    HasFDerivAt (frozenSkewStepOp F AStar η τ)
      (ContinuousLinearMap.id ℝ H -
        η • ((ContinuousLinearMap.id ℝ H - τ • AStar).comp (fderiv ℝ F z))) z := by
  have heq : (ContinuousLinearMap.id ℝ H - τ • AStar).comp (fderiv ℝ F z) =
      fderiv ℝ F z - τ • AStar.comp (fderiv ℝ F z) := ContinuousLinearMap.ext fun _ ↦ rfl
  have h1 : HasFDerivAt (frozenSkewOp F AStar τ)
      ((ContinuousLinearMap.id ℝ H - τ • AStar).comp (fderiv ℝ F z)) z := by
    rw [heq]
    exact hF.hasFDerivAt.sub ((AStar.hasFDerivAt.comp z hF.hasFDerivAt).const_smul τ)
  exact (hasFDerivAt_id z).sub (h1.const_smul η)

omit [CompleteSpace H] in
/-- **Theorem (`thm:frozen-skew-local-convergence-hilbert`, Contraction)**: if `F` is `C¹` on an
open neighbourhood `U` of `z_*` with `F z_* = 0` and `σ := ‖D T^*_{η,τ}(z_*)‖ < 1`, then there
exist `R > 0` and `q ∈ (σ, 1)` with `Metric.closedBall z_* R ⊆ U` such that `T^*_{η,τ}` maps
`Metric.closedBall z_* R` into itself and is a `q`-contraction there. -/
theorem frozenSkew_local_contraction {U : Set H} (hU : IsOpen U)
    {F : H → H} {zStar : H} (hzStar : zStar ∈ U) (hFzStar : F zStar = 0)
    (hF_c1 : ContDiffOn ℝ 1 F U) (AStar : H →L[ℝ] H) (η τ : ℝ)
    (hσ : ‖fderiv ℝ (frozenSkewStepOp F AStar η τ) zStar‖ < 1) :
    ∃ (R q : ℝ), 0 < R ∧
      ‖fderiv ℝ (frozenSkewStepOp F AStar η τ) zStar‖ < q ∧ q < 1 ∧
      Metric.closedBall zStar R ⊆ U ∧
      Set.MapsTo (frozenSkewStepOp F AStar η τ)
        (Metric.closedBall zStar R) (Metric.closedBall zStar R) ∧
      ∀ ⦃z v : H⦄, z ∈ Metric.closedBall zStar R → v ∈ Metric.closedBall zStar R →
        ‖frozenSkewStepOp F AStar η τ z - frozenSkewStepOp F AStar η τ v‖ ≤ q * ‖z - v‖ := by
  set σ : ℝ := ‖fderiv ℝ (frozenSkewStepOp F AStar η τ) zStar‖
  set q : ℝ := (σ + 1) / 2
  have hσq : σ < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hq0 : 0 < q := lt_of_le_of_lt (norm_nonneg _) hσq
  have hT_c1 : ContDiffOn ℝ 1 (frozenSkewStepOp F AStar η τ) U := by
    have hΓ_c1 : ContDiffOn ℝ 1 (frozenSkewOp F AStar τ) U :=
      hF_c1.sub (AStar.contDiff.contDiffOn.comp hF_c1 (Set.mapsTo_univ _ _) |>.const_smul τ)
    exact contDiffOn_id.sub (hΓ_c1.const_smul η)
  have hdT_cont : ContinuousAt (fderiv ℝ (frozenSkewStepOp F AStar η τ)) zStar :=
    (hT_c1.continuousOn_fderiv_of_isOpen hU le_rfl zStar hzStar).continuousAt
      (hU.mem_nhds hzStar)
  obtain ⟨δ₁, hδ₁, hU_ball⟩ := Metric.isOpen_iff.mp hU zStar hzStar
  obtain ⟨δ₂, hδ₂, hnorm_ev⟩ := Metric.eventually_nhds_iff.mp
    (hdT_cont.norm.eventually (gt_mem_nhds hσq))
  set R : ℝ := min δ₁ δ₂ / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt_δ₁ : R < δ₁ := by
    have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    dsimp [R]; linarith
  have hR_lt_δ₂ : R < δ₂ := by
    have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    dsimp [R]; linarith
  have hcb_sub : Metric.closedBall zStar R ⊆ U :=
    (Metric.closedBall_subset_ball hR_lt_δ₁).trans hU_ball
  have hderiv_bd : ∀ z ∈ Metric.closedBall zStar R,
      ‖fderiv ℝ (frozenSkewStepOp F AStar η τ) z‖ ≤ q := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    exact (hnorm_ev (lt_of_le_of_lt hz hR_lt_δ₂)).le
  have hlip : ∀ ⦃z v : H⦄, z ∈ Metric.closedBall zStar R → v ∈ Metric.closedBall zStar R →
      ‖frozenSkewStepOp F AStar η τ z - frozenSkewStepOp F AStar η τ v‖ ≤ q * ‖z - v‖ := by
    intro z v hz hv
    have hdiff_cb : ∀ u ∈ Metric.closedBall zStar R,
        DifferentiableAt ℝ (frozenSkewStepOp F AStar η τ) u := fun u hu ↦
      (hT_c1.differentiableOn one_ne_zero u (hcb_sub hu)).differentiableAt
        (hU.mem_nhds (hcb_sub hu))
    simpa only [dist_eq_norm] using
      Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_cb hderiv_bd
        (convex_closedBall zStar R) hv hz
  have hfix_zStar : frozenSkewStepOp F AStar η τ zStar = zStar := by
    simp [frozenSkewStepOp, frozenSkewOp, hFzStar]
  have hmaps : Set.MapsTo (frozenSkewStepOp F AStar η τ)
      (Metric.closedBall zStar R) (Metric.closedBall zStar R) := by
    intro z hz
    have hz' : ‖z - zStar‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖frozenSkewStepOp F AStar η τ z - zStar‖
        = ‖frozenSkewStepOp F AStar η τ z - frozenSkewStepOp F AStar η τ zStar‖ := by
            rw [hfix_zStar]
      _ ≤ q * ‖z - zStar‖ := hlip hz (Metric.mem_closedBall_self hR_pos.le)
      _ ≤ 1 * R := mul_le_mul hq1.le hz' (norm_nonneg _) zero_le_one
      _ = R := one_mul R
  exact ⟨R, q, hR_pos, hσq, hq1, hcb_sub, hmaps, hlip⟩

omit [CompleteSpace H] in
/-- **Theorem (`thm:frozen-skew-local-convergence-hilbert`, Linear Convergence)**: for every
initial point `v₀ ∈ Metric.closedBall z_* R`, the frozen-skew iterates `(T^*_{η,τ})^[k] v₀`
remain in `Metric.closedBall z_* R` and satisfy
`‖(T^*_{η,τ})^[k] v₀ - z_*‖ ≤ q ^ k * ‖v₀ - z_*‖`. -/
theorem frozenSkew_local_linear_convergence {U : Set H} (hU : IsOpen U)
    {F : H → H} {zStar : H} (hzStar : zStar ∈ U) (hFzStar : F zStar = 0)
    (hF_c1 : ContDiffOn ℝ 1 F U) (AStar : H →L[ℝ] H) (η τ : ℝ)
    (hσ : ‖fderiv ℝ (frozenSkewStepOp F AStar η τ) zStar‖ < 1) :
    ∃ (R q : ℝ), 0 < R ∧
      ‖fderiv ℝ (frozenSkewStepOp F AStar η τ) zStar‖ < q ∧ q < 1 ∧
      Metric.closedBall zStar R ⊆ U ∧
      ∀ v₀ ∈ Metric.closedBall zStar R,
        (∀ k : ℕ, ‖(frozenSkewStepOp F AStar η τ)^[k] v₀ - zStar‖ ≤ q ^ k * ‖v₀ - zStar‖) ∧
        Tendsto (fun k ↦ (frozenSkewStepOp F AStar η τ)^[k] v₀) atTop (𝓝 zStar) := by
  obtain ⟨R, q, hR_pos, hσq, hq1, hcb_sub, hmaps, hlip⟩ :=
    frozenSkew_local_contraction hU hzStar hFzStar hF_c1 AStar η τ hσ
  have hq0 : 0 ≤ q := le_trans (norm_nonneg _) hσq.le
  have hfix_zStar : frozenSkewStepOp F AStar η τ zStar = zStar := by
    simp [frozenSkewStepOp, frozenSkewOp, hFzStar]
  refine ⟨R, q, hR_pos, hσq, hq1, hcb_sub, fun v₀ hv₀ ↦ ?_⟩
  have hrate : ∀ k : ℕ, ‖(frozenSkewStepOp F AStar η τ)^[k] v₀ - zStar‖ ≤ q ^ k * ‖v₀ - zStar‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_mem : (frozenSkewStepOp F AStar η τ)^[k] v₀ ∈ Metric.closedBall zStar R :=
        hmaps.iterate k hv₀
      rw [Function.iterate_succ_apply']
      calc ‖frozenSkewStepOp F AStar η τ ((frozenSkewStepOp F AStar η τ)^[k] v₀) - zStar‖
          = ‖frozenSkewStepOp F AStar η τ ((frozenSkewStepOp F AStar η τ)^[k] v₀) -
              frozenSkewStepOp F AStar η τ zStar‖ := by rw [hfix_zStar]
        _ ≤ q * ‖(frozenSkewStepOp F AStar η τ)^[k] v₀ - zStar‖ :=
            hlip hk_mem (Metric.mem_closedBall_self hR_pos.le)
        _ ≤ q * (q ^ k * ‖v₀ - zStar‖) := by gcongr
        _ = q ^ (k + 1) * ‖v₀ - zStar‖ := by ring
  refine ⟨hrate, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hrate ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖v₀ - zStar‖

end FrozenSkewConvergence

end Papers.arxiv_2510_25716

