module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence analysis of linearized $\ell_q$ penalty methods for nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.08522v2, https://arxiv.org/abs/2503.08522.
   Original paper copyright (c) 2025 Lahcen El Bourkhissi, Ion Necoara, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_08522.AdaptiveRegularization
public import Papers.arxiv_2503_08522.AsymptoticConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharpness Counterexamples for Adaptive Regularization and Segment Smoothness

Standing-assumption-compliant $C^1$ counterexamples demonstrating the sharpness of the repaired
dimension scaling in `repairedBetaThreshold` and the segment-containment condition
`segment ℝ x_k x_{k+1} ⊆ S` (or `Convex ℝ S`) in one-step descent and post-step penalty gradient
bounds:

1. **Dimension scaling on convex domains for $m \ge 2$ and $q \in (1, 2)$**:
   `exists_counterexample_paperBetaThreshold_lemma3` constructs continuously differentiable ($C^1$)
   coercive problem data in dimension $n = m = 64$ at exponent $q = 65 / 64 \in (1, 2)$ on a
   **convex** compact line segment $S = [0, \frac{1}{100} u]$ satisfying all standing assumptions
   (`ContDiff ℝ 1`, `IsWellPosedProblem`, `HasCompactSublevels`, `HasLocalSmoothLICQOn`,
   `HasBoundedOnUnitViolation`), such that the global subproblem minimizer
   $x^* = \frac{1}{100} u \in S$ from $\bar{x} = 0 \in S$ at $\beta = 15 \ge
   \mathrm{paperBetaThreshold}$ strictly violates both one-step model majorization and quadratic
   penalty decrease.
2. **Segment containment for one-step descent on disconnected compact ball unions**:
   `exists_counterexample_nonconvex_compact_set_lemma3` constructs continuously differentiable
   ($C^1$) coercive polynomials in dimension $n = m = 1$ at $q = 2$ on the compact two-ball union
   $S = \overline{B}(0, 1/200) \cup \overline{B}(e_0, 1/200)$ satisfying all standing assumptions,
   such that at $\beta = 2 \ge \mathrm{repairedBetaThreshold}$ the global subproblem minimizer
   $x^* = e_0 \in \mathrm{int}(S)$ from $\bar{x} = 0 \in \mathrm{int}(S)$ strictly violates both
   one-step descent inequalities.
3. **Segment containment for post-step penalty gradient bounds on disconnected compact ball
   unions**: `exists_counterexample_nonconvex_compact_set_lemma4_2` constructs continuously
   differentiable ($C^1$) coercive polynomials in dimension $n = m = 1$ at $q = 2$ on the compact
   three-ball union $S = \overline{B}(0, 10^{-8}) \cup \overline{B}(\frac{1}{4} e_0, 10^{-8}) \cup
   \overline{B}(\frac{1}{2} e_0, 10^{-8})$ satisfying all Section 2 and Section 4 standing
   assumptions and a valid `IsQLPSequence` $(x_k, \beta_k)$ in $\mathrm{int}(S)$ whose first
   post-step iterate $x_1 = \frac{1}{2} e_0$ strictly exceeds the Taylor-remainder penalty gradient
   bound.

## Main declarations

- `Papers.arxiv_2503_08522.exists_counterexample_paperBetaThreshold_lemma3`.
- `Papers.arxiv_2503_08522.exists_counterexample_nonconvex_compact_set_lemma3`.
- `Papers.arxiv_2503_08522.exists_counterexample_nonconvex_compact_set_lemma4_2`.

## Source correspondence

Anchored to `TemplBULL.tex` (`arXiv:2503.08522v2`):
- Relation (10) (`\label{eq_assu}`, lines 402–404), Lemma 3.3 (`\label{lemma3}`, lines 407–411),
  and Appendix lines 1252–1269: `exists_counterexample_paperBetaThreshold_lemma3`,
  `exists_counterexample_nonconvex_compact_set_lemma3`.
- Lemma 4.2 (`\label{bounded_gradient}`, lines 501–509; Appendix line 1455):
  `exists_counterexample_nonconvex_compact_set_lemma4_2`.

## Formalization Notes

Provides the compiling counterexamples referenced in `README.md#formalization-notes` for
relation (10) / Lemma 3.3 and Lemma 4.2.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2503_08522

/-! ### 1. Convex-Set Counterexample to Unrepaired Dimension Scaling ($m \ge 2, q \in (1, 2)$) -/

section DimensionScalingCounterexample

private noncomputable def dimUnit : EuclideanSpace ℝ (Fin 64) :=
  WithLp.toLp 2 fun _ ↦ (1 / 8 : ℝ)

private noncomputable def dimCu : ℝ := (2 : ℝ) ^ (189 / 64 : ℝ)

private noncomputable def dimLinCoef : ℝ := dimCu / 1000 + 3 / 20

private noncomputable def dimObj (x : EuclideanSpace ℝ (Fin 64)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 - dimLinCoef * ⟪dimUnit, x⟫_ℝ

private noncomputable def dimPoly (t : ℝ) : ℝ := 99999 / 100000 + t ^ 2 - (1 / 10 : ℝ) * t ^ 3

private noncomputable def dimCon (x : EuclideanSpace ℝ (Fin 64)) :
    EuclideanSpace ℝ (Fin 64) :=
  (1 / 1000 : ℝ) • x + dimPoly ⟪dimUnit, x⟫_ℝ • dimUnit

private noncomputable def dimLU : EuclideanSpace ℝ (Fin 64) →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ _ dimUnit

private noncomputable def dimOutU : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 64) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dimUnit

private noncomputable def dimXStar : EuclideanSpace ℝ (Fin 64) := (1 / 100 : ℝ) • dimUnit

private noncomputable def dimSeg : Set (EuclideanSpace ℝ (Fin 64)) := segment ℝ 0 dimXStar

private lemma dimUnit_props :
    ‖dimUnit‖ = 1 ∧ ⟪dimUnit, dimUnit⟫_ℝ = 1 ∧
      73 / 10 ≤ dimCu ∧ dimCu ≤ 8 ∧
      lqNormPow (65 / 64) dimUnit = dimCu ∧
      signedPowVec (65 / 64 - 1) dimUnit = dimCu • dimUnit := by
  have hinner : ⟪dimUnit, dimUnit⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [dimUnit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hnorm : ‖dimUnit‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hinner, Real.sqrt_one]
  have hcu_lb : 73 / 10 ≤ dimCu := by
    have hpow : (73 / 10 : ℝ) ^ (8 : ℝ) ≤ (2 : ℝ) ^ (23 : ℝ) := by norm_num
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul zero_le_two] at h1
    have h2 : (73 / 10 : ℝ) ≤ (2 : ℝ) ^ (23 / 8 : ℝ) := by convert h1 using 2 <;> norm_num
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  have hcu_ub : dimCu ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (189 / 64 : ℝ) ≤ 3)).trans_eq
      (by norm_num)
  have hrpow_q : (1 / 8 : ℝ) ^ (65 / 64 : ℝ) = (2 : ℝ) ^ (-195 / 64 : ℝ) := by
    rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hrpow_q1 : (1 / 8 : ℝ) ^ (65 / 64 - 1 : ℝ) = dimCu * (1 / 8) := by
    dsimp only [dimCu]
    rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos]
    norm_num
  have hlq : lqNormPow (65 / 64) dimUnit = dimCu := by
    rw [lqNormPow_apply]
    simp only [dimUnit, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), hrpow_q, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    dsimp only [dimCu]
    rw [show ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    norm_num
  refine ⟨hnorm, hinner, hcu_lb, hcu_ub, hlq, WithLp.ofLp_injective 2 (funext fun _ ↦ ?_)⟩
  simp only [signedPowVec_ofLp_apply, signedPowScalar_apply, dimUnit, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), hrpow_q1, one_mul]

private lemma dimObj_props :
    ContDiff ℝ 1 dimObj ∧ HasCompactSublevels dimObj ∧ -1 ≤ objInf dimObj ∧
      ∀ x, HasGradientAt dimObj (x - dimLinCoef • dimUnit) x := by
  obtain ⟨hu_norm, _, hcu_lb, hcu_ub, _, _⟩ := dimUnit_props
  have hfeq : dimObj = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - dimLinCoef * dimLU x := rfl
  have hgrad : ∀ x, HasGradientAt dimObj (x - dimLinCoef • dimUnit) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, hfeq]
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).sub
      (dimLU.hasFDerivAt.const_mul dimLinCoef)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [dimLU, sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      smul_eq_mul]
    ring
  have hcd : ContDiff ℝ 1 dimObj := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasGradientAt_iff_hasFDerivAt.mp (hgrad x)).differentiableAt, ?_⟩
    have hfderiv : fderiv ℝ dimObj = fun x ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 64)) (x - dimLinCoef • dimUnit) :=
      funext fun x ↦ (hasGradientAt_iff_hasFDerivAt.mp (hgrad x)).fderiv
    rw [hfderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 64))).continuous.comp
      (continuous_id.sub continuous_const)
  have hcoef_pos : 0 < dimLinCoef := by dsimp only [dimLinCoef]; linarith
  have hcoef_ub : dimLinCoef ≤ 1 / 5 := by dsimp only [dimLinCoef]; linarith
  have hcomplete : ∀ x,
      dimObj x = (1 / 2 : ℝ) * ‖x - dimLinCoef • dimUnit‖ ^ 2 - dimLinCoef ^ 2 / 2 := by
    intro x; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu_norm,
      Real.norm_of_nonneg hcoef_pos.le, mul_one, ← real_inner_comm x dimUnit]
    dsimp only [dimObj]; ring
  have hlb : ∀ x, -1 ≤ dimObj x := fun x ↦ by
    rw [hcomplete x]
    nlinarith [sq_nonneg ‖x - dimLinCoef • dimUnit‖]
  have hsub : HasCompactSublevels dimObj := fun α ↦ by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hcd.continuous) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 α + 10, fun x hx ↦ ?_⟩
    have hle : dimObj x ≤ max 0 α := le_trans hx (le_max_right 0 α)
    rw [hcomplete x] at hle
    have htri : ‖x‖ ≤ ‖x - dimLinCoef • dimUnit‖ + dimLinCoef := by
      calc ‖x‖ = ‖(x - dimLinCoef • dimUnit) + dimLinCoef • dimUnit‖ := by congr 1; abel
        _ ≤ ‖x - dimLinCoef • dimUnit‖ + ‖dimLinCoef • dimUnit‖ := norm_add_le _ _
        _ = ‖x - dimLinCoef • dimUnit‖ + dimLinCoef := by
            rw [norm_smul, hu_norm, Real.norm_of_nonneg hcoef_pos.le, mul_one]
    nlinarith [le_max_left (0 : ℝ) α, norm_nonneg (x - dimLinCoef • dimUnit)]
  exact ⟨hcd, hsub,
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hlb x), hgrad⟩

private lemma dimCon_hasFDerivAt (x : EuclideanSpace ℝ (Fin 64)) :
    HasFDerivAt dimCon
      ((1 / 1000 : ℝ) • ContinuousLinearMap.id ℝ _ +
        (2 * dimLU x - (3 / 10 : ℝ) * dimLU x ^ 2) • dimOutU.comp dimLU) x := by
  have hpoly : HasDerivAt dimPoly (2 * dimLU x - (3 / 10 : ℝ) * dimLU x ^ 2) (dimLU x) := by
    have hp := ((hasDerivAt_const (dimLU x) (99999 / 100000 : ℝ)).add
      ((hasDerivAt_id (dimLU x)).pow 2)).sub
      (((hasDerivAt_id (dimLU x)).pow 3).const_mul (1 / 10 : ℝ))
    convert hp using 1
    · ext t; dsimp [dimPoly]
    · simp; ring
  have hEq : dimCon = fun y ↦ (1 / 1000 : ℝ) • y + dimOutU (dimPoly (dimLU y)) := rfl
  rw [hEq]
  refine (((hasFDerivAt_id x).const_smul (1 / 1000 : ℝ)).add
    (dimOutU.hasFDerivAt.comp x (hpoly.comp_hasFDerivAt x dimLU.hasFDerivAt))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [dimOutU, dimLU, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_apply_eq_self,
    smul_eq_mul, smul_smul, mul_comm]

private lemma contDiff_dimCon : ContDiff ℝ 1 dimCon := by
  have hpoly : ContDiff ℝ 1 dimPoly :=
    (contDiff_const.add (contDiff_id.pow 2)).sub (contDiff_const.mul (contDiff_id.pow 3))
  change ContDiff ℝ 1 (fun x ↦ (1 / 1000 : ℝ) • x + dimOutU (dimPoly (dimLU x)))
  exact ((contDiff_const (c := (1 / 1000 : ℝ))).smul contDiff_id).add
    (dimOutU.contDiff.comp (hpoly.comp dimLU.contDiff))

private lemma abs_le_twenty_of_dimPoly_sq_le_one {t : ℝ}
    (ht_poly : ((1 / 1000 : ℝ) * t + dimPoly t) ^ 2 ≤ 1) : |t| ≤ 20 := by
  by_contra hgt; push Not at hgt
  dsimp only [dimPoly] at ht_poly
  rcases le_or_gt 0 t with htnn | htneg
  · rw [abs_of_nonneg htnn] at hgt
    have : (1 / 1000 : ℝ) * t + (99999 / 100000 + t ^ 2 - (1 / 10 : ℝ) * t ^ 3) < -1 := by
      nlinarith [sq_nonneg (t - 20)]
    nlinarith
  · rw [abs_of_neg htneg] at hgt
    have : 1 < (1 / 1000 : ℝ) * t + (99999 / 100000 + t ^ 2 - (1 / 10 : ℝ) * t ^ 3) := by
      nlinarith [sq_nonneg (t + 20)]
    nlinarith

private lemma hasBoundedOnUnitViolation_dim : HasBoundedOnUnitViolation dimObj dimCon := by
  obtain ⟨hu_norm, hu_inner, hcu_lb, hcu_ub, _, _⟩ := dimUnit_props
  have hcoef_pos : 0 < dimLinCoef := by dsimp only [dimLinCoef]; linarith
  have hcoef_ub : dimLinCoef ≤ 1 / 5 := by dsimp only [dimLinCoef]; linarith
  refine ⟨501000, (boundedOnUnitViolation_iff _ _ _).mpr fun x hx ↦ ?_⟩
  set t : ℝ := ⟪dimUnit, x⟫_ℝ with ht_def
  set w : EuclideanSpace ℝ (Fin 64) := x - t • dimUnit with hw_def
  have hw_orth : ⟪w, dimUnit⟫_ℝ = 0 := by
    rw [hw_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      ← real_inner_comm x dimUnit, ← ht_def, hu_inner, mul_one, sub_self]
  have hsplit : dimCon x = (1 / 1000 : ℝ) • w + ((1 / 1000 : ℝ) * t + dimPoly t) • dimUnit := by
    rw [dimCon, ← ht_def, hw_def, smul_sub, smul_smul, add_smul]; abel
  have horth2 : ⟪(1 / 1000 : ℝ) • w, ((1 / 1000 : ℝ) * t + dimPoly t) • dimUnit⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, hw_orth, mul_zero, mul_zero]
  have hpyth : ‖dimCon x‖ ^ 2 =
      (1 / 1000 : ℝ) ^ 2 * ‖w‖ ^ 2 + ((1 / 1000 : ℝ) * t + dimPoly t) ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth2, mul_zero, add_zero, norm_smul, norm_smul, hu_norm,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
    norm_num
  have hnsq : ‖dimCon x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (dimCon x)]
  have hw_sq : ‖w‖ ^ 2 ≤ 1000000 := by
    nlinarith [sq_nonneg ((1 / 1000 : ℝ) * t + dimPoly t)]
  have ht_poly : ((1 / 1000 : ℝ) * t + dimPoly t) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
  have ht_abs := abs_le_twenty_of_dimPoly_sq_le_one ht_poly
  have hx_orth : ‖x‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
    have hx_eq : x = w + t • dimUnit := by rw [hw_def, sub_add_cancel]
    conv_lhs => rw [hx_eq]
    rw [norm_add_sq_real, inner_smul_right, hw_orth, mul_zero, mul_zero, add_zero, norm_smul,
      hu_norm, Real.norm_eq_abs, mul_one, sq_abs]
  rw [dimObj, ← ht_def]
  nlinarith [(abs_le.mp ht_abs).1, (abs_le.mp ht_abs).2]

private lemma hasLocalSmoothLICQOn_dim : HasLocalSmoothLICQOn dimObj dimCon dimSeg 1 1 1 2 := by
  obtain ⟨hu_norm, hu_inner, hcu_lb, hcu_ub, _, _⟩ := dimUnit_props
  obtain ⟨_, _, _, hf_grad⟩ := dimObj_props
  have hcoef_pos : 0 < dimLinCoef := by dsimp only [dimLinCoef]; linarith
  have hcoef_ub : dimLinCoef ≤ 1 / 5 := by dsimp only [dimLinCoef]; linarith
  have hF_diff : Differentiable ℝ dimCon := fun x ↦ (dimCon_hasFDerivAt x).differentiableAt
  have hS_form : ∀ z ∈ dimSeg, ∃ s ∈ Set.Icc (0 : ℝ) (1 / 100), z = s • dimUnit := fun z hz ↦ by
    rw [dimSeg, segment_eq_image] at hz; obtain ⟨θ, hθ, rfl⟩ := hz
    exact ⟨θ / 100, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      by simp [dimXStar, smul_smul]; ring_nf⟩
  have hrank1_norm : ‖dimOutU.comp dimLU‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp only [dimOutU, dimLU, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        InnerProductSpace.toDual_apply_apply, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
        one_mul]
      exact (abs_real_inner_le_norm dimUnit v).trans_eq (by rw [hu_norm, one_mul])
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨s, hs, rfl⟩ := hS_form x hx
    rw [(hf_grad _).gradient, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro x _ y _
    rw [(hf_grad x).gradient, (hf_grad y).gradient, sub_sub_sub_cancel_right, one_mul]
  · intro x hx; obtain ⟨s, hs, rfl⟩ := hS_form x hx
    rw [(dimCon_hasFDerivAt _).fderiv]
    have hlUs : dimLU (s • dimUnit) = s := by
      simp [dimLU, InnerProductSpace.toDual_apply_apply, hu_norm]
    have hcd : |2 * s - (3 / 10 : ℝ) * s ^ 2| ≤ 1 / 50 :=
      abs_le.mpr ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    calc ‖(1 / 1000 : ℝ) • ContinuousLinearMap.id ℝ _ +
            (2 * dimLU (s • dimUnit) - (3 / 10 : ℝ) * dimLU (s • dimUnit) ^ 2) •
              dimOutU.comp dimLU‖
        ≤ ‖(1 / 1000 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 64))‖ +
            |2 * s - (3 / 10 : ℝ) * s ^ 2| * ‖dimOutU.comp dimLU‖ :=
          (norm_add_le _ _).trans
            (add_le_add_right (by rw [hlUs, norm_smul, Real.norm_eq_abs]) _)
      _ ≤ 1 / 1000 + (1 / 50) * 1 := add_le_add
          (by rw [norm_smul, ContinuousLinearMap.norm_id]; norm_num)
          (mul_le_mul hcd hrank1_norm (norm_nonneg _) (by norm_num))
      _ ≤ 1 := by norm_num
  · intro x hx y hy
    obtain ⟨s₁, hs₁, rfl⟩ := hS_form x hx; obtain ⟨s₂, hs₂, rfl⟩ := hS_form y hy
    rw [(dimCon_hasFDerivAt _).fderiv, (dimCon_hasFDerivAt _).fderiv, add_sub_add_left_eq_sub,
      ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hl₁ : dimLU (s₁ • dimUnit) = s₁ := by
      simp [dimLU, InnerProductSpace.toDual_apply_apply, hu_norm]
    have hl₂ : dimLU (s₂ • dimUnit) = s₂ := by
      simp [dimLU, InnerProductSpace.toDual_apply_apply, hu_norm]
    rw [hl₁, hl₂, ← sub_smul, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
      show 2 * s₁ - (3 / 10 : ℝ) * s₁ ^ 2 - (2 * s₂ - (3 / 10 : ℝ) * s₂ ^ 2) =
        (2 - (3 / 10 : ℝ) * (s₁ + s₂)) * (s₁ - s₂) by ring, abs_mul]
    have hfac : |2 - (3 / 10 : ℝ) * (s₁ + s₂)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hs₁.2, hs₂.2], by linarith [hs₁.1, hs₂.1]⟩
    calc |2 - (3 / 10 : ℝ) * (s₁ + s₂)| * |s₁ - s₂| * ‖dimOutU.comp dimLU‖
        ≤ (2 * |s₁ - s₂|) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hfac (abs_nonneg _))
          hrank1_norm (norm_nonneg _) (by positivity)
      _ = 2 * |s₁ - s₂| := mul_one _
  · intro x hx; obtain ⟨s, hs, rfl⟩ := hS_form x hx
    rw [hasLICQ_toNonlinearProgram_iff_injective_adjoint dimObj (hF_diff _)]
    intro u₁ u₂ heq
    have h0 : (fderiv ℝ dimCon (s • dimUnit)).adjoint (u₁ - u₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hin := congrArg (fun z ↦ ⟪z, u₁ - u₂⟫_ℝ) h0
    simp only [dimOutU, dimLU, inner_zero_left, ContinuousLinearMap.adjoint_inner_left,
      (dimCon_hasFDerivAt _).fderiv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, InnerProductSpace.toDual_apply_apply] at hin
    have hlUs : ⟪dimUnit, s • dimUnit⟫_ℝ = s := by rw [inner_smul_right, hu_inner, mul_one]
    rw [hlUs, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm _ dimUnit] at hin
    have hcs :
        0 ≤ (2 * s - (3 / 10 : ℝ) * s ^ 2) * (⟪u₁ - u₂, dimUnit⟫_ℝ * ⟪u₁ - u₂, dimUnit⟫_ℝ) :=
      mul_nonneg (by nlinarith [hs.1, hs.2]) (mul_self_nonneg _)
    have hsq0 : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsq0 (sq_nonneg _))))

/-- Convex-set counterexample showing that the unrepaired dimension exponent in
`paperBetaThreshold` is insufficient when $m \ge 2$ and $q \in (1, 2)$: in dimension
$n = m = 64$ at $q = 65 / 64$ on a convex compact segment $S$, all standing assumptions
(`ContDiff ℝ 1`, `IsWellPosedProblem`, `HasCompactSublevels`, `HasLocalSmoothLICQOn`,
`HasBoundedOnUnitViolation`) hold, yet at the global subproblem minimizer $x^* \in S$ from
$\bar{x} = 0 \in S$ with $\beta = 15 \ge \mathrm{paperBetaThreshold}$, both quadratic model
majorization and quadratic penalty decrease fail strictly. -/
theorem exists_counterexample_paperBetaThreshold_lemma3 :
    ∃ (f : EuclideanSpace ℝ (Fin 64) → ℝ)
      (F : EuclideanSpace ℝ (Fin 64) → EuclideanSpace ℝ (Fin 64))
      (S : Set (EuclideanSpace ℝ (Fin 64)))
      (xBar xStar : EuclideanSpace ℝ (Fin 64)),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧
      IsCompact S ∧ Convex ℝ S ∧ xBar ∈ S ∧ xStar ∈ S ∧
      IsWellPosedProblem f F ∧ HasCompactSublevels f ∧
      HasLocalSmoothLICQOn f F S 1 1 1 2 ∧
      HasBoundedOnUnitViolation f F ∧
      paperBetaThreshold 64 (65 / 64) 1 1 2
        (penaltyFun f F (65 / 64) 1 xBar - objInf f) ≤ 15 ∧
      IsMinOn (subproblemObj f F (65 / 64) 1 xBar 15) Set.univ xStar ∧
      linPenaltyModel f F (65 / 64) 1 xStar xBar + (15 / 2) * ‖xStar - xBar‖ ^ 2 <
        penaltyFun f F (65 / 64) 1 xStar ∧
      penaltyFun f F (65 / 64) 1 xBar - (15 / 2) * ‖xStar - xBar‖ ^ 2 <
        penaltyFun f F (65 / 64) 1 xStar := by
  obtain ⟨hu_norm, hu_inner, hcu_lb, hcu_ub, hu_lq, hu_sp⟩ := dimUnit_props
  obtain ⟨hf_cd, hf_sub, hf_inf, hf_grad⟩ := dimObj_props
  have hfeas : (feasibleSet dimCon).Nonempty := by
    let g : ℝ → ℝ := fun t ↦ (1 / 1000 : ℝ) * t + dimPoly t
    have hg_cont : ContinuousOn g (Set.Icc 0 12) := by dsimp only [g, dimPoly]; fun_prop
    have hg_mem : (0 : ℝ) ∈ Set.Icc (g 12) (g 0) :=
      ⟨by norm_num [g, dimPoly], by norm_num [g, dimPoly]⟩
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 12) hg_cont hg_mem
    refine ⟨t₀ • dimUnit, (mem_feasibleSet_iff dimCon).mpr ?_⟩
    simp only [dimCon, inner_smul_right, hu_inner, mul_one]
    rw [smul_smul, ← add_smul, show (1 / 1000 : ℝ) * t₀ + dimPoly t₀ = 0 from ht₀, zero_smul]
  have hwp : IsWellPosedProblem dimObj dimCon :=
    ⟨hfeas, (bddBelow_range_of_hasCompactSublevels hf_sub).mono (Set.image_subset_range _ _)⟩
  have hpen0_le : penaltyFun dimObj dimCon (65 / 64) 1 0 ≤ 8 := by
    have h0 : dimCon 0 = (99999 / 100000 : ℝ) • dimUnit := by simp [dimCon, dimPoly]
    have hr1 : |(99999 / 100000 : ℝ)| ^ (65 / 64 : ℝ) ≤ 1 := by
      rw [abs_of_pos (by norm_num)]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    rw [penaltyFun_apply, h0, lqNormPow_smul, hu_lq, show dimObj 0 = 0 by simp [dimObj]]
    nlinarith
  have hthr : paperBetaThreshold 64 (65 / 64) 1 1 2
      (penaltyFun dimObj dimCon (65 / 64) 1 0 - objInf dimObj) ≤ 15 := by
    have hgap_nn : 0 ≤ penaltyFun dimObj dimCon (65 / 64) 1 0 - objInf dimObj :=
      sub_nonneg.mpr ((objInf_le hf_sub 0).trans
        (le_penaltyFun dimObj dimCon 0 zero_le_one (by norm_num)))
    have hgap_le : penaltyFun dimObj dimCon (65 / 64) 1 0 - objInf dimObj ≤ 9 := by linarith
    refine (paperBetaThreshold_mono_gap 64 ⟨by norm_num, by norm_num⟩ zero_le_one
      (by norm_num) hgap_nn hgap_le).trans ?_
    rw [paperBetaThreshold_apply]
    have h3_le : (3 : ℝ) ≤ (2 : ℝ) ^ (13 / 8 : ℝ) := by
      have hp : (3 : ℝ) ^ (8 : ℝ) ≤ (2 : ℝ) ^ (13 : ℝ) := by norm_num
      have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul zero_le_two] at h1
      convert h1 using 2 <;> norm_num
    have hm_le : (64 : ℝ) ^ ((2 - (65 / 64 : ℝ)) * (65 / 64 - 1) / (2 * (65 / 64))) ≤
        (2 : ℝ) ^ (1 / 16 : ℝ) := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hbase_le : 3 * (64 : ℝ) ^ ((2 - (65 / 64 : ℝ)) * (65 / 64 - 1) / (2 * (65 / 64))) *
        (2 : ℝ) ^ (2 - (65 / 64 : ℝ)) ≤ (2 : ℝ) ^ (171 / 64 : ℝ) := by
      have h2_pow : (2 : ℝ) ^ (2 - (65 / 64 : ℝ)) = (2 : ℝ) ^ (63 / 64 : ℝ) := by norm_num
      calc 3 * (64 : ℝ) ^ ((2 - (65 / 64 : ℝ)) * (65 / 64 - 1) / (2 * (65 / 64))) *
            (2 : ℝ) ^ (2 - (65 / 64 : ℝ))
          ≤ (2 : ℝ) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ (1 / 16 : ℝ) * (2 : ℝ) ^ (63 / 64 : ℝ) := by
            rw [h2_pow]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul h3_le hm_le (by positivity) (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (171 / 64 : ℝ) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
    have hp1 : (3 * (64 : ℝ) ^ ((2 - (65 / 64 : ℝ)) * (65 / 64 - 1) / (2 * (65 / 64))) *
        (2 : ℝ) ^ (2 - (65 / 64 : ℝ))) ^ (1 / (65 / 64 : ℝ)) ≤ (2 : ℝ) ^ (171 / 65 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul zero_le_two]; norm_num
    have hp2 : (65 / 64 : ℝ) ^ (((65 / 64 : ℝ) - 1) / (65 / 64)) ≤ (2 : ℝ) ^ (1 / 65 : ℝ) := by
      simpa only [show ((65 / 64 : ℝ) - 1) / (65 / 64) = 1 / 65 by norm_num] using
        Real.rpow_le_rpow (by norm_num) (by norm_num : (65 / 64 : ℝ) ≤ 2) (by norm_num)
    have hp3 : (9 : ℝ) ^ (((65 / 64 : ℝ) - 1) / (65 / 64)) ≤ (2 : ℝ) ^ (4 / 65 : ℝ) := by
      have h9 : (9 : ℝ) ^ (1 / 65 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 65 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      rw [← Real.rpow_mul zero_le_two] at h9
      simpa only [show ((65 / 64 : ℝ) - 1) / (65 / 64) = 1 / 65 by norm_num,
        show (4 : ℝ) * (1 / 65 : ℝ) = 4 / 65 by norm_num] using h9
    have h2_14 : (2 : ℝ) ^ (241 / 65 : ℝ) ≤ 14 := by
      have hle_exp : (2 : ℝ) ^ (241 / 65 : ℝ) ≤ (2 : ℝ) ^ (15 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have hp14 : (2 : ℝ) ^ (15 : ℝ) ≤ (14 : ℝ) ^ (4 : ℝ) := by norm_num
      have h1 := Real.rpow_le_rpow (by positivity) hp14 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by norm_num)] at h1
      exact hle_exp.trans (by convert h1 using 2 <;> norm_num)
    rw [Real.one_rpow]
    have hmul1 : (3 * (64 : ℝ) ^ ((2 - (65 / 64 : ℝ)) * (65 / 64 - 1) / (2 * (65 / 64))) *
          (2 : ℝ) ^ (2 - (65 / 64 : ℝ))) ^ (1 / (65 / 64 : ℝ)) *
        (65 / 64 : ℝ) ^ (((65 / 64 : ℝ) - 1) / (65 / 64)) ≤
        (2 : ℝ) ^ (171 / 65 : ℝ) * (2 : ℝ) ^ (1 / 65 : ℝ) :=
      mul_le_mul hp1 hp2 (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmul1 zero_le_one) zero_le_two
    have hmul3 := mul_le_mul hmul2 hp3 (by positivity) (by positivity)
    have hpow_eq : (2 : ℝ) ^ (171 / 65 : ℝ) * (2 : ℝ) ^ (1 / 65 : ℝ) * 1 * 2 *
        (2 : ℝ) ^ (4 / 65 : ℝ) = (2 : ℝ) ^ (241 / 65 : ℝ) := by
      calc (2 : ℝ) ^ (171 / 65 : ℝ) * (2 : ℝ) ^ (1 / 65 : ℝ) * 1 * 2 * (2 : ℝ) ^ (4 / 65 : ℝ)
          = (2 : ℝ) ^ (171 / 65 : ℝ) * (2 : ℝ) ^ (1 / 65 : ℝ) * (2 : ℝ) ^ (1 : ℝ) *
              (2 : ℝ) ^ (4 / 65 : ℝ) := by rw [Real.rpow_one]; ring
        _ = (2 : ℝ) ^ (241 / 65 : ℝ) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            norm_num
    linarith
  have hlinCon_star : linCon dimCon dimXStar 0 = dimUnit := by
    rw [linCon_apply, (dimCon_hasFDerivAt 0).fderiv, sub_zero, map_zero dimLU]
    simp only [dimCon, dimPoly, dimXStar, smul_zero, inner_zero_right]
    norm_num; rw [smul_smul, ← add_smul]; norm_num
  have hmin : IsMinOn (subproblemObj dimObj dimCon (65 / 64) 1 0 15) Set.univ dimXStar := by
    rw [isMinOn_subproblemObj_iff_gradient_eq_zero dimObj dimCon (by norm_num) zero_le_one
      (by norm_num) 0 dimXStar,
      gradient_subproblemObj dimObj dimCon (by norm_num) 1 0 15 dimXStar,
      (hf_grad 0).gradient, (dimCon_hasFDerivAt 0).fderiv, hlinCon_star, hu_sp, sub_zero,
      map_zero dimLU]
    norm_num [ContinuousLinearMap.adjoint_id, dimXStar]
    rw [← neg_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
    have hc0 : -dimLinCoef + dimCu * (1 / 1000) + 15 * (1 / 100) = 0 := by
      dsimp only [dimLinCoef]; ring
    rw [hc0, zero_smul]
  have hxStar_norm : ‖dimXStar‖ = 1 / 100 := by
    rw [dimXStar, norm_smul, hu_norm, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hF_star : dimCon dimXStar = (10000999 / 10000000 : ℝ) • dimUnit := by
    simp only [dimCon, dimPoly, dimXStar, inner_smul_right, hu_inner, mul_one, smul_smul,
      ← add_smul]
    norm_num
  have hpen_star_ge :
      (1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 2 - dimLinCoef * (1 / 100) +
        (64 / 65 : ℝ) * dimCu + (999 / 10000000 : ℝ) * dimCu ≤
        penaltyFun dimObj dimCon (65 / 64) 1 dimXStar := by
    have hsupp := lqNormPow_div_ge_add_inner (by norm_num : (1 : ℝ) < 65 / 64)
      (dimCon dimXStar) dimUnit
    have hsub_u :
        (10000999 / 10000000 : ℝ) • dimUnit - dimUnit = (999 / 10000000 : ℝ) • dimUnit := by
      calc (10000999 / 10000000 : ℝ) • dimUnit - dimUnit
          = (10000999 / 10000000 : ℝ) • dimUnit - (1 : ℝ) • dimUnit := by rw [one_smul]
        _ = (999 / 10000000 : ℝ) • dimUnit := by rw [← sub_smul]; norm_num
    rw [hF_star, hu_sp, hu_lq, hsub_u,
      real_inner_smul_left, real_inner_smul_right, hu_inner] at hsupp
    have hf_star : dimObj dimXStar =
        (1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 2 - dimLinCoef * (1 / 100) := by
      rw [dimObj, hxStar_norm, dimXStar, inner_smul_right, hu_inner, mul_one]
    rw [penaltyFun_apply, hF_star, hf_star]
    linarith
  have hmod_val :
      linPenaltyModel dimObj dimCon (65 / 64) 1 dimXStar 0 + (15 / 2) * ‖dimXStar - 0‖ ^ 2 =
        -dimLinCoef * (1 / 100) + (64 / 65 : ℝ) * dimCu + (15 / 2) * (1 / 100 : ℝ) ^ 2 := by
    rw [linPenaltyModel_apply, linObj_apply, (hf_grad 0).gradient, hlinCon_star, hu_lq,
      sub_zero, hxStar_norm, show dimObj 0 = 0 by simp [dimObj]]
    rw [dimXStar, zero_sub, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, hu_inner]
    ring
  have hpen0_sub : penaltyFun dimObj dimCon (65 / 64) 1 0 - (15 / 2) * ‖dimXStar - 0‖ ^ 2 ≤
      (64 / 65 : ℝ) * (99999 / 100000 : ℝ) * dimCu - (15 / 2) * (1 / 100 : ℝ) ^ 2 := by
    have h0 : dimCon 0 = (99999 / 100000 : ℝ) • dimUnit := by simp [dimCon, dimPoly]
    have hr : |(99999 / 100000 : ℝ)| ^ (65 / 64 : ℝ) ≤ 99999 / 100000 := by
      rw [abs_of_pos (by norm_num), show (65 / 64 : ℝ) = 1 + 1 / 64 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
      exact mul_le_of_le_one_right (by norm_num)
        (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))
    rw [penaltyFun_apply, h0, lqNormPow_smul, hu_lq, show dimObj 0 = 0 by simp [dimObj],
      sub_zero, hxStar_norm]
    nlinarith
  have hS_comp : IsCompact dimSeg := by
    rw [dimSeg, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  refine ⟨dimObj, dimCon, dimSeg, 0, dimXStar, hf_cd, contDiff_dimCon, hS_comp,
    convex_segment 0 dimXStar, left_mem_segment ℝ 0 dimXStar, right_mem_segment ℝ 0 dimXStar,
    hwp, hf_sub, hasLocalSmoothLICQOn_dim, hasBoundedOnUnitViolation_dim, hthr, hmin, ?_, ?_⟩
  · linarith
  · dsimp only [dimLinCoef] at hpen_star_ge
    linarith

end DimensionScalingCounterexample

/-! ### 2. One-Dimensional Coordinate Helpers for Ball-Union Counterexamples -/

section OneDimHelpers

private noncomputable def cexCoord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ _ (EuclideanSpace.single 0 1)

private noncomputable def cexSingle : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)

private lemma cexCoord_apply (x : EuclideanSpace ℝ (Fin 1)) : cexCoord x = x.ofLp 0 := by
  change ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ = x.ofLp 0
  rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]

private lemma cexSingle_apply (t : ℝ) : cexSingle t = EuclideanSpace.single 0 t := by
  ext i; fin_cases i; simp [cexSingle]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma hasGradientAt_of_hasDerivAt_fin1 {φ : ℝ → ℝ} {d : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hφ : HasDerivAt φ d (x.ofLp 0)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y.ofLp 0))
      (EuclideanSpace.single 0 d) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y.ofLp 0)) = fun y ↦ φ (cexCoord y) :=
    funext fun y ↦ by rw [cexCoord_apply]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  have hφ' : HasDerivAt φ d (cexCoord x) := by rwa [cexCoord_apply]
  refine (hφ'.comp_hasFDerivAt x cexCoord.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, cexCoord_apply, mul_comm]

private lemma hasFDerivAt_of_hasDerivAt_fin1 {φ : ℝ → ℝ} {d : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hφ : HasDerivAt φ d (x.ofLp 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (φ (y.ofLp 0)))
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (φ (y.ofLp 0))) =
      fun y ↦ cexSingle (φ (cexCoord y)) :=
    funext fun y ↦ by rw [cexCoord_apply, cexSingle_apply]
  rw [heq]
  have hφ' : HasDerivAt φ d (cexCoord x) := by rwa [cexCoord_apply]
  refine (cexSingle.hasFDerivAt.comp x
    (hφ'.comp_hasFDerivAt x cexCoord.hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; fin_cases i; simp [cexSingle, cexCoord_apply, smul_eq_mul, mul_comm]

end OneDimHelpers

/-! ### 3. Two-Ball Compact-Set Counterexample to One-Step Descent Without Segment Guard -/

section DisconnectedDescentCounterexample

private noncomputable def cex3ObjPoly (t : ℝ) : ℝ := (1 / 2 : ℝ) * t ^ 2 + 7 * t

private noncomputable def cex3ConPoly (t : ℝ) : ℝ :=
  -10 + t - (252 * t ^ 5 - 840 * t ^ 6 + 1080 * t ^ 7 - 630 * t ^ 8 + 140 * t ^ 9)

private noncomputable def cex3ConDeriv (t : ℝ) : ℝ := 1 - 1260 * (t * (1 - t)) ^ 4

private noncomputable def cex3Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := cex3ObjPoly (x.ofLp 0)

private noncomputable def cex3Con (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (cex3ConPoly (x.ofLp 0))

private noncomputable def cex3Set : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedBall 0 (1 / 200) ∪ closedBall (EuclideanSpace.single 0 1) (1 / 200)

private lemma cex3Obj_props :
    ContDiff ℝ 1 cex3Obj ∧ HasCompactSublevels cex3Obj ∧ -49 / 2 ≤ objInf cex3Obj ∧
      ∀ x, HasGradientAt cex3Obj (EuclideanSpace.single 0 (x.ofLp 0 + 7)) x := by
  have hpoly_cd : ContDiff ℝ 1 cex3ObjPoly :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)
  have hcd : ContDiff ℝ 1 cex3Obj := by
    have heq : cex3Obj = fun x ↦ cex3ObjPoly (cexCoord x) :=
      funext fun x ↦ by simp [cex3Obj, cexCoord_apply]
    exact heq ▸ hpoly_cd.comp cexCoord.contDiff
  have hgrad : ∀ x, HasGradientAt cex3Obj (EuclideanSpace.single 0 (x.ofLp 0 + 7)) x := fun x ↦ by
    refine hasGradientAt_of_hasDerivAt_fin1 ?_
    have hd := (((hasDerivAt_id (x.ofLp 0)).pow 2).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_id (x.ofLp 0)).const_mul 7)
    convert hd using 1
    · ext t; simp [cex3ObjPoly]
    · simp
  have hsq : ∀ t : ℝ, cex3ObjPoly t = (1 / 2 : ℝ) * (t + 7) ^ 2 - 49 / 2 := fun t ↦ by
    dsimp only [cex3ObjPoly]; ring
  have hlb : ∀ x, -49 / 2 ≤ cex3Obj x := fun x ↦ by
    dsimp only [cex3Obj]; rw [hsq]; nlinarith [sq_nonneg (x.ofLp 0 + 7)]
  have hsub : HasCompactSublevels cex3Obj := fun α ↦ by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hcd.continuous) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 (2 * α + 49) + 10, fun x hx ↦ ?_⟩
    rw [norm_fin1_eq_abs]
    have hle : cex3Obj x ≤ α := hx
    rw [cex3Obj, hsq] at hle
    have h1 : (x.ofLp 0 + 7) ^ 2 ≤ max 0 (2 * α + 49) := le_max_of_le_right (by linarith)
    have htri : |x.ofLp 0| ≤ |x.ofLp 0 + 7| + 7 := by
      calc |x.ofLp 0| = |(x.ofLp 0 + 7) - 7| := by ring_nf
        _ ≤ |x.ofLp 0 + 7| + |7| := abs_sub _ _
        _ = |x.ofLp 0 + 7| + 7 := by norm_num
    nlinarith [sq_abs (x.ofLp 0 + 7), abs_nonneg (x.ofLp 0 + 7), le_max_left (0 : ℝ) (2 * α + 49)]
  exact ⟨hcd, hsub, le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hlb x), hgrad⟩

private lemma cex3Con_props :
    ContDiff ℝ 1 cex3Con ∧
      ∀ x, HasFDerivAt cex3Con
        (cex3ConDeriv (x.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  have hpoly_cd : ContDiff ℝ 1 cex3ConPoly := by
    have hq : ContDiff ℝ 1 (fun t : ℝ ↦
        252 * t ^ 5 - 840 * t ^ 6 + 1080 * t ^ 7 - 630 * t ^ 8 + 140 * t ^ 9) :=
      ((((contDiff_const.mul (contDiff_id.pow 5)).sub
        (contDiff_const.mul (contDiff_id.pow 6))).add
        (contDiff_const.mul (contDiff_id.pow 7))).sub
        (contDiff_const.mul (contDiff_id.pow 8))).add
        (contDiff_const.mul (contDiff_id.pow 9))
    exact (contDiff_const.add contDiff_id).sub hq
  have hcd : ContDiff ℝ 1 cex3Con := by
    have heq : cex3Con = fun x ↦ cexSingle (cex3ConPoly (cexCoord x)) :=
      funext fun x ↦ by simp [cex3Con, cexSingle_apply, cexCoord_apply]
    exact heq ▸ cexSingle.contDiff.comp (hpoly_cd.comp cexCoord.contDiff)
  refine ⟨hcd, fun x ↦ hasFDerivAt_of_hasDerivAt_fin1 ?_⟩
  let t := x.ofLp 0
  have ht := hasDerivAt_id t
  have hq := (((((ht.pow 5).const_mul 252).sub ((ht.pow 6).const_mul 840)).add
    ((ht.pow 7).const_mul 1080)).sub ((ht.pow 8).const_mul 630)).add ((ht.pow 9).const_mul 140)
  have hd := ((hasDerivAt_const t (-10 : ℝ)).add ht).sub hq
  convert hd using 1
  · ext s; rfl
  · dsimp only [cex3ConDeriv, Pi.add_apply, Pi.sub_apply]; norm_num; ring

private lemma mem_cex3Set_bounds {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ cex3Set) :
    |x.ofLp 0| ≤ 2 ∧ |x.ofLp 0 * (1 - x.ofLp 0)| ≤ 1 / 100 := by
  let t := x.ofLp 0
  rcases hx with hx0 | hx1
  · rw [mem_closedBall, dist_zero_right, norm_fin1_eq_abs] at hx0
    have ht2 : |t| ≤ 2 := hx0.trans (by norm_num)
    have h1t : |1 - t| ≤ 2 := (abs_sub 1 t).trans (by norm_num; linarith)
    exact ⟨ht2, by rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (1 - t)]⟩
  · rw [mem_closedBall, dist_eq_norm, norm_fin1_eq_abs] at hx1
    have h1 : |t - 1| ≤ 1 / 200 := by simpa using hx1
    have ht2 : |t| ≤ 2 := by
      calc |t| = |(t - 1) + 1| := by ring_nf
        _ ≤ |t - 1| + |1| := abs_add_le _ _
        _ ≤ 2 := by norm_num; linarith
    have h1t : |1 - t| ≤ 1 / 200 := by rw [abs_sub_comm]; exact h1
    exact ⟨ht2, by rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (1 - t)]⟩

private lemma hasLocalSmoothLICQOn_cex3 :
    HasLocalSmoothLICQOn cex3Obj cex3Con cex3Set 10 2 1 (1 / 30) := by
  have hf_grad : ∀ x, gradient cex3Obj x = EuclideanSpace.single 0 (x.ofLp 0 + 7) :=
    fun x ↦ (cex3Obj_props.2.2.2 x).gradient
  have hF_fderiv : ∀ x, fderiv ℝ cex3Con x =
      cex3ConDeriv (x.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun x ↦ (cex3Con_props.2 x).fderiv
  have hF_diff : Differentiable ℝ cex3Con := cex3Con_props.1.differentiable one_ne_zero
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨ht2, _⟩ := mem_cex3Set_bounds hx
    rw [hf_grad, PiLp.norm_single, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by norm_num; linarith)
  · intro x _ y _
    rw [hf_grad, hf_grad, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, one_mul,
      norm_fin1_eq_abs]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, add_sub_add_right_eq_sub]
    exact le_rfl
  · intro x hx
    obtain ⟨_, hht⟩ := mem_cex3Set_bounds hx
    rw [hF_fderiv, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs, mul_one]
    have hp4 : (x.ofLp 0 * (1 - x.ofLp 0)) ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
      have hsq : (x.ofLp 0 * (1 - x.ofLp 0)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x.ofLp 0 * (1 - x.ofLp 0))]
      nlinarith [sq_nonneg (x.ofLp 0 * (1 - x.ofLp 0))]
    have hp4_nn : 0 ≤ (x.ofLp 0 * (1 - x.ofLp 0)) ^ 4 := by positivity
    dsimp only [cex3ConDeriv]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x hx y hy
    obtain ⟨ht2, hht⟩ := mem_cex3Set_bounds hx
    obtain ⟨hs2, hhs⟩ := mem_cex3Set_bounds hy
    rw [hF_fderiv, hF_fderiv, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id,
      Real.norm_eq_abs, mul_one, norm_fin1_eq_abs]
    let t := x.ofLp 0; let s := y.ofLp 0
    let ht := t * (1 - t); let hs := s * (1 - s)
    have hfac : cex3ConDeriv t - cex3ConDeriv s =
        -1260 * (t - s) * (1 - t - s) * (ht + hs) * (ht ^ 2 + hs ^ 2) := by
      dsimp only [cex3ConDeriv, ht, hs]; ring
    change |cex3ConDeriv t - cex3ConDeriv s| ≤ (1 / 30 : ℝ) * |t - s|
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_mul]
    have h1ts : |1 - t - s| ≤ 5 := by
      calc |1 - t - s| = |(1 - t) - s| := by ring_nf
        _ ≤ |1 - t| + |s| := abs_sub _ _
        _ ≤ (|1| + |t|) + |s| := by gcongr; exact abs_sub 1 t
        _ ≤ 5 := by norm_num; linarith
    have hsum1 : |ht + hs| ≤ 2 / 100 := (abs_add_le ht hs).trans (by linarith)
    have hht2 : ht ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; nlinarith [abs_nonneg ht]
    have hhs2 : hs ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; nlinarith [abs_nonneg hs]
    have hsum2 : |ht ^ 2 + hs ^ 2| ≤ 2 / 10000 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |-1260| * |t - s| * |1 - t - s| * |ht + hs| * |ht ^ 2 + hs ^ 2|
        = 1260 * (|1 - t - s| * |ht + hs| * |ht ^ 2 + hs ^ 2|) * |t - s| := by norm_num; ring
      _ ≤ 1260 * (5 * (2 / 100) * (2 / 10000)) * |t - s| := by gcongr
      _ ≤ (1 / 30 : ℝ) * |t - s| :=
          mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · intro x hx
    obtain ⟨_, hht⟩ := mem_cex3Set_bounds hx
    rw [hasLICQ_toNonlinearProgram_iff_injective_adjoint cex3Obj (hF_diff x), hF_fderiv]
    have hp4 : (x.ofLp 0 * (1 - x.ofLp 0)) ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
      have hsq : (x.ofLp 0 * (1 - x.ofLp 0)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x.ofLp 0 * (1 - x.ofLp 0))]
      nlinarith [sq_nonneg (x.ofLp 0 * (1 - x.ofLp 0))]
    have hc_ne : cex3ConDeriv (x.ofLp 0) ≠ 0 := by dsimp only [cex3ConDeriv]; linarith
    intro u₁ u₂ heq
    have h0 : (cex3ConDeriv (x.ofLp 0) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).adjoint (u₁ - u₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hin := congrArg (fun z ↦ ⟪z, u₁ - u₂⟫_ℝ) h0
    simp only [inner_zero_left, ContinuousLinearMap.adjoint_inner_left,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right] at hin
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hin).resolve_left hc_ne))

private lemma hasBoundedOnUnitViolation_cex3 : HasBoundedOnUnitViolation cex3Obj cex3Con := by
  refine hasBoundedOnUnitViolation_of_isCompact cex3Obj_props.1.continuous
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 21).of_isClosed_subset
      (isClosed_Iic.preimage (continuous_norm.comp cex3Con_props.1.continuous)) fun x hx ↦ ?_)
  rw [mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
  let t := x.ofLp 0
  have hle1 : |cex3ConPoly t| ≤ 1 := by simpa [cex3Con, norm_fin1_eq_abs, t] using hx
  by_contra hgt; push Not at hgt
  have ht1 : (1 : ℝ) ≤ |t| := by linarith
  have hpow_le : ∀ k : ℕ, k ≤ 8 → |t| ^ k ≤ |t| ^ 8 := fun _ hk ↦ pow_le_pow_right₀ ht1 hk
  have hlow : |-10 + t - 252 * t ^ 5 + 840 * t ^ 6 - 1080 * t ^ 7 + 630 * t ^ 8| ≤
      2813 * |t| ^ 8 := by
    have hp0 : |-10 + t| ≤ 11 * |t| ^ 8 := by
      have h0 := hpow_le 0 (by omega)
      have h1 := hpow_le 1 (by omega)
      have htri := abs_add_le (-10 : ℝ) t
      norm_num at h0 h1 htri
      linarith
    have hp5 : |252 * t ^ 5| ≤ 252 * |t| ^ 8 := by
      rw [abs_mul, abs_pow]; norm_num; linarith [hpow_le 5 (by omega)]
    have hp6 : |840 * t ^ 6| ≤ 840 * |t| ^ 8 := by
      rw [abs_mul, abs_pow]; norm_num; linarith [hpow_le 6 (by omega)]
    have hp7 : |1080 * t ^ 7| ≤ 1080 * |t| ^ 8 := by
      rw [abs_mul, abs_pow]; norm_num; linarith [hpow_le 7 (by omega)]
    have hp8 : |630 * t ^ 8| = 630 * |t| ^ 8 := by rw [abs_mul, abs_pow]; norm_num
    calc |-10 + t - 252 * t ^ 5 + 840 * t ^ 6 - 1080 * t ^ 7 + 630 * t ^ 8|
        ≤ |-10 + t - 252 * t ^ 5 + 840 * t ^ 6 - 1080 * t ^ 7| + |630 * t ^ 8| := abs_add_le _ _
      _ ≤ (|-10 + t - 252 * t ^ 5 + 840 * t ^ 6| + |1080 * t ^ 7|) + |630 * t ^ 8| := by
          gcongr; exact abs_sub _ _
      _ ≤ ((|-10 + t - 252 * t ^ 5| + |840 * t ^ 6|) + |1080 * t ^ 7|) + |630 * t ^ 8| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (((|-10 + t| + |252 * t ^ 5|) + |840 * t ^ 6|) + |1080 * t ^ 7|) + |630 * t ^ 8| := by
          gcongr; exact abs_sub _ _
      _ ≤ (((11 * |t| ^ 8 + 252 * |t| ^ 8) + 840 * |t| ^ 8) + 1080 * |t| ^ 8) +
          630 * |t| ^ 8 := by rw [hp8]; gcongr
      _ = 2813 * |t| ^ 8 := by ring
  have hlead : 2940 * |t| ^ 8 ≤ |140 * t ^ 9| := by
    rw [abs_mul, abs_pow]; norm_num
    calc 2940 * |t| ^ 8 = (140 * 21) * |t| ^ 8 := by ring
      _ ≤ (140 * |t|) * |t| ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgt.le (by norm_num))
            (by positivity)
      _ = 140 * |t| ^ 9 := by ring
  have h8_ge : (1 : ℝ) ≤ |t| ^ 8 := one_le_pow₀ ht1
  have heq : cex3ConPoly t =
      (-10 + t - 252 * t ^ 5 + 840 * t ^ 6 - 1080 * t ^ 7 + 630 * t ^ 8) - 140 * t ^ 9 := by
    dsimp only [cex3ConPoly]; ring
  have hrev := (abs_sub_abs_le_abs_sub (140 * t ^ 9)
    (-10 + t - 252 * t ^ 5 + 840 * t ^ 6 - 1080 * t ^ 7 + 630 * t ^ 8)).trans_eq
    (abs_sub_comm _ _)
  rw [← heq] at hrev
  linarith

/-- Disconnected compact ball-union counterexample showing that one-step descent requires segment
containment: even for $n = m = 1$ and $q = 2$, on the compact two-ball union
$S = \overline{B}(0, 1/200) \cup \overline{B}(e_0, 1/200)$ where all standing assumptions
(`ContDiff ℝ 1`, `IsWellPosedProblem`, `HasCompactSublevels`, `HasLocalSmoothLICQOn`,
`HasBoundedOnUnitViolation`) hold, the global subproblem minimizer $x^* = e_0 \in \mathrm{int}(S)$
from $\bar{x} = 0 \in \mathrm{int}(S)$ with $\beta = 2 \ge \mathrm{repairedBetaThreshold}$ strictly
violates both quadratic model majorization and quadratic penalty decrease. -/
theorem exists_counterexample_nonconvex_compact_set_lemma3 :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 1)))
      (xBar xStar : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧
      IsCompact S ∧ xBar ∈ interior S ∧ xStar ∈ interior S ∧
      IsWellPosedProblem f F ∧ HasCompactSublevels f ∧
      HasLocalSmoothLICQOn f F S 10 2 1 (1 / 30) ∧
      HasBoundedOnUnitViolation f F ∧
      repairedBetaThreshold 1 2 1 1 (1 / 30) (penaltyFun f F 2 1 xBar - objInf f) ≤ 2 ∧
      IsMinOn (subproblemObj f F 2 1 xBar 2) Set.univ xStar ∧
      linPenaltyModel f F 2 1 xStar xBar + (2 / 2) * ‖xStar - xBar‖ ^ 2 <
        penaltyFun f F 2 1 xStar ∧
      penaltyFun f F 2 1 xBar - (2 / 2) * ‖xStar - xBar‖ ^ 2 <
        penaltyFun f F 2 1 xStar := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0_0 : e0.ofLp 0 = 1 := by simp [e0]
  have h0_0 : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  obtain ⟨hf_cd, hf_sub, hf_inf, hf_grad⟩ := cex3Obj_props
  obtain ⟨hF_cd, hF_has⟩ := cex3Con_props
  have hS_comp : IsCompact cex3Set :=
    (isCompact_closedBall 0 (1 / 200)).union (isCompact_closedBall e0 (1 / 200))
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior cex3Set :=
    isOpen_ball.subset_interior_iff.mpr
      (ball_subset_closedBall.trans subset_union_left) (mem_ball_self (by norm_num))
  have he0_int : e0 ∈ interior cex3Set :=
    isOpen_ball.subset_interior_iff.mpr
      (ball_subset_closedBall.trans subset_union_right) (mem_ball_self (by norm_num))
  have hfeas : (feasibleSet cex3Con).Nonempty := by
    have hg_cont : ContinuousOn cex3ConPoly (Set.Icc (-1) 2) := by
      unfold cex3ConPoly; fun_prop
    have hg_mem : (0 : ℝ) ∈ Set.Icc (cex3ConPoly 2) (cex3ConPoly (-1)) :=
      ⟨by norm_num [cex3ConPoly], by norm_num [cex3ConPoly]⟩
    obtain ⟨tStar, _, htStar⟩ :=
      intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 2) hg_cont hg_mem
    refine ⟨EuclideanSpace.single 0 tStar, (mem_feasibleSet_iff cex3Con).mpr ?_⟩
    exact WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; simpa [cex3Con] using htStar)
  have hwp : IsWellPosedProblem cex3Obj cex3Con :=
    ⟨hfeas, (bddBelow_range_of_hasCompactSublevels hf_sub).mono (Set.image_subset_range _ _)⟩
  have hobj_0 : cex3Obj 0 = 0 := by simp [cex3Obj, cex3ObjPoly]
  have hobj_e0 : cex3Obj e0 = 15 / 2 := by simp [cex3Obj, cex3ObjPoly, he0_0]; norm_num
  have hcon_0 : cex3Con 0 = EuclideanSpace.single 0 (-10) := by simp [cex3Con, cex3ConPoly]
  have hcon_e0 : cex3Con e0 = EuclideanSpace.single 0 (-11) := by
    ext i; fin_cases i; simp [cex3Con, cex3ConPoly, he0_0]; norm_num
  have hpen_0 : penaltyFun cex3Obj cex3Con 2 1 0 = 50 := by
    rw [penaltyFun_apply, hobj_0, hcon_0, lqNormPow_apply]; simp; norm_num
  have hpen_e0 : penaltyFun cex3Obj cex3Con 2 1 e0 = 68 := by
    rw [penaltyFun_apply, hobj_e0, hcon_e0, lqNormPow_apply]; simp; norm_num
  have hthr : repairedBetaThreshold 1 2 1 1 (1 / 30)
      (penaltyFun cex3Obj cex3Con 2 1 0 - objInf cex3Obj) ≤ 2 := by
    have hgap_nn : 0 ≤ penaltyFun cex3Obj cex3Con 2 1 0 - objInf cex3Obj :=
      sub_nonneg.mpr ((objInf_le hf_sub 0).trans
        (le_penaltyFun cex3Obj cex3Con 0 zero_le_one zero_lt_two))
    have hgap_le : penaltyFun cex3Obj cex3Con 2 1 0 - objInf cex3Obj ≤ 81 := by linarith
    refine (repairedBetaThreshold_mono_gap (Lf := 1) (LF := 1 / 30) 1
      ⟨one_lt_two, le_rfl⟩ zero_le_one (by norm_num) hgap_nn hgap_le).trans ?_
    rw [repairedBetaThreshold_apply]
    have h3_le : (3 : ℝ) ^ (1 / (2 : ℝ)) ≤ 9 / 5 := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have h2_le : (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 3 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h81 : (81 : ℝ) ^ (1 / (2 : ℝ)) = 9 := by
      rw [← Real.sqrt_eq_rpow, show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h81]
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / (2 : ℝ)),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / (2 : ℝ))]
  have hmin : IsMinOn (subproblemObj cex3Obj cex3Con 2 1 0 2) Set.univ e0 := by
    rw [isMinOn_subproblemObj_iff_gradient_eq_zero cex3Obj cex3Con one_lt_two (by norm_num)
      (by norm_num) 0 e0]
    rw [gradient_subproblemObj cex3Obj cex3Con one_lt_two 1 0 2 e0, (hf_grad 0).gradient,
      (hF_has 0).fderiv, linCon_apply, hcon_0, (hF_has 0).fderiv, h0_0, sub_zero]
    dsimp only [cex3ConDeriv]
    norm_num [ContinuousLinearMap.adjoint_id]
    ext i; fin_cases i
    simp [signedPowVec_ofLp_apply, signedPowScalar_apply, e0]
    norm_num [Real.sign_of_neg]
  have hmod : linPenaltyModel cex3Obj cex3Con 2 1 e0 0 + (2 / 2) * ‖e0 - 0‖ ^ 2 = 97 / 2 := by
    rw [linPenaltyModel_apply, linObj_apply, hobj_0, (hf_grad 0).gradient, linCon_apply, hcon_0,
      (hF_has 0).fderiv, h0_0, sub_zero, he0_norm, lqNormPow_apply]
    dsimp only [cex3ConDeriv]
    norm_num
    simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num
  refine ⟨cex3Obj, cex3Con, cex3Set, 0, e0, hf_cd, hF_cd, hS_comp, h0_int, he0_int, hwp,
    hf_sub, hasLocalSmoothLICQOn_cex3, hasBoundedOnUnitViolation_cex3, hthr, hmin, ?_, ?_⟩
  · linarith
  · rw [sub_zero, he0_norm]; linarith

end DisconnectedDescentCounterexample

/-! ### 4. Three-Ball Compact-Set Counterexample to Post-Step Penalty Gradient Bound -/

section DisconnectedGradientCounterexample

private noncomputable def cex4Radius : ℝ := 1 / 10 ^ 8

private noncomputable def cex4ObjPoly (t : ℝ) : ℝ := (1 / 10 : ℝ) * (t - 1 / 4) ^ 2

private noncomputable def cex4ShiftPoly (u : ℝ) : ℝ :=
  u + 16896 * u ^ 7 - (14784 / 5 : ℝ) * u ^ 5 + 154 * u ^ 3 -
    (196608 / 5 : ℝ) * u ^ 8 + (32768 / 5 : ℝ) * u ^ 6 - (1536 / 5 : ℝ) * u ^ 4

private noncomputable def cex4ShiftDeriv (u : ℝ) : ℝ :=
  1 + (u * (u ^ 2 - 1 / 16)) ^ 2 * (118272 - (1572864 / 5 : ℝ) * u)

private noncomputable def cex4Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := cex4ObjPoly (x.ofLp 0)

private noncomputable def cex4Con (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (cex4ShiftPoly (x.ofLp 0 - 1 / 4))

private noncomputable def cex4Set : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedBall 0 cex4Radius ∪
    closedBall ((1 / 4 : ℝ) • EuclideanSpace.single 0 1) cex4Radius ∪
    closedBall ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) cex4Radius

private noncomputable def cex4Seq : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | 1 => (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  | _ + 2 => (1 / 4 : ℝ) • EuclideanSpace.single 0 1

private noncomputable def cex4Beta : ℕ → ℝ
  | 0 => 101 / 10
  | 1 => 101 / 10
  | _ + 2 => 71 / 5

private lemma cex4Obj_props :
    ContDiff ℝ 1 cex4Obj ∧ HasCompactSublevels cex4Obj ∧ 0 ≤ objInf cex4Obj ∧
      ∀ x, HasGradientAt cex4Obj
        (EuclideanSpace.single 0 ((1 / 5 : ℝ) * (x.ofLp 0 - 1 / 4))) x := by
  have hpoly_cd : ContDiff ℝ 1 cex4ObjPoly :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hcd : ContDiff ℝ 1 cex4Obj := by
    have heq : cex4Obj = fun x ↦ cex4ObjPoly (cexCoord x) :=
      funext fun x ↦ by simp [cex4Obj, cexCoord_apply]
    exact heq ▸ hpoly_cd.comp cexCoord.contDiff
  have hgrad : ∀ x,
      HasGradientAt cex4Obj (EuclideanSpace.single 0 ((1 / 5 : ℝ) * (x.ofLp 0 - 1 / 4))) x :=
    fun x ↦ by
      refine hasGradientAt_of_hasDerivAt_fin1 ?_
      have hd :=
        (((hasDerivAt_id (x.ofLp 0)).sub_const (1 / 4 : ℝ)).pow 2).const_mul (1 / 10 : ℝ)
      convert hd using 1
      · ext t; rfl
      · simp; ring
  have hlb : ∀ x, 0 ≤ cex4Obj x := fun x ↦ by dsimp only [cex4Obj, cex4ObjPoly]; positivity
  have hsub : HasCompactSublevels cex4Obj := fun α ↦ by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage hcd.continuous) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 (10 * α) + 2, fun x hx ↦ ?_⟩
    rw [norm_fin1_eq_abs]
    have hle : (1 / 10 : ℝ) * (x.ofLp 0 - 1 / 4) ^ 2 ≤ α := hx
    have h1 : (x.ofLp 0 - 1 / 4) ^ 2 ≤ max 0 (10 * α) := le_max_of_le_right (by linarith)
    have htri : |x.ofLp 0| ≤ |x.ofLp 0 - 1 / 4| + 1 / 4 := by
      calc |x.ofLp 0| = |(x.ofLp 0 - 1 / 4) + 1 / 4| := by ring_nf
        _ ≤ |x.ofLp 0 - 1 / 4| + |1 / 4| := abs_add_le _ _
        _ = |x.ofLp 0 - 1 / 4| + 1 / 4 := by norm_num
    nlinarith [sq_abs (x.ofLp 0 - 1 / 4), abs_nonneg (x.ofLp 0 - 1 / 4),
      le_max_left (0 : ℝ) (10 * α)]
  exact ⟨hcd, hsub, le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hlb x), hgrad⟩

private lemma cex4Con_props :
    ContDiff ℝ 1 cex4Con ∧
      ∀ x, HasFDerivAt cex4Con
        (cex4ShiftDeriv (x.ofLp 0 - 1 / 4) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  have hshift_cd : ContDiff ℝ 1 cex4ShiftPoly :=
    ((((((contDiff_id.add (contDiff_const.mul (contDiff_id.pow 7))).sub
      (contDiff_const.mul (contDiff_id.pow 5))).add
      (contDiff_const.mul (contDiff_id.pow 3))).sub
      (contDiff_const.mul (contDiff_id.pow 8))).add
      (contDiff_const.mul (contDiff_id.pow 6))).sub
      (contDiff_const.mul (contDiff_id.pow 4)))
  have hcd : ContDiff ℝ 1 cex4Con := by
    have heq : cex4Con = fun x ↦ cexSingle (cex4ShiftPoly (cexCoord x - 1 / 4)) :=
      funext fun x ↦ by simp [cex4Con, cexSingle_apply, cexCoord_apply]
    exact heq ▸ cexSingle.contDiff.comp
      (hshift_cd.comp (cexCoord.contDiff.sub contDiff_const))
  refine ⟨hcd, fun x ↦
    hasFDerivAt_of_hasDerivAt_fin1 (φ := fun s ↦ cex4ShiftPoly (s - 1 / 4)) ?_⟩
  let u := x.ofLp 0 - 1 / 4
  have hu : HasDerivAt (fun t : ℝ ↦ t - 1 / 4) 1 (x.ofLp 0) :=
    (hasDerivAt_id (x.ofLp 0)).sub_const (1 / 4 : ℝ)
  have hd := ((((((hu.add ((hu.pow 7).const_mul 16896)).sub
    ((hu.pow 5).const_mul (14784 / 5 : ℝ))).add
    ((hu.pow 3).const_mul 154)).sub
    ((hu.pow 8).const_mul (196608 / 5 : ℝ))).add
    ((hu.pow 6).const_mul (32768 / 5 : ℝ))).sub
    ((hu.pow 4).const_mul (1536 / 5 : ℝ)))
  convert hd using 1
  · ext t; simp [cex4ShiftPoly]
  · simp [cex4ShiftDeriv]; ring

private lemma boundedOnUnitViolation_cex4 : BoundedOnUnitViolation cex4Obj cex4Con 1 := by
  rw [boundedOnUnitViolation_iff]
  intro x hx
  let u := x.ofLp 0 - 1 / 4
  have hle1 : |cex4ShiftPoly u| ≤ 1 := by simpa [cex4Con, norm_fin1_eq_abs, u] using hx
  have hu_le : |u| ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hu1 : (1 : ℝ) ≤ |u| := hgt.le
    have hpow_le : ∀ k : ℕ, k ≤ 7 → |u| ^ k ≤ |u| ^ 7 := fun _ hk ↦ pow_le_pow_right₀ hu1 hk
    have hu7_le8 : |u| ^ 7 ≤ |u| ^ 8 := pow_le_pow_right₀ hu1 (by omega)
    have hodd : |u + 16896 * u ^ 7 - (14784 / 5 : ℝ) * u ^ 5 + 154 * u ^ 3| ≤
        20008 * |u| ^ 8 := by
      have hp1 : |u| ≤ 1 * |u| ^ 7 := by simpa using hpow_le 1 (by omega)
      have hp7 : |16896 * u ^ 7| = 16896 * |u| ^ 7 := by rw [abs_mul, abs_pow]; norm_num
      have hp5 : |(14784 / 5 : ℝ) * u ^ 5| ≤ 2957 * |u| ^ 7 := by
        rw [abs_mul, abs_pow]; norm_num
        linarith [hpow_le 5 (by omega), pow_nonneg (abs_nonneg u) 5]
      have hp3 : |154 * u ^ 3| ≤ 154 * |u| ^ 7 := by
        rw [abs_mul, abs_pow]; norm_num; linarith [hpow_le 3 (by omega)]
      calc |u + 16896 * u ^ 7 - (14784 / 5 : ℝ) * u ^ 5 + 154 * u ^ 3|
          ≤ |u + 16896 * u ^ 7 - (14784 / 5 : ℝ) * u ^ 5| + |154 * u ^ 3| := abs_add_le _ _
        _ ≤ (|u + 16896 * u ^ 7| + |(14784 / 5 : ℝ) * u ^ 5|) + |154 * u ^ 3| := by
            gcongr; exact abs_sub _ _
        _ ≤ ((|u| + |16896 * u ^ 7|) + |(14784 / 5 : ℝ) * u ^ 5|) + |154 * u ^ 3| := by
            gcongr; exact abs_add_le _ _
        _ ≤ ((1 * |u| ^ 7 + 16896 * |u| ^ 7) + 2957 * |u| ^ 7) + 154 * |u| ^ 7 := by
            rw [hp7]; gcongr
        _ = 20008 * |u| ^ 7 := by ring
        _ ≤ 20008 * |u| ^ 8 := mul_le_mul_of_nonneg_left hu7_le8 (by norm_num)
    have hu6_le8 : u ^ 6 ≤ |u| ^ 8 := by
      calc u ^ 6 = (u ^ 2) ^ 3 := by ring
        _ = (|u| ^ 2) ^ 3 := by rw [sq_abs]
        _ = |u| ^ 6 := by ring
        _ ≤ |u| ^ 8 := pow_le_pow_right₀ hu1 (by omega)
    have hu8_eq : u ^ 8 = |u| ^ 8 := by
      calc u ^ 8 = (u ^ 2) ^ 4 := by ring
        _ = (|u| ^ 2) ^ 4 := by rw [sq_abs]
        _ = |u| ^ 8 := by ring
    have hu4_nn : 0 ≤ u ^ 4 := by positivity
    have h8_ge : (1 : ℝ) ≤ |u| ^ 8 := one_le_pow₀ hu1
    have hlow : -1 ≤ cex4ShiftPoly u := (abs_le.mp hle1).1
    have hodd_ub := (abs_le.mp hodd).2
    dsimp only [cex4ShiftPoly] at hlow
    linarith
  change (1 / 10 : ℝ) * u ^ 2 ≤ 1
  nlinarith [sq_abs u, abs_nonneg u]

private lemma mem_cex4Set_bounds {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ cex4Set) :
    |x.ofLp 0 - 1 / 4| ≤ 1 / 2 ∧
      |(x.ofLp 0 - 1 / 4) * ((x.ofLp 0 - 1 / 4) ^ 2 - 1 / 16)| ≤ cex4Radius := by
  let u := x.ofLp 0 - 1 / 4
  have hr_nn : 0 ≤ cex4Radius := by dsimp only [cex4Radius]; positivity
  have hfac : u * (u ^ 2 - 1 / 16) = u * (u - 1 / 4) * (u + 1 / 4) := by ring
  rcases hx with (hx0 | hx1) | hx2
  · rw [mem_closedBall, dist_zero_right, norm_fin1_eq_abs] at hx0
    have h1 : |u + 1 / 4| ≤ cex4Radius := by
      simpa only [u, sub_add_cancel] using hx0
    have hu_half : |u| ≤ 1 / 2 := by
      calc |u| = |(u + 1 / 4) - 1 / 4| := by ring_nf
        _ ≤ |u + 1 / 4| + |1 / 4| := abs_sub _ _
        _ ≤ 1 / 2 := by dsimp only [cex4Radius] at h1; norm_num; linarith
    have hum : |u - 1 / 4| ≤ 1 := (abs_sub u (1 / 4)).trans (by norm_num; linarith)
    refine ⟨hu_half, ?_⟩
    change |u * (u ^ 2 - 1 / 16)| ≤ cex4Radius
    rw [hfac, abs_mul, abs_mul]
    calc |u| * |u - 1 / 4| * |u + 1 / 4| ≤ 1 * 1 * cex4Radius := by
          gcongr; linarith
      _ = cex4Radius := by ring
  · rw [mem_closedBall, dist_eq_norm, norm_fin1_eq_abs] at hx1
    have h1 : |u| ≤ cex4Radius := by simpa [u] using hx1
    have hu_half : |u| ≤ 1 / 2 := by dsimp only [cex4Radius] at h1; linarith
    have hsq : |u ^ 2 - 1 / 16| ≤ 1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      nlinarith [abs_nonneg u]
    refine ⟨hu_half, ?_⟩
    change |u * (u ^ 2 - 1 / 16)| ≤ cex4Radius
    rw [abs_mul]
    calc |u| * |u ^ 2 - 1 / 16| ≤ cex4Radius * 1 := by gcongr
      _ = cex4Radius := mul_one _
  · rw [mem_closedBall, dist_eq_norm, norm_fin1_eq_abs] at hx2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.single_eq_same, mul_one] at hx2
    have h1 : |u - 1 / 4| ≤ cex4Radius := by
      have heq : x.ofLp 0 - 1 / 2 = u - 1 / 4 := by dsimp only [u]; ring
      rwa [heq] at hx2
    have hu_half : |u| ≤ 1 / 2 := by
      calc |u| = |(u - 1 / 4) + 1 / 4| := by ring_nf
        _ ≤ |u - 1 / 4| + |1 / 4| := abs_add_le _ _
        _ ≤ 1 / 2 := by dsimp only [cex4Radius] at h1; norm_num; linarith
    have hup : |u + 1 / 4| ≤ 1 := (abs_add_le u (1 / 4)).trans (by norm_num; linarith)
    refine ⟨hu_half, ?_⟩
    change |u * (u ^ 2 - 1 / 16)| ≤ cex4Radius
    rw [hfac, abs_mul, abs_mul]
    calc |u| * |u - 1 / 4| * |u + 1 / 4| ≤ 1 * cex4Radius * 1 := by
          gcongr; linarith
      _ = cex4Radius := by ring

private lemma hasLocalSmoothLICQOn_cex4 :
    HasLocalSmoothLICQOn cex4Obj cex4Con cex4Set 1 2 (1 / 5) (1 / 20) := by
  have hf_grad : ∀ x, gradient cex4Obj x =
      EuclideanSpace.single 0 ((1 / 5 : ℝ) * (x.ofLp 0 - 1 / 4)) :=
    fun x ↦ (cex4Obj_props.2.2.2 x).gradient
  have hF_fderiv : ∀ x, fderiv ℝ cex4Con x =
      cex4ShiftDeriv (x.ofLp 0 - 1 / 4) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun x ↦ (cex4Con_props.2 x).fderiv
  have hF_diff : Differentiable ℝ cex4Con := cex4Con_props.1.differentiable one_ne_zero
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hu, _⟩ := mem_cex4Set_bounds hx
    rw [hf_grad, PiLp.norm_single, Real.norm_eq_abs, abs_mul]
    norm_num; linarith
  · intro x _ y _
    rw [hf_grad, hf_grad, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs,
      norm_fin1_eq_abs]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    rw [show (1 / 5 : ℝ) * (x.ofLp 0 - 1 / 4) - (1 / 5 : ℝ) * (y.ofLp 0 - 1 / 4) =
      (1 / 5 : ℝ) * (x.ofLp 0 - y.ofLp 0) by ring, abs_mul]
    norm_num
  · intro x hx
    obtain ⟨hu, hgu⟩ := mem_cex4Set_bounds hx
    rw [hF_fderiv, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs, mul_one]
    set u := x.ofLp 0 - 1 / 4
    set gu := u * (u ^ 2 - 1 / 16)
    have hgu_sq : gu ^ 2 ≤ cex4Radius ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg gu]
    have hLu : |118272 - (1572864 / 5 : ℝ) * u| ≤ 280000 :=
      (abs_sub _ _).trans (by rw [abs_mul]; norm_num; linarith)
    have hprod : |gu ^ 2 * (118272 - (1572864 / 5 : ℝ) * u)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg gu)]
      calc gu ^ 2 * |118272 - (1572864 / 5 : ℝ) * u|
          ≤ cex4Radius ^ 2 * 280000 := by gcongr
        _ ≤ 1 / 2 := by dsimp only [cex4Radius]; norm_num
    calc |cex4ShiftDeriv u|
        ≤ |1| + |gu ^ 2 * (118272 - (1572864 / 5 : ℝ) * u)| := abs_add_le _ _
      _ ≤ 1 + 1 / 2 := by rw [abs_one]; linarith
      _ ≤ 2 := by norm_num
  · intro x hx y hy
    obtain ⟨hu, hgu⟩ := mem_cex4Set_bounds hx
    obtain ⟨hv, hgv⟩ := mem_cex4Set_bounds hy
    rw [hF_fderiv, hF_fderiv, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id,
      Real.norm_eq_abs, mul_one, norm_fin1_eq_abs]
    set u := x.ofLp 0 - 1 / 4; set v := y.ofLp 0 - 1 / 4
    set gu := u * (u ^ 2 - 1 / 16); set gv := v * (v ^ 2 - 1 / 16)
    set Lu := 118272 - (1572864 / 5 : ℝ) * u
    have hfac : cex4ShiftDeriv u - cex4ShiftDeriv v =
        ((u ^ 2 + u * v + v ^ 2 - 1 / 16) * (gu + gv) * Lu -
          (1572864 / 5 : ℝ) * gv ^ 2) * (x.ofLp 0 - y.ofLp 0) := by
      dsimp only [cex4ShiftDeriv, gu, gv, Lu, u, v]; ring
    change |cex4ShiftDeriv u - cex4ShiftDeriv v| ≤ (1 / 20 : ℝ) * |x.ofLp 0 - y.ofLp 0|
    rw [hfac, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hquad : |u ^ 2 + u * v + v ^ 2 - 1 / 16| ≤ 1 := by
      have hu2 : u ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      have hv2 : v ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
      have huv_abs : |u * v| ≤ 1 / 4 := by
        rw [abs_mul]
        exact (mul_le_mul hu hv (abs_nonneg v) (by norm_num)).trans_eq (by norm_num)
      exact abs_le.mpr ⟨by linarith [(abs_le.mp huv_abs).1, sq_nonneg u, sq_nonneg v],
        by linarith [(abs_le.mp huv_abs).2]⟩
    have hg_sum : |gu + gv| ≤ 2 * cex4Radius := (abs_add_le gu gv).trans (by linarith)
    have hLu : |Lu| ≤ 280000 :=
      (abs_sub _ _).trans (by rw [abs_mul]; norm_num; linarith)
    have hgv_sq : gv ^ 2 ≤ cex4Radius ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg gv]
    have hr_nn : 0 ≤ cex4Radius := by dsimp only [cex4Radius]; positivity
    calc |(u ^ 2 + u * v + v ^ 2 - 1 / 16) * (gu + gv) * Lu - (1572864 / 5 : ℝ) * gv ^ 2|
        ≤ |(u ^ 2 + u * v + v ^ 2 - 1 / 16) * (gu + gv) * Lu| +
            |(1572864 / 5 : ℝ) * gv ^ 2| := abs_sub _ _
      _ = |u ^ 2 + u * v + v ^ 2 - 1 / 16| * |gu + gv| * |Lu| +
            (1572864 / 5 : ℝ) * gv ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1572864 / 5),
            abs_of_nonneg (sq_nonneg gv)]
      _ ≤ 1 * (2 * cex4Radius) * 280000 + (1572864 / 5 : ℝ) * cex4Radius ^ 2 := by gcongr
      _ ≤ 1 / 20 := by dsimp only [cex4Radius]; norm_num
  · intro x hx
    obtain ⟨hu, hgu⟩ := mem_cex4Set_bounds hx
    rw [hasLICQ_toNonlinearProgram_iff_injective_adjoint cex4Obj (hF_diff x), hF_fderiv]
    set u := x.ofLp 0 - 1 / 4
    set gu := u * (u ^ 2 - 1 / 16)
    have hgu_sq : gu ^ 2 ≤ cex4Radius ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg gu]
    have hLu : |118272 - (1572864 / 5 : ℝ) * u| ≤ 280000 :=
      (abs_sub _ _).trans (by rw [abs_mul]; norm_num; linarith)
    have hprod : |gu ^ 2 * (118272 - (1572864 / 5 : ℝ) * u)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg gu)]
      calc gu ^ 2 * |118272 - (1572864 / 5 : ℝ) * u|
          ≤ cex4Radius ^ 2 * 280000 := by gcongr
        _ ≤ 1 / 2 := by dsimp only [cex4Radius]; norm_num
    have hdef : cex4ShiftDeriv u = 1 + gu ^ 2 * (118272 - (1572864 / 5 : ℝ) * u) := rfl
    have hc_ne : cex4ShiftDeriv u ≠ 0 := by linarith [hdef, (abs_le.mp hprod).1]
    intro u₁ u₂ heq
    have h0 : (cex4ShiftDeriv u •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).adjoint (u₁ - u₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hin := congrArg (fun z ↦ ⟪z, u₁ - u₂⟫_ℝ) h0
    simp only [inner_zero_left, ContinuousLinearMap.adjoint_inner_left,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right] at hin
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hin).resolve_left hc_ne))

private lemma isQLPSequence_cex4 :
    IsQLPSequence cex4Obj cex4Con 2 10 1 cex4Seq cex4Beta := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x1 : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e0
  let x2 : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • e0
  have h0_0 : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
  have hx1_0 : x1.ofLp 0 = 1 / 2 := by simp [x1, e0]
  have hx2_0 : x2.ofLp 0 = 1 / 4 := by simp [x2, e0]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hf_diff : Differentiable ℝ cex4Obj := cex4Obj_props.1.differentiable one_ne_zero
  have hF_diff : Differentiable ℝ cex4Con := cex4Con_props.1.differentiable one_ne_zero
  have hf_grad : ∀ x, gradient cex4Obj x =
      EuclideanSpace.single 0 ((1 / 5 : ℝ) * (x.ofLp 0 - 1 / 4)) :=
    fun x ↦ (cex4Obj_props.2.2.2 x).gradient
  have hF_fderiv : ∀ x, fderiv ℝ cex4Con x =
      cex4ShiftDeriv (x.ofLp 0 - 1 / 4) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun x ↦ (cex4Con_props.2 x).fderiv
  have hd0 : cex4ShiftDeriv (0 - 1 / 4) = 1 := by dsimp only [cex4ShiftDeriv]; norm_num
  have hd1 : cex4ShiftDeriv (1 / 2 - 1 / 4) = 1 := by dsimp only [cex4ShiftDeriv]; norm_num
  have hd2 : cex4ShiftDeriv (1 / 4 - 1 / 4) = 1 := by dsimp only [cex4ShiftDeriv]; norm_num
  have hobj_0 : cex4Obj 0 = 1 / 160 := by simp [cex4Obj, cex4ObjPoly]; norm_num
  have hobj_1 : cex4Obj x1 = 1 / 160 := by simp [cex4Obj, cex4ObjPoly, hx1_0]; norm_num
  have hobj_2 : cex4Obj x2 = 0 := by simp [cex4Obj, cex4ObjPoly, hx2_0]
  have hcon_0 : cex4Con 0 = EuclideanSpace.single 0 (-1) := by
    ext i; fin_cases i; simp [cex4Con, cex4ShiftPoly]; norm_num
  have hcon_1 : cex4Con x1 = EuclideanSpace.single 0 (3 / 5) := by
    ext i; fin_cases i; simp [cex4Con, cex4ShiftPoly, hx1_0]; norm_num
  have hcon_2 : cex4Con x2 = 0 := by
    ext i; fin_cases i; simp [cex4Con, cex4ShiftPoly, hx2_0]
  have hpen_1 : penaltyFun cex4Obj cex4Con 2 10 x1 = 289 / 160 := by
    rw [penaltyFun_apply, hobj_1, hcon_1, lqNormPow_apply]; simp; norm_num
  have hpen_2 : penaltyFun cex4Obj cex4Con 2 10 x2 = 0 := by
    rw [penaltyFun_apply, hobj_2, hcon_2, lqNormPow_apply]; simp
  have hx1_norm : ‖x1 - 0‖ = 1 / 2 := by
    rw [sub_zero, norm_smul, he0_norm, Real.norm_of_nonneg (by norm_num), mul_one]
  have hx2_sub : x2 - x1 = (-1 / 4 : ℝ) • e0 := by dsimp only [x1, x2]; module
  have hx21_norm : ‖x2 - x1‖ = 1 / 4 := by
    rw [hx2_sub, norm_smul, he0_norm, Real.norm_eq_abs]; norm_num
  have hmod_0_1 :
      linPenaltyModel cex4Obj cex4Con 2 10 x1 0 + ((101 / 10 : ℝ) / 2) * ‖x1 - 0‖ ^ 2 =
        399 / 160 := by
    rw [linPenaltyModel_apply, linObj_apply, hobj_0, hf_grad 0, h0_0, linCon_apply, hcon_0,
      hF_fderiv 0, h0_0, hd0, hx1_norm, sub_zero, lqNormPow_apply]
    norm_num
    simp [x1, e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num
  have hmod_1_2 :
      linPenaltyModel cex4Obj cex4Con 2 10 x2 x1 + ((71 / 5 : ℝ) / 2) * ‖x2 - x1‖ ^ 2 =
        21 / 20 := by
    rw [linPenaltyModel_apply, linObj_apply, hobj_1, hf_grad x1, hx1_0, linCon_apply, hcon_1,
      hF_fderiv x1, hx1_0, hd1, hx21_norm, hx2_sub, lqNormPow_apply]
    norm_num
    simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num
  rw [isQLPSequence_iff]
  refine ⟨by norm_num, le_rfl, fun k ↦ ?_⟩
  rcases k with _ | _ | k
  · dsimp only [cex4Seq, cex4Beta]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [isMinOn_subproblemObj_iff_gradient_eq_zero cex4Obj cex4Con one_lt_two (by norm_num)
        (by norm_num) 0 x1]
      rw [gradient_subproblemObj cex4Obj cex4Con one_lt_two 10 0 (101 / 10) x1, hf_grad 0, h0_0,
        hF_fderiv 0, h0_0, hd0, linCon_apply, hcon_0, hF_fderiv 0, h0_0, hd0, sub_zero]
      norm_num [ContinuousLinearMap.adjoint_id]
      ext i; fin_cases i
      simp [signedPowVec_ofLp_apply, signedPowScalar_apply, x1, e0]
      norm_num [Real.sign_of_neg]
    · change penaltyFun cex4Obj cex4Con 2 10 x1 ≤
        linPenaltyModel cex4Obj cex4Con 2 10 x1 0 + ((101 / 10 : ℝ) / 2) * ‖x1 - 0‖ ^ 2
      linarith
  · dsimp only [cex4Seq, cex4Beta]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [isMinOn_subproblemObj_iff_gradient_eq_zero cex4Obj cex4Con one_lt_two (by norm_num)
        (by norm_num) x1 x2]
      rw [gradient_subproblemObj cex4Obj cex4Con one_lt_two 10 x1 (71 / 5) x2, hf_grad x1, hx1_0,
        hF_fderiv x1, hx1_0, hd1, linCon_apply, hcon_1, hF_fderiv x1, hx1_0, hd1, hx2_sub]
      norm_num [ContinuousLinearMap.adjoint_id]
      ext i; fin_cases i
      simp [signedPowVec_ofLp_apply, signedPowScalar_apply, e0]
      norm_num [Real.sign_of_pos]
    · change penaltyFun cex4Obj cex4Con 2 10 x2 ≤
        linPenaltyModel cex4Obj cex4Con 2 10 x2 x1 + ((71 / 5 : ℝ) / 2) * ‖x2 - x1‖ ^ 2
      linarith
  · dsimp only [cex4Seq, cex4Beta]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [isMinOn_subproblemObj_iff_gradient_eq_zero cex4Obj cex4Con one_lt_two (by norm_num)
        (by norm_num) x2 x2]
      rw [gradient_subproblemObj_self one_lt_two 10 (71 / 5) (hf_diff x2) (hF_diff x2),
        gradient_penaltyFun one_lt_two 10 (hf_diff x2) (hF_diff x2), hf_grad x2, hx2_0,
        hF_fderiv x2, hx2_0, hd2, hcon_2]
      norm_num [ContinuousLinearMap.adjoint_id]
      ext i; fin_cases i
      simp [signedPowVec_ofLp_apply, signedPowScalar_apply]
    · rw [linPenaltyModel_self, sub_self, norm_zero]; ring_nf; exact le_rfl

private lemma norm_gradient_penaltyFun_cex4_x1 :
    ‖gradient (penaltyFun cex4Obj cex4Con 2 10) (cex4Seq 1)‖ = 121 / 20 := by
  let x1 : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hx1_0 : x1.ofLp 0 = 1 / 2 := by simp [x1]
  have hf_diff : Differentiable ℝ cex4Obj := cex4Obj_props.1.differentiable one_ne_zero
  have hF_diff : Differentiable ℝ cex4Con := cex4Con_props.1.differentiable one_ne_zero
  have hf_grad : gradient cex4Obj x1 = EuclideanSpace.single 0 (1 / 20) := by
    rw [(cex4Obj_props.2.2.2 x1).gradient, hx1_0]; norm_num
  have hF_fderiv : fderiv ℝ cex4Con x1 =
      (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [(cex4Con_props.2 x1).fderiv, hx1_0]; dsimp only [cex4ShiftDeriv]; norm_num
  have hcon_1 : cex4Con x1 = EuclideanSpace.single 0 (3 / 5) := by
    ext i; fin_cases i; simp [cex4Con, cex4ShiftPoly, hx1_0]; norm_num
  change ‖gradient (penaltyFun cex4Obj cex4Con 2 10) x1‖ = 121 / 20
  rw [gradient_penaltyFun one_lt_two 10 (hf_diff x1) (hF_diff x1), hf_grad, hF_fderiv, hcon_1]
  norm_num [ContinuousLinearMap.adjoint_id]
  have heq : EuclideanSpace.single (0 : Fin 1) (1 / 20) +
      (10 : ℝ) • signedPowVec 1 (EuclideanSpace.single 0 (3 / 5)) =
      EuclideanSpace.single (0 : Fin 1) (121 / 20) := by
    ext i; fin_cases i
    simp [signedPowVec_ofLp_apply, signedPowScalar_apply]
    norm_num [Real.sign_of_pos]
  rw [heq, PiLp.norm_single]; norm_num

/-- Disconnected compact ball-union counterexample showing that the post-step penalty gradient
bound requires segment containment: even for $n = m = 1$ and $q = 2$, on the compact three-ball
union $S = \overline{B}(0, 10^{-8}) \cup \overline{B}(\frac{1}{4} e_0, 10^{-8}) \cup
\overline{B}(\frac{1}{2} e_0, 10^{-8})$ where all Section 2 and Section 4 standing assumptions
(`ContDiff ℝ 1`, `IsWellPosedProblem`, `HasCompactSublevels`, `HasLocalSmoothLICQOn`,
`BoundedOnUnitViolation` with $f(x_0) \le \bar{\alpha}$, `PenaltyLowerBound`, `InitViolationBound`,
`BddAbove`) hold, there exists a valid `IsQLPSequence` $(x_k, \beta_k)$ in $\mathrm{int}(S)$ whose
first post-step penalty gradient norm strictly exceeds the Taylor-remainder upper bound. -/
theorem exists_counterexample_nonconvex_compact_set_lemma4_2 :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 1)))
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (β : ℕ → ℝ)
      (Mf MF Lf LF : ℝ),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧
      IsCompact S ∧ (∀ k, x k ∈ interior S) ∧
      IsWellPosedProblem f F ∧ HasCompactSublevels f ∧
      HasLocalSmoothLICQOn f F S Mf MF Lf LF ∧
      BoundedOnUnitViolation f F 1 ∧ f (x 0) ≤ 1 ∧
      PenaltyLowerBound 2 0 10 ∧ InitViolationBound F 2 10 5 (x 0) ∧
      IsQLPSequence f F 2 10 1 x β ∧
      BddAbove (Set.range fun k : ℕ ↦ β (k + 1)) ∧
      gradBoundConst 1 2 10 MF LF * ‖stepDiff x 1‖ ^ (2 * ((2 : ℝ) - 1)) +
        gradBoundGamma 1 2 10 Lf LF (penaltyFun f F 2 10 (x 0) - objInf f) (β 1) *
          ‖stepDiff x 1‖ <
        ‖gradient (penaltyFun f F 2 10) (x 1)‖ := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  obtain ⟨hf_cd, hf_sub, hf_inf, _⟩ := cex4Obj_props
  obtain ⟨hF_cd, _⟩ := cex4Con_props
  have hr_pos : 0 < cex4Radius := by dsimp only [cex4Radius]; positivity
  have hS_comp : IsCompact cex4Set :=
    ((isCompact_closedBall 0 cex4Radius).union
      (isCompact_closedBall ((1 / 4 : ℝ) • e0) cex4Radius)).union
      (isCompact_closedBall ((1 / 2 : ℝ) • e0) cex4Radius)
  have hx_int : ∀ k, cex4Seq k ∈ interior cex4Set := fun k ↦ by
    rcases k with _ | _ | k
    · exact isOpen_ball.subset_interior_iff.mpr
        (ball_subset_closedBall.trans (subset_union_left.trans subset_union_left))
        (mem_ball_self hr_pos)
    · exact isOpen_ball.subset_interior_iff.mpr
        (ball_subset_closedBall.trans subset_union_right) (mem_ball_self hr_pos)
    · exact isOpen_ball.subset_interior_iff.mpr
        (ball_subset_closedBall.trans (subset_union_right.trans subset_union_left))
        (mem_ball_self hr_pos)
  have hfeas : (feasibleSet cex4Con).Nonempty := by
    refine ⟨(1 / 4 : ℝ) • e0, (mem_feasibleSet_iff cex4Con).mpr ?_⟩
    ext i; fin_cases i; simp [cex4Con, cex4ShiftPoly, e0]
  have hwp : IsWellPosedProblem cex4Obj cex4Con :=
    ⟨hfeas, (bddBelow_range_of_hasCompactSublevels hf_sub).mono (Set.image_subset_range _ _)⟩
  have hfx0 : cex4Obj (cex4Seq 0) ≤ 1 := by
    change cex4Obj 0 ≤ 1; simp [cex4Obj, cex4ObjPoly]; norm_num
  have hcon0 : cex4Con 0 = EuclideanSpace.single 0 (-1) := by
    ext i; fin_cases i; simp [cex4Con, cex4ShiftPoly]; norm_num
  have hinit : InitViolationBound cex4Con 2 10 5 (cex4Seq 0) := by
    refine ⟨by norm_num, ?_⟩
    change lqNormPow 2 (cex4Con 0) ≤ min 1 (2 * 5 / 10)
    rw [hcon0, lqNormPow_apply]; simp; norm_num
  have hBdd : BddAbove (Set.range fun k : ℕ ↦ cex4Beta (k + 1)) := by
    refine ⟨71 / 5, ?_⟩; rintro _ ⟨k, rfl⟩
    rcases k with _ | k <;> dsimp only [cex4Beta] <;> norm_num
  have hstep1 : ‖stepDiff cex4Seq 1‖ = 1 / 2 := by
    rw [stepDiff_succ]; change ‖(1 / 2 : ℝ) • e0 - 0‖ = 1 / 2
    rw [sub_zero, norm_smul, show ‖e0‖ = 1 by simp [e0], Real.norm_of_nonneg (by norm_num),
      mul_one]
  have hc_val : gradBoundConst 1 2 10 2 (1 / 20) = 3 / 2 := by
    rw [gradBoundConst_apply]; norm_num
  let D : ℝ := penaltyFun cex4Obj cex4Con 2 10 0 - objInf cex4Obj
  have hD_nn : 0 ≤ D :=
    sub_nonneg.mpr ((objInf_le hf_sub 0).trans
      (le_penaltyFun cex4Obj cex4Con 0 (by norm_num) zero_lt_two))
  have hpen0 : penaltyFun cex4Obj cex4Con 2 10 0 = 801 / 160 := by
    rw [penaltyFun_apply, hcon0, lqNormPow_apply]; simp [cex4Obj, cex4ObjPoly]; norm_num
  have hD_le : D ≤ 81 / 16 := by dsimp only [D]; linarith
  have hg_le : gradBoundGamma 1 2 10 (1 / 5) (1 / 20) D (cex4Beta 1) ≤ 1729 / 160 := by
    rw [gradBoundGamma_apply]
    dsimp only [cex4Beta]
    have hD_sqrt : D ^ (((2 : ℝ) - 1) / 2) ≤ 9 / 4 := by
      rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt hD_nn, Real.sqrt_nonneg D]
    have h20_sqrt : (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (10 : ℝ) ^ (1 / (2 : ℝ)) ≤ 9 / 2 := by
      rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 10 = 20 by norm_num]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20), Real.sqrt_nonneg 20]
    simp only [Nat.cast_one, Real.one_rpow]
    have hprod : 1 * (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (1 / 20) * (10 : ℝ) ^ (1 / (2 : ℝ)) *
        D ^ (((2 : ℝ) - 1) / 2) ≤ (1 / 20) * (9 / 2) * (9 / 4) := by
      calc 1 * (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (1 / 20) * (10 : ℝ) ^ (1 / (2 : ℝ)) *
            D ^ (((2 : ℝ) - 1) / 2)
          = (1 / 20) * ((2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (10 : ℝ) ^ (1 / (2 : ℝ))) *
              D ^ (((2 : ℝ) - 1) / 2) := by ring
        _ ≤ (1 / 20) * (9 / 2) * (9 / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h20_sqrt (by norm_num)) hD_sqrt
              (by positivity) (by norm_num)
    linarith
  refine ⟨cex4Obj, cex4Con, cex4Set, cex4Seq, cex4Beta, 1, 2, 1 / 5, 1 / 20, hf_cd, hF_cd,
    hS_comp, hx_int, hwp, hf_sub, hasLocalSmoothLICQOn_cex4, boundedOnUnitViolation_cex4, hfx0,
    ⟨le_rfl, by norm_num⟩, hinit, isQLPSequence_cex4, hBdd, ?_⟩
  rw [hstep1, norm_gradient_penaltyFun_cex4_x1]
  have hp2 : (1 / 2 : ℝ) ^ (2 * ((2 : ℝ) - 1)) = 1 / 4 := by
    rw [show 2 * ((2 : ℝ) - 1) = (2 : ℝ) by norm_num, Real.rpow_two]; norm_num
  rw [hp2, hc_val]
  change (3 / 2 : ℝ) * (1 / 4) +
      gradBoundGamma 1 2 10 (1 / 5) (1 / 20) D (cex4Beta 1) * (1 / 2) < 121 / 20
  linarith

end DisconnectedGradientCounterexample

end Papers.arxiv_2503_08522
