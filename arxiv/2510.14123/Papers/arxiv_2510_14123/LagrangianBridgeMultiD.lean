module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2510_14123.Defs
public import Papers.arxiv_2510_14123.WassersteinBridge

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone

/-!
# Multi-Dimensional Convexity Estimates, Eulerian--Lagrangian Bridge, and Conservation Laws

Multi-dimensional `(λ, Λ)`-convexity consequences `(1.10)`, the classical multi-dimensional
Eulerian-to-Lagrangian correspondence (Liouville determinant formula, mass transport pushforward,
and Lagrangian momentum equation), and macroscopic conservation laws (momentum conservation and
linear center-of-mass evolution) for José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse,
*Exponential and algebraic decay in Euler--alignment system with nonlocal interaction forces*
(`arXiv:2510.14123`, Sections 1.1.3 and 6).

## Main declarations

- Section 1: `IsLambdaLambdaConvex.continuous_gradient`, `IsLambdaLambdaConvex.gradient_neg`,
  `IsLambdaLambdaConvex.gradient_zero`, `IsLambdaLambdaConvex.sub_sub_inner_bounds`,
  `IsLambdaLambdaConvex.quadratic_bounds`, `IsLambdaLambdaConvex.norm_gradient_sub_le`,
  `IsLambdaLambdaConvex.norm_gradient_le`.
- Section 2: `IsCommWeight.measurable_comp_norm`, `ae_pos_of_densityMeasure`,
  `hasDerivWithinAt_integral_Icc_of_dominated`, `IsLagrangianSolMultiD.isProbabilityMeasure`,
  `IsLagrangianSolMultiD.memLp_eta`, `IsLagrangianSolMultiD.memLp_v`,
  `IsLagrangianSolMultiD.integrable_forces_prod`, `IsLagrangianSolMultiD.momentum_conserved`,
  `IsLagrangianSolMultiD.centerOfMass_linear`.
- Section 3: `IsClassicalEulerAlignmentMultiD.exists_lagrangian`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix.Norms.Operator

public section

namespace Papers.arxiv_2510_14123

/-! ### Section 1: Consequences of multi-dimensional `(λ, Λ)`-convexity -/

/-- A `(λ, Λ)`-convex potential is Fréchet differentiable everywhere. -/
theorem IsLambdaLambdaConvex.hasFDerivAt {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt W (fderiv ℝ W x) x :=
  ((isLambdaLambdaConvex_iff W lam Lam).mp hW |>.2.2.1.differentiable one_ne_zero x).hasFDerivAt

/-- A `(λ, Λ)`-convex potential has `gradient W x` as its gradient at every `x`. -/
theorem IsLambdaLambdaConvex.hasGradientAt {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt W (gradient W x) x :=
  ((isLambdaLambdaConvex_iff W lam Lam).mp hW |>.2.2.1.differentiable one_ne_zero x).hasGradientAt

/-- The gradient of a `(λ, Λ)`-convex potential is continuous. -/
theorem IsLambdaLambdaConvex.continuous_gradient {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) : Continuous (gradient W) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (((isLambdaLambdaConvex_iff W lam Lam).mp hW).2.2.1.continuous_fderiv one_ne_zero))

/-- An even `C¹` `(λ, Λ)`-convex potential has an odd gradient: `∇W(-x) = -∇W(x)`. -/
theorem IsLambdaLambdaConvex.gradient_neg {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) (x : EuclideanSpace ℝ (Fin d)) :
    gradient W (-x) = -gradient W x := by
  have hcomp : HasFDerivAt (fun y ↦ W (-y))
      ((fderiv ℝ W (-x)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (hW.hasFDerivAt (-x)).comp x (hasFDerivAt_id x).neg
  rw [show (fun y ↦ W (-y)) = W from funext ((isLambdaLambdaConvex_iff W lam Lam).mp hW).2.2.2.1]
    at hcomp
  have hf : fderiv ℝ W x = -(fderiv ℝ W (-x)) := by rw [hcomp.fderiv]; ext v; simp
  have hdual := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm hf
  rw [map_neg] at hdual
  change gradient W x = -(gradient W (-x)) at hdual
  rw [hdual, neg_neg]

/-- The gradient of an even `C¹` `(λ, Λ)`-convex potential vanishes at the origin. -/
theorem IsLambdaLambdaConvex.gradient_zero {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) : gradient W 0 = 0 := by
  have h := hW.gradient_neg 0; rw [neg_zero] at h
  have h2 : (2 : ℝ) • gradient W 0 = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Two-sided quadratic Taylor bounds for a `(λ, Λ)`-convex potential:
`(λ / 2) ‖x - y‖² ≤ W(x) - W(y) - ⟨∇W(y), x - y⟩ ≤ (Λ / 2) ‖x - y‖²`. -/
theorem IsLambdaLambdaConvex.sub_sub_inner_bounds {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) (x y : EuclideanSpace ℝ (Fin d)) :
    (lam / 2) * ‖x - y‖ ^ 2 ≤ W x - W y - inner ℝ (gradient W y) (x - y) ∧
    W x - W y - inner ℝ (gradient W y) (x - y) ≤ (Lam / 2) * ‖x - y‖ ^ 2 := by
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  set g : ℝ → ℝ := fun s ↦ W (y + s • (x - y)) - W y - s * inner ℝ (gradient W y) (x - y)
  set g' : ℝ → ℝ := fun s ↦ inner ℝ (gradient W (y + s • (x - y)) - gradient W y) (x - y)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp
      (hW.hasGradientAt (y + s • (x - y)))).comp_hasDerivAt s hline
    change HasDerivAt (fun t : ℝ ↦ W (y + t • (x - y)))
      ((InnerProductSpace.toDual ℝ _ (gradient W (y + s • (x - y)))) (x - y)) s at hfd
    rw [InnerProductSpace.toDual_apply_apply] at hfd
    have hlin : HasDerivAt (fun t : ℝ ↦ t * inner ℝ (gradient W y) (x - y))
        (inner ℝ (gradient W y) (x - y)) s := by
      simpa using (hasDerivAt_id s).mul_const (inner ℝ (gradient W y) (x - y))
    exact ((hfd.sub_const (W y)).sub hlin).congr_deriv (by simp [g', inner_sub_left])
  have hg'_cont : Continuous g' :=
    ((hW.continuous_gradient.comp (continuous_const.add
      (continuous_id.smul continuous_const))).sub continuous_const).inner continuous_const
  have hftc : ∫ s in (0 : ℝ)..1, g' s = W x - W y - inner ℝ (gradient W y) (x - y) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (hg'_cont.intervalIntegrable 0 1)]; simp [g]
  have hbounds : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      lam * s * ‖x - y‖ ^ 2 ≤ g' s ∧ g' s ≤ Lam * s * ‖x - y‖ ^ 2 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [g']
    · have hconv := hW'.2.2.2.2 (y + s • (x - y)) y
      rw [show (y + s • (x - y)) - y = s • (x - y) by abel, norm_smul,
        Real.norm_of_nonneg hs_pos.le, inner_smul_right] at hconv
      exact ⟨le_of_mul_le_mul_left (by nlinarith [hconv.1]) hs_pos,
        le_of_mul_le_mul_left (by nlinarith [hconv.2]) hs_pos⟩
  have hint_c : ∀ c : ℝ, ∫ s in (0 : ℝ)..1, (c * s * ‖x - y‖ ^ 2) = (c / 2) * ‖x - y‖ ^ 2 := by
    intro c
    rw [show (fun s : ℝ ↦ c * s * ‖x - y‖ ^ 2) = fun s ↦ (c * ‖x - y‖ ^ 2) * s from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]
    rw [integral_id]; ring
  rw [← hftc, ← hint_c lam, ← hint_c Lam]
  exact ⟨intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1)
      (hg'_cont.intervalIntegrable 0 1) fun s hs ↦ (hbounds s hs).1,
    intervalIntegral.integral_mono_on zero_le_one (hg'_cont.intervalIntegrable 0 1)
      (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1)
      fun s hs ↦ (hbounds s hs).2⟩

/-- Two-sided quadratic potential bounds (`LT_hydro_final_v2.tex:470`):
`(λ / 2) ‖x‖² ≤ W(x) - W(0) ≤ (Λ / 2) ‖x‖²`. -/
theorem IsLambdaLambdaConvex.quadratic_bounds {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) (x : EuclideanSpace ℝ (Fin d)) :
    (lam / 2) * ‖x‖ ^ 2 ≤ W x - W 0 ∧ W x - W 0 ≤ (Lam / 2) * ‖x‖ ^ 2 := by
  simpa [hW.gradient_zero] using hW.sub_sub_inner_bounds x 0

/-- The gradient of a `(λ, Λ)`-convex potential is `Λ`-Lipschitz:
`‖∇W(x) - ∇W(y)‖ ≤ Λ ‖x - y‖`. -/
theorem IsLambdaLambdaConvex.norm_gradient_sub_le {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient W x - gradient W y‖ ≤ Lam * ‖x - y‖ := by
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hLam : 0 < Lam := lt_of_lt_of_le hW'.1 hW'.2.1
  set v : EuclideanSpace ℝ (Fin d) := gradient W x - gradient W y
  set u : EuclideanSpace ℝ (Fin d) := -(1 / Lam) • v
  have hlow_nonneg : 0 ≤ W (x + u) - W y - inner ℝ (gradient W y) ((x + u) - y) :=
    le_trans (by positivity [hW'.1]) (hW.sub_sub_inner_bounds (x + u) y).1
  have hstep := (hW.sub_sub_inner_bounds (x + u) x).2
  rw [add_sub_cancel_left] at hstep
  have hsplit : W (x + u) - W y - inner ℝ (gradient W y) ((x + u) - y) =
      (W x - W y - inner ℝ (gradient W y) (x - y)) +
        (W (x + u) - W x - inner ℝ (gradient W x) u) + inner ℝ v u := by
    rw [show (x + u) - y = (x - y) + u by abel, inner_add_right, inner_sub_left]; ring
  have hvu : inner ℝ v u = -(1 / Lam) * ‖v‖ ^ 2 := by
    simp only [u, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hu_norm : (Lam / 2) * ‖u‖ ^ 2 = (1 / (2 * Lam)) * ‖v‖ ^ 2 := by
    simp only [u, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Lam)]; field_simp
  have hcomb : 0 ≤ (Lam / 2) * ‖x - y‖ ^ 2 + (1 / (2 * Lam)) * ‖v‖ ^ 2 - (1 / Lam) * ‖v‖ ^ 2 := by
    linarith [hlow_nonneg, hsplit, (hW.sub_sub_inner_bounds x y).2, hstep, hvu, hu_norm]
  have hsq : ‖v‖ ^ 2 ≤ (Lam * ‖x - y‖) ^ 2 := by
    have hmul := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Lam) hcomb
    have halg : 2 * Lam * ((Lam / 2) * ‖x - y‖ ^ 2 + (1 / (2 * Lam)) * ‖v‖ ^ 2 -
        (1 / Lam) * ‖v‖ ^ 2) = (Lam * ‖x - y‖) ^ 2 - ‖v‖ ^ 2 := by field_simp; ring
    linarith
  nlinarith [sq_nonneg (‖v‖ - Lam * ‖x - y‖), norm_nonneg v,
    mul_nonneg hLam.le (norm_nonneg (x - y))]

/-- Linear growth bound for the gradient of a `(λ, Λ)`-convex potential: `‖∇W(x)‖ ≤ Λ ‖x‖`. -/
theorem IsLambdaLambdaConvex.norm_gradient_le {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hW : IsLambdaLambdaConvex W lam Lam) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient W x‖ ≤ Lam * ‖x‖ := by
  simpa [hW.gradient_zero] using hW.norm_gradient_sub_le x 0

/-! ### Section 2: Weight measurability, density positivity, and conservation laws -/

/-- Any radial communication weight `φ` satisfying `IsCommWeight φ` is Borel measurable on
`[0, ∞)`, and hence `x ↦ φ ‖x‖` is Borel measurable on any normed space. -/
theorem IsCommWeight.measurable_comp_norm {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {φ : ℝ → ℝ} (hφ : IsCommWeight φ) :
    Measurable (fun x : E ↦ φ ‖x‖) := by
  have hφ' := (isCommWeight_iff φ).mp hφ
  have hmeas_Ici : Measurable (fun r : ℝ ↦ if 0 ≤ r then φ r else 0) := by
    have hmeas_Ioi : Measurable (fun r : ℝ ↦ if 0 < r then φ r else 0) := by
      have hpiece : ∀ n : ℕ, Measurable (fun r : ℝ ↦
          if (1 : ℝ) / ((n : ℝ) + 1) ≤ r then φ r else φ (1 / ((n : ℝ) + 1))) := fun n ↦ by
        refine Antitone.measurable fun a b hab ↦ ?_
        set c : ℝ := 1 / ((n : ℝ) + 1)
        have hc : 0 < c := by positivity
        by_cases ha : c ≤ a
        · have hb : c ≤ b := ha.trans hab
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
          exact hφ'.2 (lt_of_lt_of_le hc ha) (lt_of_lt_of_le hc hb) hab
        · by_cases hb : c ≤ b
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
            exact hφ'.2 hc (lt_of_lt_of_le hc hb) hb
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      have hlim : ∀ r : ℝ, Tendsto (fun n : ℕ ↦ if (1 : ℝ) / ((n : ℝ) + 1) ≤ r then φ r else 0)
          atTop (𝓝 (if 0 < r then φ r else 0)) := fun r ↦ by
        by_cases hr : 0 < r
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ r :=
            (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hle h).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
          refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
          have hlt : r < (1 : ℝ) / ((n : ℝ) + 1) := lt_of_le_of_lt (not_lt.mp hr) (by positivity)
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)).symm
      refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr hlim)
      have hsub : (fun r : ℝ ↦ if (1 : ℝ) / ((n : ℝ) + 1) ≤ r then φ r else 0) =
          Set.indicator (Set.Ici ((1 : ℝ) / ((n : ℝ) + 1)))
            (fun r ↦ if (1 : ℝ) / ((n : ℝ) + 1) ≤ r then φ r else φ (1 / ((n : ℝ) + 1))) := by
        ext r
        by_cases h : (1 : ℝ) / ((n : ℝ) + 1) ≤ r
        · rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
        · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
      exact hsub ▸ (hpiece n).indicator measurableSet_Ici
    have heq : (fun r : ℝ ↦ if 0 ≤ r then φ r else 0) =
        fun r ↦ (if r = 0 then φ 0 else 0) + (if 0 < r then φ r else 0) := by
      ext r
      rcases lt_trichotomy r 0 with hlt | rfl | hgt
      · simp [not_le.mpr hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt.le, hgt.ne', hgt]
    exact heq ▸ (Measurable.ite (measurableSet_singleton 0)
      measurable_const measurable_const).add hmeas_Ioi
  have hcomp : (fun x : E ↦ φ ‖x‖) = (fun r : ℝ ↦ if 0 ≤ r then φ r else 0) ∘ norm :=
    funext fun x ↦ by simp [norm_nonneg]
  exact hcomp ▸ hmeas_Ici.comp continuous_norm.measurable

/-- A nonnegative continuous density `ρ` is strictly positive almost everywhere with respect to
`densityMeasure ρ`. -/
theorem ae_pos_of_densityMeasure {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {ρ : E → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ) :
    ∀ᵐ x ∂densityMeasure ρ, 0 < ρ x := by
  rw [ae_iff]
  have hset : {x | ¬ 0 < ρ x} = {x | ρ x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h ↦ le_antisymm h (hρ0 x), fun h ↦ h.le⟩
  have hm : MeasurableSet {x | ρ x = 0} := (isClosed_eq hρc continuous_const).measurableSet
  rw [hset, densityMeasure_def, withDensity_apply _ hm]
  refine (setLIntegral_eq_zero_iff' hm hρc.measurable.ennreal_ofReal.aemeasurable).2 ?_
  filter_upwards with x hx
  simp [Set.mem_ofPred_eq.mp hx]

/-- The initial measure `densityMeasure ρ₀` of a multi-dimensional Lagrangian solution is a
probability measure. -/
theorem IsLagrangianSolMultiD.isProbabilityMeasure {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) :
    IsProbabilityMeasure (densityMeasure ρ₀) :=
  isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass

/-- Continuity of `x ↦ η t x`. -/
theorem IsLagrangianSolMultiD.continuous_eta {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (t : ℝ) : Continuous (η t) :=
  h.eta_cont.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `x ↦ v t x`. -/
theorem IsLagrangianSolMultiD.continuous_v {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (t : ℝ) : Continuous (v t) :=
  h.v_cont.comp (continuous_const.prodMk continuous_id)

/-- Square-integrability of `η t` under `densityMeasure ρ₀` for `t ≥ 0`. -/
theorem IsLagrangianSolMultiD.memLp_eta {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (η t) 2 (densityMeasure ρ₀) := by
  obtain ⟨M, hMint, hM⟩ := h.moment_bound t ht
  refine (memLp_two_iff_integrable_sq_norm (h.continuous_eta t).aestronglyMeasurable).2 ?_
  refine hMint.mono' ((h.continuous_eta t).norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith [hM t ⟨ht, le_rfl⟩ x, sq_nonneg ‖v t x‖]

/-- Square-integrability of `v t` under `densityMeasure ρ₀` for `t ≥ 0`. -/
theorem IsLagrangianSolMultiD.memLp_v {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (v t) 2 (densityMeasure ρ₀) := by
  obtain ⟨M, hMint, hM⟩ := h.moment_bound t ht
  refine (memLp_two_iff_integrable_sq_norm (h.continuous_v t).aestronglyMeasurable).2 ?_
  refine hMint.mono' ((h.continuous_v t).norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith [hM t ⟨ht, le_rfl⟩ x, sq_nonneg ‖η t x‖]

/-- Integrability of `η t` under `densityMeasure ρ₀` for `t ≥ 0`. -/
theorem IsLagrangianSolMultiD.integrable_eta {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (η t) (densityMeasure ρ₀) := by
  have := h.isProbabilityMeasure
  exact (h.memLp_eta ht).integrable one_le_two

/-- Integrability of `v t` under `densityMeasure ρ₀` for `t ≥ 0`. -/
theorem IsLagrangianSolMultiD.integrable_v {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (v t) (densityMeasure ρ₀) := by
  have := h.isProbabilityMeasure
  exact (h.memLp_v ht).integrable one_le_two

/-- Anti-symmetry cancellation of the double integral `∬ f(x, y) dμ dμ = 0` when
`f(y, x) = -f(x, y)`. -/
theorem integral_prod_eq_zero_of_antisymm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ]
    {f : α × α → E} (hsymm : ∀ x y, f (y, x) = -f (x, y)) :
    ∫ p, f p ∂(μ.prod μ) = 0 := by
  have hswap : ∫ p, f p ∂(μ.prod μ) = ∫ p, f p.swap ∂(μ.prod μ) := (integral_prod_swap f).symm
  have hneg : ∫ p, f p.swap ∂(μ.prod μ) = -(∫ p, f p ∂(μ.prod μ)) := by
    rw [show (fun p : α × α ↦ f p.swap) = fun p ↦ -f p from funext fun ⟨x, y⟩ ↦ hsymm x y,
      integral_neg]
  have h2 : (2 : ℝ) • ∫ p, f p ∂(μ.prod μ) = 0 := by
    rw [two_smul]
    exact (congrArg _ hswap).trans ((congrArg _ hneg).trans (add_neg_cancel _))
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- A function on `[0, t]` whose derivative within `[0, t]` vanishes everywhere is constant on
`[0, t]`. -/
private theorem eq_of_hasDerivWithinAt_zero_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt f 0 (Set.Icc 0 t) s) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hf s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hpos s hs)]
        ext; simp)
      ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩

/-- Differentiating a parametric Bochner integral under the integral sign on `[0, T]` via the
dominated convergence theorem and the mean value theorem. -/
theorem hasDerivWithinAt_integral_Icc_of_dominated {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {F F' : ℝ → α → E} {B : α → ℝ} {T s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hF_meas : ∀ τ ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F τ) μ)
    (hF_int : Integrable (F s) μ)
    (hB_int : Integrable B μ)
    (hbound : ∀ᵐ x ∂μ, ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖F' τ x‖ ≤ B x)
    (hdiff : ∀ᵐ x ∂μ, ∀ τ ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u ↦ F u x) (F' τ x) (Set.Icc 0 T) τ) :
    HasDerivWithinAt (fun τ ↦ ∫ x, F τ x ∂μ) (∫ x, F' s x ∂μ) (Set.Icc 0 T) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hF_int_all : ∀ τ ∈ Set.Icc (0 : ℝ) T, Integrable (F τ) μ := fun τ hτ ↦ by
    have hdiff_int : Integrable (fun x ↦ F τ x - F s x) μ := by
      refine (hB_int.mul_const |τ - s|).mono' ((hF_meas τ hτ).sub (hF_meas s hs)) ?_
      filter_upwards [hbound, hdiff] with x hbx hdx
      have hlip := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ hdx u hu) (fun u hu ↦ hbx u hu) hs hτ
      simpa [Real.norm_eq_abs] using hlip
    exact (show (fun x ↦ F τ x - F s x + F s x) = F τ from funext fun _ ↦ sub_add_cancel _ _) ▸
      hdiff_int.add hF_int
  have hslope_eq : ∀ τ ∈ Set.Icc (0 : ℝ) T \ {s},
      slope (fun u ↦ ∫ x, F u x ∂μ) s τ = ∫ x, slope (fun u ↦ F u x) s τ ∂μ := fun τ hτ ↦ by
    rw [slope_def_module, show (fun x ↦ slope (fun u ↦ F u x) s τ) =
        fun x ↦ (τ - s)⁻¹ • (F τ x - F s x) from funext fun _ ↦ slope_def_module _ _ _,
      integral_smul, integral_sub (hF_int_all τ hτ.1) hF_int]
  refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun τ x ↦ slope (fun u ↦ F u x) s τ) B ?_ ?_ hB_int ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [show (fun x ↦ slope (fun u ↦ F u x) s τ) = fun x ↦ (τ - s)⁻¹ • (F τ x - F s x) from
      funext fun _ ↦ slope_def_module _ _ _]
    exact ((hF_meas τ hτ.1).sub (hF_meas s hs)).const_smul (τ - s)⁻¹
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards [hbound, hdiff] with x hbx hdx
    have hne : τ - s ≠ 0 := sub_ne_zero.mpr hτ.2
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
    have hlip := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ hdx u hu) (fun u hu ↦ hbx u hu) hs hτ.1
    rw [Real.norm_eq_abs] at hlip
    calc |τ - s|⁻¹ * ‖F τ x - F s x‖ ≤ |τ - s|⁻¹ * (B x * |τ - s|) := by gcongr
      _ = B x := by rw [mul_comm (B x), ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hne), one_mul]
  · filter_upwards [hdiff] with x hdx
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hdx s hs)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hslope_eq τ hτ).symm

/-- Integrability of `(x, y) ↦ ∇W(η s x - η s y)` and `(x, y) ↦ φ ‖η s x - η s y‖ • (v s x - v s y)`
on `(densityMeasure ρ₀).prod (densityMeasure ρ₀)`. -/
theorem IsLagrangianSolMultiD.integrable_forces_prod {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gradient W (η s p.1 - η s p.2)) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ ‖η s p.1 - η s p.2‖ • (v s p.1 - v s p.2))
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hW'.1 hW'.2.1
  set μ₀ := densityMeasure ρ₀
  obtain ⟨M, hMint, hM⟩ := h.moment_bound s hs
  obtain ⟨G, hGint, hG⟩ := h.align_bound s hs
  have hnorm_le : ∀ x, ‖η s x‖ ≤ 1 + M x := fun x ↦ by
    have hsq : ‖η s x‖ ^ 2 ≤ M x := by linarith [hM s ⟨hs, le_rfl⟩ x, sq_nonneg ‖v s x‖]
    nlinarith [sq_nonneg (‖η s x‖ - 1)]
  constructor
  · have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Lam * (1 + M p.1 + (1 + M p.2))) (μ₀.prod μ₀) :=
      ((((integrable_const (1 : ℝ)).add hMint).comp_fst μ₀).add
        (((integrable_const (1 : ℝ)).add hMint).comp_snd μ₀)).const_mul Lam
    refine hdom.mono' (hW.continuous_gradient.comp
      (((h.continuous_eta s).comp continuous_fst).sub
        ((h.continuous_eta s).comp continuous_snd))).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    calc ‖gradient W (η s p.1 - η s p.2)‖
        ≤ Lam * ‖η s p.1 - η s p.2‖ := hW.norm_gradient_le _
      _ ≤ Lam * (‖η s p.1‖ + ‖η s p.2‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ Lam * (1 + M p.1 + (1 + M p.2)) := by gcongr; exacts [hnorm_le p.1, hnorm_le p.2]
  · have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ ‖η s p.1 - η s p.2‖) :=
      hφ.measurable_comp_norm.comp
        (((h.continuous_eta s).comp continuous_fst).sub
          ((h.continuous_eta s).comp continuous_snd)).measurable
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v s p.1 - v s p.2) :=
      (((h.continuous_v s).comp continuous_fst).sub
        ((h.continuous_v s).comp continuous_snd)).measurable
    refine hGint.mono' (hm1.smul hm2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hφ'.1 _ (norm_nonneg _))]
    have h1le : (1 : ℝ) ≤ 1 + ‖η s p.1‖ + ‖v s p.1‖ := by
      linarith [norm_nonneg (η s p.1), norm_nonneg (v s p.1)]
    exact (le_mul_of_one_le_left
      (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _)) h1le).trans
      (hG s ⟨hs, le_rfl⟩ p.1 p.2)

/-- Conservation of total momentum for a multi-dimensional Lagrangian solution with `(λ, Λ)`-convex
potential and radial communication weight: `∫ v(t, x) dμ₀(x) = u_∞` for all `t ≥ 0`. -/
theorem IsLagrangianSolMultiD.momentum_conserved {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, v t x ∂densityMeasure ρ₀ = asympVelocity (densityMeasure ρ₀) (v 0) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  set μ₀ := densityMeasure ρ₀
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hW'.1 hW'.2.1
  set F : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ∫ x, v s x ∂μ₀
  have hderiv_zero : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt F 0 (Set.Icc 0 t) s := fun s hs ↦ by
    obtain ⟨M, hMint, hM⟩ := h.moment_bound t ht
    obtain ⟨G, hGint, hG⟩ := h.align_bound t ht
    set g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun τ x ↦ -(∫ y, gradient W (η τ x - η τ y) ∂μ₀) -
        ∫ y, φ ‖η τ x - η τ y‖ • (v τ x - v τ y) ∂μ₀
    set B : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ Lam * (1 + M x + ∫ y, (1 + M y) ∂μ₀) + ∫ y, G (x, y) ∂μ₀
    have hnorm_le : ∀ τ ∈ Set.Icc 0 t, ∀ x, ‖η τ x‖ ≤ 1 + M x := fun τ hτ x ↦ by
      have hsq : ‖η τ x‖ ^ 2 ≤ M x := by linarith [hM τ hτ x, sq_nonneg ‖v τ x‖]
      nlinarith [sq_nonneg (‖η τ x‖ - 1)]
    have hB_int : Integrable B μ₀ :=
      ((((integrable_const (1 : ℝ)).add hMint).add (integrable_const _)).const_mul Lam).add
        hGint.integral_prod_left
    have hbound : ∀ᵐ x ∂μ₀, ∀ τ ∈ Set.Icc 0 t, ‖g τ x‖ ≤ B x := by
      filter_upwards [hGint.prod_right_ae] with x hGx τ hτ
      have hint_rhs : Integrable (fun y ↦ Lam * (1 + M x + (1 + M y))) μ₀ :=
        ((integrable_const (1 + M x)).add ((integrable_const 1).add hMint)).const_mul Lam
      have hdom_w : ∀ y, ‖gradient W (η τ x - η τ y)‖ ≤ Lam * (1 + M x + (1 + M y)) := fun y ↦ by
        calc ‖gradient W (η τ x - η τ y)‖
            ≤ Lam * ‖η τ x - η τ y‖ := hW.norm_gradient_le _
          _ ≤ Lam * (‖η τ x‖ + ‖η τ y‖) := by gcongr; exact norm_sub_le _ _
          _ ≤ Lam * (1 + M x + (1 + M y)) := by gcongr; exacts [hnorm_le τ hτ x, hnorm_le τ hτ y]
      have h1 : ‖∫ y, gradient W (η τ x - η τ y) ∂μ₀‖ ≤ Lam * (1 + M x + ∫ y, (1 + M y) ∂μ₀) := by
        calc ‖∫ y, gradient W (η τ x - η τ y) ∂μ₀‖
            ≤ ∫ y, ‖gradient W (η τ x - η τ y)‖ ∂μ₀ := norm_integral_le_integral_norm _
          _ ≤ ∫ y, Lam * (1 + M x + (1 + M y)) ∂μ₀ :=
              integral_mono (hint_rhs.mono'
                (hW.continuous_gradient.comp
                  (continuous_const.sub (h.continuous_eta τ))).norm.aestronglyMeasurable
                (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom_w y))
                hint_rhs hdom_w
          _ = Lam * (1 + M x + ∫ y, (1 + M y) ∂μ₀) := by
              rw [integral_const_mul,
                show ∫ y, ((1 + M x) + (1 + M y)) ∂μ₀ =
                  (∫ _, (1 + M x) ∂μ₀) + ∫ y, (1 + M y) ∂μ₀ from
                  integral_add (integrable_const _) ((integrable_const (1 : ℝ)).add hMint),
                integral_const, probReal_univ, one_smul]
      have hmeas_a : AEStronglyMeasurable (fun y ↦ φ ‖η τ x - η τ y‖ • (v τ x - v τ y)) μ₀ :=
        ((hφ.measurable_comp_norm.comp
          (continuous_const.sub (h.continuous_eta τ)).measurable).aestronglyMeasurable).smul
          (continuous_const.sub (h.continuous_v τ)).aestronglyMeasurable
      have hdom_a : ∀ y, ‖φ ‖η τ x - η τ y‖ • (v τ x - v τ y)‖ ≤ G (x, y) := fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hφ'.1 _ (norm_nonneg _))]
        exact (le_mul_of_one_le_left (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _))
          (by linarith [norm_nonneg (η τ x), norm_nonneg (v τ x)])).trans (hG τ hτ x y)
      have h2 : ‖∫ y, φ ‖η τ x - η τ y‖ • (v τ x - v τ y) ∂μ₀‖ ≤ ∫ y, G (x, y) ∂μ₀ :=
        (norm_integral_le_integral_norm _).trans (integral_mono
          (hGx.mono' hmeas_a.norm (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom_a y)) hGx hdom_a)
      exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add h1 h2)
    obtain ⟨hint_W, hint_A⟩ := h.integrable_forces_prod hW hφ hs.1
    have hderiv_s : HasDerivWithinAt F (∫ x, g s x ∂μ₀) (Set.Icc 0 t) s :=
      hasDerivWithinAt_integral_Icc_of_dominated hs
        (fun τ _ ↦ (h.continuous_v τ).aestronglyMeasurable)
        (h.integrable_v hs.1) hB_int hbound
        ((ae_pos_of_densityMeasure h.rho0_nonneg h.rho0_cont).mono fun x hx τ hτ ↦
          (h.hasDerivAt_v τ hτ.1 x hx).hasDerivWithinAt)
    have hW_zero : ∫ x, ∫ y, gradient W (η s x - η s y) ∂μ₀ ∂μ₀ = 0 := by
      rw [← integral_prod _ hint_W]
      exact integral_prod_eq_zero_of_antisymm fun x y ↦ by
        rw [show η s y - η s x = -(η s x - η s y) by abel, hW.gradient_neg]
    have hA_zero : ∫ x, ∫ y, φ ‖η s x - η s y‖ • (v s x - v s y) ∂μ₀ ∂μ₀ = 0 := by
      rw [← integral_prod _ hint_A]
      exact integral_prod_eq_zero_of_antisymm fun x y ↦ by
        rw [norm_sub_rev, show v s y - v s x = -(v s x - v s y) by abel, smul_neg]
    have hg_zero : ∫ x, g s x ∂μ₀ = 0 := by
      have hw1 : Integrable (fun x ↦ -(∫ y, gradient W (η s x - η s y) ∂μ₀)) μ₀ :=
        hint_W.integral_prod_left.fun_neg
      have ha1 : Integrable (fun x ↦ ∫ y, φ ‖η s x - η s y‖ • (v s x - v s y) ∂μ₀) μ₀ :=
        hint_A.integral_prod_left
      simp only [g]
      rw [integral_sub hw1 ha1, integral_neg, hW_zero, hA_zero, neg_zero, sub_zero]
    rwa [hg_zero] at hderiv_s
  rw [asympVelocity_def]
  exact eq_of_hasDerivWithinAt_zero_Icc ht hderiv_zero

/-- Linear evolution of the center of mass for a multi-dimensional Lagrangian solution:
`∫ η(t, x) dμ₀(x) = centerOfMass μ₀ + t • asympVelocity μ₀ (v 0)` for all `t ≥ 0`. -/
theorem IsLagrangianSolMultiD.centerOfMass_linear {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, η t x ∂densityMeasure ρ₀ =
      centerOfMass (densityMeasure ρ₀) + t • asympVelocity (densityMeasure ρ₀) (v 0) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  set μ₀ := densityMeasure ρ₀
  set u_inf := asympVelocity μ₀ (v 0)
  set F : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (∫ x, η s x ∂μ₀) - s • u_inf
  have hderiv_zero : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt F 0 (Set.Icc 0 t) s := fun s hs ↦ by
    obtain ⟨M, hMint, hM⟩ := h.moment_bound t ht
    have hbound : ∀ᵐ x ∂μ₀, ∀ τ ∈ Set.Icc 0 t, ‖v τ x‖ ≤ 1 + M x :=
      .of_forall fun x τ hτ ↦ by
        nlinarith [hM τ hτ x, sq_nonneg ‖η τ x‖, sq_nonneg (‖v τ x‖ - 1)]
    have hint_deriv : HasDerivWithinAt (fun τ ↦ ∫ x, η τ x ∂μ₀) (∫ x, v s x ∂μ₀)
        (Set.Icc 0 t) s :=
      hasDerivWithinAt_integral_Icc_of_dominated hs
        (fun τ _ ↦ (h.continuous_eta τ).aestronglyMeasurable) (h.integrable_eta hs.1)
        ((integrable_const (1 : ℝ)).add hMint) hbound
        (.of_forall fun x τ hτ ↦ (h.hasDerivAt_eta τ hτ.1 x).hasDerivWithinAt)
    rw [h.momentum_conserved hW hφ hs.1] at hint_deriv
    have hlin : HasDerivWithinAt (fun τ : ℝ ↦ τ • u_inf) u_inf (Set.Icc 0 t) s := by
      simpa using ((hasDerivAt_id s).smul_const u_inf).hasDerivWithinAt
    have hsub := hint_deriv.sub hlin
    rw [sub_self] at hsub
    exact hsub
  have hconst := eq_of_hasDerivWithinAt_zero_Icc ht hderiv_zero
  have hF0 : F 0 = centerOfMass μ₀ := by
    simp only [F, zero_smul, sub_zero, centerOfMass_def]
    exact integral_congr_ae (.of_forall fun x ↦ h.eta_zero x)
  exact eq_add_of_sub_eq (hF0 ▸ hconst)

/-! ### Section 3: Multi-dimensional Eulerian-to-Lagrangian bridge -/

private theorem contDiff_uncurry_hasDerivAt_fst {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t :=
  ((hf.differentiable one_ne_zero (t, x)).comp (f := fun s : ℝ ↦ (s, x)) t
    (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt

private theorem contDiff_uncurry_hasFDerivAt_snd {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (f t) (fderiv ℝ (f t) x) x :=
  ((hf.differentiable one_ne_zero (t, x)).comp
    (f := fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) x
    ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt

private theorem contDiff_uncurry_hasDerivAt_comp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → EuclideanSpace ℝ (Fin d) → F}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {γ' : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ f s (γ s))
      (deriv (fun s ↦ f s (γ t)) t + fderiv ℝ (f t) (γ t) γ') t := by
  set L := fderiv ℝ (Function.uncurry f) (t, γ t)
  have hf_at : HasFDerivAt (Function.uncurry f) L (t, γ t) :=
    (hf.differentiable one_ne_zero (t, γ t)).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ f s (γ s)) (L (1, γ')) t := by
    simpa [Function.comp_def] using hf_at.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)
  have hfst : deriv (fun s ↦ f s (γ t)) t = L (1, 0) :=
    (show HasDerivAt (fun s ↦ f s (γ t)) (L (1, 0)) t by
      simpa [Function.comp_def] using
        hf_at.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t)))).deriv
  have hsnd : fderiv ℝ (f t) (γ t) γ' = L (0, γ') := by
    have h := hf_at.comp (γ t) ((hasFDerivAt_const t (γ t)).prodMk (hasFDerivAt_id (γ t)))
    have heq : Function.uncurry f ∘ (fun y ↦ (t, y)) = f t := rfl
    rw [heq] at h
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] F ↦ T γ') h.fderiv
  convert hcomp using 1
  rw [hfst, hsnd, ← map_add]; congr 1; ext <;> simp

private theorem contDiff_uncurry_continuous_fderiv_snd {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (f p.1) p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (f p.1) p.2) =
      fun p ↦ (fderiv ℝ (Function.uncurry f) p).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
    ext ⟨t, x⟩ v
    have hf_at : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, x)) (t, x) :=
      (hf.differentiable one_ne_zero (t, x)).hasFDerivAt
    have h := hf_at.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have hfun : Function.uncurry f ∘ (fun y ↦ (t, y)) = f t := rfl
    rw [hfun] at h
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] F ↦ T v) h.fderiv
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) F).flip
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

/-- Classical multi-dimensional Eulerian-to-Lagrangian correspondence: every global classical
solution `(ρ, u)` of `(1.1)` with a `(λ, Λ)`-convex potential and radial communication weight
induces a global Lagrangian solution `(η, v)` with `v(t, x) = u(t, η(t, x))` and
`ρ(t) = η(t, ·)#ρ_0` for all `t ≥ 0`. -/
theorem IsClassicalEulerAlignmentMultiD.exists_lagrangian {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalEulerAlignmentMultiD W φ ρ u)
    (hW : IsLambdaLambdaConvex W lam Lam) (hφ : IsCommWeight φ) :
    ∃ η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsLagrangianSolMultiD W φ (ρ 0) η v ∧
      (∀ t ≥ 0, ∀ x, v t x = u t (η t x)) ∧
      (∀ t ≥ 0, densityMeasure (ρ t) = (densityMeasure (ρ 0)).map (η t)) ∧
      (∀ t ≥ 0, Function.Bijective (η t)) := by
  obtain ⟨η, hη_cd, hη_zero, hη_bij, hη_dt, hη_var, hM_bd, hG_bd⟩ := h.exists_charFlow
  set v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t x ↦ u t (η t x)
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let toMat : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      Matrix (Fin d) (Fin d) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have htoMat_comp : ∀ A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      toMat (A.comp B) = toMat A * toMat B := fun A B ↦
    LinearMap.toMatrix_comp b b b A.toLinearMap B.toLinearMap
  have htoMat_det : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (toMat A).det = LinearMap.det A.toLinearMap := fun A ↦
    LinearMap.det_toMatrix b A.toLinearMap
  have htoMat_trace : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (toMat A).trace = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) A.toLinearMap := fun A ↦
    (LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap).symm
  have hJ_pos : ∀ t ≥ 0, ∀ x, 0 < LinearMap.det (fderiv ℝ (η t) x).toLinearMap := by
    intro t ht x
    set X : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ toMat (fderiv ℝ (η s) x)
    set A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ toMat (fderiv ℝ (u s) (η s x))
    have hA_cont : Continuous A := toMat.continuous.comp
      ((contDiff_uncurry_continuous_fderiv_snd h.u_contDiff).comp
        (continuous_id.prodMk (hη_cd.continuous.comp (continuous_id.prodMk continuous_const))))
    have hX_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt X (A s * X s) (Set.Ici 0) s :=
      fun s hs ↦ (((toMat.hasFDerivAt (x := fderiv ℝ (η s) x)).comp_hasDerivAt s
        (hη_var s hs x)).congr_deriv (htoMat_comp _ _)).hasDerivWithinAt
    have hliou := Matrix.det_eq_exp_integral_trace_mul ordConnected_Ici
      hA_cont.continuousOn hX_deriv (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) ht
    have hX0 : (X 0).det = 1 := by
      rw [htoMat_det, show η 0 = id from funext hη_zero, fderiv_id]; exact LinearMap.det_id
    rw [← htoMat_det, hliou, hX0, mul_one]; exact Real.exp_pos _
  have hJ_deriv : ∀ t ≥ 0, ∀ x,
      HasDerivAt (fun s ↦ LinearMap.det (fderiv ℝ (η s) x).toLinearMap)
        (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (u t) (η t x)).toLinearMap *
          LinearMap.det (fderiv ℝ (η t) x).toLinearMap) t := by
    intro t ht x
    have hX_deriv := ((toMat.hasFDerivAt (x := fderiv ℝ (η t) x)).comp_hasDerivAt t
      (hη_var t ht x)).congr_deriv (htoMat_comp _ _)
    have hdet := Matrix.hasDerivAt_det_of_mul_left
      (X := fun s ↦ toMat (fderiv ℝ (η s) x)) (A := fun s ↦ toMat (fderiv ℝ (u s) (η s x)))
      hX_deriv
    rwa [show (fun s ↦ (toMat (fderiv ℝ (η s) x)).det) =
      fun s ↦ LinearMap.det (fderiv ℝ (η s) x).toLinearMap from funext fun _ ↦ htoMat_det _,
      htoMat_trace, htoMat_det] at hdet
  have hdiv_smul : ∀ t z,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ ρ t y • u t y) z).toLinearMap =
      fderiv ℝ (ρ t) z (u t z) +
        ρ t z * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (u t) z).toLinearMap := by
    intro t z
    have hsm : HasFDerivAt (fun y ↦ ρ t y • u t y)
        (ρ t z • fderiv ℝ (u t) z + (fderiv ℝ (ρ t) z).smulRight (u t z)) z :=
      (contDiff_uncurry_hasFDerivAt_snd h.rho_contDiff t z).smul
        (contDiff_uncurry_hasFDerivAt_snd h.u_contDiff t z)
    rw [hsm.fderiv]
    change LinearMap.trace ℝ _
        ((ρ t z • (fderiv ℝ (u t) z).toLinearMap) +
          (fderiv ℝ (ρ t) z).toLinearMap.smulRight (u t z)) = _
    rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, add_comm]; rfl
  have hrho_J : ∀ t ≥ 0, ∀ x,
      ρ t (η t x) * LinearMap.det (fderiv ℝ (η t) x).toLinearMap = ρ 0 x := by
    intro t ht x
    set F : ℝ → ℝ := fun s ↦ ρ s (η s x) * LinearMap.det (fderiv ℝ (η s) x).toLinearMap
    have hF_zero : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt F 0 (Set.Icc 0 t) s := fun s hs ↦ by
      have hprod := ((contDiff_uncurry_hasDerivAt_comp h.rho_contDiff (hη_dt s hs.1 x)).fun_mul
        (hJ_deriv s hs.1 x)).hasDerivWithinAt (s := Set.Icc 0 t)
      have hcont := h.continuity_eq s hs.1 (η s x)
      rw [hdiv_smul s (η s x)] at hcont
      exact hprod.congr_deriv
        (by linear_combination LinearMap.det (fderiv ℝ (η s) x).toLinearMap * hcont)
    have hEq : F t = F 0 := eq_of_hasDerivWithinAt_zero_Icc ht hF_zero
    have hF0 : F 0 = ρ 0 x := by
      simp only [F, hη_zero x]
      rw [show η 0 = id from funext hη_zero, fderiv_id]
      change ρ 0 x * LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = ρ 0 x
      rw [LinearMap.det_id, mul_one]
    exact hEq.trans hF0
  have hpush : ∀ t ≥ 0, densityMeasure (ρ t) = (densityMeasure (ρ 0)).map (η t) := by
    intro t ht
    have hη_cont : Continuous (η t) := hη_cd.continuous.comp (continuous_const.prodMk continuous_id)
    ext s hs
    rw [Measure.map_apply hη_cont.measurable hs, densityMeasure_def, densityMeasure_def,
      withDensity_apply _ hs, withDensity_apply _ (hη_cont.measurable hs)]
    nth_rw 1 [← Set.image_preimage_eq s (hη_bij t ht).2]
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hη_cont.measurable hs)
      (fun x _ ↦ (contDiff_uncurry_hasFDerivAt_snd hη_cd t x).hasFDerivWithinAt)
      ((hη_bij t ht).1.injOn)]
    refine setLIntegral_congr_fun (hη_cont.measurable hs) fun x _ ↦ ?_
    rw [abs_of_pos (hJ_pos t ht x), ← ENNReal.ofReal_mul (hJ_pos t ht x).le,
      mul_comm, hrho_J t ht x]
  have hv_ode : ∀ t ≥ 0, ∀ x, 0 < ρ 0 x →
      HasDerivAt (fun s ↦ v s x)
        (-(∫ y, gradient W (η t x - η t y) ∂densityMeasure (ρ 0)) -
          ∫ y, φ ‖η t x - η t y‖ • (v t x - v t y) ∂densityMeasure (ρ 0)) t := by
    intro t ht x hx0
    have hρ_pos : 0 < ρ t (η t x) := by
      nlinarith [hrho_J t ht x, hJ_pos t ht x, h.rho_nonneg t ht (η t x)]
    have hu_comp := contDiff_uncurry_hasDerivAt_comp h.u_contDiff (hη_dt t ht x)
    set z := η t x
    have hmom := h.momentum_eq t ht z
    have hcont := h.continuity_eq t ht z
    rw [hdiv_smul t z] at hcont
    have hdt_smul : deriv (fun s ↦ ρ s z • u s z) t =
        deriv (fun s ↦ ρ s z) t • u t z + ρ t z • deriv (fun s ↦ u s z) t := by
      have hd : HasDerivAt (fun s ↦ ρ s z • u s z)
          (ρ t z • deriv (fun s ↦ u s z) t + deriv (fun s ↦ ρ s z) t • u t z) t :=
        (contDiff_uncurry_hasDerivAt_fst h.rho_contDiff t z).smul
          (contDiff_uncurry_hasDerivAt_fst h.u_contDiff t z)
      rw [hd.deriv, add_comm]
    have hdx_smul : fderiv ℝ (fun y ↦ ρ t y • u t y) z (u t z) =
        ρ t z • fderiv ℝ (u t) z (u t z) + fderiv ℝ (ρ t) z (u t z) • u t z := by
      have hsm : HasFDerivAt (fun y ↦ ρ t y • u t y)
          (ρ t z • fderiv ℝ (u t) z + (fderiv ℝ (ρ t) z).smulRight (u t z)) z :=
        (contDiff_uncurry_hasFDerivAt_snd h.rho_contDiff t z).smul
          (contDiff_uncurry_hasFDerivAt_snd h.u_contDiff t z)
      rw [hsm.fderiv]; simp
    rw [hdt_smul, hdx_smul] at hmom
    have hlhs :
        deriv (fun s ↦ ρ s z) t • u t z + ρ t z • deriv (fun s ↦ u s z) t +
          (ρ t z • fderiv ℝ (u t) z (u t z) + fderiv ℝ (ρ t) z (u t z) • u t z) +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (u t) z).toLinearMap •
            (ρ t z • u t z) =
        (deriv (fun s ↦ ρ s z) t + (fderiv ℝ (ρ t) z (u t z) +
            ρ t z * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (u t) z).toLinearMap)) •
            u t z +
          ρ t z • (deriv (fun s ↦ u s z) t + fderiv ℝ (u t) z (u t z)) := by
      rw [smul_smul, mul_comm (LinearMap.trace _ _ _), add_smul, add_smul, smul_add]; abel
    rw [hlhs, hcont, zero_smul, zero_add] at hmom
    have hcancel : deriv (fun s ↦ u s z) t + fderiv ℝ (u t) z (u t z) =
        -(interactionForceMultiD W (densityMeasure (ρ t)) z +
          alignmentForceMultiD φ (densityMeasure (ρ t)) (u t) z) := by
      simpa only [smul_smul, neg_smul, smul_neg, inv_mul_cancel₀ hρ_pos.ne', one_smul] using
        congrArg (fun w ↦ (ρ t z)⁻¹ • w) hmom
    have hη_cont : Continuous (η t) := hη_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hu_cont : Continuous (u t) :=
      h.u_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
    have hF1 : interactionForceMultiD W (densityMeasure (ρ t)) z =
        ∫ y, gradient W (η t x - η t y) ∂densityMeasure (ρ 0) := by
      rw [interactionForceMultiD_apply, hpush t ht]
      exact integral_map hη_cont.measurable.aemeasurable
        (hW.continuous_gradient.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hF2 : alignmentForceMultiD φ (densityMeasure (ρ t)) (u t) z =
        ∫ y, φ ‖η t x - η t y‖ • (v t x - v t y) ∂densityMeasure (ρ 0) := by
      rw [alignmentForceMultiD_apply, hpush t ht]
      exact integral_map hη_cont.measurable.aemeasurable
        (((hφ.measurable_comp_norm.comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable).smul
          (continuous_const.sub hu_cont).aestronglyMeasurable)
    convert hu_comp using 1
    rw [hcancel, hF1, hF2, neg_add]; abel
  refine ⟨η, v, ?_, fun _ _ _ ↦ rfl, hpush, hη_bij⟩
  exact
    { rho0_nonneg := h.rho_nonneg 0 le_rfl
      rho0_cont := h.rho_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
      rho0_mass := h.rho0_mass
      eta_zero := hη_zero
      eta_injective := fun t ht ↦ (hη_bij t ht).1
      eta_cont := hη_cd.continuous
      v_cont := h.u_contDiff.continuous.comp (continuous_fst.prodMk hη_cd.continuous)
      hasDerivAt_eta := hη_dt
      hasDerivAt_v := hv_ode
      moment_bound := hM_bd
      align_bound := hG_bd }

end Papers.arxiv_2510_14123
end
