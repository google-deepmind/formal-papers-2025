module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Core Definitions for Implicit Bias of Per-Sample Adam and Signum

Shared mathematical definitions, surrogate losses, vector norms, standing assumptions,
first-order optimization recurrences (`Det-Adam`, `Inc-Adam`, `AdamProxy`, `Inc-Signum`),
max-margin quantities, and the parametric Mahalanobis quadratic program
$P_{\mathrm{Adam}}(\mathbf{c})$ used throughout the formalization of `arXiv:2510.26303v3`.

All vector spaces use the canonical carrier `EuclideanSpace ℝ (Fin d)`, probability simplices use
`Convex.probSimplex (Fin N)` from `PaperLib.Analysis.Convex.SemiconvexSmooth`, and the
parametric optimization problem $P_{\mathrm{Adam}}(\mathbf{c})$ is formulated directly on
`Optimization.NonlinearProgram` from
`PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`.

## Main declarations

- **Surrogate losses**: `SurrogateLoss`, `SurrogateLoss.eval`, `SurrogateLoss.deriv`,
  `SurrogateLoss.deriv2`, `SurrogateLoss.hasDerivAt_eval`, `SurrogateLoss.hasDerivAt_deriv`,
  `SurrogateLoss.convexOn_eval`.
- **Norms & coordinatewise operations**: `lInfNorm`, `lOneNorm`, `mahalanobisNormSq`,
  `mahalanobisNorm`, `PosProp`, `entrySq`, `entryDivSqrt`, `entrySign`.
- **Empirical losses & gradients**: `sampleLoss`, `empLoss`, `sampleGrad`, `empGrad`, `proxyFn`,
  `weightedLoss`, `weightedGrad`, `hasGradientAt_empLoss`, `hasGradientAt_weightedLoss`,
  `weightedLoss_sub_le_inner_weightedGrad`.
- **Standing assumptions**: `IsLinearlySeparable`, `HasNonzeroCoords`, `IsAdmissibleLR`,
  `HasAsymptoticLRRatio`, `polyLR`, `IsScaledRademacher`.
- **Algorithms**: `detAdamW`, `detAdamM`, `detAdamV`, `incAdamW`, `incAdamM`, `incAdamV`,
  `cyclicDiff`, `incAdamConst`, `adamProxyUpdate`, `adamProxyW`, `incSignumBatch`,
  `incSignumBatchGrad`, `incSignumW`, `incSignumM`.
- **Margins & parametric program**: `minMargin`, `l2MaxMargin`, `IsL2MaxMarginDir`,
  `lInfMaxMargin`, `l1DataRadius`, `mahalanobisDiag`, `adamProgram`, `adamPrimalSet`,
  `adamDualSet`, `supportSet`, `HasAdamLICQ`, `adamProxyStepBound`.

## Source correspondence

Anchored to `arXiv:2510.26303v3` (`0_main_iclr2026.tex`, `1_appendix.tex`):
- Section 2 (`0_main_iclr2026.tex:131-215`): Algorithms 1–2 (`alg:det_adam`, `alg:inc_adam`),
  Assumptions 1–3 (`ass:linsep`, `ass:nonzero`, `ass:lr`), notation and empirical losses.
- Section 3 (`0_main_iclr2026.tex:250-252`): Scaled Rademacher (SR) data definition.
- Section 4 (`0_main_iclr2026.tex:301-347`): `AdamProxy` (`eq:AdamProxy`), `P_Adam(c)`,
  Assumption 5 (`ass:LICQ`).
- Appendix D, E, G (`1_appendix.tex:131-135, 389-391, 839-879`): proxy function `G`,
  weighted loss `L^a`, `Inc-Signum` (`alg:inc_signum`), `γ_∞`, `D`.

## Statement discrepancies

None in the core definitions; see `Papers/arxiv_2510_26303/README.md` (`## Formalization Notes`)
and `Papers/arxiv_2510_26303/Errata.lean` for statement-level discrepancies in downstream lemmas
and theorems.
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### Surrogate Loss Functions -/

/-- Binary classification surrogate loss choice: exponential loss $\ell_{\exp}(z) = e^{-z}$
or logistic loss $\ell_{\log}(z) = \log(1 + e^{-z})$. -/
inductive SurrogateLoss where
  /-- Exponential loss $\ell_{\exp}(z) = e^{-z}$. -/
  | exp
  /-- Logistic loss $\ell_{\log}(z) = \log(1 + e^{-z})$. -/
  | log
  deriving DecidableEq, Repr

/-- Evaluation of the surrogate loss $\ell(z)$. -/
noncomputable def SurrogateLoss.eval : SurrogateLoss → ℝ → ℝ
  | .exp, z => Real.exp (-z)
  | .log, z => Real.log (1 + Real.exp (-z))

/-- First derivative $\ell'(z)$ of the surrogate loss. -/
noncomputable def SurrogateLoss.deriv : SurrogateLoss → ℝ → ℝ
  | .exp, z => -Real.exp (-z)
  | .log, z => -Real.exp (-z) / (1 + Real.exp (-z))

/-- Second derivative $\ell''(z)$ of the surrogate loss. -/
noncomputable def SurrogateLoss.deriv2 : SurrogateLoss → ℝ → ℝ
  | .exp, z => Real.exp (-z)
  | .log, z => Real.exp (-z) / (1 + Real.exp (-z)) ^ 2

@[simp, grind =]
theorem SurrogateLoss.eval_exp (z : ℝ) : SurrogateLoss.exp.eval z = Real.exp (-z) := by rfl

@[simp, grind =]
theorem SurrogateLoss.eval_log (z : ℝ) :
    SurrogateLoss.log.eval z = Real.log (1 + Real.exp (-z)) := by rfl

@[simp, grind =]
theorem SurrogateLoss.deriv_exp (z : ℝ) : SurrogateLoss.exp.deriv z = -Real.exp (-z) := by rfl

@[simp, grind =]
theorem SurrogateLoss.deriv_log (z : ℝ) :
    SurrogateLoss.log.deriv z = -Real.exp (-z) / (1 + Real.exp (-z)) := by rfl

@[simp, grind =]
theorem SurrogateLoss.deriv2_exp (z : ℝ) : SurrogateLoss.exp.deriv2 z = Real.exp (-z) := by rfl

@[simp, grind =]
theorem SurrogateLoss.deriv2_log (z : ℝ) :
    SurrogateLoss.log.deriv2 z = Real.exp (-z) / (1 + Real.exp (-z)) ^ 2 := by rfl

/-- Both exponential and logistic losses are strictly positive everywhere. -/
theorem SurrogateLoss.eval_pos (ℓ : SurrogateLoss) (z : ℝ) : 0 < ℓ.eval z := by
  cases ℓ with
  | exp => exact Real.exp_pos _
  | log => exact Real.log_pos (by linarith [Real.exp_pos (-z)])

/-- The derivative $\ell'(z)$ is strictly negative everywhere. -/
theorem SurrogateLoss.deriv_neg (ℓ : SurrogateLoss) (z : ℝ) : ℓ.deriv z < 0 := by
  cases ℓ with
  | exp => exact neg_lt_zero.mpr (Real.exp_pos _)
  | log =>
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _))
      (by linarith [Real.exp_pos (-z)])

/-- The second derivative $\ell''(z)$ is strictly positive everywhere. -/
theorem SurrogateLoss.deriv2_pos (ℓ : SurrogateLoss) (z : ℝ) : 0 < ℓ.deriv2 z := by
  cases ℓ with
  | exp => exact Real.exp_pos _
  | log =>
    have hpos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
    exact div_pos (Real.exp_pos _) (sq_pos_of_pos hpos)

/-- Exact first derivative `HasDerivAt` for $\ell(z)$. -/
theorem SurrogateLoss.hasDerivAt_eval (ℓ : SurrogateLoss) (z : ℝ) :
    HasDerivAt ℓ.eval (ℓ.deriv z) z := by
  cases ℓ with
  | exp =>
    have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-z) * (-1)) z :=
      (hasDerivAt_neg z).exp
    have heq : SurrogateLoss.exp.eval = fun t : ℝ ↦ Real.exp (-t) := rfl
    rw [heq, SurrogateLoss.deriv_exp]
    simpa using h
  | log =>
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using (hasDerivAt_neg z).exp
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using h0.const_add (1 : ℝ)
    have hpos : 1 + Real.exp (-z) ≠ 0 := by linarith [Real.exp_pos (-z)]
    have heq : SurrogateLoss.log.eval = fun t : ℝ ↦ Real.log (1 + Real.exp (-t)) := rfl
    rw [heq, SurrogateLoss.deriv_log]
    exact h1.log hpos

/-- Exact second derivative `HasDerivAt` for $\ell'(z)$. -/
theorem SurrogateLoss.hasDerivAt_deriv (ℓ : SurrogateLoss) (z : ℝ) :
    HasDerivAt ℓ.deriv (ℓ.deriv2 z) z := by
  cases ℓ with
  | exp =>
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using (hasDerivAt_neg z).exp
    have heq : SurrogateLoss.exp.deriv = fun t : ℝ ↦ -Real.exp (-t) := rfl
    rw [heq, SurrogateLoss.deriv2_exp]
    simpa using h0.fun_neg
  | log =>
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using (hasDerivAt_neg z).exp
    have hnum : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-z)) z := by
      simpa using h0.fun_neg
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using h0.const_add (1 : ℝ)
    have hne : 1 + Real.exp (-z) ≠ 0 := by linarith [Real.exp_pos (-z)]
    have hq := hnum.fun_div hden hne
    have hsimp :
        (Real.exp (-z) * (1 + Real.exp (-z)) - -Real.exp (-z) * -Real.exp (-z)) /
          (1 + Real.exp (-z)) ^ 2 = Real.exp (-z) / (1 + Real.exp (-z)) ^ 2 := by
      ring
    have heq : SurrogateLoss.log.deriv = fun t : ℝ ↦ -Real.exp (-t) / (1 + Real.exp (-t)) := rfl
    rw [heq, SurrogateLoss.deriv2_log, ← hsimp]
    exact hq

/-- Continuity of $\ell(z)$. -/
theorem SurrogateLoss.continuous_eval (ℓ : SurrogateLoss) : Continuous ℓ.eval :=
  continuous_iff_continuousAt.mpr fun z ↦ (ℓ.hasDerivAt_eval z).continuousAt

/-- Continuity of $\ell'(z)$. -/
theorem SurrogateLoss.continuous_deriv (ℓ : SurrogateLoss) : Continuous ℓ.deriv :=
  continuous_iff_continuousAt.mpr fun z ↦ (ℓ.hasDerivAt_deriv z).continuousAt

/-- Both surrogate losses are strictly antitone (strictly decreasing) on $\mathbb{R}$. -/
theorem SurrogateLoss.strictAnti_eval (ℓ : SurrogateLoss) : StrictAnti ℓ.eval :=
  strictAnti_of_deriv_neg
    (fun z ↦ by rw [(ℓ.hasDerivAt_eval z).deriv]; exact ℓ.deriv_neg z)

/-- Both surrogate losses are strictly convex on $\mathbb{R}$. -/
theorem SurrogateLoss.strictConvexOn_eval (ℓ : SurrogateLoss) :
    StrictConvexOn ℝ Set.univ ℓ.eval := by
  have hderiv : _root_.deriv ℓ.eval = ℓ.deriv := funext fun z ↦ (ℓ.hasDerivAt_eval z).deriv
  have hmono : StrictMono (_root_.deriv ℓ.eval) := by
    rw [hderiv]
    exact strictMono_of_deriv_pos
      (fun z ↦ by rw [(ℓ.hasDerivAt_deriv z).deriv]; exact ℓ.deriv2_pos z)
  exact (hmono.strictMonoOn _).strictConvexOn_of_deriv convex_univ ℓ.continuous_eval.continuousOn

/-- Both surrogate losses are convex on $\mathbb{R}$. -/
theorem SurrogateLoss.convexOn_eval (ℓ : SurrogateLoss) : ConvexOn ℝ Set.univ ℓ.eval :=
  ℓ.strictConvexOn_eval.convexOn

/-- First-order convexity inequality $\ell(z_2) \ge \ell(z_1) + \ell'(z_1)(z_2 - z_1)$. -/
theorem SurrogateLoss.eval_ge_tangent (ℓ : SurrogateLoss) (z₁ z₂ : ℝ) :
    ℓ.eval z₁ + ℓ.deriv z₁ * (z₂ - z₁) ≤ ℓ.eval z₂ := by
  by_cases h : z₁ = z₂
  · subst h; simp
  · have hmono : Monotone ℓ.deriv :=
      monotone_of_deriv_nonneg (fun z ↦ (ℓ.hasDerivAt_deriv z).differentiableAt)
        (fun z ↦ by rw [(ℓ.hasDerivAt_deriv z).deriv]; exact (ℓ.deriv2_pos z).le)
    rcases lt_or_gt_of_ne h with hlt | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ℓ.eval ℓ.deriv hlt
        (fun z _ ↦ (ℓ.hasDerivAt_eval z).continuousAt.continuousWithinAt)
        (fun z _ ↦ ℓ.hasDerivAt_eval z)
      have hle : ℓ.deriv z₁ ≤ ℓ.deriv c := hmono hc.1.le
      have hpos : 0 < z₂ - z₁ := sub_pos.mpr hlt
      rw [hmv] at hle
      have := mul_le_mul_of_nonneg_right hle hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ℓ.eval ℓ.deriv hgt
        (fun z _ ↦ (ℓ.hasDerivAt_eval z).continuousAt.continuousWithinAt)
        (fun z _ ↦ ℓ.hasDerivAt_eval z)
      have hle : ℓ.deriv c ≤ ℓ.deriv z₁ := hmono hc.2.le
      have hpos : 0 < z₁ - z₂ := sub_pos.mpr hgt
      rw [hmv] at hle
      have := mul_le_mul_of_nonneg_right hle hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith

/-- Both surrogate losses tend to $0$ as $z \to +\infty$. -/
theorem SurrogateLoss.tendsto_eval_atTop (ℓ : SurrogateLoss) :
    Tendsto ℓ.eval atTop (𝓝 0) := by
  have hneg : Tendsto (fun z : ℝ ↦ Real.exp (-z)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  cases ℓ with
  | exp => exact hneg
  | log =>
    have h1 : Tendsto (fun z : ℝ ↦ 1 + Real.exp (-z)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hneg
    have hcomp := (Real.continuousAt_log (by norm_num)).tendsto.comp h1
    have heq : SurrogateLoss.log.eval = Real.log ∘ fun z : ℝ ↦ 1 + Real.exp (-z) := rfl
    rw [heq]
    simpa using hcomp

/-! ### Norms and Entrywise Operations on `EuclideanSpace ℝ (Fin d)` -/

/-- The $\ell_\infty$-norm $\|w\|_\infty = \max_{k} |w_k|$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lInfNorm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.ofLp w‖

theorem lInfNorm_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    lInfNorm w = ‖WithLp.ofLp w‖ := by rfl

@[simp]
theorem lInfNorm_zero {d : ℕ} : lInfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [lInfNorm_def]

@[simp]
theorem lInfNorm_neg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : lInfNorm (-w) = lInfNorm w := by
  simp [lInfNorm_def]

theorem lInfNorm_nonneg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ lInfNorm w :=
  norm_nonneg _

theorem lInfNorm_smul {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    lInfNorm (c • w) = |c| * lInfNorm w := by
  simp [lInfNorm_def, norm_smul]

theorem lInfNorm_add_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    lInfNorm (u + v) ≤ lInfNorm u + lInfNorm v :=
  norm_add_le _ _

theorem abs_coord_le_lInfNorm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |w k| ≤ lInfNorm w := by
  simpa [lInfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) k

theorem lInfNorm_le_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    lInfNorm w ≤ r ↔ ∀ k : Fin d, |w k| ≤ r := by
  rw [lInfNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

theorem lInfNorm_eq_zero_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    lInfNorm w = 0 ↔ w = 0 := by
  rw [lInfNorm_def, norm_eq_zero]
  constructor
  · intro h; ext k; exact congr_fun h k
  · intro h; subst h; rfl

theorem lInfNorm_pos_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    0 < lInfNorm w ↔ w ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, lInfNorm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lInfNorm_nonneg w, h⟩⟩

/-- The $\ell_1$-norm $\|w\|_1 = \sum_{k} |w_k|$ on `EuclideanSpace ℝ (Fin d)`. -/
def lOneNorm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, |w k|

theorem lOneNorm_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    lOneNorm w = ∑ k : Fin d, |w k| := by rfl

@[simp]
theorem lOneNorm_zero {d : ℕ} : lOneNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [lOneNorm_def]

@[simp]
theorem lOneNorm_neg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : lOneNorm (-w) = lOneNorm w := by
  simp [lOneNorm_def]

theorem lOneNorm_nonneg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ lOneNorm w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem lOneNorm_smul {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    lOneNorm (c • w) = |c| * lOneNorm w := by
  simp only [lOneNorm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem lOneNorm_add_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    lOneNorm (u + v) ≤ lOneNorm u + lOneNorm v := by
  simp only [lOneNorm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_add_le (u k) (v k)

theorem lOneNorm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    lOneNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, lOneNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lOneNorm_add_le _ _).trans (by linarith)

/-- Inner product formula on `EuclideanSpace ℝ (Fin d)` as a coordinate sum. -/
theorem inner_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ k : Fin d, u k * v k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Hölder's inequality for $(\ell_\infty, \ell_1)$:
$|\langle u, v \rangle| \le \|u\|_\infty \|v\|_1$. -/
theorem abs_inner_le_lInfNorm_mul_lOneNorm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, v⟫_ℝ| ≤ lInfNorm u * lOneNorm v := by
  rw [inner_eq_sum, lOneNorm_def, Finset.mul_sum]
  calc |∑ k : Fin d, u k * v k|
      ≤ ∑ k : Fin d, |u k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin d, |u k| * |v k| := by simp [abs_mul]
    _ ≤ ∑ k : Fin d, lInfNorm u * |v k| :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (abs_coord_le_lInfNorm u k)
          (abs_nonneg _)

/-- Euclidean norm squared as a coordinate sum. -/
theorem norm_sq_eq_sum {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 = ∑ k : Fin d, (w k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs]

/-- Coordinatewise bound $\|w\|_\infty \le \|w\|_2$. -/
theorem lInfNorm_le_norm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    lInfNorm w ≤ ‖w‖ := by
  rw [lInfNorm_le_iff (norm_nonneg w)]
  intro k
  have hk : (w k) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ k)
  have hsq : |w k| ^ 2 ≤ ‖w‖ ^ 2 := by simpa [sq_abs] using hk
  nlinarith [abs_nonneg (w k), norm_nonneg w]

/-- Norm comparison $\|w\|_2 \le \sqrt{d} \|w\|_\infty$. -/
theorem norm_le_sqrt_mul_lInfNorm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ≤ Real.sqrt d * lInfNorm w := by
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt d * lInfNorm w) ^ 2 := by
    rw [norm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ k : Fin d, (w k) ^ 2
        ≤ ∑ _k : Fin d, (lInfNorm w) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_lInfNorm w k) 2
      _ = (d : ℝ) * (lInfNorm w) ^ 2 := by simp
  have hnonneg : 0 ≤ Real.sqrt d * lInfNorm w :=
    mul_nonneg (Real.sqrt_nonneg d) (lInfNorm_nonneg w)
  nlinarith [norm_nonneg w, hnonneg]

/-- Squared diagonal Mahalanobis norm $\|w\|_{\mathrm{diag}(m)}^2 = \sum_k m_k w_k^2$. -/
def mahalanobisNormSq {d : ℕ} (m : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, m k * (w k) ^ 2

theorem mahalanobisNormSq_def {d : ℕ} (m : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNormSq m w = ∑ k : Fin d, m k * (w k) ^ 2 := by rfl

/-- Diagonal Mahalanobis norm $\|w\|_{\mathrm{diag}(m)} = \sqrt{\sum_k m_k w_k^2}$. -/
noncomputable def mahalanobisNorm {d : ℕ} (m : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (mahalanobisNormSq m w)

theorem mahalanobisNorm_def {d : ℕ} (m : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm m w = Real.sqrt (mahalanobisNormSq m w) := by rfl

/-- Positive proportionality $v \propto w$: there exists $c > 0$ such that $v = c \cdot w$. -/
def PosProp {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ v = c • w

@[simp, grind =]
theorem posProp_iff {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    PosProp v w ↔ ∃ c : ℝ, 0 < c ∧ v = c • w := by rfl

/-- Coordinatewise square of a vector in `EuclideanSpace ℝ (Fin d)`. -/
def entrySq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ (v k) ^ 2)

@[simp]
theorem entrySq_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    entrySq v k = (v k) ^ 2 := by rfl

/-- Coordinatewise ratio $m / \sqrt{v}$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def entryDivSqrt {d : ℕ} (m v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ m k / Real.sqrt (v k))

@[simp]
theorem entryDivSqrt_apply {d : ℕ} (m v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    entryDivSqrt m v k = m k / Real.sqrt (v k) := by rfl

/-- Coordinatewise sign $\mathrm{sign}(m)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def entrySign {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ Real.sign (m k))

@[simp]
theorem entrySign_apply {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    entrySign m k = Real.sign (m k) := by rfl

theorem lInfNorm_entrySign_le_one {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    lInfNorm (entrySign m) ≤ 1 := by
  rw [lInfNorm_le_iff zero_le_one]
  intro k
  simp only [entrySign_apply]
  rcases lt_trichotomy (m k) 0 with h | h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [h, Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

theorem inner_entrySign_eq_lOneNorm {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    ⟪m, entrySign m⟫_ℝ = lOneNorm m := by
  rw [inner_eq_sum, lOneNorm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [entrySign_apply]
  rcases lt_trichotomy (m k) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h, Real.sign_zero, abs_zero, mul_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]

/-! ### Empirical Loss, Gradients, Proxy Function, and Weighted Loss -/

/-- Per-sample loss $\mathcal{L}_i(w) = \ell(\langle w, x_i \rangle)$. -/
noncomputable def sampleLoss {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ℓ.eval ⟪w, x i⟫_ℝ

theorem sampleLoss_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    sampleLoss ℓ x i w = ℓ.eval ⟪w, x i⟫_ℝ := by rfl

/-- Empirical risk $\mathcal{L}(w) = \frac{1}{N} \sum_{i \in [N]} \ell(\langle w, x_i \rangle)$. -/
noncomputable def empLoss {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, sampleLoss ℓ x i w

theorem empLoss_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    empLoss ℓ x w = (N : ℝ)⁻¹ * ∑ i : Fin N, sampleLoss ℓ x i w := by rfl

/-- Per-sample gradient $\nabla \mathcal{L}_i(w) = \ell'(\langle w, x_i \rangle) x_i$. -/
noncomputable def sampleGrad {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ℓ.deriv ⟪w, x i⟫_ℝ • x i

theorem sampleGrad_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    sampleGrad ℓ x i w = ℓ.deriv ⟪w, x i⟫_ℝ • x i := by rfl

@[simp]
theorem sampleGrad_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    sampleGrad ℓ x i w k = ℓ.deriv ⟪w, x i⟫_ℝ * x i k := by rfl

/-- Empirical gradient
$\nabla \mathcal{L}(w) = \frac{1}{N} \sum_{i \in [N]} \nabla \mathcal{L}_i(w)$. -/
noncomputable def empGrad {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, sampleGrad ℓ x i w

theorem empGrad_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    empGrad ℓ x w = (N : ℝ)⁻¹ • ∑ i : Fin N, sampleGrad ℓ x i w := by rfl

/-- Gradient proxy function
$\mathcal{G}(w) = -\frac{1}{N} \sum_{i \in [N]} \ell'(\langle w, x_i \rangle)$. -/
noncomputable def proxyFn {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv ⟪w, x i⟫_ℝ

theorem proxyFn_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    proxyFn ℓ x w = -(N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv ⟪w, x i⟫_ℝ := by rfl

theorem proxyFn_eq_inv_mul_sum_abs {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    proxyFn ℓ x w = (N : ℝ)⁻¹ * ∑ i : Fin N, |ℓ.deriv ⟪w, x i⟫_ℝ| := by
  rw [proxyFn_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_neg (ℓ.deriv_neg _)]

theorem empLoss_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    0 < empLoss ℓ x w := by
  rw [empLoss_def]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine mul_pos (inv_pos.mpr hN) ?_
  exact Finset.sum_pos (fun i _ ↦ ℓ.eval_pos _) Finset.univ_nonempty

theorem proxyFn_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    0 < proxyFn ℓ x w := by
  rw [proxyFn_eq_inv_mul_sum_abs]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine mul_pos (inv_pos.mpr hN) ?_
  exact Finset.sum_pos (fun i _ ↦ abs_pos.mpr (ℓ.deriv_neg _).ne) Finset.univ_nonempty

/-- Weighted loss $\mathcal{L}^{\mathbf{a}}(w) = \sum_{i \in [N]} a_i \mathcal{L}_i(w)$. -/
noncomputable def weightedLoss {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, a i * sampleLoss ℓ x i w

theorem weightedLoss_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    weightedLoss ℓ x a w = ∑ i : Fin N, a i * sampleLoss ℓ x i w := by rfl

/-- Weighted gradient
$\nabla \mathcal{L}^{\mathbf{a}}(w) = \sum_{i \in [N]} a_i \nabla \mathcal{L}_i(w)$. -/
noncomputable def weightedGrad {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin N, a i • sampleGrad ℓ x i w

theorem weightedGrad_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    weightedGrad ℓ x a w = ∑ i : Fin N, a i • sampleGrad ℓ x i w := by rfl

/-- `sampleGrad ℓ x i w` is the exact gradient of `sampleLoss ℓ x i` at `w`. -/
theorem hasGradientAt_sampleLoss {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (sampleLoss ℓ x i) (sampleGrad ℓ x i w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x i⟫_ℝ)
      (innerSL ℝ (x i)) w := by
    have h := (innerSL ℝ (x i)).hasFDerivAt (x := w)
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x i⟫_ℝ) = (innerSL ℝ (x i)) := by
      ext u; exact real_inner_comm (x i) u
    rwa [heq]
  have hcomp := (ℓ.hasDerivAt_eval ⟪w, x i⟫_ℝ).comp_hasFDerivAt w hlin
  have hfun : sampleLoss ℓ x i = ℓ.eval ∘ (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x i⟫_ℝ) := rfl
  rw [hfun]
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (sampleGrad ℓ x i w) =
      ℓ.deriv ⟪w, x i⟫_ℝ • innerSL ℝ (x i) := by
    ext u
    simp [sampleGrad_def, InnerProductSpace.toDual_apply_apply]
  rwa [hder]

/-- `empGrad ℓ x w` is the exact gradient of `empLoss ℓ x` at `w`. -/
theorem hasGradientAt_empLoss {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (empLoss ℓ x) (empGrad ℓ x w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun u ↦ ∑ i : Fin N, sampleLoss ℓ x i u)
      (∑ i : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (sampleGrad ℓ x i w)) w :=
    HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ ↦ (hasGradientAt_sampleLoss ℓ x i w).hasFDerivAt)
  have hsmul := hsum.const_mul (N : ℝ)⁻¹
  have hfun : empLoss ℓ x = fun u ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, sampleLoss ℓ x i u := rfl
  rw [hfun]
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (empGrad ℓ x w) =
      (N : ℝ)⁻¹ • ∑ i : Fin N,
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (sampleGrad ℓ x i w) := by
    ext u
    simp [empGrad_def, InnerProductSpace.toDual_apply_apply]
  rwa [hder]

/-- `weightedGrad ℓ x a w` is the exact gradient of `weightedLoss ℓ x a` at `w`. -/
theorem hasGradientAt_weightedLoss {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (weightedLoss ℓ x a) (weightedGrad ℓ x a w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasGradientAt_sampleLoss ℓ x i w).hasFDerivAt.const_mul (a i)
  have hfun : weightedLoss ℓ x a = fun u ↦ ∑ i : Fin N, a i * sampleLoss ℓ x i u := rfl
  rw [hfun]
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (weightedGrad ℓ x a w) =
      ∑ i : Fin N, a i •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (sampleGrad ℓ x i w) := by
    ext u
    simp [weightedGrad_def, InnerProductSpace.toDual_apply_apply]
  rwa [hder]

/-- First-order convexity inequality for `weightedLoss` with nonnegative weights. -/
theorem weightedLoss_sub_le_inner_weightedGrad {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (w v : EuclideanSpace ℝ (Fin d)) :
    weightedLoss ℓ x a w - weightedLoss ℓ x a v ≤ ⟪weightedGrad ℓ x a w, w - v⟫_ℝ := by
  rw [weightedLoss_def, weightedLoss_def, weightedGrad_def, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sampleGrad_def, real_inner_smul_left, real_inner_smul_left, inner_sub_right]
  have htan := ℓ.eval_ge_tangent ⟪w, x i⟫_ℝ ⟪v, x i⟫_ℝ
  have hmul : a i * (ℓ.eval ⟪w, x i⟫_ℝ - ℓ.eval ⟪v, x i⟫_ℝ) ≤
      a i * (ℓ.deriv ⟪w, x i⟫_ℝ * (⟪w, x i⟫_ℝ - ⟪v, x i⟫_ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (ha i)
  have hcomm : ⟪x i, w⟫_ℝ - ⟪x i, v⟫_ℝ = ⟪w, x i⟫_ℝ - ⟪v, x i⟫_ℝ := by
    rw [real_inner_comm (x i) w, real_inner_comm (x i) v]
  simpa [sampleLoss_def, mul_assoc, hcomm, mul_sub] using hmul

/-! ### Standing Assumptions -/

/-- Assumption 1 (Separable data): there exists $w \in \mathbb{R}^d$ with
$\langle w, x_i \rangle > 0$ for all $i \in [N]$. -/
def IsLinearlySeparable {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin d), ∀ i : Fin N, 0 < ⟪w, x i⟫_ℝ

@[simp, grind =]
theorem isLinearlySeparable_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLinearlySeparable x ↔ ∃ w : EuclideanSpace ℝ (Fin d), ∀ i : Fin N, 0 < ⟪w, x i⟫_ℝ :=
  Iff.rfl

/-- Assumption 2 (Nonzero coordinates): $x_i[k] \ne 0$ for all $i \in [N]$ and $k \in [d]$. -/
def HasNonzeroCoords {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (i : Fin N) (k : Fin d), x i k ≠ 0

@[simp, grind =]
theorem hasNonzeroCoords_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    HasNonzeroCoords x ↔ ∀ (i : Fin N) (k : Fin d), x i k ≠ 0 :=
  Iff.rfl

/-- Assumption 3 (Learning rate schedule): positive, antitone (decreasing), divergent sum,
vanishing limit, and exponential-moving-average stability condition (b). -/
def IsAdmissibleLR (η : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, 0 < η t) ∧
  Antitone η ∧
  Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, η t) atTop atTop ∧
  Tendsto η atTop (𝓝 0) ∧
  ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ c₁ : ℝ, 0 < c₁ →
    ∃ (t₁ : ℕ) (c₂ : ℝ), 0 < c₂ ∧
      ∀ t ≥ t₁,
        ∑ τ ∈ Finset.range (t + 1),
          β ^ τ * (Real.exp (c₁ * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) ≤ c₂ * η t

theorem isAdmissibleLR_def (η : ℕ → ℝ) :
    IsAdmissibleLR η =
      ((∀ t : ℕ, 0 < η t) ∧ Antitone η ∧
        Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, η t) atTop atTop ∧
        Tendsto η atTop (𝓝 0) ∧
        ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ c₁ : ℝ, 0 < c₁ →
          ∃ (t₁ : ℕ) (c₂ : ℝ), 0 < c₂ ∧
            ∀ t ≥ t₁,
              ∑ τ ∈ Finset.range (t + 1),
                β ^ τ * (Real.exp (c₁ * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) ≤ c₂ * η t) := by
  rfl

/-- Asymptotic step-size ratio regularity $\lim_{t \to \infty} \eta_{t+1} / \eta_t = 1$.
Automatically holds for polynomial schedules $\eta_t = (t+2)^{-a}$; required for factoring
$\eta_{rN}$ out of the epoch-wise update in Proposition 2. -/
def HasAsymptoticLRRatio (η : ℕ → ℝ) : Prop :=
  Tendsto (fun t : ℕ ↦ η (t + 1) / η t) atTop (𝓝 1)

@[simp, grind =]
theorem hasAsymptoticLRRatio_iff (η : ℕ → ℝ) :
    HasAsymptoticLRRatio η ↔ Tendsto (fun t : ℕ ↦ η (t + 1) / η t) atTop (𝓝 1) :=
  Iff.rfl

/-- Polynomial decaying learning rate schedule $\eta_t = (t + 2)^{-a}$. -/
noncomputable def polyLR (a : ℝ) (t : ℕ) : ℝ :=
  ((t : ℝ) + 2) ^ (-a)

theorem polyLR_def (a : ℝ) : polyLR a = fun t : ℕ ↦ ((t : ℝ) + 2) ^ (-a) := by rfl

@[simp]
theorem polyLR_apply (a : ℝ) (t : ℕ) : polyLR a t = ((t : ℝ) + 2) ^ (-a) := by rfl

/-- Scaled Rademacher (SR) data (Section 3, Definition 1): each vector has constant coordinate
magnitude $|x_i[k]| = |x_i[l]|$, together with Assumptions 1 and 2. -/
def IsScaledRademacher {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ (i : Fin N) (k l : Fin d), |x i k| = |x i l|) ∧ HasNonzeroCoords x ∧ IsLinearlySeparable x

@[simp, grind =]
theorem isScaledRademacher_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsScaledRademacher x ↔
      (∀ (i : Fin N) (k l : Fin d), |x i k| = |x i l|) ∧
        HasNonzeroCoords x ∧ IsLinearlySeparable x :=
  Iff.rfl

/-! ### Algorithms: `Det-Adam`, `Inc-Adam`, `AdamProxy`, and `Inc-Signum` -/

/-- Cyclic remainder $(i - j) \bmod N \in \{0, \dots, N-1\}$ for $i, j \in \mathrm{Fin}\,N$. -/
def cyclicDiff {N : ℕ} (i j : Fin N) : ℕ :=
  (i.val + N - j.val) % N

theorem cyclicDiff_def {N : ℕ} (i j : Fin N) :
    cyclicDiff i j = (i.val + N - j.val) % N := by rfl

theorem cyclicDiff_lt {N : ℕ} (i j : Fin N) : cyclicDiff i j < N :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')

@[simp]
theorem cyclicDiff_self {N : ℕ} (i : Fin N) : cyclicDiff i i = 0 := by
  simp [cyclicDiff_def]

/-- Scaling constant $C_{\mathrm{inc}}(\beta_1, \beta_2) =
\frac{1-\beta_1}{1-\beta_1^N}\sqrt{\frac{1-\beta_2^N}{1-\beta_2}}$. -/
noncomputable def incAdamConst (N : ℕ) (β₁ β₂ : ℝ) : ℝ :=
  ((1 - β₁) / (1 - β₁ ^ N)) * Real.sqrt ((1 - β₂ ^ N) / (1 - β₂))

theorem incAdamConst_def (N : ℕ) (β₁ β₂ : ℝ) :
    incAdamConst N β₁ β₂ =
      ((1 - β₁) / (1 - β₁ ^ N)) * Real.sqrt ((1 - β₂ ^ N) / (1 - β₂)) := by rfl

private noncomputable def detAdamRec {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (w₀, 0, 0)
  | t + 1 =>
    let st := detAdamRec ℓ x η β₁ β₂ w₀ t
    let g := empGrad ℓ x st.1
    let m := β₁ • st.2.1 + (1 - β₁) • g
    let v := β₂ • st.2.2 + (1 - β₂) • entrySq g
    (st.1 - η t • entryDivSqrt m v, m, v)

/-- Weight iterate $w_t$ of full-batch deterministic Adam (`Det-Adam`, Algorithm 1). -/
noncomputable def detAdamW {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (detAdamRec ℓ x η β₁ β₂ w₀ t).1

/-- First-moment iterate $m_t$ of `Det-Adam` (Algorithm 1). -/
noncomputable def detAdamM {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (detAdamRec ℓ x η β₁ β₂ w₀ (t + 1)).2.1

/-- Second-moment iterate $v_t$ of `Det-Adam` (Algorithm 1). -/
noncomputable def detAdamV {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (detAdamRec ℓ x η β₁ β₂ w₀ (t + 1)).2.2

@[simp]
theorem detAdamW_zero {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    detAdamW ℓ x η β₁ β₂ w₀ 0 = w₀ := by rfl

theorem detAdamW_succ {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detAdamW ℓ x η β₁ β₂ w₀ (t + 1) =
      detAdamW ℓ x η β₁ β₂ w₀ t -
        η t • entryDivSqrt (detAdamM ℓ x η β₁ β₂ w₀ t) (detAdamV ℓ x η β₁ β₂ w₀ t) := by rfl

@[simp]
theorem detAdamM_zero {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    detAdamM ℓ x η β₁ β₂ w₀ 0 = (1 - β₁) • empGrad ℓ x w₀ := by
  simp [detAdamM, detAdamRec]

theorem detAdamM_succ {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detAdamM ℓ x η β₁ β₂ w₀ (t + 1) =
      β₁ • detAdamM ℓ x η β₁ β₂ w₀ t +
        (1 - β₁) • empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ (t + 1)) := by rfl

@[simp]
theorem detAdamV_zero {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    detAdamV ℓ x η β₁ β₂ w₀ 0 = (1 - β₂) • entrySq (empGrad ℓ x w₀) := by
  simp [detAdamV, detAdamRec]

theorem detAdamV_succ {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detAdamV ℓ x η β₁ β₂ w₀ (t + 1) =
      β₂ • detAdamV ℓ x η β₁ β₂ w₀ t +
        (1 - β₂) • entrySq (empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ (t + 1))) := by rfl

private noncomputable def incAdamRec {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (w₀, 0, 0)
  | t + 1 =>
    let st := incAdamRec ℓ x η β₁ β₂ w₀ t
    let g := sampleGrad ℓ x (Fin.ofNat N t) st.1
    let m := β₁ • st.2.1 + (1 - β₁) • g
    let v := β₂ • st.2.2 + (1 - β₂) • entrySq g
    (st.1 - η t • entryDivSqrt m v, m, v)

/-- Weight iterate $w_t$ of incremental per-sample Adam (`Inc-Adam`, Algorithm 2). -/
noncomputable def incAdamW {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (incAdamRec ℓ x η β₁ β₂ w₀ t).1

/-- First-moment iterate $m_t$ of `Inc-Adam` (Algorithm 2). -/
noncomputable def incAdamM {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (incAdamRec ℓ x η β₁ β₂ w₀ (t + 1)).2.1

/-- Second-moment iterate $v_t$ of `Inc-Adam` (Algorithm 2). -/
noncomputable def incAdamV {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (incAdamRec ℓ x η β₁ β₂ w₀ (t + 1)).2.2

@[simp]
theorem incAdamW_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    incAdamW ℓ x η β₁ β₂ w₀ 0 = w₀ := by rfl

theorem incAdamW_succ {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incAdamW ℓ x η β₁ β₂ w₀ (t + 1) =
      incAdamW ℓ x η β₁ β₂ w₀ t -
        η t • entryDivSqrt (incAdamM ℓ x η β₁ β₂ w₀ t) (incAdamV ℓ x η β₁ β₂ w₀ t) := by rfl

@[simp]
theorem incAdamM_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    incAdamM ℓ x η β₁ β₂ w₀ 0 = (1 - β₁) • sampleGrad ℓ x (Fin.ofNat N 0) w₀ := by
  simp [incAdamM, incAdamRec]

theorem incAdamM_succ {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incAdamM ℓ x η β₁ β₂ w₀ (t + 1) =
      β₁ • incAdamM ℓ x η β₁ β₂ w₀ t +
        (1 - β₁) • sampleGrad ℓ x (Fin.ofNat N (t + 1)) (incAdamW ℓ x η β₁ β₂ w₀ (t + 1)) := by rfl

@[simp]
theorem incAdamV_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    incAdamV ℓ x η β₁ β₂ w₀ 0 = (1 - β₂) • entrySq (sampleGrad ℓ x (Fin.ofNat N 0) w₀) := by
  simp [incAdamV, incAdamRec]

theorem incAdamV_succ {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incAdamV ℓ x η β₁ β₂ w₀ (t + 1) =
      β₂ • incAdamV ℓ x η β₁ β₂ w₀ t +
        (1 - β₂) • entrySq
          (sampleGrad ℓ x (Fin.ofNat N (t + 1)) (incAdamW ℓ x η β₁ β₂ w₀ (t + 1))) := by rfl

/-- Uniform-averaging proxy update $\mathrm{Prx}(w) =
\nabla \mathcal{L}(w) / \sqrt{\sum_{i \in [N]} \nabla \mathcal{L}_i(w)^2}$ (Definition 2). -/
noncomputable def adamProxyUpdate {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦
    empGrad ℓ x w k / Real.sqrt (∑ i : Fin N, (sampleGrad ℓ x i w k) ^ 2))

theorem adamProxyUpdate_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    adamProxyUpdate ℓ x w =
      WithLp.toLp 2 (fun k ↦
        empGrad ℓ x w k / Real.sqrt (∑ i : Fin N, (sampleGrad ℓ x i w k) ^ 2)) := by rfl

@[simp]
theorem adamProxyUpdate_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    adamProxyUpdate ℓ x w k =
      empGrad ℓ x w k / Real.sqrt (∑ i : Fin N, (sampleGrad ℓ x i w k) ^ 2) := by rfl

/-- Weight iterate $w_t$ of `AdamProxy` (Definition 2):
$w_{t+1} = w_t - \eta_t \mathrm{Prx}(w_t)$. -/
noncomputable def adamProxyW {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 =>
    let w := adamProxyW ℓ x η w₀ t
    w - η t • adamProxyUpdate ℓ x w

@[simp]
theorem adamProxyW_zero {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    adamProxyW ℓ x η w₀ 0 = w₀ := by rfl

theorem adamProxyW_succ {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    adamProxyW ℓ x η w₀ (t + 1) =
      adamProxyW ℓ x η w₀ t - η t • adamProxyUpdate ℓ x (adamProxyW ℓ x η w₀ t) := by rfl

/-- Cyclic mini-batch index set $\mathcal{B}_t = \{(t b + i) \bmod N : 0 \le i < b\}$
for `Inc-Signum` (Algorithm 4). -/
def incSignumBatch (N b t : ℕ) [NeZero N] : Finset (Fin N) :=
  (Finset.range b).image (fun i ↦ Fin.ofNat N (t * b + i))

theorem incSignumBatch_def (N b t : ℕ) [NeZero N] :
    incSignumBatch N b t = (Finset.range b).image (fun i ↦ Fin.ofNat N (t * b + i)) := by rfl

/-- Mini-batch gradient $\nabla \mathcal{L}_{\mathcal{B}_t}(w) =
\frac{1}{b} \sum_{i \in \mathcal{B}_t} \nabla \mathcal{L}_i(w)$ for `Inc-Signum`. -/
noncomputable def incSignumBatchGrad {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (b t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (b : ℝ)⁻¹ • ∑ i ∈ incSignumBatch N b t, sampleGrad ℓ x i w

theorem incSignumBatchGrad_def {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (b t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    incSignumBatchGrad ℓ x b t w =
      (b : ℝ)⁻¹ • ∑ i ∈ incSignumBatch N b t, sampleGrad ℓ x i w := by rfl

private noncomputable def incSignumRec {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (w₀, 0)
  | t + 1 =>
    let st := incSignumRec ℓ x η β b w₀ t
    let g := incSignumBatchGrad ℓ x b t st.1
    let m := β • st.2 + (1 - β) • g
    (st.1 - η t • entrySign m, m)

/-- Weight iterate $w_t$ of incremental Signum (`Inc-Signum`, Algorithm 4). -/
noncomputable def incSignumW {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (incSignumRec ℓ x η β b w₀ t).1

/-- Momentum iterate $m_t$ of `Inc-Signum` (Algorithm 4). -/
noncomputable def incSignumM {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (incSignumRec ℓ x η β b w₀ (t + 1)).2

@[simp]
theorem incSignumW_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    incSignumW ℓ x η β b w₀ 0 = w₀ := by rfl

theorem incSignumW_succ {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incSignumW ℓ x η β b w₀ (t + 1) =
      incSignumW ℓ x η β b w₀ t - η t • entrySign (incSignumM ℓ x η β b w₀ t) := by rfl

@[simp]
theorem incSignumM_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    incSignumM ℓ x η β b w₀ 0 = (1 - β) • incSignumBatchGrad ℓ x b 0 w₀ := by
  simp [incSignumM, incSignumRec]

theorem incSignumM_succ {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incSignumM ℓ x η β b w₀ (t + 1) =
      β • incSignumM ℓ x η β b w₀ t +
        (1 - β) • incSignumBatchGrad ℓ x b (t + 1) (incSignumW ℓ x η β b w₀ (t + 1)) := by rfl

/-! ### Margins and Parametric Mahalanobis Optimization Problem `P_Adam(c)` -/

/-- Minimum margin $\min_{i \in [N]} \langle w, x_i \rangle$ of a linear classifier $w$. -/
noncomputable def minMargin {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin N ↦ ⟪w, x i⟫_ℝ

theorem minMargin_def {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    minMargin x w = Finset.univ.inf' Finset.univ_nonempty fun i : Fin N ↦ ⟪w, x i⟫_ℝ := by rfl

theorem minMargin_le {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    minMargin x w ≤ ⟪w, x i⟫_ℝ :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_minMargin_iff {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    r ≤ minMargin x w ↔ ∀ i : Fin N, r ≤ ⟪w, x i⟫_ℝ := by
  simp [minMargin_def, Finset.le_inf'_iff]

/-- Maximum $\ell_2$-normalized margin
$\hat{\gamma}_2 = \sup_{\|v\|_2 \le 1} \min_i \langle v, x_i \rangle$. -/
noncomputable def l2MaxMargin {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (minMargin x '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem l2MaxMargin_def {N d : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    l2MaxMargin x =
      sSup (minMargin x '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by rfl

/-- Predicate asserting that $u$ is an $\ell_2$-max-margin classifier: $\|u\|_2 \le 1$ and
$\min_i \langle u, x_i \rangle = \hat{\gamma}_2$. -/
def IsL2MaxMarginDir {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖u‖ ≤ 1 ∧ minMargin x u = l2MaxMargin x

@[simp, grind =]
theorem isL2MaxMarginDir_iff {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    IsL2MaxMarginDir x u ↔ ‖u‖ ≤ 1 ∧ minMargin x u = l2MaxMargin x := by rfl

/-- Maximum $\ell_\infty$-normalized margin
$\gamma_\infty = \sup_{\|w\|_\infty \le 1} \min_i \langle w, x_i \rangle$. -/
noncomputable def lInfMaxMargin {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (minMargin x '' {w : EuclideanSpace ℝ (Fin d) | lInfNorm w ≤ 1})

theorem lInfMaxMargin_def {N d : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    lInfMaxMargin x =
      sSup (minMargin x '' {w : EuclideanSpace ℝ (Fin d) | lInfNorm w ≤ 1}) := by rfl

/-- Maximum $\ell_1$-norm radius $D = \max_{i \in [N]} \|x_i\|_1$ of the dataset. -/
noncomputable def l1DataRadius {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ lOneNorm (x i)

theorem l1DataRadius_def {N d : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    l1DataRadius x = Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ lOneNorm (x i) := by rfl

theorem lOneNorm_le_l1DataRadius {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    lOneNorm (x i) ≤ l1DataRadius x :=
  Finset.le_sup' (fun j : Fin N ↦ lOneNorm (x j)) (Finset.mem_univ i)

/-- Diagonal entries $M(\mathbf{c})_{k,k} = \sqrt{\sum_{j \in [N]} c_j^2 x_j[k]^2}$ of the
data-adaptive Mahalanobis matrix in $P_{\mathrm{Adam}}(\mathbf{c})$. -/
noncomputable def mahalanobisDiag {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin N)) (k : Fin d) : ℝ :=
  Real.sqrt (∑ j : Fin N, (c j) ^ 2 * (x j k) ^ 2)

theorem mahalanobisDiag_def {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin N)) (k : Fin d) :
    mahalanobisDiag x c k = Real.sqrt (∑ j : Fin N, (c j) ^ 2 * (x j k) ^ 2) := by rfl

/-- Parametric Mahalanobis quadratic optimization problem $P_{\mathrm{Adam}}(\mathbf{c})$
(Section 4, Definition 3), built directly on `Optimization.NonlinearProgram`. -/
noncomputable def adamProgram {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin N)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin d)) Empty (Fin N) where
  obj w := (1 / 2 : ℝ) * mahalanobisNormSq (mahalanobisDiag x c) w
  eqCon := Empty.elim
  ineqCon i w := ⟪w, x i⟫_ℝ - 1

@[simp]
theorem adamProgram_obj {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) :
    (adamProgram x c).obj w = (1 / 2 : ℝ) * mahalanobisNormSq (mahalanobisDiag x c) w := by rfl

@[simp]
theorem adamProgram_ineqCon {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    (adamProgram x c).ineqCon i w = ⟪w, x i⟫_ℝ - 1 := by rfl

/-- Set $\mathbf{p}(\mathbf{c})$ of global primal minimizers of $P_{\mathrm{Adam}}(\mathbf{c})$. -/
def adamPrimalSet {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | (adamProgram x c).IsFeasible w ∧
    ∀ u, (adamProgram x c).IsFeasible u → (adamProgram x c).obj w ≤ (adamProgram x c).obj u}

@[simp, grind =]
theorem mem_adamPrimalSet_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ adamPrimalSet x c ↔
      (adamProgram x c).IsFeasible w ∧
        ∀ u, (adamProgram x c).IsFeasible u →
          (adamProgram x c).obj w ≤ (adamProgram x c).obj u :=
  Iff.rfl

/-- Set $\mathbf{d}(\mathbf{c})$ of dual (KKT multiplier) solutions of
$P_{\mathrm{Adam}}(\mathbf{c})$. -/
def adamDualSet {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) : Set (Fin N → ℝ) :=
  {lam | ∃ w ∈ adamPrimalSet x c, (adamProgram x c).IsKKTPoint w Empty.elim lam}

@[simp, grind =]
theorem mem_adamDualSet_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin N)) (lam : Fin N → ℝ) :
    lam ∈ adamDualSet x c ↔
      ∃ w ∈ adamPrimalSet x c, (adamProgram x c).IsKKTPoint w Empty.elim lam :=
  Iff.rfl

/-- Support vector index set $S(w) = \{i \in [N] \mid \langle w, x_i \rangle = 1\}$. -/
def supportSet {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : Set (Fin N) :=
  {i | ⟪w, x i⟫_ℝ = 1}

@[simp, grind =]
theorem mem_supportSet_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    i ∈ supportSet x w ↔ ⟪w, x i⟫_ℝ = 1 := by rfl

/-- Assumption 5 (LICQ): for every $\mathbf{c} \in \Delta^{N-1}$ and
$w \in \mathbf{p}(\mathbf{c})$, the active support vectors $\{x_i\}_{i \in S(w)}$ are linearly
independent over $\mathbb{R}$. -/
def HasAdamLICQ {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ c ∈ Convex.probSimplex (Fin N), ∀ w ∈ adamPrimalSet x c,
    LinearIndependent ℝ (fun i : supportSet x w ↦ x i.1)

theorem hasAdamLICQ_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    HasAdamLICQ x =
      (∀ c ∈ Convex.probSimplex (Fin N), ∀ w ∈ adamPrimalSet x c,
        LinearIndependent ℝ (fun i : supportSet x w ↦ x i.1)) := by rfl

/-- Explicit positive step-size threshold $\eta > 0$ depending only on the dataset $\{x_i\}$
for loss convergence of `AdamProxy` (Proposition 4, Assumption 4). -/
noncomputable def adamProxyStepBound {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let b1 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
  let b2 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
  let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖x i‖
  let c1 : ℝ := Real.sqrt ((N : ℝ) * b1 ^ 2 / ((d : ℝ) * b2 ^ 2))
  let c2 : ℝ := (N : ℝ) * b2 / l2MaxMargin x
  let dP : ℝ := rMax / c1
  let gInf : ℝ := l2MaxMargin x / c2
  min (1 / dP) (gInf / (dP ^ 2 * Real.exp 1))

theorem adamProxyStepBound_def {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    adamProxyStepBound x =
      let b1 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
      let b2 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
      let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖x i‖
      let c1 : ℝ := Real.sqrt ((N : ℝ) * b1 ^ 2 / ((d : ℝ) * b2 ^ 2))
      let c2 : ℝ := (N : ℝ) * b2 / l2MaxMargin x
      let dP : ℝ := rMax / c1
      let gInf : ℝ := l2MaxMargin x / c2
      min (1 / dP) (gInf / (dP ^ 2 * Real.exp 1)) := by rfl

end Papers.arxiv_2510_26303
