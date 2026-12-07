module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08145.Algorithm
public import Papers.arxiv_2505_08145.Quantization

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Analytic Counterexamples to Non-IID Omission, Theorem 1 Index Slip, and Appendix A Steps

This module constructs three concrete, machine-checked counterexamples and disproofs for
`arXiv:2505.08145v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-IID local objective gap**: deterministic gradient descent on heterogeneous local losses
   `F_0, F_1` (`N = 1, N_tot = 2, τ = ![2], q = ![0], σ = 0, μ = 1 / 5, T = 5`) remains fixed at
   a stationary non-global-optimal point `w₀`, violating Corollary 1 (`9 / 12100 > 6 / 12100`) when
   Assumption 3's unbiasedness toward the global gradient `∇F` is omitted.
2. **Theorem 1 `A_n` recursion slip and `N = 1` edge case**: on the 3-layer uniform network with
   branching `[3, 4, 5]`, `q = ![1, 2, 3]`, and `τ = ![1, 1, 1]`, the literal recursion produces
   `144`, whereas the Appendix expansion and exact 1-step nested quantization variance correspond
   to `72` (`72 / 60 ≠ 144 / 60`).
3. **Appendix A proof-step witnesses**: explicit `fairCoinMeasure`, deterministic 2-layer
   hierarchy, and `rademacherCompressor` counterexamples refuting Steps `(a)`, `(b)`, and `(c)`.

## Main declarations

* `Papers.arxiv_2505_08145.oneLayerStep`, `oneLayerTrajectory`: self-contained 1-layer round
  step and trajectory combinators built on `runLoopSteps`.
* `Papers.arxiv_2505_08145.skewedCoinMeasure`, `skewedCompressor`,
  `isUnbiasedCompressor_skewedCompressor`: parameterized two-point skewed unbiased
  `a * b`-compressor.
* `Papers.arxiv_2505_08145.nonId_corollary1_fails`: Counterexample 1 (non-IID gap).
* `Papers.arxiv_2505_08145.paperLiteralA`, `appendixRepairedA`, `paperLiteralA_eq`,
  `appendixRepairedA_eq`, `nestedQuantAgg3_variance_eq`: Counterexample 2 (`A_n` recursion slip).
* `Papers.arxiv_2505_08145.appendixA_step_a_counterexample`,
  `appendixA_step_b_counterexample`, `appendixA_step_c_counterexample`: Counterexample 3.

## Source correspondence

* Section II.B, Section III.A, Section IV
  (Assumption 3, Corollary 1): `nonId_corollary1_fails`.
* Section IV (Theorem 1 `{\cal A}_n`) and Appendix A (`QMLHFL_Revised2.tex:978`, `{\cal J}`):
  `paperLiteralA`, `appendixRepairedA`, `paperLiteralA_eq`, `appendixRepairedA_eq`,
  `nestedQuantAgg3_variance_eq`.
* Appendix A:
  `appendixA_step_a_counterexample`, `appendixA_step_b_counterexample`,
  `appendixA_step_c_counterexample`.

## Formalization notes

* Section II.B / III.A vs. Section IV (Corollary 1): Corollary 1 omits explicit heterogeneity terms
  and relies on Assumption 3's unbiasedness toward `∇F` (`nonId_corollary1_fails`).
* Section IV (Theorem 1) vs. Appendix A: literal recursion `paperLiteralA` inserts an extraneous
  `|C_{n-1}|` factor (`144` vs. `72` at `N = 3`) and leaves `A_0` undefined at `N = 1`.
* Appendix A Steps `(a)`, `(b)`, and `(c)`: literally false due to correlated multi-step updates,
  block-size AM-GM scaling, and stochastic quantization variance (`appendixA_step_a_counterexample`,
  `appendixA_step_b_counterexample`, `appendixA_step_c_counterexample`).
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Self-Contained 1-Layer Execution and Skewed Two-Point Compressor -/

section ExecutionAndSkewedCompressor

/-- One global round of `1`-layer `QMLHFL` on a `1`-layer hierarchy `H : Hierarchy 1` with `τ₀`
local SGD steps per device, learning rate `μ`, local stochastic gradient `g_loc`, and quantizer
`Q`. -/
noncomputable def oneLayerStep {d : ℕ} {R_g R_q : Type*} (H : Hierarchy 1) (τ₀ : ℕ) (μ : ℝ)
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    (Q : R_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ_g : H.Node 0 → Fin τ₀ → R_g) (ξ_q : H.Node 0 → R_q)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w + (H.totalDevices : ℝ)⁻¹ • ∑ i : H.Node 0,
    Q (ξ_q i) (runLoopSteps (fun r x ↦ x - μ • g_loc i x r) τ₀ (ξ_g i) w - w)

theorem oneLayerStep_def {d : ℕ} {R_g R_q : Type*} (H : Hierarchy 1) (τ₀ : ℕ) (μ : ℝ)
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    (Q : R_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ_g : H.Node 0 → Fin τ₀ → R_g) (ξ_q : H.Node 0 → R_q)
    (w : EuclideanSpace ℝ (Fin d)) :
    oneLayerStep H τ₀ μ g_loc Q ξ_g ξ_q w =
      w + (H.totalDevices : ℝ)⁻¹ • ∑ i : H.Node 0,
        Q (ξ_q i) (runLoopSteps (fun r x ↦ x - μ • g_loc i x r) τ₀ (ξ_g i) w - w) := by rfl

/-- Multi-round trajectory generated by iterating `oneLayerStep` across global rounds `t`. -/
noncomputable def oneLayerTrajectory {d : ℕ} {R_g R_q : Type*} (H : Hierarchy 1) (τ₀ : ℕ)
    (μ : ℝ) (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    (Q : R_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ_g : ℕ → H.Node 0 → Fin τ₀ → R_g) (ξ_q : ℕ → H.Node 0 → R_q)
    (w₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => oneLayerStep H τ₀ μ g_loc Q (ξ_g t) (ξ_q t)
      (oneLayerTrajectory H τ₀ μ g_loc Q ξ_g ξ_q w₀ t)

@[simp]
theorem oneLayerTrajectory_zero {d : ℕ} {R_g R_q : Type*} (H : Hierarchy 1) (τ₀ : ℕ) (μ : ℝ)
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    (Q : R_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ_g : ℕ → H.Node 0 → Fin τ₀ → R_g) (ξ_q : ℕ → H.Node 0 → R_q)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    oneLayerTrajectory H τ₀ μ g_loc Q ξ_g ξ_q w₀ 0 = w₀ := by rfl

@[simp]
theorem oneLayerTrajectory_succ {d : ℕ} {R_g R_q : Type*} (H : Hierarchy 1) (τ₀ : ℕ) (μ : ℝ)
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    (Q : R_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ_g : ℕ → H.Node 0 → Fin τ₀ → R_g) (ξ_q : ℕ → H.Node 0 → R_q)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    oneLayerTrajectory H τ₀ μ g_loc Q ξ_g ξ_q w₀ (t + 1) =
      oneLayerStep H τ₀ μ g_loc Q (ξ_g t) (ξ_q t)
        (oneLayerTrajectory H τ₀ μ g_loc Q ξ_g ξ_q w₀ t) := by rfl

/-- Bernoulli probability measure on `Bool` assigning probability `p` to `true` and `1 - p` to
`false`. -/
noncomputable def skewedCoinMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem skewedCoinMeasure_def (p : ℝ) :
    skewedCoinMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by
  rfl

/-- `skewedCoinMeasure p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_skewedCoinMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (skewedCoinMeasure p) := by
  constructor
  rw [skewedCoinMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one]

/-- Integration against `skewedCoinMeasure p` computes the `p`-weighted average of `f true` and
`f false`. -/
theorem integral_skewedCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : Bool → E) :
    ∫ b, f b ∂skewedCoinMeasure p = p • f true + (1 - p) • f false := by
  have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [skewedCoinMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]

/-- Skewed two-point stochastic scaling operator on `Bool` returning `(1 + a) • u` on `true` and
`(1 - b) • u` on `false`. -/
def skewedCompressor {H : Type*} [SMul ℝ H] (a b : ℝ) (ξ : Bool) (u : H) : H :=
  if ξ then (1 + a) • u else (1 - b) • u

theorem skewedCompressor_def {H : Type*} [SMul ℝ H] (a b : ℝ) (ξ : Bool) (u : H) :
    skewedCompressor a b ξ u = if ξ then (1 + a) • u else (1 - b) • u := by
  rfl

@[simp]
theorem skewedCompressor_true {H : Type*} [SMul ℝ H] (a b : ℝ) (u : H) :
    skewedCompressor a b true u = (1 + a) • u := by
  rfl

@[simp]
theorem skewedCompressor_false {H : Type*} [SMul ℝ H] (a b : ℝ) (u : H) :
    skewedCompressor a b false u = (1 - b) • u := by
  rfl

/-- Joint strong measurability of `Function.uncurry (skewedCompressor a b)`. -/
theorem stronglyMeasurable_uncurry_skewedCompressor {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a b : ℝ) :
    StronglyMeasurable (Function.uncurry (skewedCompressor (H := H) a b)) := by
  refine stronglyMeasurable_uncurry_of_countable fun ξ ↦ ?_
  cases ξ
  · exact (continuous_const_smul (1 - b)).stronglyMeasurable
  · exact (continuous_const_smul (1 + a)).stronglyMeasurable

/-- Exact relative compression error variance `(a * b) * ‖u‖ ^ 2` of `skewedCompressor a b`
under `skewedCoinMeasure (b / (a + b))`. -/
theorem integral_norm_skewedCompressor_sub_sq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : H) :
    ∫ ξ, ‖skewedCompressor a b ξ u - u‖ ^ 2 ∂skewedCoinMeasure (b / (a + b)) =
      (a * b) * ‖u‖ ^ 2 := by
  have hp₀ : 0 ≤ b / (a + b) := div_nonneg hb.le (add_pos ha hb).le
  have hp₁ : b / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) (add_pos ha hb).le
  rw [integral_skewedCoinMeasure hp₀ hp₁]
  simp only [skewedCompressor_true, skewedCompressor_false, add_smul, one_smul, sub_smul,
    add_sub_cancel_left, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le, mul_pow, smul_eq_mul]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [hab]
  ring

/-- For `0 < a` and `0 < b`, `skewedCompressor a b` under `skewedCoinMeasure (b / (a + b))` is an
unbiased `(a * b)`-compressor. -/
theorem isUnbiasedCompressor_skewedCompressor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Optimization.IsUnbiasedCompressor (skewedCompressor (H := H) a b)
      (skewedCoinMeasure (b / (a + b))) (a * b) := by
  have hp₀ : 0 ≤ b / (a + b) := div_nonneg hb.le (add_pos ha hb).le
  have hp₁ : b / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) (add_pos ha hb).le
  have : IsProbabilityMeasure (skewedCoinMeasure (b / (a + b))) :=
    isProbabilityMeasure_skewedCoinMeasure hp₀ hp₁
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (max |1 + a| |1 - b| * ‖u‖) (ae_of_all _ fun ξ ↦ ?_)
    cases ξ <;> simp only [skewedCompressor_true, skewedCompressor_false, norm_smul,
      Real.norm_eq_abs]
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)
  · rw [integral_skewedCoinMeasure hp₀ hp₁]
    simp only [skewedCompressor_true, skewedCompressor_false, smul_smul]
    rw [← add_smul]
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hcoeff : b / (a + b) * (1 + a) + (1 - b / (a + b)) * (1 - b) = 1 := by
      field_simp [hab]
      ring
    rw [hcoeff, one_smul]
  · rw [integral_norm_skewedCompressor_sub_sq ha hb u]

end ExecutionAndSkewedCompressor

/-! ### Counterexample 1: Non-IID Local Objective Gap -/

section NonIidCounterexample

/-- Two-device `1`-layer hierarchy used for the non-IID Corollary 1 counterexample (`N = 1`,
`N_tot = 2`). -/
@[expose] def nonIdHierarchy : Hierarchy 1 :=
  uniformBranchingHierarchy ![2] (by decide)

private theorem nonId_layerCounts :
    uniformLayerCount ![2] 1 = 1 ∧ uniformLayerCount ![2] 0 = 2 := by
  have h1 : uniformLayerCount ![2] 1 = 1 := uniformLayerCount_last ![2]
  have h0 : uniformLayerCount ![2] 0 = 2 := by
    have hs := uniformLayerCount_castSucc ![2] 0
    change uniformLayerCount ![2] 0 =
      (![2] : Fin 1 → ℕ) 0 * uniformLayerCount ![2] 1 at hs
    rw [h1] at hs
    simpa using hs
  exact ⟨h1, h0⟩

theorem nonIdHierarchy_totalDevices : nonIdHierarchy.totalDevices = 2 := by
  rw [nonIdHierarchy, uniformBranchingHierarchy_totalDevices, nonId_layerCounts.2]

private def nonIdNode0Equiv : nonIdHierarchy.Node 0 ≃ Fin 2 :=
  finCongr nonId_layerCounts.2

/-- Heterogeneous local objectives `F_0(w) = (1/2) (w_0 - 1)^2` and
`F_1(w) = (1/4) (w_0 + 2)^2` on `ℝ^1`. -/
noncomputable def nonIdLocalLoss (i : nonIdHierarchy.Node 0) (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i.val = 0 then (1 / 2 : ℝ) * (w 0 - 1) ^ 2 else (1 / 4 : ℝ) * (w 0 + 2) ^ 2

theorem nonIdLocalLoss_def (i : nonIdHierarchy.Node 0) (w : EuclideanSpace ℝ (Fin 1)) :
    nonIdLocalLoss i w =
      if i.val = 0 then (1 / 2 : ℝ) * (w 0 - 1) ^ 2 else (1 / 4 : ℝ) * (w 0 + 2) ^ 2 := by
  rfl

/-- Exact deterministic local gradients `∇F_i(w)` for `nonIdLocalLoss`. -/
noncomputable def nonIdLocalGrad (i : nonIdHierarchy.Node 0) (w : EuclideanSpace ℝ (Fin 1))
    (_ : Unit) : EuclideanSpace ℝ (Fin 1) :=
  if i.val = 0 then EuclideanSpace.single 0 (w 0 - 1) else EuclideanSpace.single 0 ((w 0 + 2) / 2)

theorem nonIdLocalGrad_def (i : nonIdHierarchy.Node 0) (w : EuclideanSpace ℝ (Fin 1)) (u : Unit) :
    nonIdLocalGrad i w u =
      if i.val = 0 then EuclideanSpace.single 0 (w 0 - 1)
      else EuclideanSpace.single 0 ((w 0 + 2) / 2) := by
  rfl

/-- Exact global loss `F(w) = (3 / 8) w_0 ^ 2 + 3 / 4` of the non-IID two-device system. -/
theorem nonIdGlobalLoss_eq (w : EuclideanSpace ℝ (Fin 1)) :
    nonIdHierarchy.globalLoss nonIdLocalLoss w = (3 / 8 : ℝ) * (w 0) ^ 2 + 3 / 4 := by
  rw [Hierarchy.globalLoss_def, nonIdHierarchy_totalDevices,
    ← Equiv.sum_comp nonIdNode0Equiv.symm (fun i ↦ nonIdLocalLoss i w), Fin.sum_univ_two,
    nonIdLocalLoss_def, nonIdLocalLoss_def]
  have h0 : (nonIdNode0Equiv.symm 0).val = 0 := by rfl
  have h1 : (nonIdNode0Equiv.symm 1).val = 1 := by rfl
  simp only [h0, h1, ↓reduceIte, one_ne_zero]
  ring

/-- Global gradient `∇F(w) = (3 / 4) • w` on `ℝ^1`. -/
noncomputable def nonIdGlobalGrad (w : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (3 / 4 : ℝ) • w

theorem nonIdGlobalGrad_def (w : EuclideanSpace ℝ (Fin 1)) :
    nonIdGlobalGrad w = (3 / 4 : ℝ) • w := by
  rfl

private theorem hasFDerivAt_coord0_sub_sq (c : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ (v 0 - c) ^ 2)
      (innerSL ℝ (EuclideanSpace.single 0 (2 * (w 0 - c)))) w := by
  have hp : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hsub := hp.sub_const c
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (w 0 - c)) (w 0 - c) := by
    simpa using hasDerivAt_pow 2 (w 0 - c)
  have hcomp := hsq.comp_hasFDerivAt w hsub
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, innerSL_apply_apply]
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]

/-- `nonIdGlobalLoss` has `(3 / 4)`-Lipschitz gradient `nonIdGlobalGrad`. -/
theorem nonIdGlobalLoss_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (3 / 4 : ℝ) (nonIdHierarchy.globalLoss nonIdLocalLoss)
      nonIdGlobalGrad := by
  refine ⟨by norm_num, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2)
        (2 • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have hconst := (hnorm.const_smul (3 / 8 : ℝ)).add_const (3 / 4 : ℝ)
    have hfun : (fun v : EuclideanSpace ℝ (Fin 1) ↦ (3 / 8 : ℝ) • ‖v‖ ^ 2 + 3 / 4) =
        nonIdHierarchy.globalLoss nonIdLocalLoss := by
      ext v
      rw [nonIdGlobalLoss_eq, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, smul_eq_mul]
    rw [← hfun]
    refine hconst.congr_fderiv ?_
    ext v
    rw [nonIdGlobalGrad_def]
    simp only [smul_apply, nsmul_eq_mul, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  · rw [nonIdGlobalGrad_def, nonIdGlobalGrad_def, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (by norm_num)]

/-- Each heterogeneous local objective `nonIdLocalLoss i` is `1`-smooth with exact gradient
`nonIdLocalGrad i · ()`. -/
theorem nonIdLocalLoss_hasLipschitzGrad (i : nonIdHierarchy.Node 0) :
    TauCeti.HasLipschitzGrad 1 (nonIdLocalLoss i) (fun w ↦ nonIdLocalGrad i w ()) := by
  refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hi : i.val = 0
    · have hfun : nonIdLocalLoss i = fun v ↦ (1 / 2 : ℝ) * (v 0 - 1) ^ 2 := by
        ext v; simp [nonIdLocalLoss_def, hi]
      rw [hfun]
      have hd := (hasFDerivAt_coord0_sub_sq 1 w).const_smul (1 / 2 : ℝ)
      refine hd.congr_fderiv ?_
      ext v
      simp only [nonIdLocalGrad_def, hi, ↓reduceIte, smul_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
        smul_eq_mul]
      ring
    · have hfun : nonIdLocalLoss i = fun v ↦ (1 / 4 : ℝ) * (v 0 - (-2)) ^ 2 := by
        ext v; simp [nonIdLocalLoss_def, hi, sub_neg_eq_add]
      rw [hfun]
      have hd := (hasFDerivAt_coord0_sub_sq (-2) w).const_smul (1 / 4 : ℝ)
      refine hd.congr_fderiv ?_
      ext v
      simp only [nonIdLocalGrad_def, hi, ↓reduceIte, smul_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
        smul_eq_mul]
      ring
  · dsimp only
    by_cases hi : i.val = 0
    · rw [nonIdLocalGrad_def, nonIdLocalGrad_def]
      simp only [hi, ↓reduceIte]
      rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, one_mul]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      simpa [sub_sub_sub_cancel_right] using hcoord
    · rw [nonIdLocalGrad_def, nonIdLocalGrad_def]
      simp only [hi, ↓reduceIte]
      rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, one_mul]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      have hhalf : |(x 0 + 2) / 2 - (y 0 + 2) / 2| = (1 / 2 : ℝ) * |x 0 - y 0| := by
        rw [show (x 0 + 2) / 2 - (y 0 + 2) / 2 = (1 / 2 : ℝ) * (x 0 - y 0) by ring, abs_mul,
          abs_of_nonneg (by norm_num)]
      rw [hhalf]
      linarith [abs_nonneg (x 0 - y 0)]

/-- Global lower bound and global minimizer `0` with value `3 / 4` for `nonIdLocalLoss`. -/
theorem nonIdGlobalLoss_ge (w : EuclideanSpace ℝ (Fin 1)) :
    (3 / 4 : ℝ) ≤ nonIdHierarchy.globalLoss nonIdLocalLoss w := by
  rw [nonIdGlobalLoss_eq]
  nlinarith [sq_nonneg (w 0)]

theorem nonId_isGlobalMinimizer_zero : nonIdHierarchy.IsGlobalMinimizer nonIdLocalLoss 0 := by
  rw [Hierarchy.isGlobalMinimizer_iff]
  intro w
  have hz : nonIdHierarchy.globalLoss nonIdLocalLoss 0 = 3 / 4 := by
    rw [nonIdGlobalLoss_eq]
    simp
  rw [hz]
  exact nonIdGlobalLoss_ge w

/-- Learning rate `μ = 1 / 5` satisfies Corollary 1's learning-rate condition for `L = 3 / 4` and
`τ₀ = 2`. -/
theorem nonId_lr_cond :
    1 - (3 / 4 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 * (2 * (2 - 1) / 2 : ℝ) -
        (3 / 4 : ℝ) * (1 / 5 : ℝ) * 2 = 271 / 400 ∧
      0 ≤ (271 / 400 : ℝ) ∧
      1 - (3 / 4 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 * (2 * (2 - 1) : ℝ) -
        (3 / 4 : ℝ) * (1 / 5 : ℝ) * 2 = 131 / 200 ∧
      0 ≤ (131 / 200 : ℝ) := by
  norm_num

/-- Stationary initial vector `w₀ = (-2 / 55) • e₀` for Counterexample 1. -/
noncomputable def nonIdInit : EuclideanSpace ℝ (Fin 1) :=
  (-2 / 55 : ℝ) • EuclideanSpace.single 0 1

theorem nonIdInit_def : nonIdInit = (-2 / 55 : ℝ) • EuclideanSpace.single 0 1 := by
  rfl

/-- `nonIdInit` is a fixed point of one deterministic `1`-layer round (`τ₀ = 2, μ = 1 / 5, Q = id`)
under `nonIdLocalGrad`. -/
theorem nonId_step_fixed :
    oneLayerStep nonIdHierarchy 2 (1 / 5) nonIdLocalGrad (fun _ v ↦ v)
      (fun _ _ ↦ ()) (fun _ ↦ ()) nonIdInit = nonIdInit := by
  rw [oneLayerStep_def, nonIdHierarchy_totalDevices,
    ← Equiv.sum_comp nonIdNode0Equiv.symm, Fin.sum_univ_two]
  ext k
  fin_cases k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, runLoopSteps_succ,
    runLoopSteps_zero, nonIdLocalGrad_def]
  have h0 : (nonIdNode0Equiv.symm 0).val = 0 := by rfl
  have h1 : (nonIdNode0Equiv.symm 1).val = 1 := by rfl
  simp only [h0, h1, ↓reduceIte, one_ne_zero, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, nonIdInit_def]
  norm_num

/-- All global iterates remain at `nonIdInit`. -/
theorem nonId_trajectory_fixed (t : ℕ) :
    oneLayerTrajectory nonIdHierarchy 2 (1 / 5) nonIdLocalGrad (fun _ v ↦ v)
      (fun _ _ _ ↦ ()) (fun _ _ ↦ ()) nonIdInit t = nonIdInit := by
  induction t with
  | zero => rfl
  | succ t ih => rw [oneLayerTrajectory_succ, ih, nonId_step_fixed]

/-- Counterexample 1: without Assumption 3's unbiasedness toward global `∇F`, deterministic
non-IID local GD violates Corollary 1 (`9 / 12100 > 6 / 12100`) at `T = 5, μ = 1 / 5, τ = ![2]`.
-/
theorem nonId_corollary1_fails :
    (5 : ℝ)⁻¹ * ∑ t ∈ Finset.range 5,
        ‖nonIdGlobalGrad (oneLayerTrajectory nonIdHierarchy 2 (1 / 5) nonIdLocalGrad
          (fun _ v ↦ v) (fun _ _ _ ↦ ()) (fun _ _ ↦ ()) nonIdInit t)‖ ^ 2 = 9 / 12100 ∧
      2 * (nonIdHierarchy.globalLoss nonIdLocalLoss nonIdInit -
        nonIdHierarchy.globalLoss nonIdLocalLoss 0) / ((1 / 5 : ℝ) * 5 * 2) = 6 / 12100 ∧
      (6 / 12100 : ℝ) < 9 / 12100 := by
  have hgrad : ‖nonIdGlobalGrad nonIdInit‖ ^ 2 = 9 / 12100 := by
    rw [nonIdGlobalGrad_def, nonIdInit_def, smul_smul, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single]
    norm_num
  have hsum : ∑ t ∈ Finset.range 5,
      ‖nonIdGlobalGrad (oneLayerTrajectory nonIdHierarchy 2 (1 / 5) nonIdLocalGrad
        (fun _ v ↦ v) (fun _ _ _ ↦ ()) (fun _ _ ↦ ()) nonIdInit t)‖ ^ 2 =
      5 * (9 / 12100 : ℝ) := by
    simp_rw [nonId_trajectory_fixed, hgrad, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hdiff : nonIdHierarchy.globalLoss nonIdLocalLoss nonIdInit -
      nonIdHierarchy.globalLoss nonIdLocalLoss 0 = 3 / 6050 := by
    rw [nonIdGlobalLoss_eq, nonIdGlobalLoss_eq, nonIdInit_def]
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, PiLp.zero_apply]
    norm_num
  rw [hsum, hdiff]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end NonIidCounterexample

/-! ### Counterexample 2: Theorem 1 `A_n` Index Slip and Exact 1-Step Nested Variance -/

section AnIndexSlip

/-- Prefix product `∏_{m ≤ k} τ_m` cast to `ℝ`. -/
noncomputable def prefixTau {N : ℕ} (τ : Fin N → ℕ) (k : ℕ) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val ≤ k), (τ m : ℝ)

theorem prefixTau_def {N : ℕ} (τ : Fin N → ℕ) (k : ℕ) :
    prefixTau τ k = ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val ≤ k), (τ m : ℝ) := by
  rfl

/-- Node-wise literal `A_k` recursion matching Theorem 1 (`QMLHFL_Revised2.tex:466`), where
the extraneous factor `|C_{n-1}|` multiplies `A_{n-1}`. -/
noncomputable def paperLiteralAAux {N : ℕ} (H : Hierarchy N) (q : Fin N → ℝ) (τ : Fin N → ℕ) :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → ℝ
  | 0, hk, u => (H.deviceCount u : ℝ) * q ⟨0, hk⟩ * prefixTau τ 0
  | k + 1, hk, u =>
    let kFin : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1Fin : Fin N := ⟨k + 1, hk⟩
    (H.deviceCount u : ℝ) * q k1Fin * prefixTau τ (k + 1) +
      (1 + q k1Fin) * (H.children kFin u).sup' (H.children_nonempty kFin u) fun v ↦
        (H.deviceCount v : ℝ) * paperLiteralAAux H q τ k (Nat.lt_of_succ_lt hk) v

/-- Node-wise Appendix-repaired `A_k` recursion without the extraneous `|C_{n-1}|` factor. -/
noncomputable def appendixRepairedAAux {N : ℕ} (H : Hierarchy N) (q : Fin N → ℝ) (τ : Fin N → ℕ) :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → ℝ
  | 0, hk, u => (H.deviceCount u : ℝ) * q ⟨0, hk⟩ * prefixTau τ 0
  | k + 1, hk, u =>
    let kFin : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1Fin : Fin N := ⟨k + 1, hk⟩
    (H.deviceCount u : ℝ) * q k1Fin * prefixTau τ (k + 1) +
      (1 + q k1Fin) * (H.children kFin u).sup' (H.children_nonempty kFin u) fun v ↦
        appendixRepairedAAux H q τ k (Nat.lt_of_succ_lt hk) v

/-- Layer-wise maximum `max A_k` under the literal Theorem 1 recursion. -/
noncomputable def paperLiteralA {N : ℕ} (H : Hierarchy N) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : Fin N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (paperLiteralAAux H q τ k.val k.isLt)

theorem paperLiteralA_def {N : ℕ} (H : Hierarchy N) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : Fin N) :
    paperLiteralA H q τ k =
      Finset.univ.sup' Finset.univ_nonempty (paperLiteralAAux H q τ k.val k.isLt) := by rfl

/-- Layer-wise maximum `max A_k` under the Appendix-repaired recursion. -/
noncomputable def appendixRepairedA {N : ℕ} (H : Hierarchy N) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : Fin N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (appendixRepairedAAux H q τ k.val k.isLt)

theorem appendixRepairedA_def {N : ℕ} (H : Hierarchy N) (q : Fin N → ℝ) (τ : Fin N → ℕ)
    (k : Fin N) :
    appendixRepairedA H q τ k =
      Finset.univ.sup' Finset.univ_nonempty (appendixRepairedAAux H q τ k.val k.isLt) := by rfl

/-- Concrete 3-layer hierarchy `[3, 4, 5]` (`N = 3`, `N_tot = 60`) exposing the `A_n` slip. -/
@[expose] def aSlipHierarchy : Hierarchy 3 :=
  uniformBranchingHierarchy ![3, 4, 5] (by decide)

private theorem aSlip_layerCounts :
    uniformLayerCount ![3, 4, 5] 3 = 1 ∧
    uniformLayerCount ![3, 4, 5] 2 = 5 ∧
    uniformLayerCount ![3, 4, 5] 1 = 20 ∧
    uniformLayerCount ![3, 4, 5] 0 = 60 := by
  have h3 : uniformLayerCount ![3, 4, 5] 3 = 1 := uniformLayerCount_last ![3, 4, 5]
  have h2 : uniformLayerCount ![3, 4, 5] 2 = 5 := by
    have hs := uniformLayerCount_castSucc ![3, 4, 5] 2
    change uniformLayerCount ![3, 4, 5] 2 =
      (![3, 4, 5] : Fin 3 → ℕ) 2 * uniformLayerCount ![3, 4, 5] 3 at hs
    rw [h3] at hs
    simpa using hs
  have h1 : uniformLayerCount ![3, 4, 5] 1 = 20 := by
    have hs := uniformLayerCount_castSucc ![3, 4, 5] 1
    change uniformLayerCount ![3, 4, 5] 1 =
      (![3, 4, 5] : Fin 3 → ℕ) 1 * uniformLayerCount ![3, 4, 5] 2 at hs
    rw [h2] at hs
    simpa using hs
  have h0 : uniformLayerCount ![3, 4, 5] 0 = 60 := by
    have hs := uniformLayerCount_castSucc ![3, 4, 5] 0
    change uniformLayerCount ![3, 4, 5] 0 =
      (![3, 4, 5] : Fin 3 → ℕ) 0 * uniformLayerCount ![3, 4, 5] 1 at hs
    rw [h1] at hs
    simpa using hs
  exact ⟨h3, h2, h1, h0⟩

theorem aSlipHierarchy_totalDevices : aSlipHierarchy.totalDevices = 60 := by
  rw [aSlipHierarchy, uniformBranchingHierarchy_totalDevices, aSlip_layerCounts.2.2.2]

private theorem aSlipHierarchy_layerCard_one : aSlipHierarchy.layerCard 1 = 20 := by
  rw [aSlipHierarchy, uniformBranchingHierarchy_layerCard, aSlip_layerCounts.2.2.1]

private theorem aSlipHierarchy_card_children (n : Fin 3) (u : aSlipHierarchy.Node n.succ) :
    (aSlipHierarchy.children n u).card = ![3, 4, 5] n :=
  uniformBranchingHierarchy_card_children _ _ n u

private theorem aSlip_deviceCounts :
    uniformDeviceCount ![3, 4, 5] 0 = 1 ∧
    uniformDeviceCount ![3, 4, 5] 1 = 3 ∧
    uniformDeviceCount ![3, 4, 5] 2 = 12 := by
  have h0 : uniformDeviceCount ![3, 4, 5] 0 = 1 := uniformDeviceCount_zero ![3, 4, 5]
  have h1 : uniformDeviceCount ![3, 4, 5] 1 = 3 := by
    have hs := uniformDeviceCount_succ ![3, 4, 5] 0
    change uniformDeviceCount ![3, 4, 5] 1 =
      (![3, 4, 5] : Fin 3 → ℕ) 0 * uniformDeviceCount ![3, 4, 5] 0 at hs
    rw [h0] at hs; simpa using hs
  have h2 : uniformDeviceCount ![3, 4, 5] 2 = 12 := by
    have hs := uniformDeviceCount_succ ![3, 4, 5] 1
    change uniformDeviceCount ![3, 4, 5] 2 =
      (![3, 4, 5] : Fin 3 → ℕ) 1 * uniformDeviceCount ![3, 4, 5] 1 at hs
    rw [h1] at hs; simpa using hs
  exact ⟨h0, h1, h2⟩

private theorem aSlipHierarchy_deviceCount_one (u : aSlipHierarchy.Node 1) :
    aSlipHierarchy.deviceCount u = 3 :=
  (uniformBranchingHierarchy_deviceCount ![3, 4, 5] (by decide) u).trans aSlip_deviceCounts.2.1

private theorem aSlipHierarchy_deviceCount_two (u : aSlipHierarchy.Node 2) :
    aSlipHierarchy.deviceCount u = 12 :=
  (uniformBranchingHierarchy_deviceCount ![3, 4, 5] (by decide) u).trans aSlip_deviceCounts.2.2

/-- Quantization variance constants `q = ![1, 2, 3]` for Counterexample 2. -/
def aSlipQ : Fin 3 → ℝ := ![1, 2, 3]

/-- Synchronization periods `τ = ![1, 1, 1]` for Counterexample 2. -/
def aSlipTau : Fin 3 → ℕ := ![1, 1, 1]

private theorem prefixTau_aSlipTau (k : ℕ) : prefixTau aSlipTau k = 1 := by
  rw [prefixTau_def]
  exact Finset.prod_eq_one fun m _ ↦ by fin_cases m <;> simp [aSlipTau]

private theorem paperLiteralAAux_aSlip_zero (u : aSlipHierarchy.Node 0) :
    paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) u = 1 := by
  simp [paperLiteralAAux, prefixTau_aSlipTau, aSlipQ]

private theorem paperLiteralAAux_aSlip_one (u : aSlipHierarchy.Node 1) :
    paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) u = 9 := by
  have hconst : ∀ v ∈ aSlipHierarchy.children (0 : Fin 3) u,
      (aSlipHierarchy.deviceCount v : ℝ) *
        paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) v = 1 := fun v _ ↦ by
    rw [Hierarchy.deviceCount_zero, paperLiteralAAux_aSlip_zero]; norm_num
  have hsup : ((aSlipHierarchy.children (0 : Fin 3) u).sup'
      (aSlipHierarchy.children_nonempty (0 : Fin 3) u) fun v ↦
      (aSlipHierarchy.deviceCount v : ℝ) *
        paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) v) = 1 := by
    rw [Finset.sup'_congr (aSlipHierarchy.children_nonempty (0 : Fin 3) u) rfl hconst,
      Finset.sup'_const]
  change (aSlipHierarchy.deviceCount u : ℝ) * aSlipQ 1 * prefixTau aSlipTau 1 +
    (1 + aSlipQ 1) *
      ((aSlipHierarchy.children (0 : Fin 3) u).sup'
        (aSlipHierarchy.children_nonempty (0 : Fin 3) u) fun v ↦
        (aSlipHierarchy.deviceCount v : ℝ) *
          paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) v) = 9
  rw [aSlipHierarchy_deviceCount_one u, prefixTau_aSlipTau, hsup, show aSlipQ 1 = 2 from rfl]
  norm_num

private theorem paperLiteralAAux_aSlip_two (u : aSlipHierarchy.Node 2) :
    paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 2 (by decide) u = 144 := by
  have hconst : ∀ v ∈ aSlipHierarchy.children (1 : Fin 3) u,
      (aSlipHierarchy.deviceCount v : ℝ) *
        paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) v = 27 := fun v _ ↦ by
    rw [aSlipHierarchy_deviceCount_one v, paperLiteralAAux_aSlip_one]; norm_num
  have hsup : ((aSlipHierarchy.children (1 : Fin 3) u).sup'
      (aSlipHierarchy.children_nonempty (1 : Fin 3) u) fun v ↦
      (aSlipHierarchy.deviceCount v : ℝ) *
        paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) v) = 27 := by
    rw [Finset.sup'_congr (aSlipHierarchy.children_nonempty (1 : Fin 3) u) rfl hconst,
      Finset.sup'_const]
  change (aSlipHierarchy.deviceCount u : ℝ) * aSlipQ 2 * prefixTau aSlipTau 2 +
    (1 + aSlipQ 2) *
      ((aSlipHierarchy.children (1 : Fin 3) u).sup'
        (aSlipHierarchy.children_nonempty (1 : Fin 3) u) fun v ↦
        (aSlipHierarchy.deviceCount v : ℝ) *
          paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) v) = 144
  rw [aSlipHierarchy_deviceCount_two u, prefixTau_aSlipTau, hsup, show aSlipQ 2 = 3 from rfl]
  norm_num

private theorem appendixRepairedAAux_aSlip_zero (u : aSlipHierarchy.Node 0) :
    appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) u = 1 := by
  simp [appendixRepairedAAux, prefixTau_aSlipTau, aSlipQ]

private theorem appendixRepairedAAux_aSlip_one (u : aSlipHierarchy.Node 1) :
    appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) u = 9 := by
  have hconst : ∀ v ∈ aSlipHierarchy.children (0 : Fin 3) u,
      appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) v = 1 := fun v _ ↦
    appendixRepairedAAux_aSlip_zero v
  have hsup : ((aSlipHierarchy.children (0 : Fin 3) u).sup'
      (aSlipHierarchy.children_nonempty (0 : Fin 3) u) fun v ↦
      appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) v) = 1 := by
    rw [Finset.sup'_congr (aSlipHierarchy.children_nonempty (0 : Fin 3) u) rfl hconst,
      Finset.sup'_const]
  change (aSlipHierarchy.deviceCount u : ℝ) * aSlipQ 1 * prefixTau aSlipTau 1 +
    (1 + aSlipQ 1) *
      ((aSlipHierarchy.children (0 : Fin 3) u).sup'
        (aSlipHierarchy.children_nonempty (0 : Fin 3) u) fun v ↦
        appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 0 (by decide) v) = 9
  rw [aSlipHierarchy_deviceCount_one u, prefixTau_aSlipTau, hsup, show aSlipQ 1 = 2 from rfl]
  norm_num

private theorem appendixRepairedAAux_aSlip_two (u : aSlipHierarchy.Node 2) :
    appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 2 (by decide) u = 72 := by
  have hconst : ∀ v ∈ aSlipHierarchy.children (1 : Fin 3) u,
      appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) v = 9 := fun v _ ↦
    appendixRepairedAAux_aSlip_one v
  have hsup : ((aSlipHierarchy.children (1 : Fin 3) u).sup'
      (aSlipHierarchy.children_nonempty (1 : Fin 3) u) fun v ↦
      appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) v) = 9 := by
    rw [Finset.sup'_congr (aSlipHierarchy.children_nonempty (1 : Fin 3) u) rfl hconst,
      Finset.sup'_const]
  change (aSlipHierarchy.deviceCount u : ℝ) * aSlipQ 2 * prefixTau aSlipTau 2 +
    (1 + aSlipQ 2) *
      ((aSlipHierarchy.children (1 : Fin 3) u).sup'
        (aSlipHierarchy.children_nonempty (1 : Fin 3) u) fun v ↦
        appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 1 (by decide) v) = 72
  rw [aSlipHierarchy_deviceCount_two u, prefixTau_aSlipTau, hsup, show aSlipQ 2 = 3 from rfl]
  norm_num

/-- On `aSlipHierarchy` (`br = ![3, 4, 5]`), `q = ![1, 2, 3]`, `τ = ![1, 1, 1]`, the literal
Theorem 1 formula evaluates to `144`. -/
theorem paperLiteralA_eq : paperLiteralA aSlipHierarchy aSlipQ aSlipTau 2 = 144 := by
  rw [paperLiteralA_def]
  change Finset.univ.sup' Finset.univ_nonempty
      (paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 2 (by decide)) = 144
  have hconst : ∀ u ∈ (Finset.univ : Finset (aSlipHierarchy.Node 2)),
      paperLiteralAAux aSlipHierarchy aSlipQ aSlipTau 2 (by decide) u = 144 := fun u _ ↦
    paperLiteralAAux_aSlip_two u
  rw [Finset.sup'_congr Finset.univ_nonempty rfl hconst, Finset.sup'_const]

/-- On `aSlipHierarchy` (`br = ![3, 4, 5]`), `q = ![1, 2, 3]`, `τ = ![1, 1, 1]`, the Appendix
repaired formula evaluates to `72`. -/
theorem appendixRepairedA_eq : appendixRepairedA aSlipHierarchy aSlipQ aSlipTau 2 = 72 := by
  rw [appendixRepairedA_def]
  change Finset.univ.sup' Finset.univ_nonempty
      (appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 2 (by decide)) = 72
  have hconst : ∀ u ∈ (Finset.univ : Finset (aSlipHierarchy.Node 2)),
      appendixRepairedAAux aSlipHierarchy aSlipQ aSlipTau 2 (by decide) u = 72 := fun u _ ↦
    appendixRepairedAAux_aSlip_two u
  rw [Finset.sup'_congr Finset.univ_nonempty rfl hconst, Finset.sup'_const]

/-- Three-layer nested quantized hierarchical average `Q₂ (avg (Q₁ (avg (Q₀ v₀))))` on
`H : Hierarchy 3`. -/
noncomputable def nestedQuantAgg3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Hierarchy 3) (Q : Fin 3 → Bool → E → E)
    (ξ : (H.Node 0 → Bool) × (H.Node 1 → Bool) × (H.Node 2 → Bool))
    (v₀ : H.Node 0 → E) : E :=
  let y₁ : H.Node 1 → E := fun u₁ ↦
    ∑ i ∈ H.children 0 u₁, ((H.deviceCount i : ℝ) / (H.deviceCount u₁ : ℝ)) • Q 0 (ξ.1 i) (v₀ i)
  let y₂ : H.Node 2 → E := fun u₂ ↦
    ∑ u₁ ∈ H.children 1 u₂,
      ((H.deviceCount u₁ : ℝ) / (H.deviceCount u₂ : ℝ)) • Q 1 (ξ.2.1 u₁) (y₁ u₁)
  ∑ u₂ ∈ H.children 2 H.cloud,
    ((H.deviceCount u₂ : ℝ) / (H.totalDevices : ℝ)) • Q 2 (ξ.2.2 u₂) (y₂ u₂)

theorem nestedQuantAgg3_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Hierarchy 3) (Q : Fin 3 → Bool → E → E)
    (ξ : (H.Node 0 → Bool) × (H.Node 1 → Bool) × (H.Node 2 → Bool))
    (v₀ : H.Node 0 → E) :
    nestedQuantAgg3 H Q ξ v₀ =
      let y₁ : H.Node 1 → E := fun u₁ ↦
        ∑ i ∈ H.children 0 u₁, ((H.deviceCount i : ℝ) / (H.deviceCount u₁ : ℝ)) • Q 0 (ξ.1 i) (v₀ i)
      let y₂ : H.Node 2 → E := fun u₂ ↦
        ∑ u₁ ∈ H.children 1 u₂,
          ((H.deviceCount u₁ : ℝ) / (H.deviceCount u₂ : ℝ)) • Q 1 (ξ.2.1 u₁) (y₁ u₁)
      ∑ u₂ ∈ H.children 2 H.cloud,
        ((H.deviceCount u₂ : ℝ) / (H.totalDevices : ℝ)) • Q 2 (ξ.2.2 u₂) (y₂ u₂) := by
  rfl

private theorem integral_pi_inner_sum_subset_sub_eq_zero {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Bool → E → E} {μ : Measure Bool} [IsProbabilityMeasure μ] {α : ℝ}
    (hC : Optimization.IsUnbiasedCompressor C μ α) (S : Finset ι) (w : ι → ℝ)
    (u₀ : E) (v : ι → E) :
    ∫ ξ : ι → Bool, ⟪u₀, ∑ i ∈ S, w i • (C (ξ i) (v i) - v i)⟫
      ∂(Measure.pi fun _ : ι ↦ μ) = 0 := by
  let P : Measure (ι → Bool) := Measure.pi fun _ : ι ↦ μ
  have hint : ∀ i : ι, Integrable (fun ξ : ι → Bool ↦ ⟪u₀, w i • (C (ξ i) (v i) - v i)⟫) P := by
    intro i
    have hmem : MemLp (fun ξ : ι → Bool ↦ C (ξ i) (v i) - v i) 2 P :=
      IsUnbiasedCompressor.memLp_pi_error hC i (v i)
    exact (innerSL ℝ u₀).integrable_comp ((hmem.integrable one_le_two).smul (w i))
  simp_rw [inner_sum, real_inner_smul_right]
  rw [integral_finsetSum S fun i _ ↦ by
    simpa only [real_inner_smul_right] using hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  have h0 : ∫ ξ : ι → Bool, ⟪u₀, C (ξ i) (v i) - v i⟫ ∂P = 0 := by
    have him := (IsUnbiasedCompressor.memLp_pi_error hC i (v i)).integrable one_le_two
    change ∫ ξ : ι → Bool, (innerSL ℝ u₀) (C (ξ i) (v i) - v i) ∂P = 0
    rw [(innerSL ℝ u₀).integral_comp_comm him,
      IsUnbiasedCompressor.integral_pi_error_eq_zero hC i (v i), map_zero]
  rw [h0, mul_zero]

private theorem integral_pi_norm_sum_subset_sub_sq_eq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Bool → E → E} {μ : Measure Bool} [IsProbabilityMeasure μ] {α : ℝ}
    (hC : Optimization.IsUnbiasedCompressor C μ α) (S : Finset ι) (w : ι → ℝ)
    (v : ι → E) :
    ∫ ξ : ι → Bool, ‖∑ i ∈ S, w i • (C (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi fun _ : ι ↦ μ) =
      ∑ i ∈ S, (w i) ^ 2 * ∫ b, ‖C b (v i) - v i‖ ^ 2 ∂μ :=
  IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_eq hC S w v

private theorem integral_pi_smul_eval_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Bool → E → E} {μ : Measure Bool}
    [IsProbabilityMeasure μ] {α : ℝ} (hC : Optimization.IsUnbiasedCompressor C μ α)
    (i : ι) (c : ℝ) (v : E) :
    ∫ ξ : ι → Bool, c • C (ξ i) v ∂(Measure.pi fun _ : ι ↦ μ) = c • v := by
  rw [integral_smul, integral_comp_eval (X := fun _ : ι ↦ Bool) (f := fun b ↦ C b v)
    (hC.aestronglyMeasurable v), hC.integral_eq v]

private theorem integral_norm_add_sq_eq_of_cross_zero {α E : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure α) [IsProbabilityMeasure μ] (a : E) (d : α → E)
    (hcross : ∫ x, ⟪a, d x⟫ ∂μ = 0) :
    ∫ x, ‖a + d x‖ ^ 2 ∂μ = ‖a‖ ^ 2 + ∫ x, ‖d x‖ ^ 2 ∂μ := by
  have hpt : (fun x ↦ ‖a + d x‖ ^ 2) = fun x ↦ ‖a‖ ^ 2 + 2 * ⟪a, d x⟫ + ‖d x‖ ^ 2 := by
    ext x
    exact norm_add_sq_real a (d x)
  rw [hpt, integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_const, probReal_univ, one_smul, integral_const_mul, hcross, mul_zero, add_zero]

private theorem integral_norm_sq_eq_center_add_var {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → E) (c : E) (hf : ∫ x, f x ∂μ = c) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖c‖ ^ 2 + ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
  have hcross : ∫ x, ⟪c, f x - c⟫ ∂μ = 0 := by
    change ∫ x, (innerSL ℝ c) (f x - c) ∂μ = 0
    rw [(innerSL ℝ c).integral_comp_comm .of_finite,
      integral_sub .of_finite (integrable_const c), hf, integral_const, probReal_univ,
      one_smul, sub_self, map_zero]
  simpa [add_sub_cancel] using
    integral_norm_add_sq_eq_of_cross_zero μ c (fun x ↦ f x - c) hcross

private theorem integral_norm_sub_sq_eq_sub_center {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → E) (c : E) (hf : ∫ x, f x ∂μ = c) :
    ∫ x, ‖f x - c‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ - ‖c‖ ^ 2 := by
  linarith [integral_norm_sq_eq_center_add_var μ f c hf]

/-- Exact 1-step nested quantization variance on `aSlipHierarchy` (`br = ![3, 4, 5]`,
`q = ![1, 2, 3]`, `τ = ![1, 1, 1]`) equals `appendixRepairedA / N_tot = 72 / 60 ≠ 144 / 60`,
and exact second moment equals `1 + 72 / 60 ≠ 1 + 144 / 60`. -/
theorem nestedQuantAgg3_variance_eq :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Q : Fin 3 → Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun n ↦ skewedCompressor (aSlipQ n) 1
    let P_layer : (n : Fin 3) → Measure (aSlipHierarchy.Node n.castSucc → Bool) :=
      fun n ↦ Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ n + 1))
    let P : Measure ((aSlipHierarchy.Node 0 → Bool) × (aSlipHierarchy.Node 1 → Bool) ×
        (aSlipHierarchy.Node 2 → Bool)) :=
      (P_layer 0).prod ((P_layer 1).prod (P_layer 2))
    (∫ ξ, nestedQuantAgg3 aSlipHierarchy Q ξ (fun _ ↦ e₀) ∂P = e₀) ∧
      (∫ ξ, ‖nestedQuantAgg3 aSlipHierarchy Q ξ (fun _ ↦ e₀) - e₀‖ ^ 2 ∂P =
        appendixRepairedA aSlipHierarchy aSlipQ aSlipTau 2 / (aSlipHierarchy.totalDevices : ℝ)) ∧
      (appendixRepairedA aSlipHierarchy aSlipQ aSlipTau 2 /
        (aSlipHierarchy.totalDevices : ℝ) = 72 / 60) ∧
      ((72 / 60 : ℝ) ≠ 144 / 60) ∧
      (∫ ξ, ‖nestedQuantAgg3 aSlipHierarchy Q ξ (fun _ ↦ e₀)‖ ^ 2 ∂P = 1 + 72 / 60) := by
  intro e₀ Q P_layer P
  have ha_pos : ∀ n : Fin 3, 0 < aSlipQ n := fun n ↦ by fin_cases n <;> simp [aSlipQ]
  have hp_mem : ∀ n : Fin 3, 1 / (aSlipQ n + 1) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have ha := ha_pos n
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hprob_b : ∀ n : Fin 3, IsProbabilityMeasure (skewedCoinMeasure (1 / (aSlipQ n + 1))) :=
    fun n ↦ isProbabilityMeasure_skewedCoinMeasure (hp_mem n).1 (hp_mem n).2
  have : IsProbabilityMeasure (skewedCoinMeasure (1 / (aSlipQ 0 + 1))) := hprob_b 0
  have : IsProbabilityMeasure (skewedCoinMeasure (1 / (aSlipQ 1 + 1))) := hprob_b 1
  have : IsProbabilityMeasure (skewedCoinMeasure (1 / (aSlipQ 2 + 1))) := hprob_b 2
  let P₀ : Measure (aSlipHierarchy.Node 0 → Bool) := P_layer 0
  let P₁ : Measure (aSlipHierarchy.Node 1 → Bool) := P_layer 1
  let P₂ : Measure (aSlipHierarchy.Node 2 → Bool) := P_layer 2
  have hP_eq : P = P₀.prod (P₁.prod P₂) := rfl
  have : IsProbabilityMeasure P₀ := by dsimp [P₀, P_layer]; infer_instance
  have : IsProbabilityMeasure P₁ := by dsimp [P₁, P_layer]; infer_instance
  have : IsProbabilityMeasure P₂ := by dsimp [P₂, P_layer]; infer_instance
  have : IsProbabilityMeasure P := by rw [hP_eq]; infer_instance
  have hcomp : ∀ n : Fin 3,
      Optimization.IsUnbiasedCompressor (Q n) (skewedCoinMeasure (1 / (aSlipQ n + 1)))
        (aSlipQ n) := fun n ↦ by
    simpa [Q, one_mul, add_comm] using
      isUnbiasedCompressor_skewedCompressor (H := EuclideanSpace ℝ (Fin 1)) (ha_pos n) zero_lt_one
  have hvar_b : ∀ (n : Fin 3) (v : EuclideanSpace ℝ (Fin 1)),
      ∫ b, ‖Q n b v - v‖ ^ 2 ∂skewedCoinMeasure (1 / (aSlipQ n + 1)) = aSlipQ n * ‖v‖ ^ 2 := by
    intro n v
    simpa [Q, mul_one, add_comm] using
      integral_norm_skewedCompressor_sub_sq (H := EuclideanSpace ℝ (Fin 1)) (ha_pos n) zero_lt_one v
  have he0_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_single, norm_one]
  let y₁ : (aSlipHierarchy.Node 0 → Bool) → aSlipHierarchy.Node 1 → EuclideanSpace ℝ (Fin 1) :=
    fun ξ₀ u₁ ↦ ∑ i ∈ aSlipHierarchy.children 0 u₁,
      ((aSlipHierarchy.deviceCount i : ℝ) / (aSlipHierarchy.deviceCount u₁ : ℝ)) • Q 0 (ξ₀ i) e₀
  let y₂ : (aSlipHierarchy.Node 0 → Bool) → (aSlipHierarchy.Node 1 → Bool) →
      aSlipHierarchy.Node 2 → EuclideanSpace ℝ (Fin 1) :=
    fun ξ₀ ξ₁ u₂ ↦ ∑ u₁ ∈ aSlipHierarchy.children 1 u₂,
      ((aSlipHierarchy.deviceCount u₁ : ℝ) / (aSlipHierarchy.deviceCount u₂ : ℝ)) •
        Q 1 (ξ₁ u₁) (y₁ ξ₀ u₁)
  have hy₁_mean : ∀ u₁ : aSlipHierarchy.Node 1, ∫ ξ₀, y₁ ξ₀ u₁ ∂P₀ = e₀ := fun u₁ ↦ by
    simp only [y₁]
    rw [integral_finsetSum (aSlipHierarchy.children 0 u₁) fun _ _ ↦ .of_finite]
    have hterm : ∀ i ∈ aSlipHierarchy.children 0 u₁,
        ∫ ξ₀, ((aSlipHierarchy.deviceCount i : ℝ) / (aSlipHierarchy.deviceCount u₁ : ℝ)) •
          Q 0 (ξ₀ i) e₀ ∂P₀ = (1 / 3 : ℝ) • e₀ := fun i _ ↦ by
      rw [show P₀ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 0 + 1)) from rfl,
        integral_pi_smul_eval_eq (hcomp 0), Hierarchy.deviceCount_zero,
        aSlipHierarchy_deviceCount_one u₁]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, aSlipHierarchy_card_children 0 u₁,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hy₁_var : ∀ u₁ : aSlipHierarchy.Node 1, ∫ ξ₀, ‖y₁ ξ₀ u₁ - e₀‖ ^ 2 ∂P₀ = 1 / 3 := fun u₁ ↦ by
    have hdiff : ∀ ξ₀ : aSlipHierarchy.Node 0 → Bool,
        y₁ ξ₀ u₁ - e₀ = ∑ i ∈ aSlipHierarchy.children 0 u₁, (1 / 3 : ℝ) • (Q 0 (ξ₀ i) e₀ - e₀) := by
      intro ξ₀
      have he0 : e₀ = ∑ _i ∈ aSlipHierarchy.children 0 u₁, (1 / 3 : ℝ) • e₀ := by
        rw [Finset.sum_const, aSlipHierarchy_card_children 0 u₁, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul]
        norm_num
      conv_lhs => rhs; rw [he0]
      simp only [y₁, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Hierarchy.deviceCount_zero, aSlipHierarchy_deviceCount_one u₁, smul_sub]; norm_num
    simp_rw [hdiff]
    refine (integral_pi_norm_sum_subset_sub_sq_eq (hcomp 0) (aSlipHierarchy.children 0 u₁)
      (fun _ ↦ 1 / 3) (fun _ ↦ e₀)).trans ?_
    simp_rw [hvar_b 0 e₀, he0_norm, one_pow, mul_one]
    rw [show aSlipQ 0 = 1 from rfl, Finset.sum_const, aSlipHierarchy_card_children 0 u₁,
      nsmul_eq_mul]
    norm_num
  have hy₁_sq : ∀ u₁ : aSlipHierarchy.Node 1, ∫ ξ₀, ‖y₁ ξ₀ u₁‖ ^ 2 ∂P₀ = 4 / 3 := fun u₁ ↦ by
    rw [integral_norm_sq_eq_center_add_var P₀ (fun ξ₀ ↦ y₁ ξ₀ u₁) e₀ (hy₁_mean u₁),
      he0_norm, hy₁_var u₁]
    norm_num
  let z₂ : (aSlipHierarchy.Node 0 → Bool) → aSlipHierarchy.Node 2 → EuclideanSpace ℝ (Fin 1) :=
    fun ξ₀ u₂ ↦ ∑ u₁ ∈ aSlipHierarchy.children 1 u₂, (1 / 4 : ℝ) • y₁ ξ₀ u₁
  have hy₂_expr : ∀ ξ₀ ξ₁ u₂,
      y₂ ξ₀ ξ₁ u₂ = ∑ u₁ ∈ aSlipHierarchy.children 1 u₂, (1 / 4 : ℝ) • Q 1 (ξ₁ u₁) (y₁ ξ₀ u₁) :=
    fun ξ₀ ξ₁ u₂ ↦ Finset.sum_congr rfl fun u₁ _ ↦ by
      rw [aSlipHierarchy_deviceCount_one u₁, aSlipHierarchy_deviceCount_two u₂]; norm_num
  have hy₂_mean_inner : ∀ ξ₀ u₂, ∫ ξ₁, y₂ ξ₀ ξ₁ u₂ ∂P₁ = z₂ ξ₀ u₂ := fun ξ₀ u₂ ↦ by
    simp_rw [hy₂_expr]
    rw [integral_finsetSum (aSlipHierarchy.children 1 u₂) fun _ _ ↦ .of_finite]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [show P₁ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 1 + 1)) from rfl,
      integral_pi_smul_eval_eq (hcomp 1)]
  have hz₂_mean : ∀ u₂ : aSlipHierarchy.Node 2, ∫ ξ₀, z₂ ξ₀ u₂ ∂P₀ = e₀ := fun u₂ ↦ by
    simp only [z₂]
    rw [integral_finsetSum (aSlipHierarchy.children 1 u₂) fun _ _ ↦ .of_finite]
    have hterm : ∀ u₁ ∈ aSlipHierarchy.children 1 u₂,
        ∫ ξ₀, (1 / 4 : ℝ) • y₁ ξ₀ u₁ ∂P₀ = (1 / 4 : ℝ) • e₀ := fun u₁ _ ↦ by
      rw [integral_smul, hy₁_mean u₁]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, aSlipHierarchy_card_children 1 u₂,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hz₂_subtree : ∀ ξ₀ u₂,
      z₂ ξ₀ u₂ = ∑ i ∈ aSlipHierarchy.subtreeDevices u₂, (1 / 12 : ℝ) • Q 0 (ξ₀ i) e₀ := by
    intro ξ₀ u₂
    have hsub : z₂ ξ₀ u₂ = ∑ u₁ ∈ aSlipHierarchy.children 1 u₂,
        ∑ i ∈ aSlipHierarchy.children 0 u₁, (1 / 12 : ℝ) • Q 0 (ξ₀ i) e₀ := by
      simp only [z₂, y₁, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Hierarchy.deviceCount_zero, aSlipHierarchy_deviceCount_one u₁, smul_smul]; norm_num
    have hpart : aSlipHierarchy.subtreeDevices u₂ =
        (aSlipHierarchy.children 1 u₂).biUnion (aSlipHierarchy.children 0) := by
      rw [aSlipHierarchy.subtreeDevices_succ_eq_biUnion 1 u₂]
      exact Finset.biUnion_congr rfl fun u₁ _ ↦
        aSlipHierarchy.subtreeDevices_one_eq_children (by decide : 0 < 3) u₁
    have hsum_bi := Finset.sum_biUnion (s := aSlipHierarchy.children 1 u₂)
      (t := aSlipHierarchy.children 0) (f := fun i ↦ (1 / 12 : ℝ) • Q 0 (ξ₀ i) e₀)
      fun a _ b _ hab ↦ aSlipHierarchy.disjoint_children 0 hab
    exact hsub.trans (hsum_bi.symm.trans (by rw [← hpart]))
  have hz₂_var : ∀ u₂ : aSlipHierarchy.Node 2, ∫ ξ₀, ‖z₂ ξ₀ u₂ - e₀‖ ^ 2 ∂P₀ = 1 / 12 := fun u₂ ↦ by
    have hcard : (aSlipHierarchy.subtreeDevices u₂).card = 12 := by
      rw [← Hierarchy.deviceCount_def, aSlipHierarchy_deviceCount_two u₂]
    have hdiff : ∀ ξ₀ : aSlipHierarchy.Node 0 → Bool,
        z₂ ξ₀ u₂ - e₀ =
          ∑ i ∈ aSlipHierarchy.subtreeDevices u₂, (1 / 12 : ℝ) • (Q 0 (ξ₀ i) e₀ - e₀) := fun ξ₀ ↦ by
      have he0 : e₀ = ∑ _i ∈ aSlipHierarchy.subtreeDevices u₂, (1 / 12 : ℝ) • e₀ := by
        rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
      conv_lhs => rhs; rw [he0]
      rw [hz₂_subtree, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    simp_rw [hdiff]
    rw [show P₀ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 0 + 1)) from rfl,
      integral_pi_norm_sum_subset_sub_sq_eq (hcomp 0) (aSlipHierarchy.subtreeDevices u₂)
        (fun _ ↦ 1 / 12) (fun _ ↦ e₀)]
    simp_rw [hvar_b 0 e₀, he0_norm, one_pow, mul_one]
    rw [show aSlipQ 0 = 1 from rfl, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have hz₂_sq : ∀ u₂ : aSlipHierarchy.Node 2, ∫ ξ₀, ‖z₂ ξ₀ u₂‖ ^ 2 ∂P₀ = 13 / 12 := fun u₂ ↦ by
    rw [integral_norm_sq_eq_center_add_var P₀ (fun ξ₀ ↦ z₂ ξ₀ u₂) e₀ (hz₂_mean u₂),
      he0_norm, hz₂_var u₂]
    norm_num
  have hy₂_sq_inner : ∀ ξ₀ u₂,
      ∫ ξ₁, ‖y₂ ξ₀ ξ₁ u₂‖ ^ 2 ∂P₁ =
        ‖z₂ ξ₀ u₂‖ ^ 2 + (1 / 8 : ℝ) * ∑ u₁ ∈ aSlipHierarchy.children 1 u₂, ‖y₁ ξ₀ u₁‖ ^ 2 := by
    intro ξ₀ u₂
    let d₂ : (aSlipHierarchy.Node 1 → Bool) → EuclideanSpace ℝ (Fin 1) := fun ξ₁ ↦
      ∑ u₁ ∈ aSlipHierarchy.children 1 u₂, (1 / 4 : ℝ) • (Q 1 (ξ₁ u₁) (y₁ ξ₀ u₁) - y₁ ξ₀ u₁)
    have hsplit : ∀ ξ₁, y₂ ξ₀ ξ₁ u₂ = z₂ ξ₀ u₂ + d₂ ξ₁ := fun ξ₁ ↦ by
      rw [hy₂_expr]; simp only [z₂, d₂, smul_sub, Finset.sum_sub_distrib, add_sub_cancel]
    have hcross : ∫ ξ₁, ⟪z₂ ξ₀ u₂, d₂ ξ₁⟫ ∂P₁ = 0 := by
      rw [show P₁ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 1 + 1)) from rfl]
      exact integral_pi_inner_sum_subset_sub_eq_zero (hcomp 1) (aSlipHierarchy.children 1 u₂)
        (fun _ ↦ 1 / 4) (z₂ ξ₀ u₂) (y₁ ξ₀)
    have hvar2 : ∫ ξ₁, ‖d₂ ξ₁‖ ^ 2 ∂P₁ =
        (1 / 8 : ℝ) * ∑ u₁ ∈ aSlipHierarchy.children 1 u₂, ‖y₁ ξ₀ u₁‖ ^ 2 := by
      simp only [d₂]
      refine (integral_pi_norm_sum_subset_sub_sq_eq (hcomp 1) (aSlipHierarchy.children 1 u₂)
        (fun _ ↦ 1 / 4) (y₁ ξ₀)).trans ?_
      simp_rw [hvar_b 1, show aSlipQ 1 = 2 from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u₁ _ ↦ by ring
    simp_rw [hsplit]
    rw [integral_norm_add_sq_eq_of_cross_zero P₁ (z₂ ξ₀ u₂) d₂ hcross, hvar2]
  have hy₂_sq : ∀ u₂ : aSlipHierarchy.Node 2,
      ∫ ξ₀, (∫ ξ₁, ‖y₂ ξ₀ ξ₁ u₂‖ ^ 2 ∂P₁) ∂P₀ = 7 / 4 := fun u₂ ↦ by
    simp_rw [hy₂_sq_inner]
    have hterm : ∀ u₁ ∈ aSlipHierarchy.children 1 u₂,
        ∫ ξ₀, ‖y₁ ξ₀ u₁‖ ^ 2 ∂P₀ = 4 / 3 := fun u₁ _ ↦ hy₁_sq u₁
    rw [integral_add .of_finite .of_finite, hz₂_sq u₂, integral_const_mul,
      integral_finsetSum (aSlipHierarchy.children 1 u₂) fun _ _ ↦ .of_finite,
      Finset.sum_congr rfl hterm, Finset.sum_const,
      aSlipHierarchy_card_children 1 u₂, nsmul_eq_mul]
    norm_num
  let z₃ : (aSlipHierarchy.Node 0 → Bool) → (aSlipHierarchy.Node 1 → Bool) →
      EuclideanSpace ℝ (Fin 1) :=
    fun ξ₀ ξ₁ ↦ ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud, (1 / 5 : ℝ) • y₂ ξ₀ ξ₁ u₂
  let w₃ : (aSlipHierarchy.Node 0 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun ξ₀ ↦ ∑ u₁ : aSlipHierarchy.Node 1, (1 / 20 : ℝ) • y₁ ξ₀ u₁
  have hy₃_expr : ∀ ξ₀ ξ₁ ξ₂,
      nestedQuantAgg3 aSlipHierarchy Q (ξ₀, ξ₁, ξ₂) (fun _ ↦ e₀) =
        ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud,
          (1 / 5 : ℝ) • Q 2 (ξ₂ u₂) (y₂ ξ₀ ξ₁ u₂) := by
    intro ξ₀ ξ₁ ξ₂
    change ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud,
      ((aSlipHierarchy.deviceCount u₂ : ℝ) / (aSlipHierarchy.totalDevices : ℝ)) •
        Q 2 (ξ₂ u₂) (y₂ ξ₀ ξ₁ u₂) = _
    exact Finset.sum_congr rfl fun u₂ _ ↦ by
      rw [aSlipHierarchy_deviceCount_two u₂, aSlipHierarchy_totalDevices]; norm_num
  have hy₃_mean_inner : ∀ ξ₀ ξ₁,
      ∫ ξ₂, nestedQuantAgg3 aSlipHierarchy Q (ξ₀, ξ₁, ξ₂) (fun _ ↦ e₀) ∂P₂ = z₃ ξ₀ ξ₁ := by
    intro ξ₀ ξ₁
    simp_rw [hy₃_expr]
    rw [integral_finsetSum (aSlipHierarchy.children 2 aSlipHierarchy.cloud) fun _ _ ↦ .of_finite]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [show P₂ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 2 + 1)) from rfl,
      integral_pi_smul_eval_eq (hcomp 2)]
  have hz₃_eq_sum_node1 : ∀ ξ₀ ξ₁,
      z₃ ξ₀ ξ₁ = ∑ u₁ : aSlipHierarchy.Node 1, (1 / 20 : ℝ) • Q 1 (ξ₁ u₁) (y₁ ξ₀ u₁) := by
    intro ξ₀ ξ₁
    have hch2 : aSlipHierarchy.children 2 aSlipHierarchy.cloud = Finset.univ := by
      ext u₂; simp only [Hierarchy.mem_children_iff, Finset.mem_univ, iff_true]
      exact aSlipHierarchy.eq_cloud _
    have hsub : z₃ ξ₀ ξ₁ = ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud,
        ∑ u₁ ∈ aSlipHierarchy.children 1 u₂, (1 / 20 : ℝ) • Q 1 (ξ₁ u₁) (y₁ ξ₀ u₁) := by
      simp only [z₃]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [hy₂_expr, Finset.smul_sum]
      exact Finset.sum_congr rfl fun u₁ _ ↦ by rw [smul_smul]; norm_num
    have hsum_bi := Finset.sum_biUnion (s := (Finset.univ : Finset (aSlipHierarchy.Node 2)))
      (t := aSlipHierarchy.children 1) (f := fun u₁ ↦ (1 / 20 : ℝ) • Q 1 (ξ₁ u₁) (y₁ ξ₀ u₁))
      fun a _ b _ hab ↦ aSlipHierarchy.disjoint_children 1 hab
    rw [hch2] at hsub
    exact hsub.trans (hsum_bi.symm.trans (by rw [aSlipHierarchy.biUnion_children_eq_univ 1]))
  have hz₃_mean_inner : ∀ ξ₀, ∫ ξ₁, z₃ ξ₀ ξ₁ ∂P₁ = w₃ ξ₀ := fun ξ₀ ↦ by
    simp_rw [hz₃_eq_sum_node1]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ .of_finite]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [show P₁ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 1 + 1)) from rfl,
      integral_pi_smul_eval_eq (hcomp 1)]
  have hw₃_eq_sum_node0 : ∀ ξ₀,
      w₃ ξ₀ = ∑ i : aSlipHierarchy.Node 0, (1 / 60 : ℝ) • Q 0 (ξ₀ i) e₀ := by
    intro ξ₀
    have hsub : w₃ ξ₀ = ∑ u₁ : aSlipHierarchy.Node 1,
        ∑ i ∈ aSlipHierarchy.children 0 u₁, (1 / 60 : ℝ) • Q 0 (ξ₀ i) e₀ := by
      simp only [w₃, y₁, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Hierarchy.deviceCount_zero, aSlipHierarchy_deviceCount_one u₁, smul_smul]; norm_num
    have hsum_bi : ∑ i ∈ (Finset.univ : Finset (aSlipHierarchy.Node 1)).biUnion
          (aSlipHierarchy.children 0), (1 / 60 : ℝ) • Q 0 (ξ₀ i) e₀ =
        ∑ u₁ : aSlipHierarchy.Node 1, ∑ i ∈ aSlipHierarchy.children 0 u₁,
          (1 / 60 : ℝ) • Q 0 (ξ₀ i) e₀ :=
      Finset.sum_biUnion fun a _ b _ hab ↦ aSlipHierarchy.disjoint_children 0 hab
    rw [hsub, ← hsum_bi, aSlipHierarchy.biUnion_children_eq_univ 0]
    rfl
  have hw₃_mean : ∫ ξ₀, w₃ ξ₀ ∂P₀ = e₀ := by
    simp_rw [hw₃_eq_sum_node0]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ .of_finite]
    have hterm : ∀ i ∈ (Finset.univ : Finset (aSlipHierarchy.Node 0)),
        ∫ ξ₀, (1 / 60 : ℝ) • Q 0 (ξ₀ i) e₀ ∂P₀ = (1 / 60 : ℝ) • e₀ := fun i _ ↦ by
      rw [show P₀ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 0 + 1)) from rfl,
        integral_pi_smul_eval_eq (hcomp 0)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ,
      ← Hierarchy.totalDevices_def, aSlipHierarchy_totalDevices, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    norm_num
  have hw₃_var : ∫ ξ₀, ‖w₃ ξ₀ - e₀‖ ^ 2 ∂P₀ = 1 / 60 := by
    have hcard0 : (Finset.univ : Finset (aSlipHierarchy.Node 0)).card = 60 := by
      rw [Finset.card_univ, ← Hierarchy.totalDevices_def, aSlipHierarchy_totalDevices]
    have hdiff : ∀ ξ₀ : aSlipHierarchy.Node 0 → Bool,
        w₃ ξ₀ - e₀ = ∑ i : aSlipHierarchy.Node 0, (1 / 60 : ℝ) • (Q 0 (ξ₀ i) e₀ - e₀) := fun ξ₀ ↦ by
      have he0 : e₀ = ∑ _i : aSlipHierarchy.Node 0, (1 / 60 : ℝ) • e₀ := by
        rw [Finset.sum_const, hcard0, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
      conv_lhs => rhs; rw [he0]
      rw [hw₃_eq_sum_node0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    simp_rw [hdiff]
    rw [show P₀ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 0 + 1)) from rfl,
      integral_pi_norm_sum_subset_sub_sq_eq (hcomp 0) Finset.univ (fun _ ↦ 1 / 60) (fun _ ↦ e₀)]
    simp_rw [hvar_b 0 e₀, he0_norm, one_pow, mul_one]
    rw [show aSlipQ 0 = 1 from rfl, Finset.sum_const, hcard0, nsmul_eq_mul]
    norm_num
  have hw₃_sq : ∫ ξ₀, ‖w₃ ξ₀‖ ^ 2 ∂P₀ = 61 / 60 := by
    rw [integral_norm_sq_eq_center_add_var P₀ w₃ e₀ hw₃_mean, he0_norm, hw₃_var]; norm_num
  have hz₃_sq_inner : ∀ ξ₀,
      ∫ ξ₁, ‖z₃ ξ₀ ξ₁‖ ^ 2 ∂P₁ =
        ‖w₃ ξ₀‖ ^ 2 + (1 / 200 : ℝ) * ∑ u₁ : aSlipHierarchy.Node 1, ‖y₁ ξ₀ u₁‖ ^ 2 := by
    intro ξ₀
    let d₃ : (aSlipHierarchy.Node 1 → Bool) → EuclideanSpace ℝ (Fin 1) := fun ξ₁ ↦
      ∑ u₁ : aSlipHierarchy.Node 1, (1 / 20 : ℝ) • (Q 1 (ξ₁ u₁) (y₁ ξ₀ u₁) - y₁ ξ₀ u₁)
    have hsplit : ∀ ξ₁, z₃ ξ₀ ξ₁ = w₃ ξ₀ + d₃ ξ₁ := fun ξ₁ ↦ by
      rw [hz₃_eq_sum_node1]; simp only [w₃, d₃, smul_sub, Finset.sum_sub_distrib, add_sub_cancel]
    have hcross : ∫ ξ₁, ⟪w₃ ξ₀, d₃ ξ₁⟫ ∂P₁ = 0 := by
      rw [show P₁ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 1 + 1)) from rfl]
      exact integral_pi_inner_sum_subset_sub_eq_zero (hcomp 1) Finset.univ (fun _ ↦ 1 / 20)
        (w₃ ξ₀) (y₁ ξ₀)
    have hvar3 : ∫ ξ₁, ‖d₃ ξ₁‖ ^ 2 ∂P₁ =
        (1 / 200 : ℝ) * ∑ u₁ : aSlipHierarchy.Node 1, ‖y₁ ξ₀ u₁‖ ^ 2 := by
      simp only [d₃]
      rw [show P₁ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 1 + 1)) from rfl,
        integral_pi_norm_sum_subset_sub_sq_eq (hcomp 1) Finset.univ (fun _ ↦ 1 / 20) (y₁ ξ₀)]
      simp_rw [hvar_b 1, show aSlipQ 1 = 2 from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u₁ _ ↦ by ring
    simp_rw [hsplit]
    rw [integral_norm_add_sq_eq_of_cross_zero P₁ (w₃ ξ₀) d₃ hcross, hvar3]
  have hz₃_sq : ∫ ξ₀, (∫ ξ₁, ‖z₃ ξ₀ ξ₁‖ ^ 2 ∂P₁) ∂P₀ = 69 / 60 := by
    simp_rw [hz₃_sq_inner]
    rw [integral_add .of_finite .of_finite, hw₃_sq, integral_const_mul,
      integral_finsetSum Finset.univ fun _ _ ↦ .of_finite,
      Finset.sum_congr rfl fun u₁ _ ↦ hy₁_sq u₁, Finset.sum_const, Finset.card_univ,
      ← Hierarchy.layerCard_def, aSlipHierarchy_layerCard_one, nsmul_eq_mul]
    norm_num
  have hy₃_sq_inner : ∀ ξ₀ ξ₁,
      ∫ ξ₂, ‖nestedQuantAgg3 aSlipHierarchy Q (ξ₀, ξ₁, ξ₂) (fun _ ↦ e₀)‖ ^ 2 ∂P₂ =
        ‖z₃ ξ₀ ξ₁‖ ^ 2 +
          (3 / 25 : ℝ) * ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud,
            ‖y₂ ξ₀ ξ₁ u₂‖ ^ 2 := by
    intro ξ₀ ξ₁
    let d₄ : (aSlipHierarchy.Node 2 → Bool) → EuclideanSpace ℝ (Fin 1) := fun ξ₂ ↦
      ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud,
        (1 / 5 : ℝ) • (Q 2 (ξ₂ u₂) (y₂ ξ₀ ξ₁ u₂) - y₂ ξ₀ ξ₁ u₂)
    have hsplit : ∀ ξ₂,
        nestedQuantAgg3 aSlipHierarchy Q (ξ₀, ξ₁, ξ₂) (fun _ ↦ e₀) = z₃ ξ₀ ξ₁ + d₄ ξ₂ := fun ξ₂ ↦
      by rw [hy₃_expr]; simp only [z₃, d₄, smul_sub, Finset.sum_sub_distrib, add_sub_cancel]
    have hcross : ∫ ξ₂, ⟪z₃ ξ₀ ξ₁, d₄ ξ₂⟫ ∂P₂ = 0 := by
      rw [show P₂ = Measure.pi fun _ ↦ skewedCoinMeasure (1 / (aSlipQ 2 + 1)) from rfl]
      exact integral_pi_inner_sum_subset_sub_eq_zero (hcomp 2)
        (aSlipHierarchy.children 2 aSlipHierarchy.cloud) (fun _ ↦ 1 / 5) (z₃ ξ₀ ξ₁) (y₂ ξ₀ ξ₁)
    have hvar4 : ∫ ξ₂, ‖d₄ ξ₂‖ ^ 2 ∂P₂ =
        (3 / 25 : ℝ) *
          ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud, ‖y₂ ξ₀ ξ₁ u₂‖ ^ 2 := by
      simp only [d₄]
      refine (integral_pi_norm_sum_subset_sub_sq_eq (hcomp 2)
        (aSlipHierarchy.children 2 aSlipHierarchy.cloud) (fun _ ↦ 1 / 5) (y₂ ξ₀ ξ₁)).trans ?_
      simp_rw [hvar_b 2, show aSlipQ 2 = 3 from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u₂ _ ↦ by ring
    simp_rw [hsplit]
    rw [integral_norm_add_sq_eq_of_cross_zero P₂ (z₃ ξ₀ ξ₁) d₄ hcross, hvar4]
  have hy₃_mean : ∫ ξ, nestedQuantAgg3 aSlipHierarchy Q ξ (fun _ ↦ e₀) ∂P = e₀ := by
    rw [hP_eq, integral_prod _ .of_finite]
    have h12 : ∀ ξ₀,
        ∫ ξ₁₂, nestedQuantAgg3 aSlipHierarchy Q (ξ₀, ξ₁₂) (fun _ ↦ e₀) ∂(P₁.prod P₂) =
          w₃ ξ₀ := fun ξ₀ ↦ by
      rw [integral_prod _ .of_finite]
      simp_rw [hy₃_mean_inner, hz₃_mean_inner]
    simp_rw [h12]
    exact hw₃_mean
  have hy₃_sq : ∫ ξ, ‖nestedQuantAgg3 aSlipHierarchy Q ξ (fun _ ↦ e₀)‖ ^ 2 ∂P = 1 + 72 / 60 := by
    rw [hP_eq, integral_prod _ .of_finite]
    have h12 : ∀ ξ₀,
        ∫ ξ₁₂, ‖nestedQuantAgg3 aSlipHierarchy Q (ξ₀, ξ₁₂) (fun _ ↦ e₀)‖ ^ 2 ∂(P₁.prod P₂) =
          (∫ ξ₁, ‖z₃ ξ₀ ξ₁‖ ^ 2 ∂P₁) +
            (3 / 25 : ℝ) * ∑ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud,
              ∫ ξ₁, ‖y₂ ξ₀ ξ₁ u₂‖ ^ 2 ∂P₁ := fun ξ₀ ↦ by
      rw [integral_prod _ .of_finite]
      simp_rw [hy₃_sq_inner]
      rw [integral_add .of_finite .of_finite, integral_const_mul,
        integral_finsetSum (aSlipHierarchy.children 2 aSlipHierarchy.cloud) fun _ _ ↦ .of_finite]
    simp_rw [h12]
    have hterm : ∀ u₂ ∈ aSlipHierarchy.children 2 aSlipHierarchy.cloud,
        ∫ ξ₀, (∫ ξ₁, ‖y₂ ξ₀ ξ₁ u₂‖ ^ 2 ∂P₁) ∂P₀ = 7 / 4 := fun u₂ _ ↦ hy₂_sq u₂
    rw [integral_add .of_finite .of_finite, hz₃_sq, integral_const_mul,
      integral_finsetSum (aSlipHierarchy.children 2 aSlipHierarchy.cloud) fun _ _ ↦ .of_finite,
      Finset.sum_congr rfl hterm, Finset.sum_const,
      aSlipHierarchy_card_children 2 aSlipHierarchy.cloud, nsmul_eq_mul]
    norm_num
  have hy₃_var : ∫ ξ, ‖nestedQuantAgg3 aSlipHierarchy Q ξ (fun _ ↦ e₀) - e₀‖ ^ 2 ∂P = 72 / 60 := by
    rw [integral_norm_sub_sq_eq_sub_center P _ e₀ hy₃_mean, hy₃_sq, he0_norm]
    norm_num
  have hrep : appendixRepairedA aSlipHierarchy aSlipQ aSlipTau 2 /
      (aSlipHierarchy.totalDevices : ℝ) = 72 / 60 := by
    rw [appendixRepairedA_eq, aSlipHierarchy_totalDevices]; norm_num
  exact ⟨hy₃_mean, hy₃_var.trans hrep.symm, hrep, by norm_num, hy₃_sq⟩

end AnIndexSlip

/-! ### Counterexample 3: Appendix A Steps `(a)`, `(b)`, and `(c)` -/

section AppendixACounterexamples

private theorem norm_sq_smul_single0 (c : ℝ) :
    ‖c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]

private theorem integral_piFinTwo_fairCoin (f : Bool → Bool → ℝ) :
    ∫ ξ : Fin 2 → Bool, f (ξ 0) (ξ 1)
        ∂(Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) =
      (f true true + f true false + f false true + f false false) / 4 := by
  let P₁ : Measure (Fin 1 → Bool) := Measure.pi fun _ : Fin 1 ↦ Optimization.fairCoinMeasure
  let P₂ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ Bool) 0
  have hmp : MeasurePreserving e.symm (Optimization.fairCoinMeasure.prod P₁) P₂ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) 0).symm
  have he0 : ∀ (b₀ : Bool) (r : Fin 1 → Bool), e.symm (b₀, r) 0 = b₀ := fun b₀ r ↦ by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_same (α := fun _ : Fin 2 ↦ Bool) 0 b₀ r
  have he1 : ∀ (b₀ : Bool) (r : Fin 1 → Bool), e.symm (b₀, r) 1 = r 0 := fun b₀ r ↦ by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 2 ↦ Bool) 0 b₀ r 0
  rw [← hmp.integral_comp']
  simp_rw [he0, he1]
  rw [integral_prod _ .of_finite]
  have hinner : ∀ b₀ : Bool,
      ∫ r : Fin 1 → Bool, f b₀ (r 0) ∂P₁ = (f b₀ true + f b₀ false) / 2 := by
    intro b₀
    dsimp [P₁]
    rw [integral_comp_eval (X := fun _ : Fin 1 ↦ Bool) (f := fun b₁ ↦ f b₀ b₁)
      StronglyMeasurable.of_discrete.aestronglyMeasurable, Optimization.integral_fairCoinMeasure]
    simp [smul_eq_mul]
    ring
  simp_rw [hinner, Optimization.integral_fairCoinMeasure]
  simp [smul_eq_mul]
  ring

private theorem sgdTwoStep_moments :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun w b ↦ w + if b then e₀ else -e₀
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ Optimization.fairCoinMeasure
    let w₁ : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun ξ ↦ runLoopSteps (fun b x ↦ x - (1 / 4 : ℝ) • g x b) 1 (fun _ ↦ ξ 0) 0
    (∀ w, ∫ b, g w b ∂Optimization.fairCoinMeasure = w) ∧
      (∀ w, ∫ b, ‖g w b - w‖ ^ 2 ∂Optimization.fairCoinMeasure = 1) ∧
      (∀ ξ, w₁ ξ = -(1 / 4 : ℝ) • g 0 (ξ 0)) ∧
      (∫ ξ, ‖g 0 (ξ 0) + g (w₁ ξ) (ξ 1)‖ ^ 2 ∂P = 25 / 16) ∧
      (∫ ξ, ‖(0 : EuclideanSpace ℝ (Fin 1)) + w₁ ξ‖ ^ 2 ∂P = 1 / 16) ∧
      (∫ ξ, ‖(g 0 (ξ 0) - 0) + (g (w₁ ξ) (ξ 1) - w₁ ξ)‖ ^ 2 ∂P = 2) := by
  intro e₀ g P w₁
  have hw₁ : ∀ ξ, w₁ ξ = -(1 / 4 : ℝ) • g 0 (ξ 0) := fun ξ ↦ by
    simp [w₁, runLoopSteps_succ, runLoopSteps_zero, neg_smul]
  have hunb : ∀ w, ∫ b, g w b ∂Optimization.fairCoinMeasure = w := fun w ↦ by
    rw [Optimization.integral_fairCoinMeasure]
    simp only [g, ↓reduceIte, Bool.false_eq_true]
    module
  have hvar : ∀ w, ∫ b, ‖g w b - w‖ ^ 2 ∂Optimization.fairCoinMeasure = 1 := fun w ↦ by
    rw [Optimization.integral_fairCoinMeasure]
    simp only [g, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_left, norm_neg, smul_eq_mul]
    rw [PiLp.norm_single, norm_one]
    norm_num
  have ht_sq : ∫ ξ, ‖g 0 (ξ 0) + g (w₁ ξ) (ξ 1)‖ ^ 2 ∂P = 25 / 16 := by
    have hval : ∀ b₀ b₁ : Bool, ‖g 0 b₀ + g (-(1 / 4 : ℝ) • g 0 b₀) b₁‖ ^ 2 =
        ((3 / 4 : ℝ) * (if b₀ then 1 else -1) + (if b₁ then 1 else -1)) ^ 2 := fun b₀ b₁ ↦ by
      rw [show g 0 b₀ + g (-(1 / 4 : ℝ) • g 0 b₀) b₁ =
          ((3 / 4 : ℝ) * (if b₀ then 1 else -1) + (if b₁ then 1 else -1)) • e₀ by
        cases b₀ <;> cases b₁ <;>
          simp only [g, zero_add, ↓reduceIte, Bool.false_eq_true] <;> module,
        norm_sq_smul_single0]
    simp_rw [hw₁, hval]
    rw [integral_piFinTwo_fairCoin fun b₀ b₁ ↦
      ((3 / 4 : ℝ) * (if b₀ then 1 else -1) + (if b₁ then 1 else -1)) ^ 2]
    norm_num
  have hw₁_sq : ∫ ξ, ‖(0 : EuclideanSpace ℝ (Fin 1)) + w₁ ξ‖ ^ 2 ∂P = 1 / 16 := by
    simp_rw [zero_add, hw₁]
    rw [integral_piFinTwo_fairCoin fun b₀ _ ↦ ‖-(1 / 4 : ℝ) • g 0 b₀‖ ^ 2]
    have hval : ∀ b₀ : Bool, ‖-(1 / 4 : ℝ) • g 0 b₀‖ ^ 2 = (1 / 16 : ℝ) := fun b₀ ↦ by
      rw [show -(1 / 4 : ℝ) • g 0 b₀ = ((if b₀ then (-1 / 4 : ℝ) else 1 / 4) • e₀) by
        cases b₀ <;> simp only [g, zero_add, ↓reduceIte, Bool.false_eq_true] <;> module,
        norm_sq_smul_single0]
      cases b₀ <;> norm_num
    simp_rw [hval]
    norm_num
  have hnoise_sq : ∫ ξ, ‖(g 0 (ξ 0) - 0) + (g (w₁ ξ) (ξ 1) - w₁ ξ)‖ ^ 2 ∂P = 2 := by
    have hval : ∀ b₀ b₁ : Bool, ‖(if b₀ then e₀ else -e₀) + (if b₁ then e₀ else -e₀)‖ ^ 2 =
        ((if b₀ then (1 : ℝ) else -1) + (if b₁ then 1 else -1)) ^ 2 := fun b₀ b₁ ↦ by
      rw [show (if b₀ then e₀ else -e₀) + (if b₁ then e₀ else -e₀) =
          ((if b₀ then (1 : ℝ) else -1) + (if b₁ then 1 else -1)) • e₀ by
        cases b₀ <;> cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> module,
        norm_sq_smul_single0]
    simp only [g, zero_add, sub_zero, add_sub_cancel_left]
    simp_rw [hval]
    rw [integral_piFinTwo_fairCoin fun b₀ b₁ ↦
      ((if b₀ then (1 : ℝ) else -1) + (if b₁ then 1 else -1)) ^ 2]
    norm_num
  exact ⟨hunb, hvar, hw₁, ht_sq, hw₁_sq, hnoise_sq⟩

/-- Counterexample 3(a): refutation of Appendix A Step `(a)` on
`F(w) = ‖w‖^2 / 2`, `g(w, b) = w + ±e₀` under `fairCoinMeasure`, `w₀ = 0`, `μ = 1 / 4`, and
`τ₁ = 2` sequential SGD steps (`25 / 16 ≠ 33 / 16`). -/
theorem appendixA_step_a_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun w b ↦ w + if b then e₀ else -e₀
    let w₀ : EuclideanSpace ℝ (Fin 1) := 0
    let μ : ℝ := 1 / 4
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ Optimization.fairCoinMeasure
    let w₁ : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun ξ ↦ runLoopSteps (fun b x ↦ x - μ • g x b) 1 (fun _ ↦ ξ 0) w₀
    let t : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun ξ ↦ g w₀ (ξ 0) + g (w₁ ξ) (ξ 1)
    TauCeti.HasLipschitzGrad 1 F id ∧
      (∀ w, ∫ b, g w b ∂Optimization.fairCoinMeasure = w) ∧
      (∀ w, ∫ b, ‖g w b - w‖ ^ 2 ∂Optimization.fairCoinMeasure = 1) ∧
      (∀ ξ, w₁ ξ = -(1 / 4 : ℝ) • g w₀ (ξ 0)) ∧
      (∫ ξ, ‖t ξ‖ ^ 2 ∂P = 25 / 16) ∧
      (∫ ξ, ‖w₀ + w₁ ξ‖ ^ 2 ∂P +
          ∫ ξ, ‖(g w₀ (ξ 0) - w₀) + (g (w₁ ξ) (ξ 1) - w₁ ξ)‖ ^ 2 ∂P = 33 / 16) ∧
      ((25 / 16 : ℝ) ≠ 33 / 16) := by
  intro e₀ F g w₀ μ P w₁ t
  obtain ⟨hunb, hvar, hw₁, ht_sq, hw₁_sq, hnoise_sq⟩ := sgdTwoStep_moments
  refine ⟨TauCeti.hasLipschitzGrad_half_norm_sq, hunb, hvar, hw₁, ht_sq, ?_, by norm_num⟩
  rw [hw₁_sq, hnoise_sq]
  norm_num

/-- Counterexample 3(b): refutation of Appendix A Step `(b)` at `N = 2`,
`τ = ![2, 2]`, `t₁ = 1`, `t₂ = 1`, `μ = 1 / 8`, `F(w) = ‖w‖^2 / 2`, `w₀ = e₀`: dropping the
inter-block AM-GM factor `N = 2` yields `28561 / 4096 > 16865 / 4096`. -/
theorem appendixA_step_b_counterexample :
    let H : Hierarchy 2 := uniformBranchingHierarchy ![1, 1] (by decide)
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let step : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ x - (1 / 8 : ℝ) • x
    let w_00 : EuclideanSpace ℝ (Fin 1) := runLoopSteps step 0 (fun _ ↦ ()) e₀
    let w_10 : EuclideanSpace ℝ (Fin 1) := runLoopSteps step 1 (fun _ ↦ ()) e₀
    let w_01 : EuclideanSpace ℝ (Fin 1) := runLoopSteps step 2 (fun _ ↦ ()) e₀
    H.totalDevices = 1 ∧
      TauCeti.HasLipschitzGrad 1 F id ∧
      w_00 = e₀ ∧ w_10 = (7 / 8 : ℝ) • e₀ ∧ w_01 = (49 / 64 : ℝ) • e₀ ∧
      ‖w_01 + (w_00 + w_10)‖ ^ 2 = 28561 / 4096 ∧
      (1 : ℝ) * ‖w_01‖ ^ 2 + (1 : ℝ) * 2 * (‖w_00‖ ^ 2 + ‖w_10‖ ^ 2) = 16865 / 4096 ∧
      (16865 / 4096 : ℝ) < 28561 / 4096 := by
  intro H F e₀ step w_00 w_10 w_01
  have h2 : uniformLayerCount ![1, 1] 2 = 1 := uniformLayerCount_last ![1, 1]
  have h1 : uniformLayerCount ![1, 1] 1 = 1 := by
    have hs := uniformLayerCount_castSucc ![1, 1] 1
    change uniformLayerCount ![1, 1] 1 =
      (![1, 1] : Fin 2 → ℕ) 1 * uniformLayerCount ![1, 1] 2 at hs
    rw [h2] at hs
    simpa using hs
  have h0 : uniformLayerCount ![1, 1] 0 = 1 := by
    have hs := uniformLayerCount_castSucc ![1, 1] 0
    change uniformLayerCount ![1, 1] 0 =
      (![1, 1] : Fin 2 → ℕ) 0 * uniformLayerCount ![1, 1] 1 at hs
    rw [h1] at hs
    simpa using hs
  have htot : H.totalDevices = 1 := by
    rw [show H = uniformBranchingHierarchy ![1, 1] (by decide) from rfl,
      uniformBranchingHierarchy_totalDevices, h0]
  have hw00 : w_00 = e₀ := by rfl
  have hw10 : w_10 = (7 / 8 : ℝ) • e₀ := by
    simp only [w_10, runLoopSteps_succ, runLoopSteps_zero, step]
    module
  have hw01 : w_01 = (49 / 64 : ℝ) • e₀ := by
    simp only [w_01, runLoopSteps_succ, runLoopSteps_zero, step]
    module
  have he0 : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_single, norm_one, one_pow]
  have hsum_vec : w_01 + (w_00 + w_10) = (169 / 64 : ℝ) • e₀ := by
    rw [hw00, hw10, hw01]
    module
  have hlhs : ‖w_01 + (w_00 + w_10)‖ ^ 2 = 28561 / 4096 := by
    rw [hsum_vec, norm_sq_smul_single0]
    norm_num
  have hrhs : (1 : ℝ) * ‖w_01‖ ^ 2 + (1 : ℝ) * 2 * (‖w_00‖ ^ 2 + ‖w_10‖ ^ 2) = 16865 / 4096 := by
    rw [hw00, hw10, hw01, he0, norm_sq_smul_single0, norm_sq_smul_single0]
    norm_num
  exact ⟨htot, TauCeti.hasLipschitzGrad_half_norm_sq, hw00, hw10, hw01, hlhs, hrhs, by norm_num⟩

/-- Counterexample 3(c): refutation of Appendix A Step `(c)` (`QMLHFL_Revised2.tex:946–952`):
(1) on the `τ₁ = 2` SGD trajectory (`25 / 16 ≠ 33 / 16`), dropping gradient cross-terms in
the variance expansion fails; and (2) for `rademacherCompressor` (`q₁ = 1`) at `e₀`,
`E‖Q₁(e₀)‖^2 = 2 ≠ 1 = ‖e₀‖^2`, refuting the next display's dropping inner compression variance. -/
theorem appendixA_step_c_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun w b ↦ w + if b then e₀ else -e₀
    let w₀ : EuclideanSpace ℝ (Fin 1) := 0
    let μ : ℝ := 1 / 4
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ Optimization.fairCoinMeasure
    let w₁ : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun ξ ↦ runLoopSteps (fun b x ↦ x - μ • g x b) 1 (fun _ ↦ ξ 0) w₀
    (∫ ξ, ‖g w₀ (ξ 0) + g (w₁ ξ) (ξ 1)‖ ^ 2 ∂P = 25 / 16) ∧
      (∫ ξ, ‖w₀ + w₁ ξ‖ ^ 2 ∂P + 2 * 1 = 33 / 16) ∧
      ((25 / 16 : ℝ) ≠ 33 / 16) ∧
      Optimization.IsUnbiasedCompressor
        (Optimization.rademacherCompressor (H := EuclideanSpace ℝ (Fin 1)))
        Optimization.fairCoinMeasure 1 ∧
      (∫ ξ, ‖Optimization.rademacherCompressor ξ e₀‖ ^ 2 ∂Optimization.fairCoinMeasure = 2) ∧
      (‖e₀‖ ^ 2 = 1) ∧
      ((2 : ℝ) ≠ 1) := by
  intro e₀ g w₀ μ P w₁
  obtain ⟨_, _, _, ht_sq, hw₁_sq, _⟩ := sgdTwoStep_moments
  have hrad_comp : Optimization.IsUnbiasedCompressor
      (Optimization.rademacherCompressor (H := EuclideanSpace ℝ (Fin 1)))
      Optimization.fairCoinMeasure 1 :=
    Optimization.isUnbiasedCompressor_rademacherCompressor
  have hrad_sq :
      ∫ ξ, ‖Optimization.rademacherCompressor ξ e₀‖ ^ 2 ∂Optimization.fairCoinMeasure = 2 := by
    rw [Optimization.integral_fairCoinMeasure]
    simp only [Optimization.rademacherCompressor_true, Optimization.rademacherCompressor_false,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero,
      add_zero]
    rw [norm_sq_smul_single0]
    norm_num
  have he0 : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_single, norm_one, one_pow]
  refine ⟨ht_sq, ?_, by norm_num, hrad_comp, hrad_sq, he0, by norm_num⟩
  rw [hw₁_sq]
  norm_num

end AppendixACounterexamples

end Papers.arxiv_2505_08145

end
