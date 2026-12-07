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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08145.Counterexample

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Analytic W-Potential Counterexample to Appendix A Descent Bound

This module constructs an analytic counterexample to the one-round expected descent inequality
in Appendix A of `arXiv:2505.08145v2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We define a globally `1`-smooth, bounded-below `W`-shaped potential `wPotVec r` on `ℝ^1` with
attained global minimum `-r^2` and concave cap `-x^2 / 2` on `[-r, r]`, together with a `1`-layer,
`10`-device IID QMLHFL instance (`N = 1`, `N_tot = 10`, `τ₀ = 2`, `q₀ = 100`, `μ = 1 / 25`,
`r = 1 / 10`, `L = 1`, `σ = 1`) satisfying all standing Assumptions 1–3 and every step-size
condition with strict positive margin (`L μ τ₀ = 2 / 25 ≤ 1 / 2` and positive descent margin).
Starting from the stationary origin `w₀ = 0`, one round of `oneLayerStep` with the unbiased
`100`-compressor `skewedCompressor (10 ^ 6) (10 ^ (-4 : ℤ))` yields strictly larger expected
objective increase than the literal RHS `506 / 31250 = 0.016192` of the one-round descent
bound in Appendix A (`QMLHFL_Revised2.tex:1053–1069`).

## Main declarations

* `Papers.arxiv_2505_08145.wPot`, `wPotGrad`, `wPotVec`, `wPotGradVec`: `1`-smooth `W`-shaped
  potential and its gradient on `ℝ` and `EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2505_08145.hasDerivAt_wPot`, `wPotGrad_lipschitz`, `wPotVec_hasLipschitzGrad`,
  `wPotVec_ge`, `wPotVec_min`: exact differentiability, `1`-Lipschitz gradient, and global lower
  bound (`-r^2`, attained at `2 * r`).
* `Papers.arxiv_2505_08145.wPotHierarchy`, `wPotLocalGrad`, `wPotLocalGrad_unbiased`,
  `wPotLocalGrad_variance`: concrete `10`-device `1`-layer IID QMLHFL system satisfying
  Assumption 3 with `σ = 1`.
* `Papers.arxiv_2505_08145.wPot_minus_bound_counterexample`: machine-checked refutation of the
  literal one-round descent bound in Appendix A.

## Source correspondence

* Section IV (Assumptions 1–3, Theorem 1 step-size conditions) and Appendix A:
  `wPotVec_hasLipschitzGrad`, `wPotVec_ge`, `wPotVec_min`,
  `wPotLocalGrad_unbiased`, `wPotLocalGrad_variance`, `wPot_minus_bound_counterexample`.

## Formalization notes

* Appendix A: even under all standing IID Assumptions 1–3,
  `L μ K ≤ 1 / 2`, and strictly positive Theorem 1 / Appendix A `J ≤ 0` step-size margins, the
  one-round expected descent bound fails on `wPotVec (1 / 10)`
  (`506 / 31250 < E[F(w₁) - F(w₀)]`), proved in `wPot_minus_bound_counterexample`.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Smooth `W`-Potential on `ℝ` and `ℝ^1` -/

section WPotential

/-- One-dimensional `W`-shaped potential of radius `r`: `-x^2 / 2` on `[-r, r]` and
`(|x| - 2 * r)^2 / 2 - r^2` outside `[-r, r]`. -/
noncomputable def wPot (r x : ℝ) : ℝ :=
  if |x| ≤ r then -x ^ 2 / 2 else (|x| - 2 * r) ^ 2 / 2 - r ^ 2

theorem wPot_def (r x : ℝ) :
    wPot r x = if |x| ≤ r then -x ^ 2 / 2 else (|x| - 2 * r) ^ 2 / 2 - r ^ 2 := by
  rfl

/-- Analytic derivative of `wPot r`. -/
noncomputable def wPotGrad (r x : ℝ) : ℝ :=
  if x < -r then x + 2 * r else if x ≤ r then -x else x - 2 * r

theorem wPotGrad_def (r x : ℝ) :
    wPotGrad r x = if x < -r then x + 2 * r else if x ≤ r then -x else x - 2 * r := by
  rfl

/-- Even symmetry of `wPot r`. -/
theorem wPot_neg (r x : ℝ) : wPot r (-x) = wPot r x := by
  simp only [wPot_def, abs_neg, neg_sq]

/-- Odd symmetry of `wPotGrad r` for `0 < r`. -/
theorem wPotGrad_neg {r : ℝ} (hr : 0 < r) (x : ℝ) : wPotGrad r (-x) = -wPotGrad r x := by
  simp only [wPotGrad_def]
  split_ifs <;> linarith

/-- Global lower bound `-r^2 ≤ wPot r x`. -/
theorem wPot_ge (r x : ℝ) : -r ^ 2 ≤ wPot r x := by
  rw [wPot_def]
  split_ifs with h
  · have hsq : x ^ 2 ≤ r ^ 2 := by
      have h1 : |x| ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg x]
      simpa [sq_abs] using h1
    nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg (|x| - 2 * r)]

/-- Global quadratic-minus-linear lower bound on `wPot r` for `0 ≤ r`. -/
theorem wPot_lower_bound {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    x ^ 2 / 2 - 2 * r * |x| ≤ wPot r x := by
  rw [wPot_def]
  split_ifs with h
  · have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  · have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg r]

private theorem hasDerivAt_wPot_at_r {r : ℝ} (hr : 0 < r) :
    HasDerivAt (wPot r) (-r) r := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min r (2 * c), lt_min hr (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy
  have hy_r : |y - r| < r := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_c : |y - r| < 2 * c := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_pos : 0 < y := by linarith [(abs_lt.mp hy_r).1]
  have hy_abs : |y| = y := abs_of_pos hy_pos
  have hwr : wPot r r = -r ^ 2 / 2 := by
    rw [wPot_def, abs_of_pos hr]
    split_ifs <;> linarith
  have hrem : |wPot r y - wPot r r - (y - r) * (-r)| ≤ (y - r) ^ 2 / 2 := by
    rw [wPot_def, hy_abs, hwr]
    split_ifs with hle
    · have heq : -y ^ 2 / 2 - -r ^ 2 / 2 - (y - r) * -r = -((y - r) ^ 2 / 2) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    · have heq : (y - 2 * r) ^ 2 / 2 - r ^ 2 - -r ^ 2 / 2 - (y - r) * -r =
          (y - r) ^ 2 / 2 := by ring
      rw [heq, abs_of_nonneg (by positivity)]
  simp only [Real.norm_eq_abs, smul_eq_mul]
  calc
    |wPot r y - wPot r r - (y - r) * -r| ≤ (y - r) ^ 2 / 2 := hrem
    _ = |y - r| / 2 * |y - r| := by rw [← sq_abs (y - r)]; ring
    _ ≤ c * |y - r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- `wPot r` is everywhere differentiable with derivative `wPotGrad r` for `0 < r`. -/
theorem hasDerivAt_wPot {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (wPot r) (wPotGrad r x) x := by
  rcases lt_trichotomy x (-r) with hlt | rfl | hgt
  · have hgrad : wPotGrad r x = x + 2 * r := by
      rw [wPotGrad_def]; split_ifs <;> linarith
    rw [hgrad]
    have hbase : HasDerivAt (fun y : ℝ ↦ (y + 2 * r) ^ 2 / 2 - r ^ 2) (x + 2 * r) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + 2 * r) 1 x := (hasDerivAt_id x).add_const (2 * r)
      have h2 : HasDerivAt (fun y : ℝ ↦ (y + 2 * r) ^ 2) (2 * (x + 2 * r) ^ 1 * 1) x :=
        h1.pow 2
      have h3 := (h2.div_const 2).sub_const (r ^ 2)
      convert h3 using 1
      ring
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with y hy
    have habs : |y| = -y := abs_of_neg (by linarith)
    rw [wPot_def, habs]
    split_ifs
    · linarith
    · ring
  · have hgrad : wPotGrad r (-r) = r := by
      rw [wPotGrad_def]; split_ifs <;> linarith
    rw [hgrad]
    have hr' : HasDerivAt (wPot r) (-r) (-(-r)) := by
      simpa using hasDerivAt_wPot_at_r hr
    have hcomp : HasDerivAt (wPot r ∘ Neg.neg) ((-r) * (-1)) (-r) :=
      hr'.comp (-r) (hasDerivAt_neg (-r))
    have hfun : wPot r ∘ Neg.neg = wPot r := funext (wPot_neg r)
    rw [hfun] at hcomp
    convert hcomp using 1
    ring
  · rcases lt_trichotomy x r with hlt' | hxr | hgt'
    · have hgrad : wPotGrad r x = -x := by
        rw [wPotGrad_def]; split_ifs <;> linarith
      rw [hgrad]
      have hbase : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
        convert (h1.neg).div_const 2 using 1
        ring
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt'] with y hy
      have hle : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      rw [wPot_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    · rw [hxr]
      have hgrad : wPotGrad r r = -r := by
        rw [wPotGrad_def]; split_ifs <;> linarith
      rw [hgrad]
      exact hasDerivAt_wPot_at_r hr
    · have hgrad : wPotGrad r x = x - 2 * r := by
        rw [wPotGrad_def]; split_ifs <;> linarith
      rw [hgrad]
      have hbase : HasDerivAt (fun y : ℝ ↦ (y - 2 * r) ^ 2 / 2 - r ^ 2) (x - 2 * r) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y - 2 * r) 1 x := (hasDerivAt_id x).sub_const (2 * r)
        have h2 : HasDerivAt (fun y : ℝ ↦ (y - 2 * r) ^ 2) (2 * (x - 2 * r) ^ 1 * 1) x :=
          h1.pow 2
        have h3 := (h2.div_const 2).sub_const (r ^ 2)
        convert h3 using 1
        ring
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt'] with y hy
      have habs : |y| = y := abs_of_pos (by linarith)
      rw [wPot_def, habs, ite_eq_right_iff.mpr fun h ↦ by linarith]

/-- `wPotGrad r` is globally `1`-Lipschitz for `0 < r`. -/
theorem wPotGrad_lipschitz {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |wPotGrad r x - wPotGrad r y| ≤ |x - y| := by
  simp only [wPotGrad_def]
  split_ifs <;> rw [abs_le] <;> cases abs_cases (x - y) <;> constructor <;> linarith

/-- One-dimensional `W`-potential lifted to `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def wPotVec (r : ℝ) (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  wPot r (w 0)

theorem wPotVec_def (r : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    wPotVec r w = wPot r (w 0) := by
  rfl

/-- Gradient vector field of `wPotVec r` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def wPotGradVec (r : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (wPotGrad r (w 0))

theorem wPotGradVec_def (r : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    wPotGradVec r w = EuclideanSpace.single 0 (wPotGrad r (w 0)) := by
  rfl

/-- `wPotVec r` is `1`-smooth with gradient `wPotGradVec r` for `0 < r`. -/
theorem wPotVec_hasLipschitzGrad {r : ℝ} (hr : 0 < r) :
    TauCeti.HasLipschitzGrad 1 (wPotVec r) (wPotGradVec r) := by
  refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hp : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hcomp := (hasDerivAt_wPot hr (w 0)).comp_hasFDerivAt w hp
    refine hcomp.congr_fderiv ?_
    ext v
    rw [wPotGradVec_def]
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, innerSL_apply_apply]
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, mul_comm]
  · rw [wPotGradVec_def, wPotGradVec_def, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs,
      one_mul]
    calc
      |wPotGrad r (x 0) - wPotGrad r (y 0)| ≤ |x 0 - y 0| := wPotGrad_lipschitz hr (x 0) (y 0)
      _ = ‖(x - y) 0‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0

/-- Global lower bound `-r^2 ≤ wPotVec r w` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem wPotVec_ge {r : ℝ} (w : EuclideanSpace ℝ (Fin 1)) : -r ^ 2 ≤ wPotVec r w :=
  wPot_ge r (w 0)

/-- The lower bound `-r^2` of `wPotVec r` is attained at `2 * r • e₀` for `0 < r`. -/
theorem wPotVec_min {r : ℝ} (hr : 0 < r) :
    wPotVec r (EuclideanSpace.single 0 (2 * r)) = -r ^ 2 := by
  rw [wPotVec_def]
  have hcoord :
      (EuclideanSpace.single (0 : Fin 1) (2 * r) : EuclideanSpace ℝ (Fin 1)) 0 = 2 * r := by
    simp
  rw [hcoord, wPot_def, abs_of_pos (by linarith)]
  split_ifs
  · linarith
  · ring

end WPotential

/-! ### 1-Layer 10-Device IID System and Refutation of Appendix A (`QMLHFL_Revised2.tex:1053`) -/

section WPotentialCounterexample

/-- Ten-device `1`-layer hierarchy (`N = 1`, `N_tot = 10`) used for the `W`-potential
counterexample. -/
@[expose] def wPotHierarchy : Hierarchy 1 :=
  uniformBranchingHierarchy ![10] (by decide)

private theorem wPot_layerCounts :
    uniformLayerCount ![10] 1 = 1 ∧ uniformLayerCount ![10] 0 = 10 := by
  have h1 : uniformLayerCount ![10] 1 = 1 := uniformLayerCount_last ![10]
  have h0 : uniformLayerCount ![10] 0 = 10 := by
    have hs := uniformLayerCount_castSucc ![10] 0
    change uniformLayerCount ![10] 0 =
      (![10] : Fin 1 → ℕ) 0 * uniformLayerCount ![10] 1 at hs
    rw [h1] at hs
    simpa using hs
  exact ⟨h1, h0⟩

/-- `wPotHierarchy` has exactly `10` devices. -/
theorem wPotHierarchy_totalDevices : wPotHierarchy.totalDevices = 10 := by
  rw [wPotHierarchy, uniformBranchingHierarchy_totalDevices, wPot_layerCounts.2]

private theorem wPotHierarchy_card_node0 : Fintype.card (wPotHierarchy.Node 0) = 10 := by
  change Fintype.card (Fin (uniformLayerCount ![10] 0)) = 10
  rw [Fintype.card_fin, wPot_layerCounts.2]

/-- IID stochastic local gradient oracle `∇F(w) ± e₀` on `wPotHierarchy`. -/
noncomputable def wPotLocalGrad (r : ℝ) (_i : wPotHierarchy.Node 0)
    (w : EuclideanSpace ℝ (Fin 1)) (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  wPotGradVec r w + if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1

theorem wPotLocalGrad_def (r : ℝ) (i : wPotHierarchy.Node 0)
    (w : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    wPotLocalGrad r i w b =
      wPotGradVec r w + if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1 := by
  rfl

/-- Assumption 3 (unbiasedness toward `∇F`): `E[wPotLocalGrad r i w b] = wPotGradVec r w`. -/
theorem wPotLocalGrad_unbiased (r : ℝ) (i : wPotHierarchy.Node 0)
    (w : EuclideanSpace ℝ (Fin 1)) :
    ∫ b, wPotLocalGrad r i w b ∂Optimization.fairCoinMeasure = wPotGradVec r w := by
  rw [Optimization.integral_fairCoinMeasure]
  simp only [wPotLocalGrad_def, ↓reduceIte, Bool.false_eq_true]
  module

/-- Assumption 3 (bounded variance `σ = 1`): `E‖wPotLocalGrad r i w b - ∇F(w)‖^2 = 1`. -/
theorem wPotLocalGrad_variance (r : ℝ) (i : wPotHierarchy.Node 0)
    (w : EuclideanSpace ℝ (Fin 1)) :
    ∫ b, ‖wPotLocalGrad r i w b - wPotGradVec r w‖ ^ 2 ∂Optimization.fairCoinMeasure = 1 := by
  rw [Optimization.integral_fairCoinMeasure]
  simp only [wPotLocalGrad_def, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_left, norm_neg,
    smul_eq_mul]
  rw [PiLp.norm_single, norm_one]
  norm_num

private def wPotSign (b : Bool) : ℝ :=
  if b then 1 else -1

private noncomputable def wPotDelta (η : Fin 2 → Bool) : ℝ :=
  -(26 / 625 : ℝ) * wPotSign (η 0) - (1 / 25 : ℝ) * wPotSign (η 1)

private def wPotScale (a b : ℝ) (ξ : Bool) : ℝ :=
  if ξ then 1 + a else 1 - b

private noncomputable def wPotStepScalar (a b : ℝ)
    (ξ_g : wPotHierarchy.Node 0 → Fin 2 → Bool) (ξ_q : wPotHierarchy.Node 0 → Bool) : ℝ :=
  (1 / 10 : ℝ) * ∑ i : wPotHierarchy.Node 0, wPotScale a b (ξ_q i) * wPotDelta (ξ_g i)

private theorem wPotDelta_abs_le (η : Fin 2 → Bool) : |wPotDelta η| ≤ 51 / 625 := by
  cases h0 : η 0 <;> cases h1 : η 1 <;>
    simp only [wPotDelta, wPotSign, h0, h1, ↓reduceIte, Bool.false_eq_true] <;> norm_num

private theorem wPot_local_twoStep (i : wPotHierarchy.Node 0) (η : Fin 2 → Bool) :
    runLoopSteps (fun r x ↦ x - (1 / 25 : ℝ) • wPotLocalGrad (1 / 10) i x r) 2 η 0 =
      wPotDelta η • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  have hsing0 : (EuclideanSpace.single 0 (0 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext j; simp
  have hstep1 :
      runLoopSteps (fun r x ↦ x - (1 / 25 : ℝ) • wPotLocalGrad (1 / 10) i x r) 1
          (Fin.init η) 0 =
        (-(1 / 25 : ℝ) * wPotSign (η 0)) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
    simp only [runLoopSteps_succ, runLoopSteps_zero, wPotLocalGrad_def, wPotGradVec_def]
    have hg0 : wPotGrad (1 / 10) ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
      simp only [PiLp.zero_apply, wPotGrad_def]
      norm_num
    rw [hg0, hsing0, zero_add]
    have hinit : Fin.init η (Fin.last 0) = η 0 := rfl
    rw [hinit]
    cases η 0 <;> simp only [wPotSign, ↓reduceIte, Bool.false_eq_true] <;> module
  rw [runLoopSteps_succ, hstep1, wPotLocalGrad_def, wPotGradVec_def]
  have hcoord :
      ((-(1 / 25 : ℝ) * wPotSign (η 0)) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0 =
        -(1 / 25 : ℝ) * wPotSign (η 0) := by
    simp
  have hg1 :
      wPotGrad (1 / 10) (-(1 / 25 : ℝ) * wPotSign (η 0)) = (1 / 25 : ℝ) * wPotSign (η 0) := by
    cases η 0 <;> simp only [wPotSign, wPotGrad_def, ↓reduceIte, Bool.false_eq_true] <;>
      norm_num
  rw [hcoord, hg1]
  have hsing :
      (EuclideanSpace.single 0 ((1 / 25 : ℝ) * wPotSign (η 0)) : EuclideanSpace ℝ (Fin 1)) =
        ((1 / 25 : ℝ) * wPotSign (η 0)) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
    ext j
    fin_cases j
    simp
  rw [hsing]
  have hfin1 : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [hfin1]
  cases h0 : η 0 <;> cases h1 : η 1 <;>
    simp only [wPotDelta, wPotSign, h0, h1, ↓reduceIte, Bool.false_eq_true] <;> module

private theorem wPot_oneLayerStep_eq (a b : ℝ) (ξ_g : wPotHierarchy.Node 0 → Fin 2 → Bool)
    (ξ_q : wPotHierarchy.Node 0 → Bool) :
    oneLayerStep wPotHierarchy 2 (1 / 25) (wPotLocalGrad (1 / 10)) (skewedCompressor a b)
        ξ_g ξ_q 0 =
      wPotStepScalar a b ξ_g ξ_q • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  rw [oneLayerStep_def, wPotHierarchy_totalDevices, zero_add]
  have hterm : ∀ i : wPotHierarchy.Node 0,
      skewedCompressor a b (ξ_q i)
          (runLoopSteps (fun r x ↦ x - (1 / 25 : ℝ) • wPotLocalGrad (1 / 10) i x r) 2
            (ξ_g i) 0 - 0) =
        (wPotScale a b (ξ_q i) * wPotDelta (ξ_g i)) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := fun i ↦ by
    rw [sub_zero, wPot_local_twoStep, skewedCompressor_def]
    cases ξ_q i <;> simp only [wPotScale, ↓reduceIte, Bool.false_eq_true, smul_smul]
  simp_rw [hterm, ← Finset.sum_smul, smul_smul, wPotStepScalar]
  norm_num

private theorem wPot_oneLayerStep_coord0 (a b : ℝ) (ξ_g : wPotHierarchy.Node 0 → Fin 2 → Bool)
    (ξ_q : wPotHierarchy.Node 0 → Bool) :
    (oneLayerStep wPotHierarchy 2 (1 / 25) (wPotLocalGrad (1 / 10)) (skewedCompressor a b)
        ξ_g ξ_q 0) 0 = wPotStepScalar a b ξ_g ξ_q := by
  rw [wPot_oneLayerStep_eq]
  simp

private theorem integral_finset_sum_finite {α ι : Type*} [MeasurableSpace α] [Finite α]
    [DiscreteMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → α → ℝ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  simp only [Finset.sum_insert hat]
  rw [integral_add .of_finite .of_finite, ih]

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

private theorem integral_wPotDelta_eq_zero :
    ∫ η : Fin 2 → Bool, wPotDelta η
        ∂(Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) = 0 := by
  have h := integral_piFinTwo_fairCoin
    (fun b₀ b₁ ↦ -(26 / 625 : ℝ) * wPotSign b₀ - (1 / 25 : ℝ) * wPotSign b₁)
  calc
    ∫ η : Fin 2 → Bool, wPotDelta η
        ∂(Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure)
      = (-(26 / 625 : ℝ) * wPotSign true - (1 / 25 : ℝ) * wPotSign true +
          (-(26 / 625 : ℝ) * wPotSign true - (1 / 25 : ℝ) * wPotSign false) +
          (-(26 / 625 : ℝ) * wPotSign false - (1 / 25 : ℝ) * wPotSign true) +
          (-(26 / 625 : ℝ) * wPotSign false - (1 / 25 : ℝ) * wPotSign false)) / 4 := h
    _ = 0 := by simp only [wPotSign, ↓reduceIte, Bool.false_eq_true]; norm_num

private theorem integral_wPotDelta_sq :
    ∫ η : Fin 2 → Bool, (wPotDelta η) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) = 1301 / 390625 := by
  have h := integral_piFinTwo_fairCoin
    (fun b₀ b₁ ↦ (-(26 / 625 : ℝ) * wPotSign b₀ - (1 / 25 : ℝ) * wPotSign b₁) ^ 2)
  calc
    ∫ η : Fin 2 → Bool, (wPotDelta η) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure)
      = ((-(26 / 625 : ℝ) * wPotSign true - (1 / 25 : ℝ) * wPotSign true) ^ 2 +
          (-(26 / 625 : ℝ) * wPotSign true - (1 / 25 : ℝ) * wPotSign false) ^ 2 +
          (-(26 / 625 : ℝ) * wPotSign false - (1 / 25 : ℝ) * wPotSign true) ^ 2 +
          (-(26 / 625 : ℝ) * wPotSign false - (1 / 25 : ℝ) * wPotSign false) ^ 2) / 4 := h
    _ = 1301 / 390625 := by simp only [wPotSign, ↓reduceIte, Bool.false_eq_true]; norm_num

private theorem integral_pi_mul_of_ne {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j)
    (f g : α → ℝ) :
    ∫ x : ι → α, f (x i) * g (x j) ∂(Measure.pi fun _ : ι ↦ μ) =
      (∫ y, f y ∂μ) * (∫ y, g y ∂μ) := by
  classical
  let h : ι → α → ℝ := fun k y ↦ if k = i then f y else if k = j then g y else 1
  have hprod : ∀ x : ι → α, f (x i) * g (x j) = ∏ k : ι, h k (x k) := fun x ↦ by
    have hsplit : ∏ k : ι, h k (x k) = h i (x i) * ∏ k ∈ Finset.univ.erase i, h k (x k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ h k (x k)) (Finset.mem_univ i)).symm
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit2 : ∏ k ∈ Finset.univ.erase i, h k (x k) =
        h j (x j) * ∏ k ∈ (Finset.univ.erase i).erase j, h k (x k) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ h k (x k)) hj_mem).symm
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, h k (x k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [h, hki, hkj]
    rw [hsplit, hsplit2, hrest, mul_one]
    simp [h, hij.symm]
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  have hsplit : ∏ k : ι, ∫ y, h k y ∂μ =
      (∫ y, h i y ∂μ) * ∏ k ∈ Finset.univ.erase i, ∫ y, h k y ∂μ :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ y, h k y ∂μ) (Finset.mem_univ i)).symm
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit2 : ∏ k ∈ Finset.univ.erase i, ∫ y, h k y ∂μ =
      (∫ y, h j y ∂μ) * ∏ k ∈ (Finset.univ.erase i).erase j, ∫ y, h k y ∂μ :=
    (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ ∫ y, h k y ∂μ) hj_mem).symm
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ y, h k y ∂μ = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [h, hki, hkj]
  rw [hsplit, hsplit2, hrest, mul_one]
  simp [h, hij.symm]

private theorem integral_wPotStepScalar_sq_given_q (a b : ℝ)
    (ξ_q : wPotHierarchy.Node 0 → Bool) :
    ∫ ξ_g : wPotHierarchy.Node 0 → Fin 2 → Bool, (wPotStepScalar a b ξ_g ξ_q) ^ 2
        ∂(Measure.pi fun _ : wPotHierarchy.Node 0 ↦
            Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) =
      (1301 / 39062500 : ℝ) * ∑ i : wPotHierarchy.Node 0, (wPotScale a b (ξ_q i)) ^ 2 := by
  let P_dev : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Optimization.fairCoinMeasure
  let P_g : Measure (wPotHierarchy.Node 0 → Fin 2 → Bool) := Measure.pi fun _ ↦ P_dev
  have hexpand : ∀ ξ_g : wPotHierarchy.Node 0 → Fin 2 → Bool,
      (wPotStepScalar a b ξ_g ξ_q) ^ 2 =
        (1 / 100 : ℝ) * ∑ i : wPotHierarchy.Node 0, ∑ j : wPotHierarchy.Node 0,
          (wPotScale a b (ξ_q i) * wPotScale a b (ξ_q j)) *
            (wPotDelta (ξ_g i) * wPotDelta (ξ_g j)) := fun ξ_g ↦ by
    rw [wPotStepScalar, mul_pow, sq (∑ i, _), Finset.sum_mul_sum]
    have hmul : ∀ i j : wPotHierarchy.Node 0,
        (wPotScale a b (ξ_q i) * wPotDelta (ξ_g i)) *
            (wPotScale a b (ξ_q j) * wPotDelta (ξ_g j)) =
          (wPotScale a b (ξ_q i) * wPotScale a b (ξ_q j)) *
            (wPotDelta (ξ_g i) * wPotDelta (ξ_g j)) := fun _ _ ↦ by ring
    simp_rw [hmul]
    norm_num
  change ∫ ξ_g, (wPotStepScalar a b ξ_g ξ_q) ^ 2 ∂P_g = _
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finset_sum_finite]
  have hinner : ∀ i : wPotHierarchy.Node 0,
      ∫ ξ_g, ∑ j : wPotHierarchy.Node 0,
          (wPotScale a b (ξ_q i) * wPotScale a b (ξ_q j)) *
            (wPotDelta (ξ_g i) * wPotDelta (ξ_g j)) ∂P_g =
        (wPotScale a b (ξ_q i)) ^ 2 * (1301 / 390625 : ℝ) := fun i ↦ by
    rw [integral_finset_sum_finite]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]
      have hdiag :
          ∫ ξ_g, wPotDelta (ξ_g i) * wPotDelta (ξ_g i) ∂P_g = 1301 / 390625 := by
        simp_rw [← sq]
        rw [integral_comp_eval (X := fun _ : wPotHierarchy.Node 0 ↦ Fin 2 → Bool)
          (f := fun η ↦ (wPotDelta η) ^ 2) StronglyMeasurable.of_discrete.aestronglyMeasurable]
        exact integral_wPotDelta_sq
      rw [hdiag, sq]
    · intro j _ hji
      rw [integral_const_mul, integral_pi_mul_of_ne P_dev hji.symm wPotDelta wPotDelta,
        integral_wPotDelta_eq_zero, mul_zero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, ← Finset.sum_mul]
  ring

private theorem integral_wPotScale_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ ξ : Bool, (wPotScale a b ξ) ^ 2 ∂skewedCoinMeasure (b / (a + b)) = 1 + a * b := by
  have hp₀ : 0 ≤ b / (a + b) := div_nonneg hb.le (add_pos ha hb).le
  have hp₁ : b / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) (add_pos ha hb).le
  rw [integral_skewedCoinMeasure hp₀ hp₁]
  simp only [wPotScale, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [hab]
  ring

private theorem wPotStepScalar_allFalse_abs_le {a b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (ξ_g : wPotHierarchy.Node 0 → Fin 2 → Bool) :
    |wPotStepScalar a b ξ_g (fun _ ↦ false)| ≤ 1 / 10 := by
  rw [wPotStepScalar, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hsum :
      |∑ i : wPotHierarchy.Node 0, wPotScale a b false * wPotDelta (ξ_g i)| ≤
        ∑ i : wPotHierarchy.Node 0, (51 / 625 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hsc : wPotScale a b false = 1 - b := rfl
    rw [hsc, abs_mul, abs_of_nonneg (by linarith)]
    calc
      (1 - b) * |wPotDelta (ξ_g i)| ≤ 1 * (51 / 625 : ℝ) :=
        mul_le_mul (by linarith) (wPotDelta_abs_le (ξ_g i)) (abs_nonneg _) zero_le_one
      _ = 51 / 625 := one_mul _
  have hcard : ∑ _i : wPotHierarchy.Node 0, (51 / 625 : ℝ) = 10 * (51 / 625 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, wPotHierarchy_card_node0, nsmul_eq_mul]
    norm_num
  linarith

private theorem wPotStepScalar_tail_le {a b : ℝ} (ha : 0 < a) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (ξ_g : wPotHierarchy.Node 0 → Fin 2 → Bool) (ξ_q : wPotHierarchy.Node 0 → Bool) :
    (if ξ_q ≠ (fun _ ↦ false) then (1 / 5 : ℝ) * |wPotStepScalar a b ξ_g ξ_q| else 0) ≤
      (1 / 5 : ℝ) * ((10 + a + b) / 100) *
        ∑ i : wPotHierarchy.Node 0, (if ξ_q i then (1 : ℝ) else 0) := by
  let K : ℝ := ∑ i : wPotHierarchy.Node 0, if ξ_q i then (1 : ℝ) else 0
  have hK_nonneg : 0 ≤ K :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  split_ifs with hne
  · have hex : ∃ i₀ : wPotHierarchy.Node 0, ξ_q i₀ = true := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      cases hi : ξ_q i
      · rfl
      · exact absurd hi (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hK_ge_one : 1 ≤ K := by
      have hle : (if ξ_q i₀ then (1 : ℝ) else 0) ≤ K :=
        Finset.single_le_sum (f := fun i ↦ if ξ_q i then (1 : ℝ) else 0)
          (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
      simpa [hi₀] using hle
    have hsum_abs :
        |∑ i : wPotHierarchy.Node 0, wPotScale a b (ξ_q i) * wPotDelta (ξ_g i)| ≤
          (1 / 10 : ℝ) * (10 + (a + b) * K) := by
      have h1 :
          |∑ i : wPotHierarchy.Node 0, wPotScale a b (ξ_q i) * wPotDelta (ξ_g i)| ≤
            ∑ i : wPotHierarchy.Node 0,
              (1 / 10 : ℝ) * (1 + (a + b) * (if ξ_q i then (1 : ℝ) else 0)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        have hdel : |wPotDelta (ξ_g i)| ≤ 1 / 10 :=
          (wPotDelta_abs_le (ξ_g i)).trans (by norm_num)
        have hsc : |wPotScale a b (ξ_q i)| ≤ 1 + (a + b) * (if ξ_q i then (1 : ℝ) else 0) := by
          cases ξ_q i <;>
            simp only [wPotScale, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hmul := mul_le_mul hsc hdel (abs_nonneg _)
          (by split_ifs <;> linarith)
        linarith
      have h2 :
          ∑ i : wPotHierarchy.Node 0,
              (1 / 10 : ℝ) * (1 + (a + b) * (if ξ_q i then (1 : ℝ) else 0)) =
            (1 / 10 : ℝ) * (10 + (a + b) * K) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          wPotHierarchy_card_node0, nsmul_eq_mul, ← Finset.mul_sum]
        simp [K]
      linarith
    have hstep : |wPotStepScalar a b ξ_g ξ_q| ≤ ((10 + a + b) / 100) * K := by
      rw [wPotStepScalar, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      nlinarith
    nlinarith
  · positivity

/-- Counterexample 4: analytic `W`-potential refutation of the one-round expected descent bound
in Appendix A: on the `1`-layer `10`-device IID QMLHFL instance
(`L = 1`, `σ = 1`, `τ₀ = 2`, `q₀ = 100`, `μ = 1 / 25`, `r = 1 / 10`) starting at `w₀ = 0`, all
standing Assumptions 1–3 and step-size conditions (`L μ τ₀ ≤ 1 / 2` and positive `J ≤ 0` margins)
hold, yet `506 / 31250 < E[F(w₁) - F(w₀)]`. -/
theorem wPot_minus_bound_counterexample :
    let r : ℝ := 1 / 10
    let μ : ℝ := 1 / 25
    let a : ℝ := 10 ^ 6
    let b : ℝ := 10 ^ (-4 : ℤ)
    let p : ℝ := b / (a + b)
    let P_g : Measure (wPotHierarchy.Node 0 → Fin 2 → Bool) :=
      Measure.pi fun _ ↦ Measure.pi fun _ ↦ Optimization.fairCoinMeasure
    let P_q : Measure (wPotHierarchy.Node 0 → Bool) :=
      Measure.pi fun _ ↦ skewedCoinMeasure p
    let w₁ : (wPotHierarchy.Node 0 → Fin 2 → Bool) → (wPotHierarchy.Node 0 → Bool) →
        EuclideanSpace ℝ (Fin 1) :=
      fun ξ_g ξ_q ↦
        oneLayerStep wPotHierarchy 2 μ (wPotLocalGrad r) (skewedCompressor a b) ξ_g ξ_q 0
    wPotHierarchy.totalDevices = 10 ∧
      TauCeti.HasLipschitzGrad 1 (wPotVec r) (wPotGradVec r) ∧
      (∀ w, -r ^ 2 ≤ wPotVec r w) ∧
      wPotVec r (EuclideanSpace.single 0 (2 * r)) = -r ^ 2 ∧
      (∀ i w, ∫ b', wPotLocalGrad r i w b' ∂Optimization.fairCoinMeasure = wPotGradVec r w) ∧
      (∀ i w,
        ∫ b', ‖wPotLocalGrad r i w b' - wPotGradVec r w‖ ^ 2 ∂Optimization.fairCoinMeasure = 1) ∧
      Optimization.IsUnbiasedCompressor
        (skewedCompressor (H := EuclideanSpace ℝ (Fin 1)) a b) (skewedCoinMeasure p) 100 ∧
      ((1 : ℝ) * μ * 2 ≤ 1 / 2) ∧
      (0 ≤ (1 : ℝ) - 1 ^ 2 * μ ^ 2 * (2 * (2 - 1) / 2) - 1 * μ * (2 + 100 / 10)) ∧
      (0 ≤ (1 : ℝ) - 1 ^ 2 * μ ^ 2 * (2 * (2 - 1) / 2) - 1 * μ * (2 + 100 * 2 / 10)) ∧
      (-(μ / 2) * 2 * ‖wPotGradVec r 0‖ ^ 2 +
          (1 ^ 2 * μ ^ 3 / 2) * 1 ^ 2 * (2 * (2 - 1) / 2) +
          (1 / 2) * μ ^ 2 * (1 + 100) * 2 * 1 ^ 2 / 10 = 506 / 31250) ∧
      (506 / 31250 : ℝ) <
        ∫ ξ : (wPotHierarchy.Node 0 → Fin 2 → Bool) × (wPotHierarchy.Node 0 → Bool),
          (wPotVec r (w₁ ξ.1 ξ.2) - wPotVec r 0) ∂(P_g.prod P_q) := by
  intro r μ a b p P_g P_q w₁
  have hr : 0 < r := by norm_num [r]
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have hb₁ : b ≤ 1 := by norm_num [b]
  have hp₀ : 0 ≤ p := div_nonneg hb.le (add_pos ha hb).le
  have hp₁ : p ≤ 1 := div_le_one_of_le₀ (by linarith) (add_pos ha hb).le
  have : IsProbabilityMeasure (skewedCoinMeasure p) :=
    isProbabilityMeasure_skewedCoinMeasure hp₀ hp₁
  have hcomp : Optimization.IsUnbiasedCompressor
      (skewedCompressor (H := EuclideanSpace ℝ (Fin 1)) a b) (skewedCoinMeasure p) 100 := by
    have hq : a * b = 100 := by norm_num [a, b]
    rw [← hq]
    exact isUnbiasedCompressor_skewedCompressor ha hb
  have hg0 : wPotGradVec r 0 = 0 := by
    rw [wPotGradVec_def]
    have h0 : wPotGrad r ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
      simp only [PiLp.zero_apply, wPotGrad_def, r]
      norm_num
    rw [h0]
    ext j; simp
  have hf0 : wPotVec r 0 = 0 := by
    rw [wPotVec_def]
    simp only [PiLp.zero_apply, wPot_def, r]
    norm_num
  have hrhs_eq :
      -(μ / 2) * 2 * ‖wPotGradVec r 0‖ ^ 2 +
          (1 ^ 2 * μ ^ 3 / 2) * 1 ^ 2 * (2 * (2 - 1) / 2) +
          (1 / 2) * μ ^ 2 * (1 + 100) * 2 * 1 ^ 2 / 10 = 506 / 31250 := by
    rw [hg0, norm_zero]
    norm_num [μ]
  -- Pointwise lower bound decomposing the objective into quadratic, all-false cap, and tail terms
  let T₁ : (wPotHierarchy.Node 0 → Fin 2 → Bool) × (wPotHierarchy.Node 0 → Bool) → ℝ :=
    fun ξ ↦ (wPotStepScalar a b ξ.1 ξ.2) ^ 2 / 2
  let T₂ : (wPotHierarchy.Node 0 → Fin 2 → Bool) × (wPotHierarchy.Node 0 → Bool) → ℝ :=
    fun ξ ↦ if ξ.2 = (fun _ ↦ false) then (wPotStepScalar a b ξ.1 ξ.2) ^ 2 else 0
  let T₃ : (wPotHierarchy.Node 0 → Fin 2 → Bool) × (wPotHierarchy.Node 0 → Bool) → ℝ :=
    fun ξ ↦ if ξ.2 ≠ (fun _ ↦ false) then (1 / 5 : ℝ) * |wPotStepScalar a b ξ.1 ξ.2| else 0
  have hpointwise : ∀ ξ : (wPotHierarchy.Node 0 → Fin 2 → Bool) × (wPotHierarchy.Node 0 → Bool),
      T₁ ξ - T₂ ξ - T₃ ξ ≤ wPotVec r (w₁ ξ.1 ξ.2) - wPotVec r 0 := by
    intro ⟨ξ_g, ξ_q⟩
    rw [hf0, sub_zero, wPotVec_def, wPot_oneLayerStep_coord0]
    by_cases hq : ξ_q = (fun _ ↦ false)
    · have habs : |wPotStepScalar a b ξ_g (fun _ ↦ false)| ≤ r :=
        wPotStepScalar_allFalse_abs_le hb.le hb₁ ξ_g
      simp only [T₁, T₂, T₃, hq, ↓reduceIte, ne_eq, not_true_eq_false, sub_zero]
      rw [wPot_def, ite_eq_left_iff.mpr fun h ↦ absurd habs h]
      linarith
    · simp only [T₁, T₂, T₃, hq, ↓reduceIte, ne_eq, not_false_eq_true, sub_zero]
      have hlb := wPot_lower_bound hr.le (wPotStepScalar a b ξ_g ξ_q)
      have h2r : 2 * r = 1 / 5 := by norm_num [r]
      rw [h2r] at hlb
      exact hlb
  -- Term 1: exact second moment E[S^2 / 2] = 131401 / 7812500
  have hT₁ : ∫ ξ, T₁ ξ ∂(P_g.prod P_q) = 131401 / 7812500 := by
    rw [integral_prod_symm _ .of_finite]
    have hinner : ∀ ξ_q : wPotHierarchy.Node 0 → Bool,
        ∫ ξ_g, T₁ (ξ_g, ξ_q) ∂P_g =
          (1301 / 78125000 : ℝ) * ∑ i : wPotHierarchy.Node 0, (wPotScale a b (ξ_q i)) ^ 2 := by
      intro ξ_q
      simp only [T₁]
      rw [integral_div, integral_wPotStepScalar_sq_given_q a b ξ_q]
      ring
    simp_rw [hinner]
    rw [integral_const_mul, integral_finset_sum_finite]
    have hcoord : ∀ i : wPotHierarchy.Node 0,
        ∫ ξ_q, (wPotScale a b (ξ_q i)) ^ 2 ∂P_q = 1 + a * b := fun i ↦ by
      rw [integral_comp_eval (X := fun _ : wPotHierarchy.Node 0 ↦ Bool)
        (f := fun q ↦ (wPotScale a b q) ^ 2) StronglyMeasurable.of_discrete.aestronglyMeasurable]
      exact integral_wPotScale_sq ha hb
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, wPotHierarchy_card_node0, nsmul_eq_mul]
    norm_num [a, b]
  -- Term 2: all-false cap contribution ≤ 1301 / 3906250
  have hT₂ : ∫ ξ, T₂ ξ ∂(P_g.prod P_q) ≤ 1301 / 3906250 := by
    rw [integral_prod_symm _ .of_finite]
    have hinner_le : ∀ ξ_q : wPotHierarchy.Node 0 → Bool,
        ∫ ξ_g, T₂ (ξ_g, ξ_q) ∂P_g ≤ 1301 / 3906250 := by
      intro ξ_q
      by_cases hq : ξ_q = (fun _ ↦ false)
      · simp only [T₂, hq, ↓reduceIte]
        rw [integral_wPotStepScalar_sq_given_q a b (fun _ ↦ false)]
        have hsum :
            ∑ _i : wPotHierarchy.Node 0, (wPotScale a b false) ^ 2 = 10 * (1 - b) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, wPotHierarchy_card_node0, nsmul_eq_mul]
          simp [wPotScale]
        rw [hsum]
        norm_num [b]
      · simp only [T₂, hq, ↓reduceIte, integral_zero]
        norm_num
    calc
      ∫ ξ_q, ∫ ξ_g, T₂ (ξ_g, ξ_q) ∂P_g ∂P_q ≤ ∫ _ξ_q, (1301 / 3906250 : ℝ) ∂P_q :=
        integral_mono .of_finite .of_finite hinner_le
      _ = 1301 / 3906250 := by simp
  -- Term 3: tail linear penalty < 3 / 10^6
  have hT₃ : ∫ ξ, T₃ ξ ∂(P_g.prod P_q) < 3 / 10 ^ 6 := by
    let U : (wPotHierarchy.Node 0 → Fin 2 → Bool) × (wPotHierarchy.Node 0 → Bool) → ℝ :=
      fun ξ ↦ (1 / 5 : ℝ) * ((10 + a + b) / 100) *
        ∑ i : wPotHierarchy.Node 0, (if ξ.2 i then (1 : ℝ) else 0)
    have hle : ∫ ξ, T₃ ξ ∂(P_g.prod P_q) ≤ ∫ ξ, U ξ ∂(P_g.prod P_q) :=
      integral_mono .of_finite .of_finite fun ⟨ξ_g, ξ_q⟩ ↦
        wPotStepScalar_tail_le ha hb.le hb₁ ξ_g ξ_q
    have hU : ∫ ξ, U ξ ∂(P_g.prod P_q) =
        (1 / 5 : ℝ) * ((10 + a + b) / 100) * (10 * p) := by
      rw [integral_prod_symm _ .of_finite]
      have hconst : ∀ ξ_q : wPotHierarchy.Node 0 → Bool,
          ∫ ξ_g, U (ξ_g, ξ_q) ∂P_g =
            (1 / 5 : ℝ) * ((10 + a + b) / 100) *
              ∑ i : wPotHierarchy.Node 0, (if ξ_q i then (1 : ℝ) else 0) := fun ξ_q ↦ by
        simp [U]
      simp_rw [hconst]
      rw [integral_const_mul, integral_finset_sum_finite]
      have hcoord : ∀ i : wPotHierarchy.Node 0,
          ∫ ξ_q, (if ξ_q i then (1 : ℝ) else 0) ∂P_q = p := fun i ↦ by
        rw [integral_comp_eval (X := fun _ : wPotHierarchy.Node 0 ↦ Bool)
          (f := fun q ↦ if q then (1 : ℝ) else 0)
          StronglyMeasurable.of_discrete.aestronglyMeasurable,
          integral_skewedCoinMeasure hp₀ hp₁]
        simp
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, wPotHierarchy_card_node0, nsmul_eq_mul]
      norm_num
    have hnum : (1 / 5 : ℝ) * ((10 + a + b) / 100) * (10 * p) < 3 / 10 ^ 6 := by
      norm_num [p, a, b]
    linarith
  have hmain_int :
      (506 / 31250 : ℝ) <
        ∫ ξ : (wPotHierarchy.Node 0 → Fin 2 → Bool) × (wPotHierarchy.Node 0 → Bool),
          (wPotVec r (w₁ ξ.1 ξ.2) - wPotVec r 0) ∂(P_g.prod P_q) := by
    have hsub :
        ∫ ξ, (T₁ ξ - T₂ ξ - T₃ ξ) ∂(P_g.prod P_q) ≤
          ∫ ξ, (wPotVec r (w₁ ξ.1 ξ.2) - wPotVec r 0) ∂(P_g.prod P_q) :=
      integral_mono .of_finite .of_finite hpointwise
    have hlin :
        ∫ ξ, (T₁ ξ - T₂ ξ - T₃ ξ) ∂(P_g.prod P_q) =
          (∫ ξ, T₁ ξ ∂(P_g.prod P_q)) - (∫ ξ, T₂ ξ ∂(P_g.prod P_q)) -
            (∫ ξ, T₃ ξ ∂(P_g.prod P_q)) := by
      rw [integral_sub (f := fun ξ ↦ T₁ ξ - T₂ ξ) (g := T₃) .of_finite .of_finite,
        integral_sub (f := T₁) (g := T₂) .of_finite .of_finite]
    linarith
  refine ⟨wPotHierarchy_totalDevices, wPotVec_hasLipschitzGrad hr, wPotVec_ge, wPotVec_min hr,
    wPotLocalGrad_unbiased r, wPotLocalGrad_variance r, hcomp, by norm_num [μ], by norm_num [μ],
    by norm_num [μ], hrhs_eq, hmain_int⟩

end WPotentialCounterexample

end Papers.arxiv_2505_08145

end
