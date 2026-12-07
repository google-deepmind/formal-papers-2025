module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2503_14450.CircleDiffeomorphisms
public import Papers.arxiv_2503_14450.VectorFieldFlows

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Control-Affine Circle Flows and Liouville Jacobian Formula

This module formalizes under standard Lean axioms the $L^2([0, 1], \mathbb{R}^3)$ control-affine
Carathéodory ordinary differential equation on $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, global
smooth terminal circle diffeomorphisms $\Phi_u^1 \in \mathrm{Diff}^0(\mathbb{T})$, and Liouville's
Jacobian formula for $L^2$ controls in Eugenio Pozzoli and Alessandro Scagliotti, *Approximation of
diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».ControlMeasure`,
  `Papers.«arxiv-2503.14450».ControlSpace`,
  `Papers.«arxiv-2503.14450».ctrlAffineField`,
  `Papers.«arxiv-2503.14450».ctrlLipWeight`,
  `Papers.«arxiv-2503.14450».isCaratheodoryLipschitzOn_ctrlAffineField`: the Hilbert control space
  $L^2([0, 1], \mathbb{R}^3)$, the control-affine generator $G(x, w) = \sum_{i=0}^2 w_i g_i(x)$,
  its $L^1([0, 1])$ Lipschitz weight, and Carathéodory-Lipschitz well-posedness.
* `Papers.«arxiv-2503.14450».ctrlFlowLift`,
  `Papers.«arxiv-2503.14450».contDiff_ctrlFlowLift_space`,
  `Papers.«arxiv-2503.14450».deriv_ctrlFlowLift_eq_exp_integral`,
  `Papers.«arxiv-2503.14450».ctrlFlowDiffZero`: the global lifted Carathéodory flow
  $\tilde{\Phi}_u^t(x)$, spatial $C^\infty$-smoothness, Liouville's Jacobian formula, and the
  induced terminal diffeomorphism $\Phi_u^1 \in \mathrm{Diff}^0(\mathbb{T})$.

## Source correspondence

* `main.tex`, Section 2 (lines 284–294) and Section 3
  (Eq. (3.1), lines 300–308).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2503_14450

/-! ### 1. Control Space $L^2([0, 1], \mathbb{R}^3)$ and Control-Affine Carathéodory Vector Field -/

private lemma integrableOn_finset_sum_univ {ι : Type*} [Fintype ι] {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i : ι, IntegrableOn (f i) s volume) :
    IntegrableOn (fun t ↦ ∑ i : ι, f i t) s volume := by
  classical
  exact Finset.induction_on Finset.univ (by simp) fun i T hi ih ↦ by
    simp_rw [Finset.sum_insert hi]; exact (hf i).add ih

/-- Restricted Lebesgue measure on the unit control horizon $[0, 1] \subset \mathbb{R}$. -/
abbrev ControlMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- `ControlMeasure` is a finite measure on $\mathbb{R}$. -/
scoped instance instIsFiniteMeasureControlMeasure : IsFiniteMeasure ControlMeasure :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

/-- The real Hilbert space $L^2([0, 1], \mathbb{R}^3)$ of square-integrable 3-channel controls. -/
abbrev ControlSpace : Type := Lp (EuclideanSpace ℝ (Fin 3)) 2 ControlMeasure

/-- Explicit $L^2$ norm-squared formula on `ControlSpace` over `Icc 0 1`. -/
theorem norm_sq_controlSpace (u : ControlSpace) :
    ‖u‖ ^ 2 = ∫ t in Icc (0 : ℝ) 1, ∑ i : Fin 3, u t i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]

/-- Explicit $L^2$ norm-squared formula on `ControlSpace` as an interval integral on `0..1`. -/
theorem norm_sq_controlSpace_eq_intervalIntegral (u : ControlSpace) :
    ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, u t i ^ 2 := by
  rw [norm_sq_controlSpace, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma abs_coord_le_norm_euclidean3 (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |w i| ≤ ‖w‖ := by
  have hsq : w i ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg w)] using Real.sqrt_le_sqrt hsq

private lemma sum_abs_coord_le_three_mul_norm (w : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, |w i| ≤ 3 * ‖w‖ :=
  (Finset.sum_le_sum fun i _ ↦ abs_coord_le_norm_euclidean3 w i).trans_eq (by simp)

private lemma integrableOn_coord_of_integrableOn {w : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hw : IntegrableOn w (Icc (0 : ℝ) 1) volume) (i : Fin 3) :
    IntegrableOn (fun t ↦ w t i) (Icc (0 : ℝ) 1) volume := by
  simpa only [IntegrableOn, EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
    Integrable.const_inner (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)) hw

/-- Every coordinate channel `t ↦ u t i` of `u : ControlSpace` is integrable on `[0, 1]`. -/
theorem integrableOn_controlSpace_coord (u : ControlSpace) (i : Fin 3) :
    IntegrableOn (fun t ↦ u t i) (Icc (0 : ℝ) 1) volume :=
  integrableOn_coord_of_integrableOn ((Lp.memLp u).integrable one_le_two) i

private lemma integral_norm_mul_le_of_memLp (u : ControlSpace) {ψ : ℝ → ℝ}
    (hψ : MemLp ψ 2 ControlMeasure) :
    ∫ t in Icc (0 : ℝ) 1, ‖u t‖ * ψ t ≤ ‖u‖ * ‖hψ.toLp ψ‖ := by
  have hnu : MemLp (fun t ↦ ‖u t‖) 2 ControlMeasure := (Lp.memLp u).norm
  let nu : Lp ℝ 2 ControlMeasure := hnu.toLp (fun t ↦ ‖u t‖)
  let ψLp : Lp ℝ 2 ControlMeasure := hψ.toLp ψ
  have hnu_norm : ‖nu‖ = ‖u‖ := by
    have hsq : ‖nu‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, norm_sq_controlSpace]
      refine integral_congr_ae ?_
      filter_upwards [hnu.coeFn_toLp] with t ht
      rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heq : ∫ t in Icc (0 : ℝ) 1, ‖u t‖ * ψ t = ⟪nu, ψLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hnu.coeFn_toLp, hψ.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq, ← hnu_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm nu ψLp)

private lemma integral_norm_controlSpace_le (u : ControlSpace) :
    ∫ t in Icc (0 : ℝ) 1, ‖u t‖ ≤ ‖u‖ := by
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 ControlMeasure := memLp_const (1 : ℝ)
  have hnorm1 : ‖h1.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ≤ 1 := by
    have hsq : ‖h1.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ t in Icc (0 : ℝ) 1,
          ⟪(h1.toLp (fun _ : ℝ ↦ (1 : ℝ))) t, (h1.toLp (fun _ : ℝ ↦ (1 : ℝ))) t⟫_ℝ =
          ∫ _t in Icc (0 : ℝ) 1, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [h1.coeFn_toLp] with t ht
        rw [ht]; simp
      rw [hcongr]; simp [Real.volume_real_Icc]
    nlinarith [norm_nonneg (h1.toLp (fun _ : ℝ ↦ (1 : ℝ)))]
  calc ∫ t in Icc (0 : ℝ) 1, ‖u t‖
    _ = ∫ t in Icc (0 : ℝ) 1, ‖u t‖ * 1 := by simp
    _ ≤ ‖u‖ * ‖h1.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ := integral_norm_mul_le_of_memLp u h1
    _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg u)
    _ = ‖u‖ := mul_one _

private lemma intervalIntegral_norm_controlSpace_le_sqrt (u : ControlSpace) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (hle : t₁ ≤ t₂) :
    ∫ t in t₁..t₂, ‖u t‖ ≤ ‖u‖ * Real.sqrt (t₂ - t₁) := by
  have hsub : Ioc t₁ t₂ ⊆ Icc (0 : ℝ) 1 := fun s hs ↦ ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩
  let χ : ℝ → ℝ := (Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ))
  have hχ : MemLp χ 2 ControlMeasure :=
    MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc) 1
      (Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Ioc t₁ t₂ <;> simp [χ, hs])
  have hχ_norm : ‖hχ.toLp χ‖ = Real.sqrt (t₂ - t₁) := by
    have hsq : ‖hχ.toLp χ‖ ^ 2 = t₂ - t₁ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ s in Icc (0 : ℝ) 1, ⟪(hχ.toLp χ) s, (hχ.toLp χ) s⟫_ℝ =
          ∫ s in Icc (0 : ℝ) 1, χ s := by
        refine integral_congr_ae ?_
        filter_upwards [hχ.coeFn_toLp] with s hs
        rw [hs]; by_cases hmem : s ∈ Ioc t₁ t₂ <;> simp [χ, hmem]
      rw [hcongr, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
      simp [Real.volume_real_Ioc_of_le hle]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hint_eq : ∫ t in t₁..t₂, ‖u t‖ = ∫ t in Icc (0 : ℝ) 1, ‖u t‖ * χ t := by
    rw [intervalIntegral.integral_of_le hle,
      show (fun t ↦ ‖u t‖ * χ t) = (Ioc t₁ t₂).indicator (fun t ↦ ‖u t‖) by
        ext t; by_cases ht : t ∈ Ioc t₁ t₂ <;> simp [χ, ht],
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  rw [hint_eq, ← hχ_norm]
  exact integral_norm_mul_le_of_memLp u hχ

private lemma integrableOn_coord_mul_bounded (v : ControlSpace) (i : Fin 3) {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g ControlMeasure) (hb : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M) :
    IntegrableOn (fun s ↦ v s i * g s) (Icc (0 : ℝ) 1) volume :=
  ((integrableOn_controlSpace_coord v i).norm.mul_const M).mono'
    ((integrableOn_controlSpace_coord v i).aestronglyMeasurable.mul hg)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _))

private lemma integrableOn_coord_mul_continuousOn (v : ControlSpace) (i : Fin 3) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun s ↦ v s i * g s) (Icc (0 : ℝ) 1) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact integrableOn_coord_mul_bounded v i (hg.aestronglyMeasurable measurableSet_Icc) fun s hs ↦
    by simpa only [Real.norm_eq_abs] using hM s hs

private lemma intervalIntegrable_coord_mul_continuousOn (v : ControlSpace) (i : Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun s ↦ v s i * g s) volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
    (IntegrableOn.mono_set (integrableOn_coord_mul_continuousOn v i hg)
      (Icc_subset_Icc_right hr.2))

private lemma abs_intervalIntegral_coord_mul_le (v : ControlSpace) (i : Fin 3) {r M : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M) :
    |∫ s in (0 : ℝ)..r, v s i * g s| ≤ ‖v‖ * M := by
  have hint := integrableOn_coord_mul_continuousOn v i hg
  have hsub : Ioc (0 : ℝ) r ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)
  rw [intervalIntegral.integral_of_le hr.1, ← Real.norm_eq_abs]
  calc ‖∫ s in Ioc (0 : ℝ) r, v s i * g s‖
    _ ≤ ∫ s in Icc (0 : ℝ) 1, ‖v s‖ * M := by
        refine (norm_integral_le_integral_norm _).trans
          ((setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hsub.eventuallySubset).trans
            (setIntegral_mono_on hint.norm
              (((Lp.memLp v).integrable one_le_two).norm.mul_const M) measurableSet_Icc
              fun s hs ↦ ?_))
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_coord_le_norm_euclidean3 _ i) (hb s hs) (abs_nonneg _)
          (norm_nonneg _)
    _ = (∫ s in Icc (0 : ℝ) 1, ‖v s‖) * M := integral_mul_const _ _
    _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_right (integral_norm_controlSpace_le v) hM

/-- Control-affine vector field $G(x, w) = \sum_{i=0}^2 w_i g_i(x)$ on $\mathbb{R}$ associated to a
control value $w \in \mathbb{R}^3$. -/
@[expose] def ctrlAffineField (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) : ℝ :=
  ∑ i : Fin 3, w i * ctrlField i x

/-- Explicit definition of `ctrlAffineField`. -/
theorem ctrlAffineField_def (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    ctrlAffineField w x = ∑ i : Fin 3, w i * ctrlField i x := rfl

/-- Pointwise evaluation of `ctrlAffineField`. -/
@[simp, grind =]
theorem ctrlAffineField_apply (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    ctrlAffineField w x = ∑ i : Fin 3, w i * ctrlField i x := rfl

/-- Derivative of `ctrlField 0` (`\partial_x`). -/
@[simp]
theorem deriv_ctrlField_zero : deriv (ctrlField 0) = 0 := by
  ext x; simp [show ctrlField 0 = fun _ : ℝ ↦ (1 : ℝ) from rfl]

/-- Derivative of `ctrlField 1` (`\sin(x)\partial_x`). -/
@[simp]
theorem deriv_ctrlField_one : deriv (ctrlField 1) = Real.cos := by
  ext x; simp [show ctrlField 1 = Real.sin from rfl, Real.deriv_sin]

/-- Derivative of `ctrlField 2` (`\sin(2x)\partial_x`). -/
@[simp]
theorem deriv_ctrlField_two (x : ℝ) : deriv (ctrlField 2) x = 2 * Real.cos (2 * x) := by
  have hd := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul (2 : ℝ))
  rw [show ctrlField 2 = Real.sin ∘ fun y : ℝ ↦ 2 * y from rfl, hd.deriv]
  ring

private lemma abs_ctrlField_le_one (i : Fin 3) (x : ℝ) : |ctrlField i x| ≤ 1 := by
  fin_cases i <;> dsimp
  · simp
  · exact Real.abs_sin_le_one x
  · exact Real.abs_sin_le_one (2 * x)

private lemma abs_deriv_ctrlField_le_two (i : Fin 3) (x : ℝ) : |deriv (ctrlField i) x| ≤ 2 := by
  fin_cases i <;> dsimp
  · simp
  · simpa using (Real.abs_cos_le_one x).trans (by norm_num)
  · rw [deriv_ctrlField_two, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    nlinarith [Real.abs_cos_le_one (2 * x)]

private lemma abs_deriv_deriv_ctrlField_le_four (i : Fin 3) (x : ℝ) :
    |deriv (deriv (ctrlField i)) x| ≤ 4 := by
  fin_cases i <;> dsimp
  · simp
  · rw [deriv_ctrlField_one, Real.deriv_cos, abs_neg]
    exact (Real.abs_sin_le_one x).trans (by norm_num)
  · have hfun : deriv (ctrlField 2) = fun y ↦ 2 * Real.cos (2 * y) := funext deriv_ctrlField_two
    have hd := ((Real.hasDerivAt_cos (2 * x)).comp x
      ((hasDerivAt_id x).const_mul (2 : ℝ))).const_mul (2 : ℝ)
    have hd' : HasDerivAt (fun y : ℝ ↦ 2 * Real.cos (2 * y)) (2 * (-Real.sin (2 * x) * 2)) x := by
      simpa using hd
    rw [hfun, hd'.deriv, show 2 * (-Real.sin (2 * x) * 2) = -(4 * Real.sin (2 * x)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
    nlinarith [Real.abs_sin_le_one (2 * x)]

private lemma continuous_deriv_ctrlField (i : Fin 3) : Continuous (deriv (ctrlField i)) :=
  ((contDiff_infty_iff_deriv.mp (isSmoothPeriodicVec_ctrlField i).1).2).continuous

private lemma abs_ctrlField_sub_le (i : Fin 3) (x y : ℝ) :
    |ctrlField i x - ctrlField i y| ≤ 2 * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ ((isSmoothPeriodicVec_ctrlField i).1.differentiable (by simp) z))
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_ctrlField_le_two i z)
      (mem_univ y) (mem_univ x)

private lemma abs_deriv_ctrlField_sub_le (i : Fin 3) (x y : ℝ) :
    |deriv (ctrlField i) x - deriv (ctrlField i) y| ≤ 4 * |x - y| := by
  have hd := ((contDiff_infty_iff_deriv.mp (isSmoothPeriodicVec_ctrlField i).1).2).differentiable
    (by simp)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hd z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_deriv_ctrlField_le_four i z)
      (mem_univ y) (mem_univ x)

private lemma abs_ctrlField_taylor_remainder_le (i : Fin 3) (y z : ℝ) :
    |ctrlField i y - ctrlField i z - deriv (ctrlField i) z * (y - z)| ≤ 4 * |y - z| ^ 2 := by
  let ψ : ℝ → ℝ := fun w ↦ ctrlField i w - deriv (ctrlField i) z * w
  have hψ_diff : ∀ w, HasDerivAt ψ (deriv (ctrlField i) w - deriv (ctrlField i) z) w := fun w ↦ by
    have hlin : HasDerivAt (fun u ↦ deriv (ctrlField i) z * u) (deriv (ctrlField i) z) w := by
      simpa using (hasDerivAt_id w).const_mul (deriv (ctrlField i) z)
    exact (((isSmoothPeriodicVec_ctrlField i).1.differentiable (by simp) w).hasDerivAt).sub hlin
  have hψ_bnd : ∀ w ∈ uIcc z y, ‖deriv ψ w‖ ≤ 4 * |y - z| := fun w hw ↦ by
    rw [(hψ_diff w).deriv, Real.norm_eq_abs]
    have hwz : |w - z| ≤ |y - z| := by
      rcases le_total z y with hzy | hyz
      · rw [uIcc_of_le hzy] at hw
        rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hzy)]
        linarith [hw.2]
      · rw [uIcc_of_ge hyz] at hw
        rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr hyz)]
        linarith [hw.1]
    exact (abs_deriv_ctrlField_sub_le i w z).trans (by nlinarith)
  have hmvt := (convex_uIcc z y).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ (hψ_diff w).differentiableAt) hψ_bnd left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show ψ y - ψ z = ctrlField i y - ctrlField i z - deriv (ctrlField i) z * (y - z) by
      dsimp [ψ]; ring] at hmvt
  nlinarith [hmvt, sq_abs (y - z)]

private lemma abs_ctrlAffineField_le (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    |ctrlAffineField w x| ≤ ∑ i : Fin 3, |w i| := by
  rw [ctrlAffineField_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_ctrlField_le_one i x)

/-- Time-dependent $L^1$ Lipschitz weight $k_w(t) = 2 \sum_{i=0}^2 |w_i(t)|$ of
`ctrlAffineField`. -/
@[expose] def ctrlLipWeight (w : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  2 * ∑ i : Fin 3, |w t i|

/-- Explicit formula for `ctrlLipWeight`. -/
@[simp, grind =]
theorem ctrlLipWeight_apply (w : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ctrlLipWeight w t = 2 * ∑ i : Fin 3, |w t i| := rfl

private lemma abs_ctrlAffineField_sub_le (w : EuclideanSpace ℝ (Fin 3)) (x y : ℝ) :
    |ctrlAffineField w x - ctrlAffineField w y| ≤ (2 * ∑ i : Fin 3, |w i|) * |x - y| := by
  have hsub : ctrlAffineField w x - ctrlAffineField w y =
      ∑ i : Fin 3, w i * (ctrlField i x - ctrlField i y) := by
    simp only [ctrlAffineField_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsub]
  calc |∑ i : Fin 3, w i * (ctrlField i x - ctrlField i y)|
    _ ≤ ∑ i : Fin 3, |w i| * (2 * |x - y|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_ctrlField_sub_le i x y) (abs_nonneg _))
    _ = (2 * ∑ i : Fin 3, |w i|) * |x - y| := by rw [← Finset.sum_mul]; ring

/-- For any integrable control representative `w : ℝ → EuclideanSpace ℝ (Fin 3)` on `[0, 1]`,
`t x ↦ ctrlAffineField (w t) x` is $L^1$-Carathéodory-Lipschitz on `[0, 1]`. -/
theorem isCaratheodoryLipschitzOn_ctrlAffineField_of_integrableOn
    {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hw : IntegrableOn w (Icc (0 : ℝ) 1) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ ctrlAffineField (w t) x) 0 1 (ctrlLipWeight w) := by
  refine ⟨zero_le_one, ?_, Eventually.of_forall fun t ↦ by dsimp [ctrlLipWeight]; positivity,
    fun x ↦ ?_, ?_, Eventually.of_forall fun t x y ↦ ?_⟩
  · exact (integrableOn_finset_sum_univ fun i ↦
      (integrableOn_coord_of_integrableOn hw i).norm).const_mul 2
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((integrableOn_coord_of_integrableOn hw i).aestronglyMeasurable).mul_const (ctrlField i x)
  · rw [show (fun t ↦ ctrlAffineField (w t) 0) = fun t ↦ w t 0 by
      ext t; simp [ctrlAffineField_apply, Fin.sum_univ_three]]
    exact integrableOn_coord_of_integrableOn hw 0
  · simpa only [Real.norm_eq_abs, ctrlLipWeight_apply] using abs_ctrlAffineField_sub_le (w t) x y

/-- Every control `u : ControlSpace` induces an $L^1$-Carathéodory-Lipschitz vector field
`(t, x) ↦ ctrlAffineField (u t) x` on `[0, 1]`. -/
theorem isCaratheodoryLipschitzOn_ctrlAffineField (u : ControlSpace) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ ctrlAffineField (u t) x) 0 1 (ctrlLipWeight u) :=
  isCaratheodoryLipschitzOn_ctrlAffineField_of_integrableOn ((Lp.memLp u).integrable one_le_two)

/-! ### 2. Global Lifted Flow $\tilde{\Phi}_u^t$, Smoothness, Liouville Formula, and $\Phi_u^1$ -/

/-- Global lifted Carathéodory flow $\tilde{\Phi}_u^t(x)$ on $\mathbb{R}$ associated to
$u \in L^2([0, 1], \mathbb{R}^3)$, solving
$\tilde{\Phi}_u^t(x) = x + \int_0^t G(\tilde{\Phi}_u^s(x), u(s))\,ds$ for $t \in [0, 1]$. -/
@[expose] def ctrlFlowLift (u : ControlSpace) (t x : ℝ) : ℝ :=
  (isCaratheodoryLipschitzOn_ctrlAffineField u).forwardSol x t

/-- Defining formula for `ctrlFlowLift`. -/
theorem ctrlFlowLift_def (u : ControlSpace) (t x : ℝ) :
    ctrlFlowLift u t x = (isCaratheodoryLipschitzOn_ctrlAffineField u).forwardSol x t := rfl

/-- Initial condition $\tilde{\Phi}_u^0(x) = x$. -/
@[simp, grind =]
theorem ctrlFlowLift_zero (u : ControlSpace) (x : ℝ) : ctrlFlowLift u 0 x = x :=
  (isCaratheodoryLipschitzOn_ctrlAffineField u).forwardSol_initial x

/-- Time continuity of $t \mapsto \tilde{\Phi}_u^t(x)$ on $[0, 1]$. -/
theorem continuousOn_ctrlFlowLift_time (u : ControlSpace) (x : ℝ) :
    ContinuousOn (fun t ↦ ctrlFlowLift u t x) (Icc (0 : ℝ) 1) :=
  (isCaratheodoryLipschitzOn_ctrlAffineField u).continuousOn_forwardSol x

/-- Absolute continuity of $t \mapsto \tilde{\Phi}_u^t(x)$ on $[0, 1]$. -/
theorem absolutelyContinuousOnInterval_ctrlFlowLift (u : ControlSpace) (x : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ ctrlFlowLift u t x) 0 1 :=
  (isCaratheodoryLipschitzOn_ctrlAffineField u).absolutelyContinuousOnInterval_forwardSol x

/-- Almost-everywhere time ODE $\partial_t \tilde{\Phi}_u^t(x) = G(\tilde{\Phi}_u^t(x), u(t))$
for $t \in [0, 1]$. -/
theorem ae_hasDerivAt_ctrlFlowLift (u : ControlSpace) (x : ℝ) :
    ∀ᵐ t ∂ControlMeasure,
      HasDerivAt (fun s ↦ ctrlFlowLift u s x) (ctrlAffineField (u t) (ctrlFlowLift u t x)) t :=
  (isCaratheodoryLipschitzOn_ctrlAffineField u).ae_hasDerivAt_forwardSol x

/-- Integral equation $\tilde{\Phi}_u^t(x) = x + \int_0^t G(\tilde{\Phi}_u^s(x), u(s))\,ds$ on
$[0, 1]$. -/
theorem ctrlFlowLift_eq_add_intervalIntegral (u : ControlSpace) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ctrlFlowLift u t x =
      x + ∫ s in (0 : ℝ)..t, ctrlAffineField (u s) (ctrlFlowLift u s x) :=
  (isCaratheodoryLipschitzOn_ctrlAffineField u).forwardSol_eq_add_intervalIntegral x t ht

/-- Uniqueness of continuous Carathéodory integral trajectories for `ctrlFlowLift u`. -/
theorem eqOn_ctrlFlowLift_of_eq_add_intervalIntegral {u : ControlSpace} {γ : ℝ → ℝ} {x : ℝ}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hsol : ∀ t ∈ Icc (0 : ℝ) 1, γ t = x + ∫ s in (0 : ℝ)..t, ctrlAffineField (u s) (γ s)) :
    EqOn γ (fun t ↦ ctrlFlowLift u t x) (Icc (0 : ℝ) 1) :=
  (isCaratheodoryLipschitzOn_ctrlAffineField u).eqOn_forwardSol_of_eq_add_intervalIntegral hγ hsol

/-- Representative invariance: any integrable control representative `w` equal to `u` a.e. on
`[0, 1]` generates the exact same Carathéodory flow on `[0, 1]`. -/
theorem eqOn_forwardSol_ctrlAffineField_of_ae_eq {u : ControlSpace}
    {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hw : IntegrableOn w (Icc (0 : ℝ) 1) volume)
    (hae : w =ᵐ[ControlMeasure] u) (x : ℝ) :
    EqOn ((isCaratheodoryLipschitzOn_ctrlAffineField_of_integrableOn hw).forwardSol x)
      (fun t ↦ ctrlFlowLift u t x) (Icc (0 : ℝ) 1) := by
  let hcw := isCaratheodoryLipschitzOn_ctrlAffineField_of_integrableOn hw
  refine eqOn_ctrlFlowLift_of_eq_add_intervalIntegral (hcw.continuousOn_forwardSol x) fun t ht ↦ ?_
  rw [hcw.forwardSol_eq_add_intervalIntegral x t ht]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with s hs
  rw [hs]

/-- Under the zero control `0 : ControlSpace`, $\tilde{\Phi}_0^t(x) = x$ for all $t \in [0, 1]$. -/
theorem ctrlFlowLift_zero_control {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ctrlFlowLift 0 t x = x := by
  symm
  refine eqOn_ctrlFlowLift_of_eq_add_intervalIntegral continuousOn_const (fun r hr ↦ ?_) ht
  have hz : ∫ s in (0 : ℝ)..r, ctrlAffineField ((0 : ControlSpace) s) x = 0 := by
    rw [intervalIntegral.integral_of_le hr.1]
    have hsub : Ioc (0 : ℝ) r ⊆ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 ControlMeasure)] with s hs hsr
    have hs0 : (0 : ControlSpace) s = 0 := hs (hsub hsr)
    rw [hs0]; simp [ctrlAffineField]
  rw [hz, add_zero]

/-- Spatial $2\pi$-equivariance $\tilde{\Phi}_u^t(x + 2\pi) = \tilde{\Phi}_u^t(x) + 2\pi$ for
all $t \in [0, 1]$ and $x \in \mathbb{R}$. -/
theorem ctrlFlowLift_add_two_pi (u : ControlSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ctrlFlowLift u t (x + 2 * Real.pi) = ctrlFlowLift u t x + 2 * Real.pi := by
  symm
  refine eqOn_ctrlFlowLift_of_eq_add_intervalIntegral
    (γ := fun s ↦ ctrlFlowLift u s x + 2 * Real.pi)
    ((continuousOn_ctrlFlowLift_time u x).add continuousOn_const) (fun r hr ↦ ?_) ht
  have hper : ∀ s : ℝ, ctrlAffineField (u s) (ctrlFlowLift u s x + 2 * Real.pi) =
      ctrlAffineField (u s) (ctrlFlowLift u s x) := fun s ↦ by
    simp only [ctrlAffineField_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isSmoothPeriodicVec_ctrlField i).2 (ctrlFlowLift u s x)]
  simp_rw [hper]
  linarith [ctrlFlowLift_eq_add_intervalIntegral u hr x]

private lemma intervalIntegral_ctrlLipWeight_le (u : ControlSpace) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, ctrlLipWeight u s ≤ 6 * ‖u‖ := by
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  calc ∫ s in (0 : ℝ)..t, ctrlLipWeight u s
    _ ≤ ∫ s in Icc (0 : ℝ) 1, 6 * ‖u s‖ := by
        rw [intervalIntegral.integral_of_le ht.1]
        exact (setIntegral_mono_set (isCaratheodoryLipschitzOn_ctrlAffineField u).integrableOn_bound
          (Eventually.of_forall fun _ ↦ by dsimp [ctrlLipWeight]; positivity)
          hsub.eventuallySubset).trans
          (setIntegral_mono_on (isCaratheodoryLipschitzOn_ctrlAffineField u).integrableOn_bound
            (((Lp.memLp u).integrable one_le_two).norm.const_mul 6) measurableSet_Icc fun s _ ↦ by
              dsimp [ctrlLipWeight]; linarith [sum_abs_coord_le_three_mul_norm (u s)])
    _ = 6 * ∫ s in Icc (0 : ℝ) 1, ‖u s‖ := integral_const_mul 6 _
    _ ≤ 6 * ‖u‖ := mul_le_mul_of_nonneg_left (integral_norm_controlSpace_le u) (by positivity)

/-- Spatial Grönwall Lipschitz bound
$|\tilde{\Phi}_u^t(x) - \tilde{\Phi}_u^t(y)| \le e^{6\|u\|_{L^2}} |x - y|$ for $t \in [0, 1]$. -/
theorem abs_ctrlFlowLift_sub_le (u : ControlSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    |ctrlFlowLift u t x - ctrlFlowLift u t y| ≤ Real.exp (6 * ‖u‖) * |x - y| := by
  let hc := isCaratheodoryLipschitzOn_ctrlAffineField u
  have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral hc
    (continuousOn_ctrlFlowLift_time u x) (continuousOn_ctrlFlowLift_time u y)
    (hc.integrableOn_comp (continuousOn_ctrlFlowLift_time u y))
    (fun r hr ↦ by rw [ctrlFlowLift_zero]; exact ctrlFlowLift_eq_add_intervalIntegral u hr x)
    (fun r hr ↦ by rw [ctrlFlowLift_zero]; exact ctrlFlowLift_eq_add_intervalIntegral u hr y)
    t ht
  simp only [ctrlFlowLift_zero, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    Real.norm_eq_abs] at hb
  calc |ctrlFlowLift u t x - ctrlFlowLift u t y|
    _ ≤ |x - y| * Real.exp (∫ s in (0 : ℝ)..t, ctrlLipWeight u s) := hb
    _ ≤ |x - y| * Real.exp (6 * ‖u‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (intervalIntegral_ctrlLipWeight_le u ht))
          (abs_nonneg _)
    _ = Real.exp (6 * ‖u‖) * |x - y| := mul_comm _ _

/-- Joint continuity of $(t, x) \mapsto \tilde{\Phi}_u^t(x)$ on $[0, 1] \times \mathbb{R}$. -/
theorem continuousOn_ctrlFlowLift_joint (u : ControlSpace) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ctrlFlowLift u p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hht⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_ctrlFlowLift_time u x₀ t₀ ht₀) (ε / 2) (half_pos hε)
  set L := Real.exp (6 * ‖u‖)
  have hL1 : 0 < L + 1 := by positivity
  set δ := min δ₁ (ε / (2 * (L + 1)))
  refine ⟨δ, lt_min hδ₁ (by positivity), fun ⟨t, x⟩ ⟨ht, _⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have ht_d : dist t t₀ < δ₁ := hdist.1.trans_le (min_le_left _ _)
  have hx_d : |x - x₀| < ε / (2 * (L + 1)) := by
    simpa only [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _)
  have h1 : dist (ctrlFlowLift u t x) (ctrlFlowLift u t x₀) < ε / 2 := by
    rw [Real.dist_eq]
    calc |ctrlFlowLift u t x - ctrlFlowLift u t x₀|
      _ ≤ L * |x - x₀| := abs_ctrlFlowLift_sub_le u ht x x₀
      _ ≤ (L + 1) * |x - x₀| := by nlinarith [abs_nonneg (x - x₀)]
      _ < (L + 1) * (ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left hx_d hL1
      _ = ε / 2 := by have hne : L + 1 ≠ 0 := hL1.ne'; field_simp [hne]
  exact (dist_triangle _ (ctrlFlowLift u t x₀) _).trans_lt
    ((add_lt_add h1 (hht ht ht_d)).trans_eq (add_halves ε))

/-- Spatial first derivative and **Liouville's Jacobian formula** for $L^2$ controls on $[0, 1]$:
$\partial_x \tilde{\Phi}_u^t(x) = \exp\!\bigl(\int_0^t \sum_{i=0}^2 u_i(s)\,
g_i'(\tilde{\Phi}_u^s(x))\,ds\bigr)$. -/
theorem hasDerivAt_ctrlFlowLift_space (u : ControlSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : ℝ) :
    HasDerivAt (ctrlFlowLift u t)
      (Real.exp (∫ s in (0 : ℝ)..t,
        ∑ i : Fin 3, u s i * deriv (ctrlField i) (ctrlFlowLift u s x))) x := by
  let a : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, u s i * deriv (ctrlField i) (ctrlFlowLift u s x)
  have ha_int : IntegrableOn a (Icc (0 : ℝ) 1) volume :=
    integrableOn_finset_sum_univ fun i ↦ integrableOn_coord_mul_continuousOn u i
      ((continuous_deriv_ctrlField i).comp_continuousOn (continuousOn_ctrlFlowLift_time u x))
  have ha_ii : IntervalIntegrable a volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ha_int
  let A : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, a s
  let J : ℝ → ℝ := fun r ↦ Real.exp (A r)
  have hA_ac : AbsolutelyContinuousOnInterval A 0 1 :=
    ha_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hJ_ac : AbsolutelyContinuousOnInterval J 0 1 :=
    hA_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hJ_cont : ContinuousOn J (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hJ_ac.continuousOn
  have haJ_int : IntegrableOn (fun s ↦ a s * J s) (Icc (0 : ℝ) 1) volume := by
    obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont
    refine (ha_int.norm.mul_const (max MJ 0)).mono'
      (ha_int.aestronglyMeasurable.mul (hJ_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMJ s hs).trans (le_max_left MJ 0)) (norm_nonneg _)
  have hJ_ae_deriv : ∀ᵐ s ∂ControlMeasure, HasDerivAt J (a s * J s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ha_ii.ae_hasDerivAt_integral] with s hs hsa
    have hmem : s ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact hsa
    exact ((hs hmem 0 left_mem_uIcc).exp).congr_deriv (mul_comm _ _)
  have hJ_int_eq : ∀ r ∈ Icc (0 : ℝ) 1, J r = 1 + ∫ s in (0 : ℝ)..r, a s * J s := by
    have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one haJ_int).mp ⟨hJ_ac, hJ_ae_deriv⟩
    intro r hr; simpa [J, A] using hiff r hr
  set L := Real.exp (6 * ‖u‖)
  set C_rem : ℝ := 12 * L ^ 2 * ‖u‖ * Real.exp (6 * ‖u‖)
  have hC_nn : 0 ≤ C_rem := by dsimp [C_rem, L]; positivity
  have hC1_pos : 0 < C_rem + 1 := by linarith
  have hquad : ∀ h : ℝ,
      |ctrlFlowLift u t (x + h) - ctrlFlowLift u t x - h * J t| ≤ C_rem * h ^ 2 := fun h ↦ by
    let Δ : ℝ → ℝ := fun r ↦ ctrlFlowLift u r (x + h) - ctrlFlowLift u r x - h * J r
    have hΔ_cont : ContinuousOn (fun r ↦ |Δ r|) (Icc (0 : ℝ) 1) :=
      (((continuousOn_ctrlFlowLift_time u (x + h)).sub
        (continuousOn_ctrlFlowLift_time u x)).sub (continuousOn_const.mul hJ_cont)).abs
    have hk_int := (isCaratheodoryLipschitzOn_ctrlAffineField u).integrableOn_bound
    have hkΔ_int : IntegrableOn (fun s ↦ ctrlLipWeight u s * |Δ s|) (Icc (0 : ℝ) 1) volume := by
      obtain ⟨MΔ, hMΔ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΔ_cont
      refine (hk_int.norm.mul_const (max MΔ 0)).mono'
        (hk_int.aestronglyMeasurable.mul (hΔ_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hMΔ s hs).trans (le_max_left MΔ 0)) (norm_nonneg _)
    have hgr : ∀ r ∈ Icc (0 : ℝ) 1,
        |Δ r| ≤ (12 * L ^ 2 * ‖u‖ * h ^ 2) + ∫ s in (0 : ℝ)..r, ctrlLipWeight u s * |Δ s| := by
      intro r hr
      have hc := isCaratheodoryLipschitzOn_ctrlAffineField u
      have hi1 : IntervalIntegrable (fun s ↦ ctrlAffineField (u s) (ctrlFlowLift u s (x + h)))
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (IntegrableOn.mono_set (hc.integrableOn_comp (continuousOn_ctrlFlowLift_time u (x + h)))
            (Icc_subset_Icc_right hr.2))
      have hi2 : IntervalIntegrable (fun s ↦ ctrlAffineField (u s) (ctrlFlowLift u s x))
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (IntegrableOn.mono_set (hc.integrableOn_comp (continuousOn_ctrlFlowLift_time u x))
            (Icc_subset_Icc_right hr.2))
      have hi3 : IntervalIntegrable (fun s ↦ h * (a s * J s)) volume 0 r :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (IntegrableOn.mono_set haJ_int (Icc_subset_Icc_right hr.2))).const_mul h
      have hΔ_eq : Δ r = ∫ s in (0 : ℝ)..r,
          ((ctrlAffineField (u s) (ctrlFlowLift u s (x + h)) -
            ctrlAffineField (u s) (ctrlFlowLift u s x)) - h * (a s * J s)) := by
        dsimp only [Δ]
        rw [ctrlFlowLift_eq_add_intervalIntegral u hr (x + h),
          ctrlFlowLift_eq_add_intervalIntegral u hr x, hJ_int_eq r hr,
          mul_add, mul_one, ← intervalIntegral.integral_const_mul,
          show (x + h + ∫ s in (0 : ℝ)..r, ctrlAffineField (u s) (ctrlFlowLift u s (x + h))) -
              (x + ∫ s in (0 : ℝ)..r, ctrlAffineField (u s) (ctrlFlowLift u s x)) -
              (h + ∫ s in (0 : ℝ)..r, h * (a s * J s)) =
            ((∫ s in (0 : ℝ)..r, ctrlAffineField (u s) (ctrlFlowLift u s (x + h))) -
              (∫ s in (0 : ℝ)..r, ctrlAffineField (u s) (ctrlFlowLift u s x))) -
              ∫ s in (0 : ℝ)..r, h * (a s * J s) by ring,
          ← intervalIntegral.integral_sub hi1 hi2,
          ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
      let remWeight : ℝ → ℝ := fun s ↦ (4 * L ^ 2 * h ^ 2) * ∑ i : Fin 3, |u s i|
      have hrem_int : IntegrableOn remWeight (Icc (0 : ℝ) 1) volume :=
        (integrableOn_finset_sum_univ fun i ↦
          (integrableOn_controlSpace_coord u i).norm).const_mul _
      have hkΔ_ii : IntervalIntegrable (fun s ↦ ctrlLipWeight u s * |Δ s|) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (IntegrableOn.mono_set hkΔ_int (Icc_subset_Icc_right hr.2))
      have hrem_ii : IntervalIntegrable remWeight volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (IntegrableOn.mono_set hrem_int (Icc_subset_Icc_right hr.2))
      have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
          |(ctrlAffineField (u s) (ctrlFlowLift u s (x + h)) -
            ctrlAffineField (u s) (ctrlFlowLift u s x)) - h * (a s * J s)| ≤
            ctrlLipWeight u s * |Δ s| + remWeight s := fun s hs ↦ by
        set y₁ := ctrlFlowLift u s (x + h)
        set y₀ := ctrlFlowLift u s x
        have hsplit : (ctrlAffineField (u s) y₁ - ctrlAffineField (u s) y₀) - h * (a s * J s) =
            (∑ i : Fin 3, u s i * (ctrlField i y₁ - ctrlField i y₀ -
              deriv (ctrlField i) y₀ * (y₁ - y₀))) + a s * Δ s := by
          dsimp only [ctrlAffineField, a, Δ, y₁, y₀]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit]
        have ha_le : |a s * Δ s| ≤ ctrlLipWeight u s * |Δ s| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp [a, ctrlLipWeight]; rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          linarith [mul_le_mul_of_nonneg_left
            (abs_deriv_ctrlField_le_two i y₀) (abs_nonneg (u s i))]
        have hy_diff : |y₁ - y₀| ≤ L * |h| := by
          simpa [y₁, y₀, L] using abs_ctrlFlowLift_sub_le u hs (x + h) x
        have hrem_le : |∑ i : Fin 3, u s i * (ctrlField i y₁ - ctrlField i y₀ -
            deriv (ctrlField i) y₀ * (y₁ - y₀))| ≤ remWeight s := by
          calc |∑ i : Fin 3, u s i * (ctrlField i y₁ - ctrlField i y₀ -
              deriv (ctrlField i) y₀ * (y₁ - y₀))|
            _ ≤ ∑ i : Fin 3, |u s i| * (4 * (L * |h|) ^ 2) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                  rw [abs_mul]
                  refine mul_le_mul_of_nonneg_left
                    ((abs_ctrlField_taylor_remainder_le i y₁ y₀).trans ?_) (abs_nonneg _)
                  have hsq_le := pow_le_pow_left₀ (abs_nonneg _) hy_diff 2
                  linarith)
            _ = remWeight s := by dsimp [remWeight]; rw [← Finset.sum_mul, mul_pow, sq_abs]; ring
        exact (abs_add_le _ _).trans (by linarith)
      have hrem_tot : ∫ s in (0 : ℝ)..r, remWeight s ≤ 12 * L ^ 2 * ‖u‖ * h ^ 2 := by
        have hsub : Ioc (0 : ℝ) r ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)
        calc ∫ s in (0 : ℝ)..r, remWeight s
          _ ≤ ∫ s in Icc (0 : ℝ) 1, (4 * L ^ 2 * h ^ 2) * (3 * ‖u s‖) := by
              rw [intervalIntegral.integral_of_le hr.1]
              exact (setIntegral_mono_set hrem_int
                (Eventually.of_forall fun _ ↦ by dsimp [remWeight]; positivity)
                hsub.eventuallySubset).trans
                (setIntegral_mono_on hrem_int
                  ((((Lp.memLp u).integrable one_le_two).norm.const_mul 3).const_mul _)
                  measurableSet_Icc fun s _ ↦ mul_le_mul_of_nonneg_left
                    (sum_abs_coord_le_three_mul_norm (u s)) (by positivity))
          _ = (12 * L ^ 2 * h ^ 2) * ∫ s in Icc (0 : ℝ) 1, ‖u s‖ := by
              rw [show (fun s ↦ (4 * L ^ 2 * h ^ 2) * (3 * ‖u s‖)) =
                fun s ↦ (12 * L ^ 2 * h ^ 2) * ‖u s‖ by ext s; ring, integral_const_mul]
          _ ≤ 12 * L ^ 2 * ‖u‖ * h ^ 2 := by
              have := mul_le_mul_of_nonneg_left (integral_norm_controlSpace_le u)
                (by positivity : 0 ≤ 12 * L ^ 2 * h ^ 2)
              linarith
      rw [hΔ_eq, ← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..r,
          ((ctrlAffineField (u s) (ctrlFlowLift u s (x + h)) -
            ctrlAffineField (u s) (ctrlFlowLift u s x)) - h * (a s * J s))‖
        _ ≤ ∫ s in (0 : ℝ)..r, (ctrlLipWeight u s * |Δ s| + remWeight s) :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1
              (Eventually.of_forall fun s hs ↦ by
                rw [Real.norm_eq_abs]; exact hpt s ⟨hs.1.le, hs.2.trans hr.2⟩) (hkΔ_ii.add hrem_ii)
        _ = (∫ s in (0 : ℝ)..r, remWeight s) + ∫ s in (0 : ℝ)..r, ctrlLipWeight u s * |Δ s| := by
            rw [intervalIntegral.integral_add hkΔ_ii hrem_ii, add_comm]
        _ ≤ (12 * L ^ 2 * ‖u‖ * h ^ 2) + ∫ s in (0 : ℝ)..r, ctrlLipWeight u s * |Δ s| := by
            linarith
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hΔ_cont hk_int
      (Eventually.of_forall fun _ ↦ by dsimp [ctrlLipWeight]; positivity) hgr t ht
    calc |Δ t|
      _ ≤ (12 * L ^ 2 * ‖u‖ * h ^ 2) * Real.exp (∫ s in (0 : ℝ)..t, ctrlLipWeight u s) := hres
      _ ≤ (12 * L ^ 2 * ‖u‖ * h ^ 2) * Real.exp (6 * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (intervalIntegral_ctrlLipWeight_le u ht)) (by positivity)
      _ = C_rem * h ^ 2 := by dsimp [C_rem]; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hC1_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  calc |ctrlFlowLift u t (x + h) - ctrlFlowLift u t x - h * J t|
    _ ≤ C_rem * h ^ 2 := hquad h
    _ = C_rem * (|h| * |h|) := by rw [← sq_abs, sq]
    _ ≤ ((C_rem + 1) * |h|) * |h| := by
        have := mul_le_mul_of_nonneg_right (by linarith : C_rem ≤ C_rem + 1)
          (mul_nonneg (abs_nonneg h) (abs_nonneg h))
        linarith
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hh.le hC1_pos.le).trans_eq
          (by have hne : C_rem + 1 ≠ 0 := hC1_pos.ne'; field_simp [hne]))
        (abs_nonneg h)

/-- **Liouville's Jacobian formula** for $L^2$ controls:
$\partial_x \tilde{\Phi}_u^t(x) = \exp\!\bigl(\int_0^t \sum_{i=0}^2 u_i(s)\,
g_i'(\tilde{\Phi}_u^s(x))\,ds\bigr)$. -/
theorem deriv_ctrlFlowLift_eq_exp_integral (u : ControlSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : ℝ) :
    deriv (ctrlFlowLift u t) x =
      Real.exp (∫ s in (0 : ℝ)..t,
        ∑ i : Fin 3, u s i * deriv (ctrlField i) (ctrlFlowLift u s x)) :=
  (hasDerivAt_ctrlFlowLift_space u ht x).deriv

/-- Strict positivity of the spatial derivative $\partial_x \tilde{\Phi}_u^t(x) > 0$ on $[0, 1]$. -/
theorem deriv_ctrlFlowLift_pos (u : ControlSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    0 < deriv (ctrlFlowLift u t) x := by
  rw [deriv_ctrlFlowLift_eq_exp_integral u ht x]; exact Real.exp_pos _

/-! #### Inductive $C^\infty$ spatial bootstrap via `IsUnifContDiffBounded` -/

private inductive IsUnifContDiffBounded : ℕ → (ℝ → ℝ → ℝ) → Prop
  | zero {H : ℝ → ℝ → ℝ}
      (meas : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ H s x) ControlMeasure)
      (cont : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (H s))
      (bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |H s x| ≤ C) :
      IsUnifContDiffBounded 0 H
  | succ {n : ℕ} {H : ℝ → ℝ → ℝ}
      (base : IsUnifContDiffBounded 0 H)
      (diff : ∀ s ∈ Icc (0 : ℝ) 1, Differentiable ℝ (H s))
      (deriv_step : IsUnifContDiffBounded n (fun s x ↦ deriv (H s) x)) :
      IsUnifContDiffBounded (n + 1) H

private lemma isUnifContDiffBounded_contDiff :
    ∀ {n : ℕ} {H : ℝ → ℝ → ℝ}, IsUnifContDiffBounded n H →
      ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ n (H s)
  | 0, _, .zero _ hcont _, s, hs => contDiff_zero.mpr (hcont s hs)
  | m + 1, _, .succ _ hdiff step, s, hs => by
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      exact ⟨hdiff s hs, fun h ↦ absurd h (by simp), isUnifContDiffBounded_contDiff step s hs⟩

private lemma isUnifContDiffBounded_zero_of :
    ∀ {n : ℕ} {H : ℝ → ℝ → ℝ}, IsUnifContDiffBounded n H → IsUnifContDiffBounded 0 H
  | 0, _, h => h
  | _ + 1, _, .succ base _ _ => base

private lemma isUnifContDiffBounded_pred :
    ∀ {n : ℕ} {H : ℝ → ℝ → ℝ}, IsUnifContDiffBounded (n + 1) H → IsUnifContDiffBounded n H
  | 0, _, .succ base _ _ => base
  | _ + 1, _, .succ base diff step => .succ base diff (isUnifContDiffBounded_pred step)

private lemma isUnifContDiffBounded_congr :
    ∀ {n : ℕ} {F₁ F₂ : ℝ → ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, F₁ s = F₂ s) →
      IsUnifContDiffBounded n F₁ → IsUnifContDiffBounded n F₂
  | 0, _, _, hEq, .zero hmeas hcont ⟨C, hC, hb⟩ =>
      .zero
        (fun x ↦ (hmeas x).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact congrFun (hEq s hs) x))
        (fun s hs ↦ hEq s hs ▸ hcont s hs)
        ⟨C, hC, fun s hs x ↦ hEq s hs ▸ hb s hs x⟩
  | _ + 1, _, _, hEq, .succ base diff step =>
      .succ (isUnifContDiffBounded_congr hEq base) (fun s hs ↦ hEq s hs ▸ diff s hs)
        (isUnifContDiffBounded_congr (fun s hs ↦ by rw [hEq s hs]) step)

private lemma isUnifContDiffBounded_const_mul (c : ℝ) :
    ∀ {n : ℕ} {H : ℝ → ℝ → ℝ}, IsUnifContDiffBounded n H →
      IsUnifContDiffBounded n (fun s x ↦ c * H s x)
  | 0, _, .zero hmeas hcont ⟨C, hC, hb⟩ =>
      .zero (fun x ↦ (hmeas x).const_mul c) (fun s hs ↦ continuous_const.mul (hcont s hs))
        ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun s hs x ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb s hs x) (abs_nonneg c)⟩
  | _ + 1, _, .succ base diff step =>
      .succ (isUnifContDiffBounded_const_mul c base) (fun s hs ↦ (diff s hs).const_mul c)
        (isUnifContDiffBounded_congr
          (fun s hs ↦ funext fun x ↦ (deriv_const_mul c (diff s hs x)).symm)
          (isUnifContDiffBounded_const_mul c step))

private lemma isUnifContDiffBounded_add :
    ∀ {n : ℕ} {H₁ H₂ : ℝ → ℝ → ℝ},
      IsUnifContDiffBounded n H₁ → IsUnifContDiffBounded n H₂ →
      IsUnifContDiffBounded n (fun s x ↦ H₁ s x + H₂ s x)
  | 0, _, _, .zero hm₁ hc₁ ⟨C₁, hC₁, hb₁⟩, .zero hm₂ hc₂ ⟨C₂, hC₂, hb₂⟩ =>
      .zero (fun x ↦ (hm₁ x).add (hm₂ x)) (fun s hs ↦ (hc₁ s hs).add (hc₂ s hs))
        ⟨C₁ + C₂, add_nonneg hC₁ hC₂,
          fun s hs x ↦ (abs_add_le _ _).trans (add_le_add (hb₁ s hs x) (hb₂ s hs x))⟩
  | _ + 1, _, _, .succ b₁ d₁ s₁, .succ b₂ d₂ s₂ =>
      .succ (isUnifContDiffBounded_add b₁ b₂) (fun s hs ↦ (d₁ s hs).add (d₂ s hs))
        (isUnifContDiffBounded_congr
          (fun s hs ↦ funext fun x ↦ (deriv_add (d₁ s hs x) (d₂ s hs x)).symm)
          (isUnifContDiffBounded_add s₁ s₂))

private lemma isUnifContDiffBounded_mul :
    ∀ {n : ℕ} {H₁ H₂ : ℝ → ℝ → ℝ},
      IsUnifContDiffBounded n H₁ → IsUnifContDiffBounded n H₂ →
      IsUnifContDiffBounded n (fun s x ↦ H₁ s x * H₂ s x)
  | 0, _, _, .zero hm₁ hc₁ ⟨C₁, hC₁, hb₁⟩, .zero hm₂ hc₂ ⟨C₂, hC₂, hb₂⟩ =>
      .zero (fun x ↦ (hm₁ x).mul (hm₂ x)) (fun s hs ↦ (hc₁ s hs).mul (hc₂ s hs))
        ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun s hs x ↦ by
          rw [abs_mul]; exact mul_le_mul (hb₁ s hs x) (hb₂ s hs x) (abs_nonneg _) hC₁⟩
  | _ + 1, _, _, h₁@(.succ b₁ d₁ s₁), h₂@(.succ b₂ d₂ s₂) =>
      .succ (isUnifContDiffBounded_mul b₁ b₂) (fun s hs ↦ (d₁ s hs).mul (d₂ s hs))
        (isUnifContDiffBounded_congr
          (fun s hs ↦ funext fun x ↦ (deriv_mul (d₁ s hs x) (d₂ s hs x)).symm)
          (isUnifContDiffBounded_add
            (isUnifContDiffBounded_mul s₁ (isUnifContDiffBounded_pred h₂))
            (isUnifContDiffBounded_mul (isUnifContDiffBounded_pred h₁) s₂)))

private lemma isUnifContDiffBounded_exp :
    ∀ {n : ℕ} {A : ℝ → ℝ → ℝ}, IsUnifContDiffBounded n A →
      IsUnifContDiffBounded n (fun s x ↦ Real.exp (A s x))
  | 0, _, .zero hm hc ⟨C, _, hb⟩ =>
      .zero (fun x ↦ Real.continuous_exp.comp_aestronglyMeasurable (hm x))
        (fun s hs ↦ Real.continuous_exp.comp (hc s hs))
        ⟨Real.exp C, Real.exp_nonneg C, fun s hs x ↦ by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb s hs x))⟩
  | _ + 1, _, hA@(.succ base diff step) =>
      .succ (isUnifContDiffBounded_exp base)
        (fun s hs x ↦ ((diff s hs x).hasDerivAt.exp).differentiableAt)
        (isUnifContDiffBounded_congr
          (fun s hs ↦ funext fun x ↦ (((diff s hs x).hasDerivAt.exp).deriv).symm)
          (isUnifContDiffBounded_mul
            (isUnifContDiffBounded_exp (isUnifContDiffBounded_pred hA)) step))

private lemma isUnifContDiffBounded_sin_cos_step {φ : ℝ → ℝ → ℝ}
    (hφ_meas : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ φ s x) ControlMeasure)
    (hφ_diff : ∀ s ∈ Icc (0 : ℝ) 1, Differentiable ℝ (φ s)) (c : ℝ) {n : ℕ}
    (hS : IsUnifContDiffBounded n (fun s x ↦ Real.sin (c * φ s x)))
    (hC : IsUnifContDiffBounded n (fun s x ↦ Real.cos (c * φ s x)))
    (hD : IsUnifContDiffBounded n (fun s x ↦ deriv (φ s) x)) :
    IsUnifContDiffBounded (n + 1) (fun s x ↦ Real.sin (c * φ s x)) ∧
    IsUnifContDiffBounded (n + 1) (fun s x ↦ Real.cos (c * φ s x)) := by
  have hS0 : IsUnifContDiffBounded 0 (fun s x ↦ Real.sin (c * φ s x)) :=
    .zero (fun x ↦ (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).comp_aestronglyMeasurable (hφ_meas x))
      (fun s hs ↦ Real.continuous_sin.comp (continuous_const.mul (hφ_diff s hs).continuous))
      ⟨1, zero_le_one, fun _ _ _ ↦ Real.abs_sin_le_one _⟩
  have hC0 : IsUnifContDiffBounded 0 (fun s x ↦ Real.cos (c * φ s x)) :=
    .zero (fun x ↦ (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).comp_aestronglyMeasurable (hφ_meas x))
      (fun s hs ↦ Real.continuous_cos.comp (continuous_const.mul (hφ_diff s hs).continuous))
      ⟨1, zero_le_one, fun _ _ _ ↦ Real.abs_cos_le_one _⟩
  exact ⟨.succ hS0 (fun s hs x ↦ ((Real.hasDerivAt_sin _).comp x
      (((hφ_diff s hs x).hasDerivAt).const_mul c)).differentiableAt)
    (isUnifContDiffBounded_congr (fun s hs ↦ funext fun x ↦ by
      have hd := (Real.hasDerivAt_sin (c * φ s x)).comp x
        (((hφ_diff s hs x).hasDerivAt).const_mul c)
      exact (hd.deriv.trans (by ring)).symm)
      (isUnifContDiffBounded_mul (isUnifContDiffBounded_const_mul c hC) hD)),
    .succ hC0 (fun s hs x ↦ ((Real.hasDerivAt_cos _).comp x
      (((hφ_diff s hs x).hasDerivAt).const_mul c)).differentiableAt)
    (isUnifContDiffBounded_congr (fun s hs ↦ funext fun x ↦ by
      have hd := (Real.hasDerivAt_cos (c * φ s x)).comp x
        (((hφ_diff s hs x).hasDerivAt).const_mul c)
      exact (hd.deriv.trans (by ring)).symm)
      (isUnifContDiffBounded_mul (isUnifContDiffBounded_const_mul (-c) hS) hD))⟩

private lemma isUnifContDiffBounded_sin_cos {φ : ℝ → ℝ → ℝ}
    (hφ_meas : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ φ s x) ControlMeasure)
    (hφ_diff : ∀ s ∈ Icc (0 : ℝ) 1, Differentiable ℝ (φ s)) (c : ℝ) :
    ∀ {n : ℕ}, IsUnifContDiffBounded n (fun s x ↦ deriv (φ s) x) →
      IsUnifContDiffBounded (n + 1) (fun s x ↦ Real.sin (c * φ s x)) ∧
      IsUnifContDiffBounded (n + 1) (fun s x ↦ Real.cos (c * φ s x))
  | 0, hD =>
      isUnifContDiffBounded_sin_cos_step hφ_meas hφ_diff c
        (.zero (fun x ↦ (Real.continuous_sin.comp
            (continuous_const.mul continuous_id)).comp_aestronglyMeasurable (hφ_meas x))
          (fun s hs ↦ Real.continuous_sin.comp (continuous_const.mul (hφ_diff s hs).continuous))
          ⟨1, zero_le_one, fun _ _ _ ↦ Real.abs_sin_le_one _⟩)
        (.zero (fun x ↦ (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)).comp_aestronglyMeasurable (hφ_meas x))
          (fun s hs ↦ Real.continuous_cos.comp (continuous_const.mul (hφ_diff s hs).continuous))
          ⟨1, zero_le_one, fun _ _ _ ↦ Real.abs_cos_le_one _⟩) hD
  | _ + 1, hD => by
      obtain ⟨ihS, ihC⟩ :=
        isUnifContDiffBounded_sin_cos hφ_meas hφ_diff c (isUnifContDiffBounded_pred hD)
      exact isUnifContDiffBounded_sin_cos_step hφ_meas hφ_diff c ihS ihC hD

private lemma isUnifContDiffBounded_intervalIntegral {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc (0 : ℝ) 1) volume) :
    ∀ {n : ℕ} {H : ℝ → ℝ → ℝ}, IsUnifContDiffBounded n H →
      IsUnifContDiffBounded n (fun t x ↦ ∫ s in (0 : ℝ)..t, w s * H s x)
  | 0, H, .zero hm hc ⟨C, hC, hb⟩ => by
      have hwH_int : ∀ x : ℝ, IntegrableOn (fun s ↦ w s * H s x) (Icc (0 : ℝ) 1) volume := fun x ↦
        (hw.norm.mul_const C).mono' (hw.aestronglyMeasurable.mul (hm x)) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hb s hs x) (abs_nonneg _))
      refine .zero (fun x ↦ ?_) (fun t ht ↦ ?_) ⟨(∫ s in Icc (0 : ℝ) 1, |w s|) * C,
        mul_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _) hC,
        fun t ht x ↦ ?_⟩
      · have hwiu : IntegrableOn (fun s ↦ w s * H s x) (uIcc 0 1) volume := by
          rw [uIcc_of_le zero_le_one]; exact hwH_int x
        have hprim := intervalIntegral.continuousOn_primitive_interval hwiu
        rw [uIcc_of_le zero_le_one] at hprim
        exact hprim.aestronglyMeasurable measurableSet_Icc
      · have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        simpa only [intervalIntegral.integral_of_le ht.1] using
          MeasureTheory.continuous_of_dominated
            (fun x ↦ (IntegrableOn.mono_set (hwH_int x) hsub).aestronglyMeasurable)
            (fun x ↦ by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hb s (hsub hs) x) (abs_nonneg _))
            (IntegrableOn.mono_set (hw.norm.mul_const C) hsub)
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact continuous_const.mul (hc s (hsub hs)))
      · have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        rw [intervalIntegral.integral_of_le ht.1, ← Real.norm_eq_abs]
        calc ‖∫ s in Ioc (0 : ℝ) t, w s * H s x‖
          _ ≤ ∫ s in Icc (0 : ℝ) 1, |w s| * C :=
              (norm_integral_le_integral_norm _).trans
                ((setIntegral_mono_set (hwH_int x).norm
                  (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset).trans
                  (setIntegral_mono_on (hwH_int x).norm (hw.norm.mul_const C) measurableSet_Icc
                    fun s hs ↦ by
                      rw [Real.norm_eq_abs, abs_mul]
                      exact mul_le_mul_of_nonneg_left (hb s hs x) (abs_nonneg _)))
          _ = (∫ s in Icc (0 : ℝ) 1, |w s|) * C := integral_mul_const _ _
  | _ + 1, H, .succ (base@(.zero hm₀ _ ⟨C₀, _, hb₀⟩)) diff step => by
      rcases isUnifContDiffBounded_zero_of step with ⟨hm₁, _, C₁, _, hb₁⟩
      have hwH_int : ∀ x : ℝ, IntegrableOn (fun s ↦ w s * H s x) (Icc (0 : ℝ) 1) volume := fun x ↦
        (hw.norm.mul_const C₀).mono' (hw.aestronglyMeasurable.mul (hm₀ x)) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hb₀ s hs x) (abs_nonneg _))
      have hderiv_at : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
          HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, w s * H s y)
            (∫ s in (0 : ℝ)..t, w s * deriv (H s) x) x := fun t ht x ↦ by
        have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        have hsub_cc : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
        exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F' := fun y s ↦ w s * deriv (H s) y)
          (Metric.ball_mem_nhds x one_pos)
          (Eventually.of_forall fun y ↦ by
            rw [uIoc_of_le ht.1]
            exact (IntegrableOn.mono_set (hwH_int y) hsub).aestronglyMeasurable)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (IntegrableOn.mono_set (hwH_int x) hsub_cc))
          (by rw [uIoc_of_le ht.1]
              exact (hw.aestronglyMeasurable.mul (hm₁ x)).mono_measure
                (Measure.restrict_mono hsub le_rfl))
          (Eventually.of_forall fun s hs y _ ↦ by
            rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hb₁ s (hsub hs) y) (abs_nonneg _))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (IntegrableOn.mono_set (hw.norm.mul_const C₁) hsub_cc))
          (Eventually.of_forall fun s hs y _ ↦ by
            rw [uIoc_of_le ht.1] at hs; exact ((diff s (hsub hs) y).hasDerivAt).const_mul (w s))).2
      exact .succ (isUnifContDiffBounded_intervalIntegral hw base)
        (fun t ht x ↦ (hderiv_at t ht x).differentiableAt)
        (isUnifContDiffBounded_congr (fun t ht ↦ funext fun x ↦ (hderiv_at t ht x).deriv.symm)
          (isUnifContDiffBounded_intervalIntegral hw step))

private lemma isUnifContDiffBounded_deriv_ctrlFlowLift (u : ControlSpace) :
    ∀ n : ℕ, IsUnifContDiffBounded n (fun t x ↦ deriv (ctrlFlowLift u t) x) := by
  have hφ_meas : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ ctrlFlowLift u s x) ControlMeasure :=
    fun x ↦ (continuousOn_ctrlFlowLift_time u x).aestronglyMeasurable measurableSet_Icc
  have hφ_diff : ∀ s ∈ Icc (0 : ℝ) 1, Differentiable ℝ (ctrlFlowLift u s) :=
    fun s hs x ↦ (hasDerivAt_ctrlFlowLift_space u hs x).differentiableAt
  have hexp_eq : ∀ t ∈ Icc (0 : ℝ) 1, deriv (ctrlFlowLift u t) = fun x ↦
      Real.exp ((∫ s in (0 : ℝ)..t, u s 1 * Real.cos (1 * ctrlFlowLift u s x)) +
        ∫ s in (0 : ℝ)..t, u s 2 * (2 * Real.cos (2 * ctrlFlowLift u s x))) := fun t ht ↦ by
    ext x; rw [deriv_ctrlFlowLift_eq_exp_integral u ht x]; congr 1
    have hsum : ∀ s : ℝ, ∑ i : Fin 3, u s i * deriv (ctrlField i) (ctrlFlowLift u s x) =
        u s 1 * Real.cos (1 * ctrlFlowLift u s x) +
          u s 2 * (2 * Real.cos (2 * ctrlFlowLift u s x)) := fun s ↦ by
      rw [Fin.sum_univ_three]; simp [deriv_ctrlField_two]
    simp_rw [hsum]
    exact intervalIntegral.integral_add
      (intervalIntegrable_coord_mul_continuousOn u 1 ht
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).comp_continuousOn
          (continuousOn_ctrlFlowLift_time u x)))
      (intervalIntegrable_coord_mul_continuousOn u 2 ht
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).comp_continuousOn
          (continuousOn_ctrlFlowLift_time u x)))
  intro n
  induction n with
  | zero =>
      have hc1 : IsUnifContDiffBounded 0 (fun s x ↦ Real.cos (1 * ctrlFlowLift u s x)) :=
        .zero (fun x ↦ (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)).comp_aestronglyMeasurable (hφ_meas x))
          (fun s hs ↦ Real.continuous_cos.comp (continuous_const.mul (hφ_diff s hs).continuous))
          ⟨1, zero_le_one, fun _ _ _ ↦ Real.abs_cos_le_one _⟩
      have hc2 : IsUnifContDiffBounded 0 (fun s x ↦ 2 * Real.cos (2 * ctrlFlowLift u s x)) :=
        isUnifContDiffBounded_const_mul 2
          (.zero (fun x ↦ (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)).comp_aestronglyMeasurable (hφ_meas x))
            (fun s hs ↦ Real.continuous_cos.comp (continuous_const.mul (hφ_diff s hs).continuous))
            ⟨1, zero_le_one, fun _ _ _ ↦ Real.abs_cos_le_one _⟩)
      exact isUnifContDiffBounded_congr (fun t ht ↦ (hexp_eq t ht).symm)
        (isUnifContDiffBounded_exp (isUnifContDiffBounded_add
          (isUnifContDiffBounded_intervalIntegral (integrableOn_controlSpace_coord u 1) hc1)
          (isUnifContDiffBounded_intervalIntegral (integrableOn_controlSpace_coord u 2) hc2)))
  | succ n ih =>
      exact isUnifContDiffBounded_congr (fun t ht ↦ (hexp_eq t ht).symm)
        (isUnifContDiffBounded_exp (isUnifContDiffBounded_add
          (isUnifContDiffBounded_intervalIntegral (integrableOn_controlSpace_coord u 1)
            (isUnifContDiffBounded_sin_cos hφ_meas hφ_diff 1 ih).2)
          (isUnifContDiffBounded_intervalIntegral (integrableOn_controlSpace_coord u 2)
            (isUnifContDiffBounded_const_mul 2
              (isUnifContDiffBounded_sin_cos hφ_meas hφ_diff 2 ih).2))))

/-- Spatial $C^\infty$-smoothness of $x \mapsto \tilde{\Phi}_u^t(x)$ for every $L^2$ control
$u \in L^2([0, 1], \mathbb{R}^3)$ and every $t \in [0, 1]$. -/
theorem contDiff_ctrlFlowLift_space (u : ControlSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (ctrlFlowLift u t) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  have hn1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (ctrlFlowLift u t) := by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hasDerivAt_ctrlFlowLift_space u ht x).differentiableAt,
      fun h ↦ absurd h (by simp),
      isUnifContDiffBounded_contDiff (isUnifContDiffBounded_deriv_ctrlFlowLift u n) t ht⟩
  exact hn1.of_le (by norm_cast; omega)

/-- Terminal smooth circle self-diffeomorphism $\Phi_u^1 \in \mathrm{Diff}^0(\mathbb{T})$ induced at
time $t = 1$ by the control-affine ODE under control $u \in L^2([0, 1], \mathbb{R}^3)$. -/
def ctrlFlowDiffZero (u : ControlSpace) : DiffZero :=
  diffZeroOfLift (ctrlFlowLift u 1)
    (contDiff_ctrlFlowLift_space u (right_mem_Icc.mpr zero_le_one))
    (ctrlFlowLift_add_two_pi u (right_mem_Icc.mpr zero_le_one))
    (deriv_ctrlFlowLift_pos u (right_mem_Icc.mpr zero_le_one))

/-- Evaluating `ctrlFlowDiffZero u` on `(x : Torus1)` yields `(ctrlFlowLift u 1 x : Torus1)`. -/
@[simp, grind =]
theorem ctrlFlowDiffZero_coe (u : ControlSpace) (x : ℝ) :
    (ctrlFlowDiffZero u).1 (x : Torus1) = (ctrlFlowLift u 1 x : Torus1) :=
  diffZeroOfLift_apply_coe _ _ _ _ x

/-- Evaluating `jacobianDiffZero (ctrlFlowDiffZero u)` on `(x : Torus1)` yields
`deriv (ctrlFlowLift u 1) x`. -/
@[simp, grind =]
theorem jacobianDiffZero_ctrlFlowDiffZero_coe (u : ControlSpace) (x : ℝ) :
    jacobianDiffZero (ctrlFlowDiffZero u) (x : Torus1) = deriv (ctrlFlowLift u 1) x :=
  jacobianDiffZero_diffZeroOfLift_coe _ _ _ _ x

/-- The zero control generates the identity diffeomorphism `1 : DiffZero`. -/
@[simp]
theorem ctrlFlowDiffZero_zero : ctrlFlowDiffZero 0 = 1 := by
  ext θ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp [ctrlFlowLift_zero_control (right_mem_Icc.mpr zero_le_one)]

end Papers.arxiv_2503_14450

end
