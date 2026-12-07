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

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2503_14450.ControlAffineFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Piecewise-Constant Control Realization and Weak-$L^2$ to $C^1$ Flow Continuity

This module formalizes under standard Lean axioms the realization of finite products of
autonomous generator flows by piecewise-constant controls in $L^2([0, 1], \mathbb{R}^3)$, explicit
pure-rotation flow formulas, and weak-$L^2$ to uniform-$C^1(\mathbb{T})$ (hence strong-$L^2$
half-density) continuity for Eugenio Pozzoli and Alessandro Scagliotti, *Approximation of
diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».genProdDiffZero`,
  `Papers.«arxiv-2503.14450».exists_control_ctrlFlowDiffZero_eq_genProdDiffZero`,
  `Papers.«arxiv-2503.14450».ctrlFlowLift_eq_add_integral_of_pure_rotation`,
  `Papers.«arxiv-2503.14450».jacobianDiffZero_ctrlFlowDiffZero_of_pure_rotation`: realization of
  finite products of autonomous generator flows via piecewise-constant controls in `ControlSpace`
  and explicit pure-rotation flow formulas.
* `Papers.«arxiv-2503.14450».tendstoUniformlyOn_ctrlFlowLift_of_weak`,
  `Papers.«arxiv-2503.14450».tendstoUniformlyOn_deriv_ctrlFlowLift_of_weak`,
  `Papers.«arxiv-2503.14450».tendsto_halfDensityHaarEquiv_ctrlFlowDiffZero_of_weak`,
  `Papers.«arxiv-2503.14450».tendsto_halfDensityVolEquiv_ctrlFlowDiffZero_of_weak`: weak-$L^2$ to
  uniform-$C^1(\mathbb{T})$ flow continuity and strong-$L^2(\mathbb{T}, \mathbb{C})$ continuity of
  the induced unitary half-density Koopman action.

## Source correspondence

* `main.tex`, Section 3 (lines 300–308)
  and Section 4.1 (line 453).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2503_14450

private lemma abs_coord_le_norm_euclidean3 (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |w i| ≤ ‖w‖ := by
  have hsq : w i ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg w)] using Real.sqrt_le_sqrt hsq

private lemma sum_abs_coord_le_three_mul_norm (w : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, |w i| ≤ 3 * ‖w‖ :=
  (Finset.sum_le_sum fun i _ ↦ abs_coord_le_norm_euclidean3 w i).trans_eq (by simp)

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

private lemma abs_ctrlAffineField_le (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    |ctrlAffineField w x| ≤ ∑ i : Fin 3, |w i| := by
  rw [ctrlAffineField_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_ctrlField_le_one i x)

/-! ### 3. Piecewise-Constant Realization of Generator Products & Pure-Rotation Controls -/

/-- Finite product of single-generator autonomous flows in $\mathrm{Diff}^0(\mathbb{T})$:
for `L = [(i₁, s₁), ..., (i_k, s_k)]`, evaluates
$\Phi_{g_{i_1}}^{s_1} \circ \cdots \circ \Phi_{g_{i_k}}^{s_k}$. -/
@[expose] def genProdDiffZero (L : List (Fin 3 × ℝ)) : DiffZero :=
  L.foldr (fun p acc ↦ autFlowDiffZero (isSmoothPeriodicVec_ctrlField p.1) p.2 * acc) 1

/-- `genProdDiffZero` of the empty list is `1`. -/
@[simp, grind =]
theorem genProdDiffZero_nil : genProdDiffZero [] = 1 := rfl

/-- `genProdDiffZero` of `p :: L` left-multiplies by the autonomous flow of `ctrlField p.1` at
time `p.2`. -/
@[simp, grind =]
theorem genProdDiffZero_cons (p : Fin 3 × ℝ) (L : List (Fin 3 × ℝ)) :
    genProdDiffZero (p :: L) =
      autFlowDiffZero (isSmoothPeriodicVec_ctrlField p.1) p.2 * genProdDiffZero L := rfl

private def piecewiseGenFun : List (Fin 3 × ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)
  | [], _ => 0
  | p :: L, t =>
      if t ≤ 1 / 2 then (2 : ℝ) • piecewiseGenFun L (2 * t)
      else EuclideanSpace.single p.1 (2 * p.2)

private lemma measurable_piecewiseGenFun :
    ∀ L : List (Fin 3 × ℝ), Measurable (piecewiseGenFun L)
  | [] => measurable_const
  | _ :: L =>
      Measurable.ite measurableSet_Iic
        (((measurable_piecewiseGenFun L).comp
          (measurable_const.mul (measurable_id : Measurable fun t : ℝ ↦ t))).const_smul (2 : ℝ))
        measurable_const

private lemma exists_norm_piecewiseGenFun_le :
    ∀ L : List (Fin 3 × ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖piecewiseGenFun L t‖ ≤ B
  | [] => ⟨0, le_rfl, fun _ ↦ by simp [piecewiseGenFun]⟩
  | p :: L => by
      obtain ⟨B, hB, hb⟩ := exists_norm_piecewiseGenFun_le L
      refine ⟨max (2 * B) ‖EuclideanSpace.single p.1 (2 * p.2)‖,
        le_max_of_le_left (by positivity), fun t ↦ ?_⟩
      dsimp [piecewiseGenFun]; split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hb (2 * t)) (by positivity)).trans (le_max_left _ _)
      · exact le_max_right _ _

private lemma memLp_piecewiseGenFun (L : List (Fin 3 × ℝ)) :
    MemLp (piecewiseGenFun L) 2 ControlMeasure := by
  obtain ⟨B, _, hb⟩ := exists_norm_piecewiseGenFun_le L
  exact MemLp.of_bound (measurable_piecewiseGenFun L).aestronglyMeasurable B
    (Eventually.of_forall hb)

private def piecewiseGenCtrl (L : List (Fin 3 × ℝ)) : ControlSpace :=
  (memLp_piecewiseGenFun L).toLp (piecewiseGenFun L)

private lemma ctrlAffineField_single (i : Fin 3) (c x : ℝ) :
    ctrlAffineField (EuclideanSpace.single i c) x = c * ctrlField i x := by
  rw [ctrlAffineField_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma ctrlFlowDiffZero_piecewiseGenCtrl :
    ∀ L : List (Fin 3 × ℝ), ctrlFlowDiffZero (piecewiseGenCtrl L) = genProdDiffZero L
  | [] => by
      have h0 : piecewiseGenCtrl [] = 0 := by
        refine Lp.ext ?_
        filter_upwards [(memLp_piecewiseGenFun []).coeFn_toLp,
          Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 ControlMeasure] with t ht1 ht2
        dsimp only [piecewiseGenCtrl]; rw [ht1, ht2]; rfl
      rw [h0, ctrlFlowDiffZero_zero, genProdDiffZero_nil]
  | p :: L => by
      have ih := ctrlFlowDiffZero_piecewiseGenCtrl L
      set uL := piecewiseGenCtrl L
      set uP := piecewiseGenCtrl (p :: L)
      have h_lift : ∀ x : ℝ, ctrlFlowLift uP 1 x =
          autFlowLift (ctrlField p.1) p.2 (ctrlFlowLift uL 1 x) := fun x ↦ by
        let y₁ : ℝ := ctrlFlowLift uL 1 x
        let γ : ℝ → ℝ := fun t ↦
          if t ≤ 1 / 2 then ctrlFlowLift uL (2 * t) x
          else autFlowLift (ctrlField p.1) (p.2 * (2 * t - 1)) y₁
        have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
          have hc1 : ContinuousOn (fun t ↦ ctrlFlowLift uL (2 * t) x) (Icc 0 (1 / 2)) :=
            (continuousOn_ctrlFlowLift_time uL x).comp
              (continuous_const.mul (continuous_id : Continuous fun r : ℝ ↦ r)).continuousOn
              (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          have hc2 : Continuous (fun t ↦ autFlowLift (ctrlField p.1) (p.2 * (2 * t - 1)) y₁) :=
            (continuous_iff_continuousAt.mpr fun s ↦
              (hasDerivAt_autFlowLift_time (isSmoothPeriodicVec_ctrlField p.1) s y₁).continuousAt)
              |>.comp (continuous_const.mul
                ((continuous_const.mul (continuous_id : Continuous fun r : ℝ ↦ r)).sub
                  continuous_const))
          refine ContinuousOn.if ?_ ?_ hc2.continuousOn
          · intro t ht
            have hcl1 : t ∈ closure (Iic (1 / 2 : ℝ)) := ht.2.1
            rw [(isClosed_Iic : IsClosed (Iic (1 / 2 : ℝ))).closure_eq] at hcl1
            have h1 : t ≤ 1 / 2 := hcl1
            have h2 : 1 / 2 ≤ t := by
              have hcl := ht.2.2
              change t ∉ interior (Iic (1 / 2 : ℝ)) at hcl
              rw [interior_Iic] at hcl
              exact not_lt.mp hcl
            have ht_eq : t = 1 / 2 := le_antisymm h1 h2
            subst ht_eq; norm_num [y₁, autFlowLift_zero]
          · exact hc1.mono fun t ht ↦ by
              have hcl2 : t ∈ closure (Iic (1 / 2 : ℝ)) := ht.2
              rw [(isClosed_Iic : IsClosed (Iic (1 / 2 : ℝ))).closure_eq] at hcl2
              exact ⟨ht.1.1, hcl2⟩
        have hsol_L : ∀ r ∈ Icc (0 : ℝ) 1, ctrlFlowLift uL r x =
            x + ∫ τ in (0 : ℝ)..r, ctrlAffineField (piecewiseGenFun L τ) (ctrlFlowLift uL τ x) := by
          intro r hr; rw [ctrlFlowLift_eq_add_intervalIntegral uL hr x]; congr 1
          rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
          refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)) ?_)
          filter_upwards [(memLp_piecewiseGenFun L).coeFn_toLp] with τ hτ
          dsimp only [uL, piecewiseGenCtrl]; rw [hτ]
        have hsol_P : ∀ t ∈ Icc (0 : ℝ) 1,
            γ t = x + ∫ s in (0 : ℝ)..t, ctrlAffineField (uP s) (γ s) := fun t ht ↦ by
          have hae_P : ∫ s in (0 : ℝ)..t, ctrlAffineField (uP s) (γ s) =
              ∫ s in (0 : ℝ)..t, ctrlAffineField (piecewiseGenFun (p :: L) s) (γ s) := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
            refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) ?_)
            filter_upwards [(memLp_piecewiseGenFun (p :: L)).coeFn_toLp] with s hs
            dsimp only [uP, piecewiseGenCtrl]; rw [hs]
          rw [hae_P]
          have hfirst : ∀ r ∈ Icc (0 : ℝ) (1 / 2),
              ∫ s in (0 : ℝ)..r, ctrlAffineField (piecewiseGenFun (p :: L) s) (γ s) =
                ctrlFlowLift uL (2 * r) x - x := fun r hr ↦ by
            have hcongr : ∫ s in (0 : ℝ)..r, ctrlAffineField (piecewiseGenFun (p :: L) s) (γ s) =
                ∫ s in (0 : ℝ)..r, 2 *
                  ctrlAffineField (piecewiseGenFun L (2 * s)) (ctrlFlowLift uL (2 * s) x) := by
              refine intervalIntegral.integral_congr fun s hs ↦ ?_
              rw [uIcc_of_le hr.1] at hs
              have hs_half : s ≤ 1 / 2 := hs.2.trans hr.2
              simp only [piecewiseGenFun, γ, hs_half, ↓reduceIte, ctrlAffineField_apply,
                PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hcongr, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_mul_left
                (fun τ ↦ ctrlAffineField (piecewiseGenFun L τ) (ctrlFlowLift uL τ x)) two_ne_zero,
              smul_eq_mul, mul_zero, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
            linarith [hsol_L (2 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩]
          by_cases ht_half : t ≤ 1 / 2
          · rw [hfirst t ⟨ht.1, ht_half⟩]; simp only [γ, ht_half, ↓reduceIte]; ring
          · push Not at ht_half
            have h_ii_all : IntervalIntegrable
                (fun s ↦ ctrlAffineField (piecewiseGenFun (p :: L) s) (γ s)) volume 0 t := by
              obtain ⟨BP, _, hbP⟩ := exists_norm_piecewiseGenFun_le (p :: L)
              rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
              refine IntegrableOn.mono_set
                ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 3 * BP)).mono' ?_ ?_)
                (Icc_subset_Icc_right ht.2)
              · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
                  (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).measurable.comp
                    (measurable_piecewiseGenFun (p :: L))).aestronglyMeasurable).mul
                    ((isSmoothPeriodicVec_ctrlField i).1.continuous.comp_continuousOn hγ_cont
                      |>.aestronglyMeasurable measurableSet_Icc)
              · exact Eventually.of_forall fun s ↦ by
                  rw [Real.norm_eq_abs]
                  exact (abs_ctrlAffineField_le _ _).trans
                    ((sum_abs_coord_le_three_mul_norm _).trans
                      (mul_le_mul_of_nonneg_left (hbP s) (by positivity)))
            have hmem_half : (1 / 2 : ℝ) ∈ uIcc 0 t := by
              rw [uIcc_of_le ht.1]; exact ⟨by norm_num, ht_half.le⟩
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (h_ii_all.mono_set (uIcc_subset_uIcc_left hmem_half))
              (h_ii_all.mono_set (uIcc_subset_uIcc_right hmem_half)),
              hfirst (1 / 2) ⟨by norm_num, le_rfl⟩]
            let α : ℝ → ℝ := fun s ↦ autFlowLift (ctrlField p.1) (p.2 * (2 * s - 1)) y₁
            have hα_deriv : ∀ s : ℝ, HasDerivAt α ((2 * p.2) * ctrlField p.1 (α s)) s := fun s ↦ by
              have hlin : HasDerivAt (fun r : ℝ ↦ p.2 * (2 * r - 1)) (2 * p.2) s := by
                simpa [mul_comm] using
                  (((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const 1).const_mul p.2
              exact ((hasDerivAt_autFlowLift_time (isSmoothPeriodicVec_ctrlField p.1) _ y₁).comp s
                hlin).congr_deriv (mul_comm _ _)
            have hcongr_r : ∫ s in (1 / 2 : ℝ)..t,
                ctrlAffineField (piecewiseGenFun (p :: L) s) (γ s) =
                ∫ s in (1 / 2 : ℝ)..t, (2 * p.2) * ctrlField p.1 (α s) := by
              rw [intervalIntegral.integral_of_le ht_half.le,
                intervalIntegral.integral_of_le ht_half.le]
              refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
              have hnot : ¬ s ≤ 1 / 2 := not_le.mpr hs.1
              simp only [piecewiseGenFun, γ, hnot, ↓reduceIte, ctrlAffineField_single, α]
            have hcont_rhs : IntervalIntegrable (fun s ↦ (2 * p.2) * ctrlField p.1 (α s))
                volume (1 / 2) t :=
              (continuous_const.mul ((isSmoothPeriodicVec_ctrlField p.1).1.continuous.comp
                (continuous_iff_continuousAt.mpr fun s ↦
                  (hα_deriv s).continuousAt))).intervalIntegrable _ _
            rw [hcongr_r,
              intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hα_deriv s) hcont_rhs]
            have hnot_t : ¬ t ≤ 1 / 2 := not_le.mpr ht_half
            have h2half : (2 : ℝ) * (1 / 2) = 1 := by norm_num
            have hα_half : α (1 / 2) = y₁ := by norm_num [α, autFlowLift_zero]
            simp only [γ, hnot_t, ↓reduceIte, h2half, hα_half]; dsimp [α, y₁]; ring
        have heq := eqOn_ctrlFlowLift_of_eq_add_intervalIntegral hγ_cont hsol_P
          (right_mem_Icc.mpr zero_le_one)
        dsimp only [γ, y₁] at heq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
          show p.2 * (2 * (1 : ℝ) - 1) = p.2 by ring] at heq
        exact heq.symm
      ext θ
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      change (ctrlFlowDiffZero uP).1 (x : Torus1) =
        (autFlowDiffZero (isSmoothPeriodicVec_ctrlField p.1) p.2).1
          ((genProdDiffZero L).1 (x : Torus1))
      rw [ctrlFlowDiffZero_coe, h_lift x, ← ih, ctrlFlowDiffZero_coe, autFlowDiffZero_coe]

/-- Every finite weighted product of the three controlled autonomous generator flows in
`genProdDiffZero L` is realized as $\Phi_u^1$ for a piecewise-constant control $u \in
L^2([0, 1], \mathbb{R}^3)$. -/
theorem exists_control_ctrlFlowDiffZero_eq_genProdDiffZero (L : List (Fin 3 × ℝ)) :
    ∃ u : ControlSpace, ctrlFlowDiffZero u = genProdDiffZero L :=
  ⟨piecewiseGenCtrl L, ctrlFlowDiffZero_piecewiseGenCtrl L⟩

/-- Under a pure-rotation control ($u_1 = u_2 = 0$ a.e. on $[0, 1]$), the lifted terminal flow is
the rigid translation $\tilde{\Phi}_u^1(x) = x + \int_0^1 u_0(t)\,dt$. -/
theorem ctrlFlowLift_eq_add_integral_of_pure_rotation {u : ControlSpace}
    (hpure : ∀ᵐ t ∂ControlMeasure, u t 1 = 0 ∧ u t 2 = 0) (x : ℝ) :
    ctrlFlowLift u 1 x = x + ∫ t in (0 : ℝ)..1, u t 0 := by
  let γ : ℝ → ℝ := fun t ↦ x + ∫ s in (0 : ℝ)..t, u s 0
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    have h0_int : IntegrableOn (fun s ↦ u s 0) (uIcc 0 1) volume := by
      rw [uIcc_of_le zero_le_one]; exact integrableOn_controlSpace_coord u 0
    have hprim := intervalIntegral.continuousOn_primitive_interval h0_int
    rw [uIcc_of_le zero_le_one] at hprim
    exact continuousOn_const.add hprim
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t = x + ∫ s in (0 : ℝ)..t, ctrlAffineField (u s) (γ s) := fun t ht ↦ by
    dsimp [γ]; congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) ?_)
    filter_upwards [hpure] with s ⟨hs1, hs2⟩
    simp [Fin.sum_univ_three, hs1, hs2]
  exact (eqOn_ctrlFlowLift_of_eq_add_intervalIntegral hγ_cont hsol
    (right_mem_Icc.mpr zero_le_one)).symm

/-- Under a pure-rotation control ($u_1 = u_2 = 0$ a.e. on $[0, 1]$), the terminal diffeomorphism
has unit Jacobian $|D\Phi_u^1| \equiv 1$ everywhere on $\mathbb{T}$. -/
theorem jacobianDiffZero_ctrlFlowDiffZero_of_pure_rotation {u : ControlSpace}
    (hpure : ∀ᵐ t ∂ControlMeasure, u t 1 = 0 ∧ u t 2 = 0) (θ : Torus1) :
    jacobianDiffZero (ctrlFlowDiffZero u) θ = 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [jacobianDiffZero_ctrlFlowDiffZero_coe]
  have hfun : ctrlFlowLift u 1 = fun y ↦ y + ∫ t in (0 : ℝ)..1, u t 0 :=
    funext (ctrlFlowLift_eq_add_integral_of_pure_rotation hpure)
  rw [hfun, deriv_add_const, (hasDerivAt_id' x).deriv]

/-! ### 4. Weak-$L^2$ to Uniform-$C^1(\mathbb{T})$ Continuity and Strong-$L^2$ Koopman Continuity -/

/-- Every weakly convergent sequence in `ControlSpace` is uniformly norm-bounded. -/
theorem exists_norm_le_of_tendsto_weak {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖u_seq n‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  exact ⟨max C₀ 0, le_max_right _ _, fun n ↦ (hC₀ _ (mem_range_self n)).trans (le_max_left _ _)⟩

private lemma tendsto_intervalIntegral_coord_mul_of_weak {u_seq : ℕ → ControlSpace}
    {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u)))
    (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, u_seq n s i * χ s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, u s i * χ s)) := by
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ
  let φ : ℝ → ℝ := (Ioc 0 t).indicator χ
  have hφ_mem : MemLp φ 2 ControlMeasure :=
    MemLp.of_bound ((hχ.aestronglyMeasurable measurableSet_Icc).indicator measurableSet_Ioc)
      (max M 0) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        by_cases hst : s ∈ Ioc 0 t
        · simp only [φ, indicator_of_mem hst]; exact (hM s hs).trans (le_max_left M 0)
        · simp [φ, indicator_of_notMem hst])
  let smulL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
  have hg_mem : MemLp (fun s ↦ φ s • EuclideanSpace.single i (1 : ℝ)) 2 ControlMeasure :=
    smulL.comp_memLp' hφ_mem
  let f : StrongDual ℝ ControlSpace := InnerProductSpace.toDual ℝ ControlSpace (hg_mem.toLp _)
  have hf_lim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f
  have heval : ∀ v : ControlSpace, f v = ∫ s in (0 : ℝ)..t, v s i * χ s := fun v ↦ by
    change ⟪hg_mem.toLp _, v⟫_ℝ = _
    rw [L2.inner_def, intervalIntegral.integral_of_le ht.1]
    have hcongr : ∫ s in Icc (0 : ℝ) 1, ⟪(hg_mem.toLp _) s, v s⟫_ℝ =
        ∫ s in Icc (0 : ℝ) 1, (Ioc 0 t).indicator (fun r ↦ v r i * χ r) s := by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with s hs
      rw [hs]
      by_cases hst : s ∈ Ioc 0 t <;>
        simp [φ, hst, inner_smul_left, mul_comm]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  simpa only [heval] using hf_lim

/-- **Joint uniform convergence on $[0, 1] \times [0, 2\pi]$ under weak-$L^2$ convergence**:
if `u_seq` converges weakly to `u` in `ControlSpace`, then `(t, x) ↦ ctrlFlowLift (u_seq n) t x`
converges uniformly on `[0, 1] × [0, 2π]` to `(t, x) ↦ ctrlFlowLift u t x`. -/
theorem tendstoUniformlyOn_ctrlFlowLift_joint_of_weak {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ ctrlFlowLift (u_seq n) p.1 p.2)
      (fun p ↦ ctrlFlowLift u p.1 p.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_le_of_tendsto_weak hweak
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let mkBCF (v : ControlSpace) : K →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : K ↦ ctrlFlowLift v p.1.1 p.1.2,
        ((continuousOn_ctrlFlowLift_joint v).mono
          (prod_mono_right (subset_univ _))).comp_continuous continuous_subtype_val Subtype.prop⟩
  let Y : ℕ → K →ᵇ ℝ := fun n ↦ mkBCF (u_seq n)
  let Y_lim : K →ᵇ ℝ := mkBCF u
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℝ) (2 * Real.pi + 3 * C))
      (isCompact_closedBall 0 _) (range Y) ?_ ?_
    · rintro _ p ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      change |ctrlFlowLift (u_seq n) p.1.1 p.1.2| ≤ 2 * Real.pi + 3 * C
      have hp1 : p.1.1 ∈ Icc (0 : ℝ) 1 := p.2.1
      have hp2 : p.1.2 ∈ Icc (0 : ℝ) (2 * Real.pi) := p.2.2
      have hdiff : |ctrlFlowLift (u_seq n) p.1.1 p.1.2 - p.1.2| ≤ 3 * C := by
        have hsub_eq : ctrlFlowLift (u_seq n) p.1.1 p.1.2 - p.1.2 =
            ∫ s in (0 : ℝ)..p.1.1, ctrlAffineField (u_seq n s)
              (ctrlFlowLift (u_seq n) s p.1.2) := by
          linarith [ctrlFlowLift_eq_add_intervalIntegral (u_seq n) hp1 p.1.2]
        rw [hsub_eq, intervalIntegral.integral_of_le hp1.1, ← Real.norm_eq_abs]
        have hsub : Ioc (0 : ℝ) p.1.1 ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hp1.2)
        have hint := (isCaratheodoryLipschitzOn_ctrlAffineField (u_seq n)).integrableOn_comp
          (continuousOn_ctrlFlowLift_time (u_seq n) p.1.2)
        calc ‖∫ s in Ioc (0 : ℝ) p.1.1,
              ctrlAffineField (u_seq n s) (ctrlFlowLift (u_seq n) s p.1.2)‖
          _ ≤ ∫ s in Icc (0 : ℝ) 1, 3 * ‖u_seq n s‖ :=
              (norm_integral_le_integral_norm _).trans
                ((setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  hsub.eventuallySubset).trans
                  (setIntegral_mono_on hint.norm
                    (((Lp.memLp (u_seq n)).integrable one_le_two).norm.const_mul 3)
                    measurableSet_Icc fun s _ ↦ by
                      rw [Real.norm_eq_abs]
                      exact (abs_ctrlAffineField_le _ _).trans (sum_abs_coord_le_three_mul_norm _)))
          _ = 3 * ∫ s in Icc (0 : ℝ) 1, ‖u_seq n s‖ := integral_const_mul 3 _
          _ ≤ 3 * C := mul_le_mul_of_nonneg_left
              ((integral_norm_controlSpace_le (u_seq n)).trans (hC n)) (by positivity)
      have hx_le : |p.1.2| ≤ 2 * Real.pi := by rw [abs_of_nonneg hp2.1]; exact hp2.2
      linarith [abs_sub_abs_le_abs_sub (ctrlFlowLift (u_seq n) p.1.1 p.1.2) p.1.2]
    · rw [Equicontinuous]; intro p₀; rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      set Lx := Real.exp (6 * C) + 1
      set Ct := 3 * C + 1
      have hLx_pos : 0 < Lx := by positivity
      have hCt_pos : 0 < Ct := by positivity
      set δ := min (ε / (4 * Lx)) ((ε / (4 * Ct)) ^ 2 / 2)
      refine ⟨Metric.ball p₀ δ, Metric.ball_mem_nhds p₀ (lt_min (by positivity) (by positivity)),
        fun p₁ hp₁ p₂ hp₂ ⟨_, n, rfl⟩ ↦ ?_⟩
      change dist (ctrlFlowLift (u_seq n) p₁.1.1 p₁.1.2)
        (ctrlFlowLift (u_seq n) p₂.1.1 p₂.1.2) < ε
      have hd12 : dist p₁.1 p₂.1 < 2 * δ :=
        (dist_triangle_right _ _ p₀.1).trans_lt
          ((add_lt_add (Metric.mem_ball.mp hp₁) (Metric.mem_ball.mp hp₂)).trans_eq (by ring))
      rw [Prod.dist_eq, max_lt_iff] at hd12
      have hsp : dist (ctrlFlowLift (u_seq n) p₁.1.1 p₁.1.2)
          (ctrlFlowLift (u_seq n) p₁.1.1 p₂.1.2) < ε / 2 := by
        rw [Real.dist_eq]
        have hle_x : 2 * δ ≤ ε / (2 * Lx) := by
          calc 2 * δ
            _ ≤ 2 * (ε / (4 * Lx)) := by
                linarith [min_le_left (ε / (4 * Lx)) ((ε / (4 * Ct)) ^ 2 / 2)]
            _ = ε / (2 * Lx) := by have hne : Lx ≠ 0 := hLx_pos.ne'; field_simp [hne]; ring
        have hx12 : |p₁.1.2 - p₂.1.2| < ε / (2 * Lx) := by
          simpa only [Real.dist_eq] using hd12.2.trans_le hle_x
        have h6 : 6 * ‖u_seq n‖ ≤ 6 * C := by linarith [hC n]
        calc |ctrlFlowLift (u_seq n) p₁.1.1 p₁.1.2 - ctrlFlowLift (u_seq n) p₁.1.1 p₂.1.2|
          _ ≤ Real.exp (6 * ‖u_seq n‖) * |p₁.1.2 - p₂.1.2| :=
              abs_ctrlFlowLift_sub_le (u_seq n) p₁.2.1 _ _
          _ ≤ Lx * |p₁.1.2 - p₂.1.2| := mul_le_mul_of_nonneg_right
              ((Real.exp_le_exp.mpr h6).trans (by dsimp [Lx]; linarith)) (abs_nonneg _)
          _ < Lx * (ε / (2 * Lx)) := mul_lt_mul_of_pos_left hx12 hLx_pos
          _ = ε / 2 := by have hne : Lx ≠ 0 := hLx_pos.ne'; field_simp [hne]
      have htm : dist (ctrlFlowLift (u_seq n) p₁.1.1 p₂.1.2)
          (ctrlFlowLift (u_seq n) p₂.1.1 p₂.1.2) < ε / 2 := by
        have h_ord : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
            |ctrlFlowLift (u_seq n) b p₂.1.2 - ctrlFlowLift (u_seq n) a p₂.1.2| ≤
              3 * C * Real.sqrt (b - a) := fun a b ha hb hab ↦ by
          have hint := (isCaratheodoryLipschitzOn_ctrlAffineField (u_seq n)).integrableOn_comp
            (continuousOn_ctrlFlowLift_time (u_seq n) p₂.1.2)
          have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
            (IntegrableOn.mono_set hint (Icc_subset_Icc_right ha.2))
          have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (IntegrableOn.mono_set hint (Icc_subset_Icc ha.1 hb.2))
          have hdiff : ctrlFlowLift (u_seq n) b p₂.1.2 - ctrlFlowLift (u_seq n) a p₂.1.2 =
              ∫ s in a..b, ctrlAffineField (u_seq n s) (ctrlFlowLift (u_seq n) s p₂.1.2) := by
            rw [ctrlFlowLift_eq_add_intervalIntegral (u_seq n) hb p₂.1.2,
              ctrlFlowLift_eq_add_intervalIntegral (u_seq n) ha p₂.1.2, add_sub_add_left_eq_sub,
              ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
          rw [hdiff, ← Real.norm_eq_abs]
          have hnorm_ii : IntervalIntegrable (fun s ↦ 3 * ‖u_seq n s‖) volume a b :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
              (IntegrableOn.mono_set
                (((Lp.memLp (u_seq n)).integrable one_le_two).norm.const_mul 3)
                (Icc_subset_Icc ha.1 hb.2))
          calc ‖∫ s in a..b, ctrlAffineField (u_seq n s) (ctrlFlowLift (u_seq n) s p₂.1.2)‖
            _ ≤ ∫ s in a..b, 3 * ‖u_seq n s‖ :=
                intervalIntegral.norm_integral_le_of_norm_le hab
                  (Eventually.of_forall fun _ _ ↦ by
                    rw [Real.norm_eq_abs]
                    exact (abs_ctrlAffineField_le _ _).trans (sum_abs_coord_le_three_mul_norm _))
                  hnorm_ii
            _ = 3 * ∫ s in a..b, ‖u_seq n s‖ := intervalIntegral.integral_const_mul 3 _
            _ ≤ 3 * C * Real.sqrt (b - a) := by
                have := intervalIntegral_norm_controlSpace_le_sqrt (u_seq n) ha hb hab
                nlinarith [hC n, Real.sqrt_nonneg (b - a)]
        rw [Real.dist_eq]
        have hle_t : 2 * δ ≤ (ε / (4 * Ct)) ^ 2 := by
          linarith [min_le_right (ε / (4 * Lx)) ((ε / (4 * Ct)) ^ 2 / 2)]
        have ht12 : |p₁.1.1 - p₂.1.1| < (ε / (4 * Ct)) ^ 2 := by
          simpa only [Real.dist_eq] using hd12.1.trans_le hle_t
        have hsqrt_lt : Real.sqrt |p₁.1.1 - p₂.1.1| < ε / (4 * Ct) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (4 * Ct))]
          exact Real.sqrt_lt_sqrt (abs_nonneg _) ht12
        have hholder : |ctrlFlowLift (u_seq n) p₁.1.1 p₂.1.2 -
            ctrlFlowLift (u_seq n) p₂.1.1 p₂.1.2| ≤
            3 * C * Real.sqrt |p₁.1.1 - p₂.1.1| := by
          rcases le_total p₂.1.1 p₁.1.1 with hle | hge
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact h_ord _ _ p₂.2.1 p₁.2.1 hle
          · rw [abs_sub_comm, abs_sub_comm p₁.1.1, abs_of_nonneg (sub_nonneg.mpr hge)]
            exact h_ord _ _ p₁.2.1 p₂.2.1 hge
        calc |ctrlFlowLift (u_seq n) p₁.1.1 p₂.1.2 - ctrlFlowLift (u_seq n) p₂.1.1 p₂.1.2|
          _ ≤ Ct * Real.sqrt |p₁.1.1 - p₂.1.1| :=
              hholder.trans (by dsimp [Ct]; nlinarith [Real.sqrt_nonneg |p₁.1.1 - p₂.1.1|])
          _ < Ct * (ε / (4 * Ct)) := mul_lt_mul_of_pos_left hsqrt_lt hCt_pos
          _ = ε / 4 := by have hne : Ct ≠ 0 := hCt_pos.ne'; field_simp [hne]
          _ < ε / 2 := by linarith
      exact (dist_triangle _ (ctrlFlowLift (u_seq n) p₁.1.1 p₂.1.2) _).trans_lt (by linarith)
  have hY_tend : Tendsto Y atTop (𝓝 Y_lim) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨Ψ, _, ms, hms_mono, hms_lim⟩ :=
      hY_compact.isSeqCompact fun k ↦ subset_closure (mem_range_self (ν k))
    have hΨ_eq : Ψ = Y_lim := by
      ext ⟨⟨t, x⟩, ht, hx⟩
      let slice : Icc (0 : ℝ) 1 → ℝ := fun s ↦ Ψ ⟨(s.1, x), s.2, hx⟩
      have hslice : Continuous slice :=
        Ψ.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk
          fun s ↦ ⟨s.2, hx⟩)
      let γ : ℝ → ℝ := IccExtend zero_le_one slice
      have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := hslice.Icc_extend'.continuousOn
      have hγ_eval : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), γ s = Ψ ⟨(s, x), hs, hx⟩ := fun s hs ↦
        IccExtend_of_mem zero_le_one slice hs
      have hsol : ∀ r ∈ Icc (0 : ℝ) 1,
          γ r = x + ∫ s in (0 : ℝ)..r, ctrlAffineField (u s) (γ s) := fun r hr ↦ by
        let sub : ℕ → ℕ := fun j ↦ ν (ms j)
        have hsub_weak := hweak.comp (hν.comp hms_mono.tendsto_atTop)
        have hlhs : Tendsto (fun j ↦ ctrlFlowLift (u_seq (sub j)) r x) atTop (𝓝 (γ r)) := by
          rw [hγ_eval r hr]
          exact ((BoundedContinuousFunction.evalCLM ℝ ⟨(r, x), hr, hx⟩).continuous.tendsto Ψ).comp
            hms_lim
        have hsum_split : ∀ v : ControlSpace, ∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 1) →
            ∫ s in (0 : ℝ)..r, ctrlAffineField (v s) (z s) =
              ∑ i : Fin 3, ∫ s in (0 : ℝ)..r, v s i * ctrlField i (z s) := fun v z hz ↦ by
          simp_rw [ctrlAffineField_apply]
          exact intervalIntegral.integral_finsetSum fun i _ ↦
            intervalIntegrable_coord_mul_continuousOn v i hr
              ((isSmoothPeriodicVec_ctrlField i).1.continuous.comp_continuousOn hz)
        have hrhs : Tendsto
            (fun j ↦ x + ∫ s in (0 : ℝ)..r,
              ctrlAffineField (u_seq (sub j) s) (ctrlFlowLift (u_seq (sub j)) s x))
            atTop (𝓝 (x + ∫ s in (0 : ℝ)..r, ctrlAffineField (u s) (γ s))) := by
          simp_rw [hsum_split (u_seq (sub _)) _ (continuousOn_ctrlFlowLift_time _ x),
            hsum_split u γ hγ_cont]
          refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
          have hweak_i := tendsto_intervalIntegral_coord_mul_of_weak hsub_weak i hr
            ((isSmoothPeriodicVec_ctrlField i).1.continuous.comp_continuousOn hγ_cont)
          simp only [Function.comp_apply] at hweak_i
          have hrem_i : Tendsto (fun j ↦ ∫ s in (0 : ℝ)..r, u_seq (sub j) s i *
              (ctrlField i (ctrlFlowLift (u_seq (sub j)) s x) - ctrlField i (γ s)))
              atTop (𝓝 0) := by
            refine squeeze_zero_norm (a := fun j ↦ 2 * C * dist (Y (sub j)) Ψ) (fun j ↦ ?_)
              (by simpa using (tendsto_iff_dist_tendsto_zero.mp hms_lim).const_mul (2 * C))
            rw [Real.norm_eq_abs]
            refine (abs_intervalIntegral_coord_mul_le (u_seq (sub j)) i hr (by positivity)
              ((((isSmoothPeriodicVec_ctrlField i).1.continuous.comp_continuousOn
                (continuousOn_ctrlFlowLift_time _ x)).sub
                ((isSmoothPeriodicVec_ctrlField i).1.continuous.comp_continuousOn hγ_cont)))
              (M := 2 * dist (Y (sub j)) Ψ)
              fun s hs ↦ ?_).trans (by nlinarith [hC (sub j), @dist_nonneg _ _ (Y (sub j)) Ψ])
            dsimp only [Pi.sub_apply, Function.comp_apply]
            rw [hγ_eval s hs]
            refine (abs_ctrlField_sub_le i _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [← Real.dist_eq]
            exact BoundedContinuousFunction.dist_coe_le_dist
              (f := Y (sub j)) (g := Ψ) (x := (⟨(s, x), hs, hx⟩ : K))
          have hcomb := hrem_i.add hweak_i
          rw [zero_add] at hcomb
          refine hcomb.congr fun j ↦ ?_
          have hi1 := intervalIntegrable_coord_mul_continuousOn (u_seq (sub j)) i hr
            ((isSmoothPeriodicVec_ctrlField i).1.continuous.comp_continuousOn
              (continuousOn_ctrlFlowLift_time (u_seq (sub j)) x))
          have hi2 := intervalIntegrable_coord_mul_continuousOn (u_seq (sub j)) i hr
            ((isSmoothPeriodicVec_ctrlField i).1.continuous.comp_continuousOn hγ_cont)
          simp only [Function.comp_apply] at hi1 hi2
          rw [show (fun s ↦ u_seq (sub j) s i *
                (ctrlField i (ctrlFlowLift (u_seq (sub j)) s x) - ctrlField i (γ s))) =
              fun s ↦ u_seq (sub j) s i * ctrlField i (ctrlFlowLift (u_seq (sub j)) s x) -
                u_seq (sub j) s i * ctrlField i (γ s) by ext s; ring,
            intervalIntegral.integral_sub hi1 hi2, sub_add_cancel]
        exact tendsto_nhds_unique hlhs (hrhs.congr fun j ↦
          (ctrlFlowLift_eq_add_intervalIntegral (u_seq (sub j)) hr x).symm)
      exact (hγ_eval t ht).symm.trans
        (eqOn_ctrlFlowLift_of_eq_add_intervalIntegral hγ_cont hsol ht)
    exact ⟨ms, hΨ_eq ▸ hms_lim⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hY_tend ε hε] with n hn p hp
  rw [dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨p, hp⟩).trans_lt hn

/-- **Uniform $C^0$ terminal flow convergence on $[0, 2\pi]$ under weak-$L^2$ convergence**. -/
theorem tendstoUniformlyOn_ctrlFlowLift_of_weak {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    TendstoUniformlyOn (fun n ↦ ctrlFlowLift (u_seq n) 1) (ctrlFlowLift u 1) atTop
      (Icc 0 (2 * Real.pi)) := by
  have hjoint := tendstoUniformlyOn_ctrlFlowLift_joint_of_weak hweak
  rw [Metric.tendstoUniformlyOn_iff] at hjoint ⊢
  intro ε hε
  filter_upwards [hjoint ε hε] with n hn x hx
  exact hn (1, x) ⟨right_mem_Icc.mpr zero_le_one, hx⟩

private lemma tendstoUniformlyOn_zero_of_lipschitz_pointwise {F : ℕ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ n : ℕ, ∀ x y : ℝ, |F n x - F n y| ≤ L * |x - y|)
    (hpt : ∀ x ∈ Icc 0 (2 * Real.pi), Tendsto (fun n ↦ F n x) atTop (𝓝 0)) :
    TendstoUniformlyOn F 0 atTop (Icc 0 (2 * Real.pi)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hL1 : 0 < L + 1 := by positivity
  set δ := ε / (2 * (L + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun z : Icc (0 : ℝ) (2 * Real.pi) ↦ Metric.ball z.1 δ) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩)
  have hS_ev : ∀ᶠ n in atTop, ∀ z ∈ S, |F n z.1| < ε / 2 :=
    (Filter.eventually_all_finset S).mpr fun z _ ↦ by
      simpa only [Real.dist_eq, sub_zero] using
        Metric.tendsto_nhds.mp (hpt z.1 z.2) (ε / 2) (half_pos hε)
  filter_upwards [hS_ev] with n hn x hx
  obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hS_cov hx)
  rw [Metric.mem_ball, Real.dist_eq] at hxz
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  calc |F n x|
    _ ≤ |F n x - F n z.1| + |F n z.1| := by
        simpa only [sub_add_cancel] using abs_add_le (F n x - F n z.1) (F n z.1)
    _ ≤ (L + 1) * |x - z.1| + |F n z.1| := by linarith [hlip n x z.1, abs_nonneg (x - z.1)]
    _ < (L + 1) * δ + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hxz hL1) (hn z hzS)
    _ = ε := by dsimp [δ]; have hne : L + 1 ≠ 0 := hL1.ne'; field_simp [hne]; ring

/-- **Uniform $C^1$ spatial-derivative convergence on $[0, 2\pi]$ under weak-$L^2$ convergence**. -/
theorem tendstoUniformlyOn_deriv_ctrlFlowLift_of_weak {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    TendstoUniformlyOn (fun n ↦ deriv (ctrlFlowLift (u_seq n) 1)) (deriv (ctrlFlowLift u 1))
      atTop (Icc 0 (2 * Real.pi)) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_le_of_tendsto_weak hweak
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let E_fn (v : ControlSpace) (x : ℝ) : ℝ :=
    ∫ s in (0 : ℝ)..1, ∑ i : Fin 3, v s i * deriv (ctrlField i) (ctrlFlowLift v s x)
  have hE_split : ∀ (v : ControlSpace) (x : ℝ),
      E_fn v x = ∑ i : Fin 3, ∫ s in (0 : ℝ)..1,
        v s i * deriv (ctrlField i) (ctrlFlowLift v s x) := fun v x ↦
    intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_coord_mul_continuousOn v i h1
      ((continuous_deriv_ctrlField i).comp_continuousOn (continuousOn_ctrlFlowLift_time v x))
  have hE_unif : TendstoUniformlyOn (fun n ↦ E_fn (u_seq n)) (E_fn u) atTop
      (Icc 0 (2 * Real.pi)) := by
    have hA_unif : ∀ i : Fin 3, TendstoUniformlyOn
        (fun n x ↦ ∫ s in (0 : ℝ)..1, u_seq n s i *
          (deriv (ctrlField i) (ctrlFlowLift (u_seq n) s x) -
            deriv (ctrlField i) (ctrlFlowLift u s x)))
        0 atTop (Icc 0 (2 * Real.pi)) := fun i ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hC1 : 0 < 4 * C + 1 := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_ctrlFlowLift_joint_of_weak hweak) (ε / (4 * C + 1)) (by positivity)]
        with n hn x hx
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
      have hbnd := abs_intervalIntegral_coord_mul_le (u_seq n) i h1
        (M := 4 * (ε / (4 * C + 1))) (by positivity)
        (((continuous_deriv_ctrlField i).comp_continuousOn
          (continuousOn_ctrlFlowLift_time (u_seq n) x)).sub
          ((continuous_deriv_ctrlField i).comp_continuousOn (continuousOn_ctrlFlowLift_time u x)))
        fun s hs ↦ by
          have hd := hn (s, x) ⟨hs, hx⟩
          rw [Real.dist_eq, abs_sub_comm] at hd
          exact (abs_deriv_ctrlField_sub_le i _ _).trans
            (mul_le_mul_of_nonneg_left hd.le (by positivity))
      calc |∫ s in (0 : ℝ)..1, u_seq n s i *
            (deriv (ctrlField i) (ctrlFlowLift (u_seq n) s x) -
              deriv (ctrlField i) (ctrlFlowLift u s x))|
        _ ≤ ‖u_seq n‖ * (4 * (ε / (4 * C + 1))) := hbnd
        _ ≤ C * (4 * (ε / (4 * C + 1))) := mul_le_mul_of_nonneg_right (hC n) (by positivity)
        _ < (4 * C + 1) * (ε / (4 * C + 1)) := by nlinarith [div_pos hε hC1]
        _ = ε := by have hne : 4 * C + 1 ≠ 0 := hC1.ne'; field_simp [hne]
    have hB_unif : ∀ i : Fin 3, TendstoUniformlyOn
        (fun n x ↦ (∫ s in (0 : ℝ)..1, u_seq n s i * deriv (ctrlField i) (ctrlFlowLift u s x)) -
          ∫ s in (0 : ℝ)..1, u s i * deriv (ctrlField i) (ctrlFlowLift u s x))
        0 atTop (Icc 0 (2 * Real.pi)) := fun i ↦ by
      set Lb := 4 * (C + ‖u‖) * Real.exp (6 * ‖u‖)
      refine tendstoUniformlyOn_zero_of_lipschitz_pointwise (L := Lb) (by positivity)
        (fun n x y ↦ ?_) (fun x _ ↦ ?_)
      · have hrew : ((∫ s in (0 : ℝ)..1, u_seq n s i * deriv (ctrlField i) (ctrlFlowLift u s x)) -
              ∫ s in (0 : ℝ)..1, u s i * deriv (ctrlField i) (ctrlFlowLift u s x)) -
            ((∫ s in (0 : ℝ)..1, u_seq n s i * deriv (ctrlField i) (ctrlFlowLift u s y)) -
              ∫ s in (0 : ℝ)..1, u s i * deriv (ctrlField i) (ctrlFlowLift u s y)) =
            ∫ s in (0 : ℝ)..1, (u_seq n - u) s i *
              (deriv (ctrlField i) (ctrlFlowLift u s x) -
                deriv (ctrlField i) (ctrlFlowLift u s y)) := by
          have hii (v : ControlSpace) (z : ℝ) : IntervalIntegrable
              (fun s ↦ v s i * deriv (ctrlField i) (ctrlFlowLift u s z)) volume 0 1 := by
            simpa only [Function.comp_apply] using intervalIntegrable_coord_mul_continuousOn v i h1
              ((continuous_deriv_ctrlField i).comp_continuousOn
                (continuousOn_ctrlFlowLift_time u z))
          rw [← intervalIntegral.integral_sub (hii (u_seq n) x) (hii u x),
            ← intervalIntegral.integral_sub (hii (u_seq n) y) (hii u y),
            ← intervalIntegral.integral_sub ((hii (u_seq n) x).sub (hii u x))
              ((hii (u_seq n) y).sub (hii u y)),
            intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one]
          refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_)
          filter_upwards [Lp.coeFn_sub (u_seq n) u] with s hs
          rw [hs, Pi.sub_apply, PiLp.sub_apply]; ring
        rw [hrew]
        have hbnd := abs_intervalIntegral_coord_mul_le (u_seq n - u) i h1
          (M := 4 * Real.exp (6 * ‖u‖) * |x - y|) (by positivity)
          (((continuous_deriv_ctrlField i).comp_continuousOn
            (continuousOn_ctrlFlowLift_time u x)).sub
            ((continuous_deriv_ctrlField i).comp_continuousOn
              (continuousOn_ctrlFlowLift_time u y)))
          fun s hs ↦ (abs_deriv_ctrlField_sub_le i _ _).trans
            (by linarith [abs_ctrlFlowLift_sub_le u hs x y])
        have hnorm_sub : ‖u_seq n - u‖ ≤ C + ‖u‖ :=
          (norm_sub_le _ _).trans (add_le_add (hC n) le_rfl)
        calc |∫ s in (0 : ℝ)..1, (u_seq n - u) s i *
              (deriv (ctrlField i) (ctrlFlowLift u s x) -
                deriv (ctrlField i) (ctrlFlowLift u s y))|
          _ ≤ ‖u_seq n - u‖ * (4 * Real.exp (6 * ‖u‖) * |x - y|) := hbnd
          _ ≤ (C + ‖u‖) * (4 * Real.exp (6 * ‖u‖) * |x - y|) :=
              mul_le_mul_of_nonneg_right hnorm_sub (by positivity)
          _ = Lb * |x - y| := by dsimp [Lb]; ring
      · simpa only [sub_self, Function.comp_apply] using
          (tendsto_intervalIntegral_coord_mul_of_weak hweak i h1
            ((continuous_deriv_ctrlField i).comp_continuousOn
              (continuousOn_ctrlFlowLift_time u x))).sub
          (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..1,
            u s i * deriv (ctrlField i) (ctrlFlowLift u s x)))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ ↦
      Metric.tendstoUniformlyOn_iff.mp (hA_unif i) (ε / 6) (by positivity),
      (Filter.eventually_all_finset Finset.univ).mpr fun i _ ↦
      Metric.tendstoUniformlyOn_iff.mp (hB_unif i) (ε / 6) (by positivity)] with n hnA hnB x hx
    rw [Real.dist_eq, hE_split u x, hE_split (u_seq n) x, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hterm : ∀ i : Fin 3,
        |(∫ s in (0 : ℝ)..1, u s i * deriv (ctrlField i) (ctrlFlowLift u s x)) -
          ∫ s in (0 : ℝ)..1, u_seq n s i * deriv (ctrlField i) (ctrlFlowLift (u_seq n) s x)| <
          ε / 3 := fun i ↦ by
      have hi_n := intervalIntegrable_coord_mul_continuousOn (u_seq n) i h1
        ((continuous_deriv_ctrlField i).comp_continuousOn
          (continuousOn_ctrlFlowLift_time (u_seq n) x))
      have hi_m := intervalIntegrable_coord_mul_continuousOn (u_seq n) i h1
        ((continuous_deriv_ctrlField i).comp_continuousOn (continuousOn_ctrlFlowLift_time u x))
      simp only [Function.comp_apply] at hi_n hi_m
      have hA_i := hnA i (Finset.mem_univ i) x hx
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
        show (fun s ↦ u_seq n s i * (deriv (ctrlField i) (ctrlFlowLift (u_seq n) s x) -
            deriv (ctrlField i) (ctrlFlowLift u s x))) =
          fun s ↦ u_seq n s i * deriv (ctrlField i) (ctrlFlowLift (u_seq n) s x) -
            u_seq n s i * deriv (ctrlField i) (ctrlFlowLift u s x) by ext s; ring,
        intervalIntegral.integral_sub hi_n hi_m] at hA_i
      have hB_i := hnB i (Finset.mem_univ i) x hx
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hB_i
      set In := ∫ s in (0 : ℝ)..1, u_seq n s i * deriv (ctrlField i) (ctrlFlowLift (u_seq n) s x)
      set Im := ∫ s in (0 : ℝ)..1, u_seq n s i * deriv (ctrlField i) (ctrlFlowLift u s x)
      set Iu := ∫ s in (0 : ℝ)..1, u s i * deriv (ctrlField i) (ctrlFlowLift u s x)
      have htri : |Iu - In| ≤ |Im - Iu| + |In - Im| := by
        rw [show Iu - In = -(Im - Iu) - (In - Im) by ring]
        exact (abs_sub _ _).trans (by rw [abs_neg])
      linarith
    calc ∑ i : Fin 3, |(∫ s in (0 : ℝ)..1, u s i * deriv (ctrlField i) (ctrlFlowLift u s x)) -
          ∫ s in (0 : ℝ)..1, u_seq n s i * deriv (ctrlField i) (ctrlFlowLift (u_seq n) s x)|
      _ < ∑ _i : Fin 3, (ε / 3) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
      _ = ε := by simp; ring
  have hE_bdd : ∀ x : ℝ, |E_fn u x| ≤ 6 * ‖u‖ := fun x ↦ by
    rw [hE_split u x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin 3, |∫ s in (0 : ℝ)..1, u s i * deriv (ctrlField i) (ctrlFlowLift u s x)|
      _ ≤ ∑ _i : Fin 3, (‖u‖ * 2) := Finset.sum_le_sum fun i _ ↦
          abs_intervalIntegral_coord_mul_le u i h1 (by positivity)
            ((continuous_deriv_ctrlField i).comp_continuousOn (continuousOn_ctrlFlowLift_time u x))
            fun s _ ↦ abs_deriv_ctrlField_le_two i _
      _ = 6 * ‖u‖ := by simp; ring
  set R := 6 * ‖u‖ + 1
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (-R) R) Real.continuous_exp.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hexp_uc⟩ := huc ε hε
  set δ := min δ₀ 1
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hE_unif δ (lt_min hδ₀ one_pos)] with n hn x hx
  rw [deriv_ctrlFlowLift_eq_exp_integral u h1 x,
    deriv_ctrlFlowLift_eq_exp_integral (u_seq n) h1 x]
  change dist (Real.exp (E_fn u x)) (Real.exp (E_fn (u_seq n) x)) < ε
  have hd := hn x hx
  have hu_mem : E_fn u x ∈ Icc (-R) R := by
    have := abs_le.mp (hE_bdd x); exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
  have hn_mem : E_fn (u_seq n) x ∈ Icc (-R) R := by
    have hd1 : |E_fn u x - E_fn (u_seq n) x| < 1 :=
      (Real.dist_eq _ _ ▸ hd).trans_le (min_le_right _ _)
    have := abs_le.mp (hE_bdd x); have := abs_lt.mp hd1
    exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
  exact hexp_uc (E_fn u x) hu_mem (E_fn (u_seq n) x) hn_mem (hd.trans_le (min_le_left _ _))

/-- **Weak-$L^2$ to strong-$L^2$ half-density Koopman continuity (`haarAddCircle`)**:
if `u_seq` converges weakly to `u` in `ControlSpace`, then `halfDensityHaarEquiv` of
`ctrlFlowDiffZero (u_seq n)` converges strongly in $L^2(\mathbb{T}, \mathbb{C})$ for every
initial state $\psi_0$. -/
theorem tendsto_halfDensityHaarEquiv_ctrlFlowDiffZero_of_weak {u_seq : ℕ → ControlSpace}
    {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u)))
    (ψ₀ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    Tendsto (fun n ↦ halfDensityHaarEquiv (ctrlFlowDiffZero (u_seq n)) ψ₀) atTop
      (𝓝 (halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀)) :=
  tendsto_halfDensityHaarEquiv_of_c1
    (fun n ↦ (contDiff_ctrlFlowLift_space (u_seq n) (right_mem_Icc.mpr zero_le_one)).continuous)
    (contDiff_ctrlFlowLift_space u (right_mem_Icc.mpr zero_le_one)).continuous
    (fun n ↦ ctrlFlowDiffZero_coe (u_seq n))
    (ctrlFlowDiffZero_coe u)
    (tendstoUniformlyOn_ctrlFlowLift_of_weak hweak)
    (tendstoUniformlyOn_deriv_ctrlFlowLift_of_weak hweak) ψ₀

/-- **Weak-$L^2$ to strong-$L^2$ half-density Koopman continuity (`volume`)**:
if `u_seq` converges weakly to `u` in `ControlSpace`, then `halfDensityVolEquiv` of
`ctrlFlowDiffZero (u_seq n)` converges strongly in $L^2(\mathbb{T}, \mathbb{C})$ for every
initial state $\psi_0$. -/
theorem tendsto_halfDensityVolEquiv_ctrlFlowDiffZero_of_weak {u_seq : ℕ → ControlSpace}
    {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u)))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    Tendsto (fun n ↦ halfDensityVolEquiv (ctrlFlowDiffZero (u_seq n)) ψ₀) atTop
      (𝓝 (halfDensityVolEquiv (ctrlFlowDiffZero u) ψ₀)) :=
  tendsto_halfDensityVolEquiv_of_c1
    (fun n ↦ (contDiff_ctrlFlowLift_space (u_seq n) (right_mem_Icc.mpr zero_le_one)).continuous)
    (contDiff_ctrlFlowLift_space u (right_mem_Icc.mpr zero_le_one)).continuous
    (fun n ↦ ctrlFlowDiffZero_coe (u_seq n))
    (ctrlFlowDiffZero_coe u)
    (tendstoUniformlyOn_ctrlFlowLift_of_weak hweak)
    (tendstoUniformlyOn_deriv_ctrlFlowLift_of_weak hweak) ψ₀

end Papers.arxiv_2503_14450

end
