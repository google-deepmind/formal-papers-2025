/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2505_09349.NonConvexRegularized
public import Papers.arxiv_2505_09349.SCSASafety
public import Papers.arxiv_2505_09349.SafetySet

import Papers.arxiv_2505_09349.Defs
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Verified Counterexamples for Compiled Source Discrepancies

Formal counterexamples on canonical carriers (`Bool` with the uniform Bernoulli probability
measure, its finite product `Measure.pi`, and `EuclideanSpace ℝ (Fin 2)`) documenting eight
discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2505.09349v1`).
Each counterexample explicitly verifies all standing assumptions of the paper
(`TauCeti.HasLipschitzGrad`, `HasLipschitzOn`, `StrongConvexOn` / `ConvexOn`, `HasSlaterPoint`,
`HasExtendedMFCQ`, `HasSubgaussianMGF`, and `IsProbabilityMeasure`).

## Main declarations

* `Papers.arxiv_2505_09349.erratum_ucb_concentration_factor`: Rademacher counterexample on
  `Bool` showing that omitting the factor `2` in the sub-Gaussian Hoeffding exponent and the
  two-sided union factor fails both the two-sided bound (`main.tex:950`) and the one-sided UCB
  bound (`main.tex:893-895`).
* `Papers.arxiv_2505_09349.erratum_dual_upd_prev_eta_32`: planar quadratic-linear counterexample
  refuting Lemma 11 (`main.tex:1093`) when the primal accuracy uses the previous
  iterate's constraint estimate `gHat(x_{t-1})` with factor `1 / 32`.
* `Papers.arxiv_2505_09349.erratum_final_eta_missing_half`: planar counterexample refuting the
  final-step accuracy formula `μ_f * ε_p ^ 2 / M_L ^ 2` (`main.tex:1143, 2180-2182`) without the
  missing factor `1 / 2`.
* `Papers.arxiv_2505_09349.erratum_stopping_compl_ucb_gap`: planar counterexample showing that
  stopping when `-gHat(x_{T-1}) * λ_T ≤ ε_c` (`main.tex:908, 1168, 2128`) does not guarantee
  `λ_T * (-g(x_T)) ≤ ε_c` without rescaling, even under exact primal minimization (`η = 0`) and
  valid UCB accuracy `ε ≤ -g / 8`.
* `Papers.arxiv_2505_09349.erratum_nonconvex_mud_unregularized_smoothness`: planar counterexample
  refuting Lemma 27 (`main.tex:2430-2439`) with unregularized smoothness constants
  `M_f + λ M_g` in the denominator, on an interval where the repaired regularized bound
  `strongConvexOn_neg_dualFun_reg_Icc` holds.
* `Papers.arxiv_2505_09349.erratum_nonconvex_safety_first_lemma`: planar counterexample refuting
  the first non-convex warm-start safety lemma (Lemma 30, `main.tex:2525-2528, 2635`) using
  `(2 - μ_g / ρ_g) * λ_{k-1}`.
* `Papers.arxiv_2505_09349.hSmooth`, `Papers.arxiv_2505_09349.hSmoothDeriv`,
  `Papers.arxiv_2505_09349.erratum_nonconvex_safety_second_lemma`: globally `1/2`-smooth,
  `1`-Lipschitz planar counterexample refuting the second non-convex warm-start safety lemma
  (Lemma 31, `main.tex:2641-2645`) with unit weight on `η_{k-1}` and `checkEta`.
* `Papers.arxiv_2505_09349.erratum_sgd_sample_complexity_mu_sq_and_convex_eps_five`: planar
  i.i.d. Rademacher lower bound refuting Corollary 14's `1 / (μ_f * ε^2)` inner-loop SGD sample
  complexity (`main.tex:1261`) and Theorem 15's `O(1 / ε^4)` convex total sample complexity
  (`main.tex:1303, 2224`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Private planar calculus and convexity helpers -/

section PlanarHelpers

private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])) x :=
  ((innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])

private lemma hasLipschitzGrad_half_norm_sub_sq (c : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2 / 2)
      (fun x ↦ x - c) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)
    have htrans : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const c
    refine (hbase.comp x htrans).congr_fderiv ?_
    ext v
    simp
  · simp [sub_sub_sub_cancel_right]

private lemma strongConvexOn_half_norm_sub_sq (c : EuclideanSpace ℝ (Fin 2)) :
    StrongConvexOn univ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2 / 2) := by
  have hbase := TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) 1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by module
  have hdiff : x - y = (x - c) - (y - c) := by abel
  have h2 := hbase.2 (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
  simp only [smul_eq_mul] at h2 ⊢
  change ‖a • x + b • y - c‖ ^ 2 / 2 ≤
    a * (‖x - c‖ ^ 2 / 2) + b * (‖y - c‖ ^ 2 / 2) - a * b * (1 / 2 * ‖x - y‖ ^ 2)
  rw [hlin, hdiff]
  linarith

private lemma hasLipschitzGrad_scale_half_norm_sq {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad a (fun x : EuclideanSpace ℝ (Fin 2) ↦ (a / 2) * ‖x‖ ^ 2)
      (fun x ↦ a • x) := by
  refine ⟨ha, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_smul a
    exact (hbase.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp; ring)).congr_fderiv (by ext v; simp)
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha]

private lemma hasLipschitzGrad_affine_coord0 (c : ℝ) :
    TauCeti.HasLipschitzGrad 0 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - c)
      (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]) := by
  refine ⟨le_rfl, fun x ↦ (hasFDerivAt_coord0 x).sub_const c, fun _ _ ↦ by simp⟩

private lemma convexOn_affine_coord0 (c : ℝ) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

private lemma hasLipschitzOn_affine_coord0 (c : ℝ) :
    HasLipschitzOn 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - c) univ := by
  refine ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
  have hsq : (x 0 - y 0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1 - y 1)]
  rw [one_mul, show x 0 - c - (y 0 - c) = x 0 - y 0 by ring, ← sq_le_sq₀ (abs_nonneg _)
    (norm_nonneg _), sq_abs]
  exact hsq

private lemma norm_e0 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

private lemma hasExtendedMFCQ_affine_coord0 (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasExtendedMFCQ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - c)
      (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]) θ 1 :=
  ⟨hθ, zero_lt_one, fun _ _ _ ↦ by rw [norm_e0]⟩

private lemma norm_sub_vec2_zero (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![b, 0]‖ =
      |a - b| := by
  have hsq : ‖(WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![b, 0]‖ ^ 2 = |a - b| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

end PlanarHelpers

/-! ### 1. Missing factor `2` in sub-Gaussian UCB concentration (`main.tex:893-895, 949-958`) -/

section Erratum1

/-- **Counterexample to the source UCB concentration formulas (`main.tex:893-895, 949-958`)**:
on `Ω = Bool` with uniform probability measure `μ = Ber(true, false, 1/2)` and Rademacher noise
`X b = if b then 1 else -1` (`∫ X = 0`, `HasSubgaussianMGF X 1 μ`, `σ = 1`), taking `n = 1`,
`T = 1`, and `δ = 2 / 5` yields `Real.log (1 / δ) < 1`, so:
1. the two-sided event `|X b| ≤ √(log (1 / δ))` (`main.tex:950`) has probability `0 < 1 - δ`;
2. the one-sided UCB event `0 ≤ X b + √(log (1 / δ))` (`main.tex:893-895`) has probability
   `1 / 2 < 1 - δ`. -/
theorem erratum_ucb_concentration_factor :
    let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let X : Bool → ℝ := fun b ↦ if b then 1 else -1
    let gHatSource : Bool → ℝ := fun b ↦ X b + Real.sqrt (Real.log (1 / (2 / 5 : ℝ)))
    IsProbabilityMeasure μ ∧
      (∫ b, X b ∂μ = 0) ∧
      HasSubgaussianMGF X ⟨1, zero_le_one⟩ μ ∧
      (∀ b, ucbMean (fun _ ↦ X) 1 b = X b) ∧
      μ.real {b | |X b| ≤ Real.sqrt (Real.log (1 / (2 / 5 : ℝ)))} = 0 ∧
      μ.real {b | |X b| ≤ Real.sqrt (Real.log (1 / (2 / 5 : ℝ)))} < 1 - (2 / 5 : ℝ) ∧
      μ.real {b | 0 ≤ gHatSource b} = 1 / 2 ∧
      μ.real {b | 0 ≤ gHatSource b} < 1 - (2 / 5 : ℝ) := by
  intro μ X gHatSource
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hint : ∫ b, X b ∂μ = 0 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp [X]
    norm_num
  have hsub : HasSubgaussianMGF X ⟨1, zero_le_one⟩ μ := by
    have h1 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
      (X := X) (a := (-1 : ℝ)) (b := 1) (Measurable.of_discrete.aemeasurable)
      (Eventually.of_forall fun b ↦ by cases b <;> simp [X]) hint
    have hc : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨1, zero_le_one⟩ :=
      Subtype.ext (show (((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (1 : ℝ) by norm_num)
    exact hc ▸ h1
  have hmean : ∀ b, ucbMean (fun _ ↦ X) 1 b = X b := fun b ↦ by simp [ucbMean_apply]
  have hlog_lt : Real.log (1 / (2 / 5 : ℝ)) < 1 := by
    have hexp : (1 / (2 / 5 : ℝ)) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    calc Real.log (1 / (2 / 5 : ℝ)) < Real.log (Real.exp 1) :=
          Real.log_lt_log (by norm_num) hexp
      _ = 1 := Real.log_exp 1
  have hsqrt_lt : Real.sqrt (Real.log (1 / (2 / 5 : ℝ))) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (1 / (2 / 5 : ℝ))) := Real.sqrt_nonneg _
  have htwo_meas : MeasurableSet {b : Bool | |X b| ≤ Real.sqrt (Real.log (1 / (2 / 5 : ℝ)))} :=
    MeasurableSet.of_discrete
  have htwo_eq : μ.real {b | |X b| ≤ Real.sqrt (Real.log (1 / (2 / 5 : ℝ)))} = 0 := by
    refine ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_notMem _ htwo_meas ?_ ?_
    · simp only [mem_ofPred_eq, X, ite_true, abs_one, not_le]
      exact hsqrt_lt
    · simp only [mem_ofPred_eq, X, Bool.false_eq_true, ite_false, abs_neg, abs_one, not_le]
      exact hsqrt_lt
  have hone_meas : MeasurableSet {b : Bool | 0 ≤ gHatSource b} := MeasurableSet.of_discrete
  have hone_eq : μ.real {b | 0 ≤ gHatSource b} = 1 / 2 := by
    have h := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
      (x := true) (y := false) (⟨1 / 2, by norm_num⟩ : unitInterval) hone_meas
      (by simp only [mem_ofPred_eq, gHatSource, X, ite_true]; linarith)
      (by simp only [mem_ofPred_eq, gHatSource, X, Bool.false_eq_true, ite_false, not_le]; linarith)
    simpa [μ] using h
  refine ⟨hprob, hint, hsub, hmean, htwo_eq, by linarith, hone_eq, by linarith⟩

end Erratum1

/-! ### 2. Previous-iterate accuracy factor `1 / 32` (`main.tex:1093`) -/

section Erratum2

/-- **Counterexample to Lemma 11 (`main.tex:1093`) with previous-iterate accuracy
factor `1 / 32`**: on `EuclideanSpace ℝ (Fin 2)` with `f(x) = ‖x - (2, 0)‖^2 / 2` (`μ_f = M_f = 1`)
and `g(x) = x₀ - 4` (`M_g = 0`, `L_g = 1`, Slater point `xPrev = 0` with margin `4`), taking
`lam_t = 0`, `gHatPrev = g xPrev = -4`, `x_t = (3, 0)`, and exact measurement `gHat_t = g x_t = -1`
satisfies `primalOpt f g 0 ∈ approxSafetySetHalf gHatPrev 1 xPrev`,
`x_t ∈ approxSafetySet gHatPrev 1 xPrev`, `lamNext = scsaDualStep 1 1 0 (-1) = 0`, and
`lagrangian f g x_t 0 - lagrangian f g (primalOpt f g 0) 0 = 1 * (-gHatPrev)^2 / (32 * 1^2)`,
yet `‖primalOpt f g lamNext - x_t‖ = 1 > 1 / 2 = -gHat_t / (2 * 1)`. -/
theorem erratum_dual_upd_prev_eta_32 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - WithLp.toLp 2 ![(2 : ℝ), 0]‖ ^ 2 / 2
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - WithLp.toLp 2 ![(2 : ℝ), 0]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 4
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let xPrev : EuclideanSpace ℝ (Fin 2) := 0
    let x_t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 0]
    let gHatPrev : ℝ := -4
    let gHat_t : ℝ := -1
    let lamNext : ℝ := scsaDualStep 1 1 0 gHat_t
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f gf ∧
      ConvexOn ℝ univ g ∧ TauCeti.HasLipschitzGrad 0 g gg ∧
      HasLipschitzOn 1 g univ ∧ HasSlaterPoint g xPrev 4 ∧
      g xPrev = gHatPrev ∧ g x_t = gHat_t ∧ x_t ∈ feasibleSet g ∧
      IsMaxOn (dualFun f g) (Ici 0) 0 ∧
      primalOpt f g 0 = WithLp.toLp 2 ![(2 : ℝ), 0] ∧
      primalOpt f g 0 ∈ approxSafetySetHalf gHatPrev 1 xPrev ∧
      x_t ∈ approxSafetySet gHatPrev 1 xPrev ∧
      lagrangian f g x_t 0 - lagrangian f g (primalOpt f g 0) 0 =
        1 * (-gHatPrev) ^ 2 / (32 * 1 ^ 2) ∧
      0 - lamNext ≤ 1 * (-gHat_t) / (8 * 1 ^ 2) ∧
      ‖primalOpt f g lamNext - x_t‖ = 1 ∧
      -gHat_t / (2 * 1) < ‖primalOpt f g lamNext - x_t‖ := by
  intro f gf g gg xPrev x_t gHatPrev gHat_t lamNext
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  have hf_sc : StrongConvexOn univ 1 f := strongConvexOn_half_norm_sub_sq c
  have hf_sm : TauCeti.HasLipschitzGrad 1 f gf := hasLipschitzGrad_half_norm_sub_sq c
  have hg_conv : ConvexOn ℝ univ g := convexOn_affine_coord0 4
  have hg_sm : TauCeti.HasLipschitzGrad 0 g gg := hasLipschitzGrad_affine_coord0 4
  have hg_lip : HasLipschitzOn 1 g univ := hasLipschitzOn_affine_coord0 4
  have hgxPrev : g xPrev = gHatPrev := by simp [g, xPrev, gHatPrev]
  have hgx_t : g x_t = gHat_t := by
    simp only [g, gHat_t, show x_t 0 = 3 from rfl]; norm_num
  have hmin0 : IsMinOn (fun y ↦ lagrangian f g y 0) univ c := fun y _ ↦ by
    change lagrangian f g c 0 ≤ lagrangian f g y 0
    simp only [lagrangian_apply, zero_mul, add_zero, f, c, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_div]
    positivity
  have hopt0 : primalOpt f g 0 = c :=
    primalOpt_eq_of_isMinOn zero_lt_one (by simpa using hf_sc)
      (by simpa using hf_sm.continuous) hmin0
  have hd_max : IsMaxOn (dualFun f g) (Ici 0) 0 := fun lam hlam ↦ by
    have hL_sc : StrongConvexOn univ 1 (fun y ↦ lagrangian f g y lam) := by
      simpa using strongConvexOn_lagrangian hlam hf_sc (strongConvexOn_zero.2 hg_conv)
    have hL_cont : Continuous (fun y ↦ lagrangian f g y lam) :=
      hf_sm.continuous.add (continuous_const.mul hg_sm.continuous)
    have hmin_lam := isMinOn_primalOpt zero_lt_one hL_sc hL_cont
    have hbdd : BddBelow (range fun y : EuclideanSpace ℝ (Fin 2) ↦ lagrangian f g y lam) :=
      ⟨lagrangian f g (primalOpt f g lam) lam, by rintro _ ⟨y, rfl⟩; exact hmin_lam (mem_univ y)⟩
    have hle := dualFun_le hbdd c
    change dualFun f g lam ≤ dualFun f g 0
    rw [dualFun_eq_of_isMinOn hmin0]
    simp only [lagrangian_apply, zero_mul, add_zero, f, g, c, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_div, Matrix.cons_val_zero] at hle ⊢
    nlinarith [mem_Ici.1 hlam]
  have hlamNext : lamNext = 0 := by simp [lamNext, scsaDualStep_apply, gHat_t]
  have hhalf : primalOpt f g 0 ∈ approxSafetySetHalf gHatPrev 1 xPrev := by
    rw [hopt0, mem_approxSafetySetHalf_iff_norm]
    have h0 : xPrev = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> rfl
    rw [h0, norm_sub_vec2_zero]
    norm_num [gHatPrev]
  have hfull : x_t ∈ approxSafetySet gHatPrev 1 xPrev := by
    rw [mem_approxSafetySet_iff_norm]
    have h0 : xPrev = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> rfl
    rw [h0, norm_sub_vec2_zero]
    norm_num [gHatPrev]
  have hgap : lagrangian f g x_t 0 - lagrangian f g (primalOpt f g 0) 0 =
      1 * (-gHatPrev) ^ 2 / (32 * 1 ^ 2) := by
    rw [hopt0]
    simp only [lagrangian_apply, zero_mul, add_zero, f, c, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_div, gHatPrev]
    rw [norm_sub_vec2_zero]
    norm_num
  have hnorm_dist : ‖primalOpt f g lamNext - x_t‖ = 1 := by
    rw [hlamNext, hopt0, norm_sub_vec2_zero]
    norm_num
  refine ⟨hf_sc, hf_sm, hg_conv, hg_sm, hg_lip, ⟨by norm_num, by linarith⟩, hgxPrev, hgx_t,
    mem_feasibleSet_iff.2 (by linarith), hd_max, hopt0, hhalf, hfull, hgap,
    by rw [hlamNext]; norm_num [gHat_t], hnorm_dist, by rw [hnorm_dist]; norm_num [gHat_t]⟩

end Erratum2

/-! ### 3. Missing factor `1 / 2` in final-step accuracy (`main.tex:1143, 2180-2182`) -/

section Erratum3

/-- **Counterexample to the final-step accuracy formula (`main.tex:1143, 2180-2182`) without the
factor `1 / 2`**: on `EuclideanSpace ℝ (Fin 2)` with `f(x) = ‖x‖^2 / 2` (`μ_f = M_f = 1`) and
`g(x) = x₀ - 2` (`M_g = 0`, `L_g = 1`, Slater margin `2`), at `lamT = 0`, `epsP = 1`,
`etaT = 1 * 1^2 / (1 + 0 * 0)^2 = 1`, and `xT = (√2, 0)`, we have `xT ∈ feasibleSet g`,
`primalOpt f g 0 = 0`, and `lagrangian f g xT 0 - lagrangian f g (primalOpt f g 0) 0 = 1 ≤ etaT`,
yet `‖gf xT + 0 • gg xT‖ = √2 > 1 = epsP`. -/
theorem erratum_final_eta_missing_half :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 2
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
    let epsP : ℝ := 1
    let etaT : ℝ := 1 * epsP ^ 2 / (1 + 0 * 0) ^ 2
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f gf ∧
      ConvexOn ℝ univ g ∧ TauCeti.HasLipschitzGrad 0 g gg ∧
      HasLipschitzOn 1 g univ ∧ HasSlaterPoint g 0 2 ∧
      xT ∈ feasibleSet g ∧ primalOpt f g 0 = 0 ∧
      lagrangian f g xT 0 - lagrangian f g (primalOpt f g 0) 0 ≤ etaT ∧
      ‖gf xT + (0 : ℝ) • gg xT‖ = Real.sqrt 2 ∧
      epsP < ‖gf xT + (0 : ℝ) • gg xT‖ := by
  intro f gf g gg xT epsP etaT
  have hf_sc : StrongConvexOn univ 1 f := by
    simpa [f] using strongConvexOn_half_norm_sub_sq 0
  have hf_sm : TauCeti.HasLipschitzGrad 1 f gf := by
    simpa [f, gf] using hasLipschitzGrad_half_norm_sub_sq 0
  have hg_conv : ConvexOn ℝ univ g := convexOn_affine_coord0 2
  have hg_sm : TauCeti.HasLipschitzGrad 0 g gg := hasLipschitzGrad_affine_coord0 2
  have hg_lip : HasLipschitzOn 1 g univ := hasLipschitzOn_affine_coord0 2
  have hsqrt_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hxT_feas : xT ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]
    simp only [g, show xT 0 = Real.sqrt 2 from rfl]
    linarith
  have hmin0 : IsMinOn (fun y ↦ lagrangian f g y 0) univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro y _
    change lagrangian f g 0 0 ≤ lagrangian f g y 0
    simp only [lagrangian_apply, zero_mul, add_zero, f, norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  have hopt0 : primalOpt f g 0 = 0 :=
    primalOpt_eq_of_isMinOn zero_lt_one (by simpa using hf_sc)
      (by simpa using hf_sm.continuous) hmin0
  have hxT_norm : ‖xT‖ = Real.sqrt 2 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      ext i; fin_cases i <;> rfl
    have h := norm_sub_vec2_zero (Real.sqrt 2) 0
    rw [← h0, sub_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    exact h
  have hgap : lagrangian f g xT 0 - lagrangian f g (primalOpt f g 0) 0 ≤ etaT := by
    rw [hopt0]
    simp only [lagrangian_apply, zero_mul, add_zero, f, norm_zero, hxT_norm,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), etaT, epsP]
    norm_num
  have hgrad_norm : ‖gf xT + (0 : ℝ) • gg xT‖ = Real.sqrt 2 := by
    simp [gf, hxT_norm]
  have hgt : epsP < ‖gf xT + (0 : ℝ) • gg xT‖ := by
    rw [hgrad_norm]
    dsimp only [epsP]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨hf_sc, hf_sm, hg_conv, hg_sm, hg_lip, ⟨by norm_num, by simp [g]⟩, hxT_feas, hopt0,
    hgap, hgrad_norm, hgt⟩

end Erratum3

/-! ### 4. Complementarity stopping-criterion gap (`main.tex:908, 1168, 2128`) -/

section Erratum4

/-- **Counterexample to the complementarity stopping criterion (`main.tex:908, 1168, 2128`)**:
on `EuclideanSpace ℝ (Fin 2)` with `f(x) = ‖x - (3, 0)‖^2 / 2` (`μ_f = M_f = 1`) and
`g(x) = x₀ - 2` (`M_g = 0`, `L_g = 1`, exact saddle optimum `xStar = (2, 0)`, `lamStar = 1`),
starting at `lamPrev = 2`, exact minimizer `xPrev = primalOpt f g 2 = (1, 0)` (`η = 0`,
`g xPrev = -1`), valid UCB estimate `gHatPrev = -7 / 8`
(`g xPrev ≤ gHatPrev ≤ g xPrev + (-g xPrev) / 8`), SCSA dual step
`lamT = scsaDualStep 1 1 2 (-7 / 8) = 121 / 64`, exact primal minimizer
`xT = primalOpt f g lamT = (71 / 64, 0)` (`η_T = 0`), and `epsC = (-gHatPrev) * lamT = 847 / 512`,
Algorithm 1 Step 5 triggers with equality (`(-gHatPrev) * lamT ≤ epsC`), yet
`lamT * (-g xT) = 6897 / 4096 > 847 / 512 = epsC`. -/
theorem erratum_stopping_compl_ucb_gap :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - WithLp.toLp 2 ![(3 : ℝ), 0]‖ ^ 2 / 2
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - WithLp.toLp 2 ![(3 : ℝ), 0]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 2
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
    let lamStar : ℝ := 1
    let lamPrev : ℝ := 2
    let xPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let gHatPrev : ℝ := -7 / 8
    let lamT : ℝ := scsaDualStep 1 1 lamPrev gHatPrev
    let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(71 / 64 : ℝ), 0]
    let epsC : ℝ := (-gHatPrev) * lamT
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f gf ∧
      ConvexOn ℝ univ g ∧ TauCeti.HasLipschitzGrad 0 g gg ∧
      HasLipschitzOn 1 g univ ∧ HasSlaterPoint g 0 2 ∧
      xStar ∈ feasibleSet g ∧ IsMinOn f (feasibleSet g) xStar ∧
      IsMaxOn (dualFun f g) (Ici 0) lamStar ∧ lamStar * g xStar = 0 ∧
      (∀ lam : ℝ, 0 ≤ lam → primalOpt f g lam = WithLp.toLp 2 ![3 - lam, 0]) ∧
      xPrev = primalOpt f g lamPrev ∧
      (g xPrev ≤ gHatPrev ∧ gHatPrev ≤ g xPrev + (-g xPrev) / 8) ∧
      lamT = 121 / 64 ∧ xT = primalOpt f g lamT ∧
      xT ∈ approxSafetySet gHatPrev 1 xPrev ∧ xT ∈ feasibleSet g ∧
      (-gHatPrev) * lamT ≤ epsC ∧
      epsC < lamT * (-g xT) := by
  intro f gf g gg xStar lamStar lamPrev xPrev gHatPrev lamT xT epsC
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 0]
  have hf_sc : StrongConvexOn univ 1 f := strongConvexOn_half_norm_sub_sq c
  have hf_sm : TauCeti.HasLipschitzGrad 1 f gf := hasLipschitzGrad_half_norm_sub_sq c
  have hg_conv : ConvexOn ℝ univ g := convexOn_affine_coord0 2
  have hg_sm : TauCeti.HasLipschitzGrad 0 g gg := hasLipschitzGrad_affine_coord0 2
  have hg_lip : HasLipschitzOn 1 g univ := hasLipschitzOn_affine_coord0 2
  have hL_eq : ∀ (lam : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      lagrangian f g y lam =
        ((y 0 - (3 - lam)) ^ 2 + (y 1) ^ 2) / 2 + (lam - lam ^ 2 / 2) := fun lam y ↦ by
    rw [lagrangian_apply]
    dsimp only [f, g]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  have hmin_lam : ∀ lam : ℝ,
      IsMinOn (fun y ↦ lagrangian f g y lam) univ (WithLp.toLp 2 ![3 - lam, 0]) := fun lam y _ ↦ by
    change lagrangian f g (WithLp.toLp 2 ![3 - lam, 0]) lam ≤ lagrangian f g y lam
    rw [hL_eq lam y, hL_eq lam (WithLp.toLp 2 ![3 - lam, 0])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    nlinarith [sq_nonneg (y 0 - (3 - lam)), sq_nonneg (y 1)]
  have hopt_all : ∀ lam : ℝ, 0 ≤ lam → primalOpt f g lam = WithLp.toLp 2 ![3 - lam, 0] := by
    intro lam hlam
    have hL_sc : StrongConvexOn univ 1 (fun y ↦ lagrangian f g y lam) := by
      simpa using strongConvexOn_lagrangian hlam hf_sc (strongConvexOn_zero.2 hg_conv)
    have hL_cont : Continuous (fun y ↦ lagrangian f g y lam) :=
      hf_sm.continuous.add (continuous_const.mul hg_sm.continuous)
    exact primalOpt_eq_of_isMinOn zero_lt_one hL_sc hL_cont (hmin_lam lam)
  have hdual_eq : ∀ lam : ℝ, dualFun f g lam = lam - lam ^ 2 / 2 := fun lam ↦ by
    rw [dualFun_eq_of_isMinOn (hmin_lam lam), hL_eq]
    simp
  have hxStar_feas : xStar ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; simp only [g, show xStar 0 = 2 from rfl]; norm_num
  have hxStar_min : IsMinOn f (feasibleSet g) xStar := fun y hy ↦ by
    rw [mem_feasibleSet_iff] at hy
    dsimp only [g] at hy
    change f xStar ≤ f y
    dsimp only [f]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      show xStar 0 = 2 from rfl, show xStar 1 = 0 from rfl]
    nlinarith [sq_nonneg (y 1), sq_nonneg (2 - y 0)]
  have hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar := fun lam _ ↦ by
    change dualFun f g lam ≤ dualFun f g lamStar
    rw [hdual_eq lam, hdual_eq lamStar]
    dsimp only [lamStar]
    nlinarith [sq_nonneg (lam - 1)]
  have hcompl : lamStar * g xStar = 0 := by
    simp only [lamStar, g, show xStar 0 = 2 from rfl]; norm_num
  have hxPrev_eq : xPrev = primalOpt f g lamPrev := by
    rw [hopt_all lamPrev (by norm_num [lamPrev])]
    ext i; fin_cases i <;> simp [xPrev, lamPrev]; norm_num
  have hucb : g xPrev ≤ gHatPrev ∧ gHatPrev ≤ g xPrev + (-g xPrev) / 8 := by
    simp only [g, gHatPrev, show xPrev 0 = 1 from rfl]; constructor <;> norm_num
  have hlamT_eq : lamT = 121 / 64 := by
    simp only [lamT, scsaDualStep_apply, lamPrev, gHatPrev]; norm_num
  have hxT_eq : xT = primalOpt f g lamT := by
    rw [hopt_all lamT (by rw [hlamT_eq]; norm_num), hlamT_eq]
    ext i; fin_cases i <;> simp [xT]; norm_num
  have hxT_safe : xT ∈ approxSafetySet gHatPrev 1 xPrev := by
    rw [mem_approxSafetySet_iff_norm, norm_sub_vec2_zero]
    norm_num [gHatPrev]
  have hxT_feas : xT ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]; simp only [g, show xT 0 = 71 / 64 from rfl]; norm_num
  have hgap_viol : epsC < lamT * (-g xT) := by
    dsimp only [epsC]
    rw [hlamT_eq]
    simp only [g, gHatPrev, show xT 0 = 71 / 64 from rfl]
    norm_num
  refine ⟨hf_sc, hf_sm, hg_conv, hg_sm, hg_lip, ⟨by norm_num, by simp [g]⟩, hxStar_feas,
    hxStar_min, hd_max, hcompl, hopt_all, hxPrev_eq, hucb, hlamT_eq, hxT_eq, hxT_safe, hxT_feas,
    le_rfl, hgap_viol⟩

end Erratum4

/-! ### 5. Unregularized smoothness constants in Lemma 27 (`main.tex:2430-2439`) -/

section Erratum5

/-- **Counterexample to Lemma 27 (`main.tex:2430-2439`) with unregularized smoothness
constants `M_f + λ M_g`**: on `EuclideanSpace ℝ (Fin 2)` with `f(x) = (1 / 200) * ‖x‖^2`
(`M_f = 1 / 100`), `g(x) = x₀ - 1 / 4` (`M_g = 0`, `L_g = 1`, Slater margin `1 / 4`, extended MFCQ
everywhere), `ρ_f = 1`, `ρ_g = 1`, and anchor `z = 0`, we have `regSlaterMargin g 1 0 = 3 / 4`,
every `lam ∈ Icc 0 (1 / 10)` lies in the feasibility and dual strong-concavity band
`-(regSlaterMargin g 1 0) / 2 ≤ regFun g 1 0 (primalOpt (regFun f 1 0) (regFun g 1 0) lam) ≤ 0`,
and the repaired regularized bound (`strongConvexOn_neg_dualFun_reg_Icc`) holds on `Icc 0 (1 / 10)`,
whereas the literal formula using unregularized `M_f + λ M_g` fails at the midpoint `lam = 1 / 20`.
-/
theorem erratum_nonconvex_mud_unregularized_smoothness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 200 : ℝ) * ‖x‖ ^ 2
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 100 : ℝ) • x
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 1 / 4
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    TauCeti.HasLipschitzGrad (1 / 100) f gf ∧
      TauCeti.HasLipschitzGrad 0 g gg ∧ HasLipschitzOn 1 g univ ∧
      HasSlaterPoint g 0 (1 / 4) ∧ HasExtendedMFCQ g gg (1 / 4) 1 ∧
      regSlaterMargin g 1 0 = 3 / 4 ∧
      (∀ lam ∈ Icc (0 : ℝ) (1 / 10),
        dualFun (regFun f 1 0) (regFun g 1 0) lam =
          -lam ^ 2 / (2 * (101 / 100 + lam)) - (1 / 4) * lam) ∧
      (∀ lam ∈ Icc (0 : ℝ) (1 / 10),
        primalOpt (regFun f 1 0) (regFun g 1 0) lam ∈ feasibleSet (regFun g 1 0) ∧
        -(regSlaterMargin g 1 0) / 2 ≤
          regFun g 1 0 (primalOpt (regFun f 1 0) (regFun g 1 0) lam)) ∧
      StrongConvexOn (Icc (0 : ℝ) (1 / 10))
        (regSlaterMargin g 1 0 * (1 - 0) / (32 * ((1 / 100 + 1) + (1 / 10) * (0 + 1))))
        (fun lam ↦ -dualFun (regFun f 1 0) (regFun g 1 0) lam) ∧
      ¬ StrongConvexOn (Icc (0 : ℝ) (1 / 10))
        (regSlaterMargin g 1 0 * (1 - 0) / (32 * (1 / 100 + (1 / 10) * 0)))
        (fun lam ↦ -dualFun (regFun f 1 0) (regFun g 1 0) lam) := by
  intro f gf g gg
  have hf_sm : TauCeti.HasLipschitzGrad (1 / 100) f gf := by
    have h := hasLipschitzGrad_scale_half_norm_sq (a := (1 / 100 : ℝ)) (by norm_num)
    simpa only [show (1 / 100 : ℝ) / 2 = 1 / 200 by norm_num] using h
  have hg_sm : TauCeti.HasLipschitzGrad 0 g gg := hasLipschitzGrad_affine_coord0 (1 / 4)
  have hg_lip : HasLipschitzOn 1 g univ := hasLipschitzOn_affine_coord0 (1 / 4)
  have hsl : HasSlaterPoint g 0 (1 / 4) := ⟨by norm_num, by simp [g]⟩
  have hmfcq : HasExtendedMFCQ g gg (1 / 4) 1 := hasExtendedMFCQ_affine_coord0 (1 / 4) (by norm_num)
  have hrg_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      regFun g 1 0 y = (y 0 + 1) ^ 2 / 2 + (y 1) ^ 2 / 2 - 3 / 4 := fun y ↦ by
    rw [regFun_apply, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [g, Real.norm_eq_abs, sq_abs]
    ring
  have hrg_min : IsMinOn (regFun g 1 0) univ (WithLp.toLp 2 ![(-1 : ℝ), 0]) := fun y _ ↦ by
    change regFun g 1 0 (WithLp.toLp 2 ![(-1 : ℝ), 0]) ≤ regFun g 1 0 y
    rw [hrg_eq y, hrg_eq (WithLp.toLp 2 ![(-1 : ℝ), 0])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (y 0 + 1), sq_nonneg (y 1)]
  have hβ_eq : regSlaterMargin g 1 0 = 3 / 4 := by
    have hmin_c := isMinOn_regConstrMin (M_g := 0) (ρ_g := 1) (gg := gg) 0 (by norm_num) hg_sm
    have h1 := hmin_c (mem_univ (WithLp.toLp 2 ![(-1 : ℝ), 0]))
    have h2 := hrg_min (mem_univ (regConstrMin g 1 0))
    have heq : regFun g 1 0 (regConstrMin g 1 0) = regFun g 1 0 (WithLp.toLp 2 ![(-1 : ℝ), 0]) :=
      le_antisymm h1 h2
    rw [regSlaterMargin_def, heq, hrg_eq]
    simp
  have hL_eq : ∀ (lam : ℝ) (y : EuclideanSpace ℝ (Fin 2)), 0 ≤ lam →
      lagrangian (regFun f 1 0) (regFun g 1 0) y lam =
        ((101 / 100 + lam) / 2) *
          ((y 0 + lam / (101 / 100 + lam)) ^ 2 + (y 1) ^ 2) -
          lam ^ 2 / (2 * (101 / 100 + lam)) - (1 / 4) * lam := fun lam y hlam ↦ by
    have hA : (101 / 100 : ℝ) + lam ≠ 0 := by linarith
    rw [lagrangian_apply, regFun_apply, regFun_apply, sub_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    dsimp only [f, g]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp [hA]
    ring
  have hmin_lam : ∀ lam : ℝ, 0 ≤ lam →
      IsMinOn (fun y ↦ lagrangian (regFun f 1 0) (regFun g 1 0) y lam) univ
        (WithLp.toLp 2 ![-lam / (101 / 100 + lam), 0]) := fun lam hlam y _ ↦ by
    change lagrangian (regFun f 1 0) (regFun g 1 0)
        (WithLp.toLp 2 ![-lam / (101 / 100 + lam), 0]) lam ≤
      lagrangian (regFun f 1 0) (regFun g 1 0) y lam
    rw [hL_eq lam y hlam, hL_eq lam _ hlam]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, neg_add_cancel]
    have hA : (0 : ℝ) ≤ (101 / 100 + lam) / 2 := by linarith
    nlinarith [sq_nonneg (y 0 + lam / (101 / 100 + lam)), sq_nonneg (y 1)]
  have hopt_lam : ∀ lam : ℝ, 0 ≤ lam →
      primalOpt (regFun f 1 0) (regFun g 1 0) lam =
        WithLp.toLp 2 ![-lam / (101 / 100 + lam), 0] := fun lam hlam ↦ by
    have hsc := strongConvexOn_regLagrangian (ρ_f := 1) (ρ_g := 1) 0 hlam hf_sm hg_sm
    have hsm := hasLipschitzGrad_regLagrangian (ρ_f := 1) (ρ_g := 1) 0 hlam zero_le_one zero_le_one
      hf_sm hg_sm
    exact primalOpt_eq_of_isMinOn (by linarith) hsc hsm.continuous (hmin_lam lam hlam)
  have hdual_eq : ∀ lam ∈ Icc (0 : ℝ) (1 / 10),
      dualFun (regFun f 1 0) (regFun g 1 0) lam =
        -lam ^ 2 / (2 * (101 / 100 + lam)) - (1 / 4) * lam := fun lam hlam ↦ by
    rw [dualFun_eq_of_isMinOn (hmin_lam lam hlam.1), hL_eq lam _ hlam.1]
    simp [neg_div]
  have hfeas_band : ∀ lam ∈ Icc (0 : ℝ) (1 / 10),
      primalOpt (regFun f 1 0) (regFun g 1 0) lam ∈ feasibleSet (regFun g 1 0) ∧
      -(regSlaterMargin g 1 0) / 2 ≤
        regFun g 1 0 (primalOpt (regFun f 1 0) (regFun g 1 0) lam) := fun lam hlam ↦ by
    rw [hopt_lam lam hlam.1, mem_feasibleSet_iff, hrg_eq, hβ_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set t : ℝ := lam / (101 / 100 + lam)
    have ht0 : 0 ≤ t := div_nonneg hlam.1 (by linarith [hlam.1])
    have ht_le : t ≤ 1 / 10 := (div_le_iff₀ (by linarith [hlam.1])).2 (by linarith [hlam.1, hlam.2])
    have hval : (-t + 1) ^ 2 / 2 + (0 : ℝ) ^ 2 / 2 - 3 / 4 = -1 / 4 - t + t ^ 2 / 2 := by ring
    rw [show -lam / (101 / 100 + lam) = -t by ring, hval]
    exact ⟨by nlinarith, by nlinarith⟩
  have hrepaired : StrongConvexOn (Icc (0 : ℝ) (1 / 10))
      (regSlaterMargin g 1 0 * (1 - 0) / (32 * ((1 / 100 + 1) + (1 / 10) * (0 + 1))))
      (fun lam ↦ -dualFun (regFun f 1 0) (regFun g 1 0) lam) :=
    strongConvexOn_neg_dualFun_reg_Icc (by norm_num) (by norm_num) hf_sm hg_sm
      (by rw [hβ_eq]; norm_num) le_rfl (by norm_num)
      (fun lam hlam ↦ (hfeas_band lam hlam).2) (fun lam hlam ↦ (hfeas_band lam hlam).1)
  have hnot_unreg : ¬ StrongConvexOn (Icc (0 : ℝ) (1 / 10))
      (regSlaterMargin g 1 0 * (1 - 0) / (32 * (1 / 100 + (1 / 10) * 0)))
      (fun lam ↦ -dualFun (regFun f 1 0) (regFun g 1 0) lam) := by
    intro hsc
    have hmid := hsc.2 (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 10))
      (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 10))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add] at hmid
    rw [show (1 / 2 : ℝ) * (1 / 10) = 1 / 20 by norm_num,
      hdual_eq (1 / 20) (by constructor <;> norm_num),
      hdual_eq 0 (by constructor <;> norm_num),
      hdual_eq (1 / 10) (by constructor <;> norm_num), hβ_eq, Real.norm_eq_abs] at hmid
    norm_num at hmid
  exact ⟨hf_sm, hg_sm, hg_lip, hsl, hmfcq, hβ_eq, hdual_eq, hfeas_band, hrepaired, hnot_unreg⟩

end Erratum5

/-! ### 6. First non-convex warm-start safety lemma (`main.tex:2525-2528, 2635`) -/

section Erratum6

/-- **Counterexample to the first non-convex warm-start safety lemma (`main.tex:2525-2528, 2635`)**:
on `EuclideanSpace ℝ (Fin 2)` with `f(x) = (1 / 20) * ‖x‖^2 - (51 / 10) * x₀` (`M_f = 1 / 10`),
`g(x) = x₀ - 3 / 2` (`M_g = 0`, `L_g = 1`, extended MFCQ everywhere), `ρ_f = ρ_g = 1` (`μ_g = 1`),
`xPrev2 = 0`, `xPrev = (1, 0)`, `lamPrev = 2`, and `ηPrev = 0`, `xPrev` is an exact minimizer of
`regLagrangian f g 1 1 xPrev2 · 2` with `regFun g 1 xPrev2 xPrev = 0` and `g xPrev = -1 / 2 < 0`.
The source multiplier `checkLam = 3` satisfies both `main.tex:2527` and `main.tex:2635` with
equality, yet `xTest = (7 / 4, 0)` achieves strict descent
`regLagrangian f g 1 1 xPrev xTest 3 < regLagrangian f g 1 1 xPrev xPrev 3` while violating
original feasibility (`g xTest = 1 / 4 > 0`). -/
theorem erratum_nonconvex_safety_first_lemma :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 20 : ℝ) * ‖x‖ ^ 2 - (51 / 10) * x 0
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (1 / 10 : ℝ) • x - WithLp.toLp 2 ![(51 / 10 : ℝ), 0]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 3 / 2
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let xPrev2 : EuclideanSpace ℝ (Fin 2) := 0
    let xPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let xTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(7 / 4 : ℝ), 0]
    let checkLam : ℝ := 3
    TauCeti.HasLipschitzGrad (1 / 10) f gf ∧
      TauCeti.HasLipschitzGrad 0 g gg ∧ HasLipschitzOn 1 g univ ∧
      HasSlaterPoint g 0 (3 / 2) ∧ HasExtendedMFCQ g gg 1 1 ∧
      xPrev ≠ xPrev2 ∧ regFun g 1 xPrev2 xPrev = 0 ∧ g xPrev < 0 ∧
      IsMinOn (fun y ↦ regLagrangian f g 1 1 xPrev2 y 2) univ xPrev ∧
      checkLam = 2 * (0 : ℝ) / (1 * ‖xPrev - xPrev2‖ ^ 2) + 1 / 1 + (2 - 1 / 1) * 2 ∧
      regLagrangian f g 1 1 xPrev xTest checkLam < regLagrangian f g 1 1 xPrev xPrev checkLam ∧
      g xTest = 1 / 4 ∧ xTest ∉ feasibleSet g := by
  intro f gf g gg xPrev2 xPrev xTest checkLam
  have hf_sm : TauCeti.HasLipschitzGrad (1 / 10) f gf := by
    have hq := hasLipschitzGrad_scale_half_norm_sq (a := (1 / 10 : ℝ)) (by norm_num)
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := hq.hasFDerivAt x
      have h2 := (hasFDerivAt_coord0 x).const_smul (51 / 10 : ℝ)
      refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      · ext v
        simp [gf, PiLp.inner_apply, Fin.sum_univ_two]
        ring
    · have hdiff : gf x - gf y = (1 / 10 : ℝ) • (x - y) := by
        dsimp only [gf]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hg_sm : TauCeti.HasLipschitzGrad 0 g gg := hasLipschitzGrad_affine_coord0 (3 / 2)
  have hg_lip : HasLipschitzOn 1 g univ := hasLipschitzOn_affine_coord0 (3 / 2)
  have hsl : HasSlaterPoint g 0 (3 / 2) := ⟨by norm_num, by simp [g]⟩
  have hmfcq : HasExtendedMFCQ g gg 1 1 := hasExtendedMFCQ_affine_coord0 (3 / 2) zero_lt_one
  have hne : xPrev ≠ xPrev2 := by
    intro h
    have h0 : xPrev 0 = xPrev2 0 := congrArg (fun v ↦ v 0) h
    have hp0 : xPrev 0 = 1 := rfl
    have hz0 : xPrev2 0 = 0 := rfl
    linarith
  have hnorm_prev : ‖xPrev - xPrev2‖ = 1 := by
    have h0 : xPrev2 = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> rfl
    rw [h0, norm_sub_vec2_zero]
    norm_num
  have hreg_prev : regFun g 1 xPrev2 xPrev = 0 := by
    rw [regFun_apply, hnorm_prev]
    simp only [g, show xPrev 0 = 1 from rfl]
    norm_num
  have hg_prev : g xPrev < 0 := by
    simp only [g, show xPrev 0 = 1 from rfl]; norm_num
  have hmin_prev : IsMinOn (fun y ↦ regLagrangian f g 1 1 xPrev2 y 2) univ xPrev := fun y _ ↦ by
    change regLagrangian f g 1 1 xPrev2 xPrev 2 ≤ regLagrangian f g 1 1 xPrev2 y 2
    simp only [regLagrangian_apply, xPrev2, sub_zero, f, g]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, show xPrev 0 = 1 from rfl, show xPrev 1 = 0 from rfl]
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
  have hlam_eq : checkLam = 2 * (0 : ℝ) / (1 * ‖xPrev - xPrev2‖ ^ 2) + 1 / 1 + (2 - 1 / 1) * 2 := by
    rw [hnorm_prev]; norm_num [checkLam]
  have hdesc : regLagrangian f g 1 1 xPrev xTest checkLam <
      regLagrangian f g 1 1 xPrev xPrev checkLam := by
    simp only [regLagrangian_apply, f, g, checkLam, sub_self, norm_zero]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, show xPrev 0 = 1 from rfl,
      show xPrev 1 = 0 from rfl, show xTest 0 = 7 / 4 from rfl, show xTest 1 = 0 from rfl]
    norm_num
  have hg_test : g xTest = 1 / 4 := by
    simp only [g, show xTest 0 = 7 / 4 from rfl]; norm_num
  have hnot_feas : xTest ∉ feasibleSet g := by
    rw [mem_feasibleSet_iff, hg_test]; norm_num
  exact ⟨hf_sm, hg_sm, hg_lip, hsl, hmfcq, hne, hreg_prev, hg_prev, hmin_prev, hlam_eq, hdesc,
    hg_test, hnot_feas⟩

end Erratum6

/-! ### 7. Second non-convex warm-start safety lemma (`main.tex:2641-2645`) -/

section Erratum7

/-- Globally `1/2`-smooth, globally `1`-Lipschitz `C^1` scalar profile used in
`erratum_nonconvex_safety_second_lemma`: `-(t^2)/4` on `[-2, 2]` and `-|t| + 1` outside. -/
def hSmooth (t : ℝ) : ℝ :=
  if |t| ≤ 2 then -(t ^ 2) / 4 else -|t| + 1

/-- Definitional formula for `Papers.arxiv_2505_09349.hSmooth`. -/
theorem hSmooth_def (t : ℝ) :
    hSmooth t = if |t| ≤ 2 then -(t ^ 2) / 4 else -|t| + 1 := by
  rw [hSmooth]

/-- Evaluation simplification for `Papers.arxiv_2505_09349.hSmooth`. -/
@[simp, grind =]
theorem hSmooth_apply (t : ℝ) :
    hSmooth t = if |t| ≤ 2 then -(t ^ 2) / 4 else -|t| + 1 := by
  rw [hSmooth]

/-- Exact global derivative `max (-1) (min 1 (-t / 2))` of `hSmooth`. -/
def hSmoothDeriv (t : ℝ) : ℝ :=
  max (-1) (min 1 (-t / 2))

/-- Definitional formula for `Papers.arxiv_2505_09349.hSmoothDeriv`. -/
theorem hSmoothDeriv_def (t : ℝ) :
    hSmoothDeriv t = max (-1) (min 1 (-t / 2)) := by
  rw [hSmoothDeriv]

/-- Evaluation simplification for `Papers.arxiv_2505_09349.hSmoothDeriv`. -/
@[simp, grind =]
theorem hSmoothDeriv_apply (t : ℝ) :
    hSmoothDeriv t = max (-1) (min 1 (-t / 2)) := by
  rw [hSmoothDeriv]

private lemma hSmooth_ge (t : ℝ) : -(t ^ 2) / 4 ≤ hSmooth t := by
  rw [hSmooth_apply]
  split_ifs with h
  · exact le_rfl
  · rw [← sq_abs t]
    nlinarith [sq_nonneg (|t| - 2)]

private lemma hSmooth_nonpos (t : ℝ) : hSmooth t ≤ 0 := by
  rw [hSmooth_apply]
  split_ifs with h
  · nlinarith [sq_nonneg t]
  · linarith [not_le.1 h]

private lemma abs_hSmoothDeriv_le_one (t : ℝ) : |hSmoothDeriv t| ≤ 1 := by
  rw [hSmoothDeriv_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_hSmoothDeriv_sub_le (s t : ℝ) :
    |hSmoothDeriv s - hSmoothDeriv t| ≤ (1 / 2 : ℝ) * |s - t| := by
  have hmax : ∀ a u v : ℝ, |max a u - max a v| ≤ |u - v| := fun a u v ↦ by
    rw [abs_le]
    rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]; exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [max_eq_right hu, max_eq_left hv]
      have := abs_le.1 (le_rfl : |u - v| ≤ |u - v|)
      constructor <;> linarith
    · rw [max_eq_left hu, max_eq_right hv]
      have := abs_le.1 (le_rfl : |u - v| ≤ |u - v|)
      constructor <;> linarith
    · rw [max_eq_left hu, max_eq_left hv, sub_self]; exact ⟨by linarith [abs_nonneg (u - v)],
        abs_nonneg _⟩
  have hmin : ∀ a u v : ℝ, |min a u - min a v| ≤ |u - v| := fun a u v ↦ by
    rw [abs_le]
    rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self]; exact ⟨by linarith [abs_nonneg (u - v)],
        abs_nonneg _⟩
    · rw [min_eq_left hu, min_eq_right hv]
      have := abs_le.1 (le_rfl : |u - v| ≤ |u - v|)
      constructor <;> linarith
    · rw [min_eq_right hu, min_eq_left hv]
      have := abs_le.1 (le_rfl : |u - v| ≤ |u - v|)
      constructor <;> linarith
    · rw [min_eq_right hu, min_eq_right hv]; exact ⟨neg_abs_le _, le_abs_self _⟩
  calc |hSmoothDeriv s - hSmoothDeriv t|
      ≤ |min 1 (-s / 2) - min 1 (-t / 2)| := hmax (-1) _ _
    _ ≤ |(-s / 2) - (-t / 2)| := hmin 1 _ _
    _ = (1 / 2 : ℝ) * |s - t| := by
        rw [show (-s / 2) - (-t / 2) = -(1 / 2 : ℝ) * (s - t) by ring, abs_mul, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma hasDerivAt_hSmooth (t : ℝ) : HasDerivAt hSmooth (hSmoothDeriv t) t := by
  rcases lt_trichotomy t (-2) with hlt_neg | rfl | hgt_neg
  · have hd : hSmoothDeriv t = 1 := by
      rw [hSmoothDeriv_apply, min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [hd]
    have hev : hSmooth =ᶠ[𝓝 t] fun s : ℝ ↦ s + 1 := by
      filter_upwards [Iio_mem_nhds hlt_neg] with s hs
      have hgt : 2 < |s| := by rw [abs_of_neg (by linarith [mem_Iio.1 hs])]; linarith [mem_Iio.1 hs]
      rw [hSmooth_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hgt.not_ge),
        abs_of_neg (by linarith [mem_Iio.1 hs])]
      ring
    exact ((hasDerivAt_id t).add_const (1 : ℝ)).congr_of_eventuallyEq hev
  · rw [show hSmoothDeriv (-2) = 1 by rw [hSmoothDeriv_apply]; norm_num]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (-2) (lt_min (by norm_num : (0 : ℝ) < 4)
      (mul_pos (by norm_num : (0 : ℝ) < 4) hε))] with s hs
    have hdist : |s - (-2)| < min 4 (4 * ε) := by simpa [Real.dist_eq] using hs
    have hs_le2 : s ≤ 2 := by linarith [(abs_lt.1 (hdist.trans_le (min_le_left _ _))).2]
    have hs_eps : |s - (-2)| < 4 * ε := hdist.trans_le (min_le_right _ _)
    rw [show hSmooth (-2) = -1 by rw [hSmooth_apply]; norm_num]
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_one]
    by_cases hs_ge : -2 ≤ s
    · have habs : |s| ≤ 2 := abs_le.2 ⟨hs_ge, hs_le2⟩
      rw [hSmooth_apply, ite_eq_left_iff.2 (fun h ↦ absurd habs h),
        show -(s ^ 2) / 4 - -1 - (s - -2) = -(1 / 4) * (s - -2) ^ 2 by ring,
        abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_pow, sq]
      nlinarith [abs_nonneg (s - -2)]
    · have hs_neg : s < 0 := by linarith [not_le.1 hs_ge]
      have hgt : 2 < |s| := by rw [abs_of_neg hs_neg]; linarith [not_le.1 hs_ge]
      rw [hSmooth_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hgt.not_ge), abs_of_neg hs_neg,
        show -(-s) + 1 - -1 - (s - -2) = 0 by ring, abs_zero]
      exact mul_nonneg hε.le (abs_nonneg _)
  · rcases lt_trichotomy t 2 with hlt_pos | rfl | hgt_pos
    · have hd : hSmoothDeriv t = -t / 2 := by
        rw [hSmoothDeriv_apply, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hd]
      have hev : hSmooth =ᶠ[𝓝 t] fun s : ℝ ↦ -(s ^ 2) / 4 := by
        filter_upwards [Ioo_mem_nhds hgt_neg hlt_pos] with s hs
        rw [hSmooth_apply, ite_eq_left_iff.2 (fun h ↦ absurd (abs_le.2 ⟨hs.1.le, hs.2.le⟩) h)]
      have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 4) (-t / 2) t := by
        refine ((((hasDerivAt_id t).pow 2).neg).div_const 4).congr_deriv ?_
        simp only [Nat.cast_ofNat, id_eq]
        ring
      exact hsq.congr_of_eventuallyEq hev
    · rw [show hSmoothDeriv 2 = -1 by rw [hSmoothDeriv_apply]; norm_num]
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds 2 (lt_min (by norm_num : (0 : ℝ) < 4)
        (mul_pos (by norm_num : (0 : ℝ) < 4) hε))] with s hs
      have hdist : |s - 2| < min 4 (4 * ε) := by simpa [Real.dist_eq] using hs
      have hs_ge2 : -2 ≤ s := by linarith [(abs_lt.1 (hdist.trans_le (min_le_left _ _))).1]
      have hs_eps : |s - 2| < 4 * ε := hdist.trans_le (min_le_right _ _)
      rw [show hSmooth 2 = -1 by rw [hSmooth_apply]; norm_num]
      simp only [Real.norm_eq_abs, smul_eq_mul]
      by_cases hs_le : s ≤ 2
      · have habs : |s| ≤ 2 := abs_le.2 ⟨hs_ge2, hs_le⟩
        rw [hSmooth_apply, ite_eq_left_iff.2 (fun h ↦ absurd habs h),
          show -(s ^ 2) / 4 - -1 - (s - 2) * -1 = -(1 / 4) * (s - 2) ^ 2 by ring,
          abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_pow, sq]
        nlinarith [abs_nonneg (s - 2)]
      · have hs_pos : 0 < s := by linarith [not_le.1 hs_le]
        have hgt : 2 < |s| := by rw [abs_of_pos hs_pos]; linarith [not_le.1 hs_le]
        rw [hSmooth_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hgt.not_ge), abs_of_pos hs_pos,
          show -s + 1 - -1 - (s - 2) * -1 = 0 by ring, abs_zero]
        exact mul_nonneg hε.le (abs_nonneg _)
    · have hd : hSmoothDeriv t = -1 := by
        rw [hSmoothDeriv_apply, min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hd]
      have hev : hSmooth =ᶠ[𝓝 t] fun s : ℝ ↦ -s + 1 := by
        filter_upwards [Ioi_mem_nhds hgt_pos] with s hs
        have hgt : 2 < |s| := by
          rw [abs_of_pos (by linarith [mem_Ioi.1 hs])]; linarith [mem_Ioi.1 hs]
        rw [hSmooth_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hgt.not_ge),
          abs_of_pos (by linarith [mem_Ioi.1 hs])]
      exact (((hasDerivAt_id t).neg).add_const (1 : ℝ)).congr_of_eventuallyEq hev

/-- **Counterexample to the second non-convex warm-start safety lemma (`main.tex:2641-2645`)**:
on `EuclideanSpace ℝ (Fin 2)` with `f(x) = -(x₀ - 1)^2 / 4 - x₀` (`M_f = 1 / 2`),
`g(x) = hSmooth (x₀ - 1) - 1 / 2` (`M_g = 1 / 2`, `L_g = 1`, Slater point `(1, 0)` with margin
`1 / 2`, extended MFCQ with `θ = 1 / 4`, `l = 1`), `ρ_f = ρ_g = 1` (`μ_f = ρ_f / 2 = 1 / 2`,
`μ_g = ρ_g / 2 = 1 / 2`), `xPrev2 = 0`, `xPrev = (1, 0)`, `lamPrev = 0`, `ηPrev = 0`,
`checkEta = 1 / 2`, and `checkLam = 2`, the source multiplier formula holds with equality,
`xStarCheck = (5 / 3, 0)` globally minimizes `regLagrangian f g 1 1 xPrev · 2`, and
`xCheck = (37 / 15, 0)` has suboptimality `12 / 25 ≤ 1 / 2 = checkEta`, yet
`regFun g 1 xPrev xCheck = 17 / 450 > 0` (violating regularized feasibility). -/
theorem erratum_nonconvex_safety_second_lemma :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0 - 1) ^ 2 / 4 - x 0
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-(x 0 - 1) / 2 - 1, 0]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hSmooth (x 0 - 1) - 1 / 2
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![hSmoothDeriv (x 0 - 1), 0]
    let xPrev2 : EuclideanSpace ℝ (Fin 2) := 0
    let xPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let xStarCheck : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(5 / 3 : ℝ), 0]
    let xCheck : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(37 / 15 : ℝ), 0]
    let checkEta : ℝ := 1 / 2
    let checkLam : ℝ := 2
    TauCeti.HasLipschitzGrad (1 / 2) f gf ∧
      TauCeti.HasLipschitzGrad (1 / 2) g gg ∧ HasLipschitzOn 1 g univ ∧
      HasSlaterPoint g xPrev (1 / 2) ∧ HasExtendedMFCQ g gg (1 / 4) 1 ∧
      regFun g 1 xPrev2 xPrev = 0 ∧ g xPrev = -1 / 2 ∧
      IsMinOn (fun y ↦ regLagrangian f g 1 1 xPrev2 y 0) univ xPrev ∧
      checkLam = (0 : ℝ) / (-g xPrev) + checkEta / (-g xPrev) + 1 / 1 + 2 * 0 ∧
      IsMinOn (fun y ↦ regLagrangian f g 1 1 xPrev y checkLam) univ xStarCheck ∧
      regLagrangian f g 1 1 xPrev xCheck checkLam -
        regLagrangian f g 1 1 xPrev xStarCheck checkLam = 12 / 25 ∧
      regLagrangian f g 1 1 xPrev xCheck checkLam -
        regLagrangian f g 1 1 xPrev xStarCheck checkLam ≤ checkEta ∧
      regFun g 1 xPrev xCheck = 17 / 450 ∧
      0 < regFun g 1 xPrev xCheck := by
  intro f gf g gg xPrev2 xPrev xStarCheck xCheck checkEta checkLam
  have hnorm_x0 : ∀ x y : EuclideanSpace ℝ (Fin 2), |x 0 - y 0| ≤ ‖x - y‖ := fun x y ↦ by
    have h := (hasLipschitzOn_affine_coord0 0).2 x (mem_univ x) y (mem_univ y)
    simpa using h
  have hf_sm : TauCeti.HasLipschitzGrad (1 / 2) f gf := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hc := (hasFDerivAt_coord0 x).sub_const (1 : ℝ)
      have hsq := ((hc.fun_mul hc).neg.const_smul (1 / 4 : ℝ)).sub (hasFDerivAt_coord0 x)
      refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · simp only [f, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      · ext v
        simp [gf, PiLp.inner_apply, Fin.sum_univ_two]
        ring
    · rw [norm_sub_vec2_zero, show -(x 0 - 1) / 2 - 1 - (-(y 0 - 1) / 2 - 1) =
        -(1 / 2 : ℝ) * (x 0 - y 0) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hnorm_x0 x y) (by norm_num)
  have hg_sm : TauCeti.HasLipschitzGrad (1 / 2) g gg := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hcomp := ((hasDerivAt_hSmooth (x 0 - 1)).hasFDerivAt.comp x
        ((hasFDerivAt_coord0 x).sub_const (1 : ℝ))).sub_const (1 / 2 : ℝ)
      refine hcomp.congr_fderiv ?_
      ext v
      simp [gg, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [norm_sub_vec2_zero]
      exact (abs_hSmoothDeriv_sub_le (x 0 - 1) (y 0 - 1)).trans (by
        rw [show x 0 - 1 - (y 0 - 1) = x 0 - y 0 by ring]
        exact mul_le_mul_of_nonneg_left (hnorm_x0 x y) (by norm_num))
  have hg_lip : HasLipschitzOn 1 g univ := by
    refine hasLipschitzOn_univ_of_bounded_grad zero_le_one hg_sm.hasFDerivAt fun x ↦ ?_
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      ext i; fin_cases i <;> rfl
    have h := norm_sub_vec2_zero (hSmoothDeriv (x 0 - 1)) 0
    rw [← h0, sub_zero, sub_zero] at h
    rw [show gg x = WithLp.toLp 2 ![hSmoothDeriv (x 0 - 1), 0] from rfl, h]
    exact abs_hSmoothDeriv_le_one _
  have hgxPrev : g xPrev = -1 / 2 := by
    simp only [g, show xPrev 0 = 1 from rfl, sub_self, hSmooth_apply]; norm_num
  have hsl : HasSlaterPoint g xPrev (1 / 2) := ⟨by norm_num, by linarith [hgxPrev]⟩
  have hmfcq : HasExtendedMFCQ g gg (1 / 4) 1 := by
    refine ⟨by norm_num, zero_lt_one, fun x _ hxlo ↦ ?_⟩
    exfalso
    have hle : g x ≤ -1 / 2 := by
      dsimp only [g]
      linarith [hSmooth_nonpos (x 0 - 1)]
    linarith
  have hreg_prev : regFun g 1 xPrev2 xPrev = 0 := by
    have h0 : xPrev2 = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> rfl
    rw [regFun_apply, hgxPrev, h0, norm_sub_vec2_zero]
    norm_num
  have hmin_prev : IsMinOn (fun y ↦ regLagrangian f g 1 1 xPrev2 y 0) univ xPrev := fun y _ ↦ by
    change regLagrangian f g 1 1 xPrev2 xPrev 0 ≤ regLagrangian f g 1 1 xPrev2 y 0
    simp only [regLagrangian_apply, zero_mul, add_zero, xPrev2, sub_zero, f]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, show xPrev 0 = 1 from rfl, show xPrev 1 = 0 from rfl]
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
  have hlam_eq : checkLam = (0 : ℝ) / (-g xPrev) + checkEta / (-g xPrev) + 1 / 1 + 2 * 0 := by
    rw [hgxPrev]; norm_num [checkLam, checkEta]
  have hmin_star : IsMinOn (fun y ↦ regLagrangian f g 1 1 xPrev y checkLam) univ xStarCheck := by
    intro y _
    change regLagrangian f g 1 1 xPrev xStarCheck checkLam ≤
      regLagrangian f g 1 1 xPrev y checkLam
    simp only [regLagrangian_apply, f, g, checkLam]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, show xPrev 0 = 1 from rfl,
      show xPrev 1 = 0 from rfl, show xStarCheck 0 = 5 / 3 from rfl,
      show xStarCheck 1 = 0 from rfl]
    have hhs_star : hSmooth (5 / 3 - 1) = -1 / 9 := by
      rw [hSmooth_apply]; norm_num
    rw [hhs_star]
    have hge := hSmooth_ge (y 0 - 1)
    nlinarith [sq_nonneg (y 0 - 5 / 3), sq_nonneg (y 1)]
  have hsub_val : regLagrangian f g 1 1 xPrev xCheck checkLam -
      regLagrangian f g 1 1 xPrev xStarCheck checkLam = 12 / 25 := by
    simp only [regLagrangian_apply, f, g, checkLam]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, show xPrev 0 = 1 from rfl,
      show xPrev 1 = 0 from rfl, show xStarCheck 0 = 5 / 3 from rfl,
      show xStarCheck 1 = 0 from rfl, show xCheck 0 = 37 / 15 from rfl,
      show xCheck 1 = 0 from rfl]
    have h1 : hSmooth (37 / 15 - 1) = -121 / 225 := by
      rw [hSmooth_apply]; norm_num
    have h2 : hSmooth (5 / 3 - 1) = -1 / 9 := by
      rw [hSmooth_apply]; norm_num
    rw [h1, h2]
    norm_num
  have hreg_check : regFun g 1 xPrev xCheck = 17 / 450 := by
    rw [regFun_apply, norm_sub_vec2_zero]
    simp only [g, show xCheck 0 = 37 / 15 from rfl]
    have h1 : hSmooth (37 / 15 - 1) = -121 / 225 := by
      rw [hSmooth_apply]; norm_num
    rw [h1]
    norm_num
  refine ⟨hf_sm, hg_sm, hg_lip, hsl, hmfcq, hreg_prev, hgxPrev, hmin_prev, hlam_eq, hmin_star,
    hsub_val, by rw [hsub_val]; norm_num [checkEta], hreg_check, by rw [hreg_check]; norm_num⟩

end Erratum7

/-! ### 8. Inner SGD sample complexity `1 / (μ_f^2 ε^2)` and convex `Ω(1 / ε^5)` scaling
(`main.tex:1261, 1303, 2224`) -/

section Erratum8

private lemma integral_rademacher_bool (σHat : ℝ) :
    ∫ b : Bool, (if b then σHat else -σHat) ∂
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) = 0 := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp
  ring

private lemma integral_rademacher_coord (N : ℕ) (σHat : ℝ) (i : Fin N) :
    ∫ ω : Fin N → Bool, (if ω i then σHat else -σHat) ∂
      (Measure.pi fun _ : Fin N ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) = 0 := by
  let g : Fin N → Bool → ℝ := fun k b ↦ if k = i then (if b then σHat else -σHat) else 1
  have hprod : ∀ ω : Fin N → Bool,
      (if ω i then σHat else -σHat) = ∏ k : Fin N, g k (ω k) := by
    intro ω
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro k _ hki
      simp [g, hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hprod]
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simpa [g] using integral_rademacher_bool σHat

private lemma integral_rademacher_mul_ne (N : ℕ) (σHat : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∫ ω : Fin N → Bool,
      (if ω i then σHat else -σHat) * (if ω j then σHat else -σHat) ∂
      (Measure.pi fun _ : Fin N ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) = 0 := by
  let g : Fin N → Bool → ℝ :=
    fun k b ↦ if k = i then (if b then σHat else -σHat)
      else if k = j then (if b then σHat else -σHat) else 1
  have hprod : ∀ ω : Fin N → Bool,
      (if ω i then σHat else -σHat) * (if ω j then σHat else -σHat) =
        ∏ k : Fin N, g k (ω k) := by
    intro ω
    have h1 : ∏ k : Fin N, g k (ω k) =
        g i (ω i) * ∏ k ∈ Finset.univ.erase i, g k (ω k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ g k (ω k)) (Finset.mem_univ i)).symm
    have h2 : ∏ k ∈ Finset.univ.erase i, g k (ω k) = g j (ω j) := by
      rw [Finset.prod_eq_single j]
      · intro k hk hkj
        have hki : k ≠ i := (Finset.mem_erase.1 hk).1
        simp [g, hki, hkj]
      · intro hj
        exact absurd (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩) hj
    rw [h1, h2]
    simp [g, hij.symm]
  simp_rw [hprod]
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simpa [g] using integral_rademacher_bool σHat

private lemma integral_rademacher_sum_sq (N : ℕ) (σHat : ℝ) :
    ∫ ω : Fin N → Bool, (∑ i : Fin N, (if ω i then σHat else -σHat)) ^ 2 ∂
      (Measure.pi fun _ : Fin N ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) =
      (N : ℝ) * σHat ^ 2 := by
  let μ0 : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let μPi : Measure (Fin N → Bool) := Measure.pi fun _ : Fin N ↦ μ0
  have hsq : ∀ ω : Fin N → Bool,
      (∑ i : Fin N, (if ω i then σHat else -σHat)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N,
          (if ω i then σHat else -σHat) * (if ω j then σHat else -σHat) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ i : Fin N,
      ∫ ω : Fin N → Bool,
        (∑ j : Fin N, (if ω i then σHat else -σHat) * (if ω j then σHat else -σHat)) ∂μPi =
        σHat ^ 2 := by
    intro i
    rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    rw [Finset.sum_eq_single i]
    · have hdiag : ∀ ω : Fin N → Bool,
          (if ω i then σHat else -σHat) * (if ω i then σHat else -σHat) = σHat ^ 2 := by
        intro ω
        cases ω i <;> simp [sq]
      simp_rw [hdiag]
      simp [μPi, μ0]
    · intro j _ hji
      exact integral_rademacher_mul_ne N σHat hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  change ∑ i : Fin N,
      ∫ ω : Fin N → Bool,
        (∑ j : Fin N, (if ω i then σHat else -σHat) * (if ω j then σHat else -σHat)) ∂μPi =
      (N : ℝ) * σHat ^ 2
  simp_rw [hterm]
  simp

private lemma scsaDualStep_iter_lower_bound {μ_f B lamStar checkLam : ℝ} {T : ℕ}
    {lam gHat : ℕ → ℝ} (hμ : 0 < μ_f) (hB : 0 < B)
    (hstart : lam 1 = checkLam)
    (hstep : ∀ t, 1 ≤ t → t ≤ T → lam (t + 1) = scsaDualStep μ_f 1 (lam t) (gHat t))
    (hgHat : ∀ t, 1 ≤ t → t ≤ T → -gHat t ≤ B)
    (hend : lam (T + 1) ≤ lamStar) :
    8 * (checkLam - lamStar) / (μ_f * B) ≤ (T : ℝ) := by
  have htel : ∀ k, k ≤ T → lam 1 - lam (k + 1) ≤ (k : ℝ) * (μ_f * B / 8) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have hst := hstep (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk
      have hdec := sub_scsaDualStep_le μ_f 1 (lam (k + 1)) (gHat (k + 1))
      rw [← hst] at hdec
      have hgb := hgHat (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk
      have h1 : (μ_f / (8 * (1 : ℝ) ^ 2)) * (-gHat (k + 1)) ≤
          (μ_f / (8 * (1 : ℝ) ^ 2)) * B :=
        mul_le_mul_of_nonneg_left hgb (by positivity)
      push_cast
      linarith
  have hT := htel T le_rfl
  rw [hstart] at hT
  have hdiff : checkLam - lamStar ≤ (T : ℝ) * (μ_f * B / 8) := by linarith
  rw [div_le_iff₀ (mul_pos hμ hB)]
  linarith

private lemma strongConvexOn_scale_half_norm_sq {μ_f : ℝ} (hμ : 0 ≤ μ_f) :
    StrongConvexOn univ μ_f (fun x : EuclideanSpace ℝ (Fin 2) ↦ (μ_f / 2) * ‖x‖ ^ 2) := by
  have h1 := strongConvexOn_half_norm_sub_sq 0
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := h1.2 hx hy ha hb hab
  simp only [sub_zero, smul_eq_mul] at h2 ⊢
  have hmul := mul_le_mul_of_nonneg_left h2 hμ
  linarith

/-- **Counterexample to the SGD sample-complexity scaling of Corollary 14 (`main.tex:1261`) and
Theorem 15 (`main.tex:1303, 2224`)**: on `EuclideanSpace ℝ (Fin 2)` with strongly convex objective
`f_μ(x) = (μ_f / 2) * ‖x‖^2`, affine constraint `g(x) = x₀ - 2` (`M_g = 0`, `L_g = 1`, Slater
point `0` with margin `2`), and `N ≥ 1` i.i.d. uniform Rademacher gradient-noise vectors
`ξ_i(ω) = (±σHat) • e₀` under `μPi = Measure.pi (fun _ : Fin N ↦ Ber(true, false, 1/2))`:
1. The empirical-average estimator `xBar(ω) = -(1 / (μ_f * N)) • ∑ i, ξ_i(ω)` (which coincides
   with `N`-step SGD from `x_0 = 0` with step sizes `γ_k = 1 / (μ_f * (k + 1))`) has exact
   expected excess risk `∫ ω, (f_μ (xBar ω) - f_μ 0) ∂μPi = σHat ^ 2 / (2 * μ_f * N)`. Hence
   reaching SCSA's intermediate inner accuracy `η = μ_f * ε ^ 2 / (128 * 1 ^ 2)` holds if and only
   if `N ≥ 64 * σHat ^ 2 / (μ_f ^ 2 * ε ^ 2)`, which for every constant `C > 0` strictly exceeds
   Corollary 14's `C * (L + σHat) ^ 2 / (μ_f * ε ^ 2)` for sufficiently small `μ_f > 0`.
2. Under Algorithm 2's regularization `μ_f = ε / R ^ 2`, each inner round requires
   `N ≥ 64 * R ^ 4 * σHat ^ 2 / ε ^ 4`, while any SCSA dual trajectory `scsaDualStep (ε / R^2) 1`
   with `0 < -gHat_t ≤ B` moving from `lam 1 = checkLam` to `lam (T + 1) ≤ lamStar` requires
   `T ≥ 8 * R ^ 2 * (checkLam - lamStar) / (ε * B)` outer steps, giving total sample complexity
   `T * N ≥ 512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * ε ^ 5)` — strictly exceeding
   `C / ε ^ 4` for every `C > 0` and all sufficiently small `ε > 0`. -/
theorem erratum_sgd_sample_complexity_mu_sq_and_convex_eps_five :
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let μ0 : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    (∀ (μ_f σHat ε : ℝ) (N : ℕ), 0 < μ_f → 0 < σHat → 0 < ε → 1 ≤ N →
      let f_μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (μ_f / 2) * ‖x‖ ^ 2
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 2
      let μPi : Measure (Fin N → Bool) := Measure.pi fun _ : Fin N ↦ μ0
      let ξ : Fin N → (Fin N → Bool) → EuclideanSpace ℝ (Fin 2) :=
        fun i ω ↦ (if ω i then σHat else -σHat) • e0
      let xBar : (Fin N → Bool) → EuclideanSpace ℝ (Fin 2) :=
        fun ω ↦ -(1 / (μ_f * (N : ℝ))) • ∑ i : Fin N, ξ i ω
      StrongConvexOn univ μ_f f_μ ∧
        TauCeti.HasLipschitzGrad μ_f f_μ (fun x ↦ μ_f • x) ∧
        ConvexOn ℝ univ g ∧
        TauCeti.HasLipschitzGrad 0 g (fun _ ↦ e0) ∧
        HasLipschitzOn 1 g (feasibleSet g) ∧
        HasSlaterPoint g 0 2 ∧
        IsMinOn f_μ univ 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet g ∧
        IsProbabilityMeasure μPi ∧
        (∀ i : Fin N, ∫ ω, ξ i ω ∂μPi = 0) ∧
        (∀ i : Fin N, ∫ ω, ‖ξ i ω‖ ^ 2 ∂μPi = σHat ^ 2) ∧
        (∫ ω, (f_μ (xBar ω) - f_μ 0) ∂μPi = σHat ^ 2 / (2 * μ_f * (N : ℝ))) ∧
        ((∫ ω, (f_μ (xBar ω) - f_μ 0) ∂μPi ≤ μ_f * ε ^ 2 / (128 * (1 : ℝ) ^ 2)) ↔
          64 * σHat ^ 2 / (μ_f ^ 2 * ε ^ 2) ≤ (N : ℝ))) ∧
    (∀ (ε σHat L C : ℝ), 0 < ε → 0 < σHat → 0 ≤ L → 0 < C →
      ∃ μ_f : ℝ, 0 < μ_f ∧
        C * ((L + σHat) ^ 2 / (μ_f * ε ^ 2)) < 64 * σHat ^ 2 / (μ_f ^ 2 * ε ^ 2)) ∧
    (∀ (R ε σHat B lamStar checkLam : ℝ) (N T : ℕ) (lam gHat : ℕ → ℝ),
      0 < R → 0 < ε → 0 < σHat → 0 < B → lamStar < checkLam → 1 ≤ N →
      lam 1 = checkLam →
      (∀ t, 1 ≤ t → t ≤ T → lam (t + 1) = scsaDualStep (ε / R ^ 2) 1 (lam t) (gHat t)) →
      (∀ t, 1 ≤ t → t ≤ T → 0 < -gHat t ∧ -gHat t ≤ B) →
      lam (T + 1) ≤ lamStar →
      (∫ ω : Fin N → Bool,
        (((ε / R ^ 2) / 2) *
          ‖-(1 / ((ε / R ^ 2) * (N : ℝ))) •
            ∑ i : Fin N, (if ω i then σHat else -σHat) • e0‖ ^ 2) ∂
          (Measure.pi fun _ : Fin N ↦ μ0) ≤ (ε / R ^ 2) * ε ^ 2 / (128 * (1 : ℝ) ^ 2)) →
      64 * R ^ 4 * σHat ^ 2 / ε ^ 4 ≤ (N : ℝ) ∧
        8 * R ^ 2 * (checkLam - lamStar) / (ε * B) ≤ (T : ℝ) ∧
        512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * ε ^ 5) ≤ (T : ℝ) * (N : ℝ)) ∧
    (∀ (R σHat B lamStar checkLam C : ℝ),
      0 < R → 0 < σHat → 0 < B → lamStar < checkLam → 0 < C →
      ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
        C / ε ^ 4 < 512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * ε ^ 5)) := by
  intro e0 μ0
  have hpart1 : ∀ (μ_f σHat ε : ℝ) (N : ℕ), 0 < μ_f → 0 < σHat → 0 < ε → 1 ≤ N →
      let f_μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (μ_f / 2) * ‖x‖ ^ 2
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 2
      let μPi : Measure (Fin N → Bool) := Measure.pi fun _ : Fin N ↦ μ0
      let ξ : Fin N → (Fin N → Bool) → EuclideanSpace ℝ (Fin 2) :=
        fun i ω ↦ (if ω i then σHat else -σHat) • e0
      let xBar : (Fin N → Bool) → EuclideanSpace ℝ (Fin 2) :=
        fun ω ↦ -(1 / (μ_f * (N : ℝ))) • ∑ i : Fin N, ξ i ω
      StrongConvexOn univ μ_f f_μ ∧
        TauCeti.HasLipschitzGrad μ_f f_μ (fun x ↦ μ_f • x) ∧
        ConvexOn ℝ univ g ∧
        TauCeti.HasLipschitzGrad 0 g (fun _ ↦ e0) ∧
        HasLipschitzOn 1 g (feasibleSet g) ∧
        HasSlaterPoint g 0 2 ∧
        IsMinOn f_μ univ 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet g ∧
        IsProbabilityMeasure μPi ∧
        (∀ i : Fin N, ∫ ω, ξ i ω ∂μPi = 0) ∧
        (∀ i : Fin N, ∫ ω, ‖ξ i ω‖ ^ 2 ∂μPi = σHat ^ 2) ∧
        (∫ ω, (f_μ (xBar ω) - f_μ 0) ∂μPi = σHat ^ 2 / (2 * μ_f * (N : ℝ))) ∧
        ((∫ ω, (f_μ (xBar ω) - f_μ 0) ∂μPi ≤ μ_f * ε ^ 2 / (128 * (1 : ℝ) ^ 2)) ↔
          64 * σHat ^ 2 / (μ_f ^ 2 * ε ^ 2) ≤ (N : ℝ)) := by
    intro μ_f σHat ε N hμ hσ hε hN f_μ g μPi ξ xBar
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hsc : StrongConvexOn univ μ_f f_μ := strongConvexOn_scale_half_norm_sq hμ.le
    have hsm : TauCeti.HasLipschitzGrad μ_f f_μ (fun x ↦ μ_f • x) :=
      hasLipschitzGrad_scale_half_norm_sq hμ.le
    have hgc : ConvexOn ℝ univ g := convexOn_affine_coord0 2
    have hgs : TauCeti.HasLipschitzGrad 0 g (fun _ ↦ e0) := hasLipschitzGrad_affine_coord0 2
    have hgl : HasLipschitzOn 1 g (feasibleSet g) :=
      (hasLipschitzOn_affine_coord0 2).subset (subset_univ _)
    have hsl : HasSlaterPoint g 0 2 :=
      ⟨by norm_num, by change (0 : EuclideanSpace ℝ (Fin 2)) 0 - 2 ≤ -2; norm_num⟩
    have hmin : IsMinOn f_μ univ 0 := fun x _ ↦ by
      change (μ_f / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (μ_f / 2) * ‖x‖ ^ 2
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    have hfeas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet g := by
      change (0 : EuclideanSpace ℝ (Fin 2)) 0 - 2 ≤ 0
      norm_num
    have hprob : IsProbabilityMeasure μPi := inferInstance
    have he0 : ‖e0‖ = 1 := norm_e0
    have hmean : ∀ i : Fin N, ∫ ω, ξ i ω ∂μPi = 0 := fun i ↦ by
      change ∫ ω, (if ω i then σHat else -σHat) • e0 ∂μPi = 0
      rw [integral_smul_const, integral_rademacher_coord N σHat i, zero_smul]
    have hvar : ∀ i : Fin N, ∫ ω, ‖ξ i ω‖ ^ 2 ∂μPi = σHat ^ 2 := fun i ↦ by
      have hpt : ∀ ω : Fin N → Bool, ‖ξ i ω‖ ^ 2 = σHat ^ 2 := fun ω ↦ by
        simp only [ξ, norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs]
        cases ω i <;> simp
      simp_rw [hpt]
      simp [μPi, μ0]
    have hexcess : ∫ ω, (f_μ (xBar ω) - f_μ 0) ∂μPi = σHat ^ 2 / (2 * μ_f * (N : ℝ)) := by
      have hpt : ∀ ω : Fin N → Bool,
          f_μ (xBar ω) - f_μ 0 =
            (1 / (2 * μ_f * (N : ℝ) ^ 2)) *
              (∑ i : Fin N, (if ω i then σHat else -σHat)) ^ 2 := fun ω ↦ by
        have hsum : ∑ i : Fin N, ξ i ω =
            (∑ i : Fin N, (if ω i then σHat else -σHat)) • e0 := by
          simp only [ξ, Finset.sum_smul]
        have hxBar : xBar ω =
            (-(1 / (μ_f * (N : ℝ))) * ∑ i : Fin N, (if ω i then σHat else -σHat)) • e0 := by
          simp only [xBar, hsum, smul_smul]
        simp only [f_μ, hxBar, norm_smul, he0, mul_one, Real.norm_eq_abs, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, sq_abs]
        field_simp [hμ.ne', hNpos.ne']
      simp_rw [hpt]
      rw [MeasureTheory.integral_const_mul, integral_rademacher_sum_sq N σHat]
      field_simp [hμ.ne', hNpos.ne']
    have hiff : (∫ ω, (f_μ (xBar ω) - f_μ 0) ∂μPi ≤ μ_f * ε ^ 2 / (128 * (1 : ℝ) ^ 2)) ↔
        64 * σHat ^ 2 / (μ_f ^ 2 * ε ^ 2) ≤ (N : ℝ) := by
      rw [hexcess, div_le_div_iff₀ (by positivity) (by positivity),
        div_le_iff₀ (by positivity)]
      constructor <;> intro h <;> nlinarith
    exact ⟨hsc, hsm, hgc, hgs, hgl, hsl, hmin, hfeas, hprob, hmean, hvar, hexcess, hiff⟩
  have hpart1_scale : ∀ (ε σHat L C : ℝ), 0 < ε → 0 < σHat → 0 ≤ L → 0 < C →
      ∃ μ_f : ℝ, 0 < μ_f ∧
        C * ((L + σHat) ^ 2 / (μ_f * ε ^ 2)) < 64 * σHat ^ 2 / (μ_f ^ 2 * ε ^ 2) := by
    intro ε σHat L C hε hσ hL hC
    have hLs : 0 < L + σHat := by linarith
    refine ⟨32 * σHat ^ 2 / (C * (L + σHat) ^ 2), by positivity, ?_⟩
    set μ_f : ℝ := 32 * σHat ^ 2 / (C * (L + σHat) ^ 2)
    have hμ : 0 < μ_f := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : C * (L + σHat) ^ 2 * μ_f = 32 * σHat ^ 2 := by
      dsimp only [μ_f]
      field_simp [hC.ne', hLs.ne']
    have hpos : 0 < μ_f * ε ^ 2 := by positivity
    nlinarith [sq_pos_of_pos hσ]
  have hpart2_traj : ∀ (R ε σHat B lamStar checkLam : ℝ) (N T : ℕ) (lam gHat : ℕ → ℝ),
      0 < R → 0 < ε → 0 < σHat → 0 < B → lamStar < checkLam → 1 ≤ N →
      lam 1 = checkLam →
      (∀ t, 1 ≤ t → t ≤ T → lam (t + 1) = scsaDualStep (ε / R ^ 2) 1 (lam t) (gHat t)) →
      (∀ t, 1 ≤ t → t ≤ T → 0 < -gHat t ∧ -gHat t ≤ B) →
      lam (T + 1) ≤ lamStar →
      (∫ ω : Fin N → Bool,
        (((ε / R ^ 2) / 2) *
          ‖-(1 / ((ε / R ^ 2) * (N : ℝ))) •
            ∑ i : Fin N, (if ω i then σHat else -σHat) • e0‖ ^ 2) ∂
          (Measure.pi fun _ : Fin N ↦ μ0) ≤ (ε / R ^ 2) * ε ^ 2 / (128 * (1 : ℝ) ^ 2)) →
      64 * R ^ 4 * σHat ^ 2 / ε ^ 4 ≤ (N : ℝ) ∧
        8 * R ^ 2 * (checkLam - lamStar) / (ε * B) ≤ (T : ℝ) ∧
        512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * ε ^ 5) ≤ (T : ℝ) * (N : ℝ) := by
    intro R ε σHat B lamStar checkLam N T lam gHat hR hε hσ hB hgap hN hstart hstep hgHat hend hacc
    have hμ : 0 < ε / R ^ 2 := by positivity
    have h1 := (hpart1 (ε / R ^ 2) σHat ε N hμ hσ hε hN).2.2.2.2.2.2.2.2.2.2.2.2
    have hacc' :
        ∫ ω : Fin N → Bool,
          (((ε / R ^ 2) / 2) *
            ‖-(1 / ((ε / R ^ 2) * (N : ℝ))) •
              ∑ i : Fin N, (if ω i then σHat else -σHat) • e0‖ ^ 2 -
            ((ε / R ^ 2) / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ∂
            (Measure.pi fun _ : Fin N ↦ μ0) ≤ (ε / R ^ 2) * ε ^ 2 / (128 * (1 : ℝ) ^ 2) := by
      simpa using hacc
    have hN_lb_raw := h1.1 hacc'
    have hN_lb : 64 * R ^ 4 * σHat ^ 2 / ε ^ 4 ≤ (N : ℝ) := by
      have heq : 64 * σHat ^ 2 / ((ε / R ^ 2) ^ 2 * ε ^ 2) = 64 * R ^ 4 * σHat ^ 2 / ε ^ 4 := by
        field_simp [hR.ne', hε.ne']
      linarith
    have hT_lb_raw := scsaDualStep_iter_lower_bound hμ hB hstart hstep
      (fun t ht1 htT ↦ (hgHat t ht1 htT).2) hend
    have hT_lb : 8 * R ^ 2 * (checkLam - lamStar) / (ε * B) ≤ (T : ℝ) := by
      have heq : 8 * (checkLam - lamStar) / (ε / R ^ 2 * B) =
          8 * R ^ 2 * (checkLam - lamStar) / (ε * B) := by
        field_simp [hR.ne', hε.ne', hB.ne']
      linarith
    have hTN_lb :
        512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * ε ^ 5) ≤ (T : ℝ) * (N : ℝ) := by
      have hmul := mul_le_mul hT_lb hN_lb (by positivity) (by positivity)
      have heq : (8 * R ^ 2 * (checkLam - lamStar) / (ε * B)) *
          (64 * R ^ 4 * σHat ^ 2 / ε ^ 4) =
          512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * ε ^ 5) := by
        field_simp [hR.ne', hε.ne', hB.ne']
        ring
      linarith
    exact ⟨hN_lb, hT_lb, hTN_lb⟩
  have hpart2_scale : ∀ (R σHat B lamStar checkLam C : ℝ),
      0 < R → 0 < σHat → 0 < B → lamStar < checkLam → 0 < C →
      ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
        C / ε ^ 4 < 512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * ε ^ 5) := by
    intro R σHat B lamStar checkLam C hR hσ hB hgap hC
    have hdiff : 0 < checkLam - lamStar := sub_pos.2 hgap
    refine ⟨512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) / (B * C), by positivity,
      fun ε hε hεlt ↦ ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : ε * (B * C) < 512 * R ^ 6 * σHat ^ 2 * (checkLam - lamStar) :=
      (lt_div_iff₀ (mul_pos hB hC)).1 hεlt
    have h2 : C * (B * ε ^ 5) = (ε * (B * C)) * ε ^ 4 := by ring
    rw [h2]
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  exact ⟨hpart1, hpart1_scale, hpart2_traj, hpart2_scale⟩

end Erratum8

end Papers.arxiv_2505_09349

end
