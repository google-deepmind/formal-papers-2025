module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Papers.arxiv_2506_13207.CredalGBrownian

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Controlled 1D Lipschitz $G$-SDEs: Well-Posedness and Maximal $L^2$ Bounds

This module formalizes strong well-posedness and scenario-uniform compact-horizon running-supremum
$L^2$ estimates for controlled one-dimensional stochastic differential equations under Knightian
volatility uncertainty on canonical Wiener space
`(SingleWienerSpace, singleWienerFiltration, stdWienerInfinitePi, gluedWienerProcess)`, proved
under standard Lean axioms:

1. **Strong $L^2$ solutions and Carathéodory Lipschitz coefficients**:
   `IsStrongGSDESolution` and `IsLipschitzGSDECoeff`, simultaneous pathwise integral
   representation (`IsStrongGSDESolution.ae_forall_eq`), and Carathéodory Lipschitz verification
   for exploratory affine-variance coefficients (`isLipschitzGSDECoeff_of_affine_exploratory`,
   `isLipschitzGSDECoeff_affine_sqrt_const`, `isLipschitzGSDECoeff_affine_const`).
2. **Pathwise uniqueness and global Picard existence**:
   pathwise uniqueness up to `stdWienerInfinitePi`-indistinguishability
   (`IsStrongGSDESolution.indist`), explicit Picard iterates (`gSDEPicardStep`,
   `gSDEPicardIter`), global strong existence (`exists_isStrongGSDESolution`), and the canonical
   solution selector (`strongGSDESolution`).
3. **Scenario-uniform running-supremum $L^2$ estimates**:
   compact-horizon maximal $L^2$ bounds (`IsStrongGSDESolution.integral_sq_sSup_le`) and credal
   upper-expectation bounds (`gUpperExp_sq_sSup_le`).

## Main declarations

* `Papers.arxiv_2506_13207.IsStrongGSDESolution`,
  `Papers.arxiv_2506_13207.IsStrongGSDESolution.ae_forall_eq`,
  `Papers.arxiv_2506_13207.IsStrongGSDESolution.indist`
* `Papers.arxiv_2506_13207.IsLipschitzGSDECoeff`,
  `Papers.arxiv_2506_13207.isLipschitzGSDECoeff_of_affine_exploratory`,
  `Papers.arxiv_2506_13207.isLipschitzGSDECoeff_affine_sqrt_const`,
  `Papers.arxiv_2506_13207.isLipschitzGSDECoeff_affine_const`
* `Papers.arxiv_2506_13207.gSDEPicardStep`, `Papers.arxiv_2506_13207.gSDEPicardIter`,
  `Papers.arxiv_2506_13207.exists_isStrongGSDESolution`,
  `Papers.arxiv_2506_13207.strongGSDESolution`,
  `Papers.arxiv_2506_13207.isStrongGSDESolution_strongGSDESolution`,
  `Papers.arxiv_2506_13207.indist_strongGSDESolution`
* `Papers.arxiv_2506_13207.IsStrongGSDESolution.integral_sq_sSup_le`,
  `Papers.arxiv_2506_13207.gUpperExp_sq_sSup_le`

## Source correspondence

Formalizes the controlled 1D $G$-SDE well-posedness and maximal $L^2$ bounds of
`document.tex` (`arXiv:2506.13207v2`):

* Section II-B and Section IV (`\label{eq:1}`, and the
  running-supremum moment bound in the proof of Proposition 1):
  `IsStrongGSDESolution`, `IsLipschitzGSDECoeff`,
  `isLipschitzGSDECoeff_of_affine_exploratory`, `IsStrongGSDESolution.indist`,
  `exists_isStrongGSDESolution`, `strongGSDESolution`,
  `IsStrongGSDESolution.integral_sq_sSup_le`, `gUpperExp_sq_sSup_le`.
* Appendix A closed-loop exploratory and classical affine $G$-SDE dynamics:
  `isLipschitzGSDECoeff_affine_sqrt_const`, `isLipschitzGSDECoeff_affine_const`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_13207

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

section ControlledGSDE

/-- Strong $L^2$ solution on canonical Wiener space to the controlled one-dimensional $G$-SDE
$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,\vartheta_t\,dW_t$, $X_0 = x$, under volatility scenario
`ϑ`. -/
def IsStrongGSDESolution (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ)
    (X : ℝ≥0 → SingleWienerSpace → ℝ) : Prop :=
  IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
    stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
    X (fun _ ↦ x) (fun s ω ↦ bCtrl s (X s ω) ω)
    (fun _ s ω ↦ σCtrl s (X s ω) ω * ϑ s ω)

/-- Definitional unfolding of `IsStrongGSDESolution`. -/
theorem isStrongGSDESolution_def (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ)
    (X : ℝ≥0 → SingleWienerSpace → ℝ) :
    IsStrongGSDESolution ϑ x bCtrl σCtrl X =
      IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
        stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
        X (fun _ ↦ x) (fun s ω ↦ bCtrl s (X s ω) ω)
        (fun _ s ω ↦ σCtrl s (X s ω) ω * ϑ s ω) := by rfl

@[simp, grind =]
theorem isStrongGSDESolution_iff {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : ℝ≥0 → SingleWienerSpace → ℝ} :
    IsStrongGSDESolution ϑ x bCtrl σCtrl X ↔
      IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
        stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
        X (fun _ ↦ x) (fun s ω ↦ bCtrl s (X s ω) ω)
        (fun _ s ω ↦ σCtrl s (X s ω) ω * ϑ s ω) := by rfl

private lemma ae_continuous_gluedWiener :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
  Filter.Eventually.of_forall continuous_gluedWienerProcess

private lemma ae_continuous_unit_gluedWiener :
    ∀ _ : Unit, ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
  fun _ ↦ ae_continuous_gluedWiener

private lemma ae_continuous_drift_integral {H : ℝ≥0 → SingleWienerSpace → ℝ}
    (hH : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi H) :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ∧
      ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := by
  have hnat (k : ℕ) : ∀ᵐ ω ∂stdWienerInfinitePi,
      IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
    filter_upwards [((hH.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair]
      using hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  have hint : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := fun T ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge T
    exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)
  exact ⟨continuous_integral_Ioc_of_forall_integrable hint, hint⟩

/-- Underlying `IsMultiItoProcess` witness of an `IsStrongGSDESolution`. -/
theorem IsStrongGSDESolution.isMultiItoProcess {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) :
    IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
      X (fun _ ↦ x) (fun s ω ↦ bCtrl s (X s ω) ω)
      (fun _ s ω ↦ σCtrl s (X s ω) ω * ϑ s ω) :=
  isStrongGSDESolution_iff.mp hX

/-- Almost-sure sample-path continuity of any `IsStrongGSDESolution`. -/
theorem IsStrongGSDESolution.ae_continuous {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X t ω) :=
  hX.isMultiItoProcess.ae_continuous_X

/-- Marginal `L²(stdWienerInfinitePi)` integrability of any `IsStrongGSDESolution` at time `t`. -/
theorem IsStrongGSDESolution.memLp {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) (t : ℝ≥0) :
    MemLp (X t) 2 stdWienerInfinitePi :=
  hX.isMultiItoProcess.memLp_X t

/-- Product-space `BrownianIntegrable` membership of any `IsStrongGSDESolution`. -/
theorem IsStrongGSDESolution.brownianIntegrable {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) :
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi X :=
  hX.isMultiItoProcess.brownianIntegrable ae_continuous_unit_gluedWiener

/-- Simultaneous pathwise integral representation of an `IsStrongGSDESolution` across all times
`t : ℝ≥0` outside a single `stdWienerInfinitePi`-null set. -/
theorem IsStrongGSDESolution.ae_forall_eq {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0,
      X t ω = x + (∫ s in Set.Ioc 0 t, bCtrl s (X s ω) ω ∂nnvolume) +
        isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
          (fun s ω' ↦ σCtrl s (X s ω') ω' * ϑ s ω') t ω := by
  have hm := isStrongGSDESolution_iff.mp hX
  have hrhs_cont : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t : ℝ≥0 ↦
      x + (∫ s in Set.Ioc 0 t, bCtrl s (X s ω) ω ∂nnvolume) +
        isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
          (fun s ω' ↦ σCtrl s (X s ω') ω' * ϑ s ω') t ω) := by
    filter_upwards [ae_continuous_drift_integral hm.brownianIntegrable_drift,
      isFilteredPreBrownianReal_singleGluedWiener.ae_continuous_itoIntegral
        ae_continuous_gluedWiener (hm.brownianIntegrable_diff ())] with ω hd hi
    exact (continuous_const.add hd.1).add hi
  refine (indist_iff_forall_ae_eq hm.ae_continuous_X hrhs_cont).mpr fun t ↦ ?_
  filter_upwards [hm.ae_eq t] with ω hω
  simpa only [Fintype.sum_unique] using hω

/-- Global Lipschitz and square-integrable zero-state conditions on controlled 1D $G$-SDE
coefficients `(bCtrl, σCtrl)`. -/
def IsLipschitzGSDECoeff (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) : Prop :=
  (∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ bCtrl t y ω)) ∧
  (∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ σCtrl t y ω)) ∧
  (∃ L ≥ 0, ∀ (t : ℝ≥0) (y₁ y₂ : ℝ) (ω : SingleWienerSpace),
    |bCtrl t y₁ ω - bCtrl t y₂ ω| ≤ L * |y₁ - y₂| ∧
    |σCtrl t y₁ ω - σCtrl t y₂ ω| ≤ L * |y₁ - y₂|) ∧
  BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ bCtrl t 0 ω) ∧
  BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ σCtrl t 0 ω)

/-- Definitional unfolding of `IsLipschitzGSDECoeff`. -/
theorem isLipschitzGSDECoeff_def (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) :
    IsLipschitzGSDECoeff bCtrl σCtrl =
      ((∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ bCtrl t y ω)) ∧
      (∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ σCtrl t y ω)) ∧
      (∃ L ≥ 0, ∀ (t : ℝ≥0) (y₁ y₂ : ℝ) (ω : SingleWienerSpace),
        |bCtrl t y₁ ω - bCtrl t y₂ ω| ≤ L * |y₁ - y₂| ∧
        |σCtrl t y₁ ω - σCtrl t y₂ ω| ≤ L * |y₁ - y₂|) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ bCtrl t 0 ω) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ σCtrl t 0 ω)) := by
  rfl

@[simp, grind =]
theorem isLipschitzGSDECoeff_iff {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} :
    IsLipschitzGSDECoeff bCtrl σCtrl ↔
      (∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ bCtrl t y ω)) ∧
      (∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ σCtrl t y ω)) ∧
      (∃ L ≥ 0, ∀ (t : ℝ≥0) (y₁ y₂ : ℝ) (ω : SingleWienerSpace),
        |bCtrl t y₁ ω - bCtrl t y₂ ω| ≤ L * |y₁ - y₂| ∧
        |σCtrl t y₁ ω - σCtrl t y₂ ω| ≤ L * |y₁ - y₂|) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ bCtrl t 0 ω) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ σCtrl t 0 ω) := by
  rfl

private lemma abs_sqrt_sq_add_sub_le (a b c : ℝ) (hc : 0 ≤ c) :
    |Real.sqrt (a ^ 2 + c) - Real.sqrt (b ^ 2 + c)| ≤ |a - b| := by
  set u := Real.sqrt (a ^ 2 + c)
  set v := Real.sqrt (b ^ 2 + c)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    rw [hu0, hv0, sub_self, abs_zero]
    exact abs_nonneg _
  · have ha_le : |a| ≤ u := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hb_le : |b| ≤ v := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hprod : (u - v) * (u + v) = (a - b) * (a + b) := by
      have hu2 : u ^ 2 = a ^ 2 + c := Real.sq_sqrt (by positivity)
      have hv2 : v ^ 2 = b ^ 2 + c := Real.sq_sqrt (by positivity)
      nlinarith
    have habs_prod : |u - v| * (u + v) ≤ |a - b| * (u + v) := by
      calc |u - v| * (u + v)
          = |(u - v) * (u + v)| := by rw [abs_mul, abs_of_pos hpos]
        _ = |(a - b) * (a + b)| := by rw [hprod]
        _ = |a - b| * |a + b| := abs_mul _ _
        _ ≤ |a - b| * (|a| + |b|) :=
            mul_le_mul_of_nonneg_left (abs_add_le a b) (abs_nonneg _)
        _ ≤ |a - b| * (u + v) :=
            mul_le_mul_of_nonneg_left (add_le_add ha_le hb_le) (abs_nonneg _)
    exact le_of_mul_le_mul_right habs_prod hpos

/-- Carathéodory Lipschitz verification for exploratory linear-quadratic $G$-SDE coefficients
$b(t, y, \omega) = A y + F \mu_t(\omega)$ and
$\sigma(t, y, \omega) = \sqrt{(C y + D \mu_t(\omega))^2 + D^2 \sigma_{\mathrm{var}}(t, \omega)}$
whenever `μ` and `√σ_var` are `BrownianIntegrable` with `0 ≤ σ_var`. -/
theorem isLipschitzGSDECoeff_of_affine_exploratory (A F C D : ℝ)
    {μ σ_var : ℝ≥0 → SingleWienerSpace → ℝ}
    (hμ : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi μ)
    (hσ_nn : ∀ t ω, 0 ≤ σ_var t ω)
    (hσ_sqrt : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
      (fun t ω ↦ Real.sqrt (σ_var t ω))) :
    IsLipschitzGSDECoeff
      (fun s y ω ↦ A * y + F * μ s ω)
      (fun s y ω ↦ Real.sqrt ((C * y + D * μ s ω) ^ 2 + D ^ 2 * σ_var s ω)) := by
  have hσ_var_pred : IsStronglyPredictable singleWienerFiltration σ_var := by
    have hsq : σ_var = fun t ω ↦ (Real.sqrt (σ_var t ω)) ^ 2 := by
      ext t ω; exact (Real.sq_sqrt (hσ_nn t ω)).symm
    rw [hsq]
    exact hσ_sqrt.isStronglyPredictable.pow 2
  have hb_pred (y : ℝ) :
      IsStronglyPredictable singleWienerFiltration (fun t ω ↦ A * y + F * μ t ω) :=
    stronglyMeasurable_const.add (hμ.isStronglyPredictable.const_mul F)
  have hσ_pred (y : ℝ) : IsStronglyPredictable singleWienerFiltration
      (fun t ω ↦ Real.sqrt ((C * y + D * μ t ω) ^ 2 + D ^ 2 * σ_var t ω)) :=
    Real.continuous_sqrt.comp_stronglyMeasurable
      (((stronglyMeasurable_const.add (hμ.isStronglyPredictable.const_mul D)).pow 2).add
        (hσ_var_pred.const_mul (D ^ 2)))
  refine ⟨hb_pred, hσ_pred, ⟨max |A| |C|, (abs_nonneg A).trans (le_max_left _ _),
    fun t y₁ y₂ ω ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · have hsub : (A * y₁ + F * μ t ω) - (A * y₂ + F * μ t ω) = A * (y₁ - y₂) := by ring
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have h1 := abs_sqrt_sq_add_sub_le (C * y₁ + D * μ t ω) (C * y₂ + D * μ t ω)
      (D ^ 2 * σ_var t ω) (mul_nonneg (sq_nonneg D) (hσ_nn t ω))
    have hsub : (C * y₁ + D * μ t ω) - (C * y₂ + D * μ t ω) = C * (y₁ - y₂) := by ring
    rw [hsub, abs_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · have h0 : (fun t ω ↦ A * (0 : ℝ) + F * μ t ω) = fun t ω ↦ F * μ t ω := by
      ext t ω; ring
    rw [h0]
    exact hμ.const_mul F
  · refine ⟨hσ_pred 0, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hdom : MemLp (fun p : ℝ≥0 × SingleWienerSpace ↦
        |D| * |μ p.1 p.2| + |D| * |Real.sqrt (σ_var p.1 p.2)|) 2
        ((timeMeasure T).prod stdWienerInfinitePi) :=
      ((hμ.memLp_timeMeasure T).abs.const_mul |D|).add
        ((hσ_sqrt.memLp_timeMeasure T).abs.const_mul |D|)
    refine hdom.mono
      ((hσ_pred 0).mono singleWienerFiltration.predictable_le_prod).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    change |Real.sqrt ((C * 0 + D * μ p.1 p.2) ^ 2 + D ^ 2 * σ_var p.1 p.2)| ≤
      ‖|D| * |μ p.1 p.2| + |D| * |Real.sqrt (σ_var p.1 p.2)|‖
    have hrhs_nn : 0 ≤ |D| * |μ p.1 p.2| + |D| * |Real.sqrt (σ_var p.1 p.2)| := by positivity
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hrhs_nn,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : Real.sqrt (σ_var p.1 p.2) ^ 2 = σ_var p.1 p.2 := Real.sq_sqrt (hσ_nn p.1 p.2)
    have hcross : 0 ≤ |D| * |μ p.1 p.2| * (|D| * Real.sqrt (σ_var p.1 p.2)) := by positivity
    have expand_rhs : (|D| * |μ p.1 p.2| + |D| * Real.sqrt (σ_var p.1 p.2)) ^ 2 =
        D ^ 2 * (μ p.1 p.2) ^ 2 + D ^ 2 * σ_var p.1 p.2 +
          2 * (|D| * |μ p.1 p.2| * (|D| * Real.sqrt (σ_var p.1 p.2))) := by
      calc (|D| * |μ p.1 p.2| + |D| * Real.sqrt (σ_var p.1 p.2)) ^ 2
          = |D| ^ 2 * |μ p.1 p.2| ^ 2 + |D| ^ 2 * Real.sqrt (σ_var p.1 p.2) ^ 2 +
              2 * (|D| * |μ p.1 p.2| * (|D| * Real.sqrt (σ_var p.1 p.2))) := by ring
        _ = _ := by rw [sq_abs, sq_abs, hsq]
    nlinarith

/-- Deterministic affine-sqrt $G$-SDE coefficients
$b(y) = A_1 y + A_2$, $\sigma(y) = \sqrt{(B_1 y + B_2)^2 + C_1}$ (`0 ≤ C₁`) satisfy
`IsLipschitzGSDECoeff`. -/
theorem isLipschitzGSDECoeff_affine_sqrt_const (A₁ A₂ B₁ B₂ C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    IsLipschitzGSDECoeff (fun _ y _ ↦ A₁ * y + A₂)
      (fun _ y _ ↦ Real.sqrt ((B₁ * y + B₂) ^ 2 + C₁)) := by
  refine ⟨fun y ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
    fun y ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
    ⟨max |A₁| |B₁|, (abs_nonneg A₁).trans (le_max_left _ _), fun _ y₁ y₂ _ ↦ ⟨?_, ?_⟩⟩,
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩,
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩⟩
  · have hsub : (A₁ * y₁ + A₂) - (A₁ * y₂ + A₂) = A₁ * (y₁ - y₂) := by ring
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have h1 := abs_sqrt_sq_add_sub_le (B₁ * y₁ + B₂) (B₁ * y₂ + B₂) C₁ hC₁
    have hsub : (B₁ * y₁ + B₂) - (B₁ * y₂ + B₂) = B₁ * (y₁ - y₂) := by ring
    rw [hsub, abs_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Deterministic affine $G$-SDE coefficients $b(y) = A_1 y + A_2$ and $\sigma(y) = B_1 y + B_2$
satisfy `IsLipschitzGSDECoeff`. -/
theorem isLipschitzGSDECoeff_affine_const (A₁ A₂ B₁ B₂ : ℝ) :
    IsLipschitzGSDECoeff (fun _ y _ ↦ A₁ * y + A₂) (fun _ y _ ↦ B₁ * y + B₂) := by
  refine ⟨fun y ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
    fun y ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
    ⟨max |A₁| |B₁|, (abs_nonneg A₁).trans (le_max_left _ _), fun _ y₁ y₂ _ ↦ ⟨?_, ?_⟩⟩,
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩,
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩⟩
  · have hsub : (A₁ * y₁ + A₂) - (A₁ * y₂ + A₂) = A₁ * (y₁ - y₂) := by ring
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have hsub : (B₁ * y₁ + B₂) - (B₁ * y₂ + B₂) = B₁ * (y₁ - y₂) := by ring
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Carathéodory predictability: composing a state-Lipschitz predictable-in-`(t, ω)` random field
`f` with a strongly predictable process `Y` yields a strongly predictable process. -/
private lemma isStronglyPredictable_comp_lipschitz
    {f : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hf_pred : ∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ f t y ω))
    {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ t y₁ y₂ ω, |f t y₁ ω - f t y₂ ω| ≤ L * |y₁ - y₂|)
    {Y : ℝ≥0 → SingleWienerSpace → ℝ}
    (hY : IsStronglyPredictable singleWienerFiltration Y) :
    IsStronglyPredictable singleWienerFiltration (fun t ω ↦ f t (Y t ω) ω) := by
  let _ : MeasurableSpace (ℝ≥0 × SingleWienerSpace) := singleWienerFiltration.predictable
  let k (n : ℕ) (p : ℝ≥0 × SingleWienerSpace) : ℤ := ⌊Y p.1 p.2 * ((n : ℝ) + 1)⌋
  let g (n : ℕ) (p : ℝ≥0 × SingleWienerSpace) : ℝ :=
    f p.1 ((k n p : ℝ) / ((n : ℝ) + 1)) p.2
  have hk_meas (n : ℕ) : Measurable (k n) :=
    (hY.measurable.mul_const ((n : ℝ) + 1)).floor
  have hg_sm (n : ℕ) : StronglyMeasurable (g n) := by
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hpre : g n ⁻¹' S = ⋃ z : ℤ,
        (k n ⁻¹' {z}) ∩ (fun p : ℝ≥0 × SingleWienerSpace ↦
          f p.1 ((z : ℝ) / ((n : ℝ) + 1)) p.2) ⁻¹' S := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, g]
      exact ⟨fun hp ↦ ⟨k n p, rfl, hp⟩, fun ⟨z, hz, hp⟩ ↦ hz ▸ hp⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun z ↦
      (hk_meas n (measurableSet_singleton z)).inter
        ((hf_pred ((z : ℝ) / ((n : ℝ) + 1))).measurable hS)
  refine stronglyMeasurable_of_tendsto atTop hg_sm (tendsto_pi_nhds.mpr fun p ↦ ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (L / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfloor1 : (k n p : ℝ) ≤ Y p.1 p.2 * ((n : ℝ) + 1) := Int.floor_le _
  have hfloor2 : Y p.1 p.2 * ((n : ℝ) + 1) < (k n p : ℝ) + 1 := Int.lt_floor_add_one _
  have hdist_y : |(k n p : ℝ) / ((n : ℝ) + 1) - Y p.1 p.2| ≤ 1 / ((n : ℝ) + 1) := by
    have hdiff : (k n p : ℝ) / ((n : ℝ) + 1) - Y p.1 p.2 =
        ((k n p : ℝ) - Y p.1 p.2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      field_simp [hn_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (_root_.abs_le.mpr ⟨by linarith, by linarith⟩) hn_pos.le
  rw [Real.dist_eq]
  calc |g n p - f p.1 (Y p.1 p.2) p.2|
      ≤ L * |(k n p : ℝ) / ((n : ℝ) + 1) - Y p.1 p.2| := hf_lip p.1 _ _ p.2
    _ ≤ L * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdist_y hL
    _ < ε := by
        rw [mul_one_div, div_lt_iff₀ hn_pos]
        have hN_mul : L < (N : ℝ) * ε := by
          have h1 := mul_lt_mul_of_pos_right hN hε
          rwa [div_mul_cancel₀ _ hε.ne'] at h1
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        nlinarith

private lemma brownianIntegrable_comp_lipschitz
    {f : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hf_pred : ∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ f t y ω))
    (hf0 : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ f t 0 ω))
    {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ t y₁ y₂ ω, |f t y₁ ω - f t y₂ ω| ≤ L * |y₁ - y₂|)
    {Y : ℝ≥0 → SingleWienerSpace → ℝ}
    (hY : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi Y) :
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ f t (Y t ω) ω) := by
  have hpred := isStronglyPredictable_comp_lipschitz hf_pred hL hf_lip hY.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hdom : MemLp (fun p : ℝ≥0 × SingleWienerSpace ↦ |f p.1 0 p.2| + L * |Y p.1 p.2|) 2
      ((timeMeasure T).prod stdWienerInfinitePi) :=
    (hf0.memLp_timeMeasure T).abs.add ((hY.memLp_timeMeasure T).abs.const_mul L)
  refine hdom.mono
    (hpred.mono singleWienerFiltration.predictable_le_prod).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change |f p.1 (Y p.1 p.2) p.2| ≤ ‖|f p.1 0 p.2| + L * |Y p.1 p.2|‖
  have h1 := hf_lip p.1 (Y p.1 p.2) 0 p.2
  have h2 := abs_sub_abs_le_abs_sub (f p.1 (Y p.1 p.2) p.2) (f p.1 0 p.2)
  have hnn : 0 ≤ |f p.1 0 p.2| + L * |Y p.1 p.2| := by positivity
  rw [sub_zero] at h1
  rw [Real.norm_of_nonneg hnn]
  linarith

private lemma brownianIntegrable_mul_admissibleVolatility {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ)
    {H : ℝ≥0 → SingleWienerSpace → ℝ}
    (hH : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi H) :
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (fun t ω ↦ H t ω * ϑ t ω) := by
  let M := max |σLow| |σHigh|
  have hM : 0 ≤ M := (abs_nonneg σLow).trans (le_max_left _ _)
  have hpred : IsStronglyPredictable singleWienerFiltration (fun t ω ↦ H t ω * ϑ t ω) :=
    hH.isStronglyPredictable.mul hϑ.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine ((hH.memLp_timeMeasure T).const_mul M).mono
    (hpred.mono singleWienerFiltration.predictable_le_prod).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change |H p.1 p.2 * ϑ p.1 p.2| ≤ ‖M * H p.1 p.2‖
  rw [abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hϑ.abs_le p.1 p.2) (abs_nonneg _)

private lemma isMultiItoProcess_sub_unit
    {X₁ X₂ : ℝ≥0 → SingleWienerSpace → ℝ} {X₀₁ X₀₂ : SingleWienerSpace → ℝ}
    {a₁ a₂ : ℝ≥0 → SingleWienerSpace → ℝ} {b₁ b₂ : Unit → ℝ≥0 → SingleWienerSpace → ℝ}
    (h₁ : IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener) X₁ X₀₁ a₁ b₁)
    (h₂ : IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener) X₂ X₀₂ a₂ b₂) :
    IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
      (X₁ - X₂) (X₀₁ - X₀₂) (a₁ - a₂) (fun k ↦ b₁ k - b₂ k) := by
  rw [isMultiItoProcess_iff]
  refine ⟨h₁.stronglyMeasurable_init.sub h₂.stronglyMeasurable_init,
    h₁.memLp_init.sub h₂.memLp_init,
    h₁.isStronglyPredictable_X.sub h₂.isStronglyPredictable_X,
    (h₁.ae_continuous_X.and h₂.ae_continuous_X).mono fun _ ⟨hc₁, hc₂⟩ ↦ hc₁.sub hc₂,
    fun t ↦ (h₁.memLp_X t).sub (h₂.memLp_X t),
    h₁.brownianIntegrable_drift.sub h₂.brownianIntegrable_drift,
    fun k ↦ (h₁.brownianIntegrable_diff k).sub (h₂.brownianIntegrable_diff k),
    fun t ↦ ?_⟩
  filter_upwards [h₁.ae_eq t, h₂.ae_eq t,
    ae_continuous_drift_integral h₁.brownianIntegrable_drift,
    ae_continuous_drift_integral h₂.brownianIntegrable_drift,
    (isFilteredPreBrownianReal_singleGluedWiener.itoIntegral_sub_indist ae_continuous_gluedWiener
      (h₁.brownianIntegrable_diff ()) (h₂.brownianIntegrable_diff ())).ae_eq_eval t]
    with ω hx₁ hx₂ hd₁ hd₂ hito
  simp only [Pi.sub_apply, Fintype.sum_unique] at hx₁ hx₂ hito ⊢
  rw [hx₁, hx₂, integral_sub (hd₁.2 t) (hd₂.2 t), hito]
  ring

/-- Pathwise uniqueness up to `stdWienerInfinitePi`-indistinguishability for controlled 1D $G$-SDE
solutions with Lipschitz coefficients. -/
theorem IsStrongGSDESolution.indist {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl)
    {X₁ X₂ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX₁ : IsStrongGSDESolution ϑ x bCtrl σCtrl X₁)
    (hX₂ : IsStrongGSDESolution ϑ x bCtrl σCtrl X₂) :
    X₁ ≡ᵐ[stdWienerInfinitePi] X₂ := by
  obtain ⟨_, _, ⟨L, hL, hL_lip⟩, _, _⟩ := hLip
  let M := max |σLow| |σHigh|
  have hM : 0 ≤ M := (abs_nonneg σLow).trans (le_max_left _ _)
  have hD := isMultiItoProcess_sub_unit (isStrongGSDESolution_iff.mp hX₁)
    (isStrongGSDESolution_iff.mp hX₂)
  have hzero : X₁ - X₂ ≡ᵐ[stdWienerInfinitePi] 0 := by
    refine hD.indist_zero_of_coeff_sq_le ae_continuous_unit_gluedWiener
      (Filter.Eventually.of_forall fun _ ↦ sub_self x) fun _ ↦
        ⟨L ^ 2 * (1 + M ^ 2), by positivity, fun s _ ↦ ?_⟩
    have hlip_b (ω : SingleWienerSpace) :
        (bCtrl s (X₁ s ω) ω - bCtrl s (X₂ s ω) ω) ^ 2 ≤ L ^ 2 * (X₁ s ω - X₂ s ω) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hL_lip s (X₁ s ω) (X₂ s ω) ω).1 2
      rwa [sq_abs, mul_pow, sq_abs] at h1
    have hlip_σ (ω : SingleWienerSpace) :
        (σCtrl s (X₁ s ω) ω * ϑ s ω - σCtrl s (X₂ s ω) ω * ϑ s ω) ^ 2 ≤
          L ^ 2 * M ^ 2 * (X₁ s ω - X₂ s ω) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hL_lip s (X₁ s ω) (X₂ s ω) ω).2 2
      rw [sq_abs, mul_pow, sq_abs] at h1
      have h2 : (ϑ s ω) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (ϑ s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hϑ.abs_le s ω) 2
      calc (σCtrl s (X₁ s ω) ω * ϑ s ω - σCtrl s (X₂ s ω) ω * ϑ s ω) ^ 2
          = (σCtrl s (X₁ s ω) ω - σCtrl s (X₂ s ω) ω) ^ 2 * (ϑ s ω) ^ 2 := by ring
        _ ≤ (L ^ 2 * (X₁ s ω - X₂ s ω) ^ 2) * M ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = L ^ 2 * M ^ 2 * (X₁ s ω - X₂ s ω) ^ 2 := by ring
    have ha_int : Integrable (fun ω ↦ (bCtrl s (X₁ s ω) ω - bCtrl s (X₂ s ω) ω) ^ 2)
        stdWienerInfinitePi := by
      refine (((hD.memLp_X s).integrable_sq).const_mul (L ^ 2)).mono'
        ((((hD.brownianIntegrable_drift.isStronglyPredictable.stronglyAdapted s).mono
          (singleWienerFiltration.le s)).pow 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hlip_b ω
    have hb_int : Integrable
        (fun ω ↦ (σCtrl s (X₁ s ω) ω * ϑ s ω - σCtrl s (X₂ s ω) ω * ϑ s ω) ^ 2)
        stdWienerInfinitePi := by
      refine (((hD.memLp_X s).integrable_sq).const_mul (L ^ 2 * M ^ 2)).mono'
        ((((((hD.brownianIntegrable_diff ()).isStronglyPredictable.stronglyAdapted s).mono
          (singleWienerFiltration.le s)).pow 2)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hlip_σ ω
    simp only [Fintype.sum_unique, Pi.sub_apply]
    rw [← integral_add ha_int hb_int, ← integral_const_mul]
    refine integral_mono (ha_int.add hb_int) (((hD.memLp_X s).integrable_sq).const_mul _)
      fun ω ↦ ?_
    dsimp only [Pi.sub_apply]
    linarith [hlip_b ω, hlip_σ ω]
  exact hzero.mono fun ω hω t ↦ sub_eq_zero.mp (hω t)

/-- One-step Picard operator for the controlled 1D $G$-SDE under volatility scenario `ϑ`. -/
def gSDEPicardStep (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ)
    (Y : ℝ≥0 → SingleWienerSpace → ℝ) : ℝ≥0 → SingleWienerSpace → ℝ :=
  fun t ω ↦ x + (∫ s in Set.Ioc 0 t, bCtrl s (Y s ω) ω ∂nnvolume) +
    isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
      (fun s ω' ↦ σCtrl s (Y s ω') ω' * ϑ s ω') t ω

/-- Definitional unfolding of `gSDEPicardStep`. -/
theorem gSDEPicardStep_def (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ)
    (Y : ℝ≥0 → SingleWienerSpace → ℝ) :
    gSDEPicardStep ϑ x bCtrl σCtrl Y =
      fun t ω ↦ x + (∫ s in Set.Ioc 0 t, bCtrl s (Y s ω) ω ∂nnvolume) +
        isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
          (fun s ω' ↦ σCtrl s (Y s ω') ω' * ϑ s ω') t ω := by rfl

@[simp, grind =]
theorem gSDEPicardStep_apply (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ)
    (Y : ℝ≥0 → SingleWienerSpace → ℝ) (t : ℝ≥0) (ω : SingleWienerSpace) :
    gSDEPicardStep ϑ x bCtrl σCtrl Y t ω =
      x + (∫ s in Set.Ioc 0 t, bCtrl s (Y s ω) ω ∂nnvolume) +
        isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
          (fun s ω' ↦ σCtrl s (Y s ω') ω' * ϑ s ω') t ω := by rfl

/-- Recursive Picard iterates for the controlled 1D $G$-SDE starting from the constant initial
process `fun _ _ ↦ x`. -/
def gSDEPicardIter (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) :
    ℕ → ℝ≥0 → SingleWienerSpace → ℝ
  | 0 => fun _ _ ↦ x
  | m + 1 => gSDEPicardStep ϑ x bCtrl σCtrl (gSDEPicardIter ϑ x bCtrl σCtrl m)

@[simp, grind =]
theorem gSDEPicardIter_zero (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) :
    gSDEPicardIter ϑ x bCtrl σCtrl 0 = fun _ _ ↦ x := by rfl

@[simp, grind =]
theorem gSDEPicardIter_succ (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) (m : ℕ) :
    gSDEPicardIter ϑ x bCtrl σCtrl (m + 1) =
      gSDEPicardStep ϑ x bCtrl σCtrl (gSDEPicardIter ϑ x bCtrl σCtrl m) := by rfl

private lemma isMultiItoProcess_gSDEPicardStep {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl)
    {Y : ℝ≥0 → SingleWienerSpace → ℝ}
    (hY : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi Y) :
    IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
      (gSDEPicardStep ϑ x bCtrl σCtrl Y) (fun _ ↦ x)
      (fun s ω ↦ bCtrl s (Y s ω) ω) (fun _ s ω ↦ σCtrl s (Y s ω) ω * ϑ s ω) := by
  obtain ⟨hb_p, hσ_p, ⟨L, hL, hL_lip⟩, hb0, hσ0⟩ := hLip
  have hdr := brownianIntegrable_comp_lipschitz hb_p hb0 hL (fun t y₁ y₂ ω ↦ (hL_lip t y₁ y₂ ω).1)
    hY
  have hdf := brownianIntegrable_mul_admissibleVolatility hϑ
    (brownianIntegrable_comp_lipschitz hσ_p hσ0 hL (fun t y₁ y₂ ω ↦ (hL_lip t y₁ y₂ ω).2) hY)
  have hpred_init : IsStronglyPredictable singleWienerFiltration
      (fun _ (_ : SingleWienerSpace) ↦ x) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const)
  have hpred_dr := isStronglyPredictable_integral_Ioc hdr.isStronglyPredictable
  have hpred_ito := isFilteredPreBrownianReal_singleGluedWiener.isStronglyPredictable_itoIntegral
    ae_continuous_gluedWiener hdf
  have hlp_dr (t : ℝ≥0) : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, bCtrl s (Y s ω) ω ∂nnvolume) 2
      stdWienerInfinitePi := by
    have hsq_prod : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (bCtrl p.1 (Y p.1 p.2) p.2) ^ 2)
        ((timeMeasure t).prod stdWienerInfinitePi) :=
      (hdr.memLp_timeMeasure t).integrable_sq
    have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (bCtrl s (Y s ω) ω) ^ 2 ∂nnvolume)
        stdWienerInfinitePi := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
    have habs_m : AEStronglyMeasurable
        (fun ω ↦ ∫ s in Set.Ioc 0 t, |bCtrl s (Y s ω) ω| ∂nnvolume) stdWienerInfinitePi := by
      have habs_prod : Integrable
          (fun p : ℝ≥0 × SingleWienerSpace ↦ |bCtrl p.1 (Y p.1 p.2) p.2|)
          ((timeMeasure t).prod stdWienerInfinitePi) :=
        ((hdr.memLp_timeMeasure t).integrable one_le_two).abs
      simpa only [timeMeasure_eq_nnvolume_restrict] using
        habs_prod.integral_prod_right.aestronglyMeasurable
    have hae_cs : ∀ᵐ ω ∂stdWienerInfinitePi,
        (∫ s in Set.Ioc 0 t, |bCtrl s (Y s ω) ω| ∂nnvolume) ^ 2 ≤
          (t : ℝ) * ∫ s in Set.Ioc 0 t, (bCtrl s (Y s ω) ω) ^ 2 ∂nnvolume := by
      filter_upwards [hsq_prod.prod_left_ae,
        ((hdr.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωsq hωm
      exact sq_setIntegral_Ioc_abs_le
        ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
    have habs_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, |bCtrl s (Y s ω) ω| ∂nnvolume) 2
        stdWienerInfinitePi :=
      (memLp_two_iff_integrable_sq habs_m).mpr
        ((hsq_int.const_mul (t : ℝ)).mono' (habs_m.pow 2) (hae_cs.mono fun _ hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
    refine habs_lp.mono
      (((hpred_dr.stronglyAdapted t).mono (singleWienerFiltration.le t)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun s ↦ bCtrl s (Y s ω) ω)
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const x, (hpred_init.add hpred_dr).add hpred_ito, ?_,
    fun t ↦ ((memLp_const x).add (hlp_dr t)).add
      (isFilteredPreBrownianReal_singleGluedWiener.memLp_itoIntegral ae_continuous_gluedWiener
        hdf t),
    hdr, fun _ ↦ hdf, fun t ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [gSDEPicardStep_apply, Fintype.sum_unique]⟩
  filter_upwards [ae_continuous_drift_integral hdr,
    isFilteredPreBrownianReal_singleGluedWiener.ae_continuous_itoIntegral ae_continuous_gluedWiener
      hdf] with ω hd hi
  exact (continuous_const.add hd.1).add hi

private lemma isMultiItoProcess_gSDEPicardIter {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl) (m : ℕ) :
    ∃ (a_m : ℝ≥0 → SingleWienerSpace → ℝ) (d_m : Unit → ℝ≥0 → SingleWienerSpace → ℝ),
      IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
        stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
        (gSDEPicardIter ϑ x bCtrl σCtrl m) (fun _ ↦ x) a_m d_m := by
  induction m with
  | zero =>
    have hbi0 : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
        (fun _ _ ↦ (0 : ℝ)) :=
      (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩
    refine ⟨0, 0, isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const x,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const),
      Filter.Eventually.of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const x, hbi0,
      fun _ ↦ hbi0, fun t ↦ ?_⟩⟩
    filter_upwards [(isFilteredPreBrownianReal_singleGluedWiener.itoIntegral_zero_indist
      ae_continuous_gluedWiener).ae_eq_eval t] with ω hω
    have h0 : isFilteredPreBrownianReal_singleGluedWiener.itoIntegral 0 t ω = 0 := hω
    simp [h0]
  | succ m ih =>
    obtain ⟨a_m, d_m, hm⟩ := ih
    exact ⟨_, _, isMultiItoProcess_gSDEPicardStep hϑ x hLip
      (hm.brownianIntegrable ae_continuous_unit_gluedWiener)⟩

private lemma gSDEPicardStep_sub_bounds {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl)
    {L : ℝ}
    (hL_lip : ∀ t y₁ y₂ ω, |bCtrl t y₁ ω - bCtrl t y₂ ω| ≤ L * |y₁ - y₂| ∧
      |σCtrl t y₁ ω - σCtrl t y₂ ω| ≤ L * |y₁ - y₂|)
    {Y₁ Y₂ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hY₁ : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi Y₁)
    (hY₂ : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi Y₂) (T : ℝ≥0) :
    let Z₁ := gSDEPicardStep ϑ x bCtrl σCtrl Y₁
    let Z₂ := gSDEPicardStep ϑ x bCtrl σCtrl Y₂
    let K : ℝ := (3 * (T : ℝ) + 12 * (max |σLow| |σHigh|) ^ 2) * L ^ 2
    (∀ s ≤ T, ∫ ω, (Z₁ s ω - Z₂ s ω) ^ 2 ∂stdWienerInfinitePi ≤
        K * ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 ∂((timeMeasure s).prod stdWienerInfinitePi)) ∧
      ∫ ω, (sSup ((fun s ↦ |Z₁ s ω - Z₂ s ω|) '' Set.Icc 0 T)) ^ 2 ∂stdWienerInfinitePi ≤
        K * ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 ∂((timeMeasure T).prod stdWienerInfinitePi) := by
  intro Z₁ Z₂ K
  let M := max |σLow| |σHigh|
  have hM : 0 ≤ M := (abs_nonneg σLow).trans (le_max_left _ _)
  have hZ := isMultiItoProcess_sub_unit
    (isMultiItoProcess_gSDEPicardStep hϑ x hLip hY₁)
    (isMultiItoProcess_gSDEPicardStep hϑ x hLip hY₂)
  have hdr_le (s : ℝ≥0) :
      ∫ p, (bCtrl p.1 (Y₁ p.1 p.2) p.2 - bCtrl p.1 (Y₂ p.1 p.2) p.2) ^ 2
        ∂((timeMeasure s).prod stdWienerInfinitePi) ≤
      L ^ 2 * ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2
        ∂((timeMeasure s).prod stdWienerInfinitePi) := by
    rw [← integral_const_mul]
    refine integral_mono (hZ.brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq
      (((hY₁.sub hY₂).memLp_timeMeasure s).integrable_sq.const_mul (L ^ 2)) fun p ↦ ?_
    dsimp only [Pi.sub_apply]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hL_lip p.1 (Y₁ p.1 p.2) (Y₂ p.1 p.2) p.2).1 2
    rwa [sq_abs, mul_pow, sq_abs] at h1
  have hdf_le (s : ℝ≥0) :
      ∫ p, (σCtrl p.1 (Y₁ p.1 p.2) p.2 * ϑ p.1 p.2 -
          σCtrl p.1 (Y₂ p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2
        ∂((timeMeasure s).prod stdWienerInfinitePi) ≤
      M ^ 2 * L ^ 2 * ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2
        ∂((timeMeasure s).prod stdWienerInfinitePi) := by
    rw [← integral_const_mul]
    refine integral_mono ((hZ.brownianIntegrable_diff ()).memLp_timeMeasure s).integrable_sq
      (((hY₁.sub hY₂).memLp_timeMeasure s).integrable_sq.const_mul (M ^ 2 * L ^ 2)) fun p ↦ ?_
    dsimp only [Pi.sub_apply]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hL_lip p.1 (Y₁ p.1 p.2) (Y₂ p.1 p.2) p.2).2 2
    rw [sq_abs, mul_pow, sq_abs] at h1
    have h2 : (ϑ p.1 p.2) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (ϑ p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hϑ.abs_le p.1 p.2) 2
    calc (σCtrl p.1 (Y₁ p.1 p.2) p.2 * ϑ p.1 p.2 -
            σCtrl p.1 (Y₂ p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2
        = (σCtrl p.1 (Y₁ p.1 p.2) p.2 - σCtrl p.1 (Y₂ p.1 p.2) p.2) ^ 2 *
            (ϑ p.1 p.2) ^ 2 := by ring
      _ ≤ (L ^ 2 * (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2) * M ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = M ^ 2 * L ^ 2 * (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 := by ring
  refine ⟨fun s hsT ↦ ?_, ?_⟩
  · have h1 := hZ.integral_sq_le_of_le ae_continuous_unit_gluedWiener (T := s) le_rfl
    simp only [Pi.sub_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero, zero_add, Fintype.card_unique, Nat.cast_one, mul_one,
      Fintype.sum_unique] at h1
    set I_Y := ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 ∂((timeMeasure s).prod stdWienerInfinitePi)
    have hY_nn : 0 ≤ I_Y := integral_nonneg fun _ ↦ sq_nonneg _
    have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
    have hm1 : 3 * (s : ℝ) * ∫ p, (bCtrl p.1 (Y₁ p.1 p.2) p.2 - bCtrl p.1 (Y₂ p.1 p.2) p.2) ^ 2
        ∂((timeMeasure s).prod stdWienerInfinitePi) ≤ 3 * (T : ℝ) * L ^ 2 * I_Y := by
      calc 3 * (s : ℝ) * ∫ p, (bCtrl p.1 (Y₁ p.1 p.2) p.2 - bCtrl p.1 (Y₂ p.1 p.2) p.2) ^ 2
            ∂((timeMeasure s).prod stdWienerInfinitePi)
          ≤ 3 * (s : ℝ) * (L ^ 2 * I_Y) :=
            mul_le_mul_of_nonneg_left (hdr_le s) (by positivity)
        _ ≤ 3 * (T : ℝ) * (L ^ 2 * I_Y) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 3 * (T : ℝ) * L ^ 2 * I_Y := by ring
    have hm2 : 3 * ∫ p, (σCtrl p.1 (Y₁ p.1 p.2) p.2 * ϑ p.1 p.2 -
          σCtrl p.1 (Y₂ p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2
        ∂((timeMeasure s).prod stdWienerInfinitePi) ≤ 12 * M ^ 2 * L ^ 2 * I_Y := by
      have h3 : 3 * ∫ p, (σCtrl p.1 (Y₁ p.1 p.2) p.2 * ϑ p.1 p.2 -
            σCtrl p.1 (Y₂ p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2
          ∂((timeMeasure s).prod stdWienerInfinitePi) ≤ 3 * (M ^ 2 * L ^ 2 * I_Y) :=
        mul_le_mul_of_nonneg_left (hdf_le s) (by norm_num)
      have hnn : 0 ≤ M ^ 2 * L ^ 2 * I_Y := by positivity
      linarith
    have hK_eq : K * I_Y = 3 * (T : ℝ) * L ^ 2 * I_Y + 12 * M ^ 2 * L ^ 2 * I_Y := by
      dsimp only [K, M]; ring
    linarith
  · have h1 := hZ.integral_sq_sSup_abs_le ae_continuous_unit_gluedWiener T
    simp only [Pi.sub_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero, zero_add, Fintype.card_unique, Nat.cast_one, mul_one,
      Fintype.sum_unique] at h1
    set I_Y := ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 ∂((timeMeasure T).prod stdWienerInfinitePi)
    have hm1 := mul_le_mul_of_nonneg_left (hdr_le T) (by positivity : (0 : ℝ) ≤ 3 * (T : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left (hdf_le T) (by norm_num : (0 : ℝ) ≤ 12)
    have hK_eq : K * I_Y = 3 * (T : ℝ) * (L ^ 2 * I_Y) + 12 * (M ^ 2 * L ^ 2 * I_Y) := by
      dsimp only [K, M]; ring
    linarith

private lemma summable_sqrt_pow_div_factorial_1d (C₀ R : ℝ) (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ Real.sqrt (C₀ * R ^ m / (m.factorial : ℝ))) := by
  have hdom : Summable (fun m : ℕ ↦ C₀ * (4 * R) ^ m / (m.factorial : ℝ) + (2⁻¹ : ℝ) ^ m) :=
    (((Real.summable_pow_div_factorial (4 * R)).mul_left C₀).congr fun _ ↦ by ring).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun m ↦ ?_) hdom
  set z := C₀ * R ^ m / (m.factorial : ℝ)
  have hz : 0 ≤ z := by positivity
  have hsq : (Real.sqrt z) ^ 2 = z := Real.sq_sqrt hz
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h4m : (2 : ℝ) ^ m * ((2 : ℝ) ^ m * z) = C₀ * (4 * R) ^ m / (m.factorial : ℝ) := by
    dsimp only [z]; rw [← mul_assoc, ← mul_pow]; norm_num; ring
  have h1 : 2 * (2 : ℝ) ^ m * Real.sqrt z ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * z) + 1 := by
    have h0 : 0 ≤ ((2 : ℝ) ^ m * Real.sqrt z - 1) ^ 2 := sq_nonneg _
    have hex : ((2 : ℝ) ^ m * Real.sqrt z - 1) ^ 2 =
        (2 : ℝ) ^ m * ((2 : ℝ) ^ m * z) - 2 * (2 : ℝ) ^ m * Real.sqrt z + 1 := by
      calc ((2 : ℝ) ^ m * Real.sqrt z - 1) ^ 2
          = ((2 : ℝ) ^ m) ^ 2 * (Real.sqrt z) ^ 2 - 2 * (2 : ℝ) ^ m * Real.sqrt z + 1 := by ring
        _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * z) - 2 * (2 : ℝ) ^ m * Real.sqrt z + 1 := by
            rw [hsq]; ring
    linarith
  have h2 : Real.sqrt z ≤ ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * z) + 1) / (2 * (2 : ℝ) ^ m) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine h2.trans ?_
  rw [add_div, h4m]
  have h3 : (C₀ * (4 * R) ^ m / (m.factorial : ℝ)) / (2 * (2 : ℝ) ^ m) ≤
      C₀ * (4 * R) ^ m / (m.factorial : ℝ) := div_le_self (by positivity) (by linarith)
  have h4 : 1 / (2 * (2 : ℝ) ^ m) ≤ (2⁻¹ : ℝ) ^ m := by
    rw [inv_pow, one_div]; exact inv_anti₀ h2m (by linarith)
  linarith

private lemma eLpNorm_two_le_ofReal_sqrt_1d {f : SingleWienerSpace → ℝ}
    (hf : MemLp f 2 stdWienerInfinitePi) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫ ω, (f ω) ^ 2 ∂stdWienerInfinitePi ≤ B) :
    eLpNorm f 2 stdWienerInfinitePi ≤ ENNReal.ofReal (Real.sqrt B) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂stdWienerInfinitePi =
      ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂stdWienerInfinitePi) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    change ‖f ω‖ₑ ^ ((2 : ℕ) : ℝ) = ENNReal.ofReal (f ω ^ 2)
    rw [ENNReal.rpow_natCast, ← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hlint]
  calc (ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂stdWienerInfinitePi)) ^ (2⁻¹ : ℝ)
      ≤ (ENNReal.ofReal B) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt B) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB (by positivity), Real.sqrt_eq_rpow, one_div]

private lemma gSDEPicard_horizon_envelope {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl) (T : ℝ≥0) :
    let Y := gSDEPicardIter ϑ x bCtrl σCtrl
    let Δ (m : ℕ) : ℝ≥0 → SingleWienerSpace → ℝ := Y (m + 1) - Y m
    let S (m : ℕ) (ω : SingleWienerSpace) : ℝ := sSup ((fun s ↦ |Δ m s ω|) '' Set.Icc 0 T)
    (∀ m : ℕ, MemLp (S m) 2 stdWienerInfinitePi) ∧
      MemLp (fun ω ↦ ∑' m : ℕ, S m ω) 2 stdWienerInfinitePi ∧
      ∀ᵐ ω ∂stdWienerInfinitePi,
        (∀ m : ℕ, Continuous (fun t ↦ Δ m t ω)) ∧
        (∀ m : ℕ, 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, |Δ m s ω| ≤ S m ω) ∧
        Summable (fun m : ℕ ↦ S m ω) := by
  intro Y Δ S
  let P := stdWienerInfinitePi
  have ⟨_, _, ⟨L, _hL, hL_lip⟩, _, _⟩ := hLip
  choose a_m d_m hY using isMultiItoProcess_gSDEPicardIter hϑ x hLip
  have hΔ (m : ℕ) := isMultiItoProcess_sub_unit (hY (m + 1)) (hY m)
  have hSm_lp (m : ℕ) : MemLp (S m) 2 P :=
    (hΔ m).memLp_sSup_abs_Icc ae_continuous_unit_gluedWiener T
  set K : ℝ := (3 * (T : ℝ) + 12 * (max |σLow| |σHigh|) ^ 2) * L ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let C₀ : ℝ := ∫ ω, (S 0 ω) ^ 2 ∂P
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep (m : ℕ) := gSDEPicardStep_sub_bounds hϑ x hLip hL_lip
    ((hY (m + 1)).brownianIntegrable ae_continuous_unit_gluedWiener)
    ((hY m).brownianIntegrable ae_continuous_unit_gluedWiener) T
  have hdecay : ∀ m : ℕ,
      (∀ s ≤ T, ∫ ω, (Δ m s ω) ^ 2 ∂P ≤ C₀ * (K * (s : ℝ)) ^ m / (m.factorial : ℝ)) ∧
        ∫ ω, (S m ω) ^ 2 ∂P ≤ C₀ * (K * (T : ℝ)) ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      refine ⟨fun s hsT ↦ ?_, le_rfl⟩
      refine integral_mono_ae ((hΔ 0).memLp_X s).integrable_sq (hSm_lp 0).integrable_sq
        ((hΔ 0).ae_continuous_X.mono fun ω hω ↦ ?_)
      dsimp only; rw [← sq_abs (Δ 0 s ω)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨s, ⟨zero_le, hsT⟩, rfl⟩) 2
    | succ m ih =>
      have hprod_le : ∀ s ≤ T, ∫ p, (Δ m p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) ≤
          C₀ * K ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := fun s hsT ↦ by
        have hΔ_tm : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (Δ m p.1 p.2) ^ 2)
            ((timeMeasure s).prod P) :=
          ((hΔ m).memLp_timeMeasure ae_continuous_unit_gluedWiener s).integrable_sq
        rw [integral_prod _ hΔ_tm, timeMeasure_eq_nnvolume_restrict]
        have hpow_int : IntegrableOn (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) (Set.Ioc 0 s) nnvolume := by
          rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
          exact (MemLp.of_bound (NNReal.continuous_coe.measurable.pow_const m).aestronglyMeasurable
            ((s : ℝ) ^ m) (by
              rw [timeMeasure_eq_nnvolume_restrict]
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              rw [Real.norm_of_nonneg (pow_nonneg u.coe_nonneg m)]
              exact pow_le_pow_left₀ u.coe_nonneg (NNReal.coe_le_coe.mpr hu.2) m)).integrable
            one_le_two
        calc ∫ u in Set.Ioc 0 s, (∫ ω, (Δ m u ω) ^ 2 ∂P) ∂nnvolume
            ≤ ∫ u in Set.Ioc 0 s, ((C₀ * K ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m) ∂nnvolume := by
              refine integral_mono_ae
                (by simpa only [← timeMeasure_eq_nnvolume_restrict] using hΔ_tm.integral_prod_left)
                (hpow_int.const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact (ih.1 u (hu.2.trans hsT)).trans_eq (by
                calc C₀ * (K * (u : ℝ)) ^ m / (m.factorial : ℝ)
                    = C₀ * (K ^ m * (u : ℝ) ^ m) / (m.factorial : ℝ) := by
                        congr 2; exact mul_pow K (u : ℝ) m
                  _ = C₀ * K ^ m / (m.factorial : ℝ) * (u : ℝ) ^ m := by ring)
          _ = (C₀ * K ^ m / (m.factorial : ℝ)) * ((s : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
              rw [integral_const_mul, setIntegral_Ioc_coe_pow_nnvolume]
          _ = C₀ * K ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; ring
      refine ⟨fun s hsT ↦ ?_, ?_⟩
      · calc ∫ ω, (Δ (m + 1) s ω) ^ 2 ∂P
            ≤ K * ∫ p, (Δ m p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := (hstep m).1 s hsT
          _ ≤ K * (C₀ * K ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hprod_le s hsT) hK_nn
          _ = C₀ * ((K * K ^ m) * (s : ℝ) ^ (m + 1)) / ((m + 1).factorial : ℝ) := by ring
          _ = C₀ * (K * (s : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [← pow_succ', ← mul_pow]
      · calc ∫ ω, (S (m + 1) ω) ^ 2 ∂P
            ≤ K * ∫ p, (Δ m p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := (hstep m).2
          _ ≤ K * (C₀ * K ^ m * (T : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hprod_le T le_rfl) hK_nn
          _ = C₀ * ((K * K ^ m) * (T : ℝ) ^ (m + 1)) / ((m + 1).factorial : ℝ) := by ring
          _ = C₀ * (K * (T : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [← pow_succ', ← mul_pow]
  let bnd (m : ℕ) : ℝ := Real.sqrt (C₀ * (K * (T : ℝ)) ^ m / (m.factorial : ℝ))
  have hbnd_sum : Summable bnd :=
    summable_sqrt_pow_div_factorial_1d C₀ (K * (T : ℝ)) hC₀_nn (by positivity)
  have htsum_ne_top : (∑' m : ℕ, eLpNorm (S m) 2 P) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt
      (tsum_le_tsum fun m ↦ eLpNorm_two_le_ofReal_sqrt_1d (hSm_lp m) (by positivity) (hdecay m).2)
      ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _) hbnd_sum]
    exact ENNReal.ofReal_lt_top
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let g (m : ℕ) : Lp ℝ 2 P := (hSm_lp m).toLp (S m)
  have hg_ne_top : (∑' m : ℕ, ‖g m‖ₑ) ≠ ⊤ := by simpa only [g, Lp.eNorm_toLp] using htsum_ne_top
  have hStot_lp : MemLp (fun ω ↦ ∑' m : ℕ, S m ω) 2 P :=
    (Lp.memLp (∑' m : ℕ, g m)).ae_eq (by
      filter_upwards [Lp.coeFn_tsum hg_ne_top,
        ae_all_iff.mpr fun m ↦ (hSm_lp m).coeFn_toLp] with ω h1 h2
      exact h1.trans (tsum_congr h2))
  refine ⟨hSm_lp, hStot_lp, ?_⟩
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ (hΔ m).ae_continuous_X,
    summable_norm_of_tsum_eLpNorm_ne_top one_le_two htsum_ne_top] with ω hc hsum_n
  have hS_props (m : ℕ) : 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, |Δ m s ω| ≤ S m ω := by
    have hbdd : BddAbove ((fun s ↦ |Δ m s ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image (hc m).abs).bddAbove
    exact ⟨(abs_nonneg (Δ m 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
      fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩⟩
  exact ⟨hc, hS_props, hsum_n.congr fun m ↦ Real.norm_of_nonneg (hS_props m).1⟩

private lemma gSDEPicardIter_eq_init_add_sum (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) (N : ℕ) (t : ℝ≥0) (ω : SingleWienerSpace) :
    gSDEPicardIter ϑ x bCtrl σCtrl N t ω =
      x + ∑ m ∈ Finset.range N,
        (gSDEPicardIter ϑ x bCtrl σCtrl (m + 1) t ω - gSDEPicardIter ϑ x bCtrl σCtrl m t ω) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring

/-- Global strong existence for controlled 1D $G$-SDEs under any admissible volatility scenario
`ϑ` and Carathéodory Lipschitz coefficients `(bCtrl, σCtrl)`. -/
theorem exists_isStrongGSDESolution {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl) :
    ∃ X : ℝ≥0 → SingleWienerSpace → ℝ, IsStrongGSDESolution ϑ x bCtrl σCtrl X := by
  let P := stdWienerInfinitePi
  let Y := gSDEPicardIter ϑ x bCtrl σCtrl
  let Δ (m : ℕ) : ℝ≥0 → SingleWienerSpace → ℝ := Y (m + 1) - Y m
  let X : ℝ≥0 → SingleWienerSpace → ℝ := fun t ω ↦ x + ∑' m : ℕ, Δ m t ω
  have ⟨_, _, ⟨L, _hL, hL_lip⟩, _, _⟩ := hLip
  choose a_m d_m hY using isMultiItoProcess_gSDEPicardIter hϑ x hLip
  have hΔ (m : ℕ) := isMultiItoProcess_sub_unit (hY (m + 1)) (hY m)
  have hX_pred : IsStronglyPredictable singleWienerFiltration X := by
    let _ : MeasurableSpace (ℝ≥0 × SingleWienerSpace) := singleWienerFiltration.predictable
    have hinit : IsStronglyPredictable singleWienerFiltration (fun _ (_ : SingleWienerSpace) ↦ x) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const)
    exact hinit.add (StronglyMeasurable.tsum fun m ↦ (hΔ m).isStronglyPredictable_X)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦
      (gSDEPicard_horizon_envelope hϑ x hLip (n : ℝ≥0)).2.2] with ω hω
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hcontOn : ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 (n : ℝ≥0)) :=
      continuousOn_const.add (continuousOn_tsum (fun m ↦ ((hω n).1 m).continuousOn) (hω n).2.2
        fun m s hs ↦ by rw [Real.norm_eq_abs]; exact ((hω n).2.1 m).2 s hs)
    exact hcontOn.continuousAt
      (Filter.mem_of_superset (Iic_mem_nhds hn) fun s hs ↦ ⟨zero_le, hs⟩)
  have hrem (T : ℝ≥0) : ∃ rem : ℕ → SingleWienerSpace → ℝ,
      (∀ N, MemLp (rem N) 2 P) ∧ MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) ∧
      MemLp (X T) 2 P ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ, 0 ≤ rem N ω ∧ ∀ s ∈ Set.Icc 0 T, |Y N s ω - X s ω| ≤ rem N ω) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
    obtain ⟨hSm_lp, hStot_lp, hae_env⟩ := gSDEPicard_horizon_envelope hϑ x hLip T
    let S (m : ℕ) (ω : SingleWienerSpace) : ℝ := sSup ((fun s ↦ |Δ m s ω|) '' Set.Icc 0 T)
    let Stot (ω : SingleWienerSpace) : ℝ := ∑' m : ℕ, S m ω
    let rem (N : ℕ) (ω : SingleWienerSpace) : ℝ := Stot ω - ∑ m ∈ Finset.range N, S m ω
    have hrem_lp (N : ℕ) : MemLp (rem N) 2 P :=
      hStot_lp.sub (memLp_finsetSum (Finset.range N) fun m _ ↦ hSm_lp m)
    have hae_bds : ∀ᵐ ω ∂P, ∀ N : ℕ, 0 ≤ rem N ω ∧ rem N ω ≤ Stot ω ∧
        ∀ s ∈ Set.Icc 0 T, |X s ω| ≤ |x| + Stot ω ∧ |Y N s ω - X s ω| ≤ rem N ω := by
      filter_upwards [hae_env] with ω ⟨_, hS_bds, hS_sum⟩ N
      have hS_nn (m : ℕ) : 0 ≤ S m ω := (hS_bds m).1
      refine ⟨sub_nonneg.mpr (hS_sum.sum_le_tsum (Finset.range N) fun m _ ↦ hS_nn m),
        sub_le_self _ (Finset.sum_nonneg fun m _ ↦ hS_nn m), fun s hs ↦ ?_⟩
      have hΔ_le (m : ℕ) : ‖Δ m s ω‖ ≤ S m ω := by rw [Real.norm_eq_abs]; exact (hS_bds m).2 s hs
      have hΔ_sum_n : Summable (fun m : ℕ ↦ ‖Δ m s ω‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hΔ_le hS_sum
      have hX_le : |X s ω| ≤ |x| + Stot ω := by
        have hts : |∑' m : ℕ, Δ m s ω| ≤ Stot ω := by
          simpa only [Real.norm_eq_abs] using
            (norm_tsum_le_tsum_norm hΔ_sum_n).trans (hΔ_sum_n.tsum_le_tsum hΔ_le hS_sum)
        exact (abs_add_le x _).trans (add_le_add_right hts |x|)
      have hdiff_eq : X s ω - Y N s ω = ∑' k : ℕ, Δ (k + N) s ω := by
        have hYN := gSDEPicardIter_eq_init_add_sum ϑ x bCtrl σCtrl N s ω
        have hsplit := hΔ_sum_n.of_norm.sum_add_tsum_nat_add N
        simp only [X, Y, Δ, Pi.sub_apply] at hYN hsplit ⊢
        linarith
      have htail_S : ∑' k : ℕ, S (k + N) ω = rem N ω := by
        have hsplit := hS_sum.sum_add_tsum_nat_add N
        dsimp only [rem, Stot] at hsplit ⊢
        linarith
      have hdiff_le : |Y N s ω - X s ω| ≤ rem N ω := by
        rw [abs_sub_comm, hdiff_eq, ← htail_S]
        have hshift_n : Summable (fun k : ℕ ↦ ‖Δ (k + N) s ω‖) :=
          (summable_nat_add_iff N).mpr hΔ_sum_n
        simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hshift_n).trans
          (hshift_n.tsum_le_tsum (fun k ↦ hΔ_le (k + N)) ((summable_nat_add_iff N).mpr hS_sum))
      exact ⟨hX_le, hdiff_le⟩
    have hdom_lp : MemLp (fun ω ↦ |x| + Stot ω) 2 P := (memLp_const |x|).add hStot_lp
    have hXT_lp : MemLp (X T) 2 P :=
      hdom_lp.mono (((hX_pred.stronglyAdapted T).mono
        (singleWienerFiltration.le T)).aestronglyMeasurable) (hae_bds.mono fun ω hω ↦ by
          have hb0 := (hω 0).2.2 T ⟨zero_le, le_rfl⟩
          rw [Real.norm_eq_abs, Real.norm_of_nonneg ((abs_nonneg _).trans hb0.1)]; exact hb0.1)
    have hX_tm_lp : MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) := by
      have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
        rw [timeMeasure_eq_nnvolume_restrict]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
      refine (hdom_lp.comp_snd (timeMeasure T)).mono
        (hX_pred.mono singleWienerFiltration.predictable_le_prod).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae,
        Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_bds] with p hp1 hp2
      have hb0 := (hp2 0).2.2 p.1 ⟨zero_le, hp1⟩
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
        Real.norm_of_nonneg ((abs_nonneg _).trans hb0.1)]
      exact hb0.1
    have hrem_lim : Tendsto (fun N : ℕ ↦ ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence (bound := fun ω ↦ (Stot ω) ^ 2)
        (fun N ↦ (hrem_lp N).integrable_sq.aestronglyMeasurable) hStot_lp.integrable_sq
        (fun N ↦ hae_bds.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hω N).1 (hω N).2.1 2)
        (hae_env.mono fun ω ⟨_, _, hS_sum⟩ ↦ by
          have ht0 : Tendsto (fun N ↦ Stot ω - ∑ m ∈ Finset.range N, S m ω)
              atTop (𝓝 (Stot ω - Stot ω)) :=
            tendsto_const_nhds.sub hS_sum.hasSum.tendsto_sum_nat
          have ht : Tendsto (fun N ↦ rem N ω) atTop (𝓝 0) := by
            simpa only [rem, sub_self] using ht0
          simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ht.pow 2)
      rwa [integral_const, smul_zero] at hlim
    exact ⟨rem, hrem_lp, hX_tm_lp, hXT_lp,
      hae_bds.mono fun ω hω N ↦ ⟨(hω N).1, fun s hs ↦ ((hω N).2.2 s hs).2⟩, hrem_lim⟩
  have hX_bi : BrownianIntegrable singleWienerFiltration P X :=
    ⟨hX_pred, fun T ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      exact (hrem T).choose_spec.2.1⟩
  let Z := gSDEPicardStep ϑ x bCtrl σCtrl X
  have hZ := isMultiItoProcess_gSDEPicardStep hϑ x hLip hX_bi
  refine ⟨X, isStrongGSDESolution_iff.mpr (isMultiItoProcess_iff.mpr
    ⟨stronglyMeasurable_const, memLp_const x, hX_pred, hX_cont,
      fun t ↦ (hrem t).choose_spec.2.2.1, hZ.brownianIntegrable_drift, hZ.brownianIntegrable_diff,
      fun t ↦ ?_⟩)⟩
  obtain ⟨rem, hrem_lp, hX_tm_lp, hXt_lp, hae_rem, hrem_lim⟩ := hrem t
  let K : ℝ := (3 * (t : ℝ) + 12 * (max |σLow| |σHigh|) ^ 2) * L ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hZt_lp := hZ.memLp_X t
  have hXZ_int : Integrable (fun ω ↦ (X t ω - Z t ω) ^ 2) P :=
    (hXt_lp.sub hZt_lp).integrable_sq
  have hle_seq (N : ℕ) : ∫ ω, (X t ω - Z t ω) ^ 2 ∂P ≤
      2 * (∫ ω, (rem (N + 1) ω) ^ 2 ∂P) + 2 * K * (t : ℝ) * (∫ ω, (rem N ω) ^ 2 ∂P) := by
    have hstepN := (gSDEPicardStep_sub_bounds hϑ x hLip hL_lip
      ((hY N).brownianIntegrable ae_continuous_unit_gluedWiener) hX_bi t).1 t le_rfl
    have h1_int : Integrable (fun ω ↦ (X t ω - Y (N + 1) t ω) ^ 2) P :=
      (hXt_lp.sub ((hY (N + 1)).memLp_X t)).integrable_sq
    have h2_int : Integrable (fun ω ↦ (Y (N + 1) t ω - Z t ω) ^ 2) P :=
      (((hY (N + 1)).memLp_X t).sub hZt_lp).integrable_sq
    have htri : ∫ ω, (X t ω - Z t ω) ^ 2 ∂P ≤
        2 * (∫ ω, (X t ω - Y (N + 1) t ω) ^ 2 ∂P) +
          2 * (∫ ω, (Y (N + 1) t ω - Z t ω) ^ 2 ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (h1_int.const_mul 2) (h2_int.const_mul 2)]
      refine integral_mono hXZ_int ((h1_int.const_mul 2).add (h2_int.const_mul 2)) fun ω ↦ ?_
      dsimp only
      nlinarith [sq_nonneg ((X t ω - Y (N + 1) t ω) - (Y (N + 1) t ω - Z t ω))]
    have h1_le : ∫ ω, (X t ω - Y (N + 1) t ω) ^ 2 ∂P ≤ ∫ ω, (rem (N + 1) ω) ^ 2 ∂P :=
      integral_mono_ae h1_int (hrem_lp (N + 1)).integrable_sq (hae_rem.mono fun ω hω ↦ by
        dsimp only
        rw [← sq_abs (X t ω - _), abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hω (N + 1)).2 t ⟨zero_le, le_rfl⟩) 2)
    have h2_prod : ∫ p, (Y N p.1 p.2 - X p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
        (t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P := by
      have hdiff_int := (((hY N).memLp_timeMeasure ae_continuous_unit_gluedWiener t).sub
        hX_tm_lp).integrable_sq
      have hs_ae : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
        rw [timeMeasure_eq_nnvolume_restrict]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
      have hdom_prod := ((hrem_lp N).comp_snd (timeMeasure t)).integrable_sq
      calc ∫ p, (Y N p.1 p.2 - X p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)
          ≤ ∫ p, (rem N p.2) ^ 2 ∂((timeMeasure t).prod P) := by
            refine integral_mono_ae hdiff_int hdom_prod ?_
            filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae,
              Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
            rw [← sq_abs (Y N p.1 p.2 - X p.1 p.2)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hp2 N).2 p.1 ⟨zero_le, hp1⟩) 2
        _ = (t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P := by
            rw [integral_prod _ hdom_prod]
            simp only [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
              ENNReal.coe_toReal]
    have hm := mul_le_mul_of_nonneg_left h2_prod hK_nn
    have hstepN' : ∫ ω, (Y (N + 1) t ω - Z t ω) ^ 2 ∂P ≤
        K * ((t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P) := hstepN.trans hm
    linarith
  have hlim0 : Tendsto (fun N : ℕ ↦ 2 * (∫ ω, (rem (N + 1) ω) ^ 2 ∂P) +
      2 * K * (t : ℝ) * (∫ ω, (rem N ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa using ((hrem_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
      (hrem_lim.const_mul (2 * K * (t : ℝ)))
  have hsq0 : ∫ ω, (X t ω - Z t ω) ^ 2 ∂P = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0
      (Filter.Eventually.of_forall hle_seq))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hXZ_int).mp hsq0]
    with ω hω
  have h0 : X t ω - Z t ω = 0 := sq_eq_zero_iff.mp hω
  simp only [Fintype.sum_unique]
  exact sub_eq_zero.mp h0

/-- Canonical strong solution of the controlled 1D $G$-SDE (defaulting to the constant initial
process `fun _ _ ↦ x` outside the existence domain). -/
def strongGSDESolution (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) :
    ℝ≥0 → SingleWienerSpace → ℝ := by
  classical
  exact if h : ∃ X, IsStrongGSDESolution ϑ x bCtrl σCtrl X then h.choose else fun _ _ ↦ x

/-- Definitional unfolding of `strongGSDESolution`. -/
theorem strongGSDESolution_def (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (x : ℝ)
    (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ) :
    strongGSDESolution ϑ x bCtrl σCtrl = by
      classical
      exact if h : ∃ X, IsStrongGSDESolution ϑ x bCtrl σCtrl X then h.choose else fun _ _ ↦ x := by
  rfl

/-- Under an admissible volatility scenario `ϑ` and Lipschitz coefficients `(bCtrl, σCtrl)`,
`strongGSDESolution ϑ x bCtrl σCtrl` solves `IsStrongGSDESolution`. -/
theorem isStrongGSDESolution_strongGSDESolution {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl) :
    IsStrongGSDESolution ϑ x bCtrl σCtrl (strongGSDESolution ϑ x bCtrl σCtrl) := by
  classical
  rw [strongGSDESolution_def]
  split_ifs with hex
  · exact hex.choose_spec
  · exact absurd (exists_isStrongGSDESolution hϑ x hLip) hex

/-- Any strong solution `X` is indistinguishable from `strongGSDESolution ϑ x bCtrl σCtrl` under
Lipschitz coefficients and admissible volatility. -/
theorem indist_strongGSDESolution {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl)
    {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) :
    X ≡ᵐ[stdWienerInfinitePi] strongGSDESolution ϑ x bCtrl σCtrl :=
  hX.indist hϑ hLip (isStrongGSDESolution_strongGSDESolution hϑ x hLip)

private lemma memLp_comp_lipschitz_at_time {f : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hf_pred : ∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ f t y ω))
    {L : ℝ} (hL : 0 ≤ L) (hf_lip : ∀ t y₁ y₂ ω, |f t y₁ ω - f t y₂ ω| ≤ L * |y₁ - y₂|)
    {X : ℝ≥0 → SingleWienerSpace → ℝ} (hX_pred : IsStronglyPredictable singleWienerFiltration X)
    {s : ℝ≥0} (hXs : MemLp (X s) 2 stdWienerInfinitePi)
    (hf0_s : MemLp (fun ω ↦ f s 0 ω) 2 stdWienerInfinitePi) :
    MemLp (fun ω ↦ f s (X s ω) ω) 2 stdWienerInfinitePi := by
  have hf_pred_X := isStronglyPredictable_comp_lipschitz hf_pred hL hf_lip hX_pred
  have hm : AEStronglyMeasurable (fun ω ↦ f s (X s ω) ω) stdWienerInfinitePi :=
    ((hf_pred_X.stronglyAdapted s).mono (singleWienerFiltration.le s)).aestronglyMeasurable
  refine (hf0_s.abs.add (hXs.abs.const_mul L)).mono hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  change |f s (X s ω) ω| ≤ ‖|f s 0 ω| + L * |X s ω|‖
  have h1 := hf_lip s (X s ω) 0 ω
  have h2 := abs_sub_abs_le_abs_sub (f s (X s ω) ω) (f s 0 ω)
  have hnn : 0 ≤ |f s 0 ω| + L * |X s ω| := by positivity
  rw [sub_zero] at h1
  rw [Real.norm_of_nonneg hnn]
  linarith

private lemma integral_sq_comp_lipschitz_le {f : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hf_pred : ∀ y : ℝ, IsStronglyPredictable singleWienerFiltration (fun t ω ↦ f t y ω))
    {L : ℝ} (hL : 0 ≤ L) (hf_lip : ∀ t y₁ y₂ ω, |f t y₁ ω - f t y₂ ω| ≤ L * |y₁ - y₂|)
    {X : ℝ≥0 → SingleWienerSpace → ℝ} (hX_pred : IsStronglyPredictable singleWienerFiltration X)
    {s : ℝ≥0} (hXs : MemLp (X s) 2 stdWienerInfinitePi)
    (hf0_s : MemLp (fun ω ↦ f s 0 ω) 2 stdWienerInfinitePi) :
    ∫ ω, (f s (X s ω) ω) ^ 2 ∂stdWienerInfinitePi ≤
      2 * ∫ ω, (f s 0 ω) ^ 2 ∂stdWienerInfinitePi +
        2 * L ^ 2 * ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi := by
  have hfs := memLp_comp_lipschitz_at_time hf_pred hL hf_lip hX_pred hXs hf0_s
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf0_s.integrable_sq.const_mul 2) (hXs.integrable_sq.const_mul (2 * L ^ 2))]
  refine integral_mono hfs.integrable_sq
    ((hf0_s.integrable_sq.const_mul 2).add (hXs.integrable_sq.const_mul (2 * L ^ 2))) fun ω ↦ ?_
  have h1 : |f s (X s ω) ω - f s 0 ω| ≤ L * |X s ω| := by
    simpa only [sub_zero] using hf_lip s (X s ω) 0 ω
  have h2 := abs_sub_abs_le_abs_sub (f s (X s ω) ω) (f s 0 ω)
  have htri : |f s (X s ω) ω| ≤ |f s 0 ω| + L * |X s ω| := by linarith
  have hsq : (f s (X s ω) ω) ^ 2 ≤ (|f s 0 ω| + L * |X s ω|) ^ 2 := by
    rw [← sq_abs (f s (X s ω) ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hsq2 : (|f s 0 ω| + L * |X s ω|) ^ 2 ≤ 2 * (f s 0 ω) ^ 2 + 2 * L ^ 2 * (X s ω) ^ 2 := by
    have h0 : 0 ≤ (|f s 0 ω| - L * |X s ω|) ^ 2 := sq_nonneg _
    have hexp : (|f s 0 ω| - L * |X s ω|) ^ 2 =
        (f s 0 ω) ^ 2 - 2 * |f s 0 ω| * (L * |X s ω|) + L ^ 2 * (X s ω) ^ 2 := by
      calc (|f s 0 ω| - L * |X s ω|) ^ 2
          = |f s 0 ω| ^ 2 - 2 * |f s 0 ω| * (L * |X s ω|) + L ^ 2 * |X s ω| ^ 2 := by ring
        _ = _ := by rw [sq_abs, sq_abs]
    have hexp2 : (|f s 0 ω| + L * |X s ω|) ^ 2 =
        (f s 0 ω) ^ 2 + 2 * |f s 0 ω| * (L * |X s ω|) + L ^ 2 * (X s ω) ^ 2 := by
      calc (|f s 0 ω| + L * |X s ω|) ^ 2
          = |f s 0 ω| ^ 2 + 2 * |f s 0 ω| * (L * |X s ω|) + L ^ 2 * |X s ω| ^ 2 := by ring
        _ = _ := by rw [sq_abs, sq_abs]
    linarith
  exact hsq.trans hsq2

/-- Scenario-uniform compact-horizon running-supremum $L^2$ bound for any strong solution `X` of a
Lipschitz 1D $G$-SDE: if `bCtrl · 0 ·` and `σCtrl · 0 ·` belong to `L²(stdWienerInfinitePi)` at
all times `s ≤ T`, then there is a bound `C ≥ 0` independent of `ϑ` such that
`∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) ^ 2 ∂stdWienerInfinitePi ≤ C`. -/
theorem IsStrongGSDESolution.integral_sq_sSup_le {σLow σHigh : ℝ} (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl) (T : ℝ≥0)
    (hb0_lp : ∀ s ≤ T, MemLp (fun ω ↦ bCtrl s 0 ω) 2 stdWienerInfinitePi)
    (hσ0_lp : ∀ s ≤ T, MemLp (fun ω ↦ σCtrl s 0 ω) 2 stdWienerInfinitePi) :
    ∃ C ≥ 0, ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ X, IsStrongGSDESolution ϑ x bCtrl σCtrl X →
        ∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) ^ 2 ∂stdWienerInfinitePi ≤ C := by
  let P := stdWienerInfinitePi
  obtain ⟨hb_p, hσ_p, ⟨L, hL, hL_lip⟩, hb0, hσ0⟩ := hLip
  let Mσ := max |σLow| |σHigh|
  have hMσ : 0 ≤ Mσ := (abs_nonneg σLow).trans (le_max_left _ _)
  let C₀ : ℝ := 2 * (1 + Mσ ^ 2) * max 1 (L ^ 2)
  have hC₀ : 0 ≤ C₀ := by positivity
  let ε (s : ℝ≥0) : ℝ := (∫ ω, (bCtrl s 0 ω) ^ 2 ∂P) + ∫ ω, (σCtrl s 0 ω) ^ 2 ∂P
  have hε_nn (s : ℝ≥0) (_ : s ≤ T) : 0 ≤ ε s :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hε_int : Integrable ε (timeMeasure T) :=
    (hb0.memLp_timeMeasure T).integrable_sq.integral_prod_left.add
      (hσ0.memLp_timeMeasure T).integrable_sq.integral_prod_left
  let K : ℝ := 3 * C₀ * ((T : ℝ) + 1)
  let M : ℝ := 3 * C₀ * ((T : ℝ) + 4)
  let B : ℝ := (3 * x ^ 2 + M * ∫ s in Set.Ioc 0 T, ε s ∂nnvolume) *
    (1 + M * (T : ℝ) * Real.exp (K * (T : ℝ)))
  have hIε_nn : 0 ≤ ∫ s in Set.Ioc 0 T, ε s ∂nnvolume :=
    integral_nonneg fun _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨B, hB_nn, fun ϑ hϑ X hX ↦ ?_⟩
  have hm := isStrongGSDESolution_iff.mp hX
  have hbound := hm.integral_sq_sSup_abs_le_of_coeff_sq_le ae_continuous_unit_gluedWiener hC₀
    hε_nn hε_int fun s hsT ↦ ?_
  · simp only [Fintype.card_unique, Nat.cast_one, mul_one, integral_const, measure_univ,
      ENNReal.toReal_one, Measure.real, smul_eq_mul, one_mul] at hbound
    exact hbound
  · simp only [Fintype.sum_unique]
    have ha_le := integral_sq_comp_lipschitz_le hb_p hL (fun t y₁ y₂ ω ↦ (hL_lip t y₁ y₂ ω).1)
      hm.isStronglyPredictable_X (hm.memLp_X s) (hb0_lp s hsT)
    have hσ_le := integral_sq_comp_lipschitz_le hσ_p hL (fun t y₁ y₂ ω ↦ (hL_lip t y₁ y₂ ω).2)
      hm.isStronglyPredictable_X (hm.memLp_X s) (hσ0_lp s hsT)
    have hσ_s := memLp_comp_lipschitz_at_time hσ_p hL (fun t y₁ y₂ ω ↦ (hL_lip t y₁ y₂ ω).2)
      hm.isStronglyPredictable_X (hm.memLp_X s) (hσ0_lp s hsT)
    have hσϑ_int : Integrable (fun ω ↦ (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) P :=
      ((hσ_s.const_mul Mσ).mono
        (((hm.brownianIntegrable_diff ()).isStronglyPredictable.stronglyAdapted s).mono
          (singleWienerFiltration.le s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          change |σCtrl s (X s ω) ω * ϑ s ω| ≤ ‖Mσ * σCtrl s (X s ω) ω‖
          rw [abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hMσ, mul_comm Mσ]
          exact mul_le_mul_of_nonneg_left (hϑ.abs_le s ω) (abs_nonneg _))).integrable_sq
    have hb_le : ∫ ω, (σCtrl s (X s ω) ω * ϑ s ω) ^ 2 ∂P ≤
        Mσ ^ 2 * ∫ ω, (σCtrl s (X s ω) ω) ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono hσϑ_int (hσ_s.integrable_sq.const_mul (Mσ ^ 2)) fun ω ↦ ?_
      rw [mul_pow, ← sq_abs (ϑ s ω), mul_comm (Mσ ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hϑ.abs_le s ω) 2)
        (sq_nonneg _)
    have hLmax : L ^ 2 ≤ max 1 (L ^ 2) := le_max_right _ _
    have h1max : 1 ≤ max 1 (L ^ 2) := le_max_left _ _
    have hX_nn : 0 ≤ ∫ ω, (X s ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hb0_nn : 0 ≤ ∫ ω, (bCtrl s 0 ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hσ0_nn : 0 ≤ ∫ ω, (σCtrl s 0 ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hσ_nn : 0 ≤ ∫ ω, (σCtrl s (X s ω) ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hM_nn : 0 ≤ Mσ ^ 2 := sq_nonneg _
    have hC₀_1 : 2 * (1 + Mσ ^ 2) ≤ C₀ := by
      dsimp only [C₀]
      exact le_mul_of_one_le_right (by positivity) h1max
    have hC₀_L : 2 * (1 + Mσ ^ 2) * L ^ 2 ≤ C₀ := by
      dsimp only [C₀]
      exact mul_le_mul_of_nonneg_left hLmax (by positivity)
    dsimp only [ε]
    nlinarith

/-- Credal upper-expectation compact-horizon running-supremum $L^2$ bound for the canonical
strong solution `strongGSDESolution`. -/
theorem gUpperExp_sq_sSup_le {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh) (x : ℝ)
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hLip : IsLipschitzGSDECoeff bCtrl σCtrl) (T : ℝ≥0)
    (hb0_lp : ∀ s ≤ T, MemLp (fun ω ↦ bCtrl s 0 ω) 2 stdWienerInfinitePi)
    (hσ0_lp : ∀ s ≤ T, MemLp (fun ω ↦ σCtrl s 0 ω) 2 stdWienerInfinitePi) :
    ∃ C ≥ 0, gUpperExp σLow σHigh (fun ϑ ω ↦
      (sSup ((fun s ↦ |strongGSDESolution ϑ x bCtrl σCtrl s ω|) '' Set.Icc 0 T)) ^ 2) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := IsStrongGSDESolution.integral_sq_sSup_le x hLip T hb0_lp hσ0_lp
  exact ⟨C, hC, gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
    hbd ϑ hϑ _ (isStrongGSDESolution_strongGSDESolution hϑ x hLip)⟩

end ControlledGSDE

end Papers.arxiv_2506_13207

end
end
