module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Distributions

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Analytical Infrastructure for Constructive Non-Solvability on $\mathbb{H}_n$

This module provides the smooth compactly supported right-hand side `lewyF0`, the radial
pullback test-function operators `compTestℂ` and `liftTestℂ` on the rectangle `rectAB a b ⊆ ℂ`,
the polar-coordinate integral identity on `(x_0, y_0, t)`, and the pulled-back distribution
`lewyW` needed in `NonSolvability.lean` for the Lewy non-solvability of
`lewyFactorP n = -(X_1 - i Y_1) X_1`.

## Main declarations

- `lewyPhi`, `lewyG`, `lewyGInt`, `lewyF0`: smooth compactly supported datum `f₀` on
  `CRHeisenberg n` and its vertical antiderivative `G`.
- `rectAB`, `pullbackMap`, `otherHorizCut`, `boxCompact`, `compTestℂ`, `liftTestℂ`:
  pullback test-function operators `𝓓(rectAB a b, ℂ) →L[ℂ] 𝓓(Ω, ℂ)` and the intertwining
  identity for `-(X_1 - i Y_1)`.
- `lewyW`, `lewyW_cauchyRiemann`, `lewyW_vanish_re_neg`: pulled-back distribution `W` on
  `rectAB a b` and its Cauchy–Riemann equation `(∂_s + i ∂_t) W = -π 1_{s > 0} g(t)`.
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff LineDeriv Topology

public section

namespace Papers.arxiv_2512_11806

/-! ### Smooth Right-Hand Side `lewyF0` -/

section RightHandSide

/-- Smooth radial cutoff on `EuclideanSpace ℂ (Fin n)`: equal to `1` on `‖z‖ ≤ 1` and `0` for
`2 ≤ ‖z‖ ^ 2`. -/
def lewyPhi (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  Real.smoothTransition (2 - ‖z‖ ^ 2)

private lemma lewyPhi_def_aux (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    lewyPhi n z = Real.smoothTransition (2 - ‖z‖ ^ 2) := rfl

theorem contDiff_lewyPhi (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lewyPhi n) := by
  have hfn : lewyPhi n = fun z ↦ Real.smoothTransition (2 - ‖z‖ ^ 2) :=
    funext (lewyPhi_def_aux n)
  rw [hfn]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℂ))

theorem lewyPhi_eq_one {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ ≤ 1) :
    lewyPhi n z = 1 := by
  rw [lewyPhi_def_aux]
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  linarith

theorem lewyPhi_eq_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : 2 ≤ ‖z‖ ^ 2) :
    lewyPhi n z = 0 := by
  rw [lewyPhi_def_aux]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem hasCompactSupport_lewyPhi (n : ℕ) : HasCompactSupport (lewyPhi n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 2)
    fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact lewyPhi_eq_zero (by nlinarith)

/-- Smooth bump on `[0, 1]`: vanishing outside `(0, 1)` and strictly positive on `(0, 1)`. -/
def lewyG (t : ℝ) : ℝ :=
  Real.smoothTransition t * Real.smoothTransition (1 - t)

private lemma lewyG_def_aux (t : ℝ) :
    lewyG t = Real.smoothTransition t * Real.smoothTransition (1 - t) := rfl

theorem contDiff_lewyG : ContDiff ℝ (⊤ : ℕ∞) lewyG := by
  have hfn : lewyG = fun t ↦ Real.smoothTransition t * Real.smoothTransition (1 - t) :=
    funext lewyG_def_aux
  rw [hfn]
  exact Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem lewyG_nonneg (t : ℝ) : 0 ≤ lewyG t := by
  rw [lewyG_def_aux]
  exact mul_nonneg (Real.smoothTransition.nonneg t) (Real.smoothTransition.nonneg (1 - t))

theorem lewyG_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : lewyG t = 0 := by
  rw [lewyG_def_aux, Real.smoothTransition.zero_of_nonpos ht, zero_mul]

theorem lewyG_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : lewyG t = 0 := by
  rw [lewyG_def_aux, Real.smoothTransition.zero_of_nonpos (x := 1 - t) (by linarith), mul_zero]

theorem lewyG_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < lewyG t := by
  rw [lewyG_def_aux]
  exact mul_pos (Real.smoothTransition.pos_of_pos ht0)
    (Real.smoothTransition.pos_of_pos (sub_pos.mpr ht1))

theorem hasCompactSupport_lewyG : HasCompactSupport lewyG := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht0 | ht1
  · exact lewyG_eq_zero_of_nonpos ht0.le
  · exact lewyG_eq_zero_of_one_le ht1.le

/-- Smooth vertical antiderivative $G(t) = \int_0^t g(\tau)\,d\tau$. -/
def lewyGInt (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, lewyG τ

private lemma lewyGInt_def_aux (t : ℝ) : lewyGInt t = ∫ τ in (0 : ℝ)..t, lewyG τ := rfl

theorem hasDerivAt_lewyGInt (t : ℝ) : HasDerivAt lewyGInt (lewyG t) t := by
  have hfn : lewyGInt = fun s ↦ ∫ τ in (0 : ℝ)..s, lewyG τ := funext lewyGInt_def_aux
  rw [hfn]
  have hcont : Continuous lewyG := contDiff_lewyG.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

theorem contDiff_lewyGInt : ContDiff ℝ (⊤ : ℕ∞) lewyGInt := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_lewyGInt t).differentiableAt, ?_⟩
  have hderiv : deriv lewyGInt = lewyG := funext fun t ↦ (hasDerivAt_lewyGInt t).deriv
  rw [hderiv]
  exact contDiff_lewyG

theorem lewyGInt_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : lewyGInt t = 0 := by
  rw [lewyGInt_def_aux]
  have hzero : ∫ τ in (0 : ℝ)..t, lewyG τ = ∫ _τ in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_ge ht, Set.mem_Icc] at hτ
    exact lewyG_eq_zero_of_nonpos hτ.2
  rw [hzero, intervalIntegral.integral_zero]

theorem lewyGInt_nonneg (t : ℝ) : 0 ≤ lewyGInt t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [lewyGInt_eq_zero_of_nonpos ht]
  · rw [lewyGInt_def_aux]
    exact intervalIntegral.integral_nonneg ht.le fun τ _ ↦ lewyG_nonneg τ

theorem lewyGInt_pos {t : ℝ} (ht : 0 < t) : 0 < lewyGInt t := by
  rw [lewyGInt_def_aux]
  have hcont : Continuous lewyG := contDiff_lewyG.continuous
  refine intervalIntegral.integral_pos ht hcont.continuousOn (fun τ _ ↦ lewyG_nonneg τ)
    ⟨min (t / 2) (1 / 2), ⟨by positivity, min_le_of_left_le (by linarith)⟩, ?_⟩
  exact lewyG_pos (lt_min (by positivity) (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))

private def euclidSymmHorizCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 fun j : Fin n ↦
        ⟨xCoord j w, yCoord j w⟩
      map_add' u v := by
        ext j
        apply Complex.ext <;> rfl
      map_smul' c u := by
        ext j
        change (⟨(c • u) (xIdx j), (c • u) (yIdx j)⟩ : ℂ) =
          c • (⟨u (xIdx j), u (yIdx j)⟩ : ℂ)
        apply Complex.ext <;> simp [Complex.real_smul] }

private lemma euclidSymmHorizCLM_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    euclidSymmHorizCLM n w = ((CRHeisenberg.euclidCoords n).symm w).horiz := by
  ext j
  have hx := xCoord_euclidCoords j ((CRHeisenberg.euclidCoords n).symm w)
  have hy := yCoord_euclidCoords j ((CRHeisenberg.euclidCoords n).symm w)
  rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at hx hy
  apply Complex.ext
  · exact hx.symm
  · exact hy.symm

/-- Smooth compactly supported right-hand side `f₀(z, t) = lewyPhi(z) * lewyG(t)` on
`CRHeisenberg n`. -/
def lewyF0 (n : ℕ) (p : CRHeisenberg n) : ℂ :=
  ((lewyPhi n p.horiz * lewyG p.vert : ℝ) : ℂ)

private lemma lewyF0_def_aux (n : ℕ) (p : CRHeisenberg n) :
    lewyF0 n p = ((lewyPhi n p.horiz * lewyG p.vert : ℝ) : ℂ) := rfl

theorem lewyF0_def (n : ℕ) (p : CRHeisenberg n) :
    lewyF0 n p = ((lewyPhi n p.horiz * lewyG p.vert : ℝ) : ℂ) :=
  lewyF0_def_aux n p

theorem isSmoothHn_lewyF0 (n : ℕ) : IsSmoothHn n (lewyF0 n) := by
  rw [isSmoothHn_iff]
  have hcoord : (lewyF0 n) ∘ (CRHeisenberg.euclidCoords n).symm = fun w ↦
      ((lewyPhi n (euclidSymmHorizCLM n w) * lewyG (tCoord w) : ℝ) : ℂ) := by
    ext w
    have ht : ((CRHeisenberg.euclidCoords n).symm w).vert = tCoord w := by
      have h := tCoord_euclidCoords ((CRHeisenberg.euclidCoords n).symm w)
      rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at h
      exact h.symm
    simp only [Function.comp_apply, lewyF0_def_aux, euclidSymmHorizCLM_apply, ht]
  rw [hcoord]
  refine (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp ?_
  exact ((contDiff_lewyPhi n).comp ((euclidSymmHorizCLM n).contDiff.of_le
    (by exact_mod_cast le_top))).mul (contDiff_lewyG.comp contDiff_tCoord)

theorem hasCompactSupport_lewyF0 (n : ℕ) : HasCompactSupport (lewyF0 n) := by
  let K : Set (CRHeisenberg n) :=
    (CRHeisenberg.homeomorphProd n).symm ''
      (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 2 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 2).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
        (CRHeisenberg.homeomorphProd n).symm.continuous
  refine HasCompactSupport.intro hK fun p hp ↦ ?_
  rw [lewyF0_def_aux]
  by_cases hh : ‖p.horiz‖ ≤ 2
  · by_cases hv : p.vert ∈ Set.Icc (0 : ℝ) 1
    · exfalso
      apply hp
      refine ⟨(p.horiz, p.vert), ⟨?_, hv⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hh
    · simp only [Set.mem_Icc, not_and_or, not_le] at hv
      rcases hv with hv0 | hv1
      · rw [lewyG_eq_zero_of_nonpos hv0.le, mul_zero, Complex.ofReal_zero]
      · rw [lewyG_eq_zero_of_one_le hv1.le, mul_zero, Complex.ofReal_zero]
  · rw [not_le] at hh
    rw [lewyPhi_eq_zero (by nlinarith), zero_mul, Complex.ofReal_zero]

theorem lewyF0_eq_of_norm_horiz_le {n : ℕ} {p : CRHeisenberg n} (hp : ‖p.horiz‖ ≤ 1) :
    lewyF0 n p = (lewyG p.vert : ℂ) := by
  rw [lewyF0_def_aux, lewyPhi_eq_one hp, one_mul]

end RightHandSide

/-! ### Radial Pullback Test-Function Operators -/

section PullbackTests

/-- Open rectangle `(-a, a) × (-b, b)` inside `ℂ`. -/
def rectAB (a b : ℝ) : Opens ℂ :=
  ⟨{z : ℂ | z.re ∈ Set.Ioo (-a) a ∧ z.im ∈ Set.Ioo (-b) b},
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)⟩

private lemma mem_rectAB_iff_aux {a b : ℝ} {z : ℂ} :
    z ∈ rectAB a b ↔ z.re ∈ Set.Ioo (-a) a ∧ z.im ∈ Set.Ioo (-b) b := Iff.rfl

@[simp] theorem mem_rectAB_iff {a b : ℝ} {z : ℂ} :
    z ∈ rectAB a b ↔ z.re ∈ Set.Ioo (-a) a ∧ z.im ∈ Set.Ioo (-b) b :=
  mem_rectAB_iff_aux

/-- Radial-vertical map `w ↦ (x₀² + y₀²) + t i` from `EuclideanSpace ℝ (Fin (2 * n + 1))` to `ℂ`. -/
def pullbackMap (n : ℕ) [NeZero n] (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℂ :=
  ((xCoord 0 w ^ 2 + yCoord 0 w ^ 2 : ℝ) : ℂ) + (tCoord w : ℂ) * Complex.I

private lemma pullbackMap_def_aux (n : ℕ) [NeZero n]
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    pullbackMap n w = ((xCoord 0 w ^ 2 + yCoord 0 w ^ 2 : ℝ) : ℂ) + (tCoord w : ℂ) * Complex.I :=
  rfl

theorem pullbackMap_def (n : ℕ) [NeZero n] (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    pullbackMap n w = ((xCoord 0 w ^ 2 + yCoord 0 w ^ 2 : ℝ) : ℂ) + (tCoord w : ℂ) * Complex.I :=
  pullbackMap_def_aux n w

@[simp] theorem pullbackMap_re (n : ℕ) [NeZero n] (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (pullbackMap n w).re = xCoord 0 w ^ 2 + yCoord 0 w ^ 2 := by
  rw [pullbackMap_def_aux, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
  ring

@[simp] theorem pullbackMap_im (n : ℕ) [NeZero n] (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (pullbackMap n w).im = tCoord w := by
  rw [pullbackMap_def_aux, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
  ring

theorem contDiff_pullbackMap (n : ℕ) [NeZero n] : ContDiff ℝ (⊤ : ℕ∞) (pullbackMap n) := by
  have hfn : pullbackMap n = fun w ↦
      ((xCoord 0 w ^ 2 + yCoord 0 w ^ 2 : ℝ) : ℂ) + (tCoord w : ℂ) * Complex.I :=
    funext (pullbackMap_def_aux n)
  rw [hfn]
  have hre : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        ((xCoord 0 w ^ 2 + yCoord 0 w ^ 2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      (((contDiff_xCoord (n := n) 0).pow 2).add ((contDiff_yCoord (n := n) 0).pow 2))
  have him : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ (tCoord w : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      (contDiff_tCoord (n := n))).mul (contDiff_const (c := Complex.I))
  exact hre.add him

private lemma hasFDerivAt_pullbackMap (n : ℕ) [NeZero n]
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    HasFDerivAt (pullbackMap n)
      (Complex.ofRealCLM.comp
          ((2 * xCoord 0 w) • EuclideanSpace.proj (𝕜 := ℝ) (xIdx 0) +
            (2 * yCoord 0 w) • EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0)) +
        (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (tIdx n)) Complex.I))
      w := by
  have hx : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ xCoord 0 u ^ 2)
      ((2 * xCoord 0 w) • EuclideanSpace.proj (𝕜 := ℝ) (xIdx 0)) w := by
    have hp : HasFDerivAt (xCoord (n := n) 0) (EuclideanSpace.proj (𝕜 := ℝ) (xIdx 0)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (xIdx 0)).hasFDerivAt
    refine (hp.pow 2).congr_fderiv ?_
    congr 1
    simp [nsmul_eq_mul]
  have hy : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ yCoord 0 u ^ 2)
      ((2 * yCoord 0 w) • EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0)) w := by
    have hp : HasFDerivAt (yCoord (n := n) 0) (EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0)).hasFDerivAt
    refine (hp.pow 2).congr_fderiv ?_
    congr 1
    simp [nsmul_eq_mul]
  have ht : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ (tCoord u : ℂ) * Complex.I)
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (tIdx n)) Complex.I) w := by
    have hp : HasFDerivAt (tCoord (n := n)) (EuclideanSpace.proj (𝕜 := ℝ) (tIdx n)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (tIdx n)).hasFDerivAt
    have hmul := (Complex.ofRealCLM.hasFDerivAt.comp w hp).mul_const Complex.I
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    exact mul_comm Complex.I _
  have hsum := (Complex.ofRealCLM.hasFDerivAt.comp w (hx.add hy)).add ht
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  rw [pullbackMap_def_aux]
  rfl

theorem fderiv_pullbackMap_exVec (n : ℕ) [NeZero n]
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (pullbackMap n) w (exVec 0) = ((2 * xCoord 0 w : ℝ) : ℂ) := by
  rw [(hasFDerivAt_pullbackMap n w).fderiv]
  simp [EuclideanSpace.proj, Complex.ofRealCLM_apply]

theorem fderiv_pullbackMap_eyVec (n : ℕ) [NeZero n]
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (pullbackMap n) w (eyVec 0) = ((2 * yCoord 0 w : ℝ) : ℂ) := by
  rw [(hasFDerivAt_pullbackMap n w).fderiv]
  simp [EuclideanSpace.proj, Complex.ofRealCLM_apply]

theorem fderiv_pullbackMap_etVec (n : ℕ) [NeZero n]
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (pullbackMap n) w (etVec n) = Complex.I := by
  rw [(hasFDerivAt_pullbackMap n w).fderiv]
  simp [EuclideanSpace.proj, Complex.ofRealCLM_apply]

private def bump1D (r : ℝ) (hr : 0 < r) : ℝ → ℝ :=
  ({ rIn := r / 4, rOut := r / 2, rIn_pos := by positivity,
     rIn_lt_rOut := by linarith } : ContDiffBump (0 : ℝ)).normed volume

private lemma contDiff_bump1D (r : ℝ) (hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (bump1D r hr) :=
  ContDiffBump.contDiff_normed _

private lemma nonneg_bump1D (r : ℝ) (hr : 0 < r) (x : ℝ) : 0 ≤ bump1D r hr x :=
  ContDiffBump.nonneg_normed _ x

private lemma integral_bump1D (r : ℝ) (hr : 0 < r) : ∫ x, bump1D r hr x = 1 :=
  ContDiffBump.integral_normed _

private lemma bump1D_eq_zero_of_lt_abs {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : r / 2 < |x|) :
    bump1D r hr x = 0 := by
  rw [bump1D]
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  rw [ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    at hmem
  exact hx.not_ge hmem

/-- Product cutoff in the auxiliary horizontal variables `(x_j, y_j)` for `j ≠ 0`. -/
def otherHorizCut (n : ℕ) [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  ∏ j : {j : Fin n // j ≠ 0}, bump1D r hr (xCoord j.1 w) * bump1D r hr (yCoord j.1 w)

private lemma otherHorizCut_def_aux (n : ℕ) [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    otherHorizCut n r hr w =
      ∏ j : {j : Fin n // j ≠ 0}, bump1D r hr (xCoord j.1 w) * bump1D r hr (yCoord j.1 w) := rfl

theorem contDiff_otherHorizCut (n : ℕ) [NeZero n] (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (otherHorizCut n r hr) := by
  have hfn : otherHorizCut n r hr = fun w ↦
      ∏ j : {j : Fin n // j ≠ 0}, bump1D r hr (xCoord j.1 w) * bump1D r hr (yCoord j.1 w) :=
    funext (otherHorizCut_def_aux n r hr)
  rw [hfn]
  have hind : ∀ s : Finset {j : Fin n // j ≠ 0}, ContDiff ℝ (⊤ : ℕ∞) (fun w ↦
      ∏ j ∈ s, bump1D r hr (xCoord j.1 w) * bump1D r hr (yCoord j.1 w)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
    | insert a s ha ih =>
      have hprod : (fun w ↦ ∏ j ∈ insert a s, bump1D r hr (xCoord j.1 w) *
          bump1D r hr (yCoord j.1 w)) = fun w ↦ (bump1D r hr (xCoord a.1 w) *
          bump1D r hr (yCoord a.1 w)) * ∏ j ∈ s, bump1D r hr (xCoord j.1 w) *
          bump1D r hr (yCoord j.1 w) := by
        ext w
        exact Finset.prod_insert ha
      rw [hprod]
      exact (((contDiff_bump1D r hr).comp (contDiff_xCoord a.1)).mul
        ((contDiff_bump1D r hr).comp (contDiff_yCoord a.1))).mul ih
  exact hind Finset.univ

theorem otherHorizCut_nonneg (n : ℕ) [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    0 ≤ otherHorizCut n r hr w := by
  rw [otherHorizCut_def_aux]
  exact Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (nonneg_bump1D r hr _) (nonneg_bump1D r hr _)

theorem otherHorizCut_eq_zero_of_exists_lt_abs {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hw : ∃ j : {j : Fin n // j ≠ 0}, r / 2 < |xCoord j.1 w| ∨ r / 2 < |yCoord j.1 w|) :
    otherHorizCut n r hr w = 0 := by
  rw [otherHorizCut_def_aux]
  rcases hw with ⟨j, hj | hj⟩
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [bump1D_eq_zero_of_lt_abs hr hj, zero_mul]
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [bump1D_eq_zero_of_lt_abs hr hj, mul_zero]

private lemma xCoord_eq_local {n : ℕ} (j : Fin n)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : xCoord j w = w (xIdx j) := rfl

private lemma yCoord_eq_local {n : ℕ} (j : Fin n)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : yCoord j w = w (yIdx j) := rfl

private lemma otherHorizCut_add_smul_exVec {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) (s : ℝ) :
    otherHorizCut n r hr (w + s • exVec 0) = otherHorizCut n r hr w := by
  rw [otherHorizCut_def_aux, otherHorizCut_def_aux]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≠ 0 := j.2
  simp [xCoord_eq_local, yCoord_eq_local, PiLp.add_apply, PiLp.smul_apply, exVec_xIdx, exVec_yIdx,
    hj.symm]

private lemma otherHorizCut_add_smul_eyVec {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) (s : ℝ) :
    otherHorizCut n r hr (w + s • eyVec 0) = otherHorizCut n r hr w := by
  rw [otherHorizCut_def_aux, otherHorizCut_def_aux]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≠ 0 := j.2
  simp [xCoord_eq_local, yCoord_eq_local, PiLp.add_apply, PiLp.smul_apply, eyVec_xIdx, eyVec_yIdx,
    hj.symm]

private lemma otherHorizCut_add_smul_etVec {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) (s : ℝ) :
    otherHorizCut n r hr (w + s • etVec n) = otherHorizCut n r hr w := by
  rw [otherHorizCut_def_aux, otherHorizCut_def_aux]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [xCoord_eq_local, yCoord_eq_local, PiLp.add_apply, PiLp.smul_apply, etVec_xIdx, etVec_yIdx]

private lemma fderiv_otherHorizCut_of_shift {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r)
    (w v : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (hshift : ∀ s : ℝ, otherHorizCut n r hr (w + s • v) = otherHorizCut n r hr w) :
    fderiv ℝ (otherHorizCut n r hr) w v = 0 := by
  have hd : DifferentiableAt ℝ (otherHorizCut n r hr) w :=
    (contDiff_otherHorizCut n r hr).differentiable (by simp) w
  have h1 : HasDerivAt (fun s : ℝ ↦ w + s • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hd' : HasFDerivAt (otherHorizCut n r hr) (fderiv ℝ (otherHorizCut n r hr) w)
      (w + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  have hcomp := (hd'.comp_hasDerivAt (0 : ℝ) h1).deriv
  have hconst : (fun s : ℝ ↦ otherHorizCut n r hr (w + s • v)) = fun _ ↦ otherHorizCut n r hr w :=
    funext hshift
  change deriv (fun s : ℝ ↦ otherHorizCut n r hr (w + s • v)) 0 = _ at hcomp
  rw [hconst, deriv_const] at hcomp
  exact hcomp.symm

theorem fderiv_otherHorizCut_exVec {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (otherHorizCut n r hr) w (exVec 0) = 0 :=
  fderiv_otherHorizCut_of_shift r hr w (exVec 0) (otherHorizCut_add_smul_exVec r hr w)

theorem fderiv_otherHorizCut_eyVec {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (otherHorizCut n r hr) w (eyVec 0) = 0 :=
  fderiv_otherHorizCut_of_shift r hr w (eyVec 0) (otherHorizCut_add_smul_eyVec r hr w)

theorem fderiv_otherHorizCut_etVec {n : ℕ} [NeZero n] (r : ℝ) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (otherHorizCut n r hr) w (etVec n) = 0 :=
  fderiv_otherHorizCut_of_shift r hr w (etVec n) (otherHorizCut_add_smul_etVec r hr w)

/-- Fixed compact box `{w | x₀² + y₀² ≤ a ∧ |t| ≤ b ∧ ∀ j ≠ 0, |x_j| ≤ r / 2 ∧ |y_j| ≤ r / 2}`. -/
def boxCompact (n : ℕ) [NeZero n] (a b r : ℝ) :
    Compacts (EuclideanSpace ℝ (Fin (2 * n + 1))) where
  carrier :=
    {w | xCoord 0 w ^ 2 + yCoord 0 w ^ 2 ≤ a ∧ |tCoord w| ≤ b ∧
      ∀ j : {j : Fin n // j ≠ 0}, |xCoord j.1 w| ≤ r / 2 ∧ |yCoord j.1 w| ≤ r / 2}
  isCompact' := by
    have h1 : IsClosed {w : EuclideanSpace ℝ (Fin (2 * n + 1)) |
        xCoord 0 w ^ 2 + yCoord 0 w ^ 2 ≤ a} :=
      isClosed_le (((contDiff_xCoord 0).continuous.pow 2).add
        ((contDiff_yCoord 0).continuous.pow 2)) continuous_const
    have h2 : IsClosed {w : EuclideanSpace ℝ (Fin (2 * n + 1)) | |tCoord w| ≤ b} :=
      isClosed_le (contDiff_tCoord.continuous.abs) continuous_const
    have h3 : IsClosed {w : EuclideanSpace ℝ (Fin (2 * n + 1)) |
        ∀ j : {j : Fin n // j ≠ 0}, |xCoord j.1 w| ≤ r / 2 ∧ |yCoord j.1 w| ≤ r / 2} := by
      simp only [Set.ofPred_forall, Set.ofPred_and]
      exact isClosed_iInter fun j ↦ (isClosed_le (contDiff_xCoord j.1).continuous.abs
        continuous_const).inter (isClosed_le (contDiff_yCoord j.1).continuous.abs
        continuous_const)
    have hclosed : IsClosed
        {w : EuclideanSpace ℝ (Fin (2 * n + 1)) |
          xCoord 0 w ^ 2 + yCoord 0 w ^ 2 ≤ a ∧ |tCoord w| ≤ b ∧
            ∀ j : {j : Fin n // j ≠ 0}, |xCoord j.1 w| ≤ r / 2 ∧ |yCoord j.1 w| ≤ r / 2} := by
      simpa only [Set.ofPred_and] using h1.inter (h2.inter h3)
    let M : ℝ := max a 0 + max b 0 ^ 2 + (max r 0) ^ 2
    let R : ℝ := √((2 * n + 1 : ℝ) * M) + 1
    refine (isCompact_closedBall 0 R).of_isClosed_subset hclosed fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord_sq : ∀ i : Fin (2 * n + 1), w i ^ 2 ≤ M := fun i ↦ by
      have haM : max a 0 ≤ M := by
        dsimp [M]; linarith [sq_nonneg (max b 0), sq_nonneg (max r 0)]
      have hbM : max b 0 ^ 2 ≤ M := by
        dsimp [M]; linarith [le_max_right a 0, sq_nonneg (max r 0)]
      have hrM : (max r 0) ^ 2 ≤ M := by
        dsimp [M]; linarith [le_max_right a 0, sq_nonneg (max b 0)]
      obtain ⟨(j | j) | ⟨⟩, rfl⟩ := (CRHeisenberg.coordIdxEquiv n).surjective i
      · have hxe : w (CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j))) = xCoord j w := rfl
        rw [hxe]
        by_cases hj : j = 0
        · subst hj
          exact (by linarith [hw.1, sq_nonneg (yCoord 0 w), le_max_left a 0] :
            xCoord 0 w ^ 2 ≤ max a 0).trans haM
        · have hxr := (hw.2.2 ⟨j, hj⟩).1
          have hrl : r / 2 ≤ max r 0 := by linarith [le_max_left r 0, le_max_right r 0]
          have hx_le : |xCoord j w| ≤ max r 0 := hxr.trans hrl
          rw [← sq_abs (xCoord j w)]
          exact (sq_le_sq' (by linarith [abs_nonneg (xCoord j w), le_max_right r 0]) hx_le).trans
            hrM
      · have hye : w (CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j))) = yCoord j w := rfl
        rw [hye]
        by_cases hj : j = 0
        · subst hj
          exact (by linarith [hw.1, sq_nonneg (xCoord 0 w), le_max_left a 0] :
            yCoord 0 w ^ 2 ≤ max a 0).trans haM
        · have hyr := (hw.2.2 ⟨j, hj⟩).2
          have hrl : r / 2 ≤ max r 0 := by linarith [le_max_left r 0, le_max_right r 0]
          have hy_le : |yCoord j w| ≤ max r 0 := hyr.trans hrl
          rw [← sq_abs (yCoord j w)]
          exact (sq_le_sq' (by linarith [abs_nonneg (yCoord j w), le_max_right r 0]) hy_le).trans
            hrM
      · have hte : w (CRHeisenberg.coordIdxEquiv n (Sum.inr ())) = tCoord w := rfl
        rw [hte, ← sq_abs (tCoord w)]
        have htb := hw.2.1.trans (le_max_left b 0)
        exact (sq_le_sq' (by linarith [abs_nonneg (tCoord w), le_max_right b 0]) htb).trans hbM
    have hnorm_sq : ‖w‖ ^ 2 ≤ (2 * n + 1 : ℝ) * M := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (2 * n + 1), ‖w i‖ ^ 2
          = ∑ i : Fin (2 * n + 1), w i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _i : Fin (2 * n + 1), M := Finset.sum_le_sum fun i _ ↦ hcoord_sq i
        _ = (2 * n + 1 : ℝ) * M := by
            simp [Finset.sum_const, nsmul_eq_mul]
    exact (Real.le_sqrt_of_sq_le hnorm_sq).trans (by linarith)

private lemma mem_boxCompact_iff_aux {n : ℕ} [NeZero n] {a b r : ℝ}
    {w : EuclideanSpace ℝ (Fin (2 * n + 1))} :
    w ∈ boxCompact n a b r ↔
      xCoord 0 w ^ 2 + yCoord 0 w ^ 2 ≤ a ∧ |tCoord w| ≤ b ∧
        ∀ j : {j : Fin n // j ≠ 0}, |xCoord j.1 w| ≤ r / 2 ∧ |yCoord j.1 w| ≤ r / 2 :=
  Iff.rfl

theorem mem_boxCompact_iff {n : ℕ} [NeZero n] {a b r : ℝ}
    {w : EuclideanSpace ℝ (Fin (2 * n + 1))} :
    w ∈ boxCompact n a b r ↔
      xCoord 0 w ^ 2 + yCoord 0 w ^ 2 ≤ a ∧ |tCoord w| ≤ b ∧
        ∀ j : {j : Fin n // j ≠ 0}, |xCoord j.1 w| ≤ r / 2 ∧ |yCoord j.1 w| ≤ r / 2 :=
  mem_boxCompact_iff_aux

private def pullbackMulCLM {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b : ℝ}
    {K : Compacts (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (hKΩ : (K : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (μ : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    (hsupp : ∀ (f : ℂ → ℂ), (∀ z ∉ rectAB a b, f z = 0) →
      ∀ w ∉ K, μ w * f (pullbackMap n w) = 0) :
    𝓓(rectAB a b, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  let Ffun : 𝓓(rectAB a b, ℂ) → 𝓓(Ω, ℂ) := fun η ↦
    { toFun w := μ w * η (pullbackMap n w)
      contDiff' := hμ.mul (η.contDiff.comp (contDiff_pullbackMap n))
      hasCompactSupport' := HasCompactSupport.intro K.isCompact (hsupp η fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun htz ↦ hz (η.tsupport_subset htz))
      tsupport_subset' :=
        (closure_minimal (support_subset_iff'.mpr (hsupp η fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun htz ↦ hz (η.tsupport_subset htz)))
          K.isCompact.isClosed).trans hKΩ }
  let Tloc : Π (K₁ : Compacts ℂ), (K₁ : Set ℂ) ⊆ rectAB a b →
      𝓓_{K₁}(ℂ, ℂ) →L[ℂ] 𝓓(Ω, ℂ) := fun K₁ hK₁ ↦
    let Φ : 𝓓_{K₁}(ℂ, ℂ) →ₗ[ℂ] 𝓓_{K}(EuclideanSpace ℝ (Fin (2 * n + 1)), ℂ) :=
      { toFun f :=
          ⟨fun w ↦ μ w * f (pullbackMap n w),
            hμ.mul (f.contDiff.comp (contDiff_pullbackMap n)),
            fun w hw ↦ hsupp f (fun z hz ↦ f.zero_on_compl fun hzk ↦ hz (hK₁ hzk)) w hw⟩
        map_add' f g := by
          ext w
          change μ w * (f (pullbackMap n w) + g (pullbackMap n w)) =
            μ w * f (pullbackMap n w) + μ w * g (pullbackMap n w)
          ring
        map_smul' c f := by
          ext w
          change μ w * (c * f (pullbackMap n w)) = c * (μ w * f (pullbackMap n w))
          ring }
    have hΦ : Continuous Φ := by
      refine WithSeminorms.continuous_of_isBounded
        (ContDiffMapSupportedIn.withSeminorms ℂ ℂ ℂ ⊤ K₁)
        (ContDiffMapSupportedIn.withSeminorms ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ ⊤ K)
        Φ (.of_real fun i ↦ ?_)
      have hcontμ : Continuous fun w ↦ (Finset.range (i + 1)).sup'
          Finset.nonempty_range_add_one fun j ↦ ‖iteratedFDeriv ℝ j μ w‖ :=
        Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun j _ ↦
          (hμ.continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨Cμ₀, hCμ₀⟩ := K.isCompact.exists_bound_of_continuousOn hcontμ.continuousOn
      let Mμ : ℝ := max ‖Cμ₀‖ 0
      have hMμ_nn : 0 ≤ Mμ := le_max_right _ _
      have hμ_le : ∀ j ≤ i, ∀ w ∈ K, ‖iteratedFDeriv ℝ j μ w‖ ≤ Mμ := fun j hj w hw ↦
        ((Finset.le_sup' _ (Finset.mem_range_succ_iff.mpr hj)).trans
          ((Real.le_norm_self _).trans ((hCμ₀ w hw).trans (Real.le_norm_self Cμ₀)))).trans
            (le_max_left _ _)
      have hcontΦ : Continuous fun w ↦ (Finset.range (i + 1)).sup'
          Finset.nonempty_range_add_one fun k ↦ ‖iteratedFDeriv ℝ k (pullbackMap n) w‖ :=
        Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun k _ ↦
          ((contDiff_pullbackMap n).continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨CΦ₀, hCΦ₀⟩ := K.isCompact.exists_bound_of_continuousOn hcontΦ.continuousOn
      let D : ℝ := max ‖CΦ₀‖ 1
      have hD_ge1 : 1 ≤ D := le_max_right _ _
      have hΦ_le : ∀ k, 1 ≤ k → k ≤ i → ∀ w ∈ K,
          ‖iteratedFDeriv ℝ k (pullbackMap n) w‖ ≤ D ^ k := fun k hk1 hki w hw ↦ by
        have hk_le_D : ‖iteratedFDeriv ℝ k (pullbackMap n) w‖ ≤ D :=
          ((Finset.le_sup' _ (Finset.mem_range_succ_iff.mpr hki)).trans
            ((Real.le_norm_self _).trans ((hCΦ₀ w hw).trans (Real.le_norm_self CΦ₀)))).trans
              (le_max_left _ _)
        exact hk_le_D.trans (le_self_pow₀ hD_ge1 (Nat.one_le_iff_ne_zero.mp hk1))
      let Ctot : ℝ := ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * Mμ * ((Nat.factorial (i - j) : ℝ) * D ^ (i - j))
      have hCtot : 0 ≤ Ctot := Finset.sum_nonneg fun j _ ↦ by positivity
      refine ⟨Finset.Iic i, Ctot, fun f ↦ ?_⟩
      refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ
        (mul_nonneg hCtot (apply_nonneg _ _)) i (Φ f)).2 fun w hw ↦ ?_
      change ‖iteratedFDeriv ℝ i (fun u ↦ μ u * f (pullbackMap n u)) w‖ ≤
        Ctot * ((Finset.Iic i).sup fun k ↦ N[ℂ]_{K₁, k}) f
      have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hμ
        (f.contDiff.comp (contDiff_pullbackMap n)) w (n := i) (mod_cast le_top)
      have hcomp : ∀ m ≤ i, ‖iteratedFDeriv ℝ m (fun u ↦ f (pullbackMap n u)) w‖ ≤
          (Nat.factorial m : ℝ) * ((Finset.Iic i).sup fun k ↦ N[ℂ]_{K₁, k}) f * D ^ m := by
        intro m hm
        refine norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := m) f.contDiff (contDiff_pullbackMap n)
          (mod_cast le_top) w (C := ((Finset.Iic i).sup fun k ↦ N[ℂ]_{K₁, k}) f)
          (D := D) (fun k hk ↦ ?_) (fun k hk1 hkm ↦ hΦ_le k hk1 (hkm.trans hm) w hw)
        exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
          (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr (hk.trans hm)))
      refine hmul.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j ≤ i := Finset.mem_range_succ_iff.mp hj
      have hcomp' : ‖iteratedFDeriv ℝ (i - j) (⇑f ∘ pullbackMap n) w‖ ≤
          (Nat.factorial (i - j) : ℝ) * ((Finset.Iic i).sup fun k ↦ N[ℂ]_{K₁, k}) f *
            D ^ (i - j) :=
        hcomp (i - j) (Nat.sub_le i j)
      calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j μ w‖ *
            ‖iteratedFDeriv ℝ (i - j) (f ∘ pullbackMap n) w‖
          ≤ (i.choose j : ℝ) * Mμ *
              ((Nat.factorial (i - j) : ℝ) *
                ((Finset.Iic i).sup fun k ↦ N[ℂ]_{K₁, k}) f * D ^ (i - j)) := by
            gcongr
            exact hμ_le j hji w hw
        _ = (i.choose j : ℝ) * Mμ * ((Nat.factorial (i - j) : ℝ) * D ^ (i - j)) *
              ((Finset.Iic i).sup fun k ↦ N[ℂ]_{K₁, k}) f := by ring
    (TestFunction.ofSupportedInCLM ℂ hKΩ).comp ⟨Φ, hΦ⟩
  TestFunction.limitCLM ℂ Ffun Tloc fun K₁ hK₁ f ↦ by
    ext w
    rfl

private lemma supp_pullback_box {n : ℕ} [NeZero n] {a b r : ℝ} (hr : 0 < r)
    (f : ℂ → ℂ) (hf : ∀ z ∉ rectAB a b, f z = 0)
    {w : EuclideanSpace ℝ (Fin (2 * n + 1))} (hw : w ∉ boxCompact n a b r) :
    (otherHorizCut n r hr w : ℂ) * f (pullbackMap n w) = 0 := by
  by_cases h1 : xCoord 0 w ^ 2 + yCoord 0 w ^ 2 ≤ a ∧ |tCoord w| ≤ b
  · have h2 : ∃ j : {j : Fin n // j ≠ 0},
        r / 2 < |xCoord j.1 w| ∨ r / 2 < |yCoord j.1 w| := by
      by_contra hnone
      push Not at hnone
      exact hw ⟨h1.1, h1.2, fun j ↦ hnone j⟩
    rw [otherHorizCut_eq_zero_of_exists_lt_abs hr h2, Complex.ofReal_zero, zero_mul]
  · have hout : pullbackMap n w ∉ rectAB a b := by
      rw [mem_rectAB_iff, pullbackMap_re, pullbackMap_im]
      rintro ⟨⟨_, ha2⟩, ⟨hb1, hb2⟩⟩
      apply h1
      exact ⟨ha2.le, abs_le.mpr ⟨hb1.le, hb2.le⟩⟩
    rw [hf _ hout, mul_zero]

/-- Pullback of `η : 𝓓(rectAB a b, ℂ)` to `𝓓(Ω, ℂ)` via `(x₀² + y₀²) + t i`, cut off by
`otherHorizCut` in the remaining horizontal variables. -/
def compTestℂ {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω) :
    𝓓(rectAB a b, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  pullbackMulCLM hKΩ (fun w ↦ (otherHorizCut n r hr w : ℂ))
    ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      (contDiff_otherHorizCut n r hr))
    fun f hf w hw ↦ supp_pullback_box hr f hf hw

private lemma compTestℂ_apply_aux {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (η : 𝓓(rectAB a b, ℂ)) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    compTestℂ hr hKΩ η w = (otherHorizCut n r hr w : ℂ) * η (pullbackMap n w) := rfl

@[simp] theorem compTestℂ_apply {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (η : 𝓓(rectAB a b, ℂ)) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    compTestℂ hr hKΩ η w = (otherHorizCut n r hr w : ℂ) * η (pullbackMap n w) :=
  compTestℂ_apply_aux hr hKΩ η w

theorem tsupport_compTestℂ_subset {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (η : 𝓓(rectAB a b, ℂ)) :
    tsupport (compTestℂ hr hKΩ η) ⊆ boxCompact n a b r := by
  refine closure_minimal (support_subset_iff'.mpr fun w hw ↦ ?_)
    (boxCompact n a b r).isCompact.isClosed
  rw [compTestℂ_apply_aux]
  have h0 := supp_pullback_box hr η (fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun htz ↦ hz (η.tsupport_subset htz)) hw
  rcases mul_eq_zero.mp h0 with h0 | h0 <;> simp [h0]

/-- Weighted pullback of `η : 𝓓(rectAB a b, ℂ)` by `(x₀ - i y₀) * otherHorizCut`. -/
def liftTestℂ {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω) :
    𝓓(rectAB a b, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  pullbackMulCLM hKΩ
    (fun w ↦ ((xCoord 0 w : ℂ) - Complex.I * (yCoord 0 w : ℂ)) * (otherHorizCut n r hr w : ℂ))
    ((((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
          (contDiff_xCoord 0)).sub
        (contDiff_const.mul
          ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
            (contDiff_yCoord 0)))).mul
      ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
        (contDiff_otherHorizCut n r hr)))
    fun f hf w hw ↦ by
      have h0 := supp_pullback_box hr f hf hw
      rw [mul_assoc]
      rcases mul_eq_zero.mp h0 with h0 | h0 <;> simp [h0]

private lemma liftTestℂ_apply_aux {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (η : 𝓓(rectAB a b, ℂ)) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    liftTestℂ hr hKΩ η w =
      ((xCoord 0 w : ℂ) - Complex.I * (yCoord 0 w : ℂ)) * (otherHorizCut n r hr w : ℂ) *
        η (pullbackMap n w) := rfl

@[simp] theorem liftTestℂ_apply {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (η : 𝓓(rectAB a b, ℂ)) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    liftTestℂ hr hKΩ η w =
      ((xCoord 0 w : ℂ) - Complex.I * (yCoord 0 w : ℂ)) * (otherHorizCut n r hr w : ℂ) *
        η (pullbackMap n w) :=
  liftTestℂ_apply_aux hr hKΩ η w

private lemma fderiv_comp_pullbackMap {n : ℕ} [NeZero n] {a b : ℝ} (η : 𝓓(rectAB a b, ℂ))
    (w v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (fun u ↦ η (pullbackMap n u)) w v =
      fderiv ℝ η (pullbackMap n w) (fderiv ℝ (pullbackMap n) w v) := by
  have hη : DifferentiableAt ℝ (η : ℂ → ℂ) (pullbackMap n w) :=
    η.contDiff.differentiable (by simp) _
  have hΦ : DifferentiableAt ℝ (pullbackMap n) w :=
    (contDiff_pullbackMap n).differentiable (by simp) w
  have hcomp := (hη.hasFDerivAt.comp w hΦ.hasFDerivAt).fderiv
  change fderiv ℝ ((η : ℂ → ℂ) ∘ pullbackMap n) w v = _
  rw [hcomp, ContinuousLinearMap.comp_apply]

theorem testPDOExpr_lewyTrans_compTestℂ {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (η : 𝓓(rectAB a b, ℂ)) :
    testPDOExpr Ω (.smul (-1) (.add (.genX 0) (.smul (-Complex.I) (.genY 0))))
        (compTestℂ hr hKΩ η) =
      -(2 : ℂ) • liftTestℂ hr hKΩ
        (TestFunction.lineDerivCLM ℂ (1 : ℂ) η +
          Complex.I • TestFunction.lineDerivCLM ℂ Complex.I η) := by
  ext w
  rw [testPDOExpr_smul_apply, testPDOExpr_add_apply, testPDOExpr_smul_apply]
  have hf_eq : (compTestℂ hr hKΩ η : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) =
      fun u ↦ (otherHorizCut n r hr u : ℂ) * η (pullbackMap n u) :=
    funext (compTestℂ_apply_aux hr hKΩ η)
  have hderiv (v : EuclideanSpace ℝ (Fin (2 * n + 1)))
      (hv : fderiv ℝ (otherHorizCut n r hr) w v = 0) :
      fderiv ℝ (compTestℂ hr hKΩ η) w v =
        (otherHorizCut n r hr w : ℂ) * fderiv ℝ (fun u ↦ η (pullbackMap n u)) w v := by
    have h1 : DifferentiableAt ℝ (fun u ↦ (otherHorizCut n r hr u : ℂ)) w :=
      (Complex.ofRealCLM.differentiableAt.comp w
        ((contDiff_otherHorizCut n r hr).differentiable (by simp) w))
    have h2 : DifferentiableAt ℝ (fun u ↦ η (pullbackMap n u)) w :=
      (η.contDiff.differentiable (by simp) _).comp w
        ((contDiff_pullbackMap n).differentiable (by simp) w)
    have hmul := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    rw [hf_eq]
    change fderiv ℝ ((fun u ↦ (otherHorizCut n r hr u : ℂ)) *
        fun u ↦ η (pullbackMap n u)) w v = _
    rw [hmul]
    have h1v : fderiv ℝ (fun u ↦ (otherHorizCut n r hr u : ℂ)) w v = 0 := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp w
        ((contDiff_otherHorizCut n r hr).differentiable (by simp) w).hasFDerivAt).fderiv
      change fderiv ℝ (Complex.ofRealCLM ∘ otherHorizCut n r hr) w v = 0
      rw [hc, ContinuousLinearMap.comp_apply, hv, map_zero]
    simp [h1v]
  have hf_real (c : ℝ) :
      fderiv ℝ η (pullbackMap n w) (c : ℂ) = (c : ℂ) * fderiv ℝ η (pullbackMap n w) 1 := by
    have hc : (c : ℂ) = c • (1 : ℂ) := by simp [Complex.real_smul]
    conv_lhs => rw [hc, map_smul, Complex.real_smul]
  have hex : fderiv ℝ (compTestℂ hr hKΩ η) w (exVec 0) =
      (otherHorizCut n r hr w : ℂ) *
        (((2 * xCoord 0 w : ℝ) : ℂ) * fderiv ℝ η (pullbackMap n w) 1) := by
    rw [hderiv (exVec 0) (fderiv_otherHorizCut_exVec r hr w), fderiv_comp_pullbackMap,
      fderiv_pullbackMap_exVec, hf_real]
  have hey : fderiv ℝ (compTestℂ hr hKΩ η) w (eyVec 0) =
      (otherHorizCut n r hr w : ℂ) *
        (((2 * yCoord 0 w : ℝ) : ℂ) * fderiv ℝ η (pullbackMap n w) 1) := by
    rw [hderiv (eyVec 0) (fderiv_otherHorizCut_eyVec r hr w), fderiv_comp_pullbackMap,
      fderiv_pullbackMap_eyVec, hf_real]
  have het : fderiv ℝ (compTestℂ hr hKΩ η) w (etVec n) =
      (otherHorizCut n r hr w : ℂ) * fderiv ℝ η (pullbackMap n w) Complex.I := by
    rw [hderiv (etVec n) (fderiv_otherHorizCut_etVec r hr w), fderiv_comp_pullbackMap,
      fderiv_pullbackMap_etVec]
  have hX : testPDOExpr Ω (.genX 0) (compTestℂ hr hKΩ η) w =
      (otherHorizCut n r hr w : ℂ) *
        (((2 * xCoord 0 w : ℝ) : ℂ) * fderiv ℝ η (pullbackMap n w) 1 +
          ((2 * yCoord 0 w : ℝ) : ℂ) * fderiv ℝ η (pullbackMap n w) Complex.I) := by
    have h1 := testPDOExpr_apply_eq_eval Ω (.genX 0) (compTestℂ hr hKΩ η) w
    rw [h1, PDOExpr.eval_genX, leftXC_eq_coord 0
      (((isSmoothHn_comp_euclidCoords (compTestℂ hr hKΩ η))).differentiable (by simp) _)]
    have hcoord : coordPull (fun p ↦ compTestℂ hr hKΩ η (CRHeisenberg.euclidCoords n p)) =
        (compTestℂ hr hKΩ η : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) := by
      ext u
      rw [coordPull_apply, (CRHeisenberg.euclidCoords n).apply_symm_apply]
    rw [hcoord, (CRHeisenberg.euclidCoords n).apply_symm_apply w, hex, het]
    have hyw : (((CRHeisenberg.euclidCoords n).symm w).horiz 0).im = yCoord 0 w := by
      have h := yCoord_euclidCoords (n := n) 0 ((CRHeisenberg.euclidCoords n).symm w)
      rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at h
      exact h.symm
    rw [hyw]
    ring
  have hY : testPDOExpr Ω (.genY 0) (compTestℂ hr hKΩ η) w =
      (otherHorizCut n r hr w : ℂ) *
        (((2 * yCoord 0 w : ℝ) : ℂ) * fderiv ℝ η (pullbackMap n w) 1 -
          ((2 * xCoord 0 w : ℝ) : ℂ) * fderiv ℝ η (pullbackMap n w) Complex.I) := by
    have h1 := testPDOExpr_apply_eq_eval Ω (.genY 0) (compTestℂ hr hKΩ η) w
    rw [h1, PDOExpr.eval_genY, leftYC_eq_coord 0
      (((isSmoothHn_comp_euclidCoords (compTestℂ hr hKΩ η))).differentiable (by simp) _)]
    have hcoord : coordPull (fun p ↦ compTestℂ hr hKΩ η (CRHeisenberg.euclidCoords n p)) =
        (compTestℂ hr hKΩ η : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) := by
      ext u
      rw [coordPull_apply, (CRHeisenberg.euclidCoords n).apply_symm_apply]
    rw [hcoord, (CRHeisenberg.euclidCoords n).apply_symm_apply w, hey, het]
    have hxw : (((CRHeisenberg.euclidCoords n).symm w).horiz 0).re = xCoord 0 w := by
      have h := xCoord_euclidCoords (n := n) 0 ((CRHeisenberg.euclidCoords n).symm w)
      rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at h
      exact h.symm
    rw [hxw]
    ring
  have hd1 : (TestFunction.lineDerivCLM ℂ (1 : ℂ) η : 𝓓(rectAB a b, ℂ)) (pullbackMap n w) =
      fderiv ℝ η (pullbackMap n w) 1 := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (η.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
  have hdI : (TestFunction.lineDerivCLM ℂ Complex.I η : 𝓓(rectAB a b, ℂ)) (pullbackMap n w) =
      fderiv ℝ η (pullbackMap n w) Complex.I := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (η.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, liftTestℂ_apply_aux, hd1, hdI]
  rw [hX, hY]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem transposePDO_lewyOp (n : ℕ) [NeZero n] :
    transposePDO (pdoX (0 : Fin n) - Complex.I • pdoY (0 : Fin n)) =
      toPDO (.smul (-1) (.add (.genX 0) (.smul (-Complex.I) (.genY 0)))) := by
  rw [transposePDO_sub, transposePDO_smul, transposePDO_pdoX, transposePDO_pdoY,
    LeftInvariantPDO.toPDO_smul, LeftInvariantPDO.toPDO_add, LeftInvariantPDO.toPDO_smul,
    ← pdoX_def, ← pdoY_def]
  module

end PullbackTests

/-! ### Polar Coordinate Pullback Integral and the Distribution `lewyW` -/

section PolarPullbackIntegral

private lemma symm_xIdx {n : ℕ} (j : Fin n) :
    (CRHeisenberg.coordIdxEquiv n).symm (xIdx j) = .inl (.inl j) :=
  (CRHeisenberg.coordIdxEquiv n).symm_apply_apply _

private lemma symm_yIdx {n : ℕ} (j : Fin n) :
    (CRHeisenberg.coordIdxEquiv n).symm (yIdx j) = .inl (.inr j) :=
  (CRHeisenberg.coordIdxEquiv n).symm_apply_apply _

private lemma symm_tIdx (n : ℕ) :
    (CRHeisenberg.coordIdxEquiv n).symm (tIdx n) = .inr () :=
  (CRHeisenberg.coordIdxEquiv n).symm_apply_apply _

private def idxSplitEquiv (n : ℕ) [NeZero n] :
    ((Unit ⊕ Unit) ⊕ Unit) ⊕ ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) ≃
      Fin (2 * n + 1) where
  toFun
    | .inl (.inl (.inl ())) => xIdx 0
    | .inl (.inl (.inr ())) => yIdx 0
    | .inl (.inr ()) => tIdx n
    | .inr (.inl j) => xIdx j.1
    | .inr (.inr j) => yIdx j.1
  invFun i :=
    match (CRHeisenberg.coordIdxEquiv n).symm i with
    | .inl (.inl j) => if hj : j = 0 then .inl (.inl (.inl ())) else .inr (.inl ⟨j, hj⟩)
    | .inl (.inr j) => if hj : j = 0 then .inl (.inl (.inr ())) else .inr (.inr ⟨j, hj⟩)
    | .inr () => .inl (.inr ())
  left_inv x := by
    rcases x with ((⟨⟩ | ⟨⟩) | ⟨⟩) | (j | j)
    · change (match (CRHeisenberg.coordIdxEquiv n).symm (xIdx 0) with | _ => _) = _
      rw [symm_xIdx]
      simp
    · change (match (CRHeisenberg.coordIdxEquiv n).symm (yIdx 0) with | _ => _) = _
      rw [symm_yIdx]
      simp
    · change (match (CRHeisenberg.coordIdxEquiv n).symm (tIdx n) with | _ => _) = _
      rw [symm_tIdx]
    · change (match (CRHeisenberg.coordIdxEquiv n).symm (xIdx j.1) with | _ => _) = _
      rw [symm_xIdx]
      simp [j.2]
    · change (match (CRHeisenberg.coordIdxEquiv n).symm (yIdx j.1) with | _ => _) = _
      rw [symm_yIdx]
      simp [j.2]
  right_inv i := by
    obtain ⟨(j | j) | ⟨⟩, rfl⟩ := (CRHeisenberg.coordIdxEquiv n).surjective i
    · by_cases hj : j = 0
      · subst hj; simp; rfl
      · simp [hj]; rfl
    · by_cases hj : j = 0
      · subst hj; simp; rfl
      · simp [hj]; rfl
    · simp; rfl

private def splitEuclidEquiv (n : ℕ) [NeZero n] :
    ((ℝ × ℝ) × ℝ) × (({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) ≃ᵐ
      EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  let e1 : ((Unit ⊕ Unit) → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      ((MeasurableEquiv.piUnique (fun _ ↦ ℝ)).prodCongr
        (MeasurableEquiv.piUnique (fun _ ↦ ℝ)))
  let e2 : (((Unit ⊕ Unit) ⊕ Unit) → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      (e1.prodCongr (MeasurableEquiv.piUnique (fun _ ↦ ℝ)))
  let e3 : ((((Unit ⊕ Unit) ⊕ Unit) ⊕
      ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0})) → ℝ) ≃ᵐ
      ((ℝ × ℝ) × ℝ) × (({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      (e2.prodCongr (MeasurableEquiv.refl _))
  (e3.symm.trans (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (idxSplitEquiv n))).trans
    (MeasurableEquiv.toLp 2 (Fin (2 * n + 1) → ℝ))

private lemma measurePreserving_splitEuclidEquiv (n : ℕ) [NeZero n] :
    MeasurePreserving (splitEuclidEquiv n) volume volume := by
  let mp1 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit ↦ ℝ)).trans
        ((MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)))) volume volume :=
    ((volume_preserving_piUnique (fun _ : Unit ↦ ℝ)).prod
      (volume_preserving_piUnique (fun _ : Unit ↦ ℝ))).comp
      (volume_measurePreserving_sumPiEquivProdPi _)
  let mp2 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Unit ⊕ Unit) ⊕ Unit ↦ ℝ)).trans
        (((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit ↦ ℝ)).trans
          ((MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)).prodCongr
            (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)))).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)))) volume volume :=
    (mp1.prod (volume_preserving_piUnique (fun _ : Unit ↦ ℝ))).comp
      (volume_measurePreserving_sumPiEquivProdPi _)
  let mp3 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : ((Unit ⊕ Unit) ⊕ Unit) ⊕
            ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) ↦ ℝ)).trans
        ((((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Unit ⊕ Unit) ⊕ Unit ↦ ℝ)).trans
          (((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit ↦ ℝ)).trans
            ((MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)).prodCongr
              (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)))).prodCongr
            (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ))))).prodCongr
          (MeasurableEquiv.refl _))) volume volume :=
    (mp2.prod (MeasurePreserving.id _)).comp
      (volume_measurePreserving_sumPiEquivProdPi _)
  exact ((PiLp.volume_preserving_toLp (Fin (2 * n + 1))).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (idxSplitEquiv n))).comp mp3.symm

private lemma splitEuclidEquiv_xCoord0 {n : ℕ} [NeZero n] (p : ℝ × ℝ) (t : ℝ)
    (u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) :
    xCoord 0 (splitEuclidEquiv n ((p, t), u)) = p.1 := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (idxSplitEquiv n) _)
    (idxSplitEquiv n (.inl (.inl (.inl ())))) = p.1
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma splitEuclidEquiv_yCoord0 {n : ℕ} [NeZero n] (p : ℝ × ℝ) (t : ℝ)
    (u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) :
    yCoord 0 (splitEuclidEquiv n ((p, t), u)) = p.2 := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (idxSplitEquiv n) _)
    (idxSplitEquiv n (.inl (.inl (.inr ())))) = p.2
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma splitEuclidEquiv_tCoord {n : ℕ} [NeZero n] (p : ℝ × ℝ) (t : ℝ)
    (u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) :
    tCoord (splitEuclidEquiv n ((p, t), u)) = t := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (idxSplitEquiv n) _)
    (idxSplitEquiv n (.inl (.inr ()))) = t
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma splitEuclidEquiv_xCoord {n : ℕ} [NeZero n] (p : ℝ × ℝ) (t : ℝ)
    (u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) (j : {j : Fin n // j ≠ 0}) :
    xCoord j.1 (splitEuclidEquiv n ((p, t), u)) = u (.inl j) := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (idxSplitEquiv n) _)
    (idxSplitEquiv n (.inr (.inl j))) = u (.inl j)
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma splitEuclidEquiv_yCoord {n : ℕ} [NeZero n] (p : ℝ × ℝ) (t : ℝ)
    (u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) (j : {j : Fin n // j ≠ 0}) :
    yCoord j.1 (splitEuclidEquiv n ((p, t), u)) = u (.inr j) := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (idxSplitEquiv n) _)
    (idxSplitEquiv n (.inr (.inr j))) = u (.inr j)
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma integral_rectAB_polar_slice {a b : ℝ} (ha : 0 < a)
    (η : 𝓓(rectAB a b, ℂ)) (t : ℝ) :
    (∫ p : ℝ × ℝ, η (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (Real.pi : ℂ) * ∫ s : ℝ, if 0 < s then η ((s : ℂ) + (t : ℂ) * Complex.I) else 0 := by
  let f : ℝ × ℝ → ℂ := fun p ↦ η (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  change ∫ p, f p = _
  rw [← integral_comp_polarCoord_symm f]
  have htrig : ∀ q : ℝ × ℝ,
      q.1 • f (polarCoord.symm q) =
        ((q.1 : ℂ) * η (((q.1 ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) * (1 : ℂ) := by
    intro q
    have hsq : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = q.1 ^ 2 := mul_one _
    simp only [f, Complex.real_smul, hsq, mul_one]
  rw [polarCoord_target]
  simp_rw [htrig]
  rw [Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (f := fun ρ : ℝ ↦ (ρ : ℂ) * η (((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      (g := fun _ : ℝ ↦ (1 : ℂ))]
  have hθ : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) = 2 * (Real.pi : ℂ) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul, mul_one]
    push_cast
    ring
  have hρ_cut : (∫ ρ in Set.Ioi (0 : ℝ),
        (ρ : ℂ) * η (((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ ρ in (0 : ℝ)..√a, (ρ : ℂ) * η (((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg a),
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    ext ρ
    by_cases h0 : 0 < ρ
    · by_cases ha_le : ρ ≤ √a
      · simp [h0, ha_le]
      · have hgt : √a < ρ := not_le.mp ha_le
        have hsq : a < ρ ^ 2 := by
          calc a = (√a) ^ 2 := (Real.sq_sqrt ha.le).symm
            _ < ρ ^ 2 := by nlinarith [Real.sqrt_nonneg a]
        have hout : ((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I ∉ rectAB a b := by
          intro hmem
          rw [mem_rectAB_iff] at hmem
          have hre : (((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = ρ ^ 2 := by
            rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
              Complex.I_re, Complex.ofReal_im, Complex.I_im]
            ring
          linarith [hmem.1.2, hre]
        have hzero : η (((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hout (η.tsupport_subset hmem)
        simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioc, h0, ha_le, and_false,
          ↓reduceIte, hzero, mul_zero]
    · simp [h0]
  have hρ_sub : (∫ ρ in (0 : ℝ)..√a,
        (ρ : ℂ) * η (((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..a, η ((s : ℂ) + (t : ℂ) * Complex.I) := by
    let g : ℝ → ℂ := fun s ↦ η ((s : ℂ) + (t : ℂ) * Complex.I)
    have hsm : (∫ ρ in (0 : ℝ)..√a, (ρ : ℂ) * η (((ρ ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        (1 / 2 : ℂ) * ∫ ρ in (0 : ℝ)..√a, (2 * ρ) • g (ρ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      simp only [g, Complex.real_smul]
      push_cast
      ring
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (√a), HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * x) x :=
      fun x _ ↦ by simpa using (hasDerivAt_pow 2 x)
    have hcont_d : ContinuousOn (fun ρ : ℝ ↦ 2 * ρ) (Set.uIcc (0 : ℝ) (√a)) :=
      (continuous_const.mul continuous_id).continuousOn
    have hcont_g : Continuous g :=
      η.continuous.comp ((Complex.continuous_ofReal).add continuous_const)
    have hsub := intervalIntegral.integral_deriv_smul_comp hderiv hcont_d hcont_g
    simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.sq_sqrt ha.le] at hsub
    rw [hsm, hsub]
  have hs_ext : ∫ s in (0 : ℝ)..a, η ((s : ℂ) + (t : ℂ) * Complex.I) =
      ∫ s : ℝ, if 0 < s then η ((s : ℂ) + (t : ℂ) * Complex.I) else 0 := by
    rw [intervalIntegral.integral_of_le ha.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    ext s
    by_cases h0 : 0 < s
    · by_cases hsa : s ≤ a
      · simp [h0, hsa]
      · have hout : (s : ℂ) + (t : ℂ) * Complex.I ∉ rectAB a b := by
          rw [mem_rectAB_iff]
          simp [not_le.mp hsa |>.not_gt]
        have hzero : η ((s : ℂ) + (t : ℂ) * Complex.I) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hout (η.tsupport_subset hmem)
        simp [h0, hsa, hzero]
    · simp [h0]
  rw [hθ, hρ_cut, hρ_sub, hs_ext]
  ring

theorem complexPairing_ofHnFun_lewyF0_compTestℂ {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (har : a + (n : ℝ) * r ^ 2 ≤ 1)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (η : 𝓓(rectAB a b, ℂ)) :
    (ofHnFun Ω (lewyF0 n)).complexPairing (compTestℂ hr hKΩ η) =
      (Real.pi : ℂ) * ∫ z : ℂ, η z * if 0 < z.re then (lewyG z.im : ℂ) else 0 := by
  have hloc : LocallyIntegrableOn (coordPull (lewyF0 n)) Ω volume :=
    (ContDiff.continuous (isSmoothHn_lewyF0 n)).locallyIntegrable.locallyIntegrableOn _
  rw [complexPairing_ofHnFun Ω hloc (compTestℂ hr hKΩ η)]
  have hnorm_box : ∀ w ∈ boxCompact n a b r,
      ‖((CRHeisenberg.euclidCoords n).symm w).horiz‖ ≤ 1 := by
    intro w hw
    rw [mem_boxCompact_iff] at hw
    have hsq : ‖((CRHeisenberg.euclidCoords n).symm w).horiz‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin n, ‖((CRHeisenberg.euclidCoords n).symm w).horiz j‖ ^ 2 ≤
          if j = 0 then xCoord 0 w ^ 2 + yCoord 0 w ^ 2 else r ^ 2 := fun j ↦ by
        have hz : ((CRHeisenberg.euclidCoords n).symm w).horiz j =
            ⟨xCoord j w, yCoord j w⟩ := by
          have hx := xCoord_euclidCoords j ((CRHeisenberg.euclidCoords n).symm w)
          have hy := yCoord_euclidCoords j ((CRHeisenberg.euclidCoords n).symm w)
          rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at hx hy
          exact Complex.ext hx.symm hy.symm
        rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        by_cases hj : j = 0
        · subst hj; simp [sq]
        · simp only [hj, ↓reduceIte]
          have hjx := (hw.2.2 ⟨j, hj⟩).1
          have hjy := (hw.2.2 ⟨j, hj⟩).2
          have hxr : xCoord j w ^ 2 ≤ (r / 2) ^ 2 := by
            rw [← sq_abs (xCoord j w)]
            exact sq_le_sq' (by linarith [abs_nonneg (xCoord j w)]) hjx
          have hyr : yCoord j w ^ 2 ≤ (r / 2) ^ 2 := by
            rw [← sq_abs (yCoord j w)]
            exact sq_le_sq' (by linarith [abs_nonneg (yCoord j w)]) hjy
          nlinarith [sq_nonneg r]
      calc ∑ j : Fin n, ‖((CRHeisenberg.euclidCoords n).symm w).horiz j‖ ^ 2
          ≤ ∑ j : Fin n, (if j = 0 then xCoord 0 w ^ 2 + yCoord 0 w ^ 2 else r ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ ≤ ∑ j : Fin n, (if j = 0 then xCoord 0 w ^ 2 + yCoord 0 w ^ 2 else 0) +
              ∑ _j : Fin n, r ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs <;> linarith [sq_nonneg r, sq_nonneg (xCoord 0 w), sq_nonneg (yCoord 0 w)]
        _ ≤ a + (n : ℝ) * r ^ 2 := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul]
            linarith [hw.1]
        _ ≤ 1 := har
    nlinarith [norm_nonneg ((CRHeisenberg.euclidCoords n).symm w).horiz]
  have hint_eq : (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        compTestℂ hr hKΩ η w * coordPull (lewyF0 n) w) =
      fun w ↦ (otherHorizCut n r hr w : ℂ) * η (pullbackMap n w) * (lewyG (tCoord w) : ℂ) := by
    ext w
    by_cases hw : w ∈ boxCompact n a b r
    · rw [compTestℂ_apply, coordPull_apply, lewyF0_eq_of_norm_horiz_le (hnorm_box w hw)]
      have ht : ((CRHeisenberg.euclidCoords n).symm w).vert = tCoord w := by
        have h := tCoord_euclidCoords ((CRHeisenberg.euclidCoords n).symm w)
        rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at h
        exact h.symm
      rw [ht]
    · have h0 : compTestℂ hr hKΩ η w = 0 := by
        rw [compTestℂ_apply]
        exact supp_pullback_box hr η (fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun htz ↦ hz (η.tsupport_subset htz)) hw
      have h0' : (otherHorizCut n r hr w : ℂ) * η (pullbackMap n w) = 0 := by
        simpa [compTestℂ_apply] using h0
      rw [h0, zero_mul, h0', zero_mul]
  rw [hint_eq, ← (measurePreserving_splitEuclidEquiv n).integral_comp']
  have hsplit_fn : (fun z : ((ℝ × ℝ) × ℝ) ×
        (({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ) ↦
        (otherHorizCut n r hr (splitEuclidEquiv n z) : ℂ) *
          η (pullbackMap n (splitEuclidEquiv n z)) *
          (lewyG (tCoord (splitEuclidEquiv n z)) : ℂ)) =
      fun z ↦
        (η (((z.1.1.1 ^ 2 + z.1.1.2 ^ 2 : ℝ) : ℂ) + (z.1.2 : ℂ) * Complex.I) *
          (lewyG z.1.2 : ℂ)) *
        ((∏ k : {j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}, bump1D r hr (z.2 k) : ℝ) : ℂ) := by
    ext ⟨⟨p, t⟩, u⟩
    have hpb : pullbackMap n (splitEuclidEquiv n ((p, t), u)) =
        ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      rw [pullbackMap_def, splitEuclidEquiv_xCoord0, splitEuclidEquiv_yCoord0,
        splitEuclidEquiv_tCoord]
    have hoc : otherHorizCut n r hr (splitEuclidEquiv n ((p, t), u)) =
        ∏ k : {j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}, bump1D r hr (u k) := by
      rw [otherHorizCut_def_aux, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [splitEuclidEquiv_xCoord, splitEuclidEquiv_yCoord]
    rw [hpb, hoc, splitEuclidEquiv_tCoord]
    ring
  rw [hsplit_fn, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun z : (ℝ × ℝ) × ℝ ↦
        η (((z.1.1 ^ 2 + z.1.2 ^ 2 : ℝ) : ℂ) + (z.2 : ℂ) * Complex.I) * (lewyG z.2 : ℂ))
      (g := fun u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ ↦
        ((∏ k, bump1D r hr (u k) : ℝ) : ℂ))]
  have hu_one : ∫ u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ,
      ((∏ k, bump1D r hr (u k) : ℝ) : ℂ) = 1 := by
    have hint_u : Integrable (fun u : ({j : Fin n // j ≠ 0} ⊕ {j : Fin n // j ≠ 0}) → ℝ ↦
        ∏ k, bump1D r hr (u k)) := by
      refine Integrable.fintype_prod fun _ ↦ ?_
      exact (contDiff_bump1D r hr).continuous.integrable_of_hasCompactSupport
        (ContDiffBump.hasCompactSupport_normed _)
    simp_rw [← Complex.ofRealCLM_apply]
    rw [Complex.ofRealCLM.integral_comp_comm hint_u, integral_fintype_prod_volume_eq_pow,
      integral_bump1D r hr, one_pow, Complex.ofRealCLM_apply, Complex.ofReal_one]
  rw [hu_one, mul_one]
  let g_pt : (ℝ × ℝ) × ℝ → ℂ := fun z ↦
    η (((z.1.1 ^ 2 + z.1.2 ^ 2 : ℝ) : ℂ) + (z.2 : ℂ) * Complex.I) * (lewyG z.2 : ℂ)
  have hg_cont : Continuous g_pt :=
    (η.continuous.comp (((Complex.continuous_ofReal).comp
      ((continuous_fst.comp continuous_fst).pow 2 |>.add
        ((continuous_snd.comp continuous_fst).pow 2))).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).mul
      (Complex.continuous_ofReal.comp (contDiff_lewyG.continuous.comp continuous_snd))
  have hg_supp : HasCompactSupport g_pt := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : ℝ × ℝ) (√a + 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))) fun z hz ↦ ?_
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, not_and_or] at hz
    rcases hz with hp | ht
    · rw [not_le] at hp
      have hmax : √a + 1 < max |z.1.1| |z.1.2| := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      have hsq : a < z.1.1 ^ 2 + z.1.2 ^ 2 := by
        rcases le_max_iff.mp (le_of_lt hmax) with hx | hy
        · have hx' : √a < |z.1.1| := by linarith
          calc a = (√a) ^ 2 := (Real.sq_sqrt ha.le).symm
            _ < |z.1.1| ^ 2 := by nlinarith [Real.sqrt_nonneg a]
            _ = z.1.1 ^ 2 := sq_abs z.1.1
            _ ≤ z.1.1 ^ 2 + z.1.2 ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        · have hy' : √a < |z.1.2| := by linarith
          calc a = (√a) ^ 2 := (Real.sq_sqrt ha.le).symm
            _ < |z.1.2| ^ 2 := by nlinarith [Real.sqrt_nonneg a]
            _ = z.1.2 ^ 2 := sq_abs z.1.2
            _ ≤ z.1.1 ^ 2 + z.1.2 ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      have hout : ((z.1.1 ^ 2 + z.1.2 ^ 2 : ℝ) : ℂ) + (z.2 : ℂ) * Complex.I ∉ rectAB a b := by
        intro hmem
        rw [mem_rectAB_iff] at hmem
        have hre : (((z.1.1 ^ 2 + z.1.2 ^ 2 : ℝ) : ℂ) + (z.2 : ℂ) * Complex.I).re =
            z.1.1 ^ 2 + z.1.2 ^ 2 := by
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, Complex.ofReal_im, Complex.I_im]
          ring
        linarith [hmem.1.2, hre]
      have h0 : η (((z.1.1 ^ 2 + z.1.2 ^ 2 : ℝ) : ℂ) + (z.2 : ℂ) * Complex.I) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hout (η.tsupport_subset hmem)
      dsimp only [g_pt]
      rw [h0, zero_mul]
    · simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht0 | ht1
      · simp [g_pt, lewyG_eq_zero_of_nonpos ht0.le]
      · simp [g_pt, lewyG_eq_zero_of_one_le ht1.le]
  have hg_int : Integrable g_pt (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hg_cont.integrable_of_hasCompactSupport hg_supp
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hg_int]
  have hlhs_t : (∫ t : ℝ, ∫ p : ℝ × ℝ, g_pt (p, t)) =
      (Real.pi : ℂ) * ∫ t : ℝ, (∫ s : ℝ,
        if 0 < s then η ((s : ℂ) + (t : ℂ) * Complex.I) else 0) * (lewyG t : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [g_pt]
    rw [integral_mul_const, integral_rectAB_polar_slice ha η t]
    ring
  rw [hlhs_t]
  congr 1
  have hint_c : Integrable (fun z : ℂ ↦ η z * if 0 < z.re then (lewyG z.im : ℂ) else 0) := by
    have hm : AEStronglyMeasurable
        (fun z : ℂ ↦ η z * if 0 < z.re then (lewyG z.im : ℂ) else 0) volume :=
      (η.continuous.measurable.mul (Measurable.ite
        (measurableSet_lt measurable_const Complex.continuous_re.measurable)
        (Complex.continuous_ofReal.comp
          (contDiff_lewyG.continuous.comp Complex.continuous_im)).measurable
        measurable_const)).aestronglyMeasurable
    have hmaj : Integrable (fun z : ℂ ↦ ‖η z‖ * ‖(lewyG z.im : ℂ)‖) volume :=
      Continuous.integrable_of_hasCompactSupport
        (η.continuous.norm.mul (Complex.continuous_ofReal.comp
          (contDiff_lewyG.continuous.comp Complex.continuous_im)).norm)
        η.hasCompactSupport.norm.mul_right
    refine hmaj.mono' hm (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    split_ifs
    · simp only [Complex.norm_real, Real.norm_eq_abs, le_refl]
    · rw [norm_zero, mul_zero]
      positivity
  have hint_p : Integrable (fun p : ℝ × ℝ ↦
        η (Complex.measurableEquivRealProd.symm p) *
          if 0 < (Complex.measurableEquivRealProd.symm p).re then
            (lewyG (Complex.measurableEquivRealProd.symm p).im : ℂ) else 0)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hint_c
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp',
    Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_p]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hsymm : ∀ s : ℝ, Complex.measurableEquivRealProd.symm (s, t) =
      (s : ℂ) + (t : ℂ) * Complex.I := fun s ↦ by
    apply Complex.ext <;> simp
  simp_rw [hsymm]
  have hfact : (fun s : ℝ ↦ η ((s : ℂ) + (t : ℂ) * Complex.I) *
        if 0 < ((s : ℂ) + (t : ℂ) * Complex.I).re then
          (lewyG ((s : ℂ) + (t : ℂ) * Complex.I).im : ℂ) else 0) =
      fun s : ℝ ↦ (if 0 < s then η ((s : ℂ) + (t : ℂ) * Complex.I) else 0) * (lewyG t : ℂ) := by
    ext s
    have hre : ((s : ℂ) + (t : ℂ) * Complex.I).re = s := by simp
    have him : ((s : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [hre, him]
    split_ifs <;> simp
  rw [hfact, integral_mul_const]

/-- Pulled-back distribution $W(\eta) = -2\, v(\mathrm{liftTest}_{\mathbb{C}}(\eta))$ on
`rectAB a b`. -/
def lewyW {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (v : 𝓓'(Ω, ℂ)) : 𝓓'(rectAB a b, ℂ) :=
  (-2 : ℂ) •
    (((v.complexPairing.restrictScalars ℝ).comp
      ((liftTestℂ hr hKΩ).restrictScalars ℝ)).comp
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM))

private lemma lewyW_apply_aux {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (v : 𝓓'(Ω, ℂ)) (φ : 𝓓(rectAB a b, ℝ)) :
    lewyW hr hKΩ v φ =
      (-2 : ℂ) * v.complexPairing (liftTestℂ hr hKΩ
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)) := rfl

theorem complexPairing_lewyW {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (v : 𝓓'(Ω, ℂ)) (η : 𝓓(rectAB a b, ℂ)) :
    (lewyW hr hKΩ v).complexPairing η = -(2 : ℂ) * v.complexPairing (liftTestℂ hr hKΩ η) := by
  rw [Distribution.complexPairing_apply, lewyW_apply_aux, lewyW_apply_aux]
  have hdecomp : TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM η) +
      Complex.I • TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM η) = η := by
    ext z
    simp only [add_apply, smul_apply, smul_eq_mul, TestFunction.postcompCLM_apply,
      Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm]
    exact Complex.re_add_im (η z)
  calc (-2 : ℂ) * v.complexPairing (liftTestℂ hr hKΩ
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM η))) +
        Complex.I * ((-2 : ℂ) * v.complexPairing (liftTestℂ hr hKΩ
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM η))))
      = (-2 : ℂ) * (v.complexPairing (liftTestℂ hr hKΩ
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM η))) +
          Complex.I * v.complexPairing (liftTestℂ hr hKΩ
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
              (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM η)))) := by ring
    _ = (-2 : ℂ) * v.complexPairing (liftTestℂ hr hKΩ
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM η) +
          Complex.I • TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM η))) := by
        simp only [map_add, map_smul, smul_eq_mul]
    _ = -(2 : ℂ) * v.complexPairing (liftTestℂ hr hKΩ η) := by rw [hdecomp]

theorem lewyW_vanish_re_neg {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (hr : 0 < r)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    (v : 𝓓'(Ω, ℂ)) :
    Distribution.IsVanishingOn (lewyW hr hKΩ v) {z : ℂ | z.re < 0} := by
  intro φ hφ
  rw [lewyW_apply_aux]
  have hzero : liftTestℂ hr hKΩ (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) = 0 := by
    ext w
    rw [liftTestℂ_apply]
    have hnonneg : 0 ≤ (pullbackMap n w).re := by
      rw [pullbackMap_re]
      positivity
    have hnot : pullbackMap n w ∉ tsupport φ := fun hmem ↦ (hφ hmem).not_ge hnonneg
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hzero, map_zero, mul_zero]

theorem lewyW_cauchyRiemann {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} {a b r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (har : a + (n : ℝ) * r ^ 2 ≤ 1)
    (hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω)
    {v : 𝓓'(Ω, ℂ)}
    (hv : distribEval Ω (pdoX (0 : Fin n) - Complex.I • pdoY (0 : Fin n)) v =
      ofHnFun Ω (lewyF0 n))
    (η : 𝓓(rectAB a b, ℂ)) :
    (∂_{(1 : ℂ)} (lewyW hr hKΩ v) + Complex.I • ∂_{Complex.I} (lewyW hr hKΩ v)).complexPairing η =
      -(Real.pi : ℂ) * ∫ z : ℂ, η z * if 0 < z.re then (lewyG z.im : ℂ) else 0 := by
  rw [Distribution.complexPairing_add, Distribution.complexPairing_smul,
    Distribution.complexPairing_lineDerivOp, Distribution.complexPairing_lineDerivOp,
    complexPairing_lewyW, complexPairing_lewyW]
  have hline1 : (∂_{(1 : ℂ)} η) = TestFunction.lineDerivCLM ℂ (1 : ℂ) η := by
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℂ]
  have hlineI : (∂_{Complex.I} η) = TestFunction.lineDerivCLM ℂ Complex.I η := by
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℂ]
  rw [hline1, hlineI]
  have hlin : -(-(2 : ℂ) * v.complexPairing (liftTestℂ hr hKΩ (TestFunction.lineDerivCLM ℂ 1 η))) +
        Complex.I * -(-(2 : ℂ) * v.complexPairing
          (liftTestℂ hr hKΩ (TestFunction.lineDerivCLM ℂ Complex.I η))) =
      -(v.complexPairing (-(2 : ℂ) • liftTestℂ hr hKΩ
        (TestFunction.lineDerivCLM ℂ (1 : ℂ) η +
          Complex.I • TestFunction.lineDerivCLM ℂ Complex.I η))) := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  rw [hlin, ← testPDOExpr_lewyTrans_compTestℂ hr hKΩ η,
    ← complexPairing_distribEval_eq Ω (transposePDO_lewyOp n) v (compTestℂ hr hKΩ η), hv,
    complexPairing_ofHnFun_lewyF0_compTestℂ ha hr har hKΩ η]
  ring

end PolarPullbackIntegral

end Papers.arxiv_2512_11806

end
