module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Standalone Lean Counterexamples for Statement Discrepancies (`arXiv:2511.23257v1`)

Standalone, `sorry`-free Lean counterexamples illustrating Errata 1, 2, 3, 5, 6, and 7 of
Alain Connes and Walter D. van Suijlekom,
*Quadratic Forms, Real Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`). (Erratum 4 is witnessed in
`Papers.arxiv_2511_23257.not_comm_grading_of_a_not_even` and `lagrangeKernelPoly_zero_I` in
`FiniteEven.lean`.)

Built directly on canonical `Mathlib` types (`ℝ`, `ℂ`, `Matrix`, `MeasureTheory.integral`,
`MeasureTheory.Lp`, `Distribution`) under standard Lean axioms.

## Main declarations

* **Erratum 1 (Theorem 1.2 vs Remark 4.3, lines 811–815 & 1121–1122)**:
  `deltaDerivZero`, `reflectTest`, `symmetrizeTestDist`, `symmetrize_deltaDerivZero_eq_zero`,
  `errBasisU0`, `errBasisU0_conv_sum`, `errKernelTestU0`, `exists_cutoff_eq_one_Icc`,
  `erratum1_nuance_deltaDerivZero`.
* **Erratum 2 (Section 3 Theorem 3.1 proof, line 982)**:
  `errWitnessXiFun`, `errWitnessXiLp`, `norm_errWitnessXiLp`,
  `erratum2_cauchy_schwarz_missing_sqrt`, `erratum2_cauchy_schwarz_with_sqrt`.
* **Erratum 3 (Section 4.3 line 1143 vs 1482 & Section 7 Lemma 7.3 line 1459)**:
  `erratum3_poly_spectral_action_half`, `erratum3_poly_lem_sa_factorial`,
  `erratum3_gaussian_spectral_action_half`, `erratum3_gaussian_lem_sa_factorial`.
* **Erratum 5 (Appendix B.1 Proposition B.1, lines 1738–1747)**:
  `errDirac3`, `errGrading3`, `errLagrangePoly3`, `errSpecActionMat3`,
  `errDist5`, `errQ5`, `errVec5`, `errFourier01`, `errFourierShifted`,
  `erratum5_simplest_scalar_counterexample`.
* **Erratum 6 (Appendix B.2 Proposition B.3, lines 1836–1842)**:
  `errMu3`, `IsInErrConeC3Plus`, `IsExtremeRayOfErrC3Plus`, `errMu3RestrictE`,
  `erratum6_mu3_counterexample`.
* **Erratum 7 (Appendix B.3 Eqs. (31)–(32) & `Q(s)`, lines 1918–2009)**:
  `polyP5`, `evenXi5`, `lagrange5`, `CondRealRooPol`, `CondRealRooPol1`,
  `erratum7a_satisfies_realroopol`, `erratum7a_satisfies_realroopol1`,
  `erratum7a_negative_discriminant`, `erratum7a_complex_root`, `oddEta5`, `qPaperOdd`,
  `lagrange5_oddEta5_eq_mul_qPaperOdd`, `erratum7b_qPaper_missing_zero_root`,
  `erratum7b_div_zero_at_neg_two`, `erratum7b_at_neg_half`, `erratum7b_sharp_real_roots_iff`.

## Source correspondence

Corresponds to statement discrepancies documented in `README.md` (`## Formalization Notes`)
for `Araki-final-oct25.tex` (`arXiv:2511.23257v1`).

## Formalization notes

Provides the compiling counterexamples accompanying `README.md`.
-/

public section

noncomputable section

open Complex Filter LineDeriv Matrix MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Real Topology

namespace Papers.arxiv_2511_23257.Errata

/-! ### Erratum 1: Theorem 1.2 vs Remark 4.3 (`δ'_0`, 811–815 & 1121–1122) -/

section Erratum1

/-- The first derivative `δ'_0 = ∂_1 δ_0` of the Dirac distribution at `0` in `𝓓'(ℝ, ℝ)`. -/
@[expose]
def deltaDerivZero : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  ∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))

theorem deltaDerivZero_def :
    deltaDerivZero = ∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) := rfl

@[simp, grind =]
theorem deltaDerivZero_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    deltaDerivZero φ = -deriv (φ : ℝ → ℝ) 0 := by
  rw [deltaDerivZero_def, Distribution.lineDerivOp_apply_apply, Distribution.delta_apply]
  have h1 : ∂_{(1 : ℝ)} φ 0 = lineDeriv ℝ (φ : ℝ → ℝ) 0 1 :=
    TestFunction.lineDerivCLM_apply_of_le le_top
  have hdiff : DifferentiableAt ℝ (φ : ℝ → ℝ) 0 := φ.contDiff.differentiable (by simp) 0
  rw [FunLike.coe_neg, Pi.neg_apply, h1, hdiff.lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- Reflection `φ ↦ (x ↦ φ (-x))` on test functions `𝓓(ℝ, ℝ)`. -/
@[expose]
def reflectTest (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun x := φ (-x)
  contDiff' := φ.contDiff.comp contDiff_neg
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)
  tsupport_subset' := Set.subset_univ _

theorem reflectTest_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (reflectTest φ : ℝ → ℝ) = fun x ↦ φ (-x) := rfl

@[simp, grind =]
theorem reflectTest_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : reflectTest φ x = φ (-x) := rfl

/-- Even symmetrization `T(φ) + T(φ(-·))` of a real distribution on `ℝ`. -/
@[expose]
def symmetrizeTestDist (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ :=
  T φ + T (reflectTest φ)

theorem symmetrizeTestDist_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    symmetrizeTestDist T φ = T φ + T (reflectTest φ) := rfl

@[simp, grind =]
theorem symmetrizeTestDist_apply (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    symmetrizeTestDist T φ = T φ + T (reflectTest φ) := rfl

/-- For `L ≥ 0`, `deltaDerivZero` is supported in `[0, L]`. -/
theorem dsupport_deltaDerivZero_subset_Icc {L : ℝ} (hL : 0 ≤ L) :
    Distribution.dsupport deltaDerivZero ⊆ Set.Icc 0 L := by
  refine (Distribution.dsupport_lineDerivOp_subset (1 : ℝ)).trans ?_
  rw [Distribution.dsupport_delta (0 : ℝ) trivial, Set.singleton_subset_iff]
  exact ⟨le_rfl, hL⟩

/-- The even symmetrization of `δ'_0` vanishes identically on all test functions `φ`. -/
theorem symmetrize_deltaDerivZero_eq_zero (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    symmetrizeTestDist deltaDerivZero φ = 0 := by
  rw [symmetrizeTestDist_apply, deltaDerivZero_apply, deltaDerivZero_apply]
  have hd : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) 0) (-0) := by
    simpa using (φ.contDiff.differentiable (by simp) 0).hasDerivAt
  have hcomp : HasDerivAt (fun x : ℝ ↦ φ (-x)) (-deriv (φ : ℝ → ℝ) 0) 0 := by
    simpa [Function.comp_def] using hd.comp 0 (hasDerivAt_neg 0)
  have hfun : (reflectTest φ : ℝ → ℝ) = fun x ↦ φ (-x) := rfl
  rw [hfun, hcomp.deriv]; ring

/-- The constant-mode basis function `U_0(x) = L^{-1/2} 1_{[0, L]}(x)` on `ℝ`. -/
@[expose]
def errBasisU0 (L x : ℝ) : ℝ := if x ∈ Set.Icc 0 L then (Real.sqrt L)⁻¹ else 0

theorem errBasisU0_def (L x : ℝ) :
    errBasisU0 L x = if x ∈ Set.Icc 0 L then (Real.sqrt L)⁻¹ else 0 := rfl

@[simp, grind =]
theorem errBasisU0_apply_mem {L x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    errBasisU0 L x = (Real.sqrt L)⁻¹ := by simp [errBasisU0_def, hx]

@[simp, grind =]
theorem errBasisU0_apply_notMem {L x : ℝ} (hx : x ∉ Set.Icc 0 L) :
    errBasisU0 L x = 0 := by simp [errBasisU0_def, hx]

/-- For `L > 0` and `y ∈ [0, L]`, `(U_0^* * U_0)(y) + (U_0^* * U_0)(-y) = 2(1 - y/L)`. -/
theorem errBasisU0_conv_sum {L y : ℝ} (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    (∫ x : ℝ, errBasisU0 L (x - y) * errBasisU0 L x) +
      (∫ x : ℝ, errBasisU0 L (x + y) * errBasisU0 L x) = 2 * (1 - y / L) := by
  have hmul : (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ = L⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hL.le]
  have hf1 : (fun x : ℝ ↦ errBasisU0 L (x - y) * errBasisU0 L x) =
      (Set.Icc y L).indicator (fun _ ↦ L⁻¹) := by
    ext x
    by_cases hx : x ∈ Set.Icc y L
    · rw [Set.indicator_of_mem hx,
        errBasisU0_apply_mem ⟨by linarith [hx.1], by linarith [hx.2, hy.1]⟩,
        errBasisU0_apply_mem ⟨by linarith [hx.1, hy.1], hx.2⟩, hmul]
    · rw [Set.indicator_of_notMem hx]
      rcases not_and_or.mp (mt Set.mem_Icc.mpr hx) with hlt | hgt
      · rw [errBasisU0_apply_notMem (fun h ↦ hlt (by linarith [h.1])), zero_mul]
      · rw [errBasisU0_apply_notMem (fun h ↦ hgt h.2), mul_zero]
  have hf2 : (fun x : ℝ ↦ errBasisU0 L (x + y) * errBasisU0 L x) =
      (Set.Icc 0 (L - y)).indicator (fun _ ↦ L⁻¹) := by
    ext x
    by_cases hx : x ∈ Set.Icc 0 (L - y)
    · rw [Set.indicator_of_mem hx,
        errBasisU0_apply_mem ⟨by linarith [hx.1, hy.1], by linarith [hx.2]⟩,
        errBasisU0_apply_mem ⟨hx.1, by linarith [hx.2, hy.1]⟩, hmul]
    · rw [Set.indicator_of_notMem hx]
      rcases not_and_or.mp (mt Set.mem_Icc.mpr hx) with hlt | hgt
      · rw [errBasisU0_apply_notMem (fun h ↦ hlt h.1), mul_zero]
      · rw [errBasisU0_apply_notMem (fun h ↦ hgt (by linarith [h.2])), zero_mul]
  rw [hf1, hf2, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le hy.2,
    Real.volume_real_Icc_of_le (sub_nonneg.mpr hy.2), smul_eq_mul, smul_eq_mul]
  field_simp [hL.ne']; ring

/-- Cutoff test function realizing `y ↦ 2 * (1 - y / L)` on `[0, L]`. -/
@[expose]
def errKernelTestU0 (L : ℝ) (χ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun y := χ y * (2 * (1 - y / L))
  contDiff' := χ.contDiff.mul (by fun_prop)
  hasCompactSupport' := χ.hasCompactSupport.mul_right
  tsupport_subset' := Set.subset_univ _

theorem errKernelTestU0_def (L : ℝ) (χ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (errKernelTestU0 L χ : ℝ → ℝ) = fun y ↦ χ y * (2 * (1 - y / L)) := rfl

@[simp, grind =]
theorem errKernelTestU0_apply (L : ℝ) (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (y : ℝ) :
    errKernelTestU0 L χ y = χ y * (2 * (1 - y / L)) := rfl

/-- Existence of a smooth compactly supported cutoff equal to `1` near `[0, L]`. -/
theorem exists_cutoff_eq_one_Icc {L : ℝ} (hL : 0 < L) :
    ∃ χ : 𝓓((⊤ : Opens ℝ), ℝ), ∀ᶠ y in 𝓝ˢ (Set.Icc 0 L), χ y = 1 := by
  let b : ContDiffBump (L / 2) := ⟨L / 2 + 1, L / 2 + 2, by linarith, by linarith⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩,
    mem_nhdsSet_iff_forall.mpr fun y hy ↦ b.eventuallyEq_one_of_mem_ball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, show b.rIn = L / 2 + 1 from rfl, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- **Erratum 1 (Theorem 1.2 vs Remark 4.3, lines 811–815 & 1121–1122)**:
`δ'_0` is supported in `[0, L]` and its even symmetrization `D̃(φ) = δ'_0(φ) + δ'_0(φ(-·))`
vanishes identically on all test functions, yet its `[0, L]` quadratic form at `(U_0, U_0)`
evaluates to `2 / L ≠ 0`. -/
theorem erratum1_nuance_deltaDerivZero {L : ℝ} (hL : 0 < L) (χ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hχ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 L), χ y = 1) :
    Distribution.dsupport deltaDerivZero ⊆ Set.Icc 0 L ∧
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), symmetrizeTestDist deltaDerivZero φ = 0) ∧
      deltaDerivZero (errKernelTestU0 L χ) = 2 / L ∧
      deltaDerivZero (errKernelTestU0 L χ) ≠ 0 := by
  have hχ0 : (χ : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] 1 := mem_nhdsSet_iff_forall.mp hχ 0 ⟨le_rfl, hL.le⟩
  have hfun : (errKernelTestU0 L χ : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ 2 * (1 - y / L) := by
    filter_upwards [hχ0] with y hy; have hy1 : χ y = 1 := hy; simp [hy1]
  have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y / L) (-L⁻¹) 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).div_const L)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y / L)) (-(2 / L)) 0 :=
    (hd1.const_mul 2).congr_deriv (by ring)
  have heval : deltaDerivZero (errKernelTestU0 L χ) = 2 / L := by
    rw [deltaDerivZero_apply, hfun.deriv_eq, hd2.deriv, neg_neg]
  exact ⟨dsupport_deltaDerivZero_subset_Icc hL.le, symmetrize_deltaDerivZero_eq_zero,
    heval, by rw [heval]; exact div_ne_zero two_ne_zero hL.ne'⟩

end Erratum1

/-! ### Erratum 2: Missing Cauchy–Schwarz square root (Theorem 3.1, line 982) -/

section Erratum2

/-- The indicator function `ξ = 1_{[0, 1/4]}` on `ℝ`. -/
@[expose]
def errWitnessXiFun (x : ℝ) : ℂ :=
  Set.indicator (Set.Icc (0 : ℝ) (1 / 4)) (fun _ ↦ 1) x

theorem errWitnessXiFun_def (x : ℝ) :
    errWitnessXiFun x = Set.indicator (Set.Icc (0 : ℝ) (1 / 4)) (fun _ ↦ 1) x := rfl

@[simp, grind =]
theorem errWitnessXiFun_apply (x : ℝ) :
    errWitnessXiFun x = if x ∈ Set.Icc (0 : ℝ) (1 / 4) then 1 else 0 := by
  simp [errWitnessXiFun_def, Set.indicator_apply]

private theorem errWitnessXiFun_ae_eq_one :
    errWitnessXiFun =ᵐ[volume.restrict (Set.Icc (0 : ℝ) (1 / 4))] fun _ ↦ (1 : ℂ) :=
  ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦ by
    rw [errWitnessXiFun_def, Set.indicator_of_mem hx]

/-- `errWitnessXiFun` belongs to `L²([0, 1/4])`. -/
theorem errWitnessXiFun_memLp :
    MemLp errWitnessXiFun 2 (volume.restrict (Set.Icc (0 : ℝ) (1 / 4))) :=
  (memLp_const (1 : ℂ)).ae_eq errWitnessXiFun_ae_eq_one.symm

/-- `1_{[0, 1/4]}` bundled in `L²([0, 1/4])`. -/
@[expose]
def errWitnessXiLp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) (1 / 4))) :=
  errWitnessXiFun_memLp.toLp errWitnessXiFun

theorem errWitnessXiLp_def :
    errWitnessXiLp = errWitnessXiFun_memLp.toLp errWitnessXiFun := rfl

/-- Exact `L²([0, 1/4])` norm `‖1_{[0, 1/4]}‖_{L²} = 1 / 2`. -/
theorem norm_errWitnessXiLp : ‖errWitnessXiLp‖ = 1 / 2 := by
  rw [errWitnessXiLp_def, Lp.norm_def, eLpNorm_congr_ae (errWitnessXiFun_memLp.coeFn_toLp),
    eLpNorm_congr_ae errWitnessXiFun_ae_eq_one,
    eLpNorm_const' (1 : ℂ) (by norm_num) (by norm_num),
    Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [eNorm_one, one_mul, one_div, ENNReal.toReal_ofNat, sub_zero]
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4⁻¹),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _),
    show (4⁻¹ : ℝ) = (2⁻¹) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Erratum 2 (Theorem 3.1 proof, line 982)**:
With `L = 1/4`, `s = 0`, `ξ = 1_{[0, 1/4]}`, `ξ_n = 0`, `|ξ̂(0) - ξ̂_n(0)| = 1/4` strictly
exceeds `‖ξ - ξ_n‖_{L²} * ∫_0^{1/4} e^{2 Im(0) x} dx = 1/8`. -/
theorem erratum2_cauchy_schwarz_missing_sqrt :
    ‖errWitnessXiLp - 0‖ *
        (∫ x in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (2 * (0 : ℂ).im * x)) = 1 / 8 ∧
      ‖∫ x in (0 : ℝ)..(1 / 4 : ℝ),
        (errWitnessXiFun x - 0) * Complex.exp (-Complex.I * 0 * x)‖ = 1 / 4 ∧
      ‖errWitnessXiLp - 0‖ *
          (∫ x in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (2 * (0 : ℂ).im * x)) <
        ‖∫ x in (0 : ℝ)..(1 / 4 : ℝ),
          (errWitnessXiFun x - 0) * Complex.exp (-Complex.I * 0 * x)‖ := by
  have hintR : (∫ x in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (2 * (0 : ℂ).im * x)) = 1 / 4 := by simp
  have hintC :
      (∫ x in (0 : ℝ)..(1 / 4 : ℝ),
        (errWitnessXiFun x - 0) * Complex.exp (-Complex.I * 0 * x)) = (1 / 4 : ℂ) := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ (errWitnessXiFun x - 0) * Complex.exp (-Complex.I * 0 * x))
        (fun _ : ℝ ↦ (1 : ℂ)) (Set.uIcc 0 (1 / 4)) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [errWitnessXiFun_def, Set.indicator_of_mem hx]; simp
    rw [intervalIntegral.integral_congr hcongr]; simp
  rw [sub_zero, norm_errWitnessXiLp, hintR, hintC]; norm_num

/-- With the square root restored, Cauchy–Schwarz holds with equality `1/4 ≤ 1/4`. -/
theorem erratum2_cauchy_schwarz_with_sqrt :
    ‖∫ x in (0 : ℝ)..(1 / 4 : ℝ),
        (errWitnessXiFun x - 0) * Complex.exp (-Complex.I * 0 * x)‖ ≤
      ‖errWitnessXiLp - 0‖ *
        Real.sqrt (∫ x in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (2 * (0 : ℂ).im * x)) := by
  have h1 := erratum2_cauchy_schwarz_missing_sqrt.2.1
  have hintR : (∫ x in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (2 * (0 : ℂ).im * x)) = 1 / 4 := by simp
  rw [h1, sub_zero, norm_errWitnessXiLp, hintR, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end Erratum2

/-! ### Erratum 3: Spectral action derivatives (Section 4.3 line 1143 & Lemma 7.3 line 1459) -/

section Erratum3

private theorem iteratedDeriv_two_sq_zero :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 0 = 2 := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
    ext t; exact ((hasDerivAt_pow 2 t).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2 :
    HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0).deriv

private theorem iteratedDeriv_two_gaussian_zero :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (-(t ^ 2))) 0 = -2 := by
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (-(t ^ 2))) =
      fun t : ℝ ↦ -2 * t * Real.exp (-(t ^ 2)) := by
    ext t
    have hpow : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * t) t :=
      ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring)
    exact ((hpow.exp).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2))) 0 0 := by
    have hpow : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).neg).congr_deriv (by ring)
    simpa using hpow.exp
  exact ((h1.fun_mul h2).congr_deriv (by norm_num)).deriv

/-- **Erratum 3a (Section 4.3, line 1143 vs line 1482)**:
For `1 × 1` `D = 0`, `A = 1`, `f(x) = x^2`, `(1/2) d²/dt² tr((D + t A)²)|_{t=0} = 1 ≠ 2`. -/
theorem erratum3_poly_spectral_action_half :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    (1 / 2 : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace ((D + t • A) ^ 2)) 0 = 1 ∧
      (∑ i : Fin 1, ∑ j : Fin 1,
        A i j * A j i * (if i = j then iteratedDeriv 2 f (D i i) else 0)) = 2 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace ((D + t • A) ^ 2)) 0 ≠
        ∑ i : Fin 1, ∑ j : Fin 1,
          A i j * A j i * (if i = j then iteratedDeriv 2 f (D i i) else 0) := by
  intro D A f
  have htr : (fun t : ℝ ↦ Matrix.trace ((D + t • A) ^ 2)) = fun t : ℝ ↦ t ^ 2 := by
    ext t; simp [D, A, Matrix.trace, sq]
  rw [htr, iteratedDeriv_two_sq_zero, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [↓reduceIte, show D 0 0 = 0 from rfl, show A 0 0 = 1 from rfl,
    show iteratedDeriv 2 f 0 = 2 from iteratedDeriv_two_sq_zero]
  norm_num

/-- **Erratum 3b (Section 7 Lemma 7.3, line 1459)**:
For `n = 2`, `D = 0`, `R = 1` (`1 × 1`), `f(x) = x^2`, `d²/dt² tr(f(D + t R))|_{t=0} = 2 ≠ 4`. -/
theorem erratum3_poly_lem_sa_factorial :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace ((D + t • R) ^ 2)) 0 = 2 ∧
      ((Nat.factorial 2 : ℝ) * ∑ i : Fin 1, ∑ j : Fin 1,
        R i j * R j i * iteratedDeriv 2 f (D i i)) = 4 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace ((D + t • R) ^ 2)) 0 ≠
        (Nat.factorial 2 : ℝ) * ∑ i : Fin 1, ∑ j : Fin 1,
          R i j * R j i * iteratedDeriv 2 f (D i i) := by
  intro D R f
  have htr : (fun t : ℝ ↦ Matrix.trace ((D + t • R) ^ 2)) = fun t : ℝ ↦ t ^ 2 := by
    ext t; simp [D, R, Matrix.trace, sq]
  rw [htr, iteratedDeriv_two_sq_zero, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [show D 0 0 = 0 from rfl, show R 0 0 = 1 from rfl,
    show iteratedDeriv 2 f 0 = 2 from iteratedDeriv_two_sq_zero, Nat.factorial]
  norm_num

/-- **Erratum 3c (even Schwartz witness `g(x) = exp(-x²)` for line 1143)**:
`(1/2) d²/dt² tr(g(D + t A))|_{t=0} = -1 ≠ -2 = A_{00}² g''(0)`. -/
theorem erratum3_gaussian_spectral_action_half :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2))
    (∀ x, g (-x) = g x) ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ g (D 0 0 + t * A 0 0)) 0 = -1 ∧
      (A 0 0 * A 0 0 * iteratedDeriv 2 g (D 0 0)) = -2 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ g (D 0 0 + t * A 0 0)) 0 ≠
        A 0 0 * A 0 0 * iteratedDeriv 2 g (D 0 0) := by
  intro D A g
  have htr : (fun t : ℝ ↦ g (D 0 0 + t * A 0 0)) = fun t : ℝ ↦ Real.exp (-(t ^ 2)) := by
    ext t; simp [D, A, g]
  rw [htr, show D 0 0 = 0 from rfl, show A 0 0 = 1 from rfl,
    show iteratedDeriv 2 g 0 = -2 from iteratedDeriv_two_gaussian_zero]
  refine ⟨fun x ↦ by simp [g], by dsimp [g]; fun_prop, by norm_num, by norm_num, by norm_num⟩

/-- **Erratum 3d (even Schwartz witness `g(x) = exp(-x²)` for Lemma 7.3 line 1459)**:
`d²/dt² tr(g(D + t R))|_{t=0} = -2 ≠ -4 = 2! * R_{00}² g'[0, 0]`. -/
theorem erratum3_gaussian_lem_sa_factorial :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2))
    iteratedDeriv 2 (fun t : ℝ ↦ g (D 0 0 + t * R 0 0)) 0 = -2 ∧
      ((Nat.factorial 2 : ℝ) * (R 0 0 * R 0 0 * iteratedDeriv 2 g (D 0 0))) = -4 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ g (D 0 0 + t * R 0 0)) 0 ≠
        (Nat.factorial 2 : ℝ) * (R 0 0 * R 0 0 * iteratedDeriv 2 g (D 0 0)) := by
  intro D R g
  have htr : (fun t : ℝ ↦ g (D 0 0 + t * R 0 0)) = fun t : ℝ ↦ Real.exp (-(t ^ 2)) := by
    ext t; simp [D, R, g]
  rw [htr, show D 0 0 = 0 from rfl, show R 0 0 = 1 from rfl,
    show iteratedDeriv 2 g 0 = -2 from iteratedDeriv_two_gaussian_zero, Nat.factorial]
  norm_num

end Erratum3

/-! ### Erratum 5: Appendix B.1 Proposition B.1 (lines 1738–1747) -/

section Erratum5

/-- Circle Dirac spectrum `{-1, 0, 1}` indexed by `Fin 3`. -/
@[expose]
def errDirac3 : Fin 3 → ℝ := ![-1, 0, 1]

theorem errDirac3_def : errDirac3 = ![-1, 0, 1] := rfl

@[simp, grind =]
theorem errDirac3_apply (i : Fin 3) : errDirac3 i = ![-1, 0, 1] i := rfl

theorem errDirac3_injective : Function.Injective errDirac3 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [errDirac3] <;> norm_num at h

/-- Parity grading `γ(e_j) = e_{-j}` on `Fin 3` (`0 ↔ 2`, `1 ↔ 1`). -/
@[expose]
def errGrading3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val + j.val = 2 then 1 else 0

theorem errGrading3_def :
    errGrading3 = Matrix.of fun i j : Fin 3 ↦ if i.val + j.val = 2 then 1 else 0 := rfl

@[simp, grind =]
theorem errGrading3_apply (i j : Fin 3) :
    errGrading3 i j = if i.val + j.val = 2 then 1 else 0 := rfl

/-- Lagrange kernel polynomial `∑_k ξ_k ∏_{j ≠ k} (λ_j - s)` on `Fin 3`. -/
@[expose]
def errLagrangePoly3 (lam ξ : Fin 3 → ℝ) (s : ℂ) : ℂ :=
  ∑ k : Fin 3, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, ((lam j : ℂ) - s)

theorem errLagrangePoly3_def (lam ξ : Fin 3 → ℝ) (s : ℂ) :
    errLagrangePoly3 lam ξ s =
      ∑ k : Fin 3, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, ((lam j : ℂ) - s) := rfl

@[simp, grind =]
theorem errLagrangePoly3_apply (lam ξ : Fin 3 → ℝ) (s : ℂ) :
    errLagrangePoly3 lam ξ s =
      ∑ k : Fin 3, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, ((lam j : ℂ) - s) := rfl

/-- Spectral action matrix `q_{ii} = a_i`, `q_{ij} = (b_i - b_j) / (λ_i - λ_j)` on `Fin 3`. -/
@[expose]
def errSpecActionMat3 (lam a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then a i else (b i - b j) / (lam i - lam j)

theorem errSpecActionMat3_def (lam a b : Fin 3 → ℝ) :
    errSpecActionMat3 lam a b =
      Matrix.of fun i j ↦ if i = j then a i else (b i - b j) / (lam i - lam j) := rfl

@[simp, grind =]
theorem errSpecActionMat3_apply (lam a b : Fin 3 → ℝ) (i j : Fin 3) :
    errSpecActionMat3 lam a b i j = if i = j then a i else (b i - b j) / (lam i - lam j) := rfl

/-- Fourier transform of a trigonometric vector `v : Fin 3 → ℝ` on `[0, 1]`. -/
@[expose]
def errFourier01 (v : Fin 3 → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    (∑ k : Fin 3, (v k : ℂ) * Complex.exp (2 * π * Complex.I * errDirac3 k * t)) *
      Complex.exp (-Complex.I * z * t)

theorem errFourier01_def (v : Fin 3 → ℝ) (z : ℂ) :
    errFourier01 v z = ∫ t in (0 : ℝ)..1,
      (∑ k : Fin 3, (v k : ℂ) * Complex.exp (2 * π * Complex.I * errDirac3 k * t)) *
        Complex.exp (-Complex.I * z * t) := rfl

@[simp, grind =]
theorem errFourier01_apply (v : Fin 3 → ℝ) (z : ℂ) :
    errFourier01 v z = ∫ t in (0 : ℝ)..1,
      (∑ k : Fin 3, (v k : ℂ) * Complex.exp (2 * π * Complex.I * errDirac3 k * t)) *
        Complex.exp (-Complex.I * z * t) := rfl

/-- The distribution `D = (1/2) δ_0` supported on `[0, 1]`. -/
@[expose]
def errDist5 : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  (1 / 2 : ℝ) • (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))

theorem errDist5_def :
    errDist5 = (1 / 2 : ℝ) • (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) := rfl

@[simp, grind =]
theorem errDist5_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : errDist5 φ = (1 / 2 : ℝ) * φ 0 := rfl

/-- The `3 × 3` identity matrix `I_3`, arising from `D = (1/2) δ_0` with `a = 0` (`b = 0`). -/
@[expose]
def errQ5 : Matrix (Fin 3) (Fin 3) ℝ := 1

theorem errQ5_def : errQ5 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

@[simp, grind =]
theorem errQ5_apply (i j : Fin 3) : errQ5 i j = if i = j then 1 else 0 := Matrix.one_apply

/-- Pairing `errDist5 = (1/2) δ_0` with the `[0, 1]` quadratic-form kernel gives `errQ5 = I_3`. -/
theorem errDist5_quad_entry (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (hχ : χ 0 = 1) (m n : Fin 3) :
    errDist5 ⟨fun y ↦ χ y * (if m = n then 2 * (1 - y) * Real.cos (2 * π * errDirac3 m * y)
      else (Real.sin (2 * π * errDirac3 m * y) - Real.sin (2 * π * errDirac3 n * y)) /
        (π * (errDirac3 n - errDirac3 m))),
      χ.contDiff.mul (by split_ifs <;> fun_prop),
      χ.hasCompactSupport.mul_right, Set.subset_univ _⟩ = errQ5 m n := by
  simp only [errDist5_apply, TestFunction.coe_mk, hχ, one_mul, errQ5_apply]
  split_ifs <;> simp

theorem errQ5_eq_specActionMat3 : errQ5 = errSpecActionMat3 errDirac3 ![1, 1, 1] 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errQ5_def]

theorem errQ5_posSemidef_and_rayleigh :
    errQ5.PosSemidef ∧ ∀ w : Fin 3 → ℝ, dotProduct w (errQ5 *ᵥ w) = dotProduct w w :=
  ⟨Matrix.PosSemidef.one, fun w ↦ by simp [errQ5_def]⟩

/-- The even eigenvector `v = ![1, -1, 1]` for the extremal eigenvalue `1` of `errQ5 = I_3`. -/
@[expose]
def errVec5 : Fin 3 → ℝ := ![1, -1, 1]

theorem errVec5_def : errVec5 = ![1, -1, 1] := rfl

@[simp, grind =]
theorem errVec5_apply (i : Fin 3) : errVec5 i = ![1, -1, 1] i := rfl

/-- Shifted Fourier transform on `[-1/2, 1/2]` from Eq. (20). -/
@[expose]
def errFourierShifted (v : Fin 3 → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    (∑ k : Fin 3, (v k : ℂ) * Complex.exp (2 * π * Complex.I * errDirac3 k * (t + 1 / 2))) *
      Complex.exp (-Complex.I * z * t)

theorem errFourierShifted_def (v : Fin 3 → ℝ) (z : ℂ) :
    errFourierShifted v z = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (∑ k : Fin 3, (v k : ℂ) * Complex.exp (2 * π * Complex.I * errDirac3 k * (t + 1 / 2))) *
        Complex.exp (-Complex.I * z * t) := rfl

@[simp, grind =]
theorem errFourierShifted_apply (v : Fin 3 → ℝ) (z : ℂ) :
    errFourierShifted v z = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (∑ k : Fin 3, (v k : ℂ) * Complex.exp (2 * π * Complex.I * errDirac3 k * (t + 1 / 2))) *
        Complex.exp (-Complex.I * z * t) := rfl

/-- **Erratum 5 (Appendix B.1 Proposition B.1, lines 1738–1747)**:
For `D = (1/2) δ_0`, `Q = I_3` has `b = 0` (`a_paper = 0`) and extremal eigenvalue `1` (both min
and max). Its even eigenvector `v = ![1, -1, 1] ≠ 0` has non-real zero `s = i` of `P_v` and
non-real zero `z = 2π i` of both `errFourier01 v` and `errFourierShifted v`. -/
theorem erratum5_simplest_scalar_counterexample :
    Distribution.dsupport errDist5 ⊆ Set.Icc 0 1 ∧
      errVec5 ≠ 0 ∧ errQ5 *ᵥ errVec5 = (1 : ℝ) • errVec5 ∧ errGrading3 *ᵥ errVec5 = errVec5 ∧
      errLagrangePoly3 errDirac3 errVec5 Complex.I = 0 ∧
      errFourier01 errVec5 (2 * π * Complex.I) = 0 ∧
      errFourierShifted errVec5 (2 * π * Complex.I) = 0 ∧
      Complex.I.im ≠ 0 ∧ (2 * π * Complex.I).im ≠ 0 := by
  have hvan : Distribution.IsVanishingOn errDist5 ({0}ᶜ) := fun u hu ↦ by
    simp [errDist5_def, Distribution.isVanishingOn_delta 0 u hu]
  have hsupp : Distribution.dsupport errDist5 ⊆ Set.Icc 0 1 := fun x hx ↦ by
    rw [Distribution.mem_dsupport_iff] at hx
    have hx0 : x = 0 := hx {0} hvan (T1Space.t1 0)
    subst hx0; exact ⟨le_rfl, zero_le_one⟩
  have hne : errVec5 ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have heig : errQ5 *ᵥ errVec5 = (1 : ℝ) • errVec5 := by simp [errQ5_def]
  have hev : errGrading3 *ᵥ errVec5 = errVec5 := by
    ext i; fin_cases i <;> simp [errGrading3_def, errVec5_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hpoly : errLagrangePoly3 errDirac3 errVec5 Complex.I = 0 := by
    have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [errLagrangePoly3_def, Fin.sum_univ_three, e0, e1, e2]
    simp [errDirac3_def, errVec5_def]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hfour01 : errFourier01 errVec5 (2 * π * Complex.I) = 0 := by
    rw [errFourier01_def]
    have hmid : -Complex.I * (2 * (π : ℂ) * Complex.I) = 2 * (π : ℂ) := by
      calc -Complex.I * (2 * (π : ℂ) * Complex.I) = -(Complex.I * Complex.I) * (2 * π) := by ring
        _ = 2 * π := by rw [Complex.I_mul_I]; ring
    have hrewrite : (fun t : ℝ ↦
        (∑ k : Fin 3, (errVec5 k : ℂ) * Complex.exp (2 * π * Complex.I * errDirac3 k * t)) *
          Complex.exp (-Complex.I * (2 * π * Complex.I) * t)) =
        fun t : ℝ ↦ Complex.exp (((2 * π : ℂ) - 2 * π * Complex.I) * t) -
          Complex.exp ((2 * π : ℂ) * t) +
          Complex.exp (((2 * π : ℂ) + 2 * π * Complex.I) * t) := by
      ext t
      simp only [Fin.sum_univ_three, errVec5_def, errDirac3_def, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one, one_mul, Complex.ofReal_neg,
        neg_mul, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
      rw [add_mul, add_mul, neg_mul, one_mul, show -(Complex.I * (2 * (π : ℂ) * Complex.I) * t) =
        (2 * (π : ℂ)) * t from by calc -(Complex.I * (2 * (π : ℂ) * Complex.I) * t)
          = (-Complex.I * (2 * (π : ℂ) * Complex.I)) * t := by ring
        _ = (2 * (π : ℂ)) * t := by rw [hmid]]
      rw [← sub_eq_add_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; congr 1; ring
      · congr 1; ring
    have hc1 : ((2 * π : ℂ) - 2 * π * Complex.I) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre
    have hc2 : (2 * π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hc3 : ((2 * π : ℂ) + 2 * π * Complex.I) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (((2 * π : ℂ) - 2 * π * Complex.I) * t)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((2 * π : ℂ) * t)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi3 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (((2 * π : ℂ) + 2 * π * Complex.I) * t)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [hrewrite, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, integral_exp_mul_complex hc1,
      integral_exp_mul_complex hc2, integral_exp_mul_complex hc3]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
    have he1 : Complex.exp ((2 * π : ℂ) - 2 * π * Complex.I) = Complex.exp (2 * π : ℂ) := by
      rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have he3 : Complex.exp ((2 * π : ℂ) + 2 * π * Complex.I) = Complex.exp (2 * π : ℂ) := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h1mI : (1 - Complex.I) ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; norm_num at him
    have h1pI : (1 + Complex.I) ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; norm_num at him
    rw [he1, he3, show (2 * (π : ℂ) - 2 * π * Complex.I) = 2 * π * (1 - Complex.I) by ring,
      show (2 * (π : ℂ) + 2 * π * Complex.I) = 2 * π * (1 + Complex.I) by ring]
    field_simp [hc2, h1mI, h1pI]; ring_nf; rw [Complex.I_sq]; ring
  have hshifted : errFourierShifted errVec5 (2 * π * Complex.I) = 0 := by
    rw [errFourierShifted_def]
    let phase : ℂ := Complex.exp (Complex.I * (2 * π * Complex.I) * (1 / 2 : ℂ))
    have hcongr : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (∑ k : Fin 3, (errVec5 k : ℂ) *
          Complex.exp (2 * π * Complex.I * errDirac3 k * ((t + 1 / 2 : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (2 * π * Complex.I) * t)) =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          phase * ((∑ k : Fin 3, (errVec5 k : ℂ) *
            Complex.exp (2 * π * Complex.I * errDirac3 k * ((t + 1 / 2 : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * (2 * π * Complex.I) * ((t + 1 / 2 : ℝ) : ℂ))) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hphase : Complex.exp (-Complex.I * (2 * π * Complex.I) * t) =
          phase * Complex.exp (-Complex.I * (2 * π * Complex.I) * ((t + 1 / 2 : ℝ) : ℂ)) := by
        dsimp only [phase]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hphase]; ring
    have hshift :
        (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (∑ k : Fin 3, (errVec5 k : ℂ) *
            Complex.exp (2 * π * Complex.I * errDirac3 k * (t + 1 / 2))) *
            Complex.exp (-Complex.I * (2 * π * Complex.I) * t)) =
        phase * errFourier01 errVec5 (2 * π * Complex.I) := by
      rw [show (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (∑ k : Fin 3, (errVec5 k : ℂ) *
            Complex.exp (2 * π * Complex.I * errDirac3 k * (t + 1 / 2))) *
            Complex.exp (-Complex.I * (2 * π * Complex.I) * t)) =
          (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (∑ k : Fin 3, (errVec5 k : ℂ) *
              Complex.exp (2 * π * Complex.I * errDirac3 k * ((t + 1 / 2 : ℝ) : ℂ))) *
              Complex.exp (-Complex.I * (2 * π * Complex.I) * t)) from by simp]
      rw [hcongr, intervalIntegral.integral_comp_add_right (fun x : ℝ ↦
        phase * ((∑ k : Fin 3, (errVec5 k : ℂ) *
          Complex.exp (2 * π * Complex.I * errDirac3 k * x)) *
          Complex.exp (-Complex.I * (2 * π * Complex.I) * x))) (1 / 2 : ℝ)]
      norm_num [errFourier01_def, intervalIntegral.integral_const_mul]
    rw [hshift, hfour01, mul_zero]
  exact ⟨hsupp, hne, heig, hev, hpoly, hfour01, hshifted, by simp, by simp [Real.pi_ne_zero]⟩

end Erratum5

/-! ### Erratum 6: Appendix B.2 Proposition B.3 `a > 0` vs `a - c > 0` (lines 1836–1842) -/

section Erratum6

/-- The symmetric `3 × 3` matrix `μ(a, b, c)` of Appendix B.2. -/
@[expose]
def errMu3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 1 then b else a) else c

theorem errMu3_def (a b c : ℝ) :
    errMu3 a b c = Matrix.of fun i j ↦ if i = j then (if i = 1 then b else a) else c := rfl

@[simp, grind =]
theorem errMu3_apply (a b c : ℝ) (i j : Fin 3) :
    errMu3 a b c i j = if i = j then (if i = 1 then b else a) else c := rfl

/-- Membership in the positive cone `C_+` of PSD matrices of the form `errMu3 a b c`. -/
@[expose]
def IsInErrConeC3Plus (T : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∃ a b c : ℝ, T = errMu3 a b c) ∧ T.PosSemidef

theorem isInErrConeC3Plus_def (T : Matrix (Fin 3) (Fin 3) ℝ) :
    IsInErrConeC3Plus T ↔ (∃ a b c : ℝ, T = errMu3 a b c) ∧ T.PosSemidef := Iff.rfl

/-- Extreme ray of the convex cone `C_+`. -/
@[expose]
def IsExtremeRayOfErrC3Plus (T : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsInErrConeC3Plus T ∧ T ≠ 0 ∧
    ∀ T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ,
      IsInErrConeC3Plus T₁ → IsInErrConeC3Plus T₂ → T = T₁ + T₂ →
      (∃ r : ℝ, 0 ≤ r ∧ T₁ = r • T) ∧ (∃ s : ℝ, 0 ≤ s ∧ T₂ = s • T)

theorem isExtremeRayOfErrC3Plus_def (T : Matrix (Fin 3) (Fin 3) ℝ) :
    IsExtremeRayOfErrC3Plus T ↔
      IsInErrConeC3Plus T ∧ T ≠ 0 ∧
        ∀ T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ,
          IsInErrConeC3Plus T₁ → IsInErrConeC3Plus T₂ → T = T₁ + T₂ →
          (∃ r : ℝ, 0 ≤ r ∧ T₁ = r • T) ∧ (∃ s : ℝ, 0 ≤ s ∧ T₂ = s • T) := Iff.rfl

/-- Restriction of `μ(a, b, c)` to the even subspace `E = span{(0,1,0), (1/√2, 0, 1/√2)}`. -/
@[expose]
def errMu3RestrictE (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => b | 0, 1 => Real.sqrt 2 * c | 1, 0 => Real.sqrt 2 * c | 1, 1 => a + c

theorem errMu3RestrictE_def (a b c : ℝ) :
    errMu3RestrictE a b c = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => b | 0, 1 => Real.sqrt 2 * c | 1, 0 => Real.sqrt 2 * c | 1, 1 => a + c := rfl

@[simp, grind =]
theorem errMu3RestrictE_apply (a b c : ℝ) (i j : Fin 2) :
    errMu3RestrictE a b c i j = (match i, j with
      | 0, 0 => b | 0, 1 => Real.sqrt 2 * c | 1, 0 => Real.sqrt 2 * c | 1, 1 => a + c) := rfl

private theorem errMu3_isHermitian (a b c : ℝ) : (errMu3 a b c).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errMu3_def]

/-- `errMu3 1 2 1` is PSD and belongs to `C_+`. -/
theorem erratum6_mu3_posSemidef : IsInErrConeC3Plus (errMu3 1 2 1) := by
  refine ⟨⟨1, 2, 1, rfl⟩, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (errMu3_isHermitian _ _ _)
    fun x ↦ ?_⟩
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 1)]

/-- `errMu3 1 2 1` is not on an extreme ray of `C_+`:
`errMu3 1 2 1 = errMu3 1 1 1 + errMu3 0 1 0`. -/
theorem erratum6_mu3_not_extreme_ray : ¬ IsExtremeRayOfErrC3Plus (errMu3 1 2 1) := by
  intro ⟨_, _, hext⟩
  have h1 : IsInErrConeC3Plus (errMu3 1 1 1) := by
    refine ⟨⟨1, 1, 1, rfl⟩, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (errMu3_isHermitian _ _ _)
      fun x ↦ ?_⟩
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
  have h2 : IsInErrConeC3Plus (errMu3 0 1 0) := by
    refine ⟨⟨0, 1, 0, rfl⟩, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (errMu3_isHermitian _ _ _)
      fun x ↦ ?_⟩
    simp [Matrix.mulVec, dotProduct]
    nlinarith [sq_nonneg (x 1)]
  have hsum : errMu3 1 2 1 = errMu3 1 1 1 + errMu3 0 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [errMu3_def]
  obtain ⟨⟨r, _, hr⟩, _⟩ := hext _ _ h1 h2 hsum
  have hr0 := congrFun (congrFun hr 0) 0
  have hr1 := congrFun (congrFun hr 1) 1
  norm_num [errMu3_def] at hr0 hr1; linarith

/-- The restriction `errMu3RestrictE 1 2 1` to `E` is strictly positive definite (`ker = 0`). -/
theorem erratum6_mu3RestrictE_posDef :
    (errMu3RestrictE 1 2 1).PosDef ∧ LinearMap.ker (errMu3RestrictE 1 2 1).mulVecLin = ⊥ := by
  have hpd : (errMu3RestrictE 1 2 1).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [errMu3RestrictE_def]
    · intro y hy
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, errMu3RestrictE_apply,
        mul_one]
      have hsq : y 0 * (2 * y 0 + Real.sqrt 2 * y 1) +
          y 1 * (Real.sqrt 2 * y 0 + (1 + 1) * y 1) = (Real.sqrt 2 * y 0 + y 1) ^ 2 + y 1 ^ 2 := by
        ring_nf; rw [Real.sq_sqrt (by norm_num)]
      rw [hsq]
      by_contra hle; push Not at hle
      have h1 : Real.sqrt 2 * y 0 + y 1 = 0 := by
        nlinarith [sq_nonneg (Real.sqrt 2 * y 0 + y 1), sq_nonneg (y 1)]
      have h2 : y 1 = 0 := by
        nlinarith [sq_nonneg (Real.sqrt 2 * y 0 + y 1), sq_nonneg (y 1)]
      have h0 : y 0 = 0 := by
        rw [h2, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
      exact hy (by ext i; fin_cases i <;> assumption)
  refine ⟨hpd, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro y hy
  by_contra hy0
  have hpos := hpd.dotProduct_mulVec_pos hy0
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
  simp [hy] at hpos

/-- **Erratum 6 (Appendix B.2 Proposition B.3, lines 1836–1842)**:
`T = errMu3 1 2 1` lies in `C_+` with `a = 1 > 0` and nontrivial kernel (`![1, 0, -1] ∈ ker T`),
yet `T` is NOT on an extreme ray of `C_+`, and its restriction to `E` is strictly positive definite
with trivial kernel (`≠ ker T`). (The condition should be `a - c > 0` / `a - c = 0`.) -/
theorem erratum6_mu3_counterexample :
    IsInErrConeC3Plus (errMu3 1 2 1) ∧ (0 : ℝ) < 1 ∧
      (![1, 0, -1] : Fin 3 → ℝ) ≠ 0 ∧ errMu3 1 2 1 *ᵥ ![1, 0, -1] = 0 ∧
      ¬ IsExtremeRayOfErrC3Plus (errMu3 1 2 1) ∧ (errMu3RestrictE 1 2 1).PosDef ∧
      LinearMap.ker (errMu3RestrictE 1 2 1).mulVecLin = ⊥ ∧
      (let eE : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]]
       Matrix.of (fun i j ↦ dotProduct (eE i) (errMu3 1 2 1 *ᵥ eE j)) = errMu3RestrictE 1 2 1) := by
  have hker : errMu3 1 2 1 *ᵥ ![1, 0, -1] = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hvne : (![1, 0, -1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hgram :
      (let eE : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]]
       Matrix.of (fun i j ↦ dotProduct (eE i) (errMu3 1 2 1 *ᵥ eE j)) = errMu3RestrictE 1 2 1) := by
    dsimp only; ext i j
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; ring
    · field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; ring
    · field_simp [hs2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]
  exact ⟨erratum6_mu3_posSemidef, one_pos, hvne, hker, erratum6_mu3_not_extreme_ray,
    erratum6_mu3RestrictE_posDef.1, erratum6_mu3RestrictE_posDef.2, hgram⟩

end Erratum6

/-! ### Erratum 7: App B.3 Eqs. (31)–(32) & `Q(s)` (1918–2009) -/

section Erratum7

/-- Even `N = 2` polynomial `P(s)` from line 1912 associated to `u e_1 + v e_2 + w e_3`. -/
@[expose]
def polyP5 (u v w : ℝ) (s : ℂ) : ℂ :=
  s ^ 4 * u + Real.sqrt 2 * s ^ 4 * v + Real.sqrt 2 * s ^ 4 * w -
    20 * π ^ 2 * s ^ 2 * u - 16 * Real.sqrt 2 * π ^ 2 * s ^ 2 * v -
    4 * Real.sqrt 2 * π ^ 2 * s ^ 2 * w + 64 * π ^ 4 * u

theorem polyP5_def (u v w : ℝ) (s : ℂ) :
    polyP5 u v w s = s ^ 4 * u + Real.sqrt 2 * s ^ 4 * v + Real.sqrt 2 * s ^ 4 * w -
      20 * π ^ 2 * s ^ 2 * u - 16 * Real.sqrt 2 * π ^ 2 * s ^ 2 * v -
      4 * Real.sqrt 2 * π ^ 2 * s ^ 2 * w + 64 * π ^ 4 * u := rfl

@[simp, grind =]
theorem polyP5_apply (u v w : ℝ) (s : ℂ) :
    polyP5 u v w s = s ^ 4 * u + Real.sqrt 2 * s ^ 4 * v + Real.sqrt 2 * s ^ 4 * w -
      20 * π ^ 2 * s ^ 2 * u - 16 * Real.sqrt 2 * π ^ 2 * s ^ 2 * v -
      4 * Real.sqrt 2 * π ^ 2 * s ^ 2 * w + 64 * π ^ 4 * u := rfl

/-- Coordinates of `u e_1 + v e_2 + w e_3` on `{-2, -1, 0, 1, 2}`. -/
@[expose]
def evenXi5 (u v w : ℝ) : Fin 5 → ℝ :=
  ![w / Real.sqrt 2, v / Real.sqrt 2, u, v / Real.sqrt 2, w / Real.sqrt 2]

theorem evenXi5_def (u v w : ℝ) :
    evenXi5 u v w = ![w / Real.sqrt 2, v / Real.sqrt 2, u, v / Real.sqrt 2, w / Real.sqrt 2] :=
  rfl

@[simp, grind =]
theorem evenXi5_apply (u v w : ℝ) (i : Fin 5) :
    evenXi5 u v w i =
      ![w / Real.sqrt 2, v / Real.sqrt 2, u, v / Real.sqrt 2, w / Real.sqrt 2] i := rfl

/-- Exact Lagrange kernel polynomial `∑_k ξ_k ∏_{j ≠ k} (s - 2π j)` for `j, k ∈ {-2..2}`. -/
@[expose]
def lagrange5 (ξ : Fin 5 → ℝ) (s : ℂ) : ℂ :=
  ∑ k : Fin 5, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * π * ((j : ℤ) - 2))

theorem lagrange5_def (ξ : Fin 5 → ℝ) (s : ℂ) :
    lagrange5 ξ s =
      ∑ k : Fin 5, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * π * ((j : ℤ) - 2)) := rfl

@[simp, grind =]
theorem lagrange5_apply (ξ : Fin 5 → ℝ) (s : ℂ) :
    lagrange5 ξ s =
      ∑ k : Fin 5, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * π * ((j : ℤ) - 2)) := rfl

private theorem lagrange5_expand (ξ : Fin 5 → ℝ) (s : ℂ) :
    lagrange5 ξ s =
      (ξ 0 : ℂ) * ((s + 2 * π) * s * (s - 2 * π) * (s - 4 * π)) +
      (ξ 1 : ℂ) * ((s + 4 * π) * s * (s - 2 * π) * (s - 4 * π)) +
      (ξ 2 : ℂ) * ((s + 4 * π) * (s + 2 * π) * (s - 2 * π) * (s - 4 * π)) +
      (ξ 3 : ℂ) * ((s + 4 * π) * (s + 2 * π) * s * (s - 4 * π)) +
      (ξ 4 : ℂ) * ((s + 4 * π) * (s + 2 * π) * s * (s - 2 * π)) := by
  have e0 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have e1 : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  have e2 : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
  have e3 : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
  have e4 : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
  rw [lagrange5_def, Fin.sum_univ_five, e0, e1, e2, e3, e4]
  simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one, Nat.mod_succ, Nat.cast_ofNat]
  ring

/-- `polyP5 u v w s` coincides with `lagrange5 (evenXi5 u v w) s`. -/
theorem polyP5_eq_lagrange5 (u v w : ℝ) (s : ℂ) :
    polyP5 u v w s = lagrange5 (evenXi5 u v w) s := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [lagrange5_expand, polyP5_def]
  simp only [evenXi5_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_div]
  field_simp [hne]; ring_nf; simp [h2]; ring

/-- The inequality pair Eq. (31) (line 1921). -/
@[expose]
def CondRealRooPol (u v w : ℝ) : Prop :=
  (5 * u + Real.sqrt 2 * (4 * v + w)) / u > 0 ∧
    (u + Real.sqrt 2 * v + Real.sqrt 2 * w) / u > 0

theorem condRealRooPol_def (u v w : ℝ) :
    CondRealRooPol u v w ↔
      (5 * u + Real.sqrt 2 * (4 * v + w)) / u > 0 ∧
        (u + Real.sqrt 2 * v + Real.sqrt 2 * w) / u > 0 := Iff.rfl

/-- The reduced `w = 1` case disjunction Eq. (32) (line 1926). -/
@[expose]
def CondRealRooPol1 (u v : ℝ) : Prop :=
  (u < 0 ∧ v < (-u - Real.sqrt 2) / Real.sqrt 2) ∨
    (0 < u ∧ u < 3 * Real.sqrt 2 ∧ v > (-5 * u - Real.sqrt 2) / (4 * Real.sqrt 2)) ∨
    (u ≥ 3 * Real.sqrt 2 ∧ v > (-u - Real.sqrt 2) / Real.sqrt 2)

theorem condRealRooPol1_def (u v : ℝ) :
    CondRealRooPol1 u v ↔
      (u < 0 ∧ v < (-u - Real.sqrt 2) / Real.sqrt 2) ∨
        (0 < u ∧ u < 3 * Real.sqrt 2 ∧ v > (-5 * u - Real.sqrt 2) / (4 * Real.sqrt 2)) ∨
        (u ≥ 3 * Real.sqrt 2 ∧ v > (-u - Real.sqrt 2) / Real.sqrt 2) := Iff.rfl

private theorem sqrt2_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem one_lt_sqrt2 : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem erratum7a_satisfies_realroopol : CondRealRooPol 1 (-7 / 10) 1 := by
  have hs := sqrt2_lt_three_halves
  constructor <;> norm_num <;> linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

theorem erratum7a_satisfies_realroopol1 : CondRealRooPol1 1 (-7 / 10) := by
  right; left
  refine ⟨one_pos, by linarith [one_lt_sqrt2], ?_⟩
  rw [gt_iff_lt, div_lt_iff₀ (by positivity)]
  linarith [sqrt2_lt_three_halves]

theorem erratum7a_negative_discriminant :
    let A : ℝ := 1 + 3 * Real.sqrt 2 / 10
    let B : ℝ := -(4 * π ^ 2 * (5 - 9 * Real.sqrt 2 / 5))
    let C : ℝ := 64 * π ^ 4
    B ^ 2 - 4 * A * C < 0 := by
  intro A B C
  have hfac : B ^ 2 - 4 * A * C = 16 * π ^ 4 * ((387 - 570 * Real.sqrt 2) / 25) := by
    dsimp [A, B, C]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hfac]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith [one_lt_sqrt2])

/-- **Erratum 7a (Appendix B.3 Eqs. (31)–(32), lines 1918–1927)**:
At `(u, v, w) = (1, -7/10, 1)`, both Eq. (31) and Eq. (32) hold, yet
`polyP5 1 (-7/10) 1` admits an explicit complex root `s₀` with `s₀.im ≠ 0`. -/
theorem erratum7a_complex_root :
    CondRealRooPol 1 (-7 / 10) 1 ∧ CondRealRooPol1 1 (-7 / 10) ∧
      ∃ s₀ : ℂ, polyP5 1 (-7 / 10) 1 s₀ = 0 ∧ s₀.im ≠ 0 := by
  let A : ℝ := 1 + 3 * Real.sqrt 2 / 10
  let B : ℝ := -(4 * π ^ 2 * (5 - 9 * Real.sqrt 2 / 5))
  let C : ℝ := 64 * π ^ 4
  have hA : 0 < A := by positivity
  have hΔ : B ^ 2 - 4 * A * C < 0 := erratum7a_negative_discriminant
  let D : ℝ := -(B ^ 2 - 4 * A * C)
  have hD : 0 < D := neg_pos.mpr hΔ
  let x₀ : ℂ := ⟨-B / (2 * A), Real.sqrt D / (2 * A)⟩
  have hx₀_im : 0 < x₀.im := div_pos (Real.sqrt_pos.mpr hD) (by positivity)
  have hx₀_root : (A : ℂ) * x₀ ^ 2 + (B : ℂ) * x₀ + (C : ℂ) = 0 := by
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
    apply Complex.ext
    · simp only [x₀, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        sq, zero_mul, sub_zero, Complex.zero_re]
      field_simp [hA.ne']; nlinarith [hsqD, show D = -(B ^ 2 - 4 * A * C) from rfl]
    · simp only [x₀, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        sq, zero_mul, add_zero, Complex.zero_im]
      field_simp [hA.ne']; ring
  let r : ℝ := ‖x₀‖
  have hr_ge : |x₀.re| ≤ r := Complex.abs_re_le_norm x₀
  have hrp : 0 ≤ (r + x₀.re) / 2 := by linarith [neg_le_abs x₀.re, le_abs_self x₀.re, hr_ge]
  have hrm : 0 ≤ (r - x₀.re) / 2 := by linarith [neg_le_abs x₀.re, le_abs_self x₀.re, hr_ge]
  let s₀ : ℂ := ⟨Real.sqrt ((r + x₀.re) / 2), Real.sqrt ((r - x₀.re) / 2)⟩
  have hs₀_sq : s₀ ^ 2 = x₀ := by
    have hns : r ^ 2 = x₀.re ^ 2 + x₀.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hprod : ((r + x₀.re) / 2) * ((r - x₀.re) / 2) = (x₀.im / 2) ^ 2 := by nlinarith [hns]
    apply Complex.ext
    · simp only [s₀, sq, Complex.mul_re]
      rw [← sq, ← sq, Real.sq_sqrt hrp, Real.sq_sqrt hrm]; ring
    · simp only [s₀, sq, Complex.mul_im]
      rw [mul_comm (Real.sqrt ((r - x₀.re) / 2)), ← two_mul, ← Real.sqrt_mul hrp, hprod,
        Real.sqrt_sq (by linarith)]; ring
  have hs₀_im : s₀.im ≠ 0 := fun him ↦ by
    have h0 : (s₀ ^ 2).im = 0 := by simp [sq, Complex.mul_im, him]
    rw [hs₀_sq] at h0; linarith
  have hpoly : polyP5 1 (-7 / 10) 1 s₀ = 0 := by
    have hrew : polyP5 1 (-7 / 10) 1 s₀ = (A : ℂ) * (s₀ ^ 2) ^ 2 + (B : ℂ) * s₀ ^ 2 + (C : ℂ) := by
      simp only [polyP5_def, A, B, C]; push_cast; ring
    rw [hrew, hs₀_sq, hx₀_root]
  exact ⟨erratum7a_satisfies_realroopol, erratum7a_satisfies_realroopol1, s₀, hpoly, hs₀_im⟩

/-- Coordinates of the odd vector `u n_1 + v n_2` on `{-2, -1, 0, 1, 2}` (line 1885). -/
@[expose]
def oddEta5 (u v : ℝ) : Fin 5 → ℝ :=
  ![u / Real.sqrt 2, v / Real.sqrt 2, 0, -v / Real.sqrt 2, -u / Real.sqrt 2]

theorem oddEta5_def (u v : ℝ) :
    oddEta5 u v = ![u / Real.sqrt 2, v / Real.sqrt 2, 0, -v / Real.sqrt 2, -u / Real.sqrt 2] :=
  rfl

@[simp, grind =]
theorem oddEta5_apply (u v : ℝ) (i : Fin 5) :
    oddEta5 u v i =
      ![u / Real.sqrt 2, v / Real.sqrt 2, 0, -v / Real.sqrt 2, -u / Real.sqrt 2] i := rfl

/-- The paper's polynomial `Q(s)` from line 2008. -/
@[expose]
def qPaperOdd (u v : ℝ) (s : ℂ) : ℂ :=
  2 * Real.sqrt 2 * (-2 * π * s ^ 2 * u - π * s ^ 2 * v + 8 * π ^ 3 * u + 16 * π ^ 3 * v)

theorem qPaperOdd_def (u v : ℝ) (s : ℂ) :
    qPaperOdd u v s =
      2 * Real.sqrt 2 * (-2 * π * s ^ 2 * u - π * s ^ 2 * v + 8 * π ^ 3 * u + 16 * π ^ 3 * v) :=
  rfl

@[simp, grind =]
theorem qPaperOdd_apply (u v : ℝ) (s : ℂ) :
    qPaperOdd u v s =
      2 * Real.sqrt 2 * (-2 * π * s ^ 2 * u - π * s ^ 2 * v + 8 * π ^ 3 * u + 16 * π ^ 3 * v) :=
  rfl

/-- Exact relation `∑_k (u n_1 + v n_2)_k ∏_{j ≠ k} (s - 2π j) = s * Q_paper(s)`:
line 2008 dropped the factor `s`. -/
theorem lagrange5_oddEta5_eq_mul_qPaperOdd (u v : ℝ) (s : ℂ) :
    lagrange5 (oddEta5 u v) s = s * qPaperOdd u v s := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [lagrange5_expand, qPaperOdd_def]
  simp only [oddEta5_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div,
    Complex.ofReal_neg]
  field_simp [hne]; ring_nf; simp [h2]; ring

/-- **Erratum 7b (i) (line 2008)**:
At `u = 1, v = 0, s = 0`, `lagrange5 (oddEta5 1 0) 0 = 0 ≠ 16 √2 π³ = qPaperOdd 1 0 0`. -/
theorem erratum7b_qPaper_missing_zero_root :
    lagrange5 (oddEta5 1 0) 0 = 0 ∧ qPaperOdd 1 0 0 = 16 * Real.sqrt 2 * π ^ 3 ∧
      lagrange5 (oddEta5 1 0) 0 ≠ qPaperOdd 1 0 0 := by
  have h1 : lagrange5 (oddEta5 1 0) 0 = 0 := by rw [lagrange5_oddEta5_eq_mul_qPaperOdd, zero_mul]
  have h2 : qPaperOdd 1 0 0 = 16 * Real.sqrt 2 * π ^ 3 := by simp; ring
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact ⟨h1, h2, by rw [h1, h2]; exact (mul_ne_zero (mul_ne_zero (by norm_num) hsq)
    (pow_ne_zero 3 hpi)).symm⟩

/-- **Erratum 7b (ii) (line 2009 at `u = 1, v = -2`)**:
At `u = 1, v = -2`, `2 u + v = 0` (division by zero in `8π²(u + 2v)/(2u + v)`), while
`qPaperOdd 1 (-2)` collapses to `-48 √2 π³ ≠ 0` and `lagrange5 (oddEta5 1 (-2))` has unique root
`s = 0`. -/
theorem erratum7b_div_zero_at_neg_two :
    2 * (1 : ℝ) + (-2 : ℝ) = 0 ∧
      (∀ s : ℂ, qPaperOdd 1 (-2) s = -48 * Real.sqrt 2 * π ^ 3 ∧ qPaperOdd 1 (-2) s ≠ 0) ∧
      (∀ s : ℂ, lagrange5 (oddEta5 1 (-2)) s = 0 ↔ s = 0) := by
  have hq : ∀ s : ℂ, qPaperOdd 1 (-2) s = -48 * Real.sqrt 2 * π ^ 3 ∧ qPaperOdd 1 (-2) s ≠ 0 :=
    fun s ↦ by
      have heq : qPaperOdd 1 (-2) s = -48 * Real.sqrt 2 * π ^ 3 := by simp; ring
      have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      refine ⟨heq, ?_⟩
      rw [heq]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hsq) (pow_ne_zero 3 hpi)
  refine ⟨by norm_num, hq, fun s ↦ ?_⟩
  rw [lagrange5_oddEta5_eq_mul_qPaperOdd, mul_eq_zero, or_iff_left (hq s).2]

/-- **Erratum 7b (iii) (line 2009 at `u = 1, v = -1/2`)**:
At `u = 1, v = -1/2`, `2u + v = 3/2 ≠ 0`, `u + 2v = 0`, `qPaperOdd 1 (-1/2) s = -3√2 π s²`,
and `lagrange5 (oddEta5 1 (-1/2)) s = -3√2 π s³`, both having unique root `s = 0`. -/
theorem erratum7b_at_neg_half :
    2 * (1 : ℝ) + (-1 / 2 : ℝ) = 3 / 2 ∧ (1 : ℝ) + 2 * (-1 / 2 : ℝ) = 0 ∧
      (∀ s : ℂ, qPaperOdd 1 (-1 / 2) s = -3 * Real.sqrt 2 * π * s ^ 2) ∧
      (∀ s : ℂ, lagrange5 (oddEta5 1 (-1 / 2)) s = 0 ↔ s = 0) := by
  have hq : ∀ s : ℂ, qPaperOdd 1 (-1 / 2) s = -3 * Real.sqrt 2 * π * s ^ 2 := fun s ↦ by simp; ring
  refine ⟨by norm_num, by norm_num, hq, fun s ↦ ?_⟩
  rw [lagrange5_oddEta5_eq_mul_qPaperOdd, hq s]
  simp [mul_assoc]

/-- Sharp division-free characterization for `(u, v) ≠ (0, 0)`: all complex roots of
`lagrange5 (oddEta5 u v)` are real iff `(u + 2v)(2u + v) ≥ 0`. -/
theorem erratum7b_sharp_real_roots_iff {u v : ℝ} (huv : (u, v) ≠ (0, 0)) :
    (∀ s : ℂ, lagrange5 (oddEta5 u v) s = 0 → s.im = 0) ↔ 0 ≤ (u + 2 * v) * (2 * u + v) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : ∀ s : ℂ, qPaperOdd u v s =
      2 * Real.sqrt 2 * π * (-((2 * u + v : ℝ) : ℂ) * s ^ 2 +
        ((8 * π ^ 2 * (u + 2 * v) : ℝ) : ℂ)) := fun s ↦ by simp; ring
  by_cases h2uv : 2 * u + v = 0
  · have hu : u ≠ 0 := fun hu0 ↦ huv (Prod.ext hu0 (by linarith))
    have hnum : u + 2 * v ≠ 0 := fun h0 ↦ hu (by linarith)
    refine ⟨fun _ ↦ by rw [h2uv, mul_zero], fun _ s hs ↦ ?_⟩
    rw [lagrange5_oddEta5_eq_mul_qPaperOdd, hq s, h2uv] at hs
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_add] at hs
    have hcoeff : 2 * (Real.sqrt 2 : ℂ) * π * ((8 * π ^ 2 * (u + 2 * v) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsqrt) hpi)
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
          (pow_ne_zero 2 Real.pi_ne_zero)) hnum))
    rw [mul_eq_zero, or_iff_left hcoeff] at hs; rw [hs]; simp
  · have h2c : (2 * (u : ℂ) + v) ≠ 0 := by exact_mod_cast h2uv
    constructor
    · intro hreal; by_contra hneg; push Not at hneg
      let r : ℝ := -(8 * π ^ 2 * (u + 2 * v) / (2 * u + v))
      have hr : 0 < r := by
        have hmul : (u + 2 * v) / (2 * u + v) < 0 := div_neg_iff.mpr (by
          rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩)
        dsimp [r]; have hpi2 : 0 < 8 * π ^ 2 := by positivity
        nlinarith [mul_neg_of_pos_of_neg hpi2 hmul, show 8 * π ^ 2 * (u + 2 * v) / (2 * u + v) =
          8 * π ^ 2 * ((u + 2 * v) / (2 * u + v)) from by ring]
      let s₀ : ℂ := Real.sqrt r * Complex.I
      have hs₀_sq : s₀ ^ 2 = ((8 * π ^ 2 * (u + 2 * v) / (2 * u + v) : ℝ) : ℂ) := by
        simp only [s₀, mul_pow, Complex.I_sq, mul_neg, mul_one]
        rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]; push_cast; simp [r]
      have hs₀_zero : lagrange5 (oddEta5 u v) s₀ = 0 := by
        rw [lagrange5_oddEta5_eq_mul_qPaperOdd, hq s₀, hs₀_sq]
        have hz : -((2 * u + v : ℝ) : ℂ) *
            ((8 * π ^ 2 * (u + 2 * v) / (2 * u + v) : ℝ) : ℂ) +
            ((8 * π ^ 2 * (u + 2 * v) : ℝ) : ℂ) = 0 := by
          push_cast; field_simp [h2c]; ring
        rw [hz, mul_zero, mul_zero]
      have him := hreal s₀ hs₀_zero
      have hs₀_im : s₀.im = Real.sqrt r := by simp [s₀]
      linarith [Real.sqrt_pos.mpr hr]
    · intro hnonneg s hs
      rw [lagrange5_oddEta5_eq_mul_qPaperOdd, hq s, mul_eq_zero] at hs
      rcases hs with rfl | hq0
      · simp
      · have hc : 2 * (Real.sqrt 2 : ℂ) * π ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hsqrt) hpi
        rw [mul_eq_zero, or_iff_right hc] at hq0
        have hs2 : s ^ 2 = ((8 * π ^ 2 * (u + 2 * v) / (2 * u + v) : ℝ) : ℂ) := by
          have heq : s ^ 2 * (2 * (u : ℂ) + v) = 8 * (π : ℂ) ^ 2 * (u + 2 * v) := by
            push_cast at hq0; linear_combination -hq0
          push_cast; rw [eq_div_iff h2c]; exact heq
        have hdiv : 0 ≤ 8 * π ^ 2 * (u + 2 * v) / (2 * u + v) := by
          have hd : 0 ≤ (u + 2 * v) / (2 * u + v) := div_nonneg_iff.mpr (by
            rcases mul_nonneg_iff.mp hnonneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩)
          have hpi2 : 0 ≤ 8 * π ^ 2 := by positivity
          calc 0 ≤ 8 * π ^ 2 * ((u + 2 * v) / (2 * u + v)) := mul_nonneg hpi2 hd
            _ = 8 * π ^ 2 * (u + 2 * v) / (2 * u + v) := by ring
        have him2 : (s ^ 2).im = 0 := by rw [hs2, Complex.ofReal_im]
        have hre2 : 0 ≤ (s ^ 2).re := by rw [hs2, Complex.ofReal_re]; exact hdiv
        simp only [sq, Complex.mul_im, Complex.mul_re] at him2 hre2
        by_contra him_ne
        have h2 : 2 * s.re * s.im = 0 := by linarith
        have hre : s.re = 0 := by linarith [(mul_eq_zero.mp h2).resolve_right him_ne]
        rw [hre, zero_mul, zero_sub] at hre2
        nlinarith [sq_pos_of_ne_zero him_ne]

end Erratum7

end Papers.arxiv_2511_23257.Errata
