module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Chok, Domenic Petzinna, "Constrained
   Dikin-Langevin diffusion for polyhedra", arXiv:2510.04582 (v3),
   https://arxiv.org/abs/2510.04582v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_04582.BoxSolution

/-!
# Section 4 Applications: Unit Ball Benchmark, Anisotropic Box Target, and Multimodal Optimization

This module formalizes the analytical benchmark formulas, unit-ball barrier geometry, anisotropic
10-dimensional box target, nonconvex multimodal optimization landscape, three-phase annealing
schedule, basin escape regions, and repaired stationary-point analyses from Section 4 of Chok and
Petzinna, *Constrained Dikin–Langevin diffusion for polyhedra* (`arXiv:2510.04582v3`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2510_04582.upperIncompleteGamma` and
  `Papers.arxiv_2510_04582.Gamma_sub_upperIncompleteGamma`: upper incomplete Gamma function
  `Γ(s, x) = ∫_x^∞ u^{s-1} e^{-u} du` and the lower incomplete Gamma identity
  `Γ(s) - Γ(s, x) = ∫_0^x u^{s-1} e^{-u} du`.
* `Papers.arxiv_2510_04582.unitBallRadialZ1`,
  `Papers.arxiv_2510_04582.unitBallRadialZ1_pos`,
  `Papers.arxiv_2510_04582.unitBallRadialZ1_eq_incompleteGamma`,
  `Papers.arxiv_2510_04582.unitBallRadialMoment1`, and
  `Papers.arxiv_2510_04582.unitBallExpectedNorm_eq_incompleteGamma`: radial normalizing constant
  `Z_1` and benchmark expected Euclidean norm `𝔼[‖x‖]` for the `d`-dimensional standard Gaussian
  truncated to the unit ball `B_1(0)`.
* `Papers.arxiv_2510_04582.unitBallBarrier`,
  `Papers.arxiv_2510_04582.unitBallBarrierGrad`,
  `Papers.arxiv_2510_04582.unitBallBarrierHessian`,
  `Papers.arxiv_2510_04582.unitBallCovariance`, and
  `Papers.arxiv_2510_04582.unitBallDivergence`: unit-ball logarithmic barrier
  `J(x) = -log(1 - ‖x‖²)`, its gradient, Hessian, exact inverse Hessian `C(x) = (∇²J(x))⁻¹`, and
  matrix divergence `∇ · C(x)`.
* `Papers.arxiv_2510_04582.unitBallPrintedCovariance` and
  `Papers.arxiv_2510_04582.unitBallPrintedCovariance_mul_hessian_ne_one`: counterexample showing
  that the printed denominator `1 + ‖x‖` (omitting the exponent `2` on `‖x‖`) does not invert
  `∇²J(x)` for `0 < ‖x‖ < 1`.
* `Papers.arxiv_2510_04582.sum_fderiv_unitBallCovariance_eq_unitBallDivergence`: proof that the
  matrix divergence `∑_j ∂_j C_{ij}(x)` of the true inverse Hessian `unitBallCovariance` equals
  the paper's displayed formula `unitBallDivergence`.
* `Papers.arxiv_2510_04582.anisotropicBoxWidth`,
  `Papers.arxiv_2510_04582.exists_isDikinLangevinSolution_anisotropicBox10D`, and
  `Papers.arxiv_2510_04582.runningSqNormEstimator`: logarithmically spaced 10D box half-widths
  `b_i = 10^{-2i/9}` from `b_1 = 1` to `b_{10} = 0.01`, specialization of the 10D strong solution
  and boundary inaccessibility theorem to `anisotropicBoxWidth`, and the running second-moment
  estimator `m̄_t = t⁻¹ ∑_{i=1}^t ‖x_i‖²`.
* `Papers.arxiv_2510_04582.multimodalCoord1D_gt_neg_one_of_ne_zero`,
  `Papers.arxiv_2510_04582.multimodalPotential10D_gt_neg_ten_of_ne_zero`,
  `Papers.arxiv_2510_04582.deriv_multimodalCoord1D`,
  `Papers.arxiv_2510_04582.deriv_multimodalCoord1D_eq_zero_iff`,
  `Papers.arxiv_2510_04582.multimodalOsc1D`,
  `Papers.arxiv_2510_04582.shiftedLocalMinSq`, and
  `Papers.arxiv_2510_04582.shiftedLocalMaxSq`: unique global minimum of the 10D nonconvex
  multimodal objective at `x = 0` with value `-10`, oscillatory vs. full derivative analysis, and
  repaired shifted interior local minima and maxima.
* `Papers.arxiv_2510_04582.annealingInvBeta`,
  `Papers.arxiv_2510_04582.antitone_annealingInvBeta`,
  `Papers.arxiv_2510_04582.outerEscapeBasin`, and
  `Papers.arxiv_2510_04582.innerEscapeBasin`: three-phase monotone decreasing inverse-temperature
  annealing schedule and nested inner/outer basin escape regions.

## Source correspondence

* Section 4.1, lines 468–474: `unitBallRadialZ1_eq_incompleteGamma`,
  `unitBallExpectedNorm_eq_incompleteGamma`.
* Section 4.1, lines 477–481: `hasFDerivAt_unitBallBarrier`, `hasFDerivAt_unitBallBarrierGrad`,
  `unitBallBarrierHessian_mul_unitBallCovariance`,
  `unitBallCovariance_mul_unitBallBarrierHessian`,
  `sum_fderiv_unitBallCovariance_eq_unitBallDivergence`.
* Section 4.2, lines 496–511: `anisotropicBoxWidth_zero`, `anisotropicBoxWidth_last`,
  `strictAnti_anisotropicBoxWidth`, `exists_isDikinLangevinSolution_anisotropicBox10D`,
  `runningSqNormEstimator`.
* Section 4.3, Equation `\label{eq:nonconvex_optimization_problem}`, lines 549–593:
  `multimodalCoord1D_gt_neg_one_of_ne_zero`, `multimodalPotential10D_gt_neg_ten_of_ne_zero`,
  `deriv_multimodalCoord1D`, `deriv_multimodalCoord1D_eq_zero_iff`, `antitone_annealingInvBeta`,
  `innerEscapeBasin_subset_outerEscapeBasin`, `outerEscapeBasin_subset_openUnitBox`.

## Formalization Notes

* Section 4.1, line 480 (first displayed formula): the printed expression
  `C(x) = ((1 - ‖x‖²) / 2) (I - (2 / (1 + ‖x‖)) x xᵀ)` omits the exponent `2` on `‖x‖` in the
  denominator; the exact inverse Hessian of `J(x) = -log(1 - ‖x‖²)` is
  `C(x) = ((1 - ‖x‖²) / 2) (I - (2 / (1 + ‖x‖²)) x xᵀ)`, whose matrix divergence is the displayed
  second formula on line 480. Formalized in `unitBallPrintedCovariance_mul_hessian_ne_one`,
  `unitBallCovariance_mul_unitBallBarrierHessian`, and
  `sum_fderiv_unitBallCovariance_eq_unitBallDivergence`.
* Section 4.3, lines 558–569: the listed points `t = ±1/√3, ±√(2/3), ±1` and
  `t = ±1/√6, ±1/√2, ±√(5/6)` are the local minima and local maxima of the oscillatory term
  `-cos(6π t²)`, whereas adding the quadratic term `t²` in `g(t) = t² - cos(6π t²)` gives
  `g'(t) = 2t (1 + 6π sin(6π t²)) = 2t ≠ 0` at each of those points and shifts the interior local
  extrema to `sin(6π t²) = -1/(6π)`. Formalized in `isLocalMin_multimodalOsc1D_listed`,
  `isLocalMax_multimodalOsc1D_listed`, `not_isLocalExtr_multimodalCoord1D_of_sin_eq_zero`,
  `not_isLocalMinOn_multimodalCoord1D_Icc_one`, `not_isLocalMinOn_multimodalCoord1D_Icc_neg_one`,
  `deriv_multimodalCoord1D_eq_zero_iff`, `shiftedLocalMin_properties`, and
  `shiftedLocalMax_properties`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace MatrixOrder Gradient NNReal ENNReal

namespace Papers.arxiv_2510_04582

/-! ### Section 4.1: Unit Ball Constraint -/

/-- Upper incomplete Gamma function `Γ(s, x) = ∫_x^∞ u^{s-1} e^{-u} du`. -/
noncomputable def upperIncompleteGamma (s x : ℝ) : ℝ :=
  ∫ u in Set.Ioi x, u ^ (s - 1) * Real.exp (-u)

/-- Definitional unfolding of `upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (s x : ℝ) :
    upperIncompleteGamma s x = ∫ u in Set.Ioi x, u ^ (s - 1) * Real.exp (-u) :=
  rfl

/-- For `s > 0` and `x ≥ 0`, the difference `Γ(s) - Γ(s, x)` equals the lower incomplete Gamma
integral `∫_0^x u^{s-1} e^{-u} du`. -/
theorem Gamma_sub_upperIncompleteGamma {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Real.Gamma s - upperIncompleteGamma s x =
      ∫ u in (0 : ℝ)..x, u ^ (s - 1) * Real.exp (-u) := by
  have hGamma : Real.Gamma s = ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-u) := by
    rw [Real.Gamma_eq_integral hs]
    congr 1 with u
    ring
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
    have h0 := Real.GammaIntegral_convergent hs
    refine h0.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    ring
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu
      rcases le_or_gt u x with hux | hux
      · exact Or.inl ⟨hu, hux⟩
      · exact Or.inr hux
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · exact lt_of_le_of_lt hx hu
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h1 h2
    exact not_lt_of_ge h1.2 h2
  have hsplit :
      (∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-u)) =
        (∫ u in Set.Ioc (0 : ℝ) x, u ^ (s - 1) * Real.exp (-u)) +
          ∫ u in Set.Ioi x, u ^ (s - 1) * Real.exp (-u) := by
    have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Set.Ioc 0 x) :=
      hint.mono_set (by rw [hunion]; exact Set.subset_union_left)
    have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Set.Ioi x) :=
      hint.mono_set (by rw [hunion]; exact Set.subset_union_right)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  rw [hGamma, upperIncompleteGamma, hsplit, add_sub_cancel_right,
    intervalIntegral.integral_of_le hx]

/-- Change of variables `u = r² / 2` for radial Gaussian integrals on `[0, 1]`: for any real
exponent `a`, `∫_0^1 r^a e^{-r²/2} dr = 2^{(a-1)/2} ∫_0^{1/2} u^{(a-1)/2} e^{-u} du`. -/
private theorem radial_gaussian_intervalIntegral_eq (a : ℝ) :
    (∫ r in (0 : ℝ)..1, r ^ a * Real.exp (-r ^ 2 / 2)) =
      (2 : ℝ) ^ ((a - 1) / 2) *
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ ((a - 1) / 2) * Real.exp (-u) := by
  let φ : ℝ → ℝ := fun r ↦ r ^ 2 / 2
  let g : ℝ → ℝ := fun u ↦ u ^ ((a - 1) / 2) * Real.exp (-u)
  have hderiv : ∀ r ∈ Set.Ioc (0 : ℝ) 1, HasDerivWithinAt φ r (Set.Ioc 0 1) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    have h2 : HasDerivAt φ ((2 * r ^ (2 - 1)) / 2) r := h1.div_const 2
    have h3 : (2 * r ^ (2 - 1)) / 2 = r := by ring
    rw [h3] at h2
    exact h2.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp [φ] at hxy
    have hsq : x ^ 2 = y ^ 2 := by linarith
    have habs : |x| = |y| := by
      rw [← sq_eq_sq_iff_abs_eq_abs]
      exact hsq
    rwa [abs_of_pos hx.1, abs_of_pos hy.1] at habs
  have himg : φ '' Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioc, φ]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      linarith
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt (2 * u), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      · rw [Real.sq_sqrt (by linarith)]
        ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hderiv hinj g
  rw [himg] at hchg
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), hchg,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ ?_)
  dsimp [g, φ]
  rw [abs_of_pos hr.1, ← neg_div]
  have hrpos : 0 < r := hr.1
  have hr2pos : 0 ≤ r ^ 2 := sq_nonneg r
  rw [Real.div_rpow hr2pos (by norm_num : (0 : ℝ) ≤ 2) ((a - 1) / 2)]
  have hpow2 : (r ^ 2) ^ ((a - 1) / 2) = r ^ (a - 1) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hrpos)]
    ring_nf
  rw [hpow2]
  have h2ne : (2 : ℝ) ^ ((a - 1) / 2) ≠ 0 := by positivity
  have hmul :
      (2 : ℝ) ^ ((a - 1) / 2) *
        (r * (r ^ (a - 1) / 2 ^ ((a - 1) / 2) * Real.exp (-r ^ 2 / 2))) =
      (r ^ (a - 1) * r) * Real.exp (-r ^ 2 / 2) := by
    field_simp [h2ne]
  rw [hmul, ← Real.rpow_add_one (ne_of_gt hrpos) (a - 1)]
  ring_nf

/-- Radial normalizing constant
`Z_1 = (2 π^{d/2} / Γ(d/2)) ∫_0^1 r^{d-1} e^{-r²/2} dr`
for the `d`-dimensional standard Gaussian truncated to the unit ball `B_1(0)`. -/
noncomputable def unitBallRadialZ1 (d : ℕ) : ℝ :=
  (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
    ∫ r in (0 : ℝ)..1, r ^ ((d : ℝ) - 1) * Real.exp (-r ^ 2 / 2)

/-- Strict positivity of the lower incomplete Gamma difference `Γ(s) - Γ(s, 1/2)` for `s > 0`. -/
private theorem Gamma_sub_upperIncompleteGamma_half_pos {s : ℝ} (hs : 0 < s) :
    0 < Real.Gamma s - upperIncompleteGamma s (1 / 2) := by
  rw [Gamma_sub_upperIncompleteGamma hs (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hint :
      IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Set.Ioc 0 (1 / 2)) := by
    have h0 := Real.GammaIntegral_convergent hs
    refine (h0.congr_fun (fun u _ ↦ by ring) measurableSet_Ioi).mono_set (fun u hu ↦ hu.1)
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Ioc (0 : ℝ) (1 / 2) ⊆
        Function.support (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) ∩ Set.Ioc 0 (1 / 2) := by
      intro u hu
      refine ⟨Function.mem_support.mpr ?_, hu⟩
      exact ne_of_gt (mul_pos (Real.rpow_pos_of_pos hu.1 (s - 1)) (Real.exp_pos (-u)))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioc]
    norm_num
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (fun u hu ↦ ?_))
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) (s - 1)) (le_of_lt (Real.exp_pos (-u)))
  · exact hint

/-- Closed-form expression for `unitBallRadialZ1` in terms of the upper incomplete Gamma function:
`Z_1 = (2π)^{d/2} (Γ(d/2) - Γ(d/2, 1/2)) / Γ(d/2)`. -/
theorem unitBallRadialZ1_eq_incompleteGamma {d : ℕ} (hd : 0 < d) :
    unitBallRadialZ1 d =
      (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) - upperIncompleteGamma ((d : ℝ) / 2) (1 / 2)) /
        Real.Gamma ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  rw [unitBallRadialZ1, radial_gaussian_intervalIntegral_eq ((d : ℝ) - 1)]
  have hexp : ((d : ℝ) - 1 - 1) / 2 = (d : ℝ) / 2 - 1 := by ring
  rw [hexp, ← Gamma_sub_upperIncompleteGamma hd_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    have h1 := Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) ((d : ℝ) / 2 - 1)
    ring_nf at h1 ⊢
    linarith
  have h2pi :
      (2 * Real.pi) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) (le_of_lt Real.pi_pos)
  rw [h2pi, ← h2pow]
  ring

/-- For `d > 0`, the unit-ball radial normalizing constant `unitBallRadialZ1 d` is strictly
positive. -/
theorem unitBallRadialZ1_pos {d : ℕ} (hd : 0 < d) : 0 < unitBallRadialZ1 d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hdiff : 0 < Real.Gamma ((d : ℝ) / 2) - upperIncompleteGamma ((d : ℝ) / 2) (1 / 2) :=
    Gamma_sub_upperIncompleteGamma_half_pos hd_pos
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have h2pi : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [unitBallRadialZ1_eq_incompleteGamma hd]
  positivity

/-- Radial first-moment integral
`(2 π^{d/2} / Γ(d/2)) ∫_0^1 r^d e^{-r²/2} dr`
for the `d`-dimensional standard Gaussian truncated to the unit ball `B_1(0)`. -/
noncomputable def unitBallRadialMoment1 (d : ℕ) : ℝ :=
  (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
    ∫ r in (0 : ℝ)..1, r ^ (d : ℝ) * Real.exp (-r ^ 2 / 2)

/-- Closed-form benchmark formula for the expected Euclidean norm `𝔼[‖x‖]` of a `d`-dimensional
standard Gaussian truncated to the unit ball:
`𝔼[‖x‖] = √2 (Γ((d+1)/2) - Γ((d+1)/2, 1/2)) / (Γ(d/2) - Γ(d/2, 1/2))`. -/
theorem unitBallExpectedNorm_eq_incompleteGamma {d : ℕ} (hd : 0 < d) :
    unitBallRadialMoment1 d / unitBallRadialZ1 d =
      Real.sqrt 2 *
        (Real.Gamma (((d : ℝ) + 1) / 2) - upperIncompleteGamma (((d : ℝ) + 1) / 2) (1 / 2)) /
        (Real.Gamma ((d : ℝ) / 2) - upperIncompleteGamma ((d : ℝ) / 2) (1 / 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hd1_pos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  rw [unitBallRadialMoment1, unitBallRadialZ1,
    radial_gaussian_intervalIntegral_eq (d : ℝ),
    radial_gaussian_intervalIntegral_eq ((d : ℝ) - 1)]
  have hexp1 : ((d : ℝ) - 1) / 2 = ((d : ℝ) + 1) / 2 - 1 := by ring
  have hexp2 : ((d : ℝ) - 1 - 1) / 2 = (d : ℝ) / 2 - 1 := by ring
  rw [hexp1, hexp2,
    ← Gamma_sub_upperIncompleteGamma hd1_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Gamma_sub_upperIncompleteGamma hd_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hpi : (0 : ℝ) < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hgam : (0 : ℝ) < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have hpref : 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) ≠ 0 := by positivity
  have h2pow :
      (2 : ℝ) ^ (((d : ℝ) + 1) / 2 - 1) =
        Real.sqrt 2 * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have h2ne : (2 : ℝ) ^ ((d : ℝ) / 2 - 1) ≠ 0 := by positivity
  rw [h2pow]
  field_simp [hpref, h2ne]

/-- Fréchet derivative of the squared Euclidean norm `y ↦ ‖y‖²` on `EuclideanSpace ℝ (Fin d)`. -/
private theorem hasFDerivAt_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
  have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, y⟫ := by
    ext y
    exact (real_inner_self_eq_norm_sq y).symm
  rw [hsq]
  refine (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, smul_apply, innerSL_apply_apply, real_inner_comm v x,
    smul_eq_mul]
  ring

/-- Logarithmic barrier `J(x) = -log(1 - ‖x‖²)` for the open unit ball `‖x‖ < 1`. -/
noncomputable def unitBallBarrier {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.log (1 - ‖x‖ ^ 2)

/-- Gradient `∇J(x) = (2 / (1 - ‖x‖²)) x` of the unit-ball logarithmic barrier. -/
noncomputable def unitBallBarrierGrad {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 / (1 - ‖x‖ ^ 2)) • x

/-- Fréchet derivative of the unit-ball logarithmic barrier `J(x) = -log(1 - ‖x‖²)` at any point
`x` in the open unit ball `‖x‖ < 1`. -/
theorem hasFDerivAt_unitBallBarrier {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1) :
    HasFDerivAt unitBallBarrier (innerSL ℝ (unitBallBarrierGrad x)) x := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1d : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (-(-1 / (1 - ‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    (((hasDerivAt_id (‖x‖ ^ 2)).const_sub 1).log (ne_of_gt h1)).neg
  have hcomp := h1d.comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, unitBallBarrierGrad, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  ring

/-- Hessian matrix
`∇²J(x) = (2 / (1 - ‖x‖²)) I_d + (4 / (1 - ‖x‖²)²) x xᵀ`
of the unit-ball logarithmic barrier. -/
noncomputable def unitBallBarrierHessian {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (2 / (1 - ‖x‖ ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (4 / (1 - ‖x‖ ^ 2) ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp

/-- Continuous linear map on `EuclideanSpace ℝ (Fin d)` associated with the unit-ball barrier
Hessian matrix `∇²J(x)`. -/
noncomputable def unitBallBarrierHessianCLM {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (2 / (1 - ‖x‖ ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
    (innerSL ℝ ((4 / (1 - ‖x‖ ^ 2) ^ 2) • x)).smulRight x

/-- The continuous linear map `unitBallBarrierHessianCLM x` acts in coordinates by multiplication
by the matrix `unitBallBarrierHessian x`. -/
theorem unitBallBarrierHessianCLM_apply {d : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (unitBallBarrierHessianCLM x v).ofLp i =
      (unitBallBarrierHessian x).mulVec v.ofLp i := by
  simp only [unitBallBarrierHessianCLM, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    unitBallBarrierHessian, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    ring

/-- Fréchet derivative of the unit-ball barrier gradient `∇J(x) = (2 / (1 - ‖x‖²)) x` at any point
`x` in the open unit ball `‖x‖ < 1`. -/
theorem hasFDerivAt_unitBallBarrierGrad {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1) :
    HasFDerivAt unitBallBarrierGrad (unitBallBarrierHessianCLM x) x := by
  have h1 : 1 - ‖x‖ ^ 2 ≠ 0 := by
    have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact ne_of_gt this
  have h1d : HasDerivAt (fun t : ℝ ↦ 2 / (1 - t))
      (2 * (-(-1) / (1 - ‖x‖ ^ 2) ^ 2)) (‖x‖ ^ 2) := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id (‖x‖ ^ 2)).const_sub 1).inv h1).const_mul 2
  have hcoef : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 / (1 - ‖y‖ ^ 2))
      (innerSL ℝ ((4 / (1 - ‖x‖ ^ 2) ^ 2) • x)) x := by
    have hcomp := h1d.comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  have hsmul : HasFDerivAt unitBallBarrierGrad
      ((2 / (1 - ‖x‖ ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (innerSL ℝ ((4 / (1 - ‖x‖ ^ 2) ^ 2) • x)).smulRight (id x)) x :=
    hcoef.smul (hasFDerivAt_id x)
  exact hsmul

/-- Exact inverse Hessian (Dikin covariance matrix)
`C(x) = (∇²J(x))⁻¹ = ((1 - ‖x‖²) / 2) (I_d - (2 / (1 + ‖x‖²)) x xᵀ)`
for the unit-ball logarithmic barrier. -/
noncomputable def unitBallCovariance {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 - ‖x‖ ^ 2) / 2) •
    ((1 : Matrix (Fin d) (Fin d) ℝ) -
      (2 / (1 + ‖x‖ ^ 2)) • Matrix.vecMulVec x.ofLp x.ofLp)

/-- Square of the rank-one outer product matrix `x xᵀ`: `(x xᵀ)² = ‖x‖² (x xᵀ)`. -/
private theorem vecMulVec_mul_vecMulVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMulVec x.ofLp x.ofLp * Matrix.vecMulVec x.ofLp x.ofLp =
      (‖x‖ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  ring

/-- For any point `x` in the open unit ball `‖x‖ < 1`, `∇²J(x) C(x) = I_d`. -/
theorem unitBallBarrierHessian_mul_unitBallCovariance {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1) :
    unitBallBarrierHessian x * unitBallCovariance x = 1 := by
  have h1 : 1 - ‖x‖ ^ 2 ≠ 0 := by
    have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact ne_of_gt this
  have h2 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  ext i j
  have hP := congr_fun (congr_fun (vecMulVec_mul_vecMulVec x) i) j
  simp only [unitBallBarrierHessian, unitBallCovariance,
    Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hP,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [h1, h2]
  ring

/-- For any point `x` in the open unit ball `‖x‖ < 1`, `C(x) ∇²J(x) = I_d`. -/
theorem unitBallCovariance_mul_unitBallBarrierHessian {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1) :
    unitBallCovariance x * unitBallBarrierHessian x = 1 := by
  have h1 : 1 - ‖x‖ ^ 2 ≠ 0 := by
    have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact ne_of_gt this
  have h2 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  ext i j
  have hP := congr_fun (congr_fun (vecMulVec_mul_vecMulVec x) i) j
  simp only [unitBallBarrierHessian, unitBallCovariance,
    Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hP,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [h1, h2]
  ring

/-- Candidate covariance matrix `((1 - ‖x‖²) / 2) (I_d - (2 / (1 + ‖x‖)) x xᵀ)` with denominator
`1 + ‖x‖` instead of `1 + ‖x‖²`. -/
noncomputable def unitBallPrintedCovariance {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 - ‖x‖ ^ 2) / 2) •
    ((1 : Matrix (Fin d) (Fin d) ℝ) -
      (2 / (1 + ‖x‖)) • Matrix.vecMulVec x.ofLp x.ofLp)

/-- For any nonzero `x` in the open unit ball (`0 < ‖x‖ < 1`), the candidate matrix
`unitBallPrintedCovariance x` with denominator `1 + ‖x‖` fails to invert
`unitBallBarrierHessian x`. -/
theorem unitBallPrintedCovariance_mul_hessian_ne_one {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ < 1) :
    unitBallPrintedCovariance x * unitBallBarrierHessian x ≠ 1 := by
  have h1 : 1 - ‖x‖ ^ 2 ≠ 0 := by
    have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
    exact ne_of_gt this
  have h2 : 1 + ‖x‖ ≠ 0 := by linarith
  have hxne : x ≠ 0 := norm_pos_iff.mp hx0
  have hex : ∃ i : Fin d, x.ofLp i ≠ 0 := by
    by_contra! hall
    apply hxne
    ext i
    exact hall i
  rcases hex with ⟨i, hi⟩
  intro hEq
  have hij := congr_fun (congr_fun hEq i) i
  have hP := congr_fun (congr_fun (vecMulVec_mul_vecMulVec x) i) i
  simp only [unitBallBarrierHessian, unitBallPrintedCovariance,
    Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hP,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.vecMulVec_apply, smul_eq_mul] at hij
  have hdiff :
      (2 / (1 - ‖x‖ ^ 2) *
          ((1 - ‖x‖ ^ 2) / 2 * (1 - 2 / (1 + ‖x‖) * (x.ofLp i * x.ofLp i))) +
        4 / (1 - ‖x‖ ^ 2) ^ 2 *
          ((1 - ‖x‖ ^ 2) / 2 *
            (x.ofLp i * x.ofLp i - 2 / (1 + ‖x‖) * (‖x‖ ^ 2 * (x.ofLp i * x.ofLp i))))) - 1 =
        2 * ‖x‖ * (1 - ‖x‖) * (x.ofLp i) ^ 2 / ((1 + ‖x‖) * (1 - ‖x‖ ^ 2)) := by
    field_simp [h1, h2]
    ring
  have hzero : 2 * ‖x‖ * (1 - ‖x‖) * (x.ofLp i) ^ 2 / ((1 + ‖x‖) * (1 - ‖x‖ ^ 2)) = 0 := by
    linarith [hij, hdiff]
  have hpos : 0 < 2 * ‖x‖ * (1 - ‖x‖) * (x.ofLp i) ^ 2 / ((1 + ‖x‖) * (1 - ‖x‖ ^ 2)) := by
    have hxi2 : 0 < (x.ofLp i) ^ 2 := sq_pos_of_ne_zero hi
    have h1m : 0 < 1 - ‖x‖ := by linarith
    have h1pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
    have h2pos : 0 < 1 + ‖x‖ := by linarith
    positivity
  linarith

/-- Matrix divergence vector
`(∇ · C(x))_i = ∑_{j=1}^d ∂C_{ij}/∂x_j(x) = -((1 - ‖x‖²)(d(1 + ‖x‖²) + 2) / (1 + ‖x‖²)²) x_i`
for the unit-ball inverse barrier Hessian `C(x)`. -/
noncomputable def unitBallDivergence {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(((1 - ‖x‖ ^ 2) * ((d : ℝ) * (1 + ‖x‖ ^ 2) + 2)) / (1 + ‖x‖ ^ 2) ^ 2) • x

/-- Fréchet derivative of each matrix entry `y ↦ C_{ij}(y)` of the unit-ball inverse Hessian
`unitBallCovariance`. -/
private theorem hasFDerivAt_unitBallCovariance_entry {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBallCovariance y i j)
      (-(if i = j then (1 : ℝ) else 0) • innerSL ℝ x -
        (x.ofLp i * x.ofLp j * (-4 / (1 + ‖x‖ ^ 2) ^ 2)) • innerSL ℝ x -
        ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) •
          (x.ofLp j • innerSL ℝ (EuclideanSpace.single i 1) +
            x.ofLp i • innerSL ℝ (EuclideanSpace.single j 1))) x := by
  have h2 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hnorm2 := hasFDerivAt_norm_sq x
  have h1d_term1 : HasDerivAt
      (fun t : ℝ ↦ ((1 - t) / 2) * (if i = j then (1 : ℝ) else 0))
      (((-1 : ℝ) / 2) * (if i = j then (1 : ℝ) else 0)) (‖x‖ ^ 2) :=
    (((hasDerivAt_id (‖x‖ ^ 2)).const_sub 1).div_const 2).mul_const _
  have hterm1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((1 - ‖y‖ ^ 2) / 2) * (if i = j then (1 : ℝ) else 0))
      (-(if i = j then (1 : ℝ) else 0) • innerSL ℝ x) x := by
    refine (h1d_term1.comp_hasFDerivAt x hnorm2).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have h1d_quot : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 + t))
      (((-1 : ℝ) * (1 + ‖x‖ ^ 2) - (1 - ‖x‖ ^ 2) * 1) / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) :=
    ((hasDerivAt_id (‖x‖ ^ 2)).const_sub 1).div
      ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1) h2
  have hquot : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2))
      ((-4 / (1 + ‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
    refine (h1d_quot.comp_hasFDerivAt x hnorm2).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hcoord : ∀ p : Fin d,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp p)
        (innerSL ℝ (EuclideanSpace.single p 1)) x := by
    intro p
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp p) =
        ⇑(innerSL ℝ (EuclideanSpace.single p (1 : ℝ))) := by
      ext y
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [heq]
    exact (innerSL ℝ (EuclideanSpace.single p (1 : ℝ))).hasFDerivAt
  have hprod_ij : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i * y.ofLp j)
      (x.ofLp i • innerSL ℝ (EuclideanSpace.single j 1) +
        x.ofLp j • innerSL ℝ (EuclideanSpace.single i 1)) x :=
    (hcoord i).mul (hcoord j)
  have hterm2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) * (y.ofLp i * y.ofLp j))
      ((x.ofLp i * x.ofLp j * (-4 / (1 + ‖x‖ ^ 2) ^ 2)) • innerSL ℝ x +
        ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) •
          (x.ofLp j • innerSL ℝ (EuclideanSpace.single i 1) +
            x.ofLp i • innerSL ℝ (EuclideanSpace.single j 1))) x := by
    refine (hquot.mul hprod_ij).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBallCovariance y i j) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        ((1 - ‖y‖ ^ 2) / 2) * (if i = j then (1 : ℝ) else 0) -
          ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) * (y.ofLp i * y.ofLp j) := by
    ext y
    simp only [unitBallCovariance, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have h2pos : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
    field_simp [h2pos]
  rw [hfun]
  refine (hterm1.sub hterm2).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply]
  ring

/-- The matrix divergence `∑_{j=1}^d ∂C_{ij}/∂x_j(x)` of the unit-ball inverse Hessian
`unitBallCovariance` equals `unitBallDivergence x i`. -/
theorem sum_fderiv_unitBallCovariance_eq_unitBallDivergence {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ j : Fin d,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBallCovariance y i j) x
        (EuclideanSpace.single j 1)) =
      (unitBallDivergence x).ofLp i := by
  have h2 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hsingle_apply : ∀ p q : Fin d,
      (EuclideanSpace.single q (1 : ℝ)).ofLp p = if q = p then 1 else 0 := by
    intro p q
    by_cases hpq : p = q
    · simp [hpq]
    · simp [hpq, Ne.symm hpq]
  have hderiv : ∀ j : Fin d,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ unitBallCovariance y i j) x
        (EuclideanSpace.single j 1) =
      -(if i = j then (1 : ℝ) else 0) * x.ofLp j -
        x.ofLp i * x.ofLp j ^ 2 * (-4 / (1 + ‖x‖ ^ 2) ^ 2) -
        ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) *
          (x.ofLp j * (if i = j then (1 : ℝ) else 0) + x.ofLp i) := by
    intro j
    rw [(hasFDerivAt_unitBallCovariance_entry x i j).fderiv]
    simp only [sub_apply, add_apply, smul_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, hsingle_apply,
      RCLike.conj_to_real, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hderiv]
  have hsum1 : (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * x.ofLp j) = x.ofLp i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hsum2 : (∑ j : Fin d, x.ofLp j * (if i = j then (1 : ℝ) else 0)) = x.ofLp i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hsum_sq : (∑ j : Fin d, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hcalc :
      (∑ j : Fin d,
        (-(if i = j then (1 : ℝ) else 0) * x.ofLp j -
          x.ofLp i * x.ofLp j ^ 2 * (-4 / (1 + ‖x‖ ^ 2) ^ 2) -
          ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) *
            (x.ofLp j * (if i = j then (1 : ℝ) else 0) + x.ofLp i))) =
      -x.ofLp i -
        x.ofLp i * ‖x‖ ^ 2 * (-4 / (1 + ‖x‖ ^ 2) ^ 2) -
        ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) * (x.ofLp i + (d : ℝ) * x.ofLp i) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, hsum1, hsum2, hsum_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcalc]
  simp only [unitBallDivergence, PiLp.smul_apply, smul_eq_mul]
  field_simp [h2]
  ring

/-! ### Section 4.2: Metropolis-Adjusted Samplers and Anisotropic Box Target -/

/-- Logarithmically spaced box half-widths `b_i = 10^{-2i/9}` for `i ∈ {0, …, 9}` (corresponding to
1-indexed `b_1 = 1` through `b_{10} = 0.01`). -/
noncomputable def anisotropicBoxWidth (i : Fin 10) : ℝ :=
  (10 : ℝ) ^ (-(2 * (i.val : ℝ) / 9))

/-- The first box half-width is `b_1 = 1`. -/
theorem anisotropicBoxWidth_zero : anisotropicBoxWidth 0 = 1 := by
  simp [anisotropicBoxWidth]

/-- The tenth box half-width is `b_{10} = 0.01 = 1/100`. -/
theorem anisotropicBoxWidth_last : anisotropicBoxWidth ⟨9, by decide⟩ = (1 / 100 : ℝ) := by
  unfold anisotropicBoxWidth
  have hexp : -(2 * ((9 : ℕ) : ℝ) / 9) = (-2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- Every anisotropic box half-width `b_i` is strictly positive. -/
theorem anisotropicBoxWidth_pos (i : Fin 10) : 0 < anisotropicBoxWidth i := by
  unfold anisotropicBoxWidth
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- The box half-widths `b_i = 10^{-2i/9}` are strictly decreasing with the coordinate index `i`. -/
theorem strictAnti_anisotropicBoxWidth : StrictAnti anisotropicBoxWidth := by
  intro i j hij
  unfold anisotropicBoxWidth
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) ?_
  have hij_real : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Specialization of the 10-dimensional anisotropic Gaussian Dikin–Langevin strong solution and
almost-sure boundary inaccessibility theorem to the concrete logarithmically spaced half-widths
`anisotropicBoxWidth`. -/
theorem exists_isDikinLangevinSolution_anisotropicBox10D :
    let P10 := boxPolyhedron anisotropicBoxWidth
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 10) → EuclideanSpace ℝ (Fin 10),
      P10.IsDikinLangevinSolution
        (anisotropicGaussianPotential10D anisotropicBoxWidth) 0 X ∧
      multiWienerMeasure (Fin 10) {ω | ∀ t : ℝ≥0, X t ω ∈ P10.strictInterior} = 1 ∧
      multiWienerMeasure (Fin 10) {ω | P10.boundaryHittingTime X ω = ⊤} = 1 :=
  exists_isDikinLangevinSolution_anisotropicGaussian10D anisotropicBoxWidth_pos

/-- Running second-moment estimator `m̄_t = t⁻¹ ∑_{i=1}^t ‖x_i‖²`. -/
noncomputable def runningSqNormEstimator {d : ℕ} (t : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (t : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 t, ‖x i‖ ^ 2

/-! ### Section 4.3: Nonconvex Multimodal Optimization -/

/-- At `t = 0`, the one-dimensional multimodal function attains the value `g(0) = -1`. -/
theorem multimodalCoord1D_zero : multimodalCoord1D 0 = -1 := by
  simp [multimodalCoord1D_apply]

/-- For every `t ∈ ℝ`, `g(t) ≥ -1 = g(0)`. -/
theorem multimodalCoord1D_ge_neg_one (t : ℝ) : -1 ≤ multimodalCoord1D t := by
  rw [multimodalCoord1D_apply]
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  have hcos : Real.cos (6 * Real.pi * t ^ 2) ≤ 1 := Real.cos_le_one _
  linarith

/-- For every `t ≠ 0`, `g(t) > -1 = g(0)`, so `t = 0` is the unique global minimizer of `g`. -/
theorem multimodalCoord1D_gt_neg_one_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    -1 < multimodalCoord1D t := by
  rw [multimodalCoord1D_apply]
  have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hcos : Real.cos (6 * Real.pi * t ^ 2) ≤ 1 := Real.cos_le_one _
  linarith

/-- Characterization of the global minimum of `multimodalCoord1D`: `g(t) = -1` if and only if
`t = 0`. -/
theorem multimodalCoord1D_eq_neg_one_iff (t : ℝ) :
    multimodalCoord1D t = -1 ↔ t = 0 := by
  constructor
  · intro h
    by_contra ht
    have hlt := multimodalCoord1D_gt_neg_one_of_ne_zero ht
    linarith
  · rintro rfl
    exact multimodalCoord1D_zero

/-- For every `x ∈ ℝ^{10}`, `f(x) ≥ -10 = f(0)`. -/
theorem multimodalPotential10D_ge_neg_ten (x : EuclideanSpace ℝ (Fin 10)) :
    -10 ≤ multimodalPotential10D x := by
  rw [← multimodalPotential10D_zero, multimodalPotential10D_apply, multimodalPotential10D_apply]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  simpa [multimodalCoord1D_zero] using multimodalCoord1D_ge_neg_one (x i)

/-- For every nonzero `x ∈ ℝ^{10}`, `f(x) > -10`, so `x = 0` is the unique global minimizer of
`multimodalPotential10D`. -/
theorem multimodalPotential10D_gt_neg_ten_of_ne_zero
    {x : EuclideanSpace ℝ (Fin 10)} (hx : x ≠ 0) :
    -10 < multimodalPotential10D x := by
  have hex : ∃ i : Fin 10, x i ≠ 0 := by
    by_contra! hall
    apply hx
    ext i
    exact hall i
  rcases hex with ⟨i₀, hi₀⟩
  rw [← multimodalPotential10D_zero, multimodalPotential10D_apply, multimodalPotential10D_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa [multimodalCoord1D_zero] using multimodalCoord1D_ge_neg_one (x i)
  · simpa [multimodalCoord1D_zero] using multimodalCoord1D_gt_neg_one_of_ne_zero hi₀

/-- Characterization of the global minimum of `multimodalPotential10D` on `ℝ^{10}`:
`f(x) = -10` if and only if `x = 0`. -/
theorem multimodalPotential10D_eq_neg_ten_iff (x : EuclideanSpace ℝ (Fin 10)) :
    multimodalPotential10D x = -10 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hlt := multimodalPotential10D_gt_neg_ten_of_ne_zero hx
    linarith
  · rintro rfl
    exact multimodalPotential10D_zero

/-- Derivative of the one-dimensional multimodal function `g(t) = t² - cos(6π t²)`:
`g'(t) = 2t (1 + 6π sin(6π t²))`. -/
theorem hasDerivAt_multimodalCoord1D (t : ℝ) :
    HasDerivAt multimodalCoord1D
      (2 * t * (1 + 6 * Real.pi * Real.sin (6 * Real.pi * t ^ 2))) t := by
  rw [multimodalCoord1D_def]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have harg : HasDerivAt (fun s : ℝ ↦ 6 * Real.pi * s ^ 2) (6 * Real.pi * (2 * t)) t :=
    hsq.const_mul (6 * Real.pi)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (6 * Real.pi * s ^ 2))
      (-Real.sin (6 * Real.pi * t ^ 2) * (6 * Real.pi * (2 * t))) t :=
    harg.cos
  refine (hsq.sub hcos).congr_deriv ?_
  ring

/-- Closed-form derivative
`deriv multimodalCoord1D t = 2 * t * (1 + 6 * Real.pi * Real.sin (6 * Real.pi * t ^ 2))`. -/
theorem deriv_multimodalCoord1D (t : ℝ) :
    deriv multimodalCoord1D t = 2 * t * (1 + 6 * Real.pi * Real.sin (6 * Real.pi * t ^ 2)) :=
  (hasDerivAt_multimodalCoord1D t).deriv

/-- Purely oscillatory part `g_osc(t) = -cos(6π t²)` of `multimodalCoord1D`. -/
noncomputable def multimodalOsc1D (t : ℝ) : ℝ :=
  -Real.cos (6 * Real.pi * t ^ 2)

/-- Whenever `cos(6π t²) = 1`, `t` is a global (and therefore local) minimum of the oscillatory
term `multimodalOsc1D`. -/
theorem isLocalMin_multimodalOsc1D_of_cos_eq_one {t : ℝ}
    (hcos : Real.cos (6 * Real.pi * t ^ 2) = 1) :
    IsLocalMin multimodalOsc1D t := by
  have hmin : IsMinOn multimodalOsc1D Set.univ t := by
    intro s _
    change multimodalOsc1D t ≤ multimodalOsc1D s
    simp only [multimodalOsc1D, hcos, neg_le_neg_iff]
    exact Real.cos_le_one _
  exact hmin.isLocalMin Filter.univ_mem

/-- Whenever `cos(6π t²) = -1`, `t` is a global (and therefore local) maximum of the oscillatory
term `multimodalOsc1D`. -/
theorem isLocalMax_multimodalOsc1D_of_cos_eq_neg_one {t : ℝ}
    (hcos : Real.cos (6 * Real.pi * t ^ 2) = -1) :
    IsLocalMax multimodalOsc1D t := by
  have hmax : IsMaxOn multimodalOsc1D Set.univ t := by
    intro s _
    change multimodalOsc1D s ≤ multimodalOsc1D t
    simp only [multimodalOsc1D, hcos, neg_neg]
    have hge : -1 ≤ Real.cos (6 * Real.pi * s ^ 2) := Real.neg_one_le_cos _
    linarith
  exact hmax.isLocalMax Filter.univ_mem

/-- Each point `t ∈ {±1/√3, ±√(2/3), ±1}` satisfies `cos(6π t²) = 1` and `sin(6π t²) = 0`, and is
therefore a local minimum of the oscillatory part `multimodalOsc1D`. -/
theorem isLocalMin_multimodalOsc1D_listed {t : ℝ}
    (ht : t = 1 / Real.sqrt 3 ∨ t = -1 / Real.sqrt 3 ∨
      t = Real.sqrt (2 / 3) ∨ t = -Real.sqrt (2 / 3) ∨
      t = 1 ∨ t = -1) :
    Real.cos (6 * Real.pi * t ^ 2) = 1 ∧
      Real.sin (6 * Real.pi * t ^ 2) = 0 ∧
      IsLocalMin multimodalOsc1D t := by
  have harg : ∃ k : ℕ, 6 * Real.pi * t ^ 2 = (k : ℝ) * (2 * Real.pi) := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [div_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨1, by rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨2, by rw [Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨2, by rw [neg_sq, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨3, by push_cast; ring⟩
    · exact ⟨3, by push_cast; ring⟩
  rcases harg with ⟨k, hk⟩
  have hcos : Real.cos (6 * Real.pi * t ^ 2) = 1 := by
    rw [hk, Real.cos_nat_mul_two_pi]
  have hsin : Real.sin (6 * Real.pi * t ^ 2) = 0 := by
    rw [hk]
    have : (k : ℝ) * (2 * Real.pi) = (2 * k : ℕ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  exact ⟨hcos, hsin, isLocalMin_multimodalOsc1D_of_cos_eq_one hcos⟩

/-- Each point `t ∈ {±1/√6, ±1/√2, ±√(5/6)}` satisfies `cos(6π t²) = -1` and `sin(6π t²) = 0`,
and is therefore a local maximum of the oscillatory part `multimodalOsc1D`. -/
theorem isLocalMax_multimodalOsc1D_listed {t : ℝ}
    (ht : t = 1 / Real.sqrt 6 ∨ t = -1 / Real.sqrt 6 ∨
      t = 1 / Real.sqrt 2 ∨ t = -1 / Real.sqrt 2 ∨
      t = Real.sqrt (5 / 6) ∨ t = -Real.sqrt (5 / 6)) :
    Real.cos (6 * Real.pi * t ^ 2) = -1 ∧
      Real.sin (6 * Real.pi * t ^ 2) = 0 ∧
      IsLocalMax multimodalOsc1D t := by
  have harg : ∃ k : ℕ, 6 * Real.pi * t ^ 2 = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [div_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨0, by rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨1, by rw [div_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨1, by rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨2, by rw [Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
    · exact ⟨2, by rw [neg_sq, Real.sq_sqrt (by norm_num)]; push_cast; ring⟩
  rcases harg with ⟨k, hk⟩
  have hcos : Real.cos (6 * Real.pi * t ^ 2) = -1 := by
    rw [hk, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hsin : Real.sin (6 * Real.pi * t ^ 2) = 0 := by
    rw [hk, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  exact ⟨hcos, hsin, isLocalMax_multimodalOsc1D_of_cos_eq_neg_one hcos⟩

/-- At any nonzero point `t ≠ 0` where `sin(6π t²) = 0`, `g'(t) = 2t ≠ 0`, so `t` is neither a
local minimum nor a local maximum of `g(t) = t² - cos(6π t²)`. -/
theorem not_isLocalExtr_multimodalCoord1D_of_sin_eq_zero {t : ℝ} (ht : t ≠ 0)
    (hsin : Real.sin (6 * Real.pi * t ^ 2) = 0) :
    deriv multimodalCoord1D t = 2 * t ∧
      ¬ IsLocalMin multimodalCoord1D t ∧
      ¬ IsLocalMax multimodalCoord1D t := by
  have hderiv : deriv multimodalCoord1D t = 2 * t := by
    rw [deriv_multimodalCoord1D, hsin]
    ring
  have hne : deriv multimodalCoord1D t ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero two_ne_zero ht
  refine ⟨hderiv, ?_, ?_⟩
  · intro hmin
    exact hne hmin.deriv_eq_zero
  · intro hmax
    exact hne hmax.deriv_eq_zero

/-- None of the ten interior points `t ∈ {±1/√3, ±√(2/3), ±1/√6, ±1/√2, ±√(5/6)}` is a local
minimum or local maximum of `multimodalCoord1D`. -/
theorem not_isLocalExtr_multimodalCoord1D_listed_interior {t : ℝ}
    (ht : t = 1 / Real.sqrt 3 ∨ t = -1 / Real.sqrt 3 ∨
      t = Real.sqrt (2 / 3) ∨ t = -Real.sqrt (2 / 3) ∨
      t = 1 / Real.sqrt 6 ∨ t = -1 / Real.sqrt 6 ∨
      t = 1 / Real.sqrt 2 ∨ t = -1 / Real.sqrt 2 ∨
      t = Real.sqrt (5 / 6) ∨ t = -Real.sqrt (5 / 6)) :
    deriv multimodalCoord1D t = 2 * t ∧
      ¬ IsLocalMin multimodalCoord1D t ∧
      ¬ IsLocalMax multimodalCoord1D t := by
  have hne : t ≠ 0 := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · positivity
    · exact div_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    · positivity
    · exact neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    · positivity
    · exact div_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    · positivity
    · exact div_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    · positivity
    · exact neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hsin : Real.sin (6 * Real.pi * t ^ 2) = 0 := by
    rcases ht with h | h | h | h | h | h | h | h | h | h
    · exact (isLocalMin_multimodalOsc1D_listed (Or.inl h)).2.1
    · exact (isLocalMin_multimodalOsc1D_listed (Or.inr (Or.inl h))).2.1
    · exact (isLocalMin_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inl h)))).2.1
    · exact (isLocalMin_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inr (Or.inl h))))).2.1
    · exact (isLocalMax_multimodalOsc1D_listed (Or.inl h)).2.1
    · exact (isLocalMax_multimodalOsc1D_listed (Or.inr (Or.inl h))).2.1
    · exact (isLocalMax_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inl h)))).2.1
    · exact (isLocalMax_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inr (Or.inl h))))).2.1
    · exact (isLocalMax_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))).2.1
    · exact (isLocalMax_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))).2.1
  exact not_isLocalExtr_multimodalCoord1D_of_sin_eq_zero hne hsin

/-- At the right boundary endpoint `t = 1` of `[-1, 1]`, `g'(1) = 2 > 0`, so `t = 1` is not a
constrained local minimum of `multimodalCoord1D` on `[-1, 1]`. -/
theorem not_isLocalMinOn_multimodalCoord1D_Icc_one :
    deriv multimodalCoord1D 1 = 2 ∧
      ¬ IsLocalMinOn multimodalCoord1D (Set.Icc (-1 : ℝ) 1) 1 := by
  have hsin :=
    (isLocalMin_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1
  have hderiv : deriv multimodalCoord1D 1 = 2 := by
    rw [deriv_multimodalCoord1D, hsin]
    ring
  refine ⟨hderiv, ?_⟩
  intro hmin
  have hhd : HasDerivAt multimodalCoord1D 2 1 := by
    have h0 := hasDerivAt_multimodalCoord1D 1
    rwa [← hderiv, deriv_multimodalCoord1D]
  have htan : (-1 : ℝ) ∈ posTangentConeAt (Set.Icc (-1 : ℝ) 1) 1 := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [add_neg_cancel]
    exact (convex_Icc (-1 : ℝ) 1).segment_subset
      (by simp) (by simp)
  have hnonneg := hmin.hasFDerivWithinAt_nonneg hhd.hasFDerivAt.hasFDerivWithinAt htan
  change 0 ≤ (-1 : ℝ) * 2 at hnonneg
  linarith

/-- At the left boundary endpoint `t = -1` of `[-1, 1]`, `g'(-1) = -2 < 0`, so `t = -1` is not a
constrained local minimum of `multimodalCoord1D` on `[-1, 1]`. -/
theorem not_isLocalMinOn_multimodalCoord1D_Icc_neg_one :
    deriv multimodalCoord1D (-1) = -2 ∧
      ¬ IsLocalMinOn multimodalCoord1D (Set.Icc (-1 : ℝ) 1) (-1) := by
  have hsin :=
    (isLocalMin_multimodalOsc1D_listed (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2.1
  have hderiv : deriv multimodalCoord1D (-1) = -2 := by
    rw [deriv_multimodalCoord1D, hsin]
    ring
  refine ⟨hderiv, ?_⟩
  intro hmin
  have hhd : HasDerivAt multimodalCoord1D (-2) (-1) := by
    have h0 := hasDerivAt_multimodalCoord1D (-1)
    rwa [← hderiv, deriv_multimodalCoord1D]
  have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (-1 : ℝ) 1) (-1) := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [neg_add_cancel]
    exact (convex_Icc (-1 : ℝ) 1).segment_subset
      (by simp) (by simp)
  have hnonneg := hmin.hasFDerivWithinAt_nonneg hhd.hasFDerivAt.hasFDerivWithinAt htan
  change 0 ≤ (1 : ℝ) * (-2) at hnonneg
  linarith

/-- Exact stationary-point classification for `g(t) = t² - cos(6π t²)`:
`g'(t) = 0` if and only if `t = 0` or `sin(6π t²) = -1/(6π)`. -/
theorem deriv_multimodalCoord1D_eq_zero_iff (t : ℝ) :
    deriv multimodalCoord1D t = 0 ↔
      t = 0 ∨ Real.sin (6 * Real.pi * t ^ 2) = -(1 / (6 * Real.pi)) := by
  rw [deriv_multimodalCoord1D]
  have hpi : 6 * Real.pi ≠ 0 := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h2t | hsin
    · left
      linarith
    · right
      apply eq_of_sub_eq_zero
      have : 1 + 6 * Real.pi * Real.sin (6 * Real.pi * t ^ 2) =
          6 * Real.pi * (Real.sin (6 * Real.pi * t ^ 2) - -(1 / (6 * Real.pi))) := by
        field_simp [hpi]
        ring
      rw [this] at hsin
      exact (mul_eq_zero.mp hsin).resolve_left hpi
  · rintro (rfl | hsin)
    · ring
    · rw [hsin]
      field_simp [hpi]
      ring

/-- Second derivative of the one-dimensional multimodal function `g(t) = t² - cos(6π t²)`:
`g''(t) = 2(1 + 6π sin(6π t²)) + 144 π² t² cos(6π t²)`. -/
theorem hasDerivAt_deriv_multimodalCoord1D (t : ℝ) :
    HasDerivAt (deriv multimodalCoord1D)
      (2 * (1 + 6 * Real.pi * Real.sin (6 * Real.pi * t ^ 2)) +
        144 * Real.pi ^ 2 * t ^ 2 * Real.cos (6 * Real.pi * t ^ 2)) t := by
  have hfun : deriv multimodalCoord1D =
      fun s : ℝ ↦ 2 * s * (1 + 6 * Real.pi * Real.sin (6 * Real.pi * s ^ 2)) := by
    ext s
    exact deriv_multimodalCoord1D s
  rw [hfun]
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have harg : HasDerivAt (fun s : ℝ ↦ 6 * Real.pi * s ^ 2) (6 * Real.pi * (2 * t)) t :=
    hsq.const_mul (6 * Real.pi)
  have hsin : HasDerivAt (fun s : ℝ ↦ 1 + 6 * Real.pi * Real.sin (6 * Real.pi * s ^ 2))
      (6 * Real.pi * (Real.cos (6 * Real.pi * t ^ 2) * (6 * Real.pi * (2 * t)))) t :=
    (harg.sin.const_mul (6 * Real.pi)).const_add 1
  refine (h2t.mul hsin).congr_deriv ?_
  ring

/-- Closed-form second derivative `deriv (deriv multimodalCoord1D) t`. -/
theorem deriv_deriv_multimodalCoord1D (t : ℝ) :
    deriv (deriv multimodalCoord1D) t =
      2 * (1 + 6 * Real.pi * Real.sin (6 * Real.pi * t ^ 2)) +
        144 * Real.pi ^ 2 * t ^ 2 * Real.cos (6 * Real.pi * t ^ 2) :=
  (hasDerivAt_deriv_multimodalCoord1D t).deriv

/-- Squared coordinate locations `t² = (2kπ - arcsin(1/(6π))) / (6π)` (`k ∈ {1, 2, 3}`) of the six
shifted non-global interior local minima of `g(t) = t² - cos(6π t²)` on `(-1, 1)`. -/
noncomputable def shiftedLocalMinSq (k : ℕ) : ℝ :=
  (2 * (k : ℝ) * Real.pi - Real.arcsin (1 / (6 * Real.pi))) / (6 * Real.pi)

/-- Squared coordinate locations `t² = ((2k - 1)π + arcsin(1/(6π))) / (6π)` (`k ∈ {1, 2, 3}`) of
the six shifted interior local maxima of `g(t) = t² - cos(6π t²)` on `(-1, 1)`. -/
noncomputable def shiftedLocalMaxSq (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) - 1) * Real.pi + Real.arcsin (1 / (6 * Real.pi))) / (6 * Real.pi)

/-- Bounds on `arcsin(1/(6π))` used to locate the shifted interior critical points. -/
private theorem arcsin_one_div_six_pi_bounds :
    0 < Real.arcsin (1 / (6 * Real.pi)) ∧
      Real.arcsin (1 / (6 * Real.pi)) < Real.pi / 2 ∧
      Real.sin (Real.arcsin (1 / (6 * Real.pi))) = 1 / (6 * Real.pi) ∧
      0 < Real.cos (Real.arcsin (1 / (6 * Real.pi))) := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpos : (0 : ℝ) < 1 / (6 * Real.pi) := by positivity
  have hlt1 : 1 / (6 * Real.pi) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have harc_pos : 0 < Real.arcsin (1 / (6 * Real.pi)) :=
    Real.arcsin_pos.mpr hpos
  have harc_lt : Real.arcsin (1 / (6 * Real.pi)) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr hlt1
  have hsin : Real.sin (Real.arcsin (1 / (6 * Real.pi))) = 1 / (6 * Real.pi) :=
    Real.sin_arcsin (by linarith) (le_of_lt hlt1)
  have hcos : 0 < Real.cos (Real.arcsin (1 / (6 * Real.pi))) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith)
  exact ⟨harc_pos, harc_lt, hsin, hcos⟩

/-- For `k ∈ {1, 2, 3}` and `t = ±√(shiftedLocalMinSq k)`, `t` lies strictly inside `(-1, 1)`,
satisfies `g'(t) = 0`, and has strictly positive second derivative `g''(t) > 0`. -/
theorem shiftedLocalMin_properties {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    {t : ℝ} (ht : t = Real.sqrt (shiftedLocalMinSq k) ∨ t = -Real.sqrt (shiftedLocalMinSq k)) :
    t ∈ Set.Ioo (-1 : ℝ) 1 ∧
      deriv multimodalCoord1D t = 0 ∧
      0 < deriv (deriv multimodalCoord1D) t := by
  rcases arcsin_one_div_six_pi_bounds with ⟨harc_pos, harc_lt, hsin_arc, hcos_arc⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_bounds : (1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 3 := by
    rcases hk with rfl | rfl | rfl <;> norm_num
  have hsq_pos : 0 < shiftedLocalMinSq k := by
    unfold shiftedLocalMinSq
    refine div_pos ?_ (by positivity)
    nlinarith [hk_bounds.1]
  have hsq_lt : shiftedLocalMinSq k < 1 := by
    unfold shiftedLocalMinSq
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hk_bounds.2]
  have htsq : t ^ 2 = shiftedLocalMinSq k := by
    rcases ht with rfl | rfl
    · exact Real.sq_sqrt (le_of_lt hsq_pos)
    · rw [neg_sq, Real.sq_sqrt (le_of_lt hsq_pos)]
  have hmem : t ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt]
    have habs : |t| = Real.sqrt (shiftedLocalMinSq k) := by
      rw [← Real.sqrt_sq_eq_abs, htsq]
    rw [habs, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hsq_pos) hsq_lt
  have harg : 6 * Real.pi * t ^ 2 =
      -Real.arcsin (1 / (6 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by
    rw [htsq, shiftedLocalMinSq]
    have h6pi : 6 * Real.pi ≠ 0 := by positivity
    field_simp [h6pi]
    ring
  have hsin_val : Real.sin (6 * Real.pi * t ^ 2) = -(1 / (6 * Real.pi)) := by
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg, hsin_arc]
  have hcos_val : Real.cos (6 * Real.pi * t ^ 2) =
      Real.cos (Real.arcsin (1 / (6 * Real.pi))) := by
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hderiv1 : deriv multimodalCoord1D t = 0 :=
    (deriv_multimodalCoord1D_eq_zero_iff t).mpr (Or.inr hsin_val)
  have hderiv2 : 0 < deriv (deriv multimodalCoord1D) t := by
    rw [deriv_deriv_multimodalCoord1D, hsin_val, hcos_val, htsq]
    have hzero : 2 * (1 + 6 * Real.pi * -(1 / (6 * Real.pi))) = 0 := by
      have h6pi : 6 * Real.pi ≠ 0 := by positivity
      field_simp [h6pi]
      ring
    rw [hzero, zero_add]
    positivity
  exact ⟨hmem, hderiv1, hderiv2⟩

/-- For `k ∈ {1, 2, 3}` and `t = ±√(shiftedLocalMaxSq k)`, `t` lies strictly inside `(-1, 1)`,
satisfies `g'(t) = 0`, and has strictly negative second derivative `g''(t) < 0`. -/
theorem shiftedLocalMax_properties {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    {t : ℝ} (ht : t = Real.sqrt (shiftedLocalMaxSq k) ∨ t = -Real.sqrt (shiftedLocalMaxSq k)) :
    t ∈ Set.Ioo (-1 : ℝ) 1 ∧
      deriv multimodalCoord1D t = 0 ∧
      deriv (deriv multimodalCoord1D) t < 0 := by
  rcases arcsin_one_div_six_pi_bounds with ⟨harc_pos, harc_lt, hsin_arc, hcos_arc⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_bounds : (1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 3 := by
    rcases hk with rfl | rfl | rfl <;> norm_num
  have hsq_pos : 0 < shiftedLocalMaxSq k := by
    unfold shiftedLocalMaxSq
    refine div_pos ?_ (by positivity)
    nlinarith [hk_bounds.1]
  have hsq_lt : shiftedLocalMaxSq k < 1 := by
    unfold shiftedLocalMaxSq
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hk_bounds.2]
  have htsq : t ^ 2 = shiftedLocalMaxSq k := by
    rcases ht with rfl | rfl
    · exact Real.sq_sqrt (le_of_lt hsq_pos)
    · rw [neg_sq, Real.sq_sqrt (le_of_lt hsq_pos)]
  have hmem : t ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt]
    have habs : |t| = Real.sqrt (shiftedLocalMaxSq k) := by
      rw [← Real.sqrt_sq_eq_abs, htsq]
    rw [habs, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hsq_pos) hsq_lt
  have harg : 6 * Real.pi * t ^ 2 =
      (Real.arcsin (1 / (6 * Real.pi)) + Real.pi) + ((k - 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rcases hk with rfl | rfl | rfl <;> norm_num
    rw [hk_sub, htsq, shiftedLocalMaxSq]
    have h6pi : 6 * Real.pi ≠ 0 := by positivity
    field_simp [h6pi]
    ring
  have hsin_val : Real.sin (6 * Real.pi * t ^ 2) = -(1 / (6 * Real.pi)) := by
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, hsin_arc]
  have hcos_val : Real.cos (6 * Real.pi * t ^ 2) =
      -Real.cos (Real.arcsin (1 / (6 * Real.pi))) := by
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hderiv1 : deriv multimodalCoord1D t = 0 :=
    (deriv_multimodalCoord1D_eq_zero_iff t).mpr (Or.inr hsin_val)
  have hderiv2 : deriv (deriv multimodalCoord1D) t < 0 := by
    rw [deriv_deriv_multimodalCoord1D, hsin_val, hcos_val, htsq]
    have hzero : 2 * (1 + 6 * Real.pi * -(1 / (6 * Real.pi))) = 0 := by
      have h6pi : 6 * Real.pi ≠ 0 := by positivity
      field_simp [h6pi]
      ring
    rw [hzero, zero_add]
    have hpos : 0 < 144 * Real.pi ^ 2 * shiftedLocalMaxSq k *
        Real.cos (Real.arcsin (1 / (6 * Real.pi))) := by positivity
    linarith
  exact ⟨hmem, hderiv1, hderiv2⟩

/-- Three-phase inverse-temperature annealing schedule `1 / β_k`. -/
noncomputable def annealingInvBeta (h : ℝ) (k : ℕ) : ℝ :=
  if k < 35000 then
    2 / Real.log (3 + 2 * h * (k : ℝ))
  else if k < 39000 then
    2 / (Real.log (3 + 2 * h * (k : ℝ))) ^ 4
  else
    0

/-- Elementary proof that `exp 1 < 3`, used to show `log(3 + 2hk) > 1` for `h ≥ 0`. -/
private theorem exp_one_lt_three_aux : Real.exp 1 < 3 := by
  have hbd := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hbd
  have habs := (abs_le.mp hbd).2
  linarith

/-- For `h ≥ 0`, `log(3 + 2hk) > 1`. -/
private theorem one_lt_log_three_add {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    1 < Real.log (3 + 2 * h * (k : ℝ)) := by
  have h3 : (3 : ℝ) ≤ 3 + 2 * h * (k : ℝ) := by
    have : 0 ≤ 2 * h * (k : ℝ) := by positivity
    linarith
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact lt_of_lt_of_le exp_one_lt_three_aux h3

/-- For any non-negative step size `h ≥ 0` and iteration `k`, the inverse temperature
`annealingInvBeta h k` is non-negative. -/
theorem annealingInvBeta_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    0 ≤ annealingInvBeta h k := by
  unfold annealingInvBeta
  have hlog : 0 < Real.log (3 + 2 * h * (k : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_three_add hh k)
  split_ifs
  · positivity
  · positivity
  · rfl

/-- In the third (deterministic refinement) phase `k ≥ 39000`, the noise scale vanishes:
`annealingInvBeta h k = 0`. -/
theorem annealingInvBeta_eq_zero_of_ge (h : ℝ) {k : ℕ} (hk : 39000 ≤ k) :
    annealingInvBeta h k = 0 := by
  unfold annealingInvBeta
  have h1 : ¬ k < 35000 := by omega
  have h2 : ¬ k < 39000 := by omega
  simp [h1, h2]

/-- For `h ≥ 0`, the three-phase annealing schedule `annealingInvBeta h` is monotone decreasing
(`Antitone`) across all iterations `k ∈ ℕ`. -/
theorem antitone_annealingInvBeta {h : ℝ} (hh : 0 ≤ h) :
    Antitone (annealingInvBeta h) := by
  intro j k hjk
  have hjk_real : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  have harg_le : 3 + 2 * h * (j : ℝ) ≤ 3 + 2 * h * (k : ℝ) := by nlinarith
  have hlog_j : 1 < Real.log (3 + 2 * h * (j : ℝ)) := one_lt_log_three_add hh j
  have hlog_k : 1 < Real.log (3 + 2 * h * (k : ℝ)) := one_lt_log_three_add hh k
  have hlog_le : Real.log (3 + 2 * h * (j : ℝ)) ≤ Real.log (3 + 2 * h * (k : ℝ)) :=
    Real.log_le_log (by positivity) harg_le
  have hpow4 : Real.log (3 + 2 * h * (k : ℝ)) ≤ (Real.log (3 + 2 * h * (k : ℝ))) ^ 4 := by
    have hL : 1 ≤ Real.log (3 + 2 * h * (k : ℝ)) := le_of_lt hlog_k
    calc
      Real.log (3 + 2 * h * (k : ℝ)) = Real.log (3 + 2 * h * (k : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log (3 + 2 * h * (k : ℝ))) ^ 4 := pow_le_pow_right₀ hL (by decide)
  by_cases hj1 : j < 35000
  · by_cases hk1 : k < 35000
    · simp only [annealingInvBeta, hj1, hk1, ↓reduceIte]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_le
    · by_cases hk2 : k < 39000
      · simp only [annealingInvBeta, hj1, hk1, hk2, ↓reduceIte]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (le_trans hlog_le hpow4)
      · simp only [annealingInvBeta, hj1, hk1, hk2, ↓reduceIte]
        positivity
  · have hk1 : ¬ k < 35000 := by omega
    by_cases hj2 : j < 39000
    · by_cases hk2 : k < 39000
      · simp only [annealingInvBeta, hj1, hj2, hk1, hk2, ↓reduceIte]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact pow_le_pow_left₀ (by linarith) hlog_le 4
      · simp only [annealingInvBeta, hj1, hj2, hk1, hk2, ↓reduceIte]
        positivity
    · have hk2 : ¬ k < 39000 := by omega
      simp [annealingInvBeta, hj1, hj2, hk1, hk2]

/-- Outer basin escape region `{x ∈ ℝ^d : ∀ i, |x_i| ≤ 1/√2}`. -/
def outerEscapeBasin (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x.ofLp i| ≤ 1 / Real.sqrt 2}

/-- Inner basin escape region `{x ∈ ℝ^d : ∀ i, |x_i| ≤ 1/√6}`. -/
def innerEscapeBasin (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x.ofLp i| ≤ 1 / Real.sqrt 6}

/-- The global minimizer `0 ∈ ℝ^d` belongs to the inner basin escape region `innerEscapeBasin d`. -/
theorem zero_mem_innerEscapeBasin (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ innerEscapeBasin d := by
  intro i
  simp only [PiLp.zero_apply, abs_zero]
  positivity

/-- The inner escape basin `|x_i| ≤ 1/√6` is contained in the outer escape basin
`|x_i| ≤ 1/√2`. -/
theorem innerEscapeBasin_subset_outerEscapeBasin (d : ℕ) :
    innerEscapeBasin d ⊆ outerEscapeBasin d := by
  intro x hx i
  refine le_trans (hx i) ?_
  refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) ?_
  exact Real.sqrt_le_sqrt (by norm_num)

/-- Every point in the outer escape basin `|x_i| ≤ 1/√2` lies strictly inside the open unit box
`(-1, 1)^d`. -/
theorem outerEscapeBasin_subset_openUnitBox {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ outerEscapeBasin d) (i : Fin d) :
    |x.ofLp i| < 1 := by
  refine lt_of_le_of_lt (hx i) ?_
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Papers.arxiv_2510_04582
