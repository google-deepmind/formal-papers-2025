module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18412.LinearizedVP
public import Papers.arxiv_2508_18412.MultiscaleAnalysis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linearized Canceling Controls and Spectral Model Error Bound (Proposition 3.3)

This module formalizes Proposition 3.3 (`main_v1.tex`, lines 667–686) of `arXiv:2508.18412v1`
under standard Lean axioms: exact characterization of self-field-canceling controls $H_{VP}$ and
$H_{\mathrm{mom}}$, the spectral model-error bound comparing them via Proposition 3.1 and
`norm_timeLaplace_spaceFourier_hermiteBasisFn_le`, the closed-loop Vlasov–Poisson perturbation
under $H_{\mathrm{mom}}$, and direct PDE-level corollaries bridging `isLinearizedVPSol` and
`isLinearizedTruncatedKineticSol` to these formulas. Joint non-vacuity witnesses live in
`Papers.arxiv_2508_18412.LinearizedControlWitnesses`.

## Main declarations

- `Papers.arxiv_2508_18412.vp_canceling_control_iff`,
  `Papers.arxiv_2508_18412.vp_canceling_control_of_pde`: Proposition 3.3 characterization of
  $H_{VP}$ (`0616`) and direct PDE derivation from `isLinearizedVPSol`.
- `Papers.arxiv_2508_18412.moment_canceling_control_iff`: Proposition 3.3 characterization of
  $H_{\mathrm{mom}}$ (`0617`).
- `Papers.arxiv_2508_18412.weightedSpatialVelNorm`: $w_v^{-1} L_x^2(I)$ spatial-velocity norm.
- `Papers.arxiv_2508_18412.control_field_diff_eq`,
  `Papers.arxiv_2508_18412.control_field_diff_bound`: Proposition 3.3 norm identity and spectral
  model-error decay bound (`0618`).
- `Papers.arxiv_2508_18412.vp_perturb_with_moment_control`,
  `Papers.arxiv_2508_18412.vp_perturb_with_moment_control_of_pde`: closed-loop linearized
  Vlasov–Poisson perturbation under $H_{\mathrm{mom}}$ (with $\widehat{\mathcal{H}}_{N+1}$
  correcting line 681) and end-to-end PDE derivation from `isLinearizedVPSol` and
  `isLinearizedTruncatedKineticSol`.

## Source correspondence

- Proposition 3.3 (`0616`, `0617`, `0618`, `main_v1.tex:667–686`): `vp_canceling_control_iff`,
  `vp_canceling_control_of_pde`, `moment_canceling_control_iff`, `weightedSpatialVelNorm`,
  `control_field_diff_eq`, `control_field_diff_bound`, `vp_perturb_with_moment_control`,
  `vp_perturb_with_moment_control_of_pde`.

## Formalization Notes

- In Proposition 3.3 (`main_v1.tex:681`), the displayed perturbation under moment control prints
  $\mathcal{L}[\widehat{\mathcal{H}}_N]$ in the numerator; substituting `0617` into
  `eq:vp linearized perturb` yields $\mathcal{L}[\widehat{\mathcal{H}}_{N+1}]$, formalized in
  `vp_perturb_with_moment_control` and `vp_perturb_with_moment_control_of_pde`. Compiling
  counterexamples to the printed $\widehat{\mathcal{H}}_N$ index live in
  `Papers.arxiv_2508_18412.erratum_closed_loop_hermite_index_ne` and
  `Papers.arxiv_2508_18412.erratum_closed_loop_laplace_hermite_index_ne`
  (`Papers/arxiv_2508_18412/EquilibriaAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Filter Topology Real Complex

/-- Proposition 3.3, part 1 (`0616`, `main_v1.tex:670`): under the linearized Vlasov–Poisson
perturbation formula (`eq:vp linearized perturb`), the perturbation matches the free-stream
density $\mathcal{L}[\widehat{\delta\rho}] = \mathcal{L}[\widehat{\delta\rho_F}]$ if and only if
$i\xi\,\mathcal{L}[\widehat{H}_{VP}] = -\mathcal{L}[\widehat{\delta\rho_F}]$. -/
theorem vp_canceling_control_iff {I : Set ℝ} {ξ : ℝ} {s : ℂ}
    {δρ δρF HVP : ℝ → ℝ → ℝ} {μ : ℝ → ℝ}
    (hvp :
      timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρ x t : ℂ)) ξ) s =
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s -
          (Complex.I * ξ *
              timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s +
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s) /
            (1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s) *
            timeLaplace (fun t ↦ hatUKernel μ ξ t) s)
    (h1U : 1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s ≠ 0)
    (hU : timeLaplace (fun t ↦ hatUKernel μ ξ t) s ≠ 0) :
    timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρ x t : ℂ)) ξ) s =
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s ↔
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s := by
  rw [hvp]
  constructor
  · intro h
    have hfrac : (Complex.I * ξ *
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s +
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s) /
        (1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s) *
        timeLaplace (fun t ↦ hatUKernel μ ξ t) s = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp hfrac with hnum | hU0
    · rw [div_eq_zero_iff] at hnum
      rcases hnum with hadd | h1U0
      · exact eq_neg_of_add_eq_zero_left hadd
      · exact absurd h1U0 h1U
    · exact absurd hU0 hU
  · intro h
    rw [h, neg_add_cancel, zero_div, zero_mul, sub_zero]

/-- Proposition 3.3, part 2 (`0617`, `main_v1.tex:671`): under the linearized truncated kinetic
perturbation formula (`eq:truncated kinetic linearized perturb`),
$\mathcal{L}[\widehat{\delta\rho}_N] = \mathcal{L}[\widehat{\delta\rho_F}]$ if and only if
$i\xi\,\mathcal{L}[\widehat{H}_{\mathrm{mom}}] = -\mathcal{L}[\widehat{\delta\rho_F}]
+ \frac{i\xi\sqrt{N+1}}{\mathcal{L}[\widehat{U}_{N-1}]}
\mathcal{L}[\widehat{m_N^N}]\mathcal{L}[\widehat{\mathcal{H}}_{N+1}]$. -/
theorem moment_canceling_control_iff {N : ℕ} {I : Set ℝ} {ξ : ℝ} {s : ℂ}
    {δρN δρF Hmom mN : ℝ → ℝ → ℝ} {mbar : ℕ → ℝ}
    (htrunc :
      timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρN x t : ℂ)) ξ) s =
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s -
          (Complex.I * ξ *
              timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s +
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s) /
            (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s +
          (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s /
            (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s)) *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s)
    (h1U : 1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s ≠ 0)
    (hU : timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s ≠ 0) :
    timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρN x t : ℂ)) ξ) s =
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s ↔
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s +
          (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s := by
  rw [htrunc]
  constructor
  · intro h
    have hsub :
        (Complex.I * ξ *
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s +
          timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s) /
          (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s =
        (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) *
          timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s /
          (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s)) *
          timeLaplace
            (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s := by
      linear_combination -h
    have hmul := congrArg (fun w ↦
      (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) * w) hsub
    field_simp [h1U] at hmul
    have hdiv := congrArg (fun w ↦
      w / timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) hmul
    rw [mul_div_cancel_left₀ _ hU] at hdiv
    calc
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s
          = (Complex.I * ξ *
              timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s +
              timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s) -
              timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s := by ring
      _ = _ := by rw [hdiv]; ring
  · intro h
    rw [h]
    field_simp [h1U, hU]
    ring

/-- Weighted spatial-velocity norm
$\|g\|_{w_v^{-1} L_x^2(I)} = \bigl(\int_I \|g(x, \cdot)\|_{w_v^{-1}}^2\,dx\bigr)^{1/2}$
(`main_v1.tex:152, 675`). -/
noncomputable def weightedSpatialVelNorm (I : Set ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in I, weightedVelNormSq (g x))

theorem weightedSpatialVelNorm_def (I : Set ℝ) (g : ℝ → ℝ → ℝ) :
    weightedSpatialVelNorm I g = Real.sqrt (∫ x in I, weightedVelNormSq (g x)) := by
  unfold weightedSpatialVelNorm; rfl

theorem weightedSpatialVelNorm_nonneg (I : Set ℝ) (g : ℝ → ℝ → ℝ) :
    0 ≤ weightedSpatialVelNorm I g :=
  Real.sqrt_nonneg _

private lemma integrableOn_abs_of_sq {I : Set ℝ} (hI_fin : volume I ≠ ⊤) {h : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict I))
    (hh_sq : IntegrableOn (fun x ↦ h x ^ 2) I) : IntegrableOn (fun x ↦ |h x|) I := by
  refine ((integrableOn_const hI_fin (C := (1 : ℝ))).add hh_sq).mono'
    (continuous_abs.comp_aestronglyMeasurable hh_meas) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_abs, ← sq_abs (h x)]
  nlinarith [sq_nonneg (|h x| - 1 / 2)]

private lemma sq_setIntegral_abs_le {I : Set ℝ} (hI_fin : volume I ≠ ⊤) {h : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict I))
    (hh_sq : IntegrableOn (fun x ↦ h x ^ 2) I) :
    (∫ x in I, |h x|) ^ 2 ≤ volume.real I * ∫ x in I, h x ^ 2 := by
  have hh_abs_int := integrableOn_abs_of_sq hI_fin hh_meas hh_sq
  let M : ℝ := volume.real I
  let A : ℝ := ∫ x in I, h x ^ 2
  let B : ℝ := ∫ x in I, |h x|
  have hM : 0 ≤ M := measureReal_nonneg
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hvol0 : volume I = 0 :=
      ((ENNReal.toReal_eq_zero_iff (volume I)).mp hM0.symm).resolve_right hI_fin
    have hrestrict : volume.restrict I = 0 := Measure.restrict_eq_zero.mpr hvol0
    have hB0 : B = 0 := by simp [B, hrestrict]
    change B ^ 2 ≤ M * A
    rw [hB0, ← hM0]; norm_num
  · have h1_int : IntegrableOn (fun x ↦ M ^ 2 * h x ^ 2 - 2 * M * B * |h x|) I :=
      (hh_sq.const_mul _).sub (hh_abs_int.const_mul _)
    have hq_nonneg : 0 ≤ ∫ x in I, (M * |h x| - B) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hq_eval : ∫ x in I, (M * |h x| - B) ^ 2 = M * (M * A - B ^ 2) := by
      have hrew : (fun x : ℝ ↦ (M * |h x| - B) ^ 2) =
          fun x : ℝ ↦ M ^ 2 * h x ^ 2 - 2 * M * B * |h x| + B ^ 2 := by
        ext x; rw [sub_sq, mul_pow, sq_abs]; ring
      rw [hrew, integral_add h1_int (integrableOn_const hI_fin),
        integral_sub (hh_sq.const_mul _) (hh_abs_int.const_mul _),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
      change M ^ 2 * A - 2 * M * B * B + M * B ^ 2 = M * (M * A - B ^ 2)
      ring
    rw [hq_eval] at hq_nonneg
    nlinarith

/-- Proposition 3.3, part 3a (exact norm identity in `0618`, `main_v1.tex:675`):
$\|\mathcal{L}[\widehat{H}_{\mathrm{mom}}] - \mathcal{L}[\widehat{H}_{VP}]\|
= \bigl\|\frac{\mathcal{L}[\widehat{\mathcal{H}}_{N+1}]}{\mathcal{L}[\widehat{U}_{N-1}]}
\sqrt{N+1}\,\mathcal{L}[\widehat{m_N^N}]\bigr\|$. -/
theorem control_field_diff_eq {N : ℕ} {I : Set ℝ} {ξ : ℝ} (hξ : ξ ≠ 0) {s : ℂ}
    {δρF HVP Hmom mN : ℝ → ℝ → ℝ} {mbar : ℕ → ℝ}
    (hvp_ctrl :
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s)
    (hmom_ctrl :
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s +
          (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s) :
    ‖timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s -
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s‖ =
      ‖(timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s /
          timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          Real.sqrt ((N : ℝ) + 1) *
          timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s‖ := by
  have hiξ : (Complex.I * (ξ : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  have hsub : Complex.I * ξ *
      (timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s -
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s) =
      (Complex.I * ξ) *
        ((timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s /
          timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          Real.sqrt ((N : ℝ) + 1) *
          timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s) := by
    calc
      _ = Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s -
            Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s := by
          ring
      _ = _ := by rw [hmom_ctrl, hvp_ctrl]; ring
  rw [mul_left_cancel₀ hiξ hsub]

/-- Proposition 3.3, part 3b (`0618`, `main_v1.tex:675`): spectral decay bound on the difference
between moment-based and kinetic canceling controls, derived from
`hermiteMoment_truncatedDist_eq`, `hermiteMoment_sq_le_pow`, spatial Cauchy–Schwarz over $I$,
`norm_timeLaplace_spaceFourier_hermiteBasisFn_le`, and the uniform lower bound $c_0$ on
$|\mathcal{L}[\widehat{U}_{N-1}]|$. -/
theorem control_field_diff_bound {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N)
    {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_fin : volume I ≠ ⊤)
    {ξ : ℝ} (hξ : ξ ≠ 0) {s : ℂ} (hs : 0 < s.re) {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    {μ : ℝ → ℝ} {mbar : ℕ → ℝ} {mN : ℕ → ℝ → ℝ → ℝ} {δρF HVP Hmom : ℝ → ℝ → ℝ}
    (hvp_ctrl :
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s)
    (hmom_ctrl :
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s +
          (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN N x t : ℂ)) ξ) s *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s)
    (hc₀_le : c₀ ≤ ‖timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s‖)
    (hμ_int : Integrable (fun v ↦ μ v * normProbHermite N v) volume)
    (hmbar_N : mbar N = hermiteMoment N μ)
    (hdiff : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < k,
      Differentiable ℝ (iterLadderOp j
        (fun v ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)))
    (hint₀ : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp j
        (fun u ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite (N - j) v) volume)
    (hint₁ : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < k,
      Integrable (fun v ↦ iterLadderOp (j + 1)
        (fun u ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite (N - (j + 1)) v) volume)
    (htop : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j
        (fun u ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite (N - (j + 1)) v) atTop (𝓝 0))
    (hbot : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < k,
      Tendsto (fun v ↦ iterLadderOp j
        (fun u ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite (N - (j + 1)) v) atBot (𝓝 0))
    (hAk_meas : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I,
      AEStronglyMeasurable (iterLadderOp k
        (fun v ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) volume)
    (hAk_int : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I,
      Integrable (fun v ↦ iterLadderOp k
        (fun u ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v ^ 2 *
          invGaussianWeight v) volume)
    (hmN_x_meas : ∀ t ∈ Set.Ioi (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ mN N x t) (volume.restrict I))
    (hmN_x_sq : ∀ t ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun x ↦ mN N x t ^ 2) I)
    (hAk_x_int : ∀ t ∈ Set.Ioi (0 : ℝ),
      IntegrableOn (fun x ↦ weightedVelNormSq (iterLadderOp k
        (fun v ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v))) I)
    (hrhs_t_int : IntegrableOn (fun t ↦ Real.exp (-s.re * t) *
      weightedSpatialVelNorm I (fun x ↦ iterLadderOp k
        (fun v ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)))
      (Set.Ioi 0)) :
    ‖timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s -
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) ξ) s‖ ≤
      ((2 * Real.pi) ^ ((1 : ℝ) / 4) / (c₀ * s.re) *
          Real.sqrt (volume.real I) * (k : ℝ) ^ ((k : ℝ) / 2)) *
        (Real.sqrt ((N : ℝ) + 1) / (N : ℝ) ^ ((k : ℝ) / 2)) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s.re * t) *
          weightedSpatialVelNorm I (fun x ↦ iterLadderOp k
            (fun v ↦ truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) := by
  let fN : ℝ → ℝ → ℝ → ℝ := fun x v t ↦
    truncatedDist N μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v
  let C_spec : ℝ := Real.sqrt (volume.real I) * (k : ℝ) ^ ((k : ℝ) / 2) / (N : ℝ) ^ ((k : ℝ) / 2)
  have hC_spec_nn : 0 ≤ C_spec := by positivity
  have hmN_spatial_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖spaceFourierOn I (fun x ↦ (mN N x t : ℂ)) ξ‖ ≤
        C_spec * weightedSpatialVelNorm I (fun x ↦ iterLadderOp k (fun v ↦ fN x v t)) := by
    intro t ht
    have hsf_le : ‖spaceFourierOn I (fun x ↦ (mN N x t : ℂ)) ξ‖ ≤ ∫ x in I, |mN N x t| := by
      rw [spaceFourierOn_def]
      refine norm_integral_le_of_norm_le
        (integrableOn_abs_of_sq hI_fin (hmN_x_meas t ht) (hmN_x_sq t ht))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑x)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, harg, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hcs := sq_setIntegral_abs_le hI_fin (hmN_x_meas t ht) (hmN_x_sq t ht)
    have hpt_sq : ∀ x ∈ I, mN N x t ^ 2 ≤
        (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
          weightedVelNormSq (iterLadderOp k (fun v ↦ fN x v t)) := by
      intro x hx
      have hproj : hermiteMoment N (fun v ↦ fN x v t) = mN N x t :=
        hermiteMoment_truncatedDist_eq (le_refl N) hμ_int hmbar_N
      rw [← hproj]
      exact hermiteMoment_sq_le_pow hN hk (hdiff t ht x hx) (hint₀ t ht x hx)
        (hint₁ t ht x hx) (htop t ht x hx) (hbot t ht x hx) (hAk_meas t ht x hx)
        (hAk_int t ht x hx)
    have hint_sq_le : ∫ x in I, mN N x t ^ 2 ≤
        (k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
          ∫ x in I, weightedVelNormSq (iterLadderOp k (fun v ↦ fN x v t)) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hmN_x_sq t ht) ((hAk_x_int t ht).const_mul _) ?_
      exact (ae_restrict_mem hI_meas).mono hpt_sq
    have hcs_sqrt : ∫ x in I, |mN N x t| ≤
        Real.sqrt (volume.real I) * Real.sqrt (∫ x in I, mN N x t ^ 2) := by
      have h1 : ∫ x in I, |mN N x t| ≤ Real.sqrt (volume.real I * ∫ x in I, mN N x t ^ 2) :=
        Real.le_sqrt_of_sq_le hcs
      rwa [Real.sqrt_mul measureReal_nonneg] at h1
    have hpow_sqrt :
        Real.sqrt ((k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
          ∫ x in I, weightedVelNormSq (iterLadderOp k (fun v ↦ fN x v t))) =
        ((k : ℝ) ^ ((k : ℝ) / 2) / (N : ℝ) ^ ((k : ℝ) / 2)) *
          weightedSpatialVelNorm I (fun x ↦ iterLadderOp k (fun v ↦ fN x v t)) := by
      have hk_sq : Real.sqrt ((k : ℝ) ^ k) = (k : ℝ) ^ ((k : ℝ) / 2) := by
        rcases Nat.eq_zero_or_pos k with rfl | _
        · simp
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
          congr 1; ring
      have hN_sq : Real.sqrt ((N : ℝ) ^ (-(k : ℤ))) = ((N : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
        have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hN0.le,
          ← Real.rpow_neg hN0.le]
        congr 1; push_cast; ring
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hk_sq, hN_sq,
        weightedSpatialVelNorm_def]
      ring
    calc
      ‖spaceFourierOn I (fun x ↦ (mN N x t : ℂ)) ξ‖ ≤ ∫ x in I, |mN N x t| := hsf_le
      _ ≤ Real.sqrt (volume.real I) * Real.sqrt (∫ x in I, mN N x t ^ 2) := hcs_sqrt
      _ ≤ Real.sqrt (volume.real I) *
            Real.sqrt ((k : ℝ) ^ k * (N : ℝ) ^ (-(k : ℤ)) *
              ∫ x in I, weightedVelNormSq (iterLadderOp k (fun v ↦ fN x v t))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_sq_le) (Real.sqrt_nonneg _)
      _ = _ := by rw [hpow_sqrt]; dsimp only [C_spec]; ring
  have hmN_lap_le :
      ‖timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN N x t : ℂ)) ξ) s‖ ≤
        C_spec * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s.re * t) *
          weightedSpatialVelNorm I (fun x ↦ iterLadderOp k (fun v ↦ fN x v t)) := by
    rw [timeLaplace_def]
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ C_spec * (Real.exp (-s.re * t) *
          weightedSpatialVelNorm I (fun x ↦ iterLadderOp k (fun v ↦ fN x v t)))) (Set.Ioi 0) :=
      hrhs_t_int.const_mul C_spec
    refine (norm_integral_le_of_norm_le hdom_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)).trans_eq
        (integral_const_mul _ _)
    · rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      calc
        ‖spaceFourierOn I (fun x ↦ (mN N x t : ℂ)) ξ‖ * Real.exp (-s.re * t)
            ≤ (C_spec * weightedSpatialVelNorm I (fun x ↦ iterLadderOp k (fun v ↦ fN x v t))) *
                Real.exp (-s.re * t) :=
              mul_le_mul_of_nonneg_right (hmN_spatial_le t ht) (Real.exp_pos _).le
        _ = C_spec * (Real.exp (-s.re * t) *
              weightedSpatialVelNorm I (fun x ↦ iterLadderOp k (fun v ↦ fN x v t))) := by ring
  rw [control_field_diff_eq hξ hvp_ctrl hmom_ctrl, norm_mul, norm_mul, norm_div]
  have hH_le := norm_timeLaplace_spaceFourier_hermiteBasisFn_le N ξ hs
  have hU_inv_le :
      ‖timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s‖⁻¹ ≤ c₀⁻¹ :=
    inv_anti₀ hc₀_pos hc₀_le
  have hratio_le :
      ‖timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s‖ /
          ‖timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s‖ ≤
        (2 * Real.pi) ^ ((1 : ℝ) / 4) / (c₀ * s.re) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 4) / s.re) * c₀⁻¹ :=
            mul_le_mul hH_le hU_inv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 4) / (c₀ * s.re)) * Real.sqrt ((N : ℝ) + 1) *
            (C_spec * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s.re * t) *
              weightedSpatialVelNorm I (fun x ↦ iterLadderOp k (fun v ↦ fN x v t))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hratio_le (Real.sqrt_nonneg _))
            hmN_lap_le (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [C_spec]; ring

/-- Proposition 3.3, part 4 (`main_v1.tex:680–682`, with $\widehat{\mathcal{H}}_{N+1}$
correcting the printed $\widehat{\mathcal{H}}_N$ at line 681): applying the moment-based
canceling control $H_{\mathrm{mom}}$ from `0617` to the linearized Vlasov–Poisson system yields
$\mathcal{L}[\widehat{\delta\rho}] = \mathcal{L}[\widehat{\delta\rho_F}]
- \frac{\mathcal{L}[\widehat{U}]}{1 + \mathcal{L}[\widehat{U}]}
\frac{i\xi\,\mathcal{L}[\widehat{\mathcal{H}}_{N+1}]}{\mathcal{L}[\widehat{U}_{N-1}]}
\sqrt{N+1}\,\mathcal{L}[\widehat{m_N^N}]$. -/
theorem vp_perturb_with_moment_control {N : ℕ} {I : Set ℝ} {ξ : ℝ} {s : ℂ}
    {δρ δρF Hmom mN : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {mbar : ℕ → ℝ}
    (hvp :
      timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρ x t : ℂ)) ξ) s =
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s -
          (Complex.I * ξ *
              timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s +
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s) /
            (1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s) *
            timeLaplace (fun t ↦ hatUKernel μ ξ t) s)
    (hmom_ctrl :
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s +
          (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s) :
    timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρ x t : ℂ)) ξ) s =
      timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) ξ) s -
        (timeLaplace (fun t ↦ hatUKernel μ ξ t) s /
          (1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s)) *
          (Complex.I * ξ *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          Real.sqrt ((N : ℝ) + 1) *
          timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN x t : ℂ)) ξ) s := by
  rw [hvp, hmom_ctrl]
  ring

private lemma integrable_truncatedEquilibrium (N : ℕ) (mbar : ℕ → ℝ) :
    Integrable (truncatedEquilibrium N mbar) volume := by
  rw [show truncatedEquilibrium N mbar = fun v ↦ ∑ n ∈ Finset.range N,
    mbar n * hermiteBasisFn n v from funext (truncatedEquilibrium_def N mbar)]
  exact integrable_finsetSum _ fun n _ ↦ (integrable_hermiteBasisFn n).const_mul _

private lemma differentiable_truncatedEquilibrium (N : ℕ) (mbar : ℕ → ℝ) :
    Differentiable ℝ (truncatedEquilibrium N mbar) := fun v ↦ by
  rw [show truncatedEquilibrium N mbar = fun u ↦ ∑ n ∈ Finset.range N,
    mbar n * hermiteBasisFn n u from funext (truncatedEquilibrium_def N mbar)]
  exact DifferentiableAt.fun_sum fun n _ ↦ (differentiable_hermiteBasisFn n v).const_mul _

private lemma integrable_deriv_truncatedEquilibrium (N : ℕ) (mbar : ℕ → ℝ) :
    Integrable (deriv (truncatedEquilibrium N mbar)) volume := by
  have hrew : deriv (truncatedEquilibrium N mbar) = fun v ↦ ∑ n ∈ Finset.range N,
      mbar n * (-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v) := by
    ext v
    rw [show truncatedEquilibrium N mbar = fun u ↦ ∑ n ∈ Finset.range N,
      mbar n * hermiteBasisFn n u from funext (truncatedEquilibrium_def N mbar)]
    exact (HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_hermiteBasisFn n v).const_mul _).deriv
  rw [hrew]
  exact integrable_finsetSum _ fun n _ ↦
    ((integrable_hermiteBasisFn (n + 1)).const_mul _).const_mul _

private lemma integrable_ofReal_mul_fourier_exp {f : ℝ → ℝ} (hf : Integrable f volume) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-Complex.I * ξ * x)) volume := by
  refine (Complex.ofRealCLM.integrable_comp hf).norm.mono'
    ((Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp]; simp

private lemma linearized_perturb_univ {δf : ℝ → ℝ → ℝ → ℝ} {δf₀ : ℝ → ℝ → ℝ} {eqProfile : ℝ → ℝ}
    {E H m : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {srcV srcT : ℝ → ℂ} {ξ : ℝ} {s : ℂ} (hs : 0 < s.re)
    (heq_int : Integrable eqProfile volume) (heq_diff : Differentiable ℝ eqProfile)
    (heq'_int : Integrable (deriv eqProfile) volume) (hsrcV_int : Integrable srcV volume)
    (hinit : ∀ x v, δf x v 0 = δf₀ x v)
    (hpde : ∀ x v t, deriv (fun r ↦ δf x v r) t = -v * deriv (fun y ↦ δf y v t) x -
      (E x t + H x t) * deriv eqProfile v + c v * deriv (fun y ↦ m y t) x)
    (hpoisson_pt : ∀ x t, deriv (fun y ↦ E y t) x = macroDensity (fun v ↦ δf x v t))
    (hsrc_eq : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Complex.I * ξ * (c v : ℂ) * spaceFourier (fun x ↦ (m x t : ℂ)) ξ = srcT t * srcV v)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t) (volume.prod volume))
    (hδf_x_int : ∀ v r, Integrable (fun x ↦ δf x v r) volume)
    (hδf_x_diff : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ), Differentiable ℝ (fun x ↦ δf x v t))
    (hδfx_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δf y v t) x) volume)
    (hδft_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun r ↦ δf x v r) t) volume)
    (hδf_t_diff : ∀ x v, Differentiable ℝ (fun r ↦ δf x v r))
    (hδft_dom : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x, ∀ r ∈ Metric.ball t ε, |deriv (fun r' ↦ δf x v r') r| ≤ bound x)
    (hm_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ m x t) volume)
    (hm_diff : ∀ t ∈ Set.Ici (0 : ℝ), Differentiable ℝ (fun x ↦ m x t))
    (hm'_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ deriv (fun y ↦ m y t) x) volume)
    (hE_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ E x t) volume)
    (hE_diff : ∀ t ∈ Set.Ici (0 : ℝ), Differentiable ℝ (fun x ↦ E x t))
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ H x t) volume)
    (hEH_int : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦
      spaceFourier (fun x ↦ (E x τ : ℂ)) ξ + spaceFourier (fun x ↦ (H x τ : ℂ)) ξ) volume 0 T)
    (hsrcT_int : ∀ T, 0 ≤ T → IntervalIntegrable srcT volume 0 T)
    (hδρ_lap : IntegrableOn (fun t ↦ spaceFourier
      (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ * Complex.exp (-s * t))
      (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) ξ * Complex.exp (-s * t)) (Set.Ioi 0))
    (hsrcT_lap : IntegrableOn (fun t ↦ srcT t * Complex.exp (-s * t)) (Set.Ioi 0))
    (hsrcV_lap : IntegrableOn
      (fun t ↦ spaceFourier srcV (ξ * t) * Complex.exp (-s * t)) (Set.Ioi 0))
    (hden : 1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s ≠ 0) :
    timeLaplace (fun t ↦ spaceFourier
        (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace (fun t ↦ spaceFourier
        (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s -
        (Complex.I * ξ * timeLaplace (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) ξ) s +
          timeLaplace (fun t ↦ spaceFourier
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s) /
          (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s) *
          timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s +
        (timeLaplace srcT s / (1 + timeLaplace (fun t ↦ hatUKernel eqProfile ξ t) s)) *
          timeLaplace (fun t ↦ spaceFourier srcV (ξ * t)) s := by
  have hδf₀_prod : Integrable (Function.uncurry fun x v ↦ δf₀ x v) (volume.prod volume) :=
    (hδf_prod 0 (Set.mem_Ici.mpr le_rfl)).congr (Filter.Eventually.of_forall fun p ↦ hinit p.1 p.2)
  have hderiv : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun r ↦ spaceFourier (fun x ↦ (δf x v r : ℂ)) ξ)
        (-Complex.I * ξ * v * spaceFourier (fun x ↦ (δf x v t : ℂ)) ξ -
          (spaceFourier (fun x ↦ (E x t : ℂ)) ξ + spaceFourier (fun x ↦ (H x t : ℂ)) ξ) *
            ((deriv eqProfile v : ℝ) : ℂ) + srcT t * srcV v) t := by
    intro v t ht
    refine (hasDerivAt_spaceFourier ξ t (hδf_x_int v) (fun x ↦ hδf_t_diff x v)
      (hδft_x_int v t ht) (hδft_dom v t ht)).congr_deriv ?_
    have hE_C := integrable_ofReal_mul_fourier_exp (hE_int t ht) ξ
    have hH_C := integrable_ofReal_mul_fourier_exp (hH_int t ht) ξ
    let f1 : ℝ → ℂ := fun x ↦
      (-v : ℂ) * (((deriv (fun y ↦ δf y v t) x : ℝ) : ℂ) * Complex.exp (-Complex.I * ξ * x))
    let f2 : ℝ → ℂ := fun x ↦ ((deriv eqProfile v : ℝ) : ℂ) *
      ((E x t : ℂ) * Complex.exp (-Complex.I * ξ * x) +
        (H x t : ℂ) * Complex.exp (-Complex.I * ξ * x))
    let f3 : ℝ → ℂ := fun x ↦
      (c v : ℂ) * (((deriv (fun y ↦ m y t) x : ℝ) : ℂ) * Complex.exp (-Complex.I * ξ * x))
    have h1 : Integrable f1 volume :=
      (integrable_ofReal_mul_fourier_exp (hδfx_x_int v t ht) ξ).const_mul (-v : ℂ)
    have h2 : Integrable f2 volume := (hE_C.add hH_C).const_mul ((deriv eqProfile v : ℝ) : ℂ)
    have h3 : Integrable f3 volume :=
      (integrable_ofReal_mul_fourier_exp (hm'_int t ht) ξ).const_mul (c v : ℂ)
    have h12 : Integrable (fun x ↦ f1 x - f2 x) volume := h1.sub h2
    rw [spaceFourier_def, show (fun x : ℝ ↦
        ((deriv (fun r ↦ δf x v r) t : ℝ) : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
      fun x ↦ (f1 x - f2 x) + f3 x from funext fun x ↦ by
        dsimp only [f1, f2, f3]; rw [hpde x v t]; push_cast; ring,
      integral_add h12 h3, integral_sub h1 h2]
    have hA : (∫ x : ℝ, f1 x) =
        (-v : ℂ) * (Complex.I * ξ * spaceFourier (fun x ↦ (δf x v t : ℂ)) ξ) := by
      rw [integral_const_mul, ← spaceFourier_def,
        spaceFourier_ofReal_deriv (hδf_x_int v t) (hδf_x_diff v t ht) (hδfx_x_int v t ht)]
    have hB : (∫ x : ℝ, f2 x) = ((deriv eqProfile v : ℝ) : ℂ) *
        (spaceFourier (fun x ↦ (E x t : ℂ)) ξ + spaceFourier (fun x ↦ (H x t : ℂ)) ξ) := by
      rw [integral_const_mul, integral_add hE_C hH_C, ← spaceFourier_def, ← spaceFourier_def]
    have hC : (∫ x : ℝ, f3 x) =
        (c v : ℂ) * (Complex.I * ξ * spaceFourier (fun x ↦ (m x t : ℂ)) ξ) := by
      rw [integral_const_mul, ← spaceFourier_def,
        spaceFourier_ofReal_deriv (hm_int t ht) (hm_diff t ht) (hm'_int t ht)]
    rw [hA, hB, hC, ← hsrc_eq v t ht]; ring
  have hpoisson : ∀ t ∈ Set.Ici (0 : ℝ),
      Complex.I * ξ * spaceFourier (fun x ↦ (E x t : ℂ)) ξ =
        spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ := by
    intro t ht
    have hE'_int : Integrable (fun x ↦ deriv (fun y ↦ E y t) x) volume :=
      (hδf_prod t ht).integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ by
        change ∫ v : ℝ, δf x v t = deriv (fun y ↦ E y t) x; rw [hpoisson_pt x t, macroDensity_def])
    rw [← spaceFourier_ofReal_deriv (hE_int t ht) (hE_diff t ht) hE'_int ξ]
    congr 1 with x; exact congrArg Complex.ofReal (hpoisson_pt x t)
  exact laplace_duhamel_solve hs heq_int heq_diff heq'_int hsrcV_int
    (fun v ↦ by simp [hinit _ v]) hderiv hpoisson
    (fun t ht ↦ spaceFourier_macroDensity_swap (hδf_prod t ht) ξ)
    (fun t _ ↦ (spaceFourier_freeStreamDensity hδf₀_prod ξ t).1)
    (fun t _ ↦ (spaceFourier_freeStreamDensity hδf₀_prod ξ t).2)
    hEH_int hsrcT_int hδρ_lap hH_lap hsrcT_lap hsrcV_lap hden

/-- Direct PDE-level characterization of the Vlasov–Poisson canceling control $H_{VP}$ (`0616`,
`main_v1.tex:670`), bridging `isLinearizedVPSol` to `vp_canceling_control_iff`. -/
theorem vp_canceling_control_of_pde {δf : ℝ → ℝ → ℝ → ℝ} {δf₀ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ}
    {E HVP : ℝ → ℝ → ℝ} {ξ : ℝ} {s : ℂ} (hs : 0 < s.re) (hsol : isLinearizedVPSol δf μ E HVP)
    (hinit : ∀ x v, δf x v 0 = δf₀ x v)
    (hμ_int : Integrable μ volume) (hμ'_int : Integrable (deriv μ) volume)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t) (volume.prod volume))
    (hδf_x_int : ∀ v r, Integrable (fun x ↦ δf x v r) volume)
    (hδfx_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δf y v t) x) volume)
    (hδft_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun r ↦ δf x v r) t) volume)
    (hδft_dom : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x, ∀ r ∈ Metric.ball t ε, |deriv (fun r' ↦ δf x v r') r| ≤ bound x)
    (hE_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ E x t) volume)
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ HVP x t) volume)
    (hEH_int : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦
      spaceFourier (fun x ↦ (E x τ : ℂ)) ξ + spaceFourier (fun x ↦ (HVP x τ : ℂ)) ξ) volume 0 T)
    (hδρ_lap : IntegrableOn (fun t ↦ spaceFourier
      (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ * Complex.exp (-s * t))
      (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (HVP x t : ℂ)) ξ * Complex.exp (-s * t)) (Set.Ioi 0))
    (h1U : 1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s ≠ 0)
    (hU : timeLaplace (fun t ↦ hatUKernel μ ξ t) s ≠ 0) :
    timeLaplace (fun t ↦ spaceFourier
        (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace (fun t ↦ spaceFourier
        (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s ↔
      Complex.I * ξ * timeLaplace (fun t ↦ spaceFourier (fun x ↦ (HVP x t : ℂ)) ξ) s =
        -timeLaplace (fun t ↦ spaceFourier
          (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s := by
  obtain ⟨hδf_t, hδf_x, hμ_diff, hE_diff, _, hpde, hpoisson⟩ :=
    (isLinearizedVPSol_iff δf μ E HVP).mp hsol
  have hvp := linearized_perturb_univ (m := fun _ _ ↦ 0) (c := fun _ ↦ 0) (srcV := 0) (srcT := 0)
    hs hμ_int hμ_diff hμ'_int (MeasureTheory.integrable_zero ℝ ℂ volume) hinit
    (fun x v t ↦ by have heq := hpde x v t; linarith) hpoisson (fun _ _ _ ↦ by simp)
    hδf_prod hδf_x_int (fun v t _ x ↦ hδf_x x v t) hδfx_x_int hδft_x_int hδf_t hδft_dom
    (fun _ _ ↦ integrable_zero _ _ _) (fun _ _ ↦ differentiable_const _) (fun _ _ ↦ by simp)
    hE_int (fun t _ x ↦ hE_diff x t) hH_int hEH_int (fun _ _ ↦ IntervalIntegrable.zero)
    hδρ_lap hH_lap (by simp) (by simp [spaceFourier_def]) h1U
  have h0 : timeLaplace (0 : ℝ → ℂ) s = 0 := by simp [timeLaplace_def]
  rw [h0, zero_div, zero_mul, add_zero] at hvp
  simp_rw [← spaceFourierOn_univ] at hvp ⊢
  exact vp_canceling_control_iff hvp h1U hU

/-- End-to-end PDE derivation of `0617` and the closed-loop linearized Vlasov–Poisson
perturbation (`main_v1.tex:671, 680–682`, with corrected $\widehat{\mathcal{H}}_{N+1}$): given
coupled classical solutions `isLinearizedVPSol δf μ E Hmom` and
`isLinearizedTruncatedKineticSol N δfN mbar mN EN Hmom` with shared initial perturbation
$\delta f_0$ and canceling moment density $\mathcal{L}[\widehat{\delta\rho}_N] =
\mathcal{L}[\widehat{\delta\rho_F}]$, $H_{\mathrm{mom}}$ satisfies `0617` and $\delta\rho$
satisfies the closed-loop formula. -/
theorem vp_perturb_with_moment_control_of_pde {N : ℕ} {δf δfN : ℝ → ℝ → ℝ → ℝ}
    {δf₀ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {mbar : ℕ → ℝ} {mN E EN Hmom : ℝ → ℝ → ℝ} {ξ : ℝ} {s : ℂ}
    (hs : 0 < s.re) (hsol_vp : isLinearizedVPSol δf μ E Hmom)
    (hsol_tk : isLinearizedTruncatedKineticSol N δfN mbar mN EN Hmom)
    (hinit_vp : ∀ x v, δf x v 0 = δf₀ x v) (hinit_tk : ∀ x v, δfN x v 0 = δf₀ x v)
    (hμ_int : Integrable μ volume) (hμ'_int : Integrable (deriv μ) volume)
    (hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t) (volume.prod volume))
    (hδf_x_int : ∀ v r, Integrable (fun x ↦ δf x v r) volume)
    (hδfx_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δf y v t) x) volume)
    (hδft_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun r ↦ δf x v r) t) volume)
    (hδft_dom : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x, ∀ r ∈ Metric.ball t ε, |deriv (fun r' ↦ δf x v r') r| ≤ bound x)
    (hδfN_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δfN x v t) (volume.prod volume))
    (hδfN_x_int : ∀ v r, Integrable (fun x ↦ δfN x v r) volume)
    (hδfNx_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δfN y v t) x) volume)
    (hδfNt_x_int : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun r ↦ δfN x v r) t) volume)
    (hδfNt_dom : ∀ v, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x, ∀ r ∈ Metric.ball t ε, |deriv (fun r' ↦ δfN x v r') r| ≤ bound x)
    (hmN_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ mN x t) volume)
    (hmN'_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ deriv (fun y ↦ mN y t) x) volume)
    (hE_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ E x t) volume)
    (hEN_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ EN x t) volume)
    (hH_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ Hmom x t) volume)
    (hEH_int : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦
      spaceFourier (fun x ↦ (E x τ : ℂ)) ξ + spaceFourier (fun x ↦ (Hmom x τ : ℂ)) ξ) volume 0 T)
    (hENH_int : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦
      spaceFourier (fun x ↦ (EN x τ : ℂ)) ξ + spaceFourier (fun x ↦ (Hmom x τ : ℂ)) ξ) volume 0 T)
    (hmN_t_int : ∀ T, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ spaceFourier (fun x ↦ (mN x τ : ℂ)) ξ) volume 0 T)
    (hδρ_lap : IntegrableOn (fun t ↦ spaceFourier
      (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ * Complex.exp (-s * t))
      (Set.Ioi 0))
    (hδρN_lap : IntegrableOn (fun t ↦ spaceFourier
      (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) ξ * Complex.exp (-s * t))
      (Set.Ioi 0))
    (hH_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (Hmom x t : ℂ)) ξ * Complex.exp (-s * t)) (Set.Ioi 0))
    (hmN_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) ξ * Complex.exp (-s * t)) (Set.Ioi 0))
    (h1U : 1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s ≠ 0)
    (h1UN : 1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s ≠ 0)
    (hUN : timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s ≠ 0)
    (hcancel_N : timeLaplace (fun t ↦ spaceFourier
        (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace (fun t ↦ spaceFourier
        (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s) :
    (Complex.I * ξ * timeLaplace (fun t ↦ spaceFourier (fun x ↦ (Hmom x t : ℂ)) ξ) s =
      -timeLaplace (fun t ↦ spaceFourier
          (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s +
        (Complex.I * ξ * Real.sqrt ((N : ℝ) + 1) /
          timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          timeLaplace (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) ξ) s *
          timeLaplace
            (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s) ∧
    (timeLaplace (fun t ↦ spaceFourier
        (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) ξ) s =
      timeLaplace (fun t ↦ spaceFourier
          (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) ξ) s -
        (timeLaplace (fun t ↦ hatUKernel μ ξ t) s /
          (1 + timeLaplace (fun t ↦ hatUKernel μ ξ t) s)) *
          (Complex.I * ξ * timeLaplace
            (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium N mbar) ξ t) s) *
          Real.sqrt ((N : ℝ) + 1) *
          timeLaplace (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) ξ) s) := by
  obtain ⟨hδf_t, hδf_x, hμ_diff, hE_diff, _, hpde_vp, hpoisson_vp⟩ :=
    (isLinearizedVPSol_iff δf μ E Hmom).mp hsol_vp
  have hvp := linearized_perturb_univ (m := fun _ _ ↦ 0) (c := fun _ ↦ 0) (srcV := 0) (srcT := 0)
    hs hμ_int hμ_diff hμ'_int (MeasureTheory.integrable_zero ℝ ℂ volume) hinit_vp
    (fun x v t ↦ by have heq := hpde_vp x v t; linarith) hpoisson_vp (fun _ _ _ ↦ by simp)
    hδf_prod hδf_x_int (fun v t _ x ↦ hδf_x x v t) hδfx_x_int hδft_x_int hδf_t hδft_dom
    (fun _ _ ↦ integrable_zero _ _ _) (fun _ _ ↦ differentiable_const _) (fun _ _ ↦ by simp)
    hE_int (fun t _ x ↦ hE_diff x t) hH_int hEH_int (fun _ _ ↦ IntervalIntegrable.zero)
    hδρ_lap hH_lap (by simp) (by simp [spaceFourier_def]) h1U
  have h0 : timeLaplace (0 : ℝ → ℂ) s = 0 := by simp [timeLaplace_def]
  rw [h0, zero_div, zero_mul, add_zero] at hvp
  obtain ⟨hδfN_t, hδfN_x, hmN_diff, hEN_diff, _, hpde_tk, hpoisson_tk⟩ :=
    (isLinearizedTruncatedKineticSol_iff N δfN mbar mN EN Hmom).mp hsol_tk
  let cN : ℂ := Complex.I * ξ * Real.sqrt ((N : ℝ) + 1)
  have hsrcT_lap : IntegrableOn
      (fun t ↦ (cN * spaceFourier (fun x ↦ (mN x t : ℂ)) ξ) * Complex.exp (-s * t))
      (Set.Ioi 0) :=
    (hmN_lap.const_mul cN).congr (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have htk := linearized_perturb_univ
    (c := fun v ↦ Real.sqrt ((N : ℝ) + 1) * hermiteBasisFn (N + 1) v)
    (srcV := fun v ↦ (hermiteBasisFn (N + 1) v : ℂ))
    (srcT := fun t ↦ cN * spaceFourier (fun x ↦ (mN x t : ℂ)) ξ)
    hs (integrable_truncatedEquilibrium N mbar)
    (differentiable_truncatedEquilibrium N mbar) (integrable_deriv_truncatedEquilibrium N mbar)
    (integrable_hermiteBasisFn_complex (N + 1)) hinit_tk
    (fun x v t ↦ by have heq := hpde_tk x v t; linarith) hpoisson_tk
    (fun v t _ ↦ by dsimp only [cN]; push_cast; ring) hδfN_prod hδfN_x_int
    (fun v t _ x ↦ hδfN_x x v t) hδfNx_x_int hδfNt_x_int hδfN_t hδfNt_dom hmN_int
    (fun t _ x ↦ hmN_diff x t) hmN'_int hEN_int (fun t _ x ↦ hEN_diff x t) hH_int hENH_int
    (fun T hT ↦ (hmN_t_int T hT).const_mul cN)
    hδρN_lap hH_lap hsrcT_lap (integrableOn_spaceFourier_hermiteBasisFn_mul_cexp (N + 1) ξ hs)
    h1UN
  rw [show timeLaplace (fun t ↦ cN * spaceFourier (fun x ↦ (mN x t : ℂ)) ξ) s =
      cN * timeLaplace (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) ξ) s from by
    rw [timeLaplace_def, timeLaplace_def, ← integral_const_mul]; congr 1 with t; ring] at htk
  simp_rw [← spaceFourierOn_univ (fun x ↦ ((macroDensity (fun v ↦ δf x v _) : ℝ) : ℂ)) ξ,
    ← spaceFourierOn_univ (fun x ↦ ((macroDensity (fun v ↦ δfN x v _) : ℝ) : ℂ)) ξ,
    ← spaceFourierOn_univ (fun x ↦ ((freeStreamDensity δf₀ x _ : ℝ) : ℂ)) ξ,
    ← spaceFourierOn_univ (fun x ↦ (Hmom x _ : ℂ)) ξ,
    ← spaceFourierOn_univ (fun x ↦ (mN x _ : ℂ)) ξ] at hvp htk hcancel_N ⊢
  have hmom_ctrl := (moment_canceling_control_iff htk h1UN hUN).mp hcancel_N
  exact ⟨hmom_ctrl, vp_perturb_with_moment_control hvp hmom_ctrl⟩

end Papers.arxiv_2508_18412
