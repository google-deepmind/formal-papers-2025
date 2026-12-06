module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Eigenvalue Regression and Ring Diffusion Parabolic Spectrum

Formalizes Step 3 (`\label{step 3}`, lines 256–305 of `sub1.tex`,
`arXiv:2508.20339v1`) under standard Lean axioms:

1. **Decaying-oscillation regression** (`decayOscModel`, `eigenvalueLSQObj`,
   `eigenvalueLSQObj_nonneg`, `eigenvalueLSQObj_eq_zero_iff`,
   `isMinOn_eigenvalueLSQObj_of_eq_zero`, `two_re_exp_eq_decayOscModel`,
   `eigenvalueLSQObj_eq_zero_of_single_mode`): five-parameter model, least-squares objective,
   and exact single-mode representation with strict positivity when `0 < P₀` and `μ < 0`.
2. **Eigenvalue recovery** (`estimatedEigenvalue`, `estimatedEigenvalue_eq_of_eq`,
   `exact_single_mode_eigenvalue_recovery`): extracts $\tilde{\lambda}_1 = b_4 + i (2\pi / b_1)$
   and proves exact recovery $\tilde{\lambda}_1 = \mu + i \omega$.
3. **Ring diffusion and parabolic spectrum** (`ringBackwardOp`, `ringBackwardOpC`,
   `ringBackwardOp_eq_itoGenerator`, `ringBackwardOpC_exp_eigenpair`,
   `ringBackwardOpC_exp_eigenvalue_iff`): bridges to `ProbabilityTheory.itoGenerator`, proves
   $2\pi$-periodic Fourier eigenpairs $\mu_1 n^2 + i \omega_1 n$ ($n \in \mathbb{Z}$), and
   provides positive (`ring_parabolic_spectrum_witness`) and negative (`not_periodic_half_exp`,
   `ring_wrong_eigenvalue_witness`) witnesses.

## Formalization Notes

None for Step 3 (`sub1.tex`, lines 256–305).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_20339

section EigenvalueRegression

/-- Decaying-oscillation nonlinear regression model
$f(t; \mathbf{b}) = b_0 \exp(b_4 t) \sin(2\pi t / b_1 + 2\pi / b_2) + b_3$
for `b : Fin 5 → ℝ`. -/
noncomputable def decayOscModel (b : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  b 0 * Real.exp (b 4 * t) * Real.sin (2 * Real.pi * t / b 1 + 2 * Real.pi / b 2) + b 3

/-- Definitional function equality for `decayOscModel`. -/
lemma decayOscModel_def (b : Fin 5 → ℝ) :
    decayOscModel b = fun t ↦
      b 0 * Real.exp (b 4 * t) * Real.sin (2 * Real.pi * t / b 1 + 2 * Real.pi / b 2) + b 3 :=
  (rfl)

/-- Pointwise evaluation of `decayOscModel`. -/
@[simp, grind =]
lemma decayOscModel_apply (b : Fin 5 → ℝ) (t : ℝ) :
    decayOscModel b t =
      b 0 * Real.exp (b 4 * t) * Real.sin (2 * Real.pi * t / b 1 + 2 * Real.pi / b 2) + b 3 :=
  (rfl)

/-- Nonlinear least-squares objective
$F(\mathbf{t}; \mathbf{b}) = \sum_{j=0}^{N-1} (\mathrm{data}_j - f(t_j; \mathbf{b}))^2$
over a slice vector `ts : Fin N → ℝ`. -/
noncomputable def eigenvalueLSQObj {N : ℕ} (data ts : Fin N → ℝ) (b : Fin 5 → ℝ) : ℝ :=
  ∑ j : Fin N, (data j - decayOscModel b (ts j)) ^ 2

/-- Definitional function equality for `eigenvalueLSQObj`. -/
lemma eigenvalueLSQObj_def {N : ℕ} (data ts : Fin N → ℝ) :
    eigenvalueLSQObj data ts =
      fun b ↦ ∑ j : Fin N, (data j - decayOscModel b (ts j)) ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `eigenvalueLSQObj`. -/
@[simp, grind =]
lemma eigenvalueLSQObj_apply {N : ℕ} (data ts : Fin N → ℝ) (b : Fin 5 → ℝ) :
    eigenvalueLSQObj data ts b = ∑ j : Fin N, (data j - decayOscModel b (ts j)) ^ 2 :=
  (rfl)

/-- Nonnegativity of `eigenvalueLSQObj`. -/
theorem eigenvalueLSQObj_nonneg {N : ℕ} (data ts : Fin N → ℝ) (b : Fin 5 → ℝ) :
    0 ≤ eigenvalueLSQObj data ts b := by
  rw [eigenvalueLSQObj_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-residual characterization of `eigenvalueLSQObj`: the least-squares objective vanishes iff
`data` agrees with `decayOscModel b` at every sample time `ts j`. -/
theorem eigenvalueLSQObj_eq_zero_iff {N : ℕ} (data ts : Fin N → ℝ) (b : Fin 5 → ℝ) :
    eigenvalueLSQObj data ts b = 0 ↔ ∀ j : Fin N, data j = decayOscModel b (ts j) := by
  rw [eigenvalueLSQObj_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (data j - decayOscModel b (ts j)))]
  simp [sub_eq_zero]

/-- Any zero-residual parameter vector `b` is a global minimizer of `eigenvalueLSQObj`. -/
theorem isMinOn_eigenvalueLSQObj_of_eq_zero {N : ℕ} {data ts : Fin N → ℝ} {b : Fin 5 → ℝ}
    (hb : eigenvalueLSQObj data ts b = 0) :
    IsMinOn (eigenvalueLSQObj data ts) Set.univ b :=
  fun b' _ ↦ hb ▸ eigenvalueLSQObj_nonneg data ts b'

/-- Complex eigenvalue estimator $\tilde{\lambda}_1 = b_4 + i (2\pi / b_1)$ read off from the
fitted regression vector `b : Fin 5 → ℝ`. -/
noncomputable def estimatedEigenvalue (b : Fin 5 → ℝ) : ℂ :=
  (b 4 : ℂ) + Complex.I * ((2 * Real.pi / b 1 : ℝ) : ℂ)

/-- Definitional function equality for `estimatedEigenvalue`. -/
lemma estimatedEigenvalue_def :
    estimatedEigenvalue =
      fun b : Fin 5 → ℝ ↦ (b 4 : ℂ) + Complex.I * ((2 * Real.pi / b 1 : ℝ) : ℂ) :=
  (rfl)

/-- Pointwise evaluation of `estimatedEigenvalue`. -/
@[simp, grind =]
lemma estimatedEigenvalue_apply (b : Fin 5 → ℝ) :
    estimatedEigenvalue b = (b 4 : ℂ) + Complex.I * ((2 * Real.pi / b 1 : ℝ) : ℂ) :=
  (rfl)

/-- Real part of `estimatedEigenvalue b` equals the damping parameter `b 4`. -/
lemma estimatedEigenvalue_re (b : Fin 5 → ℝ) : (estimatedEigenvalue b).re = b 4 := by
  simp [estimatedEigenvalue_apply]

/-- Imaginary part of `estimatedEigenvalue b` equals the angular frequency `2 * π / b 1`. -/
lemma estimatedEigenvalue_im (b : Fin 5 → ℝ) :
    (estimatedEigenvalue b).im = 2 * Real.pi / b 1 := by
  simp [estimatedEigenvalue_apply]

/-- Exact eigenvalue recovery from `b 4 = μ` and `b 1 = 2 * π / ω` when `ω ≠ 0`. -/
theorem estimatedEigenvalue_eq_of_eq {b : Fin 5 → ℝ} {μ ω : ℝ} (hω : ω ≠ 0)
    (hb4 : b 4 = μ) (hb1 : b 1 = 2 * Real.pi / ω) :
    estimatedEigenvalue b = (μ : ℂ) + Complex.I * (ω : ℂ) := by
  rw [estimatedEigenvalue_apply, hb4, hb1]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have him : 2 * Real.pi / (2 * Real.pi / ω) = ω := by field_simp [h2pi, hω]
  rw [him]

/-- **Exact single-mode representation by `decayOscModel`**: for any baseline `P₀`, decay rate
`μ`, positive angular frequency `ω > 0`, and nonzero complex coefficient `c ≠ 0`, there exists
`b : Fin 5 → ℝ` with `b 0 > 0`, `b 1 = 2 * π / ω > 0`, `b 2 > 0`, `b 3 = P₀`, and `b 4 = μ`
(hence `0 < b 3` when `0 < P₀` and `0 < -b 4` when `μ < 0`) satisfying
`P₀ + 2 * Re(exp ((μ + i ω) t) * c) = decayOscModel b t` for all `t : ℝ`. -/
theorem two_re_exp_eq_decayOscModel (P₀ μ : ℝ) {ω : ℝ} (hω : 0 < ω) {c : ℂ} (hc : c ≠ 0) :
    ∃ b : Fin 5 → ℝ,
      0 < b 0 ∧ b 1 = 2 * Real.pi / ω ∧ 0 < b 1 ∧ 0 < b 2 ∧ b 3 = P₀ ∧ b 4 = μ ∧
      (0 < P₀ → 0 < b 3) ∧ (μ < 0 → 0 < -b 4) ∧
      ∀ t : ℝ, P₀ + 2 * (Complex.exp ((μ + Complex.I * ω) * t) * c).re = decayOscModel b t := by
  let φ : ℝ := Complex.arg c + Real.pi / 2 + 2 * Real.pi
  have harg_gt : -Real.pi < Complex.arg c := Complex.neg_pi_lt_arg c
  have hφ_pos : 0 < φ := by dsimp only [φ]; linarith [Real.pi_pos]
  let b : Fin 5 → ℝ := ![2 * ‖c‖, 2 * Real.pi / ω, 2 * Real.pi / φ, P₀, μ]
  have hb0_pos : 0 < b 0 := by
    simp only [b, Matrix.cons_val_zero]
    exact mul_pos zero_lt_two (norm_pos_iff.mpr hc)
  have hb1_eq : b 1 = 2 * Real.pi / ω := rfl
  refine ⟨b, hb0_pos, hb1_eq, div_pos Real.two_pi_pos hω, div_pos Real.two_pi_pos hφ_pos,
    rfl, rfl, fun h ↦ h, fun h ↦ neg_pos.mpr h, fun t ↦ ?_⟩
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have harg_t : 2 * Real.pi * t / b 1 + 2 * Real.pi / b 2 = ω * t + φ := by
    change 2 * Real.pi * t / (2 * Real.pi / ω) + 2 * Real.pi / (2 * Real.pi / φ) = ω * t + φ
    field_simp [h2pi_ne, hω.ne', hφ_pos.ne']
  have hsin : Real.sin (2 * Real.pi * t / b 1 + 2 * Real.pi / b 2) =
      Real.cos (ω * t + Complex.arg c) := by
    rw [harg_t, show ω * t + φ = (ω * t + Complex.arg c) + Real.pi / 2 + 2 * Real.pi by
      dsimp only [φ]; ring, Real.sin_add_two_pi, Real.sin_add_pi_div_two]
  have hexp : Complex.exp ((μ + Complex.I * ω) * (t : ℂ)) =
      ↑(Real.exp (μ * t)) * (↑(Real.cos (ω * t)) + ↑(Real.sin (ω * t)) * Complex.I) := by
    have harg_exp : ((μ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ) =
        ↑(μ * t) + ↑(ω * t) * Complex.I := by push_cast; ring
    rw [harg_exp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  have hre : (Complex.exp ((μ + Complex.I * ω) * (t : ℂ)) * c).re =
      Real.exp (μ * t) * (Real.cos (ω * t) * c.re - Real.sin (ω * t) * c.im) := by
    rw [hexp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [decayOscModel_apply, hsin, Real.cos_add, hre]
  change P₀ + 2 * (Real.exp (μ * t) * (Real.cos (ω * t) * c.re - Real.sin (ω * t) * c.im)) =
    2 * ‖c‖ * Real.exp (μ * t) *
      (Real.cos (ω * t) * Real.cos (Complex.arg c) -
        Real.sin (ω * t) * Real.sin (Complex.arg c)) + P₀
  rw [← Complex.norm_mul_cos_arg c, ← Complex.norm_mul_sin_arg c]
  ring

/-- Exact zero-residual global minimizer of `eigenvalueLSQObj` on single-mode decaying-oscillation
time-series data. -/
theorem eigenvalueLSQObj_eq_zero_of_single_mode {N : ℕ} (ts : Fin N → ℝ) (P₀ μ : ℝ)
    {ω : ℝ} (hω : 0 < ω) {c : ℂ} (hc : c ≠ 0) :
    ∃ b : Fin 5 → ℝ,
      0 < b 0 ∧ b 1 = 2 * Real.pi / ω ∧ 0 < b 1 ∧ 0 < b 2 ∧ b 3 = P₀ ∧ b 4 = μ ∧
      eigenvalueLSQObj
        (fun j ↦ P₀ + 2 * (Complex.exp ((μ + Complex.I * ω) * ts j) * c).re) ts b = 0 := by
  obtain ⟨b, hb0, hb1, hb1_pos, hb2_pos, hb3, hb4, _, _, hrep⟩ :=
    two_re_exp_eq_decayOscModel P₀ μ hω hc
  exact ⟨b, hb0, hb1, hb1_pos, hb2_pos, hb3, hb4,
    (eigenvalueLSQObj_eq_zero_iff _ ts b).mpr fun j ↦ hrep (ts j)⟩

/-- **Exact single-mode eigenvalue recovery**: for `0 < P₀`, `μ < 0`, `0 < ω`, and `c ≠ 0`, there
exists `b : Fin 5 → ℝ` satisfying all strict sign conditions (`0 < b 0`, `0 < b 1`, `0 < b 2`,
`0 < b 3`, `0 < -b 4`), pointwise single-mode representation, zero least-squares residual (hence
global minimality), and exact eigenvalue recovery `estimatedEigenvalue b = μ + i ω`. -/
theorem exact_single_mode_eigenvalue_recovery {N : ℕ} (ts : Fin N → ℝ) {P₀ μ ω : ℝ}
    (hP₀ : 0 < P₀) (hμ : μ < 0) (hω : 0 < ω) {c : ℂ} (hc : c ≠ 0) :
    ∃ b : Fin 5 → ℝ,
      0 < b 0 ∧ 0 < b 1 ∧ 0 < b 2 ∧ 0 < b 3 ∧ 0 < -b 4 ∧
      (∀ t : ℝ, P₀ + 2 * (Complex.exp ((μ + Complex.I * ω) * t) * c).re = decayOscModel b t) ∧
      eigenvalueLSQObj
        (fun j ↦ P₀ + 2 * (Complex.exp ((μ + Complex.I * ω) * ts j) * c).re) ts b = 0 ∧
      IsMinOn (eigenvalueLSQObj
        (fun j ↦ P₀ + 2 * (Complex.exp ((μ + Complex.I * ω) * ts j) * c).re) ts)
        Set.univ b ∧
      estimatedEigenvalue b = (μ : ℂ) + Complex.I * (ω : ℂ) := by
  obtain ⟨b, hb0, hb1, hb1_pos, hb2_pos, _, hb4, hb3_pos, hb4_neg, hrep⟩ :=
    two_re_exp_eq_decayOscModel P₀ μ hω hc
  have hzero : eigenvalueLSQObj
      (fun j ↦ P₀ + 2 * (Complex.exp ((μ + Complex.I * ω) * ts j) * c).re) ts b = 0 :=
    (eigenvalueLSQObj_eq_zero_iff _ ts b).mpr fun j ↦ hrep (ts j)
  exact ⟨b, hb0, hb1_pos, hb2_pos, hb3_pos hP₀, hb4_neg hμ, hrep, hzero,
    isMinOn_eigenvalueLSQObj_of_eq_zero hzero, estimatedEigenvalue_eq_of_eq hω.ne' hb4 hb1⟩

end EigenvalueRegression

section RingDiffusion

/-- Backward Kolmogorov generator for diffusion on the ring
$d\phi = \omega_1\,dt + \sqrt{-2\mu_1}\,dW(t)$ ($\mu_1 \le 0$):
$(\mathcal{L}^\dagger_{\mathrm{ring}} u)(\varphi) = \omega_1 u'(\varphi) - \mu_1 u''(\varphi)$. -/
noncomputable def ringBackwardOp (ω₁ μ₁ : ℝ) (u : ℝ → ℝ) (φ : ℝ) : ℝ :=
  ω₁ * deriv u φ - μ₁ * deriv (deriv u) φ

/-- Definitional function equality for `ringBackwardOp`. -/
lemma ringBackwardOp_def (ω₁ μ₁ : ℝ) (u : ℝ → ℝ) :
    ringBackwardOp ω₁ μ₁ u = fun φ ↦ ω₁ * deriv u φ - μ₁ * deriv (deriv u) φ :=
  (rfl)

/-- Pointwise evaluation of `ringBackwardOp`. -/
@[simp, grind =]
lemma ringBackwardOp_apply (ω₁ μ₁ : ℝ) (u : ℝ → ℝ) (φ : ℝ) :
    ringBackwardOp ω₁ μ₁ u φ = ω₁ * deriv u φ - μ₁ * deriv (deriv u) φ :=
  (rfl)

/-- Complex-valued extension of `ringBackwardOp` acting on observables `u : ℝ → ℂ`:
$(\mathcal{L}^\dagger_{\mathrm{ring},\mathbb{C}} u)(\varphi) =
\omega_1 u'(\varphi) - \mu_1 u''(\varphi)$. -/
noncomputable def ringBackwardOpC (ω₁ μ₁ : ℝ) (u : ℝ → ℂ) (φ : ℝ) : ℂ :=
  (ω₁ : ℂ) * deriv u φ - (μ₁ : ℂ) * deriv (deriv u) φ

/-- Definitional function equality for `ringBackwardOpC`. -/
lemma ringBackwardOpC_def (ω₁ μ₁ : ℝ) (u : ℝ → ℂ) :
    ringBackwardOpC ω₁ μ₁ u = fun φ ↦ (ω₁ : ℂ) * deriv u φ - (μ₁ : ℂ) * deriv (deriv u) φ :=
  (rfl)

/-- Pointwise evaluation of `ringBackwardOpC`. -/
@[simp, grind =]
lemma ringBackwardOpC_apply (ω₁ μ₁ : ℝ) (u : ℝ → ℂ) (φ : ℝ) :
    ringBackwardOpC ω₁ μ₁ u φ = (ω₁ : ℂ) * deriv u φ - (μ₁ : ℂ) * deriv (deriv u) φ :=
  (rfl)

/-- **Ring diffusion Itô generator bridge**: when `μ₁ ≤ 0`, `ringBackwardOp` coincides pointwise
with `ProbabilityTheory.itoGenerator` for constant drift `ω₁` and constant volatility
$\sqrt{-2\mu_1}$, matching $d\phi = \omega_1\,dt + \sqrt{-2\mu_1}\,dW(t)$. -/
theorem ringBackwardOp_eq_itoGenerator (ω₁ : ℝ) {μ₁ : ℝ} (hμ : μ₁ ≤ 0) (u : ℝ → ℝ) (φ : ℝ) :
    ringBackwardOp ω₁ μ₁ u φ =
      ProbabilityTheory.itoGenerator (fun _ ↦ ω₁) (fun _ ↦ Real.sqrt (-2 * μ₁)) u φ := by
  rw [ringBackwardOp_apply, ProbabilityTheory.itoGenerator_apply, Real.sq_sqrt (by linarith)]
  ring

private lemma hasDerivAt_cexp_i_mul (a : ℂ) (x : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * a * θ))
      (Complex.I * a * Complex.exp (Complex.I * a * x)) x := by
  have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * a * z) (Complex.I * a) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul (Complex.I * a)
  simpa [mul_comm] using hlin.cexp.comp_ofReal

private lemma ringBackwardOpC_exp_real_freq (ω₁ μ₁ r : ℝ) (φ : ℝ) :
    ringBackwardOpC ω₁ μ₁ (fun θ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * θ)) φ =
      (((μ₁ * r ^ 2 : ℝ) : ℂ) + Complex.I * ((ω₁ * r : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (r : ℂ) * φ) := by
  have hd1 := hasDerivAt_cexp_i_mul (r : ℂ)
  have hd1_eq : deriv (fun θ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * θ)) =
      fun x : ℝ ↦ Complex.I * (r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * x) :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : HasDerivAt (deriv (fun θ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * θ)))
      (Complex.I * (r : ℂ) *
        (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * φ))) φ := by
    rw [hd1_eq]
    exact (hd1 φ).const_mul (Complex.I * (r : ℂ))
  rw [ringBackwardOpC_apply, (hd1 φ).deriv, hd2.deriv]
  push_cast
  calc (ω₁ : ℂ) * (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (φ : ℂ))) -
        (μ₁ : ℂ) * (Complex.I * (r : ℂ) *
          (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (φ : ℂ))))
      = ((ω₁ : ℂ) * Complex.I * (r : ℂ) - (μ₁ : ℂ) * Complex.I ^ 2 * (r : ℂ) ^ 2) *
          Complex.exp (Complex.I * (r : ℂ) * (φ : ℂ)) := by ring
    _ = (((μ₁ : ℂ) * (r : ℂ) ^ 2) + Complex.I * ((ω₁ : ℂ) * (r : ℂ))) *
          Complex.exp (Complex.I * (r : ℂ) * (φ : ℂ)) := by rw [Complex.I_sq]; ring

/-- **Parabolic Fourier spectrum on the ring**: for every integer `n : ℤ`, the mode
$\theta \mapsto e^{i n \theta}$ is `2π`-periodic and is an exact eigenfunction of
`ringBackwardOpC` with eigenvalue $\mu_1 n^2 + i \omega_1 n$. -/
theorem ringBackwardOpC_exp_eigenpair (ω₁ μ₁ : ℝ) (n : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) (2 * Real.pi) ∧
    ∀ φ : ℝ,
      ringBackwardOpC ω₁ μ₁ (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) φ =
        (((μ₁ * (n : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I * ((ω₁ * (n : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * φ) := by
  refine ⟨fun θ ↦ ?_, fun φ ↦ ?_⟩
  · dsimp only
    have harg : Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) * (θ : ℂ) + (n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_periodic.int_mul n (Complex.I * (n : ℂ) * (θ : ℂ))
  · simpa using ringBackwardOpC_exp_real_freq ω₁ μ₁ (n : ℝ) φ

/-- Exact eigenvalue uniqueness for the $n$-th Fourier mode on the ring. -/
theorem ringBackwardOpC_exp_eigenvalue_iff (ω₁ μ₁ : ℝ) (n : ℤ) (lam : ℂ) :
    (∀ φ : ℝ,
      ringBackwardOpC ω₁ μ₁ (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) φ =
        lam * Complex.exp (Complex.I * (n : ℂ) * φ)) ↔
      lam = ((μ₁ * (n : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I * ((ω₁ * (n : ℝ) : ℝ) : ℂ) := by
  constructor
  · intro h
    have h0 := h 0
    rw [(ringBackwardOpC_exp_eigenpair ω₁ μ₁ n).2 0] at h0
    simpa using h0.symm
  · rintro rfl φ
    exact (ringBackwardOpC_exp_eigenpair ω₁ μ₁ n).2 φ

/-- **Concrete positive witness for decaying-oscillation regression and parabolic ring spectrum**:
for $\omega_1 = 1$, $\mu_1 = -1/2$, baseline $P_0 = 1/(2\pi) > 0$, mode amplitude $c = 1$, and
`ts = ![0, 1]`, exhibits `b : Fin 5 → ℝ` with all five components sign-constrained, zero
least-squares residual, exact recovery `estimatedEigenvalue b = -1/2 + i`, agreement of
`ringBackwardOp` with unit-noise `itoGenerator`, and parabolic eigenvalues
`(estimatedEigenvalue b).re * n^2 + i * ... * n`. -/
theorem ring_parabolic_spectrum_witness :
    let ω₁ : ℝ := 1
    let μ₁ : ℝ := -(1 / 2 : ℝ)
    let P₀ : ℝ := 1 / (2 * Real.pi)
    let ts : Fin 2 → ℝ := ![0, 1]
    ∃ b : Fin 5 → ℝ,
      0 < b 0 ∧ 0 < b 1 ∧ 0 < b 2 ∧ 0 < b 3 ∧ 0 < -b 4 ∧
      eigenvalueLSQObj
        (fun j ↦ P₀ + 2 * (Complex.exp ((μ₁ + Complex.I * ω₁) * ts j) * (1 : ℂ)).re) ts b = 0 ∧
      estimatedEigenvalue b = (μ₁ : ℂ) + Complex.I * (ω₁ : ℂ) ∧
      (∀ u φ, ringBackwardOp ω₁ μ₁ u φ =
        ProbabilityTheory.itoGenerator (fun _ ↦ ω₁) (fun _ ↦ 1) u φ) ∧
      (∀ n : ℤ,
        Function.Periodic (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) (2 * Real.pi) ∧
        ∀ φ : ℝ,
          ringBackwardOpC ω₁ μ₁ (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) φ =
            ((((estimatedEigenvalue b).re * (n : ℝ) ^ 2 : ℝ) : ℂ) +
              Complex.I * (((estimatedEigenvalue b).im * (n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (n : ℂ) * φ)) := by
  intro ω₁ μ₁ P₀ ts
  have hP₀ : 0 < P₀ := div_pos one_pos Real.two_pi_pos
  have hμ : μ₁ < 0 := by norm_num [μ₁]
  obtain ⟨b, hb0, hb1, hb2, hb3, hb4, _, hzero, _, heig⟩ :=
    exact_single_mode_eigenvalue_recovery ts hP₀ hμ one_pos (c := 1) one_ne_zero
  have hre : (estimatedEigenvalue b).re = μ₁ := by rw [heig]; simp
  have him : (estimatedEigenvalue b).im = ω₁ := by rw [heig]; simp [ω₁]
  refine ⟨b, hb0, hb1, hb2, hb3, hb4, hzero, heig, fun u φ ↦ ?_, fun n ↦ ?_⟩
  · have hsqrt : Real.sqrt (-2 * μ₁) = 1 := by norm_num [μ₁]
    have hito := ringBackwardOp_eq_itoGenerator ω₁ hμ.le u φ
    rwa [hsqrt] at hito
  · obtain ⟨hper, heig_n⟩ := ringBackwardOpC_exp_eigenpair ω₁ μ₁ n
    refine ⟨hper, fun φ ↦ ?_⟩
    rw [hre, him]
    exact heig_n φ

/-- **Negative spectral witness (non-periodicity)**: the half-integer mode
$\theta \mapsto e^{i \theta / 2}$ satisfies the differential eigenfunction relation for
`ringBackwardOpC ω₁ μ₁`, yet fails `2π`-periodicity because $u(2\pi) = -1 \ne 1 = u(0)$. -/
theorem not_periodic_half_exp (ω₁ μ₁ : ℝ) :
    (∀ φ : ℝ,
      ringBackwardOpC ω₁ μ₁
        (fun θ : ℝ ↦ Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ) * θ)) φ =
        (((μ₁ * (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((ω₁ * (1 / 2 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ) * φ)) ∧
    ¬ Function.Periodic
        (fun θ : ℝ ↦ Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ) * θ)) (2 * Real.pi) := by
  refine ⟨fun φ ↦ ringBackwardOpC_exp_real_freq ω₁ μ₁ (1 / 2) φ, fun hper ↦ ?_⟩
  have h0 := hper 0
  dsimp only at h0
  have harg : Complex.I * ((1 / 2 : ℝ) : ℂ) * ((0 + 2 * Real.pi : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_mul_I] at h0
  norm_num at h0

/-- **Negative spectral witness (wrong eigenvalue)**: any `lam ≠ μ₁ n² + i ω₁ n` fails the
`ringBackwardOpC` eigenpair condition; concretely, `-1/2 + 2i` is not an eigenvalue of the
$n = 1$ mode for `ω₁ = 1, μ₁ = -1/2`. -/
theorem ring_wrong_eigenvalue_witness :
    (∀ (ω₁ μ₁ : ℝ) (n : ℤ) (lam : ℂ),
      lam ≠ ((μ₁ * (n : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I * ((ω₁ * (n : ℝ) : ℝ) : ℂ) →
      ¬ ∀ φ : ℝ,
        ringBackwardOpC ω₁ μ₁ (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) φ =
          lam * Complex.exp (Complex.I * (n : ℂ) * φ)) ∧
    ¬ ∀ φ : ℝ,
      ringBackwardOpC 1 (-(1 / 2 : ℝ)) (fun θ : ℝ ↦ Complex.exp (Complex.I * (1 : ℤ) * θ)) φ =
        ((-(1 / 2 : ℝ) : ℂ) + 2 * Complex.I) * Complex.exp (Complex.I * (1 : ℤ) * φ) := by
  have hgen : ∀ (ω₁ μ₁ : ℝ) (n : ℤ) (lam : ℂ),
      lam ≠ ((μ₁ * (n : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I * ((ω₁ * (n : ℝ) : ℝ) : ℂ) →
      ¬ ∀ φ : ℝ,
        ringBackwardOpC ω₁ μ₁ (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) φ =
          lam * Complex.exp (Complex.I * (n : ℂ) * φ) :=
    fun ω₁ μ₁ n lam hne h ↦ hne ((ringBackwardOpC_exp_eigenvalue_iff ω₁ μ₁ n lam).mp h)
  refine ⟨hgen, hgen 1 (-(1 / 2 : ℝ)) 1 ((-(1 / 2 : ℝ) : ℂ) + 2 * Complex.I) ?_⟩
  intro heq
  have him := congrArg Complex.im heq
  simp at him

end RingDiffusion

end Papers.arxiv_2508_20339
