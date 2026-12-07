module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Group.Integral

/-!
# Periodic Lax–Wendroff Advection, 1D1V Initial Ensembles, and Plasma Scaling

Formalizes the periodic second-order Lax--Wendroff advection scheme (mass conservation, quadratic
traveling-wave exactness, von Neumann symbol, exact discrete $L^2$ dissipation, and sharp
$|\nu| \le 1$ CFL stability), 1D1V Vlasov--Poisson initial distribution ensembles
(`ionMaxwellBoltzmann`, `randomCosineInit`, `twoStreamInit`), and ion-to-electron plasma period
scaling $T_i / T_e = \sqrt{m_i / m_e}$ for `arXiv:2509.12220` (`2026-03-13` revision) under
standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Appendix F (`main.tex:3245--3315`) and
  Appendix G (`main.tex:3350--3368`).
-/

public section

namespace Papers.arxiv_2509_12220

open MeasureTheory
open scoped BigOperators NNReal ProbabilityTheory

/-! ## Periodic Second-Order Lax–Wendroff Scheme and CFL Stability -/

/-- Periodic second-order Lax–Wendroff advection step on `Fin N` parameterized by
`NumericalAnalysis.courantNumber a dt dx`. -/
@[expose] noncomputable def laxWendroffPeriodic {N : ℕ} [NeZero N] (a dt dx : ℝ)
    (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  u i - (NumericalAnalysis.courantNumber a dt dx / 2) * (u (i + 1) - u (i - 1)) +
    (NumericalAnalysis.courantNumber a dt dx ^ 2 / 2) * (u (i + 1) - 2 * u i + u (i - 1))
/-- Definitional unfolding of `laxWendroffPeriodic`. -/
theorem laxWendroffPeriodic_def {N : ℕ} [NeZero N] (a dt dx : ℝ) (u : Fin N → ℝ) :
    laxWendroffPeriodic a dt dx u = fun i ↦
      u i - (NumericalAnalysis.courantNumber a dt dx / 2) * (u (i + 1) - u (i - 1)) +
        (NumericalAnalysis.courantNumber a dt dx ^ 2 / 2) *
          (u (i + 1) - 2 * u i + u (i - 1)) := by rfl
/-- Pointwise evaluation of `laxWendroffPeriodic`. -/
@[simp] theorem laxWendroffPeriodic_apply {N : ℕ} [NeZero N] (a dt dx : ℝ) (u : Fin N → ℝ)
    (i : Fin N) :
    laxWendroffPeriodic a dt dx u i =
      u i - (NumericalAnalysis.courantNumber a dt dx / 2) * (u (i + 1) - u (i - 1)) +
        (NumericalAnalysis.courantNumber a dt dx ^ 2 / 2) *
          (u (i + 1) - 2 * u i + u (i - 1)) := by rfl
/-- Explicit finite-difference stencil form of `laxWendroffPeriodic` in
$(a, \Delta t, \Delta x)$. -/
theorem laxWendroffPeriodic_eq_stencil {N : ℕ} [NeZero N] (a dt dx : ℝ) (u : Fin N → ℝ)
    (i : Fin N) :
    laxWendroffPeriodic a dt dx u i =
      u i - (a * dt / (2 * dx)) * (u (i + 1) - u (i - 1)) +
        (a ^ 2 * dt ^ 2 / (2 * dx ^ 2)) * (u (i + 1) - 2 * u i + u (i - 1)) := by
  rw [laxWendroffPeriodic_apply, NumericalAnalysis.courantNumber_apply]; ring

private theorem sum_shift_add_one {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    (∑ i : Fin N, g (i + 1)) = ∑ i : Fin N, g i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin N)) g

private theorem sum_shift_sub_one {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    (∑ i : Fin N, g (i - 1)) = ∑ i : Fin N, g i :=
  Equiv.sum_comp (Equiv.subRight (1 : Fin N)) g

/-- Exact discrete mass conservation $\sum_i (L u)_i = \sum_i u_i$ for periodic Lax–Wendroff. -/
theorem sum_laxWendroffPeriodic {N : ℕ} [NeZero N] (a dt dx : ℝ) (u : Fin N → ℝ) :
    (∑ i : Fin N, laxWendroffPeriodic a dt dx u i) = ∑ i : Fin N, u i := by
  have h1 : (∑ i : Fin N, (u (i + 1) - u (i - 1))) = 0 := by
    rw [Finset.sum_sub_distrib, sum_shift_add_one, sum_shift_sub_one, sub_self]
  have h2 : (∑ i : Fin N, (u (i + 1) - 2 * u i + u (i - 1))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_shift_add_one, sum_shift_sub_one]; ring
  simp_rw [laxWendroffPeriodic_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h1, h2]; ring

/-- Second-order consistency: for any quadratic $g(z) = c_0 + c_1 z + c_2 z^2$ and $\Delta x \ne 0$,
the Lax–Wendroff stencil equals exact advection $g(x - a \Delta t)$ identically. -/
theorem laxWendroff_quadratic_exact (c₀ c₁ c₂ a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    let g := fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2
    g (x - a * dt) =
      g x - (NumericalAnalysis.courantNumber a dt dx / 2) * (g (x + dx) - g (x - dx)) +
        (NumericalAnalysis.courantNumber a dt dx ^ 2 / 2) *
          (g (x + dx) - 2 * g x + g (x - dx)) := by
  dsimp only; rw [NumericalAnalysis.courantNumber_apply]; field_simp [hdx]; ring

/-- Von Neumann Fourier symbol
$G(\nu, \theta) = (1 - \nu^2 (1 - \cos\theta)) - i \nu \sin\theta$. -/
@[expose] noncomputable def laxWendroffSymbol (ν θ : ℝ) : ℂ :=
  ((1 - ν ^ 2 * (1 - Real.cos θ) : ℝ) : ℂ) - Complex.I * ((ν * Real.sin θ : ℝ) : ℂ)
/-- Definitional unfolding of `laxWendroffSymbol`. -/
theorem laxWendroffSymbol_def (ν θ : ℝ) :
    laxWendroffSymbol ν θ =
      ((1 - ν ^ 2 * (1 - Real.cos θ) : ℝ) : ℂ) - Complex.I * ((ν * Real.sin θ : ℝ) : ℂ) := by rfl
/-- Equivalence of `laxWendroffSymbol` with the discrete Fourier stencil on $e^{i\theta}$. -/
theorem laxWendroffSymbol_eq_fourier_stencil (ν θ : ℝ) :
    (1 : ℂ) - ((ν / 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) +
      ((ν ^ 2 / 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) - 2 + Complex.exp (-Complex.I * (θ : ℂ))) =
      laxWendroffSymbol ν θ := by
  have hp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hm : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have hneg : -Complex.I * (θ : ℂ) = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]; push_cast; ring
  rw [hp, hm, laxWendroffSymbol_def]; push_cast; ring
/-- Squared modulus $|G(\nu, \theta)|^2 = 1 - \nu^2 (1 - \nu^2)(1 - \cos\theta)^2$. -/
theorem norm_sq_laxWendroffSymbol (ν θ : ℝ) :
    ‖laxWendroffSymbol ν θ‖ ^ 2 = 1 - ν ^ 2 * (1 - ν ^ 2) * (1 - Real.cos θ) ^ 2 := by
  rw [laxWendroffSymbol_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq θ]

/-- Exact discrete $L^2$ energy identity $\sum_i ((L u)_i)^2 = \sum_i u_i^2 -
\frac{\nu^2 (1 - \nu^2)}{4} \sum_i (u_{i+1} - 2 u_i + u_{i-1})^2$ for `laxWendroffPeriodic`. -/
theorem sum_sq_laxWendroffPeriodic {N : ℕ} [NeZero N] (a dt dx : ℝ) (u : Fin N → ℝ) :
    (∑ i : Fin N, (laxWendroffPeriodic a dt dx u i) ^ 2) =
      (∑ i : Fin N, (u i) ^ 2) -
        (NumericalAnalysis.courantNumber a dt dx ^ 2 *
          (1 - NumericalAnalysis.courantNumber a dt dx ^ 2) / 4) *
          ∑ i : Fin N, (u (i + 1) - 2 * u i + u (i - 1)) ^ 2 := by
  set ν := NumericalAnalysis.courantNumber a dt dx
  set I₀ : ℝ := ∑ i : Fin N, u i ^ 2
  set I₁ : ℝ := ∑ i : Fin N, u i * u (i + 1)
  set I₂ : ℝ := ∑ i : Fin N, u i * u (i + 1 + 1)
  have h0p : (∑ i : Fin N, u (i + 1) ^ 2) = I₀ := sum_shift_add_one fun i ↦ u i ^ 2
  have h0m : (∑ i : Fin N, u (i - 1) ^ 2) = I₀ := sum_shift_sub_one fun i ↦ u i ^ 2
  have h1m : (∑ i : Fin N, u i * u (i - 1)) = I₁ := by
    rw [← sum_shift_add_one (fun i ↦ u i * u (i - 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel_right, mul_comm]
  have h2pm : (∑ i : Fin N, u (i + 1) * u (i - 1)) = I₂ := by
    rw [← sum_shift_add_one (fun i ↦ u (i + 1) * u (i - 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel_right, mul_comm]
  have hrhs : (∑ i : Fin N, (u (i + 1) - 2 * u i + u (i - 1)) ^ 2) =
      6 * I₀ - 8 * I₁ + 2 * I₂ := by
    have hexp : ∀ i : Fin N, (u (i + 1) - 2 * u i + u (i - 1)) ^ 2 =
        u (i + 1) ^ 2 + 4 * u i ^ 2 + u (i - 1) ^ 2 +
          (-4 : ℝ) * (u i * u (i + 1)) + (-4 : ℝ) * (u i * u (i - 1)) +
          2 * (u (i + 1) * u (i - 1)) := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h0p, h0m, h1m, h2pm]
    dsimp [I₀, I₁, I₂]; ring
  have hlhs : (∑ i : Fin N, (laxWendroffPeriodic a dt dx u i) ^ 2) =
      I₀ - (ν ^ 2 * (1 - ν ^ 2) / 4) * (6 * I₀ - 8 * I₁ + 2 * I₂) := by
    have hexp : ∀ i : Fin N, (laxWendroffPeriodic a dt dx u i) ^ 2 =
        u i ^ 2 + (ν ^ 2 / 4 - ν ^ 3 / 2 + ν ^ 4 / 4) * u (i + 1) ^ 2 +
          (ν ^ 2 / 4 + ν ^ 3 / 2 + ν ^ 4 / 4) * u (i - 1) ^ 2 + (-2 * ν ^ 2 + ν ^ 4) * u i ^ 2 +
          (-ν + ν ^ 2 + ν ^ 3 - ν ^ 4) * (u i * u (i + 1)) +
          (ν + ν ^ 2 - ν ^ 3 - ν ^ 4) * (u i * u (i - 1)) +
          (-ν ^ 2 / 2 + ν ^ 4 / 2) * (u (i + 1) * u (i - 1)) := fun i ↦ by
      rw [laxWendroffPeriodic_apply]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h0p, h0m, h1m, h2pm]
    dsimp [I₀, I₁, I₂]; ring
  rw [hlhs, hrhs]
/-- Weighted periodic grid $L^2$ norm-squared dissipation identity for `laxWendroffPeriodic`. -/
theorem periodicGridL2NormSq_laxWendroffPeriodic {N : ℕ} [NeZero N] (a dt dx : ℝ)
    (u : Fin N → ℝ) :
    NumericalAnalysis.periodicGridL2NormSq dx (laxWendroffPeriodic a dt dx u) =
      NumericalAnalysis.periodicGridL2NormSq dx u -
        dx * ((NumericalAnalysis.courantNumber a dt dx ^ 2 *
          (1 - NumericalAnalysis.courantNumber a dt dx ^ 2) / 4) *
          ∑ i : Fin N, (u (i + 1) - 2 * u i + u (i - 1)) ^ 2) := by
  rw [NumericalAnalysis.periodicGridL2NormSq_apply, NumericalAnalysis.periodicGridL2NormSq_apply,
    sum_sq_laxWendroffPeriodic]; ring
/-- CFL $L^2$ stability: for $\Delta x > 0$ and $|\nu| \le 1$, `laxWendroffPeriodic` is
`IsPeriodicL2NonExpansive`. -/
theorem isPeriodicL2NonExpansive_laxWendroffPeriodic {N : ℕ} [NeZero N] {a dt dx : ℝ}
    (hdx : 0 < dx) (hν : |NumericalAnalysis.courantNumber a dt dx| ≤ 1) :
    NumericalAnalysis.IsPeriodicL2NonExpansive dx (laxWendroffPeriodic (N := N) a dt dx) := by
  rw [NumericalAnalysis.isPeriodicL2NonExpansive_iff]; intro u
  rw [NumericalAnalysis.periodicGridL2Norm_apply, NumericalAnalysis.periodicGridL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  rw [periodicGridL2NormSq_laxWendroffPeriodic]
  have hν2 : NumericalAnalysis.courantNumber a dt dx ^ 2 ≤ 1 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hν 2; rwa [sq_abs, one_pow] at hp
  have hdiss : 0 ≤ dx * ((NumericalAnalysis.courantNumber a dt dx ^ 2 *
      (1 - NumericalAnalysis.courantNumber a dt dx ^ 2) / 4) *
      ∑ i : Fin N, (u (i + 1) - 2 * u i + u (i - 1)) ^ 2) :=
    mul_nonneg hdx.le (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hν2))
      (by norm_num)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith
/-- Sharpness of $|\nu| \le 1$: for $\Delta x > 0$ and $1 < |\nu|$, `laxWendroffPeriodic` on
`Fin 2` amplifies $u = (1, -1)$ and fails `IsPeriodicL2NonExpansive`. -/
theorem not_isPeriodicL2NonExpansive_laxWendroffPeriodic_of_one_lt {a dt dx : ℝ}
    (hdx : 0 < dx) (hν : 1 < |NumericalAnalysis.courantNumber a dt dx|) :
    ¬ NumericalAnalysis.IsPeriodicL2NonExpansive dx (laxWendroffPeriodic (N := 2) a dt dx) := by
  rw [NumericalAnalysis.isPeriodicL2NonExpansive_iff]; push Not
  refine ⟨![1, -1], ?_⟩
  set u : Fin 2 → ℝ := ![1, -1]
  have hu_sq : (∑ i : Fin 2, (u i) ^ 2) = 2 := by rw [Fin.sum_univ_two]; norm_num [u]
  have hu_diff : (∑ i : Fin 2, (u (i + 1) - 2 * u i + u (i - 1)) ^ 2) = 32 := by
    rw [Fin.sum_univ_two, show (0 : Fin 2) + 1 = 1 by decide, show (0 : Fin 2) - 1 = 1 by decide,
      show (1 : Fin 2) + 1 = 0 by decide, show (1 : Fin 2) - 1 = 0 by decide]; norm_num [u]
  have hν_sq : 1 < NumericalAnalysis.courantNumber a dt dx ^ 2 := by
    have hlt := pow_lt_pow_left₀ hν zero_le_one (by decide : 2 ≠ 0); rwa [sq_abs, one_pow] at hlt
  have hsq_lt : NumericalAnalysis.periodicGridL2NormSq dx u <
      NumericalAnalysis.periodicGridL2NormSq dx (laxWendroffPeriodic a dt dx u) := by
    rw [periodicGridL2NormSq_laxWendroffPeriodic, NumericalAnalysis.periodicGridL2NormSq_apply,
      hu_sq, hu_diff]
    have hneg : NumericalAnalysis.courantNumber a dt dx ^ 2 *
        (1 - NumericalAnalysis.courantNumber a dt dx ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith
  rw [NumericalAnalysis.periodicGridL2Norm_apply, NumericalAnalysis.periodicGridL2Norm_apply]
  exact Real.sqrt_lt_sqrt (NumericalAnalysis.periodicGridL2NormSq_nonneg hdx.le u) hsq_lt

/-! ## 1D1V Initial Distributions: Maxwell–Boltzmann Ions, Cosine Superposition, and Two-Stream -/

/-- Stationary 1D Maxwell–Boltzmann ion distribution via `ProbabilityTheory.gaussianPDFReal`. -/
@[expose] noncomputable def ionMaxwellBoltzmann (v_th v : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (.mk (v_th ^ 2) (sq_nonneg v_th)) v
/-- Definitional unfolding of `ionMaxwellBoltzmann`. -/
theorem ionMaxwellBoltzmann_def (v_th v : ℝ) :
    ionMaxwellBoltzmann v_th v =
      ProbabilityTheory.gaussianPDFReal 0 (.mk (v_th ^ 2) (sq_nonneg v_th)) v := by rfl
/-- Explicit formula $(2\pi v_{\mathrm{th}}^2)^{-1/2} \exp(-v^2 / (2 v_{\mathrm{th}}^2))$. -/
theorem ionMaxwellBoltzmann_eq_exp (v_th v : ℝ) :
    ionMaxwellBoltzmann v_th v =
      (Real.sqrt (2 * Real.pi * v_th ^ 2))⁻¹ * Real.exp (-v ^ 2 / (2 * v_th ^ 2)) := by
  have hv :=
    congrFun (ProbabilityTheory.gaussianPDFReal_def 0 (.mk (v_th ^ 2) (sq_nonneg v_th))) v
  rw [ionMaxwellBoltzmann_def, hv]; simp [sub_zero]
/-- Pointwise nonnegativity of `ionMaxwellBoltzmann`. -/
theorem ionMaxwellBoltzmann_nonneg (v_th v : ℝ) : 0 ≤ ionMaxwellBoltzmann v_th v := by
  rw [ionMaxwellBoltzmann_def]
  exact ProbabilityTheory.gaussianPDFReal_nonneg 0 (.mk (v_th ^ 2) (sq_nonneg v_th)) v
/-- Velocity integrability of `ionMaxwellBoltzmann`. -/
theorem integrable_ionMaxwellBoltzmann (v_th : ℝ) :
    Integrable (ionMaxwellBoltzmann v_th) volume := by
  rw [funext (ionMaxwellBoltzmann_def v_th)]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 (.mk (v_th ^ 2) (sq_nonneg v_th))
/-- Exact unit velocity normalization $\int_{\mathbb{R}} f_i(v)\,dv = 1$ for
$v_{\mathrm{th}} > 0$. -/
theorem integral_ionMaxwellBoltzmann_eq_one {v_th : ℝ} (hv : 0 < v_th) :
    (∫ v : ℝ, ionMaxwellBoltzmann v_th v) = 1 := by
  simp_rw [ionMaxwellBoltzmann_def]
  refine ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 fun h0 ↦ ?_
  have hsq : v_th ^ 2 = 0 := congrArg NNReal.toReal h0; nlinarith

/-- Randomized cosine-superposition initial electron distribution. -/
@[expose] noncomputable def randomCosineInit (m_x m_v : ℕ) (φ : Fin m_x → Fin m_v →
  ℝ) (x v : ℝ) : ℝ :=
  (1 + ∑ n_x : Fin m_x, ∑ n_v : Fin m_v,
    Real.cos (2 * Real.pi * ((n_x : ℝ) * x + (n_v : ℝ) * v) + φ n_x n_v)) ^ 2
/-- Definitional unfolding of `randomCosineInit`. -/
theorem randomCosineInit_def (m_x m_v : ℕ) (φ : Fin m_x → Fin m_v → ℝ) (x v : ℝ) :
    randomCosineInit m_x m_v φ x v =
      (1 + ∑ n_x : Fin m_x, ∑ n_v : Fin m_v,
        Real.cos (2 * Real.pi * ((n_x : ℝ) * x + (n_v : ℝ) * v) + φ n_x n_v)) ^ 2 := by rfl
/-- Pointwise nonnegativity of `randomCosineInit`. -/
theorem randomCosineInit_nonneg (m_x m_v : ℕ) (φ : Fin m_x → Fin m_v → ℝ) (x v : ℝ) :
    0 ≤ randomCosineInit m_x m_v φ x v := by rw [randomCosineInit_def]; exact sq_nonneg _
/-- Spatial integer-period invariance $f_e(x + z, v, 0) = f_e(x, v, 0)$ ($z \in \mathbb{Z}$). -/
theorem randomCosineInit_periodic_int_x (m_x m_v : ℕ) (φ : Fin m_x → Fin m_v → ℝ)
    (z : ℤ) (x v : ℝ) :
    randomCosineInit m_x m_v φ (x + (z : ℝ)) v = randomCosineInit m_x m_v φ x v := by
  simp only [randomCosineInit_def]; congr 2
  refine Finset.sum_congr rfl fun n_x _ ↦ Finset.sum_congr rfl fun n_v _ ↦ ?_
  have harg : 2 * Real.pi * ((n_x : ℝ) * (x + (z : ℝ)) + (n_v : ℝ) * v) + φ n_x n_v =
      (2 * Real.pi * ((n_x : ℝ) * x + (n_v : ℝ) * v) + φ n_x n_v) +
        (((n_x : ℤ) * z : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Counter-propagating two-stream initial electron distribution via `gaussianPDFReal`. -/
@[expose] noncomputable def twoStreamInit (A₁ A₂ k φ₁ φ₂ v_bar x v : ℝ) : ℝ :=
  (1 + A₁ * Real.cos (k * x + φ₁) + A₂ * Real.cos (2 * k * x + φ₂)) * (1 / 2) *
    (ProbabilityTheory.gaussianPDFReal v_bar 1 v +
      ProbabilityTheory.gaussianPDFReal (-v_bar) 1 v)
/-- Definitional unfolding of `twoStreamInit`. -/
theorem twoStreamInit_def (A₁ A₂ k φ₁ φ₂ v_bar x v : ℝ) :
    twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v =
      (1 + A₁ * Real.cos (k * x + φ₁) + A₂ * Real.cos (2 * k * x + φ₂)) * (1 / 2) *
        (ProbabilityTheory.gaussianPDFReal v_bar 1 v +
          ProbabilityTheory.gaussianPDFReal (-v_bar) 1 v) := by rfl
/-- Equivalence of `twoStreamInit` with the explicit counter-propagating Gaussian beam formula. -/
theorem twoStreamInit_eq_exp (A₁ A₂ k φ₁ φ₂ v_bar x v : ℝ) :
    twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v =
      (1 + A₁ * Real.cos (k * x + φ₁) + A₂ * Real.cos (2 * k * x + φ₂)) *
        (1 / (2 * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-(v - v_bar) ^ 2 / 2) + Real.exp (-(v + v_bar) ^ 2 / 2)) := by
  rw [twoStreamInit_def, congrFun (ProbabilityTheory.gaussianPDFReal_def v_bar 1) v,
    congrFun (ProbabilityTheory.gaussianPDFReal_def (-v_bar) 1) v]
  simp only [NNReal.coe_one, mul_one, sub_neg_eq_add]; ring
/-- Velocity-reflection symmetry $f_e(x, -v, 0) = f_e(x, v, 0)$ of `twoStreamInit`. -/
theorem twoStreamInit_neg_vel (A₁ A₂ k φ₁ φ₂ v_bar x v : ℝ) :
    twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x (-v) = twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v := by
  rw [twoStreamInit_eq_exp, twoStreamInit_eq_exp,
    show (-v - v_bar) ^ 2 = (v + v_bar) ^ 2 by ring,
    show (-v + v_bar) ^ 2 = (v - v_bar) ^ 2 by ring,
    add_comm (Real.exp (-(v + v_bar) ^ 2 / 2))]
/-- Pointwise nonnegativity of `twoStreamInit` whenever $|A_1| + |A_2| \le 1$. -/
theorem twoStreamInit_nonneg {A₁ A₂ : ℝ} (hA : |A₁| + |A₂| ≤ 1) (k φ₁ φ₂ v_bar x v : ℝ) :
    0 ≤ twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v := by
  rw [twoStreamInit_def]
  have hc1 : |A₁ * Real.cos (k * x + φ₁)| ≤ |A₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg A₁) (Real.abs_cos_le_one _)
  have hc2 : |A₂ * Real.cos (2 * k * x + φ₂)| ≤ |A₂| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg A₂) (Real.abs_cos_le_one _)
  have hmod : 0 ≤ 1 + A₁ * Real.cos (k * x + φ₁) + A₂ * Real.cos (2 * k * x + φ₂) := by
    linarith [neg_abs_le (A₁ * Real.cos (k * x + φ₁)),
      neg_abs_le (A₂ * Real.cos (2 * k * x + φ₂))]
  exact mul_nonneg (mul_nonneg hmod (by norm_num))
    (add_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg v_bar 1 v)
      (ProbabilityTheory.gaussianPDFReal_nonneg (-v_bar) 1 v))
/-- Admissibility $|A_1| + |A_2| \le 1$ and global nonnegativity across the sampled two-stream box
$\varepsilon_0 = 5 \times 10^{-3}$, $\delta_\varepsilon \in [-0.10, 0.10]$, $r \in [0.05, 0.10]$. -/
theorem twoStream_ensemble_amplitudes_admissible {δ_ε r : ℝ}
    (hδ : δ_ε ∈ Set.Icc (-0.10 : ℝ) 0.10) (hr : r ∈ Set.Icc (0.05 : ℝ) 0.10) :
    let ε := (5e-3 : ℝ) * (1 + δ_ε)
    |ε| + |ε * r| ≤ 1 ∧
      ∀ k φ₁ φ₂ v_bar x v : ℝ, 0 ≤ twoStreamInit ε (ε * r) k φ₁ φ₂ v_bar x v := by
  rcases hδ with ⟨hδ_lo, hδ_hi⟩; rcases hr with ⟨hr_lo, hr_hi⟩; dsimp only
  have hε_nonneg : 0 ≤ (5e-3 : ℝ) * (1 + δ_ε) := by nlinarith
  have hbound : |(5e-3 : ℝ) * (1 + δ_ε)| + |(5e-3 : ℝ) * (1 + δ_ε) * r| ≤ 1 := by
    rw [abs_of_nonneg hε_nonneg, abs_of_nonneg (mul_nonneg hε_nonneg (by linarith))]; nlinarith
  exact ⟨hbound, fun k φ₁ φ₂ v_bar x v ↦ twoStreamInit_nonneg hbound k φ₁ φ₂ v_bar x v⟩
/-- Velocity integrability of `twoStreamInit` at every spatial position $x$. -/
theorem integrable_twoStreamInit (A₁ A₂ k φ₁ φ₂ v_bar x : ℝ) :
    Integrable (twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x) volume := by
  rw [funext (twoStreamInit_def A₁ A₂ k φ₁ φ₂ v_bar x)]
  exact ((ProbabilityTheory.integrable_gaussianPDFReal v_bar 1).add
    (ProbabilityTheory.integrable_gaussianPDFReal (-v_bar) 1)).const_mul _
/-- Exact zeroth velocity moment $\int f_e(x, v, 0)\,dv = 1 + A_1\cos(kx+\phi_1) +
A_2\cos(2kx+\phi_2)$ of `twoStreamInit`. -/
theorem integral_twoStreamInit (A₁ A₂ k φ₁ φ₂ v_bar x : ℝ) :
    (∫ v : ℝ, twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v) =
      1 + A₁ * Real.cos (k * x + φ₁) + A₂ * Real.cos (2 * k * x + φ₂) := by
  simp_rw [twoStreamInit_def]
  rw [integral_const_mul, integral_add (ProbabilityTheory.integrable_gaussianPDFReal v_bar 1)
    (ProbabilityTheory.integrable_gaussianPDFReal (-v_bar) 1),
    ProbabilityTheory.integral_gaussianPDFReal_eq_one v_bar one_ne_zero,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one (-v_bar) one_ne_zero]; ring

private theorem integrable_mul_gaussianPDFReal_unit (μ : ℝ) :
    Integrable (fun v : ℝ ↦ v * ProbabilityTheory.gaussianPDFReal μ 1 v) volume := by
  have hshift : Integrable (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
    refine (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := 1) (by norm_num)).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [Real.rpow_one]
  have hcentered : Integrable (fun u : ℝ ↦
      (u + μ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))) volume := by
    refine ((hshift.const_mul (Real.sqrt (2 * Real.pi))⁻¹).add
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul μ)).congr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.add_apply]; rw [congrFun (ProbabilityTheory.gaussianPDFReal_def 0 1) u]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -(1 / 2 : ℝ) * u ^ 2 = -u ^ 2 / 2 by ring]; ring
  refine (hcentered.comp_sub_right μ).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]; rw [congrFun (ProbabilityTheory.gaussianPDFReal_def μ 1) v]
  simp only [NNReal.coe_one, mul_one, sub_add_cancel]

/-- Velocity integrability of $v \mapsto v f_e(x, v, 0)$ for `twoStreamInit`. -/
theorem integrable_mul_twoStreamInit (A₁ A₂ k φ₁ φ₂ v_bar x : ℝ) :
    Integrable (fun v : ℝ ↦ v * twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v) volume := by
  have hrew : (fun v : ℝ ↦ v * twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v) =
      fun v ↦ ((1 + A₁ * Real.cos (k * x + φ₁) + A₂ * Real.cos (2 * k * x + φ₂)) * (1 / 2)) *
        (v * ProbabilityTheory.gaussianPDFReal v_bar 1 v +
          v * ProbabilityTheory.gaussianPDFReal (-v_bar) 1 v) := by
    ext v; rw [twoStreamInit_def]; ring
  rw [hrew]
  exact ((integrable_mul_gaussianPDFReal_unit v_bar).add
    (integrable_mul_gaussianPDFReal_unit (-v_bar))).const_mul _
/-- Exact zero first velocity moment $\int v f_e(x, v, 0)\,dv = 0$ of `twoStreamInit`. -/
theorem integral_mul_twoStreamInit_eq_zero (A₁ A₂ k φ₁ φ₂ v_bar x : ℝ) :
    (∫ v : ℝ, v * twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v) = 0 := by
  set g : ℝ → ℝ := fun v ↦ v * twoStreamInit A₁ A₂ k φ₁ φ₂ v_bar x v
  have hodd : ∀ v : ℝ, g (-v) = -g v := fun v ↦ by simp only [g, twoStreamInit_neg_vel, neg_mul]
  have hneg : (∫ v : ℝ, g (-v)) = ∫ v : ℝ, g v := integral_neg_eq_self g volume
  have hneg2 : (∫ v : ℝ, g (-v)) = -∫ v : ℝ, g v := by simp_rw [hodd]; exact integral_neg g
  linarith

/-! ## Plasma Frequency and Ion-to-Electron Period Scaling -/

/-- Species plasma frequency $\omega_{p,s} = \sqrt{n_s q_s^2 / (\varepsilon_0 m_s)}$. -/
@[expose] noncomputable def plasmaFreq (n_s q_s ε₀ m_s : ℝ) : ℝ :=
  Real.sqrt (n_s * q_s ^ 2 / (ε₀ * m_s))
/-- Definitional unfolding of `plasmaFreq`. -/
theorem plasmaFreq_def (n_s q_s ε₀ m_s : ℝ) :
    plasmaFreq n_s q_s ε₀ m_s = Real.sqrt (n_s * q_s ^ 2 / (ε₀ * m_s)) := by rfl
/-- Species plasma oscillation period $T_s = 2\pi / \omega_{p,s}$. -/
@[expose] noncomputable def plasmaPeriod (n_s q_s ε₀ m_s : ℝ) : ℝ :=
  2 * Real.pi / plasmaFreq n_s q_s ε₀ m_s
/-- Definitional unfolding of `plasmaPeriod`. -/
theorem plasmaPeriod_def (n_s q_s ε₀ m_s : ℝ) :
    plasmaPeriod n_s q_s ε₀ m_s = 2 * Real.pi / plasmaFreq n_s q_s ε₀ m_s := by rfl
/-- Positivity of `plasmaFreq` for positive density, permittivity, mass, and nonzero charge. -/
theorem plasmaFreq_pos {n_s q_s ε₀ m_s : ℝ} (hn : 0 < n_s) (hq : q_s ≠ 0) (hε : 0 < ε₀)
    (hm : 0 < m_s) : 0 < plasmaFreq n_s q_s ε₀ m_s := by
  rw [plasmaFreq_def]; have hq2 : 0 < q_s ^ 2 := sq_pos_of_ne_zero hq; positivity
/-- Positivity of `plasmaPeriod` for positive density, permittivity, mass, and nonzero charge. -/
theorem plasmaPeriod_pos {n_s q_s ε₀ m_s : ℝ} (hn : 0 < n_s) (hq : q_s ≠ 0) (hε : 0 < ε₀)
    (hm : 0 < m_s) : 0 < plasmaPeriod n_s q_s ε₀ m_s := by
  rw [plasmaPeriod_def]; exact div_pos (mul_pos two_pos Real.pi_pos) (plasmaFreq_pos hn hq hε hm)
/-- Charge-sign invariance $\omega_{p,s}(q_1) = \omega_{p,s}(q_2)$ whenever $|q_1| = |q_2|$. -/
theorem plasmaFreq_eq_of_abs_eq (n_s : ℝ) {q₁ q₂ : ℝ} (hq : |q₁| = |q₂|) (ε₀ m_s : ℝ) :
    plasmaFreq n_s q₁ ε₀ m_s = plasmaFreq n_s q₂ ε₀ m_s := by
  have hsq : q₁ ^ 2 = q₂ ^ 2 := by rw [← sq_abs q₁, ← sq_abs q₂, hq]
  rw [plasmaFreq_def, plasmaFreq_def, hsq]
/-- Exact ion-to-electron plasma period ratio $T_i / T_e = \sqrt{m_i / m_e}$. -/
theorem plasmaPeriod_div_plasmaPeriod {n q_i q_e ε₀ m_i m_e : ℝ}
    (hn : 0 < n) (hε : 0 < ε₀) (hm_e : 0 < m_e) (hm_i : 0 < m_i)
    (hq_eq : |q_i| = |q_e|) (hq_e : q_e ≠ 0) :
    plasmaPeriod n q_i ε₀ m_i / plasmaPeriod n q_e ε₀ m_e = Real.sqrt (m_i / m_e) := by
  have hq_i : q_i ≠ 0 := by intro h0; apply hq_e; rw [← abs_eq_zero, ← hq_eq, h0, abs_zero]
  have hω_i : 0 < plasmaFreq n q_i ε₀ m_i := plasmaFreq_pos hn hq_i hε hm_i
  have hω_e : 0 < plasmaFreq n q_e ε₀ m_e := plasmaFreq_pos hn hq_e hε hm_e
  have htwo_pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdiv : plasmaPeriod n q_i ε₀ m_i / plasmaPeriod n q_e ε₀ m_e =
      plasmaFreq n q_e ε₀ m_e / plasmaFreq n q_i ε₀ m_i := by
    rw [plasmaPeriod_def, plasmaPeriod_def]; field_simp [hω_i.ne', hω_e.ne', htwo_pi]
  rw [hdiv, plasmaFreq_eq_of_abs_eq n hq_eq ε₀ m_i, plasmaFreq_def, plasmaFreq_def,
    ← Real.sqrt_div (by positivity)]
  congr 1; have hq2 : q_e ^ 2 ≠ 0 := pow_ne_zero 2 hq_e
  field_simp [hn.ne', hε.ne', hm_e.ne', hm_i.ne', hq2]
/-- Heavier ions ($m_i > m_e$) oscillate with strictly longer plasma period ($T_i > T_e$). -/
theorem plasmaPeriod_lt_of_mass_lt {n q_i q_e ε₀ m_i m_e : ℝ}
    (hn : 0 < n) (hε : 0 < ε₀) (hm_e : 0 < m_e) (hm : m_e < m_i)
    (hq_eq : |q_i| = |q_e|) (hq_e : q_e ≠ 0) :
    plasmaPeriod n q_e ε₀ m_e < plasmaPeriod n q_i ε₀ m_i := by
  have hm_i : 0 < m_i := hm_e.trans hm
  have hTe : 0 < plasmaPeriod n q_e ε₀ m_e := plasmaPeriod_pos hn hq_e hε hm_e
  have hrat := plasmaPeriod_div_plasmaPeriod hn hε hm_e hm_i hq_eq hq_e
  have hone : 1 < Real.sqrt (m_i / m_e) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hm_e).mpr hm)
  rw [← hrat, one_lt_div hTe] at hone; exact hone
/-- Reduced mass ratio $m_i = 25 m_e$ yields exact five-fold separation $T_i = 5 T_e$. -/
theorem plasmaPeriod_mass_ratio_twenty_five {n q_i q_e ε₀ m_i m_e : ℝ}
    (hn : 0 < n) (hε : 0 < ε₀) (hm_e : 0 < m_e) (hm : m_i = 25 * m_e)
    (hq_eq : |q_i| = |q_e|) (hq_e : q_e ≠ 0) :
    plasmaPeriod n q_i ε₀ m_i = 5 * plasmaPeriod n q_e ε₀ m_e := by
  have hm_i : 0 < m_i := by linarith
  have hTe : plasmaPeriod n q_e ε₀ m_e ≠ 0 := (plasmaPeriod_pos hn hq_e hε hm_e).ne'
  have hrat := plasmaPeriod_div_plasmaPeriod hn hε hm_e hm_i hq_eq hq_e
  have h25 : m_i / m_e = 25 := by rw [hm]; exact mul_div_cancel_right₀ 25 hm_e.ne'
  rw [h25, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrat
  exact (div_eq_iff hTe).mp hrat
/-- Normalized dimensionless electron plasma units ($n_e = 1$, $q_e = \pm 1$, $\varepsilon_0 = 1$,
$m_e = 1$) yield $\omega_{pe} = 1$ and $T_e = 2\pi$. -/
theorem plasmaFreq_and_period_normalized_units :
    plasmaFreq 1 1 1 1 = 1 ∧ plasmaPeriod 1 1 1 1 = 2 * Real.pi ∧
      plasmaFreq 1 (-1) 1 1 = 1 ∧ plasmaPeriod 1 (-1) 1 1 = 2 * Real.pi := by
  have h1 : plasmaFreq 1 1 1 1 = 1 := by rw [plasmaFreq_def]; norm_num
  have h2 : plasmaFreq 1 (-1) 1 1 = 1 := by rw [plasmaFreq_def]; norm_num
  exact ⟨h1, by rw [plasmaPeriod_def, h1, div_one], h2, by rw [plasmaPeriod_def, h2, div_one]⟩


/-- Periodic-grid second-order quadratic advection exactness: when `u` samples a quadratic profile
`g z = c₀ + c₁ * z + c₂ * z ^ 2` at `NumericalAnalysis.uniformGridNode dx`,
`laxWendroffPeriodic a dt dx u i` equals `g (uniformGridNode dx i - a * dt)` at every interior
grid node `0 < i.1` with `i.1 + 1 < N`. -/
theorem laxWendroffPeriodic_eq_quadratic_advection {N : ℕ} [NeZero N]
    (c₀ c₁ c₂ a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (i : Fin N)
    (hlo : 0 < i.1) (hhi : i.1 + 1 < N) :
    let g := fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2
    laxWendroffPeriodic a dt dx (fun j ↦ g (NumericalAnalysis.uniformGridNode dx j)) i =
      g (NumericalAnalysis.uniformGridNode dx i - a * dt) := by
  intro g
  have h1N : (1 : Fin N).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hp : NumericalAnalysis.uniformGridNode dx (((i + 1 : Fin N) : ℕ) : ℤ) =
      NumericalAnalysis.uniformGridNode dx (i.1 : ℤ) + dx := by
    have hadd : (i + 1 : Fin N).1 = i.1 + 1 := by rw [Fin.val_add, h1N, Nat.mod_eq_of_lt hhi]
    simp only [NumericalAnalysis.uniformGridNode_apply]; rw [hadd]; push_cast; ring
  have hm : NumericalAnalysis.uniformGridNode dx (((i - 1 : Fin N) : ℕ) : ℤ) =
      NumericalAnalysis.uniformGridNode dx (i.1 : ℤ) - dx := by
    have hsub : (i - 1 : Fin N).1 = i.1 - 1 := by
      rw [Fin.val_sub, h1N]
      rw [show N - 1 + i.1 = N + (i.1 - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    simp only [NumericalAnalysis.uniformGridNode_apply]; rw [hsub,
      Int.ofNat_sub hlo]; push_cast; ring
  rw [laxWendroffPeriodic_apply]
  change g (NumericalAnalysis.uniformGridNode dx (i.1 : ℤ)) -
      NumericalAnalysis.courantNumber a dt dx / 2 *
        (g (NumericalAnalysis.uniformGridNode dx (((i + 1 : Fin N) : ℕ) : ℤ)) -
          g (NumericalAnalysis.uniformGridNode dx (((i - 1 : Fin N) : ℕ) : ℤ))) +
      NumericalAnalysis.courantNumber a dt dx ^ 2 / 2 *
        (g (NumericalAnalysis.uniformGridNode dx (((i + 1 : Fin N) : ℕ) : ℤ)) -
          2 * g (NumericalAnalysis.uniformGridNode dx (i.1 : ℤ)) +
          g (NumericalAnalysis.uniformGridNode dx (((i - 1 : Fin N) : ℕ) : ℤ))) =
    g (NumericalAnalysis.uniformGridNode dx (i.1 : ℤ) - a * dt)
  rw [hp, hm, ← laxWendroff_quadratic_exact c₀ c₁ c₂ a dt hdx
    (NumericalAnalysis.uniformGridNode dx (i.1 : ℤ))]

/-- Canonical three-point Lax–Wendroff advection stencil weights on `{-1, 0, 1}` at Courant
number `ν`. -/
@[expose] noncomputable def laxWendroffStencilWeights (ν : ℝ) (k : ℤ) : ℝ :=
  if k = -1 then (ν + ν ^ 2) / 2
  else if k = 0 then 1 - ν ^ 2
  else if k = 1 then (ν ^ 2 - ν) / 2
  else 0
/-- Definitional unfolding of `laxWendroffStencilWeights`. -/
theorem laxWendroffStencilWeights_def (ν : ℝ) :
    laxWendroffStencilWeights ν = fun k : ℤ ↦
      if k = -1 then (ν + ν ^ 2) / 2
      else if k = 0 then 1 - ν ^ 2
      else if k = 1 then (ν ^ 2 - ν) / 2
      else 0 := by rfl
/-- Pointwise evaluation of `laxWendroffStencilWeights`. -/
@[simp] theorem laxWendroffStencilWeights_apply (ν : ℝ) (k : ℤ) :
    laxWendroffStencilWeights ν k =
      if k = -1 then (ν + ν ^ 2) / 2
      else if k = 0 then 1 - ν ^ 2
      else if k = 1 then (ν ^ 2 - ν) / 2
      else 0 := by rfl
/-- Second-order advection stencil accuracy of `laxWendroffStencilWeights` for every Courant
number `ν`, via `NumericalAnalysis.FiniteVolume.isSecondOrderAdvectionStencil_laxWendroff`. -/
theorem isSecondOrderAdvectionStencil_laxWendroffWeights (ν : ℝ) :
    NumericalAnalysis.FiniteVolume.IsSecondOrderAdvectionStencil ν
      ({(-1 : ℤ), 0, 1} : Finset ℤ) (laxWendroffStencilWeights ν) := by
  simpa only [laxWendroffStencilWeights_def] using
    NumericalAnalysis.FiniteVolume.isSecondOrderAdvectionStencil_laxWendroff ν

private theorem fin_intCast_add_one {N : ℕ} [NeZero N] (i : Fin N) :
    Fin.intCast (n := N) ((i.1 : ℤ) + 1) = i + 1 := by
  open Fin.CommRing in
  exact show (((i.1 : ℤ) + 1 : ℤ) : Fin N) = i + 1 by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, Fin.cast_val_eq_self]

private theorem fin_intCast_sub_one {N : ℕ} [NeZero N] (i : Fin N) :
    Fin.intCast (n := N) ((i.1 : ℤ) - 1) = i - 1 := by
  open Fin.CommRing in
  exact show (((i.1 : ℤ) - 1 : ℤ) : Fin N) = i - 1 by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Fin.cast_val_eq_self]

/-- Bridge between `laxWendroffPeriodic` on `Fin N` and the canonical linear stencil update
`NumericalAnalysis.FiniteVolume.linearStencilStep` on `ℤ → ℝ` along periodic extension
`j ↦ u (Fin.intCast (n := N) j)`. -/
theorem laxWendroffPeriodic_eq_linearStencilStep {N : ℕ} [NeZero N] (a dt dx : ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    laxWendroffPeriodic a dt dx u i =
      NumericalAnalysis.FiniteVolume.linearStencilStep ({(-1 : ℤ), 0, 1} : Finset ℤ)
        (laxWendroffStencilWeights (NumericalAnalysis.courantNumber a dt dx))
        (fun j : ℤ ↦ u (Fin.intCast (n := N) j)) (i.1 : ℤ) := by
  rw [NumericalAnalysis.FiniteVolume.linearStencilStep_def]
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    laxWendroffStencilWeights_apply]
  have h0 : Fin.intCast (n := N) ((i.1 : ℤ) + 0) = i := by
    open Fin.CommRing in
    exact show (((i.1 : ℤ) + 0 : ℤ) : Fin N) = i by
      rw [add_zero, Int.cast_natCast, Fin.cast_val_eq_self]
  have hm1 : Fin.intCast (n := N) ((i.1 : ℤ) + (-1)) = i - 1 := by
    rw [← sub_eq_add_neg]; exact fin_intCast_sub_one i
  rw [hm1, h0, fin_intCast_add_one i, laxWendroffPeriodic_apply]; norm_num; ring

/-- Positivity of `randomCosineInit` at the origin under zero phases. -/
theorem randomCosineInit_zero_phases_pos (m_x m_v : ℕ) :
    0 < randomCosineInit m_x m_v (fun _ _ ↦ 0) 0 0 := by
  rw [randomCosineInit_def]
  have hsum : (∑ n_x : Fin m_x, ∑ n_v : Fin m_v,
      Real.cos (2 * Real.pi * ((n_x : ℝ) * 0 + (n_v : ℝ) * 0) + 0)) = (m_x : ℝ) * (m_v : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]; positivity

/-- Unit-density renormalized randomized cosine-superposition initial electron distribution
$f_e(x, v, 0) / \iint_{\Omega} f_e(x', v', 0)\,dx'\,dv'$. -/
@[expose] noncomputable def normalizedRandomCosineInit (Ω : Set (ℝ × ℝ)) (m_x m_v : ℕ)
    (φ : Fin m_x → Fin m_v → ℝ) (x v : ℝ) : ℝ :=
  randomCosineInit m_x m_v φ x v / ∫ p in Ω, randomCosineInit m_x m_v φ p.1 p.2
/-- Definitional unfolding of `normalizedRandomCosineInit`. -/
theorem normalizedRandomCosineInit_def (Ω : Set (ℝ × ℝ)) (m_x m_v : ℕ)
    (φ : Fin m_x → Fin m_v → ℝ) (x v : ℝ) :
    normalizedRandomCosineInit Ω m_x m_v φ x v =
      randomCosineInit m_x m_v φ x v / ∫ p in Ω, randomCosineInit m_x m_v φ p.1 p.2 := by rfl
/-- Pointwise nonnegativity of `normalizedRandomCosineInit`. -/
theorem normalizedRandomCosineInit_nonneg (Ω : Set (ℝ × ℝ)) (m_x m_v : ℕ)
    (φ : Fin m_x → Fin m_v → ℝ) (x v : ℝ) :
    0 ≤ normalizedRandomCosineInit Ω m_x m_v φ x v :=
  div_nonneg (randomCosineInit_nonneg m_x m_v φ x v)
    (integral_nonneg fun p ↦ randomCosineInit_nonneg m_x m_v φ p.1 p.2)
/-- Exact unit phase-space density normalization
$\iint_{\Omega} \tilde{f}_e(x, v, 0)\,dx\,dv = 1$ whenever the unnormalized total mass
on `Ω` is positive. -/
theorem setIntegral_normalizedRandomCosineInit_eq_one {Ω : Set (ℝ × ℝ)} {m_x m_v : ℕ}
    {φ : Fin m_x → Fin m_v → ℝ}
    (hpos : 0 < ∫ p in Ω, randomCosineInit m_x m_v φ p.1 p.2) :
    (∫ p in Ω, normalizedRandomCosineInit Ω m_x m_v φ p.1 p.2) = 1 := by
  simp_rw [normalizedRandomCosineInit_def, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hpos.ne'

/-- 1D1V Vlasov–Poisson phase-space domain $\Omega_{\mathrm{VP}} = [-2\pi, 2\pi] \times [-6, 6]$
from Appendix F. -/
@[expose] noncomputable def vpPhaseSpaceBox : Set (ℝ × ℝ) :=
  Set.Icc (-2 * Real.pi) (2 * Real.pi) ×ˢ Set.Icc (-6 : ℝ) 6
/-- Definitional unfolding of `vpPhaseSpaceBox`. -/
theorem vpPhaseSpaceBox_def :
    vpPhaseSpaceBox = Set.Icc (-2 * Real.pi) (2 * Real.pi) ×ˢ Set.Icc (-6 : ℝ) 6 := by rfl
/-- Joint phase-space continuity of `randomCosineInit` on `ℝ × ℝ`. -/
theorem continuous_randomCosineInit (m_x m_v : ℕ) (φ : Fin m_x → Fin m_v → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ randomCosineInit m_x m_v φ p.1 p.2) := by
  simp_rw [randomCosineInit_def]; fun_prop
/-- Strictly positive total unnormalized mass of `randomCosineInit` with zero phases on the
1D1V Vlasov–Poisson box `vpPhaseSpaceBox = [-2π, 2π] × [-6, 6]`. -/
theorem setIntegral_randomCosineInit_pos_box (m_x m_v : ℕ) :
    0 < ∫ p in vpPhaseSpaceBox, randomCosineInit m_x m_v (fun _ _ ↦ 0) p.1 p.2 := by
  have hf_cont : Continuous (fun p : ℝ × ℝ ↦ randomCosineInit m_x m_v (fun _ _ ↦ 0) p.1 p.2) :=
    continuous_randomCosineInit m_x m_v (fun _ _ ↦ 0)
  have hfi : IntegrableOn (fun p : ℝ × ℝ ↦ randomCosineInit m_x m_v (fun _ _ ↦ 0) p.1 p.2)
      vpPhaseSpaceBox volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hnn : 0 ≤ᵐ[volume.restrict vpPhaseSpaceBox]
      (fun p : ℝ × ℝ ↦ randomCosineInit m_x m_v (fun _ _ ↦ 0) p.1 p.2) :=
    Filter.Eventually.of_forall fun p ↦ randomCosineInit_nonneg m_x m_v (fun _ _ ↦ 0) p.1 p.2
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hfi]
  let U : Set (ℝ × ℝ) :=
    Function.support (fun p : ℝ × ℝ ↦ randomCosineInit m_x m_v (fun _ _ ↦ 0) p.1 p.2) ∩
      (Set.Ioo (-2 * Real.pi) (2 * Real.pi) ×ˢ Set.Ioo (-6 : ℝ) 6)
  have hU_open : IsOpen U := hf_cont.isOpen_support.inter (isOpen_Ioo.prod isOpen_Ioo)
  have h0_mem : (0, 0) ∈ U := ⟨(randomCosineInit_zero_phases_pos m_x m_v).ne',
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hU_sub : U ⊆
      Function.support (fun p : ℝ × ℝ ↦ randomCosineInit m_x m_v (fun _ _ ↦ 0) p.1 p.2) ∩
        vpPhaseSpaceBox := fun _ ⟨hp1, hp2⟩ ↦
    ⟨hp1, Set.Ioo_subset_Icc_self hp2.1, Set.Ioo_subset_Icc_self hp2.2⟩
  exact (hU_open.measure_pos volume ⟨(0, 0), h0_mem⟩).trans_le (measure_mono hU_sub)
/-- Intended-domain phase-space normalization witness on the Appendix F box
$\Omega_{\mathrm{VP}} = [-2\pi, 2\pi] \times [-6, 6]$:
$\iint_{\Omega_{\mathrm{VP}}} \tilde{f}_e(x, v, 0)\,dx\,dv = 1$. -/
theorem setIntegral_normalizedRandomCosineInit_vpBox_eq_one (m_x m_v : ℕ) :
    (∫ p in vpPhaseSpaceBox,
      normalizedRandomCosineInit vpPhaseSpaceBox m_x m_v (fun _ _ ↦ 0) p.1 p.2) = 1 :=
  setIntegral_normalizedRandomCosineInit_eq_one (setIntegral_randomCosineInit_pos_box m_x m_v)

end Papers.arxiv_2509_12220
