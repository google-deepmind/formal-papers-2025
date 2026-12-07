module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.SphericalNLSWE
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Cartesian Geostrophic Jets and Spherical Shallow-Water Numerical Benchmarks

Formalization of the 2D Cartesian rotating shallow-water steady residual, jets in a rotational
frame, and analytical properties of the five benchmark test cases (together with the integral
height balance from Supplementary Material `SM2`) from Sections 1 and 5 of
González del Pino, Castro Díaz, and Macías Sánchez (`arXiv:2510.16002v1`), under standard Lean
axioms.

## Main declarations

- **Cartesian rotating SWE & jets in a rotational frame (Section 1)**:
  `cartesianRotatingSWEResidual`, `cartesianRotatingSWETimeResidual`,
  `cartesianRotatingSWETimeResidual_steady`, `IsCartesianGeostrophicBalanceAt`,
  `meridionalJet_geostrophic_and_stationary`, `zonalJet_geostrophic_and_stationary`,
  `obliqueJet_geostrophic_and_stationary`, `obliqueGaussianJet_stationary_witness`.
- **Stationary vortex on Cartesian coordinates (Section 5.1)**: `chertockXi`, `chertockPsi`,
  `chertockVortexHeight`, `chertockVortexVelX`, `chertockVortexVelY`, `chertockPsi_hasDerivAt`,
  `chertockPsi_continuous`, `chertockXi_continuous`, `chertockVortex_continuous`,
  `chertockVortex_is_stationary`, `chertockVortex_is_stationary_origin`,
  `chertockVortex_time_stationary`, `chertockVortex_time_stationary_origin`,
  `chertockVortex_geostrophic_asymptotic`.
- **Smooth Gaussian hump numerical order test (Section 5.2)**: `gaussianHumpTopography`,
  `gaussianHumpInitHeight`, `gaussianHumpInitVelTheta`, `gaussianHumpInitVelPhi`,
  `gaussianHumpTopography_ge`, `gaussianHumpTopography_lt`, `gaussianHump_depth_pos`,
  `gaussianHump_depth_le`, `gaussianHumpInitHeight_gt`, `contDiff_gaussianHumpTopography`,
  `contDiff_gaussianHumpInitHeight`, `contDiff_gaussianHumpInitVelTheta`,
  `contDiff_gaussianHumpInitVelPhi`, `gaussianHumpInitVel_div_zero`.
- **Spherical geostrophic equilibrium test & SM2 height integral (Section 5.3 & SM2)**:
  `galewskyPhi0`, `galewskyPhi1`, `galewskyUMax`, `galewskyZonalVel`, `galewskyZonalVel_nonneg`,
  `galewskyZonalVel_eq_zero_of_not_mem`, `galewskyZonalVel_midpoint`, `galewskyZonalVel_le_uMax`,
  `contDiff_galewskyZonalVel`, `galewskyZonalVelUnrepaired`,
  `galewskyZonalVelUnrepaired_midpoint_lt_zero`, `zonalFlow_dimScalarResidual_eq`,
  `zonalFlow_geostrophic_difference`, `galewskyBalancedHeight`,
  `galewskyBalancedHeight_of_le_phi0`, `galewskyBalancedHeight_of_phi1_le`,
  `galewskyBalancedHeight_hasDerivAt`, `galewskyBalancedHeight_earth_pos`,
  `galewskyZonalJet_is_steady_solution`.
- **Perturbed spherical geostrophic equilibrium (Section 5.4)**: `galewskyPerturbation`,
  `abs_galewskyPerturbation_le`, `galewskyPerturbation_nonneg_of_mem_Icc`,
  `galewskyPerturbation_pos_of_mem_Ioo`, `contDiff_galewskyPerturbation`,
  `galewskyPerturbedHeight_earth_pos`, `relativePotentialVorticity`,
  `relativePotentialVorticity_pos`, `abs_relativePotentialVorticity_le`,
  `abs_relativePotentialVorticity_on_le`, `abs_galewskyPerturbed_relativePotentialVorticity_le`,
  `relativePotentialVorticity_add`.
- **Observed meteotsunami pressure profile (Section 5.5)**: `nthmpPressureProfile`,
  `nthmpPressureProfile_zero_left`, `continuous_nthmpPressureProfile`, `nthmpPressureProfile_lt`,
  `nthmpPressureProfile_gt`.

## Source correspondence

- `review1_ex_article.tex`:
  - Section 1: 2D Cartesian rotating SWE, Cartesian geostrophic
    equilibrium, and jets in a rotational frame `(1.3)`–`(1.5)`.
  - Section 5.1: stationary vortex on Cartesian coordinates (`Chertock et al. 2017`).
  - Section 5.2: smooth Gaussian hump numerical order test.
  - Section 5.3: mid-latitude planetary zonal jet test.
  - Section 5.4: localized height perturbation and
    relative potential vorticity $PV = (w + f) / h$.
  - Section 5.5: NTHMP 2010 Gulf of Mexico analytic pressure profile.
- `anc/supplementary.pdf`:
  - Supplementary Material `SM2`, eqs. `(SM2.1)`–`(SM2.2)`: balanced height integral equation
    $h(\varphi) = h_0 - \frac{1}{g}\int_{\varphi_0}^{\varphi} R u_\theta(\xi)
    \bigl(2\Omega\sin\xi + \frac{\tan\xi}{R} u_\theta(\xi)\bigr)\,\mathrm{d}\xi$.

## Source notes

- **Normalization constant $e_n$ in the Galewsky zonal velocity profile**
  (`review1_ex_article.tex`, `arXiv:2510.16002v1`, Section 5.3, prose following `(5.5)`):
  In `arXiv:2510.16002v1`, the normalization constant of
  $u_\theta(\varphi) = (u_{\max} / e_n) \exp\bigl(1 / ((\varphi - \varphi_0)(\varphi - \varphi_1))
  \bigr) \mathcal{X}_{(\varphi_0, \varphi_1)}(\varphi)$ is printed as
  $e_n = -4 / (\varphi_1 - \varphi_0)^2$ rather than the Galewsky et al. (2004) value
  $e_n = \exp(-4 / (\varphi_1 - \varphi_0)^2)$. Because $-4 / (\varphi_1 - \varphi_0)^2 < 0$,
  dividing by the unexponentiated expression makes $u_\theta$ strictly negative at the strip
  midpoint $(\varphi_0 + \varphi_1) / 2$ instead of attaining the stated peak value
  $u_{\max} = 80\,\mathrm{m/s}$. `galewskyZonalVel` uses the repaired normalization
  `Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)` (verified in `galewskyZonalVel_midpoint`),
  while `galewskyZonalVelUnrepaired` and `galewskyZonalVelUnrepaired_midpoint_lt_zero` formalize
  the literal printed formula and its midpoint sign discrepancy.
-/

public section

namespace Papers.arxiv_2510_16002

/-! ### 1. Cartesian Rotating SWE and Jets in a Rotational Frame (Section 1) -/

section CartesianRotatingSWEAndJets

/-- Steady pointwise residual of the 2D rotating nonlinear shallow-water equations in Cartesian
coordinates:
$$\big(\partial_x(h u) + \partial_y(h v),\;
u \partial_x u + v \partial_y u + g \partial_x(h - H) - f v,\;
u \partial_x v + v \partial_y v + g \partial_y(h - H) + f u\big)^T.$$ -/
@[expose] noncomputable def cartesianRotatingSWEResidual (g f : ℝ) (h u v H : ℝ → ℝ → ℝ)
    (x y : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun x' ↦ h x' y * u x' y) x + deriv (fun y' ↦ h x y' * v x y') y,
    u x y * deriv (fun x' ↦ u x' y) x + v x y * deriv (fun y' ↦ u x y') y +
      g * deriv (fun x' ↦ h x' y - H x' y) x - f * v x y,
    u x y * deriv (fun x' ↦ v x' y) x + v x y * deriv (fun y' ↦ v x y') y +
      g * deriv (fun y' ↦ h x y' - H x y') y + f * u x y]

/-- Definitional unfolding of `cartesianRotatingSWEResidual`. -/
lemma cartesianRotatingSWEResidual_def (g f : ℝ) (h u v H : ℝ → ℝ → ℝ) (x y : ℝ) :
    cartesianRotatingSWEResidual g f h u v H x y =
      ![deriv (fun x' ↦ h x' y * u x' y) x + deriv (fun y' ↦ h x y' * v x y') y,
        u x y * deriv (fun x' ↦ u x' y) x + v x y * deriv (fun y' ↦ u x y') y + g *
          deriv (fun x' ↦ h x' y - H x' y) x - f * v x y,
        u x y * deriv (fun x' ↦ v x' y) x + v x y * deriv (fun y' ↦ v x y') y + g *
          deriv (fun y' ↦ h x y' - H x y') y + f * u x y] := rfl

/-- Componentwise evaluation of `cartesianRotatingSWEResidual`. -/
@[simp, grind =] lemma cartesianRotatingSWEResidual_apply (g f : ℝ) (h u v H : ℝ → ℝ → ℝ)
    (x y : ℝ) (i : Fin 3) :
    cartesianRotatingSWEResidual g f h u v H x y i =
      (![deriv (fun x' ↦ h x' y * u x' y) x + deriv (fun y' ↦ h x y' * v x y') y,
        u x y * deriv (fun x' ↦ u x' y) x + v x y * deriv (fun y' ↦ u x y') y + g *
          deriv (fun x' ↦ h x' y - H x' y) x - f * v x y,
        u x y * deriv (fun x' ↦ v x' y) x + v x y * deriv (fun y' ↦ v x y') y + g *
          deriv (fun y' ↦ h x y' - H x y') y + f * u x y] : Fin 3 → ℝ) i := rfl

/-- Pointwise Cartesian geostrophic balance at $(x, y)$:
$g \, \partial_x(h - H) = f v$ and $g \, \partial_y(h - H) = -f u$. -/
def IsCartesianGeostrophicBalanceAt (g f : ℝ) (h H u v : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  g * deriv (fun x' ↦ h x' y - H x' y) x = f * v x y ∧
    g * deriv (fun y' ↦ h x y' - H x y') y = -f * u x y

/-- Characterization of `IsCartesianGeostrophicBalanceAt`. -/
@[grind =] lemma isCartesianGeostrophicBalanceAt_def (g f : ℝ) (h H u v : ℝ → ℝ → ℝ)
    (x y : ℝ) :
    IsCartesianGeostrophicBalanceAt g f h H u v x y ↔
      g * deriv (fun x' ↦ h x' y - H x' y) x = f * v x y ∧
        g * deriv (fun y' ↦ h x y' - H x y') y = -f * u x y := Iff.rfl

/-- Pointwise residual of the time-dependent dimensionless 2D rotating nonlinear shallow-water
equations `(1.1)` with Froude number `Fr`, Rossby number `Ro`,
time-dependent depth and velocity `(h, u, v) : ℝ → ℝ → ℝ → ℝ`, and bottom topography
`H : ℝ → ℝ → ℝ`:
$$\begin{cases}
\partial_t h + \partial_x(h u) + \partial_y(h v) = 0, \\
\partial_t u + u \partial_x u + v \partial_y u +
  \frac{1}{\mathrm{Fr}^2}\partial_x(h - H) - \frac{2}{\mathrm{Ro}} v = 0, \\
\partial_t v + u \partial_x v + v \partial_y v +
  \frac{1}{\mathrm{Fr}^2}\partial_y(h - H) + \frac{2}{\mathrm{Ro}} u = 0.
\end{cases}$$ -/
@[expose] noncomputable def cartesianRotatingSWETimeResidual (Fr Ro : ℝ)
    (h u v : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) (t x y : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun t' ↦ h t' x y) t +
      deriv (fun x' ↦ h t x' y * u t x' y) x + deriv (fun y' ↦ h t x y' * v t x y') y,
    deriv (fun t' ↦ u t' x y) t +
      u t x y * deriv (fun x' ↦ u t x' y) x + v t x y * deriv (fun y' ↦ u t x y') y +
      (1 / Fr ^ 2) * deriv (fun x' ↦ h t x' y - H x' y) x - (2 / Ro) * v t x y,
    deriv (fun t' ↦ v t' x y) t +
      u t x y * deriv (fun x' ↦ v t x' y) x + v t x y * deriv (fun y' ↦ v t x y') y +
      (1 / Fr ^ 2) * deriv (fun y' ↦ h t x y' - H x y') y + (2 / Ro) * u t x y]

/-- Definitional unfolding of `cartesianRotatingSWETimeResidual`. -/
lemma cartesianRotatingSWETimeResidual_def (Fr Ro : ℝ) (h u v : ℝ → ℝ → ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (t x y : ℝ) :
    cartesianRotatingSWETimeResidual Fr Ro h u v H t x y =
      ![deriv (fun t' ↦ h t' x y) t + deriv (fun x' ↦ h t x' y * u t x' y) x +
          deriv (fun y' ↦ h t x y' * v t x y') y,
        deriv (fun t' ↦ u t' x y) t + u t x y * deriv (fun x' ↦ u t x' y) x + v t x y *
          deriv (fun y' ↦ u t x y') y + (1 / Fr ^ 2) * deriv (fun x' ↦ h t x' y - H x' y) x -
          (2 / Ro) * v t x y,
        deriv (fun t' ↦ v t' x y) t + u t x y * deriv (fun x' ↦ v t x' y) x + v t x y *
          deriv (fun y' ↦ v t x y') y + (1 / Fr ^ 2) * deriv (fun y' ↦ h t x y' - H x y') y +
          (2 / Ro) * u t x y] := rfl

/-- Componentwise evaluation of `cartesianRotatingSWETimeResidual`. -/
@[simp, grind =] lemma cartesianRotatingSWETimeResidual_apply (Fr Ro : ℝ)
    (h u v : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) (t x y : ℝ) (i : Fin 3) :
    cartesianRotatingSWETimeResidual Fr Ro h u v H t x y i =
      (![deriv (fun t' ↦ h t' x y) t + deriv (fun x' ↦ h t x' y * u t x' y) x +
          deriv (fun y' ↦ h t x y' * v t x y') y,
        deriv (fun t' ↦ u t' x y) t + u t x y * deriv (fun x' ↦ u t x' y) x + v t x y *
          deriv (fun y' ↦ u t x y') y + (1 / Fr ^ 2) * deriv (fun x' ↦ h t x' y - H x' y) x -
          (2 / Ro) * v t x y,
        deriv (fun t' ↦ v t' x y) t + u t x y * deriv (fun x' ↦ v t x' y) x + v t x y *
          deriv (fun y' ↦ v t x y') y + (1 / Fr ^ 2) * deriv (fun y' ↦ h t x y' - H x y') y +
          (2 / Ro) * u t x y] : Fin 3 → ℝ) i := rfl

/-- For steady fields `(h, u, v)` independent of `t`, `cartesianRotatingSWETimeResidual Fr Ro`
reduces to `cartesianRotatingSWEResidual (1 / Fr ^ 2) (2 / Ro) h u v H x y` (and for
`Fr = ε`, `Ro = 2 * ε`, to `cartesianRotatingSWEResidual (1 / ε ^ 2) (1 / ε) h u v H x y`). -/
theorem cartesianRotatingSWETimeResidual_steady (Fr Ro : ℝ)
    (h u v H : ℝ → ℝ → ℝ) (t x y : ℝ) :
    cartesianRotatingSWETimeResidual Fr Ro (fun _ ↦ h) (fun _ ↦ u) (fun _ ↦ v) H t x y =
      cartesianRotatingSWEResidual (1 / Fr ^ 2) (2 / Ro) h u v H x y := by
  simp [cartesianRotatingSWETimeResidual_def, cartesianRotatingSWEResidual_def]

/-- Meridional jet in a rotational frame (`(1.3)` in Section 1): for $u = 0$, $v = v_0(x)$, and
$h = h_0(x)$ over flat bottom $H = H_0$, both Cartesian geostrophic balance and the full nonlinear
steady residual `cartesianRotatingSWEResidual = 0` hold iff $g h_0'(x) = f v_0(x)$. -/
theorem meridionalJet_geostrophic_and_stationary (g f H₀ : ℝ) (h₀ v₀ : ℝ → ℝ) (x y : ℝ) :
    (IsCartesianGeostrophicBalanceAt g f (fun x' _ ↦ h₀ x') (fun _ _ ↦ H₀)
      (fun _ _ ↦ 0) (fun x' _ ↦ v₀ x') x y ↔ g * deriv h₀ x = f * v₀ x) ∧
    (cartesianRotatingSWEResidual g f (fun x' _ ↦ h₀ x') (fun _ _ ↦ 0)
      (fun x' _ ↦ v₀ x') (fun _ _ ↦ H₀) x y = 0 ↔ g * deriv h₀ x = f * v₀ x) := by
  have hdx : deriv (fun x' ↦ h₀ x' - H₀) x = deriv h₀ x := deriv_sub_const H₀
  have hdy : deriv (fun _ : ℝ ↦ h₀ x - H₀) y = 0 := deriv_const y (h₀ x - H₀)
  refine ⟨by rw [isCartesianGeostrophicBalanceAt_def, hdx, hdy]; simp, ⟨fun hres ↦ ?_, fun hb ↦ ?_⟩⟩
  · have h1 := congrFun hres 1
    simp only [cartesianRotatingSWEResidual_apply, Pi.zero_apply, deriv_const, mul_zero,
      add_zero, zero_add, hdx] at h1
    change g * deriv h₀ x - f * v₀ x = 0 at h1; linarith
  · ext i; fin_cases i <;> simp only [cartesianRotatingSWEResidual_apply, Pi.zero_apply]
    · change deriv (fun x' ↦ h₀ x' * 0) x + deriv (fun _ : ℝ ↦ h₀ x * v₀ x) y = 0; simp
    · change 0 * deriv (fun _ : ℝ ↦ (0 : ℝ)) x + v₀ x * deriv (fun _ : ℝ ↦ (0 : ℝ)) y +
          g * deriv (fun x' ↦ h₀ x' - H₀) x - f * v₀ x = 0
      rw [hdx]; simp; linarith
    · change 0 * deriv (fun x' ↦ v₀ x') x + v₀ x * deriv (fun _ : ℝ ↦ v₀ x) y +
          g * deriv (fun _ : ℝ ↦ h₀ x - H₀) y + f * 0 = 0
      rw [hdy]; simp

/-- Zonal jet in a rotational frame (`(1.4)` in Section 1): for $v = 0$, $u = u_0(y)$, and
$h = h_0(y)$ over flat bottom $H = H_0$, both Cartesian geostrophic balance and the full nonlinear
steady residual `cartesianRotatingSWEResidual = 0` hold iff $g h_0'(y) = -f u_0(y)$. -/
theorem zonalJet_geostrophic_and_stationary (g f H₀ : ℝ) (h₀ u₀ : ℝ → ℝ) (x y : ℝ) :
    (IsCartesianGeostrophicBalanceAt g f (fun _ y' ↦ h₀ y') (fun _ _ ↦ H₀)
      (fun _ y' ↦ u₀ y') (fun _ _ ↦ 0) x y ↔ g * deriv h₀ y = -f * u₀ y) ∧
    (cartesianRotatingSWEResidual g f (fun _ y' ↦ h₀ y') (fun _ y' ↦ u₀ y')
      (fun _ _ ↦ 0) (fun _ _ ↦ H₀) x y = 0 ↔ g * deriv h₀ y = -f * u₀ y) := by
  have hdx : deriv (fun _ : ℝ ↦ h₀ y - H₀) x = 0 := deriv_const x (h₀ y - H₀)
  have hdy : deriv (fun y' ↦ h₀ y' - H₀) y = deriv h₀ y := deriv_sub_const H₀
  refine ⟨by rw [isCartesianGeostrophicBalanceAt_def, hdx, hdy]; simp, ⟨fun hres ↦ ?_, fun hb ↦ ?_⟩⟩
  · have h2 := congrFun hres 2
    simp only [cartesianRotatingSWEResidual_apply, Pi.zero_apply, deriv_const, mul_zero,
      add_zero, zero_add, hdy] at h2
    change g * deriv h₀ y + f * u₀ y = 0 at h2; linarith
  · ext i; fin_cases i <;> simp only [cartesianRotatingSWEResidual_apply, Pi.zero_apply]
    · change deriv (fun _ : ℝ ↦ h₀ y * u₀ y) x + deriv (fun y' ↦ h₀ y' * 0) y = 0; simp
    · change u₀ y * deriv (fun _ : ℝ ↦ u₀ y) x + 0 * deriv (fun y' ↦ u₀ y') y +
          g * deriv (fun _ : ℝ ↦ h₀ y - H₀) x - f * 0 = 0
      rw [hdx]; simp
    · change u₀ y * deriv (fun _ : ℝ ↦ (0 : ℝ)) x + 0 * deriv (fun _ : ℝ ↦ (0 : ℝ)) y +
          g * deriv (fun y' ↦ h₀ y' - H₀) y + f * u₀ y = 0
      rw [hdy]; simp; linarith

/-- Oblique streamline jet in a rotational frame (`(1.5)` in Section 1): for any streamline slope
$k$ (such as $k = \tan\theta$) and profiles $\psi, \eta_1 : \mathbb{R} \to \mathbb{R}$ satisfying
$g \eta_1'(y - k x) = -f \psi(y - k x)$, the fields $u(x, y) = \psi(y - k x)$,
$v(x, y) = k \psi(y - k x)$, and $h(x, y) = H_0 + \eta_1(y - k x)$ over flat bottom $H = H_0$
satisfy $v = k u$, exact Cartesian geostrophic balance, and `cartesianRotatingSWEResidual = 0`. -/
theorem obliqueJet_geostrophic_and_stationary (g f H₀ k : ℝ) (ψ η₁ : ℝ → ℝ) (x y : ℝ)
    (hψ : DifferentiableAt ℝ ψ (y - k * x))
    (hη : DifferentiableAt ℝ η₁ (y - k * x))
    (hbal : g * deriv η₁ (y - k * x) = -f * ψ (y - k * x)) :
    let u : ℝ → ℝ → ℝ := fun x' y' ↦ ψ (y' - k * x')
    let v : ℝ → ℝ → ℝ := fun x' y' ↦ k * ψ (y' - k * x')
    let h : ℝ → ℝ → ℝ := fun x' y' ↦ H₀ + η₁ (y' - k * x')
    let H : ℝ → ℝ → ℝ := fun _ _ ↦ H₀
    v x y = k * u x y ∧
      IsCartesianGeostrophicBalanceAt g f h H u v x y ∧
      cartesianRotatingSWEResidual g f h u v H x y = 0 := by
  intro u v h H
  set s := y - k * x
  have hsx : HasDerivAt (fun x' : ℝ ↦ y - k * x') (-k) x :=
    (((hasDerivAt_id' x).const_mul k).const_sub y).congr_deriv (by ring)
  have hsy : HasDerivAt (fun y' : ℝ ↦ y' - k * x) 1 y :=
    ((hasDerivAt_id' y).sub_const (k * x)).congr_deriv (by ring)
  have hux : HasDerivAt (fun x' ↦ u x' y) (deriv ψ s * (-k)) x := hψ.hasDerivAt.comp x hsx
  have huy : HasDerivAt (fun y' ↦ u x y') (deriv ψ s * 1) y := hψ.hasDerivAt.comp y hsy
  have hvx : HasDerivAt (fun x' ↦ v x' y) (k * (deriv ψ s * (-k))) x := hux.const_mul k
  have hvy : HasDerivAt (fun y' ↦ v x y') (k * (deriv ψ s * 1)) y := huy.const_mul k
  have hηx : HasDerivAt (fun x' ↦ η₁ (y - k * x')) (deriv η₁ s * (-k)) x := hη.hasDerivAt.comp x hsx
  have hηy : HasDerivAt (fun y' ↦ η₁ (y' - k * x)) (deriv η₁ s * 1) y := hη.hasDerivAt.comp y hsy
  have hhx : HasDerivAt (fun x' ↦ h x' y) (deriv η₁ s * (-k)) x := hηx.const_add H₀
  have hhy : HasDerivAt (fun y' ↦ h x y') (deriv η₁ s * 1) y := hηy.const_add H₀
  have hhux := hhx.mul hux; have hhvy := hhy.mul hvy
  have hsub_x : (fun x' ↦ h x' y - H x' y) = fun x' ↦ η₁ (y - k * x') :=
    funext fun _ ↦ add_sub_cancel_left H₀ _
  have hsub_y : (fun y' ↦ h x y' - H x y') = fun y' ↦ η₁ (y' - k * x) :=
    funext fun _ ↦ add_sub_cancel_left H₀ _
  refine ⟨rfl, ?_, ?_⟩
  · rw [isCartesianGeostrophicBalanceAt_def, hsub_x, hsub_y, hηx.deriv, hηy.deriv]
    dsimp only [u, v]
    exact ⟨by linear_combination -k * hbal, by linear_combination hbal⟩
  · ext i; fin_cases i <;> simp only [cartesianRotatingSWEResidual_apply, Pi.zero_apply]
    · change deriv (((fun x' ↦ h x' y) * fun x' ↦ u x' y)) x +
          deriv (((fun y' ↦ h x y') * fun y' ↦ v x y')) y = 0
      rw [hhux.deriv, hhvy.deriv]; dsimp only [u, v, h]; ring
    · change u x y * deriv (fun x' ↦ u x' y) x + v x y * deriv (fun y' ↦ u x y') y +
          g * deriv (fun x' ↦ h x' y - H x' y) x - f * v x y = 0
      rw [hux.deriv, huy.deriv, hsub_x, hηx.deriv]; dsimp only [u, v]
      linear_combination -k * hbal
    · change u x y * deriv (fun x' ↦ v x' y) x + v x y * deriv (fun y' ↦ v x y') y +
          g * deriv (fun y' ↦ h x y' - H x y') y + f * u x y = 0
      rw [hvx.deriv, hvy.deriv, hsub_y, hηy.deriv]; dsimp only [u, v]
      linear_combination hbal

/-- Concrete smooth oblique Gaussian jet witness for `(1.5)` with $k = \tan\theta$: setting
$\eta_1(s) = \frac{1}{2} e^{-s^2}$ and $\psi(s) = \frac{g}{f} s e^{-s^2}$ over $H_0 = 1$ with
$g > 0$ and $f \neq 0$ gives strictly positive global water height $h(x, y) > 1$, non-zero oblique
velocity components $u \neq 0, v = \tan\theta \, u \neq 0$ off $y = x \tan\theta$ when
$\tan\theta \neq 0$, exact Cartesian geostrophic balance, and `cartesianRotatingSWEResidual = 0`
everywhere on $\mathbb{R}^2$. -/
theorem obliqueGaussianJet_stationary_witness {g f θ : ℝ} (hg : 0 < g) (hf : f ≠ 0) :
    let k := Real.tan θ
    let η₁ : ℝ → ℝ := fun s ↦ (1 / 2) * Real.exp (-s ^ 2)
    let ψ : ℝ → ℝ := fun s ↦ (g / f) * s * Real.exp (-s ^ 2)
    let u : ℝ → ℝ → ℝ := fun x y ↦ ψ (y - k * x)
    let v : ℝ → ℝ → ℝ := fun x y ↦ k * ψ (y - k * x)
    let h : ℝ → ℝ → ℝ := fun x y ↦ 1 + η₁ (y - k * x)
    (∀ x y, 1 < h x y ∧ v x y = k * u x y ∧
      IsCartesianGeostrophicBalanceAt g f h (fun _ _ ↦ 1) u v x y ∧
      cartesianRotatingSWEResidual g f h u v (fun _ _ ↦ 1) x y = 0) ∧
    (k ≠ 0 → ∀ x y, y ≠ k * x → u x y ≠ 0 ∧ v x y ≠ 0) := by
  intro k η₁ ψ u v h
  refine ⟨fun x y ↦ ?_, fun hk x y hyx ↦ ?_⟩
  · set s := y - k * x
    have hη_hd : HasDerivAt η₁ (-(s * Real.exp (-s ^ 2))) s := by
      have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * s)) s :=
        (hasDerivAt_pow 2 s).neg.congr_deriv (by ring)
      exact (hsq.exp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hψ_diff : DifferentiableAt ℝ ψ s := by dsimp only [ψ]; fun_prop
    have hbal : g * deriv η₁ s = -f * ψ s := by
      rw [hη_hd.deriv]; dsimp only [ψ]; field_simp [hf]
    have hjet := obliqueJet_geostrophic_and_stationary g f 1 k ψ η₁ x y hψ_diff
      hη_hd.differentiableAt hbal
    have hh_gt : 1 < h x y := by dsimp only [h, η₁]; linarith [Real.exp_pos (-(y - k * x) ^ 2)]
    exact ⟨hh_gt, hjet.1, hjet.2.1, hjet.2.2⟩
  · have hu_ne : u x y ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero hg.ne' hf) (sub_ne_zero.mpr hyx)) (Real.exp_ne_zero _)
    exact ⟨hu_ne, mul_ne_zero hk hu_ne⟩

end CartesianRotatingSWEAndJets

/-! ### 2. Stationary Vortex on Cartesian Coordinates (Section 5.1) -/

section StationaryVortexCartesian

/-- Radial angular-velocity profile $\xi(r)$ of the Chertock et al. stationary vortex. -/
@[expose] noncomputable def chertockXi (r : ℝ) : ℝ :=
  if r < 1 / 5 then 5 else if r < 2 / 5 then 2 / r - 5 else 0

lemma chertockXi_def (r : ℝ) :
    chertockXi r = if r < 1 / 5 then 5 else if r < 2 / 5 then 2 / r - 5 else 0 := rfl

/-- Radial stream-height potential $\Psi(\varepsilon, r)$ of the Chertock et al. stationary
vortex. -/
@[expose] noncomputable def chertockPsi (ε r : ℝ) : ℝ :=
  if r < 1 / 5 then
    (5 / 2) * (1 + 5 * ε ^ 2) * r ^ 2
  else if r < 2 / 5 then
    (1 + 5 * ε ^ 2) / 10 + 2 * r - 3 / 10 - (5 / 2) * r ^ 2 +
      ε ^ 2 * (4 * Real.log (5 * r) + 7 / 2 - 20 * r + (25 / 2) * r ^ 2)
  else
    (1 - 10 * ε ^ 2 + 20 * ε ^ 2 * Real.log 2) / 5

lemma chertockPsi_def (ε r : ℝ) :
    chertockPsi ε r =
      if r < 1 / 5 then (5 / 2) * (1 + 5 * ε ^ 2) * r ^ 2
      else if r < 2 / 5 then
        (1 + 5 * ε ^ 2) / 10 + 2 * r - 3 / 10 - (5 / 2) * r ^ 2 +
          ε ^ 2 * (4 * Real.log (5 * r) + 7 / 2 - 20 * r + (25 / 2) * r ^ 2)
      else (1 - 10 * ε ^ 2 + 20 * ε ^ 2 * Real.log 2) / 5 := rfl

/-- Water thickness $h(x, y) = 1 + \varepsilon^2 \Psi(\varepsilon, \sqrt{x^2 + y^2})$ of the
stationary vortex. -/
@[expose] noncomputable def chertockVortexHeight (ε x y : ℝ) : ℝ :=
  1 + ε ^ 2 * chertockPsi ε (Real.sqrt (x ^ 2 + y ^ 2))

/-- Longitudinal velocity $u(x, y) = -\varepsilon y \, \xi(\sqrt{x^2 + y^2})$ of the stationary
vortex. -/
@[expose] noncomputable def chertockVortexVelX (ε x y : ℝ) : ℝ :=
  -ε * y * chertockXi (Real.sqrt (x ^ 2 + y ^ 2))

/-- Transverse velocity $v(x, y) = \varepsilon x \, \xi(\sqrt{x^2 + y^2})$ of the stationary
vortex. -/
@[expose] noncomputable def chertockVortexVelY (ε x y : ℝ) : ℝ :=
  ε * x * chertockXi (Real.sqrt (x ^ 2 + y ^ 2))

theorem chertockVortexHeight_def (ε x y : ℝ) :
    chertockVortexHeight ε x y = 1 + ε ^ 2 * chertockPsi ε (Real.sqrt (x ^ 2 + y ^ 2)) := rfl
theorem chertockVortexVelX_def (ε x y : ℝ) :
    chertockVortexVelX ε x y = -ε * y * chertockXi (Real.sqrt (x ^ 2 + y ^ 2)) := rfl
theorem chertockVortexVelY_def (ε x y : ℝ) :
    chertockVortexVelY ε x y = ε * x * chertockXi (Real.sqrt (x ^ 2 + y ^ 2)) := rfl

private noncomputable def chertockPsi1 (ε r : ℝ) : ℝ := (5 / 2) * (1 + 5 * ε ^ 2) * r ^ 2
private noncomputable def chertockPsi2 (ε r : ℝ) : ℝ :=
  (1 + 5 * ε ^ 2) / 10 + 2 * r - 3 / 10 - (5 / 2) * r ^ 2 +
    ε ^ 2 * (4 * Real.log (5 * r) + 7 / 2 - 20 * r + (25 / 2) * r ^ 2)
private noncomputable def chertockPsi3 (ε : ℝ) : ℝ :=
  (1 - 10 * ε ^ 2 + 20 * ε ^ 2 * Real.log 2) / 5
private lemma chertockPsi1_at_one_fifth (ε : ℝ) :
    chertockPsi1 ε (1 / 5) = (1 + 5 * ε ^ 2) / 10 := by dsimp [chertockPsi1]; ring
private lemma chertockPsi2_at_one_fifth (ε : ℝ) :
    chertockPsi2 ε (1 / 5) = (1 + 5 * ε ^ 2) / 10 := by
  dsimp [chertockPsi2]; rw [show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.log_one]; ring
private lemma chertockPsi2_at_two_fifths (ε : ℝ) :
    chertockPsi2 ε (2 / 5) = chertockPsi3 ε := by
  dsimp [chertockPsi2, chertockPsi3]; rw [show (5 : ℝ) * (2 / 5) = 2 by norm_num]; ring
private lemma hasDerivAt_chertockPsi1 (ε r : ℝ) :
    HasDerivAt (chertockPsi1 ε) (5 * (1 + 5 * ε ^ 2) * r) r :=
  ((hasDerivAt_pow 2 r).const_mul ((5 / 2 : ℝ) * (1 + 5 * ε ^ 2))).congr_deriv (by ring)

private lemma hasDerivAt_chertockPsi2 (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (chertockPsi2 ε) (r * (2 / r - 5) + ε ^ 2 * r * (2 / r - 5) ^ 2) r := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (5 * s)) (1 / r) r :=
    (((hasDerivAt_id' r).const_mul (5 : ℝ)).log (by positivity)).congr_deriv (by field_simp)
  have hp1 : HasDerivAt (fun s : ℝ ↦ (1 + 5 * ε ^ 2) / 10 + 2 * s - 3 / 10 - (5 / 2) * s ^ 2)
      (2 - 5 * r) r :=
    ((((hasDerivAt_id r).const_mul (2 : ℝ)).const_add
      ((1 + 5 * ε ^ 2) / 10)).sub_const (3 / 10 : ℝ) |>.sub
      ((hasDerivAt_pow 2 r).const_mul (5 / 2 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt
      (fun s : ℝ ↦ ε ^ 2 * (4 * Real.log (5 * s) + 7 / 2 - 20 * s + (25 / 2) * s ^ 2))
      (ε ^ 2 * (4 * (1 / r) - 20 + 25 * r)) r :=
    (((((hlog.const_mul (4 : ℝ)).add_const (7 / 2 : ℝ)).sub
      ((hasDerivAt_id r).const_mul (20 : ℝ))).add
      ((hasDerivAt_pow 2 r).const_mul (25 / 2 : ℝ))).const_mul (ε ^ 2)).congr_deriv (by ring)
  exact (hp1.add hp2).congr_deriv (by field_simp; ring)

private lemma chertockXi_of_lt {r : ℝ} (hr : r < 1 / 5) : chertockXi r = 5 := by
  rw [chertockXi_def]; split_ifs; rfl
private lemma chertockXi_of_mem {r : ℝ} (hr1 : 1 / 5 ≤ r) (hr2 : r < 2 / 5) :
    chertockXi r = 2 / r - 5 := by rw [chertockXi_def]; split_ifs <;> [linarith; rfl]
private lemma chertockXi_of_ge {r : ℝ} (hr : 2 / 5 ≤ r) : chertockXi r = 0 := by
  rw [chertockXi_def]; split_ifs <;> [linarith; linarith; rfl]
private lemma chertockPsi_of_lt (ε : ℝ) {r : ℝ} (hr : r < 1 / 5) :
    chertockPsi ε r = chertockPsi1 ε r := by rw [chertockPsi_def]; split_ifs; rfl
private lemma chertockPsi_of_mem (ε : ℝ) {r : ℝ} (hr1 : 1 / 5 ≤ r) (hr2 : r < 2 / 5) :
    chertockPsi ε r = chertockPsi2 ε r := by rw [chertockPsi_def]; split_ifs <;> [linarith; rfl]
private lemma chertockPsi_of_ge (ε : ℝ) {r : ℝ} (hr : 2 / 5 ≤ r) :
    chertockPsi ε r = chertockPsi3 ε := by
  rw [chertockPsi_def]; split_ifs <;> [linarith; linarith; rfl]

/-- Global differentiability of `chertockPsi ε` on all of `ℝ` (including the matching radii
`r = 1 / 5` and `r = 2 / 5`), with derivative `r * chertockXi r + ε ^ 2 * r * chertockXi r ^ 2`. -/
theorem chertockPsi_hasDerivAt (ε r : ℝ) :
    HasDerivAt (chertockPsi ε) (r * chertockXi r + ε ^ 2 * r * chertockXi r ^ 2) r := by
  rcases lt_trichotomy r (1 / 5) with hr1 | rfl | hr1
  · rw [chertockXi_of_lt hr1]
    exact ((hasDerivAt_chertockPsi1 ε r).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hr1] with s hs using chertockPsi_of_lt ε hs)).congr_deriv
      (by ring)
  · rw [chertockXi_of_mem le_rfl (by norm_num),
      show (1 / 5 : ℝ) * (2 / (1 / 5) - 5) + ε ^ 2 * (1 / 5) * (2 / (1 / 5) - 5) ^ 2 =
        5 * (1 + 5 * ε ^ 2) * (1 / 5) by ring]
    have hmatch1 : chertockPsi ε (1 / 5) = chertockPsi1 ε (1 / 5) :=
      (chertockPsi_of_mem ε le_rfl (by norm_num)).trans
        ((chertockPsi2_at_one_fifth ε).trans (chertockPsi1_at_one_fifth ε).symm)
    have hleft : HasDerivWithinAt (chertockPsi ε) (5 * (1 + 5 * ε ^ 2) * (1 / 5))
        (Set.Iic (1 / 5)) (1 / 5) := by
      refine (hasDerivAt_chertockPsi1 ε (1 / 5)).hasDerivWithinAt.congr (fun s hs ↦ ?_) hmatch1
      rcases eq_or_lt_of_le hs with rfl | hs_lt <;> [exact hmatch1; exact chertockPsi_of_lt ε hs_lt]
    have hright : HasDerivWithinAt (chertockPsi ε) (5 * (1 + 5 * ε ^ 2) * (1 / 5))
        (Set.Ici (1 / 5)) (1 / 5) := by
      have hd2 : HasDerivWithinAt (chertockPsi2 ε) (5 * (1 + 5 * ε ^ 2) * (1 / 5))
          (Set.Ici (1 / 5)) (1 / 5) := by
        convert (hasDerivAt_chertockPsi2 ε (by norm_num : (0 : ℝ) < 1 / 5)).hasDerivWithinAt
          using 1; ring
      refine hd2.congr_of_eventuallyEq ?_ (chertockPsi_of_mem ε le_rfl (by norm_num))
      filter_upwards [Ico_mem_nhdsGE (by norm_num : (1 / 5 : ℝ) < 2 / 5)] with s hs
      exact chertockPsi_of_mem ε hs.1 hs.2
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 / 5 : ℝ))]
    exact hleft.union hright
  · rcases lt_trichotomy r (2 / 5) with hr2 | rfl | hr2
    · rw [chertockXi_of_mem hr1.le hr2]
      exact (hasDerivAt_chertockPsi2 ε (by linarith)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hr1 hr2] with s hs using chertockPsi_of_mem ε hs.1.le hs.2)
    · simp only [chertockXi_of_ge le_rfl, mul_zero, zero_pow two_ne_zero, add_zero]
      have hmatch2 : chertockPsi ε (2 / 5) = chertockPsi2 ε (2 / 5) :=
        (chertockPsi_of_ge ε le_rfl).trans (chertockPsi2_at_two_fifths ε).symm
      have hleft : HasDerivWithinAt (chertockPsi ε) 0 (Set.Iic (2 / 5)) (2 / 5) := by
        have hd2 : HasDerivWithinAt (chertockPsi2 ε) 0 (Set.Iic (2 / 5)) (2 / 5) := by
          convert (hasDerivAt_chertockPsi2 ε (by norm_num : (0 : ℝ) < 2 / 5)).hasDerivWithinAt
            using 1; norm_num
        refine hd2.congr_of_eventuallyEq ?_ hmatch2
        filter_upwards [Ioc_mem_nhdsLE (by norm_num : (1 / 5 : ℝ) < 2 / 5)] with s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hs_lt <;>
          [exact hmatch2; exact chertockPsi_of_mem ε hs.1.le hs_lt]
      have hright : HasDerivWithinAt (chertockPsi ε) 0 (Set.Ici (2 / 5)) (2 / 5) :=
        (hasDerivAt_const (2 / 5 : ℝ) (chertockPsi3 ε)).hasDerivWithinAt.congr
          (fun _ hs ↦ chertockPsi_of_ge ε hs) (chertockPsi_of_ge ε le_rfl)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (2 / 5 : ℝ))]
      exact hleft.union hright
    · simp only [chertockXi_of_ge hr2.le, mul_zero, zero_pow two_ne_zero, add_zero]
      have hev : chertockPsi ε =ᶠ[nhds r] (fun _ ↦ chertockPsi3 ε) := by
        filter_upwards [Ioi_mem_nhds hr2] with s hs using chertockPsi_of_ge ε hs.le
      exact (hasDerivAt_const r (chertockPsi3 ε)).congr_of_eventuallyEq hev

/-- Global continuity of `chertockPsi ε` on `ℝ`. -/
theorem chertockPsi_continuous (ε : ℝ) : Continuous (chertockPsi ε) :=
  continuous_iff_continuousAt.mpr fun r ↦ (chertockPsi_hasDerivAt ε r).continuousAt

/-- Global continuity of `chertockXi` on `ℝ`. -/
theorem chertockXi_continuous : Continuous chertockXi := by
  let g2 : ℝ → ℝ := fun r ↦ if r ≤ 2 / 5 then 2 / max r (1 / 5) - 5 else 0
  have hg2_cont : Continuous g2 := by
    refine Continuous.if_le ?_ continuous_const continuous_id continuous_const fun r hr ↦ ?_
    · refine (continuous_const.div (continuous_id.max continuous_const) fun s ↦ ?_).sub
        continuous_const
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right s (1 / 5)))
    · rw [hr, max_eq_left (by norm_num)]; norm_num
  have hcomb : Continuous (fun r : ℝ ↦ if r ≤ 1 / 5 then (5 : ℝ) else g2 r) :=
    Continuous.if_le continuous_const hg2_cont continuous_id continuous_const fun r hr ↦ by
      rw [hr]; simp only [g2]; norm_num
  refine hcomb.congr fun r ↦ ?_
  rcases lt_trichotomy r (1 / 5) with hr1 | rfl | hr1
  · rw [chertockXi_of_lt hr1]; simp only [hr1.le, ↓reduceIte]
  · rw [chertockXi_of_mem le_rfl (by norm_num)]; simp only [le_refl, ↓reduceIte]; norm_num
  · rcases lt_trichotomy r (2 / 5) with hr2 | rfl | hr2
    · rw [chertockXi_of_mem hr1.le hr2]
      simp only [g2, not_le.mpr hr1, ↓reduceIte, hr2.le, max_eq_left hr1.le]
    · rw [chertockXi_of_ge le_rfl]; simp only [g2]; norm_num
    · rw [chertockXi_of_ge hr2.le]
      simp only [g2, not_le.mpr (show (1 / 5 : ℝ) < r by linarith), not_le.mpr hr2, ↓reduceIte]

/-- Global continuity of `chertockVortexHeight ε`, `chertockVortexVelX ε`, and
`chertockVortexVelY ε` on `ℝ × ℝ`. -/
theorem chertockVortex_continuous (ε : ℝ) :
    Continuous (Function.uncurry (chertockVortexHeight ε)) ∧
      Continuous (Function.uncurry (chertockVortexVelX ε)) ∧
      Continuous (Function.uncurry (chertockVortexVelY ε)) := by
  have hr : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
  exact ⟨continuous_const.add (continuous_const.mul ((chertockPsi_continuous ε).comp hr)),
    (continuous_const.mul continuous_snd).mul (chertockXi_continuous.comp hr),
    (continuous_const.mul continuous_fst).mul (chertockXi_continuous.comp hr)⟩

private lemma chertockXi_differentiableAt {r : ℝ} (hr1 : r ≠ 1 / 5) (hr2 : r ≠ 2 / 5) :
    DifferentiableAt ℝ chertockXi r := by
  rcases lt_or_gt_of_ne hr1 with h1 | h1
  · exact (differentiableAt_const (5 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds h1] with s hs using chertockXi_of_lt hs)
  · rcases lt_or_gt_of_ne hr2 with h2 | h2
    · have hr0 : r ≠ 0 := by linarith
      exact (((differentiableAt_const (2 : ℝ)).div differentiableAt_id
        hr0).sub_const 5).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds h1 h2] with s hs using chertockXi_of_mem hs.1.le hs.2)
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds h2] with s hs using chertockXi_of_ge hs.le)

private lemma sq_add_sq_pos {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hle; push Not at hle
  exact hxy (Prod.ext (by nlinarith [sq_nonneg x, sq_nonneg y])
    (by nlinarith [sq_nonneg x, sq_nonneg y]))

private lemma hasDerivAt_sqrt_sq_add_sq_x {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun x' : ℝ ↦ Real.sqrt (x' ^ 2 + y ^ 2)) (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
  convert ((hasDerivAt_pow 2 x).add_const (y ^ 2)).sqrt (sq_add_sq_pos hxy).ne' using 1; ring

private lemma hasDerivAt_sqrt_sq_add_sq_y {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun y' : ℝ ↦ Real.sqrt (x ^ 2 + y' ^ 2)) (y / Real.sqrt (x ^ 2 + y ^ 2)) y := by
  convert ((hasDerivAt_pow 2 y).const_add (x ^ 2)).sqrt (sq_add_sq_pos hxy).ne' using 1; ring

private lemma hasDerivAt_chertockVortexHeight_x (ε : ℝ) {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    HasDerivAt (fun x' : ℝ ↦ chertockVortexHeight ε x' y)
      (ε ^ 2 * x * chertockXi r + ε ^ 4 * x * chertockXi r ^ 2) x := by
  intro r; have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (sq_add_sq_pos hxy)).ne'
  refine (((((chertockPsi_hasDerivAt ε r).comp x (hasDerivAt_sqrt_sq_add_sq_x hxy)).const_mul
    (ε ^ 2)).const_add 1)).congr_deriv ?_
  change ε ^ 2 * ((r * chertockXi r + ε ^ 2 * r * chertockXi r ^ 2) * (x / r)) =
    ε ^ 2 * x * chertockXi r + ε ^ 4 * x * chertockXi r ^ 2
  field_simp [hr_ne]

private lemma hasDerivAt_chertockVortexHeight_y (ε : ℝ) {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    HasDerivAt (fun y' : ℝ ↦ chertockVortexHeight ε x y')
      (ε ^ 2 * y * chertockXi r + ε ^ 4 * y * chertockXi r ^ 2) y := by
  intro r; have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (sq_add_sq_pos hxy)).ne'
  refine (((((chertockPsi_hasDerivAt ε r).comp y (hasDerivAt_sqrt_sq_add_sq_y hxy)).const_mul
    (ε ^ 2)).const_add 1)).congr_deriv ?_
  change ε ^ 2 * ((r * chertockXi r + ε ^ 2 * r * chertockXi r ^ 2) * (y / r)) =
    ε ^ 2 * y * chertockXi r + ε ^ 4 * y * chertockXi r ^ 2
  field_simp [hr_ne]

/-- The Chertock et al. stationary vortex satisfies `cartesianRotatingSWEResidual = 0` at every
point away from the origin and the two piecewise-smoothness interface circles `r = 1 / 5` and
`r = 2 / 5` when `f = 1 / ε`, `g = 1 / ε ^ 2`, and `H = 0`. -/
theorem chertockVortex_is_stationary (ε x y : ℝ) (hε : ε ≠ 0) (hxy : (x, y) ≠ (0, 0))
    (hr1 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 1 / 5)
    (hr2 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 2 / 5) :
    cartesianRotatingSWEResidual (1 / ε ^ 2) (1 / ε)
      (chertockVortexHeight ε) (chertockVortexVelX ε) (chertockVortexVelY ε)
      (fun _ _ ↦ 0) x y = 0 := by
  set r := Real.sqrt (x ^ 2 + y ^ 2); set d := deriv chertockXi r
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (sq_add_sq_pos hxy)).ne'
  have hxi_d : HasDerivAt chertockXi d r := (chertockXi_differentiableAt hr1 hr2).hasDerivAt
  have hxi_x := hxi_d.comp x (hasDerivAt_sqrt_sq_add_sq_x hxy)
  have hxi_y := hxi_d.comp y (hasDerivAt_sqrt_sq_add_sq_y hxy)
  have hhx := hasDerivAt_chertockVortexHeight_x ε hxy
  have hhy := hasDerivAt_chertockVortexHeight_y ε hxy
  have hux : HasDerivAt (fun x' ↦ chertockVortexVelX ε x' y) (-ε * y * (d * (x / r))) x :=
    ((hxi_x.const_mul (-ε * y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hy_lin : HasDerivAt (fun y' : ℝ ↦ -ε * y') (-ε) y := by
    simpa using (hasDerivAt_id' y).const_mul (-ε)
  have huy : HasDerivAt (fun y' ↦ chertockVortexVelX ε x y')
      (-ε * chertockXi r + -ε * y * (d * (y / r))) y :=
    (hy_lin.mul hxi_y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hx_lin : HasDerivAt (fun x' : ℝ ↦ ε * x') ε x := by
    simpa using (hasDerivAt_id' x).const_mul ε
  have hvx : HasDerivAt (fun x' ↦ chertockVortexVelY ε x' y)
      (ε * chertockXi r + ε * x * (d * (x / r))) x :=
    (hx_lin.mul hxi_x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hvy : HasDerivAt (fun y' ↦ chertockVortexVelY ε x y') (ε * x * (d * (y / r))) y :=
    ((hxi_y.const_mul (ε * x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hhux := hhx.mul hux; have hhvy := hhy.mul hvy
  ext i; fin_cases i <;> simp only [cartesianRotatingSWEResidual_apply, Pi.zero_apply]
  · change deriv (((fun x' ↦ chertockVortexHeight ε x' y) * fun x' ↦ chertockVortexVelX ε x' y)) x +
        deriv (((fun y' ↦ chertockVortexHeight ε x y') * fun y' ↦ chertockVortexVelY ε x y')) y = 0
    rw [hhux.deriv, hhvy.deriv]; simp only [chertockVortexVelX_def, chertockVortexVelY_def, r]; ring
  · change chertockVortexVelX ε x y * deriv (fun x' ↦ chertockVortexVelX ε x' y) x +
        chertockVortexVelY ε x y * deriv (fun y' ↦ chertockVortexVelX ε x y') y + 1 / ε ^ 2 *
        deriv (fun x' ↦ chertockVortexHeight ε x' y - 0) x - 1 / ε * chertockVortexVelY ε x y = 0
    simp only [sub_zero]; rw [hux.deriv, huy.deriv, hhx.deriv]
    simp only [chertockVortexVelX_def, chertockVortexVelY_def, r]; field_simp; ring
  · change chertockVortexVelX ε x y * deriv (fun x' ↦ chertockVortexVelY ε x' y) x +
        chertockVortexVelY ε x y * deriv (fun y' ↦ chertockVortexVelY ε x y') y + 1 / ε ^ 2 *
        deriv (fun y' ↦ chertockVortexHeight ε x y' - 0) y + 1 / ε * chertockVortexVelX ε x y = 0
    simp only [sub_zero]; rw [hvx.deriv, hvy.deriv, hhy.deriv]
    simp only [chertockVortexVelX_def, chertockVortexVelY_def, r]; field_simp; ring

/-- The Chertock et al. stationary vortex also satisfies `cartesianRotatingSWEResidual = 0` at the
origin `(0, 0)`. -/
theorem chertockVortex_is_stationary_origin (ε : ℝ) (hε : ε ≠ 0) :
    cartesianRotatingSWEResidual (1 / ε ^ 2) (1 / ε)
      (chertockVortexHeight ε) (chertockVortexVelX ε) (chertockVortexVelY ε)
      (fun _ _ ↦ 0) 0 0 = 0 := by
  have hball : ∀ᶠ t : ℝ in nhds 0, Real.sqrt (t ^ 2 + (0 : ℝ) ^ 2) < 1 / 5 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 5)] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht; simpa [Real.sqrt_sq_eq_abs] using ht
  have hhx : HasDerivAt (fun x' : ℝ ↦ chertockVortexHeight ε x' 0) 0 0 := by
    refine ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul
      ((5 / 2 : ℝ) * ε ^ 2 * (1 + 5 * ε ^ 2))).const_add 1).congr_deriv
      (by ring)).congr_of_eventuallyEq (by
        filter_upwards [hball] with x' hx'
        rw [chertockVortexHeight_def, chertockPsi_of_lt ε hx', chertockPsi1,
          Real.sq_sqrt (by positivity)]; ring)
  have hhy : HasDerivAt (fun y' : ℝ ↦ chertockVortexHeight ε 0 y') 0 0 := by
    simpa [chertockVortexHeight_def, add_comm] using hhx
  have hux : HasDerivAt (fun x' : ℝ ↦ chertockVortexVelX ε x' 0) 0 0 := by
    simp [chertockVortexVelX_def, hasDerivAt_const]
  have huy : HasDerivAt (fun y' : ℝ ↦ chertockVortexVelX ε 0 y') (-5 * ε) 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).const_mul (-5 * ε)).congr_deriv
      (by ring)).congr_of_eventuallyEq (by
        filter_upwards [hball] with y' hy'
        rw [chertockVortexVelX_def, add_comm, chertockXi_of_lt hy']; ring)
  have hvx : HasDerivAt (fun x' : ℝ ↦ chertockVortexVelY ε x' 0) (5 * ε) 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).const_mul (5 * ε)).congr_deriv
      (by ring)).congr_of_eventuallyEq (by
        filter_upwards [hball] with x' hx'
        rw [chertockVortexVelY_def, chertockXi_of_lt hx']; ring)
  have hvy : HasDerivAt (fun y' : ℝ ↦ chertockVortexVelY ε 0 y') 0 0 := by
    simp [chertockVortexVelY_def, hasDerivAt_const]
  have hhux := hhx.mul hux; have hhvy := hhy.mul hvy
  ext i; fin_cases i <;> simp only [cartesianRotatingSWEResidual_apply, Pi.zero_apply]
  · change deriv (((fun x' ↦ chertockVortexHeight ε x' 0) * fun x' ↦ chertockVortexVelX ε x' 0)) 0 +
        deriv (((fun y' ↦ chertockVortexHeight ε 0 y') * fun y' ↦ chertockVortexVelY ε 0 y')) 0 = 0
    rw [hhux.deriv, hhvy.deriv]; ring
  · change chertockVortexVelX ε 0 0 * deriv (fun x' ↦ chertockVortexVelX ε x' 0) 0 +
        chertockVortexVelY ε 0 0 * deriv (fun y' ↦ chertockVortexVelX ε 0 y') 0 + 1 / ε ^ 2 *
        deriv (fun x' ↦ chertockVortexHeight ε x' 0 - 0) 0 - 1 / ε * chertockVortexVelY ε 0 0 = 0
    simp only [sub_zero]; rw [hux.deriv, huy.deriv, hhx.deriv]
    simp only [chertockVortexVelX_def, chertockVortexVelY_def]; field_simp [hε]; ring
  · change chertockVortexVelX ε 0 0 * deriv (fun x' ↦ chertockVortexVelY ε x' 0) 0 +
        chertockVortexVelY ε 0 0 * deriv (fun y' ↦ chertockVortexVelY ε 0 y') 0 + 1 / ε ^ 2 *
        deriv (fun y' ↦ chertockVortexHeight ε 0 y' - 0) 0 + 1 / ε * chertockVortexVelX ε 0 0 = 0
    simp only [sub_zero]; rw [hvx.deriv, hvy.deriv, hhy.deriv]
    simp only [chertockVortexVelX_def, chertockVortexVelY_def]; field_simp [hε]; ring

/-- Time-dependent dimensionless rotating SWE stationarity of the Chertock et al. vortex with
`Fr = ε`, `Ro = 2 * ε`, and flat bottom `H = 0` away from the origin and interface circles
`r = 1 / 5` and `r = 2 / 5`. -/
theorem chertockVortex_time_stationary (ε t x y : ℝ) (hε : ε ≠ 0) (hxy : (x, y) ≠ (0, 0))
    (hr1 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 1 / 5)
    (hr2 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 2 / 5) :
    cartesianRotatingSWETimeResidual ε (2 * ε)
      (fun _ ↦ chertockVortexHeight ε) (fun _ ↦ chertockVortexVelX ε)
      (fun _ ↦ chertockVortexVelY ε) (fun _ _ ↦ 0) t x y = 0 := by
  rw [cartesianRotatingSWETimeResidual_steady, show (2 : ℝ) / (2 * ε) = 1 / ε by field_simp [hε]]
  exact chertockVortex_is_stationary ε x y hε hxy hr1 hr2

/-- Time-dependent dimensionless rotating SWE stationarity of the Chertock et al. vortex with
`Fr = ε`, `Ro = 2 * ε`, and flat bottom `H = 0` at the origin `(0, 0)`. -/
theorem chertockVortex_time_stationary_origin (ε t : ℝ) (hε : ε ≠ 0) :
    cartesianRotatingSWETimeResidual ε (2 * ε)
      (fun _ ↦ chertockVortexHeight ε) (fun _ ↦ chertockVortexVelX ε)
      (fun _ ↦ chertockVortexVelY ε) (fun _ _ ↦ 0) t 0 0 = 0 := by
  rw [cartesianRotatingSWETimeResidual_steady, show (2 : ℝ) / (2 * ε) = 1 / ε by field_simp [hε]]
  exact chertockVortex_is_stationary_origin ε hε

/-- For every $(x, y) \neq (0, 0)$, the Cartesian geostrophic imbalance
$(g \partial_x h - f v,\; g \partial_y h + f u)$ of the Chertock vortex is
$\mathcal{O}(\varepsilon^2)$ as $\varepsilon \to 0$ with $\varepsilon \neq 0$ (even across the
interface circles $r = 1/5$ and $r = 2/5$, since $h$ is globally $C^1$). -/
theorem chertockVortex_geostrophic_asymptotic (x y : ℝ) (hxy : (x, y) ≠ (0, 0)) :
    (fun ε : ℝ ↦
      ((1 / ε ^ 2) * deriv (fun x' ↦ chertockVortexHeight ε x' y - 0) x -
          (1 / ε) * chertockVortexVelY ε x y,
        (1 / ε ^ 2) * deriv (fun y' ↦ chertockVortexHeight ε x y' - 0) y +
          (1 / ε) * chertockVortexVelX ε x y))
      =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) := by
  let c : ℝ × ℝ := (x * chertockXi (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2,
    y * chertockXi (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2)
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖, ?_⟩
  rw [eventually_nhdsWithin_iff]; refine Filter.Eventually.of_forall fun ε hε ↦ ?_
  have hε_ne : ε ≠ 0 := hε
  suffices h : ((1 / ε ^ 2) * deriv (fun x' ↦ chertockVortexHeight ε x' y - 0) x -
      (1 / ε) * chertockVortexVelY ε x y,
    (1 / ε ^ 2) * deriv (fun y' ↦ chertockVortexHeight ε x y' - 0) y +
      (1 / ε) * chertockVortexVelX ε x y) = ε ^ 2 • c by rw [h, norm_smul, mul_comm]
  simp only [sub_zero]
  rw [(hasDerivAt_chertockVortexHeight_x ε hxy).deriv,
    (hasDerivAt_chertockVortexHeight_y ε hxy).deriv]
  simp only [chertockVortexVelX_def, chertockVortexVelY_def, Prod.smul_mk, smul_eq_mul, c]
  ext <;> dsimp <;> field_simp [hε_ne] <;> ring

end StationaryVortexCartesian

/-! ### 3. Numerical Order Test: Smooth Gaussian Hump (Section 5.2) -/

section SmoothGaussianHump

/-- Bottom topography $H(\theta, \varphi) = 1 - \frac{1}{2} e^{-(\theta^2 + \varphi^2)/100}$ for
the smooth Gaussian hump numerical order test. -/
@[expose] noncomputable def gaussianHumpTopography (θ φ : ℝ) : ℝ :=
  1 - (1 / 2) * Real.exp (-(θ ^ 2 + φ ^ 2) / 100)

/-- Initial water surface height
$h(\theta, \varphi, 0) = H(\theta, \varphi) + \frac{1}{10} e^{-(\theta^2 + \varphi^2)/50}$. -/
@[expose] noncomputable def gaussianHumpInitHeight (θ φ : ℝ) : ℝ :=
  gaussianHumpTopography θ φ + (1 / 10) * Real.exp (-(θ ^ 2 + φ ^ 2) / 50)

/-- Initial longitudinal velocity
$u_\theta(\theta, \varphi, 0) = -\frac{1}{10} \varphi \, e^{-(\theta^2 + \varphi^2)/50}$. -/
@[expose] noncomputable def gaussianHumpInitVelTheta (θ φ : ℝ) : ℝ :=
  -(1 / 10) * φ * Real.exp (-(θ ^ 2 + φ ^ 2) / 50)

/-- Initial latitudinal velocity
$u_\varphi(\theta, \varphi, 0) = \frac{1}{10} \theta \, e^{-(\theta^2 + \varphi^2)/50}$. -/
@[expose] noncomputable def gaussianHumpInitVelPhi (θ φ : ℝ) : ℝ :=
  (1 / 10) * θ * Real.exp (-(θ ^ 2 + φ ^ 2) / 50)

theorem gaussianHumpTopography_def (θ φ : ℝ) :
    gaussianHumpTopography θ φ = 1 - (1 / 2) * Real.exp (-(θ ^ 2 + φ ^ 2) / 100) := rfl
theorem gaussianHumpInitHeight_def (θ φ : ℝ) :
    gaussianHumpInitHeight θ φ =
      gaussianHumpTopography θ φ + (1 / 10) * Real.exp (-(θ ^ 2 + φ ^ 2) / 50) := rfl
theorem gaussianHumpInitVelTheta_def (θ φ : ℝ) :
    gaussianHumpInitVelTheta θ φ = -(1 / 10) * φ * Real.exp (-(θ ^ 2 + φ ^ 2) / 50) := rfl
theorem gaussianHumpInitVelPhi_def (θ φ : ℝ) :
    gaussianHumpInitVelPhi θ φ = (1 / 10) * θ * Real.exp (-(θ ^ 2 + φ ^ 2) / 50) := rfl

/-- Uniform lower bound `H(θ, φ) ≥ 1 / 2` on the Gaussian hump bottom topography. -/
theorem gaussianHumpTopography_ge (θ φ : ℝ) : 1 / 2 ≤ gaussianHumpTopography θ φ := by
  rw [gaussianHumpTopography_def]
  linarith [Real.exp_le_one_iff.mpr
    (show -(θ ^ 2 + φ ^ 2) / 100 ≤ 0 by linarith [add_nonneg (sq_nonneg θ) (sq_nonneg φ)])]

/-- Strict upper bound `H(θ, φ) < 1` on the Gaussian hump bottom topography. -/
theorem gaussianHumpTopography_lt (θ φ : ℝ) : gaussianHumpTopography θ φ < 1 := by
  rw [gaussianHumpTopography_def]; linarith [Real.exp_pos (-(θ ^ 2 + φ ^ 2) / 100)]

/-- Strict positivity of initial water depth `h(θ, φ, 0) - H(θ, φ) > 0` everywhere. -/
theorem gaussianHump_depth_pos (θ φ : ℝ) :
    0 < gaussianHumpInitHeight θ φ - gaussianHumpTopography θ φ := by
  rw [gaussianHumpInitHeight_def, add_sub_cancel_left]; exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Uniform upper bound `h(θ, φ, 0) - H(θ, φ) ≤ 1 / 10` on initial water depth. -/
theorem gaussianHump_depth_le (θ φ : ℝ) :
    gaussianHumpInitHeight θ φ - gaussianHumpTopography θ φ ≤ 1 / 10 := by
  rw [gaussianHumpInitHeight_def, add_sub_cancel_left]
  linarith [Real.exp_le_one_iff.mpr
    (show -(θ ^ 2 + φ ^ 2) / 50 ≤ 0 by linarith [add_nonneg (sq_nonneg θ) (sq_nonneg φ)])]

/-- Strict lower bound `h(θ, φ, 0) > 1 / 2` on initial water surface height. -/
theorem gaussianHumpInitHeight_gt (θ φ : ℝ) : 1 / 2 < gaussianHumpInitHeight θ φ := by
  linarith [gaussianHumpTopography_ge θ φ, gaussianHump_depth_pos θ φ]

/-- Smoothness (`ContDiff ℝ ⊤`) of `gaussianHumpTopography`. -/
theorem contDiff_gaussianHumpTopography : ContDiff ℝ ⊤ (Function.uncurry gaussianHumpTopography)
    := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 - (1 / 2) * Real.exp (-(p.1 ^ 2 +
    p.2 ^ 2) / 100)); fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `gaussianHumpInitHeight`. -/
theorem contDiff_gaussianHumpInitHeight : ContDiff ℝ ⊤ (Function.uncurry gaussianHumpInitHeight)
    := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
    (1 - (1 / 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 100)) +
      (1 / 10) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 50)); fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `gaussianHumpInitVelTheta`. -/
theorem contDiff_gaussianHumpInitVelTheta :
    ContDiff ℝ ⊤ (Function.uncurry gaussianHumpInitVelTheta) := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ -(1 / 10) * p.2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 50))
  fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `gaussianHumpInitVelPhi`. -/
theorem contDiff_gaussianHumpInitVelPhi : ContDiff ℝ ⊤ (Function.uncurry gaussianHumpInitVelPhi)
    := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (1 / 10) * p.1 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 50))
  fun_prop

/-- The Gaussian hump initial velocity field is planar divergence-free:
$\partial_\theta u_\theta + \partial_\varphi u_\varphi = 0$. -/
theorem gaussianHumpInitVel_div_zero (θ φ : ℝ) :
    deriv (fun θ' ↦ gaussianHumpInitVelTheta θ' φ) θ +
      deriv (fun φ' ↦ gaussianHumpInitVelPhi θ φ') φ = 0 := by
  have h1 : HasDerivAt (fun θ' : ℝ ↦ -(θ' ^ 2 + φ ^ 2) / 50) (-(2 * θ) / 50) θ := by
    convert ((hasDerivAt_pow 2 θ).add_const (φ ^ 2)).neg.div_const (50 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun φ' : ℝ ↦ -(θ ^ 2 + φ' ^ 2) / 50) (-(2 * φ) / 50) φ := by
    convert ((hasDerivAt_pow 2 φ).const_add (θ ^ 2)).neg.div_const (50 : ℝ) using 1; ring
  have huθ : HasDerivAt (fun θ' : ℝ ↦ gaussianHumpInitVelTheta θ' φ)
      (-(1 / 10) * φ * (Real.exp (-(θ ^ 2 + φ ^ 2) / 50) * (-(2 * θ) / 50))) θ := by
    simpa [gaussianHumpInitVelTheta_def] using h1.exp.const_mul (-(1 / 10 : ℝ) * φ)
  have huφ : HasDerivAt (fun φ' : ℝ ↦ gaussianHumpInitVelPhi θ φ')
      ((1 / 10) * θ * (Real.exp (-(θ ^ 2 + φ ^ 2) / 50) * (-(2 * φ) / 50))) φ := by
    simpa [gaussianHumpInitVelPhi_def] using h2.exp.const_mul ((1 / 10 : ℝ) * θ)
  rw [huθ.deriv, huφ.deriv]; ring

end SmoothGaussianHump

/-! ### 4. Spherical Geostrophic Equilibrium Test and SM2 Balance (Section 5.3 & SM2) -/

section GalewskyZonalJet

/-- Southern boundary latitude $\varphi_0 = \pi / 7$ of the Galewsky zonal jet strip. -/
@[expose] noncomputable def galewskyPhi0 : ℝ := Real.pi / 7
/-- Northern boundary latitude $\varphi_1 = 5\pi / 14$ of the Galewsky zonal jet strip. -/
@[expose] noncomputable def galewskyPhi1 : ℝ := 5 * Real.pi / 14
/-- Peak zonal jet speed $u_{\max} = 80\,\mathrm{m/s}$. -/
@[expose] def galewskyUMax : ℝ := 80

/-- Compactly supported smooth Galewsky zonal velocity profile (with repaired normalization
$e_n = \exp(-4 / (\varphi_1 - \varphi_0)^2)$):
$$u_\theta(\varphi) = \frac{u_{\max}}{\exp(-4 / (\varphi_1 - \varphi_0)^2)}
\exp\left(\frac{1}{(\varphi - \varphi_0)(\varphi - \varphi_1)}\right)
\mathbf{1}_{(\varphi_0, \varphi_1)}(\varphi).$$ -/
@[expose] noncomputable def galewskyZonalVel (φ : ℝ) : ℝ :=
  if galewskyPhi0 < φ ∧ φ < galewskyPhi1 then
    (galewskyUMax / Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)) *
      Real.exp (1 / ((φ - galewskyPhi0) * (φ - galewskyPhi1)))
  else 0

/-- Literal printed expression for the Galewsky zonal velocity in Section 5.3 of
`arXiv:2510.16002v1` using the unexponentiated constant $e_n = -4 / (\varphi_1 - \varphi_0)^2$,
recorded to witness the midpoint sign discrepancy in
`galewskyZonalVelUnrepaired_midpoint_lt_zero`. -/
@[expose] noncomputable def galewskyZonalVelUnrepaired (φ : ℝ) : ℝ :=
  if galewskyPhi0 < φ ∧ φ < galewskyPhi1 then
    (galewskyUMax / (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)) *
      Real.exp (1 / ((φ - galewskyPhi0) * (φ - galewskyPhi1)))
  else 0

lemma galewskyPhi0_def : galewskyPhi0 = Real.pi / 7 := rfl
lemma galewskyPhi1_def : galewskyPhi1 = 5 * Real.pi / 14 := rfl
lemma galewskyUMax_def : galewskyUMax = 80 := rfl
lemma galewskyZonalVel_def (φ : ℝ) :
    galewskyZonalVel φ =
      if galewskyPhi0 < φ ∧ φ < galewskyPhi1 then
        (galewskyUMax / Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)) *
          Real.exp (1 / ((φ - galewskyPhi0) * (φ - galewskyPhi1)))
      else 0 := rfl
lemma galewskyZonalVelUnrepaired_def (φ : ℝ) :
    galewskyZonalVelUnrepaired φ =
      if galewskyPhi0 < φ ∧ φ < galewskyPhi1 then
        (galewskyUMax / (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)) *
          Real.exp (1 / ((φ - galewskyPhi0) * (φ - galewskyPhi1)))
      else 0 := rfl

/-- Strict ordering `galewskyPhi0 < galewskyPhi1` of the jet strip latitudes. -/
theorem galewskyPhi0_lt_galewskyPhi1 : galewskyPhi0 < galewskyPhi1 := by
  rw [galewskyPhi0_def, galewskyPhi1_def]; linarith [Real.pi_pos]

/-- The jet strip lies strictly in the northern mid-latitudes `(0, π / 2)`. -/
theorem galewskyPhi0_pos_and_phi1_lt :
    0 < galewskyPhi0 ∧ galewskyPhi1 < Real.pi / 2 := by
  rw [galewskyPhi0_def, galewskyPhi1_def]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Nonnegativity of `galewskyZonalVel φ` for all latitudes `φ`. -/
theorem galewskyZonalVel_nonneg (φ : ℝ) : 0 ≤ galewskyZonalVel φ := by
  rw [galewskyZonalVel_def]
  split_ifs
  · have : (0 : ℝ) ≤ galewskyUMax := by norm_num [galewskyUMax_def]
    positivity
  · exact le_rfl

/-- Compact support of `galewskyZonalVel`: it vanishes outside `(galewskyPhi0, galewskyPhi1)`. -/
theorem galewskyZonalVel_eq_zero_of_not_mem {φ : ℝ}
    (hφ : φ ∉ Set.Ioo galewskyPhi0 galewskyPhi1) : galewskyZonalVel φ = 0 := by
  rw [Set.mem_Ioo] at hφ; simp [galewskyZonalVel_def, hφ]

/-- Peak value `galewskyZonalVel ((galewskyPhi0 + galewskyPhi1) / 2) = 80` at the strip midpoint. -/
theorem galewskyZonalVel_midpoint :
    galewskyZonalVel ((galewskyPhi0 + galewskyPhi1) / 2) = 80 := by
  have hlt := galewskyPhi0_lt_galewskyPhi1
  have hmem : galewskyPhi0 < (galewskyPhi0 + galewskyPhi1) / 2 ∧
      (galewskyPhi0 + galewskyPhi1) / 2 < galewskyPhi1 := ⟨by linarith, by linarith⟩
  simp only [galewskyZonalVel_def, hmem, and_self, ↓reduceIte, galewskyUMax_def]
  rw [show ((galewskyPhi0 + galewskyPhi1) / 2 - galewskyPhi0) *
      ((galewskyPhi0 + galewskyPhi1) / 2 - galewskyPhi1) =
        -((galewskyPhi1 - galewskyPhi0) ^ 2 / 4) by ring,
    show (1 : ℝ) / -((galewskyPhi1 - galewskyPhi0) ^ 2 / 4) =
      -4 / (galewskyPhi1 - galewskyPhi0) ^ 2 by field_simp]
  exact div_mul_cancel₀ _ (Real.exp_ne_zero _)

/-- Erratum counterexample for the unexponentiated printed constant
$e_n = -4 / (\varphi_1 - \varphi_0)^2$ in Section 5.3: at the strip midpoint,
`galewskyZonalVelUnrepaired` is strictly negative (and hence unequal to `80`). -/
theorem galewskyZonalVelUnrepaired_midpoint_lt_zero :
    galewskyZonalVelUnrepaired ((galewskyPhi0 + galewskyPhi1) / 2) < 0 ∧
      galewskyZonalVelUnrepaired ((galewskyPhi0 + galewskyPhi1) / 2) ≠ 80 := by
  have hlt := galewskyPhi0_lt_galewskyPhi1
  have hmem : galewskyPhi0 < (galewskyPhi0 + galewskyPhi1) / 2 ∧
      (galewskyPhi0 + galewskyPhi1) / 2 < galewskyPhi1 := ⟨by linarith, by linarith⟩
  have hen_neg : -4 / (galewskyPhi1 - galewskyPhi0) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hlt))
  have hneg : galewskyZonalVelUnrepaired ((galewskyPhi0 + galewskyPhi1) / 2) < 0 := by
    simp only [galewskyZonalVelUnrepaired_def, hmem, and_self, ↓reduceIte, galewskyUMax_def]
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by norm_num) hen_neg) (Real.exp_pos _)
  exact ⟨hneg, by linarith⟩

/-- Global upper bound `galewskyZonalVel φ ≤ galewskyUMax` (`80 m/s`) across all latitudes `φ`. -/
theorem galewskyZonalVel_le_uMax (φ : ℝ) : galewskyZonalVel φ ≤ galewskyUMax := by
  rw [galewskyZonalVel_def]
  split_ifs with hφ
  · have hprod_neg : (φ - galewskyPhi0) * (φ - galewskyPhi1) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hφ.1) (sub_neg.mpr hφ.2)
    have hbound : -((galewskyPhi1 - galewskyPhi0) ^ 2 / 4) ≤
        (φ - galewskyPhi0) * (φ - galewskyPhi1) := by
      linarith [sq_nonneg (φ - (galewskyPhi0 + galewskyPhi1) / 2)]
    have hinv_le : 1 / ((φ - galewskyPhi0) * (φ - galewskyPhi1)) ≤
        -4 / (galewskyPhi1 - galewskyPhi0) ^ 2 := by
      rw [show -4 / (galewskyPhi1 - galewskyPhi0) ^ 2 =
        1 / (-((galewskyPhi1 - galewskyPhi0) ^ 2 / 4)) by field_simp]
      exact one_div_le_one_div_of_neg_of_le hprod_neg hbound
    have hen_pos : 0 < Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2) := Real.exp_pos _
    have hu_pos : (0 : ℝ) ≤ galewskyUMax := by norm_num [galewskyUMax_def]
    calc (galewskyUMax / Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)) *
          Real.exp (1 / ((φ - galewskyPhi0) * (φ - galewskyPhi1)))
        ≤ (galewskyUMax / Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)) *
            Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hinv_le) (div_nonneg hu_pos hen_pos.le)
      _ = galewskyUMax := div_mul_cancel₀ _ hen_pos.ne'
  · norm_num [galewskyUMax_def]

private lemma galewskyZonalVel_eq_expNegInvGlue (φ : ℝ) :
    galewskyZonalVel φ =
      (galewskyUMax / Real.exp (-4 / (galewskyPhi1 - galewskyPhi0) ^ 2)) *
        expNegInvGlue ((φ - galewskyPhi0) * (galewskyPhi1 - φ)) := by
  have hlt := galewskyPhi0_lt_galewskyPhi1
  rw [galewskyZonalVel_def]; split_ifs with hφ
  · have hpos : 0 < (φ - galewskyPhi0) * (galewskyPhi1 - φ) :=
      mul_pos (sub_pos.mpr hφ.1) (sub_pos.mpr hφ.2)
    simp only [expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
    rw [show (φ - galewskyPhi0) * (φ - galewskyPhi1) =
      -((φ - galewskyPhi0) * (galewskyPhi1 - φ)) by ring, div_neg, one_div]
  · have hnonpos : (φ - galewskyPhi0) * (galewskyPhi1 - φ) ≤ 0 := by
      rcases le_or_gt φ galewskyPhi0 with h1 | h1
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr (h1.trans hlt.le))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1.le)
          (sub_nonpos.mpr (not_lt.mp fun hlt2 ↦ hφ ⟨h1, hlt2⟩))
    rw [expNegInvGlue.zero_of_nonpos hnonpos, mul_zero]

/-- Smoothness ($C^\infty$, `ContDiff ℝ (⊤ : ℕ∞)`) of `galewskyZonalVel` on all of `ℝ` (including
across the strip endpoints `galewskyPhi0` and `galewskyPhi1`). -/
theorem contDiff_galewskyZonalVel : ContDiff ℝ (⊤ : ℕ∞) galewskyZonalVel := by
  rw [funext galewskyZonalVel_eq_expNegInvGlue]
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)))

/-- Exact dimensional spherical shallow-water residual for any steady zonal flow `(h(φ), uθ(φ), 0)`
with constant topography `H0` and constant atmospheric pressure `p0a`: components `0` and `1`
vanish identically, and component `2` vanishes iff
`P.g * deriv h φ = -(P.R * coriolisParam P.Ω φ + uθ φ * Real.tan φ) * uθ φ` (`(SM2.1)`). -/
theorem zonalFlow_dimScalarResidual_eq (P : SphericalParams)
    (h uθ : ℝ → ℝ) (H0 p0a t θ φ : ℝ)
    (hh_pos : 0 < h φ) (hcos : sigmaCoord φ ≠ 0) (hh_diff : DifferentiableAt ℝ h φ) :
    let hσ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ' ↦ h φ' * sigmaCoord φ'
    let Qθ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ' ↦ h φ' * sigmaCoord φ' * uθ φ'
    let Qφ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let ησ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ' ↦ (h φ' - H0) * sigmaCoord φ'
    let pa : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ p0a
    dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 0 = 0 ∧
      dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 1 = 0 ∧
      dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 2 =
        (h φ * sigmaCoord φ / P.R) *
          (P.g * deriv h φ + (P.R * coriolisParam P.Ω φ + uθ φ * Real.tan φ) * uθ φ) ∧
      (dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ = 0 ↔
        P.g * deriv h φ = -(P.R * coriolisParam P.Ω φ + uθ φ * Real.tan φ) * uθ φ) := by
  intro hσ Qθ Qφ ησ pa
  have h0 : dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 0 = 0 := by
    rw [dimScalarResidual_zero]; simp only [hσ, Qθ, Qφ, deriv_const, add_zero, mul_zero]
  have h1 : dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 1 = 0 := by
    rw [dimScalarResidual_one]
    simp only [hσ, Qθ, Qφ, ησ, pa, deriv_const, mul_zero, zero_mul, zero_div, add_zero, sub_zero]
  have hcos_d : HasDerivAt sigmaCoord (-Real.sin φ) φ := Real.hasDerivAt_cos φ
  have hd_ησ : deriv (fun φ' ↦ (h φ' - H0) * sigmaCoord φ') φ =
      deriv h φ * sigmaCoord φ - (h φ - H0) * Real.sin φ := by
    convert ((hh_diff.hasDerivAt.sub_const H0).mul hcos_d).deriv using 1; ring
  have h2 : dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 2 =
      (h φ * sigmaCoord φ / P.R) *
        (P.g * deriv h φ + (P.R * coriolisParam P.Ω φ + uθ φ * Real.tan φ) * uθ φ) := by
    rw [dimScalarResidual_two]
    simp only [hσ, Qθ, Qφ, ησ, pa, mul_zero, zero_div, zero_pow two_ne_zero,
      deriv_const, add_zero, hd_ησ, deriv_sigmaCoord]
    rw [Real.tan_eq_sin_div_cos, ← sigmaCoord_def]
    have hR : P.R ≠ 0 := P.R_ne_zero; have hh : h φ ≠ 0 := hh_pos.ne'; field_simp; ring
  refine ⟨h0, h1, h2, ?_⟩
  have hfac : h φ * sigmaCoord φ / P.R ≠ 0 :=
    div_ne_zero (mul_ne_zero hh_pos.ne' hcos) P.R_ne_zero
  refine ⟨fun hvec ↦ ?_, fun hbal ↦ ?_⟩
  · have h2z : dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 2 = 0 := congrFun hvec 2
    rw [h2, mul_eq_zero] at h2z; linarith [h2z.resolve_left hfac]
  · ext i; fin_cases i
    · exact h0
    · exact h1
    · change dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 2 = 0; rw [h2, hbal]; ring

/-- Comparison between exact steady nonlinear zonal flow balance and linearized spherical
geostrophic balance: they differ by the metric centrifugal term `uθ φ ^ 2 * Real.tan φ`. -/
theorem zonalFlow_geostrophic_difference (P : SphericalParams)
    (h uθ : ℝ → ℝ) (H0 θ φ : ℝ) :
    (IsSphericalGeostrophicBalanceAt P (fun _ φ' ↦ h φ' - H0) (fun _ φ' ↦ uθ φ')
      (fun _ _ ↦ 0) θ φ ↔
      P.g * deriv h φ = -(P.R * coriolisParam P.Ω φ) * uθ φ) ∧
    (-(P.R * coriolisParam P.Ω φ + uθ φ * Real.tan φ) * uθ φ -
      (-(P.R * coriolisParam P.Ω φ) * uθ φ) = -(uθ φ ^ 2 * Real.tan φ)) := by
  have hd : deriv (fun φ' ↦ h φ' - H0) φ = deriv h φ := deriv_sub_const H0
  exact ⟨by rw [isSphericalGeostrophicBalanceAt_def]; simp [hd], by ring⟩

/-- Balanced water height profile `(SM2.2)` from Supplementary Material `SM2`:
$$h(\varphi) = h_0 - \frac{1}{g} \int_{\varphi_0}^{\varphi}
R u_\theta(\xi) \left(2\Omega\sin\xi + \frac{\tan\xi}{R} u_\theta(\xi)\right)\mathrm{d}\xi.$$ -/
@[expose] noncomputable def galewskyBalancedHeight (P : SphericalParams) (h0 φ : ℝ) : ℝ :=
  h0 - (1 / P.g) * ∫ ξ in galewskyPhi0..φ,
    P.R * galewskyZonalVel ξ *
      (coriolisParam P.Ω ξ + (Real.tan ξ / P.R) * galewskyZonalVel ξ)

lemma galewskyBalancedHeight_def (P : SphericalParams) (h0 φ : ℝ) :
    galewskyBalancedHeight P h0 φ =
      h0 - (1 / P.g) * ∫ ξ in galewskyPhi0..φ,
        P.R * galewskyZonalVel ξ *
          (coriolisParam P.Ω ξ + (Real.tan ξ / P.R) * galewskyZonalVel ξ) := rfl

private noncomputable def galewskyIntegrand (P : SphericalParams) (ξ : ℝ) : ℝ :=
  P.R * galewskyZonalVel ξ * (coriolisParam P.Ω ξ + (Real.tan ξ / P.R) * galewskyZonalVel ξ)

private lemma galewskyIntegrand_eq_zero_of_not_mem (P : SphericalParams) {ξ : ℝ}
    (hξ : ξ ∉ Set.Ioo galewskyPhi0 galewskyPhi1) : galewskyIntegrand P ξ = 0 := by
  dsimp only [galewskyIntegrand]; rw [galewskyZonalVel_eq_zero_of_not_mem hξ, mul_zero, zero_mul]

private lemma galewskyPhi0_mem_Ioo : galewskyPhi0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [galewskyPhi0_pos_and_phi1_lt.1, Real.pi_pos],
    galewskyPhi0_lt_galewskyPhi1.trans galewskyPhi0_pos_and_phi1_lt.2⟩

private lemma galewskyPhi1_mem_Ioo : galewskyPhi1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [galewskyPhi0_pos_and_phi1_lt.1, galewskyPhi0_lt_galewskyPhi1, Real.pi_pos],
    galewskyPhi0_pos_and_phi1_lt.2⟩

private lemma uIcc_subset_Ioo {l r a b : ℝ} (ha : a ∈ Set.Ioo l r) (hb : b ∈ Set.Ioo l r) :
    Set.uIcc a b ⊆ Set.Ioo l r := fun x hx ↦ by
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

private lemma continuousOn_galewskyIntegrand (P : SphericalParams) :
    ContinuousOn (galewskyIntegrand P) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hu := contDiff_galewskyZonalVel.continuous.continuousOn
    (s := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
  have hcor : ContinuousOn (coriolisParam P.Ω) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (funext (coriolisParam_def P.Ω)) ▸ (continuous_const.mul Real.continuous_sin).continuousOn
  have htan : ContinuousOn Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn
      fun ξ hξ ↦ (Real.cos_pos_of_mem_Ioo hξ).ne').congr fun ξ _ ↦ Real.tan_eq_sin_div_cos ξ
  exact (continuousOn_const.mul hu).mul (hcor.add ((htan.div_const P.R).mul hu))

/-- South of `galewskyPhi0` (`φ ≤ galewskyPhi0`), `galewskyBalancedHeight P h0 φ` equals `h0`. -/
theorem galewskyBalancedHeight_of_le_phi0 (P : SphericalParams) (h0 : ℝ) {φ : ℝ}
    (hφ : φ ≤ galewskyPhi0) : galewskyBalancedHeight P h0 φ = h0 := by
  change h0 - (1 / P.g) * (∫ ξ in galewskyPhi0..φ, galewskyIntegrand P ξ) = h0
  rw [intervalIntegral.integral_congr fun ξ hξ ↦ galewskyIntegrand_eq_zero_of_not_mem P
    fun hmem ↦ not_lt.mpr (Set.uIcc_of_ge hφ ▸ hξ).2 hmem.1]; simp

/-- North of `galewskyPhi1` (`galewskyPhi1 ≤ φ`), `galewskyBalancedHeight P h0 φ` equals its
value at `galewskyPhi1`. -/
theorem galewskyBalancedHeight_of_phi1_le (P : SphericalParams) (h0 : ℝ) {φ : ℝ}
    (hφ : galewskyPhi1 ≤ φ) :
    galewskyBalancedHeight P h0 φ = galewskyBalancedHeight P h0 galewskyPhi1 := by
  change h0 - (1 / P.g) * (∫ ξ in galewskyPhi0..φ, galewskyIntegrand P ξ) =
    h0 - (1 / P.g) * (∫ ξ in galewskyPhi0..galewskyPhi1, galewskyIntegrand P ξ)
  have hint1 : IntervalIntegrable (galewskyIntegrand P) MeasureTheory.volume
      galewskyPhi0 galewskyPhi1 := ((continuousOn_galewskyIntegrand P).mono
    (uIcc_subset_Ioo galewskyPhi0_mem_Ioo galewskyPhi1_mem_Ioo)).intervalIntegrable
  have heq2 : Set.EqOn (galewskyIntegrand P) 0 (Set.uIcc galewskyPhi1 φ) := fun ξ hξ ↦
    galewskyIntegrand_eq_zero_of_not_mem P fun hmem ↦ not_lt.mpr (Set.uIcc_of_le hφ ▸ hξ).1 hmem.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1
    (continuousOn_const.congr heq2).intervalIntegrable, intervalIntegral.integral_congr heq2]; simp

/-- Fundamental Theorem of Calculus for `(SM2.2)`: at every latitude $\varphi \in (-\pi/2, \pi/2)$,
`galewskyBalancedHeight P h0` satisfies the differential balance `(SM2.1)`:
$$\partial_\varphi h(\varphi) =
-\frac{\bigl(R f(\varphi) + u_\theta(\varphi)\tan\varphi\bigr) u_\theta(\varphi)}{g}.$$ -/
theorem galewskyBalancedHeight_hasDerivAt (P : SphericalParams) (h0 : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (galewskyBalancedHeight P h0)
      (-(P.R * coriolisParam P.Ω φ + galewskyZonalVel φ * Real.tan φ) *
        galewskyZonalVel φ / P.g) φ := by
  have hcont := continuousOn_galewskyIntegrand P
  have hftc := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (uIcc_subset_Ioo galewskyPhi0_mem_Ioo hφ)).intervalIntegrable)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun ξ hξ ↦ hcont.continuousAt (Ioo_mem_nhds hξ.1 hξ.2)) φ hφ)
    (hcont.continuousAt (Ioo_mem_nhds hφ.1 hφ.2))
  refine ((hftc.const_mul (1 / P.g)).const_sub h0).congr_deriv ?_
  dsimp only [galewskyIntegrand]; have hR : P.R ≠ 0 := P.R_ne_zero; field_simp

private lemma norm_galewskyIntegrand_earth_le (ξ : ℝ) :
    ‖galewskyIntegrand earthParams ξ‖ ≤ 102000 := by
  by_cases hξ : ξ ∈ Set.Ioo galewskyPhi0 galewskyPhi1
  · have hstrip := galewskyPhi0_pos_and_phi1_lt
    have hξ0 : 0 ≤ ξ := (hstrip.1.trans hξ.1).le
    have hξ_pi2 : ξ ≤ Real.pi / 2 := (hξ.2.trans hstrip.2).le
    have hcos_lb : 2 / 7 ≤ Real.cos ξ := by
      have hlin := Real.one_sub_mul_le_cos hξ0 hξ_pi2
      have h5 : 1 - 2 / Real.pi * (5 * Real.pi / 14) = (2 / 7 : ℝ) := by
        have := Real.pi_ne_zero; field_simp; norm_num
      have hmul : 2 / Real.pi * ξ ≤ 2 / Real.pi * (5 * Real.pi / 14) :=
        mul_le_mul_of_nonneg_left (galewskyPhi1_def ▸ hξ.2.le) (by positivity)
      linarith
    have hsin0 : 0 ≤ Real.sin ξ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hξ0 (by linarith [Real.pi_pos])
    have hsin1 : Real.sin ξ ≤ 1 := Real.sin_le_one ξ
    have htan_le : Real.tan ξ ≤ 7 / 2 := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]; nlinarith
    have hu0 : 0 ≤ galewskyZonalVel ξ := galewskyZonalVel_nonneg ξ
    have hu80 : galewskyZonalVel ξ ≤ 80 := by
      simpa [galewskyUMax_def] using galewskyZonalVel_le_uMax ξ
    have hcor0 : 0 ≤ coriolisParam earthParams.Ω ξ := by
      rw [coriolisParam_def, earthParams_Ω]; positivity
    have hcor_le : coriolisParam earthParams.Ω ξ ≤ 15 / 100000 := by
      rw [coriolisParam_def, earthParams_Ω]; linarith
    have hcent0 : 0 ≤ (Real.tan ξ / earthParams.R) * galewskyZonalVel ξ :=
      mul_nonneg (div_nonneg (Real.tan_eq_sin_div_cos ξ ▸ div_nonneg hsin0 (by linarith))
        earthParams.hR.le) hu0
    have hcent_le : (Real.tan ξ / earthParams.R) * galewskyZonalVel ξ ≤ 5 / 100000 := by
      rw [earthParams_R]; nlinarith
    have hRu_le : earthParams.R * galewskyZonalVel ξ ≤ 510000000 := by rw [earthParams_R]; linarith
    have hint_nonneg : 0 ≤ galewskyIntegrand earthParams ξ :=
      mul_nonneg (mul_nonneg earthParams.hR.le hu0) (add_nonneg hcor0 hcent0)
    rw [Real.norm_eq_abs, abs_of_nonneg hint_nonneg]
    exact (mul_le_mul hRu_le
      (show coriolisParam earthParams.Ω ξ + (Real.tan ξ / earthParams.R) * galewskyZonalVel ξ ≤
        1 / 5000 by linarith)
      (add_nonneg hcor0 hcent0) (by norm_num)).trans_eq (by norm_num)
  · rw [galewskyIntegrand_eq_zero_of_not_mem earthParams hξ, norm_zero]; norm_num

private lemma galewskyBalancedHeight_earth_pos_on_strip {φ : ℝ}
    (h0 : galewskyPhi0 ≤ φ) (h1 : φ ≤ galewskyPhi1) :
    1120 < galewskyBalancedHeight earthParams 10100 φ := by
  change 1120 <
    10100 - (1 / earthParams.g) * ∫ ξ in galewskyPhi0..φ, galewskyIntegrand earthParams ξ
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := galewskyPhi0) (b := φ)
    (C := 102000) fun ξ _ ↦ norm_galewskyIntegrand_earth_le ξ
  have hint_le : (∫ ξ in galewskyPhi0..φ, galewskyIntegrand earthParams ξ) ≤
      102000 * |φ - galewskyPhi0| :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hnorm)
  have hwidth : |φ - galewskyPhi0| ≤ 6 / 7 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h0)]
    have hdiff : φ - galewskyPhi0 ≤ galewskyPhi1 - galewskyPhi0 := sub_le_sub_right h1 _
    rw [galewskyPhi1_def, galewskyPhi0_def] at hdiff
    rw [galewskyPhi0_def]; linarith [Real.pi_le_four]
  have hint_bound :
      (∫ ξ in galewskyPhi0..φ, galewskyIntegrand earthParams ξ) ≤ 102000 * (6 / 7) :=
    hint_le.trans (mul_le_mul_of_nonneg_left hwidth (by norm_num))
  have hdrop : (1 / earthParams.g) *
      (∫ ξ in galewskyPhi0..φ, galewskyIntegrand earthParams ξ) < 8980 := by
    rw [earthParams_g]; linarith
  linarith

private lemma galewskyBalancedHeight_earth_gt (φ : ℝ) :
    1120 < galewskyBalancedHeight earthParams 10100 φ := by
  rcases le_total φ galewskyPhi0 with hle0 | hge0
  · rw [galewskyBalancedHeight_of_le_phi0 earthParams 10100 hle0]; norm_num
  · rcases le_total φ galewskyPhi1 with hle1 | hge1
    · exact galewskyBalancedHeight_earth_pos_on_strip hge0 hle1
    · rw [galewskyBalancedHeight_of_phi1_le earthParams 10100 hge1]
      exact galewskyBalancedHeight_earth_pos_on_strip galewskyPhi0_lt_galewskyPhi1.le le_rfl

/-- Strict positivity of the balanced Galewsky water height
`galewskyBalancedHeight earthParams 10100 φ > 0` for all `φ : ℝ` (`h0 = 10100 m`). -/
theorem galewskyBalancedHeight_earth_pos (φ : ℝ) :
    0 < galewskyBalancedHeight earthParams 10100 φ := by
  linarith [galewskyBalancedHeight_earth_gt φ]

/-- Exact steady nonlinear shallow-water solution property for the Galewsky planetary zonal jet
`(galewskyBalancedHeight earthParams 10100, galewskyZonalVel, 0)` across the open sphere
`φ ∈ (-π/2, π/2)`. -/
theorem galewskyZonalJet_is_steady_solution (H0 p0a t θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let h := galewskyBalancedHeight earthParams 10100
    let hσ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ' ↦ h φ' * sigmaCoord φ'
    let Qθ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ' ↦ h φ' * sigmaCoord φ' * galewskyZonalVel φ'
    let Qφ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let ησ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ' ↦ (h φ' - H0) * sigmaCoord φ'
    let pa : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ p0a
    dimScalarResidual earthParams hσ Qθ Qφ ησ pa t θ φ = 0 := by
  intro h hσ Qθ Qφ ησ pa
  have hhd := galewskyBalancedHeight_hasDerivAt earthParams 10100 hφ
  refine (zonalFlow_dimScalarResidual_eq earthParams h galewskyZonalVel H0 p0a t θ φ
    (galewskyBalancedHeight_earth_pos φ) (sigmaCoord_ne_zero_of_mem_Ioo hφ)
    hhd.differentiableAt).2.2.2.mpr ?_
  dsimp only [h]; rw [hhd.deriv, mul_div_cancel₀ _ earthParams.g_ne_zero]

end GalewskyZonalJet

/-! ### 5. Perturbation of Spherical Geostrophic Equilibrium (Section 5.4) -/

section GalewskyPerturbationAndPV

/-- Localized height perturbation added to the balanced Galewsky zonal jet:
$$h'(\theta, \varphi) = 120 \cos\varphi \, e^{-(\theta / (1/3))^2}
e^{-((\pi/4 - \varphi) / (1/15))^2}.$$ -/
@[expose] noncomputable def galewskyPerturbation (θ φ : ℝ) : ℝ :=
  120 * Real.cos φ * Real.exp (-(θ / (1 / 3)) ^ 2) *
    Real.exp (-((Real.pi / 4 - φ) / (1 / 15)) ^ 2)

theorem galewskyPerturbation_def (θ φ : ℝ) :
    galewskyPerturbation θ φ =
      120 * Real.cos φ * Real.exp (-(θ / (1 / 3)) ^ 2) *
        Real.exp (-((Real.pi / 4 - φ) / (1 / 15)) ^ 2) := rfl

/-- Global amplitude bound `|h'(θ, φ)| ≤ 120` on the Galewsky height perturbation. -/
theorem abs_galewskyPerturbation_le (θ φ : ℝ) : |galewskyPerturbation θ φ| ≤ 120 := by
  rw [galewskyPerturbation_def, abs_mul, abs_mul, abs_mul, show |(120 : ℝ)| = 120 by norm_num,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have he1 : Real.exp (-(θ / (1 / 3)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have he2 : Real.exp (-((Real.pi / 4 - φ) / (1 / 15)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hp1 : 120 * |Real.cos φ| ≤ 120 := by linarith [Real.abs_cos_le_one φ]
  have hp2 : 120 * |Real.cos φ| * Real.exp (-(θ / (1 / 3)) ^ 2) ≤ 120 :=
    (mul_le_mul_of_nonneg_left he1 (by positivity)).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left he2 (by positivity)).trans (by linarith)

/-- Nonnegativity of `galewskyPerturbation θ φ` across `[-π / 2, π / 2]`. -/
theorem galewskyPerturbation_nonneg_of_mem_Icc (θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) : 0 ≤ galewskyPerturbation θ φ := by
  rw [galewskyPerturbation_def]; have := Real.cos_nonneg_of_mem_Icc hφ; positivity

/-- Strict positivity of `galewskyPerturbation θ φ` across `(-π / 2, π / 2)`. -/
theorem galewskyPerturbation_pos_of_mem_Ioo (θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < galewskyPerturbation θ φ := by
  rw [galewskyPerturbation_def]; have := Real.cos_pos_of_mem_Ioo hφ; positivity

/-- Smoothness (`ContDiff ℝ ⊤`) of `galewskyPerturbation`. -/
theorem contDiff_galewskyPerturbation : ContDiff ℝ ⊤ (Function.uncurry galewskyPerturbation) := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
    120 * Real.cos p.2 * Real.exp (-(p.1 / (1 / 3)) ^ 2) *
      Real.exp (-((Real.pi / 4 - p.2) / (1 / 15)) ^ 2)); fun_prop

/-- Uniform lower bound
`1000 < galewskyBalancedHeight earthParams 10100 φ + galewskyPerturbation θ φ` (`1000 m`) on the
perturbed Galewsky initial water height across all `(θ, φ) : ℝ × ℝ`. -/
theorem galewskyPerturbedHeight_earth_pos (θ φ : ℝ) :
    1000 < galewskyBalancedHeight earthParams 10100 φ + galewskyPerturbation θ φ := by
  linarith [galewskyBalancedHeight_earth_gt φ, (abs_le.mp (abs_galewskyPerturbation_le θ φ)).1]

/-- Relative potential vorticity $PV = (w + f) / h$ from relative vorticity $w$, Coriolis
parameter $f$, and water thickness $h$. -/
@[expose] noncomputable def relativePotentialVorticity (w f h : ℝ) : ℝ := (w + f) / h

theorem relativePotentialVorticity_def (w f h : ℝ) :
    relativePotentialVorticity w f h = (w + f) / h := rfl

/-- Positivity of `relativePotentialVorticity w f h` when `w + f > 0` and `h > 0`. -/
theorem relativePotentialVorticity_pos {w f h : ℝ} (hwf : 0 < w + f) (hh : 0 < h) :
    0 < relativePotentialVorticity w f h := div_pos hwf hh

/-- Pointwise magnitude bound `|PV| ≤ (|w| + |f|) / h` on `relativePotentialVorticity w f h`
when `0 < h`. -/
theorem abs_relativePotentialVorticity_le (w f h : ℝ) (hh : 0 < h) :
    |relativePotentialVorticity w f h| ≤ (|w| + |f|) / h := by
  rw [relativePotentialVorticity_def, abs_div, abs_of_pos hh]
  exact div_le_div_of_nonneg_right (abs_add_le w f) hh.le

/-- Uniform domain bound on `relativePotentialVorticity (w x) (f x) (h x)` over `x ∈ S`,
expressed via the domain suprema of `|w|`, `|f|` and infimum of `h` on `S`. -/
theorem abs_relativePotentialVorticity_on_le {α : Type*} (S : Set α) (w f h : α → ℝ)
    (hw_bdd : BddAbove ((fun x ↦ |w x|) '' S)) (hf_bdd : BddAbove ((fun x ↦ |f x|) '' S))
    (hh_bdd : BddBelow (h '' S)) (hh_pos : 0 < sInf (h '' S)) {x : α} (hx : x ∈ S) :
    |relativePotentialVorticity (w x) (f x) (h x)| ≤
      (sSup ((fun y ↦ |w y|) '' S) + sSup ((fun y ↦ |f y|) '' S)) / sInf (h '' S) := by
  have hw : |w x| ≤ sSup ((fun y ↦ |w y|) '' S) := le_csSup hw_bdd ⟨x, hx, rfl⟩
  have hf : |f x| ≤ sSup ((fun y ↦ |f y|) '' S) := le_csSup hf_bdd ⟨x, hx, rfl⟩
  have hh_le : sInf (h '' S) ≤ h x := csInf_le hh_bdd ⟨x, hx, rfl⟩
  exact (abs_relativePotentialVorticity_le (w x) (f x) (h x) (lt_of_lt_of_le hh_pos hh_le)).trans
    (div_le_div₀ (by linarith [abs_nonneg (w x), abs_nonneg (f x), hw, hf])
      (add_le_add hw hf) hh_pos hh_le)

/-- Uniform Coriolis potential-vorticity magnitude bound for the perturbed Galewsky initial state:
`|PV(w, f(φ), h(φ) + h'(θ, φ))| ≤ (|w| + 2 Ω) / 1000`. -/
theorem abs_galewskyPerturbed_relativePotentialVorticity_le (w θ φ : ℝ) :
    |relativePotentialVorticity w (coriolisParam earthParams.Ω φ)
      (galewskyBalancedHeight earthParams 10100 φ + galewskyPerturbation θ φ)| ≤
      (|w| + 2 * earthParams.Ω) / 1000 := by
  have hh := galewskyPerturbedHeight_earth_pos θ φ
  have hΩ : 0 ≤ earthParams.Ω := by rw [earthParams_Ω]; norm_num
  have hcor : |coriolisParam earthParams.Ω φ| ≤ 2 * earthParams.Ω := by
    rw [coriolisParam_def, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one φ)
  exact (abs_relativePotentialVorticity_le w _ _ (by linarith)).trans
    (div_le_div₀ (by positivity) (add_le_add le_rfl hcor) (by norm_num) hh.le)

/-- Linearity of `relativePotentialVorticity` in the relative vorticity argument. -/
theorem relativePotentialVorticity_add (w₁ w₂ f h : ℝ) :
    relativePotentialVorticity (w₁ + w₂) f h = w₁ / h + relativePotentialVorticity w₂ f h := by
  simp only [relativePotentialVorticity_def]; ring

end GalewskyPerturbationAndPV

/-! ### 6. Observed Meteotsunami Test: NTHMP 2010 Gulf of Mexico (Section 5.5) -/

section NTHMPMeteotsunami

/-- Idealized analytic 2D atmospheric pressure disturbance (in hPa) for the NTHMP 2010 Gulf of
Mexico meteotsunami test:
$$P(x, y) = \begin{cases}
-37.61 \, x \, \exp\big(-(y / 0.5)^2 - (x / 0.31)^2\big), & x < 0, \\
-4.665 \, x \, \exp\big(-(y / 0.5)^2 - (x / 0.5)^2\big), & x \ge 0.
\end{cases}$$ -/
@[expose] noncomputable def nthmpPressureProfile (x y : ℝ) : ℝ :=
  if x < 0 then
    -(3761 / 100) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (31 / 100)) ^ 2)
  else
    -(4665 / 1000) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (1 / 2)) ^ 2)

lemma nthmpPressureProfile_def (x y : ℝ) :
    nthmpPressureProfile x y =
      if x < 0 then
        -(3761 / 100) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (31 / 100)) ^ 2)
      else
        -(4665 / 1000) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (1 / 2)) ^ 2) := rfl

/-- At `x = 0`, `nthmpPressureProfile 0 y = 0`. -/
@[simp] theorem nthmpPressureProfile_zero_left (y : ℝ) : nthmpPressureProfile 0 y = 0 := by
  simp [nthmpPressureProfile_def]

/-- Global continuity of `Function.uncurry nthmpPressureProfile` on `ℝ × ℝ` (matching across the
ridge line `x = 0` where both branches vanish). -/
theorem continuous_nthmpPressureProfile : Continuous (Function.uncurry nthmpPressureProfile) := by
  let fL : ℝ × ℝ → ℝ := fun p ↦
    -(3761 / 100) * p.1 * Real.exp (-(p.2 / (1 / 2)) ^ 2 - (p.1 / (31 / 100)) ^ 2)
  let fR : ℝ × ℝ → ℝ := fun p ↦
    -(4665 / 1000) * p.1 * Real.exp (-(p.2 / (1 / 2)) ^ 2 - (p.1 / (1 / 2)) ^ 2)
  have hfL : Continuous fL := by dsimp [fL]; fun_prop
  have hfR : Continuous fR := by dsimp [fR]; fun_prop
  have hcomb : Continuous (fun p : ℝ × ℝ ↦ if p.1 ≤ 0 then fL p else fR p) :=
    Continuous.if_le hfL hfR continuous_fst continuous_const fun p hp ↦ by simp [fL, fR, hp]
  refine hcomb.congr fun ⟨x, y⟩ ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [nthmpPressureProfile_def, fL, hx, hx.le]
  · simp [nthmpPressureProfile_def, fL]
  · simp [nthmpPressureProfile_def, fR, not_le.mpr hx, not_lt.mpr hx.le]

private lemma mul_exp_neg_sq_le (u : ℝ) :
    u * Real.exp (-u ^ 2) ≤ Real.exp (-1 / 2) / Real.sqrt 2 := by
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  rcases le_or_gt u 0 with hu | hu
  · exact (mul_nonpos_of_nonpos_of_nonneg hu (Real.exp_pos _).le).trans (by positivity)
  · have hexp : u ^ 2 + 1 / 2 ≤ Real.exp (u ^ 2 - 1 / 2) := by
      linarith [Real.add_one_le_exp (u ^ 2 - 1 / 2)]
    have hamgm : Real.sqrt 2 * u ≤ u ^ 2 + 1 / 2 := by
      have hsq : 0 ≤ (u - 1 / Real.sqrt 2) ^ 2 := sq_nonneg _
      have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      have hcross : 2 * u * (1 / Real.sqrt 2) = Real.sqrt 2 * u := by
        field_simp; rw [Real.sq_sqrt zero_le_two]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right (hamgm.trans hexp) (Real.exp_pos (-u ^ 2)).le
    have hexp_prod : Real.exp (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2) = Real.exp (-1 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_prod] at hmul; rw [le_div_iff₀ hsqrt2]; linarith

private lemma exp_neg_half_div_sqrt_two_lt :
    Real.exp (-1 / 2) / Real.sqrt 2 < 607 / 1414 := by
  have hexp_sq : Real.exp (-1 / 2) ^ 2 < (607 / 1000 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (-1 / 2 : ℝ) = -1 by norm_num]
    exact Real.exp_neg_one_lt_d9.trans (by norm_num)
  have hexp_lt : Real.exp (-1 / 2) < 607 / 1000 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hexp_sq
  have hsqrt_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact (div_lt_div₀ hexp_lt hsqrt_gt.le (by norm_num) (by norm_num)).trans_eq (by norm_num)

private lemma exp_neg_sub_sq_le (a b : ℝ) : Real.exp (-a ^ 2 - b ^ 2) ≤ Real.exp (-b ^ 2) :=
  Real.exp_le_exp.mpr (by linarith [sq_nonneg a])

/-- Global upper bound `P(x, y) < 501 / 100` (`5.01 hPa`, sharp above the `~5.00 hPa` peak)
for the NTHMP 2010 Gulf of Mexico meteotsunami pressure profile. -/
theorem nthmpPressureProfile_lt (x y : ℝ) : nthmpPressureProfile x y < 501 / 100 := by
  rw [nthmpPressureProfile_def]; split_ifs with hx
  · set u := -x / (31 / 100)
    have hexp_le : Real.exp (-(y / (1 / 2)) ^ 2 - (x / (31 / 100)) ^ 2) ≤ Real.exp (-u ^ 2) := by
      simpa [u, neg_div, neg_sq] using exp_neg_sub_sq_le (y / (1 / 2)) (x / (31 / 100))
    have hpeak := (mul_exp_neg_sq_le u).trans_lt exp_neg_half_div_sqrt_two_lt
    calc -(3761 / 100 : ℝ) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (31 / 100)) ^ 2)
        ≤ -(3761 / 100 : ℝ) * x * Real.exp (-u ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by linarith)
      _ = (116591 / 10000 : ℝ) * (u * Real.exp (-u ^ 2)) := by dsimp [u]; ring
      _ < (116591 / 10000 : ℝ) * (607 / 1414) := mul_lt_mul_of_pos_left hpeak (by norm_num)
      _ < 501 / 100 := by norm_num
  · have hx_nonneg : 0 ≤ x := not_lt.mp hx
    have hnonpos : -(4665 / 1000 : ℝ) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (1 / 2)) ^ 2) ≤
        0 := by nlinarith [Real.exp_pos (-(y / (1 / 2)) ^ 2 - (x / (1 / 2)) ^ 2)]
    linarith

/-- Global lower bound `-(101 / 100) < P(x, y)` (`-1.01 hPa`, sharp below the `~-1.00 hPa`
trough) for the NTHMP 2010 Gulf of Mexico meteotsunami pressure profile. -/
theorem nthmpPressureProfile_gt (x y : ℝ) : -(101 / 100) < nthmpPressureProfile x y := by
  rw [nthmpPressureProfile_def]; split_ifs with hx
  · have hpos : 0 < -(3761 / 100 : ℝ) * x *
        Real.exp (-(y / (1 / 2)) ^ 2 - (x / (31 / 100)) ^ 2) := by
      nlinarith [Real.exp_pos (-(y / (1 / 2)) ^ 2 - (x / (31 / 100)) ^ 2)]
    linarith
  · have hx_nonneg : 0 ≤ x := not_lt.mp hx
    set u := x / (1 / 2)
    have hexp_le : Real.exp (-(y / (1 / 2)) ^ 2 - (x / (1 / 2)) ^ 2) ≤ Real.exp (-u ^ 2) :=
      exp_neg_sub_sq_le (y / (1 / 2)) (x / (1 / 2))
    have hpeak := (mul_exp_neg_sq_le u).trans_lt exp_neg_half_div_sqrt_two_lt
    have hneg_lt : (4665 / 1000 : ℝ) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (1 / 2)) ^ 2) <
        101 / 100 := by
      calc (4665 / 1000 : ℝ) * x * Real.exp (-(y / (1 / 2)) ^ 2 - (x / (1 / 2)) ^ 2)
          ≤ (4665 / 1000 : ℝ) * x * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (4665 / 2000 : ℝ) * (u * Real.exp (-u ^ 2)) := by dsimp [u]; ring
        _ < (4665 / 2000 : ℝ) * (607 / 1414) := mul_lt_mul_of_pos_left hpeak (by norm_num)
        _ < 101 / 100 := by norm_num
    convert neg_lt_neg hneg_lt using 1; ring

end NTHMPMeteotsunami

end Papers.arxiv_2510_16002
