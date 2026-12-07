module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.Basic
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Papers.arxiv_2510_20781.AmplitudeIntegrals
public import Papers.arxiv_2510_20781.LaplaceFamilies
public import Papers.arxiv_2510_20781.SecondHarmonicSignal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Third-Order Solvability, Pitchfork Normal Form, and Bifurcating Branches

This module formalizes under standard Lean axioms Section 4.3 and the order-parameter law of
Section 5 in Ridgway, Dalwadi, Pearce, and Chapman (`arXiv:2510.20781v1`):
1. Fredholm solvability at $\mathcal{O}(\delta^3)$, including exact vanishing / exponential
   smallness of the first solvability integral and exact invariance of the second solvability
   integral under adding a homogeneous $\mathcal{O}(\delta)$ mode $B(\tau) \cos(k x) (\eta(u), 1)^T$
   to $(\eta_2, c_2)^T$;
2. Reduction of the second $\mathcal{O}(\delta^3)$ solvability condition to the cubic
   Stuart–Landau amplitude ODE $A'(\tau) = -\frac{I_1}{I_0 + 1} k^2 A - \frac{\mu}{I_0 + 1} A^3$,
   its simplified leading-order form, positivity of $I_0(\varepsilon)$ and $I_0(\varepsilon) + 1$
   for small $\varepsilon > 0$, and $\mathcal{O}(\varepsilon)$ convergence of both ODE coefficients
   (including general $d(u^*) = d_* \neq 0$);
3. Pitchfork bifurcation analysis via `PaperLib.Analysis.Bifurcation` (`IsTrivialBranch`,
   `IsBifurcationPoint`, `exists_pitchfork_supercritical` for $\mu > 0$,
   `exists_pitchfork_subcritical` for $\mu < 0$, and odd-symmetry root pairing), together with
   linear stability exchange of the trivial and nontrivial steady branches;
4. Explicit leading-order nontrivial cell-density branches $\rho(x)$ and the square-root order
   parameter scaling $\Delta \rho / \rho^* = b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$.

## Main declarations

- `Papers.arxiv_2510_20781.thirdOrder_solvability_first_eq_zero`,
  `Papers.arxiv_2510_20781.isExpSmall_thirdOrder_solvability_first_hom`,
  `Papers.arxiv_2510_20781.thirdOrder_solvability_second_hom_eq`,
  `Papers.arxiv_2510_20781.thirdOrder_solvability_second_iff_stuartLandau`:
  $\mathcal{O}(\delta^3)$ Fredholm solvability and homogeneous-mode invariance.
- `Papers.arxiv_2510_20781.eventually_ampInt0_family_pos`,
  `Papers.arxiv_2510_20781.eventually_ampInt0_pos`,
  `Papers.arxiv_2510_20781.pitchforkCubicCoeff`,
  `Papers.arxiv_2510_20781.pitchforkCubicCoeffLead`,
  `Papers.arxiv_2510_20781.pitchforkCubicCoeff_isBigO`,
  `Papers.arxiv_2510_20781.stuartLandauRHS`,
  `Papers.arxiv_2510_20781.stuartLandauLeadRHS`,
  `Papers.arxiv_2510_20781.stuartLandauRHS_lead_eq`:
  cubic coefficient $\mu$, Stuart–Landau ODE, positivity, and $\mathcal{O}(\varepsilon)$
  asymptotics.
- `Papers.arxiv_2510_20781.pitchforkUnfoldingVF`,
  `Papers.arxiv_2510_20781.isBifurcationPoint_pitchforkUnfoldingVF`,
  `Papers.arxiv_2510_20781.exists_supercritical_pitchfork_amplitude`,
  `Papers.arxiv_2510_20781.exists_subcritical_pitchfork_amplitude`,
  `Papers.arxiv_2510_20781.pitchfork_nontrivial_stability_dichotomy`:
  supercritical ($\mu > 0$) and subcritical ($\mu < 0$) pitchfork bifurcation and stability.
- `Papers.arxiv_2510_20781.bifurcatingDensityLead`,
  `Papers.arxiv_2510_20781.bifurcatingDensity_wkbj_family_isBigO`,
  `Papers.arxiv_2510_20781.bifurcatingDensity_wkbj_isBigO`,
  `Papers.arxiv_2510_20781.densityOrderParam`,
  `Papers.arxiv_2510_20781.orderParamCoeff`,
  `Papers.arxiv_2510_20781.densityOrderParam_bifurcatingDensityLead_div`,
  `Papers.arxiv_2510_20781.densityOrderParam_wkbj_family_isBigO`,
  `Papers.arxiv_2510_20781.densityOrderParam_wkbj_isBigO`:
  nontrivial density profiles and order-parameter scaling.

## Source correspondence

- Section 4.3 (`main.tex`, lines 559–636):
  Eq. (4.42a),
  Eq. (4.47).
- Section 5 (`main.tex`, lines 659–664):
  Eq. (5.2).

## Formalization Notes

None.
-/

public section
noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Part 1: $\mathcal{O}(\delta^3)$ Solvability and Homogeneous-Mode Invariance -/

private lemma mul_neumannWavenumber' (m : ℕ) (L : ℝ) (n : ℕ) :
    (m : ℝ) * neumannWavenumber L n = neumannWavenumber L (m * n) := by
  simp only [neumannWavenumber_def, Nat.cast_mul]; ring

private lemma integral_cos_two_mul_cos_neumannWavenumber {L : ℝ} (hL : L ≠ 0) {n : ℕ}
    (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..L,
      Real.cos (2 * neumannWavenumber L n * x) * Real.cos (neumannWavenumber L n * x)) = 0 := by
  have hcongr :
      (fun x ↦ Real.cos (2 * neumannWavenumber L n * x) * Real.cos (neumannWavenumber L n * x)) =
      fun x ↦ (1 / 2 : ℝ) * Real.cos (neumannWavenumber L (3 * n) * x) +
        (1 / 2 : ℝ) * Real.cos (neumannWavenumber L n * x) := by
    ext x
    have hm3 : neumannWavenumber L (3 * n) * x =
        2 * (neumannWavenumber L n * x) + neumannWavenumber L n * x := by
      rw [← mul_neumannWavenumber' 3 L n]; push_cast; ring
    rw [show 2 * neumannWavenumber L n * x = 2 * (neumannWavenumber L n * x) by ring, hm3,
      Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (Real.cos (neumannWavenumber L n * x)) *
      Real.sin_sq_add_cos_sq (neumannWavenumber L n * x)
  rw [hcongr, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
      (Continuous.intervalIntegrable (by fun_prop) 0 L), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn),
    integral_cos_neumannWavenumber_eq_zero hL hn]; ring

private lemma thirdOrderDensityRHS_hom_pointwise (gp gpp gppp c20 c22 k : ℝ)
    (d nStar η η20 η22 : ℝ → ℝ) (A B : ℝ → ℝ) (x u τ : ℝ) (hη_u : DifferentiableAt ℝ η u)
    (hη20_u : DifferentiableAt ℝ η20 u) (hη22_u : DifferentiableAt ℝ η22 u)
    (hA_τ : DifferentiableAt ℝ A τ) :
    thirdOrderDensityRHS gp gpp gppp d nStar
      (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
      (fun x' u' τ' ↦ secondOrderDensityMode (A τ') η20 η22 k x' u' +
        B τ' * η u' * Real.cos (k * x'))
      (fun x' τ' ↦ A τ' * Real.cos (k * x'))
      (fun x' τ' ↦ secondOrderSignalMode (A τ') c20 c22 k x' + B τ' * Real.cos (k * x'))
      x u τ =
    A τ ^ 3 * ((c20 * gpp * deriv nStar u + c20 * gp * deriv η u + gp * deriv η20 u) *
        Real.cos (k * x) +
      (c22 * gpp * deriv nStar u + c22 * gp * deriv η u + gp * deriv η22 u) *
        (Real.cos (2 * k * x) * Real.cos (k * x)) +
      ((gppp / 6) * deriv nStar u + (gpp / 2) * deriv η u) * Real.cos (k * x) ^ 3) +
    (deriv A τ * η u + d u * η u * k ^ 2 * A τ) * Real.cos (k * x) +
    A τ * B τ * (gpp * deriv nStar u + 2 * gp * deriv η u) * Real.cos (k * x) ^ 2 := by
  have hd_η1_u : deriv (fun u' ↦ A τ * η u' * Real.cos (k * x)) u =
      (A τ * Real.cos (k * x)) * deriv η u := by
    rw [show (fun u' ↦ A τ * η u' * Real.cos (k * x)) =
        fun u' ↦ (A τ * Real.cos (k * x)) * η u' by ext u'; ring, deriv_const_mul_field]
  have hd_η2_u : deriv (fun u' ↦ secondOrderDensityMode (A τ) η20 η22 k x u' +
        B τ * η u' * Real.cos (k * x)) u =
      A τ ^ 2 * (deriv η20 u + Real.cos (2 * k * x) * deriv η22 u) +
        (B τ * Real.cos (k * x)) * deriv η u := by
    have h1 : HasDerivAt (fun u' ↦ secondOrderDensityMode (A τ) η20 η22 k x u')
        (A τ ^ 2 * (deriv η20 u + Real.cos (2 * k * x) * deriv η22 u)) u := by
      have ha := (hη20_u.hasDerivAt.fun_add
        (hη22_u.hasDerivAt.const_mul (Real.cos (2 * k * x)))).const_mul (A τ ^ 2)
      refine ha.congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ ?_)
      simp only [secondOrderDensityMode_apply]; ring
    have h2 : HasDerivAt (fun u' ↦ B τ * η u' * Real.cos (k * x))
        ((B τ * Real.cos (k * x)) * deriv η u) u := by
      refine (hη_u.hasDerivAt.const_mul (B τ * Real.cos (k * x))).congr_of_eventuallyEq
        (Eventually.of_forall fun u' ↦ by ring)
    exact (h1.add h2).deriv
  have hd_η1_τ : deriv (fun τ' ↦ A τ' * η u * Real.cos (k * x)) τ =
      deriv A τ * η u * Real.cos (k * x) := by
    refine (hA_τ.hasDerivAt.const_mul (η u * Real.cos (k * x))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ' ↦ by ring) |>.deriv.trans (by ring)
  have hd_η1_xx : iteratedDeriv 2 (fun x' ↦ A τ * η u * Real.cos (k * x')) x =
      A τ * η u * (-k ^ 2 * Real.cos (k * x)) := by
    rw [iteratedDeriv_const_mul_field (A τ * η u) (fun x' ↦ Real.cos (k * x')),
      iteratedDeriv_two_cos_mul]
  rw [thirdOrderDensityRHS_def, hd_η1_u, hd_η2_u, hd_η1_τ, hd_η1_xx]
  simp only [secondOrderSignalMode_apply]; ring

private lemma integral_Ioi_add6 {f1 f2 f3 f4 f5 f6 : ℝ → ℝ}
    (h1 : IntegrableOn f1 (Ioi (0 : ℝ))) (h2 : IntegrableOn f2 (Ioi (0 : ℝ)))
    (h3 : IntegrableOn f3 (Ioi (0 : ℝ))) (h4 : IntegrableOn f4 (Ioi (0 : ℝ)))
    (h5 : IntegrableOn f5 (Ioi (0 : ℝ))) (h6 : IntegrableOn f6 (Ioi (0 : ℝ))) :
    (∫ u in Ioi (0 : ℝ), (((((f1 u + f2 u) + f3 u) + f4 u) + f5 u) + f6 u)) =
      (∫ u in Ioi (0 : ℝ), f1 u) + (∫ u in Ioi (0 : ℝ), f2 u) +
      (∫ u in Ioi (0 : ℝ), f3 u) + (∫ u in Ioi (0 : ℝ), f4 u) +
      (∫ u in Ioi (0 : ℝ), f5 u) + (∫ u in Ioi (0 : ℝ), f6 u) := by
  have h12 : IntegrableOn (fun u ↦ f1 u + f2 u) (Ioi (0 : ℝ)) := h1.add h2
  have h123 : IntegrableOn (fun u ↦ (f1 u + f2 u) + f3 u) (Ioi (0 : ℝ)) := h12.add h3
  have h1234 : IntegrableOn (fun u ↦ ((f1 u + f2 u) + f3 u) + f4 u) (Ioi (0 : ℝ)) := h123.add h4
  have h12345 : IntegrableOn (fun u ↦ (((f1 u + f2 u) + f3 u) + f4 u) + f5 u) (Ioi (0 : ℝ)) :=
    h1234.add h5
  rw [integral_add h12345 h6, integral_add h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2]

private lemma integral_Ioi_thirdOrderDensityRHS_hom (gp gpp gppp c20 c22 k : ℝ)
    (d nStar η η20 η22 w : ℝ → ℝ) (A B : ℝ → ℝ) (x τ : ℝ)
    (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη20_diff : ∀ u > 0, DifferentiableAt ℝ η20 u)
    (hη22_diff : ∀ u > 0, DifferentiableAt ℝ η22 u)
    (hn_int : IntegrableOn (fun u ↦ deriv nStar u * w u) (Ioi (0 : ℝ)))
    (hη_int : IntegrableOn (fun u ↦ deriv η u * w u) (Ioi (0 : ℝ)))
    (hη20_int : IntegrableOn (fun u ↦ deriv η20 u * w u) (Ioi (0 : ℝ)))
    (hη22_int : IntegrableOn (fun u ↦ deriv η22 u * w u) (Ioi (0 : ℝ)))
    (hη0_int : IntegrableOn (fun u ↦ η u * w u) (Ioi (0 : ℝ)))
    (hdη_int : IntegrableOn (fun u ↦ d u * η u * w u) (Ioi (0 : ℝ)))
    (hA_τ : DifferentiableAt ℝ A τ) :
    let J_n : ℝ := ∫ u in Ioi (0 : ℝ), deriv nStar u * w u
    let J_η : ℝ := ∫ u in Ioi (0 : ℝ), deriv η u * w u
    let J_20 : ℝ := ∫ u in Ioi (0 : ℝ), deriv η20 u * w u
    let J_22 : ℝ := ∫ u in Ioi (0 : ℝ), deriv η22 u * w u
    let J_0 : ℝ := ∫ u in Ioi (0 : ℝ), η u * w u
    let J_d : ℝ := ∫ u in Ioi (0 : ℝ), d u * η u * w u
    (∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
        (fun x' u' τ' ↦ secondOrderDensityMode (A τ') η20 η22 k x' u' +
          B τ' * η u' * Real.cos (k * x')) (fun x' τ' ↦ A τ' * Real.cos (k * x'))
        (fun x' τ' ↦ secondOrderSignalMode (A τ') c20 c22 k x' + B τ' * Real.cos (k * x'))
        x u τ * w u) =
      (A τ ^ 3 * (c20 * gpp * J_n + c20 * gp * J_η + gp * J_20) +
        (deriv A τ * J_0 + k ^ 2 * A τ * J_d)) * Real.cos (k * x) +
      (A τ ^ 3 * (c22 * gpp * J_n + c22 * gp * J_η + gp * J_22)) *
        (Real.cos (2 * k * x) * Real.cos (k * x)) +
      (A τ ^ 3 * ((gppp / 6) * J_n + (gpp / 2) * J_η)) * Real.cos (k * x) ^ 3 +
      (A τ * B τ * (gpp * J_n + 2 * gp * J_η)) * Real.cos (k * x) ^ 2 := by
  intro J_n J_η J_20 J_22 J_0 J_d
  let α_n : ℝ := A τ ^ 3 * c20 * gpp * Real.cos (k * x) +
    A τ ^ 3 * c22 * gpp * (Real.cos (2 * k * x) * Real.cos (k * x)) +
    A τ ^ 3 * (gppp / 6) * Real.cos (k * x) ^ 3 + A τ * B τ * gpp * Real.cos (k * x) ^ 2
  let α_η : ℝ := A τ ^ 3 * c20 * gp * Real.cos (k * x) +
    A τ ^ 3 * c22 * gp * (Real.cos (2 * k * x) * Real.cos (k * x)) +
    A τ ^ 3 * (gpp / 2) * Real.cos (k * x) ^ 3 + A τ * B τ * (2 * gp) * Real.cos (k * x) ^ 2
  let α_20 : ℝ := A τ ^ 3 * gp * Real.cos (k * x)
  let α_22 : ℝ := A τ ^ 3 * gp * (Real.cos (2 * k * x) * Real.cos (k * x))
  let α_0 : ℝ := deriv A τ * Real.cos (k * x)
  let α_d : ℝ := k ^ 2 * A τ * Real.cos (k * x)
  have hpt : EqOn (fun u ↦ thirdOrderDensityRHS gp gpp gppp d nStar
        (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
        (fun x' u' τ' ↦ secondOrderDensityMode (A τ') η20 η22 k x' u' +
          B τ' * η u' * Real.cos (k * x')) (fun x' τ' ↦ A τ' * Real.cos (k * x'))
        (fun x' τ' ↦ secondOrderSignalMode (A τ') c20 c22 k x' + B τ' * Real.cos (k * x'))
        x u τ * w u)
      (fun u ↦ (((((α_n * (deriv nStar u * w u) + α_η * (deriv η u * w u)) +
        α_20 * (deriv η20 u * w u)) + α_22 * (deriv η22 u * w u)) +
        α_0 * (η u * w u)) + α_d * (d u * η u * w u))) (Ioi (0 : ℝ)) := fun u hu ↦ by
    dsimp only
    rw [thirdOrderDensityRHS_hom_pointwise gp gpp gppp c20 c22 k d nStar η
      η20 η22 A B x u τ (hη_diff u hu) (hη20_diff u hu) (hη22_diff u hu) hA_τ]
    dsimp only [α_n, α_η, α_20, α_22, α_0, α_d]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_Ioi_add6 (hn_int.const_mul α_n) (hη_int.const_mul α_η)
      (hη20_int.const_mul α_20) (hη22_int.const_mul α_22) (hη0_int.const_mul α_0)
      (hdη_int.const_mul α_d),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp only [J_n, J_η, J_20, J_22, J_0, J_d, α_n, α_η, α_20, α_22, α_0, α_d]; ring

/-- Exact evaluation of the first $\mathcal{O}(\delta^3)$ Fredholm solvability integral
$\int_0^L \int_0^\infty g_1(x, u, \tau)\,\mathrm{d}u\,\mathrm{d}x$ when an arbitrary homogeneous
mode $B(\tau) \cos(k_n x) (\eta(u), 1)^T$ is included in $(\eta_2, c_2)^T$. -/
theorem thirdOrder_solvability_first_hom_eq {L gp gpp gppp c20 c22 τ : ℝ} {n : ℕ}
    (hL : L ≠ 0) (hn : n ≠ 0) (d nStar η η20 η22 : ℝ → ℝ) (A B : ℝ → ℝ)
    (hn_cont0 : ContinuousWithinAt nStar (Ici 0) 0) (hn_diff : ∀ u > 0, DifferentiableAt ℝ nStar u)
    (hn_int : IntegrableOn (deriv nStar) (Ioi (0 : ℝ))) (hn_top : Tendsto nStar atTop (𝓝 0))
    (hη_cont0 : ContinuousWithinAt η (Ici 0) 0) (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη_int : IntegrableOn (deriv η) (Ioi (0 : ℝ))) (hη_top : Tendsto η atTop (𝓝 0))
    (hη20_diff : ∀ u > 0, DifferentiableAt ℝ η20 u)
    (hη22_diff : ∀ u > 0, DifferentiableAt ℝ η22 u)
    (hη20_int : IntegrableOn (deriv η20) (Ioi (0 : ℝ)))
    (hη22_int : IntegrableOn (deriv η22) (Ioi (0 : ℝ)))
    (hη0_int : IntegrableOn η (Ioi (0 : ℝ)))
    (hdη_int : IntegrableOn (fun u ↦ d u * η u) (Ioi (0 : ℝ)))
    (hA_τ : DifferentiableAt ℝ A τ) :
    let k := neumannWavenumber L n
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
        (fun x' u' τ' ↦ secondOrderDensityMode (A τ') η20 η22 k x' u' +
          B τ' * η u' * Real.cos (k * x')) (fun x' τ' ↦ A τ' * Real.cos (k * x'))
        (fun x' τ' ↦ secondOrderSignalMode (A τ') c20 c22 k x' + B τ' * Real.cos (k * x'))
        x u τ) =
      -(A τ * B τ * L / 2) * (gpp * nStar 0 + 2 * gp * η 0) := by
  intro k
  have hn_ftc : (∫ u in Ioi (0 : ℝ), deriv nStar u) = -nStar 0 := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hn_cont0
      (fun u hu ↦ (hn_diff u hu).hasDerivAt) hn_int hn_top
  have hη_ftc : (∫ u in Ioi (0 : ℝ), deriv η u) = -η 0 := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hη_cont0
      (fun u hu ↦ (hη_diff u hu).hasDerivAt) hη_int hη_top
  let J_n : ℝ := ∫ u in Ioi (0 : ℝ), deriv nStar u
  let J_η : ℝ := ∫ u in Ioi (0 : ℝ), deriv η u
  let J_20 : ℝ := ∫ u in Ioi (0 : ℝ), deriv η20 u
  let J_22 : ℝ := ∫ u in Ioi (0 : ℝ), deriv η22 u
  let J_0 : ℝ := ∫ u in Ioi (0 : ℝ), η u
  let J_d : ℝ := ∫ u in Ioi (0 : ℝ), d u * η u
  let C1 : ℝ := A τ ^ 3 * (c20 * gpp * J_n + c20 * gp * J_η + gp * J_20) +
    (deriv A τ * J_0 + k ^ 2 * A τ * J_d)
  let C2 : ℝ := A τ ^ 3 * (c22 * gpp * J_n + c22 * gp * J_η + gp * J_22)
  let C3 : ℝ := A τ ^ 3 * ((gppp / 6) * J_n + (gpp / 2) * J_η)
  let CB : ℝ := A τ * B τ * (gpp * J_n + 2 * gp * J_η)
  have hinner : ∀ x : ℝ, (∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
        (fun x' u' τ' ↦ secondOrderDensityMode (A τ') η20 η22 k x' u' +
          B τ' * η u' * Real.cos (k * x')) (fun x' τ' ↦ A τ' * Real.cos (k * x'))
        (fun x' τ' ↦ secondOrderSignalMode (A τ') c20 c22 k x' + B τ' * Real.cos (k * x'))
        x u τ) =
      C1 * Real.cos (k * x) + C2 * (Real.cos (2 * k * x) * Real.cos (k * x)) +
        C3 * Real.cos (k * x) ^ 3 + CB * Real.cos (k * x) ^ 2 := fun x ↦ by
    have h := integral_Ioi_thirdOrderDensityRHS_hom gp gpp gppp c20 c22 k d nStar η η20 η22
      (fun _ ↦ 1) A B x τ hη_diff hη20_diff hη22_diff (by simpa using hn_int)
      (by simpa using hη_int) (by simpa using hη20_int) (by simpa using hη22_int)
      (by simpa using hη0_int) (by simpa using hdη_int) hA_τ
    simpa only [mul_one] using h
  have hx1 : IntervalIntegrable (fun x ↦ C1 * Real.cos (k * x)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  have hx2 : IntervalIntegrable
      (fun x ↦ C2 * (Real.cos (2 * k * x) * Real.cos (k * x))) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  have hx3 : IntervalIntegrable (fun x ↦ C3 * Real.cos (k * x) ^ 3) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  have hxB : IntervalIntegrable (fun x ↦ CB * Real.cos (k * x) ^ 2) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [funext hinner, intervalIntegral.integral_add ((hx1.add hx2).add hx3) hxB,
    intervalIntegral.integral_add (hx1.add hx2) hx3, intervalIntegral.integral_add hx1 hx2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp only [k]
  rw [integral_cos_neumannWavenumber_eq_zero hL hn,
    integral_cos_two_mul_cos_neumannWavenumber hL hn,
    integral_cos_pow_three_neumannWavenumber hL hn,
    integral_cos_sq_neumannWavenumber hL hn]
  dsimp only [CB, J_n, J_η]
  rw [hn_ftc, hη_ftc]; ring

/-- Exact vanishing of the first $\mathcal{O}(\delta^3)$ Fredholm solvability integral when
$(\eta_2, c_2)^T$ carries no homogeneous mode ($B = 0$). -/
theorem thirdOrder_solvability_first_eq_zero {L gp gpp gppp c20 c22 τ : ℝ} {n : ℕ}
    (hL : L ≠ 0) (hn : n ≠ 0) (d nStar η η20 η22 : ℝ → ℝ) (A : ℝ → ℝ)
    (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη20_diff : ∀ u > 0, DifferentiableAt ℝ η20 u)
    (hη22_diff : ∀ u > 0, DifferentiableAt ℝ η22 u)
    (hn_int : IntegrableOn (deriv nStar) (Ioi (0 : ℝ)))
    (hη_int : IntegrableOn (deriv η) (Ioi (0 : ℝ)))
    (hη20_int : IntegrableOn (deriv η20) (Ioi (0 : ℝ)))
    (hη22_int : IntegrableOn (deriv η22) (Ioi (0 : ℝ)))
    (hη0_int : IntegrableOn η (Ioi (0 : ℝ)))
    (hdη_int : IntegrableOn (fun u ↦ d u * η u) (Ioi (0 : ℝ)))
    (hA_τ : DifferentiableAt ℝ A τ) :
    let k := neumannWavenumber L n
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar
        (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
        (fun x' u' _ ↦ secondOrderDensityMode (A τ) η20 η22 k x' u')
        (fun x' τ' ↦ A τ' * Real.cos (k * x'))
        (fun x' _ ↦ secondOrderSignalMode (A τ) c20 c22 k x')
        x u τ) = 0 := by
  intro k
  let J_n : ℝ := ∫ u in Ioi (0 : ℝ), deriv nStar u
  let J_η : ℝ := ∫ u in Ioi (0 : ℝ), deriv η u
  let J_20 : ℝ := ∫ u in Ioi (0 : ℝ), deriv η20 u
  let J_22 : ℝ := ∫ u in Ioi (0 : ℝ), deriv η22 u
  let J_0 : ℝ := ∫ u in Ioi (0 : ℝ), η u
  let J_d : ℝ := ∫ u in Ioi (0 : ℝ), d u * η u
  let C1 : ℝ := A τ ^ 3 * (c20 * gpp * J_n + c20 * gp * J_η + gp * J_20) +
    (deriv A τ * J_0 + k ^ 2 * A τ * J_d)
  let C2 : ℝ := A τ ^ 3 * (c22 * gpp * J_n + c22 * gp * J_η + gp * J_22)
  let C3 : ℝ := A τ ^ 3 * ((gppp / 6) * J_n + (gpp / 2) * J_η)
  have hinner : ∀ x : ℝ, (∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar
        (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
        (fun x' u' _ ↦ secondOrderDensityMode (A τ) η20 η22 k x' u')
        (fun x' τ' ↦ A τ' * Real.cos (k * x'))
        (fun x' _ ↦ secondOrderSignalMode (A τ) c20 c22 k x')
        x u τ) =
      C1 * Real.cos (k * x) + C2 * (Real.cos (2 * k * x) * Real.cos (k * x)) +
        C3 * Real.cos (k * x) ^ 3 := fun x ↦ by
    have h := integral_Ioi_thirdOrderDensityRHS_hom gp gpp gppp c20 c22 k d nStar η η20 η22
      (fun _ ↦ 1) A (fun _ ↦ 0) x τ hη_diff hη20_diff hη22_diff (by simpa using hn_int)
      (by simpa using hη_int) (by simpa using hη20_int) (by simpa using hη22_int)
      (by simpa using hη0_int) (by simpa using hdη_int) hA_τ
    have hcongr : (∫ u in Ioi (0 : ℝ), thirdOrderDensityRHS gp gpp gppp d nStar
          (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
          (fun x' u' _ ↦ secondOrderDensityMode (A τ) η20 η22 k x' u')
          (fun x' τ' ↦ A τ' * Real.cos (k * x'))
          (fun x' _ ↦ secondOrderSignalMode (A τ) c20 c22 k x') x u τ) =
        (∫ u in Ioi (0 : ℝ), thirdOrderDensityRHS gp gpp gppp d nStar
          (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
          (fun x' u' τ' ↦ secondOrderDensityMode (A τ') η20 η22 k x' u' +
            (0 : ℝ) * η u' * Real.cos (k * x')) (fun x' τ' ↦ A τ' * Real.cos (k * x'))
          (fun x' τ' ↦ secondOrderSignalMode (A τ') c20 c22 k x' + (0 : ℝ) * Real.cos (k * x'))
          x u τ * 1) := by
      congr 1; ext u; simp only [zero_mul, add_zero, mul_one, thirdOrderDensityRHS_def]
    rw [hcongr, h]
    simp only [mul_one, mul_zero, zero_mul, add_zero]
    dsimp only [C1, C2, C3, J_n, J_η, J_20, J_22, J_0, J_d]
  rw [funext hinner, intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 L).add
        (Continuous.intervalIntegrable (by fun_prop) 0 L))
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  dsimp only [k]
  rw [integral_cos_neumannWavenumber_eq_zero hL hn,
    integral_cos_two_mul_cos_neumannWavenumber hL hn,
    integral_cos_pow_three_neumannWavenumber hL hn]; ring

private lemma isExpSmall_steadyDensityLead_zero (rhoStar : ℝ) {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦ steadyDensityLead rhoStar lam uStar ε 0) := by
  refine (((isExpSmall_gaussKernel_at_zero hlam huStar).mul_rpow (-(1 / 2 : ℝ))).const_mul
    (rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [steadyDensityLead_def, steadyNormLead_def,
    show lam / (2 * Real.pi * ε) = (lam / (2 * Real.pi)) / ε by ring,
    Real.sqrt_div (by positivity : 0 ≤ lam / (2 * Real.pi)) ε,
    div_eq_mul_inv _ (Real.sqrt ε), Real.sqrt_eq_rpow ε, ← rpow_neg hε.le]; ring

/-- Exponential smallness of the first $\mathcal{O}(\delta^3)$ Fredholm solvability integral for
WKBJ profiles `steadyDensityLead` and `wkbjEta`, even when an arbitrary homogeneous mode
$B(\tau) \cos(k_n x) (\eta(u), 1)^T$ is included in $(\eta_2, c_2)^T$. -/
theorem isExpSmall_thirdOrder_solvability_first_hom
    {L lam uStar rhoStar gp gpp gppp p τ : ℝ} {n : ℕ}
    {c20 c22 : ℝ → ℝ} {d : ℝ → ℝ} {q η20 η22 : ℝ → ℝ → ℝ} (A B : ℝ → ℝ)
    (hL : L ≠ 0) (hn : n ≠ 0) (hlam : 0 < lam) (huStar : 0 < uStar)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ioi (0 : ℝ))))
    (hd_poly : IsPolyBoundedOnIoi d uStar)
    (hq_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (q ε) u)
    (hq_poly : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyBoundedOnIoi (q ε) uStar ∧
      IsPolyBoundedOnIoi (deriv (q ε)) uStar)
    (hq0_bigO : (fun ε ↦ q ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hη20_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, DifferentiableAt ℝ (η20 ε) u)
    (hη22_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, DifferentiableAt ℝ (η22 ε) u)
    (hη20_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (deriv (η20 ε)) (Ioi (0 : ℝ)))
    (hη22_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (deriv (η22 ε)) (Ioi (0 : ℝ)))
    (hA_τ : DifferentiableAt ℝ A τ) :
    let k := neumannWavenumber L n
    IsExpSmall (fun ε ↦ ∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d (steadyDensityLead rhoStar lam uStar ε)
        (fun x' u' τ' ↦ A τ' * wkbjEta lam uStar ε (q ε) u' * Real.cos (k * x'))
        (fun x' u' τ' ↦ secondOrderDensityMode (A τ') (η20 ε) (η22 ε) k x' u' +
          B τ' * wkbjEta lam uStar ε (q ε) u' * Real.cos (k * x'))
        (fun x' τ' ↦ A τ' * Real.cos (k * x'))
        (fun x' τ' ↦ secondOrderSignalMode (A τ') (c20 ε) (c22 ε) k x' +
          B τ' * Real.cos (k * x'))
        x u τ) := by
  intro k
  have hexp_n := (isExpSmall_steadyDensityLead_zero rhoStar hlam huStar).const_mul gpp
  have hexp_η := ((isExpSmall_mul_isBigO_rpow_right (isExpSmall_gaussKernel_at_zero hlam huStar)
    hq0_bigO).mul_rpow (-(3 / 2 : ℝ))).const_mul (2 * gp)
  refine ((hexp_n.add hexp_η).const_mul (-(A τ * B τ * L / 2))).congr ?_
  filter_upwards [self_mem_nhdsWithin, hq_cd, hq_poly, hη20_diff, hη22_diff, hη20_int,
    hη22_int] with ε (hε : 0 < ε) hqc ⟨hqp, hq'p⟩ h20d h22d h20i h22i
  have hn_cont : Continuous (steadyDensityLead rhoStar lam uStar ε) :=
    (continuous_const.mul (continuous_gaussKernel lam uStar ε)).congr
      (fun u ↦ (steadyDensityLead_apply _ _ _ _ u).symm)
  have hn_int : IntegrableOn (deriv (steadyDensityLead rhoStar lam uStar ε)) (Ioi (0 : ℝ)) := by
    rw [show deriv (steadyDensityLead rhoStar lam uStar ε) =
        fun u ↦ (-ε ^ (-(3 / 2 : ℝ)) * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi))) *
          ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) by
      ext u; rw [deriv_steadyDensityLead rhoStar hlam hε uStar u, pow_one]; ring]
    exact ((integrable_sub_pow_gaussKernel hlam hε uStar 1).const_mul _).integrableOn
  have hn_top : Tendsto (steadyDensityLead rhoStar lam uStar ε) atTop (𝓝 0) :=
    (tendsto_gaussKernel_mul_atTop hlam hε
      (IsPolyBoundedOnIoi.const (steadyNormLead rhoStar lam ε) uStar)).congr'
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _; rw [steadyDensityLead_apply, mul_comm])
  have hn_diff : ∀ u > 0, DifferentiableAt ℝ (steadyDensityLead rhoStar lam uStar ε) u := fun u _ ↦
    (((hasDerivAt_gaussKernel lam uStar ε u).const_mul (steadyNormLead rhoStar lam ε)
      ).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ steadyDensityLead_apply _ _ _ _ v)
      ).differentiableAt
  have hη_diff_all : ∀ u ≥ 0, DifferentiableAt ℝ (wkbjEta lam uStar ε (q ε)) u := fun u hu ↦ by
    rw [show wkbjEta lam uStar ε (q ε) = fun v ↦ ε ^ (-(3 / 2 : ℝ)) * q ε v *
      gaussKernel lam uStar ε v from funext fun _ ↦ wkbjEta_apply _ _ _ _ _]
    exact ((differentiableAt_const _).mul ((hqc u hu).differentiableAt one_ne_zero)).mul
      (differentiable_gaussKernel lam uStar ε u)
  have hq_meas : AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable
      (fun u (hu : 0 < u) ↦ (hqc u hu.le).continuousAt.continuousWithinAt) measurableSet_Ioi
  have hq'_meas : AEStronglyMeasurable (deriv (q ε)) (volume.restrict (Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ by
      have h0 : ContDiffAt ℝ 0 (deriv (q ε)) u := by
        simpa only [iteratedDeriv_one] using (hqc u hu.le).derivWithin (m := 0) (by norm_num)
      exact h0.continuousAt.continuousWithinAt) measurableSet_Ioi
  have hη_int : IntegrableOn (deriv (wkbjEta lam uStar ε (q ε))) (Ioi (0 : ℝ)) := by
    have hpt : EqOn (deriv (wkbjEta lam uStar ε (q ε)))
        (fun u ↦ (ε ^ (-(3 / 2 : ℝ)) * (deriv (q ε) u - (lam / ε) * (u - uStar) ^ 1 * q ε u)) *
          gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) := fun u (hu : 0 < u) ↦ by
      dsimp only
      have hd' : HasDerivAt (wkbjEta lam uStar ε (q ε)) _ u :=
        ((((hqc u hu.le).differentiableAt one_ne_zero).hasDerivAt.fun_mul
          (hasDerivAt_gaussKernel lam uStar ε u)).const_mul (ε ^ (-(3 / 2 : ℝ)))
          ).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by rw [wkbjEta_apply]; ring)
      rw [hd'.deriv, pow_one]; ring
    have hlin_meas : AEStronglyMeasurable (fun u ↦ (lam / ε) * (u - uStar) ^ 1)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (((continuous_id.sub continuous_const).pow 1).aestronglyMeasurable).const_mul (lam / ε)
    have hlin_poly := ((IsPolyBoundedOnIoi.sub_pow 1 uStar).const_mul (lam / ε)).mul hqp
    exact (integrableOn_mul_gaussKernel_Ioi hlam hε
      ((hq'_meas.sub (hlin_meas.mul hq_meas)).const_mul _)
      ((hq'p.sub hlin_poly).const_mul _)).congr_fun hpt.symm measurableSet_Ioi
  have hη_top : Tendsto (wkbjEta lam uStar ε (q ε)) atTop (𝓝 0) :=
    (tendsto_gaussKernel_mul_atTop hlam hε (hqp.const_mul (ε ^ (-(3 / 2 : ℝ))))).congr'
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _; rw [wkbjEta_apply]; ring)
  have hη0_int : IntegrableOn (wkbjEta lam uStar ε (q ε)) (Ioi (0 : ℝ)) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε (hq_meas.const_mul (ε ^ (-(3 / 2 : ℝ))))
      (hqp.const_mul _)).congr_fun
      (fun u _ ↦ by rw [wkbjEta_apply]) measurableSet_Ioi
  have hdη_int : IntegrableOn (fun u ↦ d u * wkbjEta lam uStar ε (q ε) u) (Ioi (0 : ℝ)) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε
      ((hd_meas.mul hq_meas).const_mul (ε ^ (-(3 / 2 : ℝ))))
      ((hd_poly.mul hqp).const_mul _)).congr_fun
      (fun u _ ↦ by dsimp only [Pi.mul_apply]; rw [wkbjEta_apply]; ring) measurableSet_Ioi
  rw [thirdOrder_solvability_first_hom_eq (c20 := c20 ε) (c22 := c22 ε) hL hn d
    (steadyDensityLead rhoStar lam uStar ε) (wkbjEta lam uStar ε (q ε)) (η20 ε) (η22 ε) A B
    hn_cont.continuousAt.continuousWithinAt hn_diff hn_int hn_top
    (hη_diff_all 0 le_rfl).continuousAt.continuousWithinAt (fun u hu ↦ hη_diff_all u hu.le)
    hη_int hη_top h20d h22d h20i h22i hη0_int hdη_int hA_τ, wkbjEta_apply]
  ring

/-- Cubic Stuart–Landau coefficient $\mu$ defined in Eq. (4.43b). -/
def pitchforkCubicCoeff (gp gpp gppp c20 c22 I2 I3 I4 I5 : ℝ) : ℝ :=
  (c20 + c22 / 2) * (gpp * I2 + gp * I3) + (gppp * I2 + 3 * gpp * I3) / 8 +
    gp * (I4 + I5 / 2)

@[grind =]
theorem pitchforkCubicCoeff_def (gp gpp gppp c20 c22 I2 I3 I4 I5 : ℝ) :
    pitchforkCubicCoeff gp gpp gppp c20 c22 I2 I3 I4 I5 =
      (c20 + c22 / 2) * (gpp * I2 + gp * I3) + (gppp * I2 + 3 * gpp * I3) / 8 +
        gp * (I4 + I5 / 2) := by rfl

/-- Exact evaluation and homogeneous-mode invariance of the second $\mathcal{O}(\delta^3)$
Fredholm solvability integral against $(W(u)\cos(k_n x), \cos(k_n x))$ for $n \neq 0$, $L \neq 0$,
yielding $(L / 2) ((I_0 + 1) A'(\tau) + I_1 k_n^2 A(\tau) + \mu A(\tau)^3)$ independently of
any homogeneous mode $B(\tau) \cos(k_n x) (\eta(u), 1)^T$ in $(\eta_2, c_2)^T$. -/
theorem thirdOrder_solvability_second_hom_eq {L gp gpp gppp c20 c22 τ : ℝ} {n : ℕ}
    (hL : L ≠ 0) (hn : n ≠ 0) (d nStar η η20 η22 W : ℝ → ℝ) (A B : ℝ → ℝ)
    (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη20_diff : ∀ u > 0, DifferentiableAt ℝ η20 u)
    (hη22_diff : ∀ u > 0, DifferentiableAt ℝ η22 u)
    (hI0 : IntegrableOn (fun u ↦ η u * W u) (Ioi (0 : ℝ)))
    (hI1 : IntegrableOn (fun u ↦ d u * η u * W u) (Ioi (0 : ℝ)))
    (hI2 : IntegrableOn (fun u ↦ deriv nStar u * W u) (Ioi (0 : ℝ)))
    (hI3 : IntegrableOn (fun u ↦ deriv η u * W u) (Ioi (0 : ℝ)))
    (hI4 : IntegrableOn (fun u ↦ deriv η20 u * W u) (Ioi (0 : ℝ)))
    (hI5 : IntegrableOn (fun u ↦ deriv η22 u * W u) (Ioi (0 : ℝ)))
    (hA_τ : DifferentiableAt ℝ A τ) :
    let k := neumannWavenumber L n
    let mu := pitchforkCubicCoeff gp gpp gppp c20 c22
      (ampInt2 nStar W) (ampInt3 η W) (ampInt4 η20 W) (ampInt5 η22 W)
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar (fun x u τ ↦ A τ * η u * Real.cos (k * x))
        (fun x u τ ↦ secondOrderDensityMode (A τ) η20 η22 k x u + B τ * η u *
          Real.cos (k * x)) (fun x τ ↦ A τ * Real.cos (k * x)) (fun x τ ↦ secondOrderSignalMode
          (A τ) c20 c22 k x + B τ * Real.cos (k * x)) x u τ * W u * Real.cos (k * x)) +
      (∫ x in (0 : ℝ)..L,
        thirdOrderSignalRHS (fun x' τ' ↦ A τ' * Real.cos (k * x')) x τ * Real.cos (k * x)) =
      (L / 2) * ((ampInt0 η W + 1) * deriv A τ + ampInt1 d η W * k ^ 2 * A τ +
        mu * A τ ^ 3) := by
  intro k mu
  let I0 := ampInt0 η W; let I1 := ampInt1 d η W; let I2 := ampInt2 nStar W
  let I3 := ampInt3 η W; let I4 := ampInt4 η20 W; let I5 := ampInt5 η22 W
  let P1 : ℝ := A τ ^ 3 * (c20 * (gpp * I2 + gp * I3) + gp * I4) +
    deriv A τ * I0 + k ^ 2 * A τ * I1
  let P2 : ℝ := A τ ^ 3 * (c22 * (gpp * I2 + gp * I3) + gp * I5)
  let P4 : ℝ := A τ ^ 3 * ((gppp / 6) * I2 + (gpp / 2) * I3)
  let PB : ℝ := A τ * B τ * (gpp * I2 + 2 * gp * I3)
  have hinner : ∀ x : ℝ, (∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar (fun x u τ ↦ A τ * η u * Real.cos (k * x))
        (fun x u τ ↦ secondOrderDensityMode (A τ) η20 η22 k x u + B τ * η u *
          Real.cos (k * x)) (fun x τ ↦ A τ * Real.cos (k * x)) (fun x τ ↦ secondOrderSignalMode
          (A τ) c20 c22 k x + B τ * Real.cos (k * x)) x u τ * W u * Real.cos (k * x)) =
      P1 * Real.cos (k * x) ^ 2 + P2 * (Real.cos (2 * k * x) * Real.cos (k * x) ^ 2) +
        P4 * Real.cos (k * x) ^ 4 + PB * Real.cos (k * x) ^ 3 := fun x ↦ by
    have hmul : ∀ {f : ℝ → ℝ}, IntegrableOn (fun u ↦ f u * W u) (Ioi (0 : ℝ)) →
        IntegrableOn (fun u ↦ f u * (W u * Real.cos (k * x))) (Ioi (0 : ℝ)) := fun hf ↦
      IntegrableOn.congr_fun (hf.mul_const (Real.cos (k * x))) (fun _ _ ↦ mul_assoc _ _ _)
        measurableSet_Ioi
    have h := integral_Ioi_thirdOrderDensityRHS_hom gp gpp gppp c20 c22 k d nStar η η20 η22
      (fun u ↦ W u * Real.cos (k * x)) A B x τ hη_diff hη20_diff hη22_diff
      (hmul hI2) (hmul hI3) (hmul hI4) (hmul hI5) (hmul hI0) (hmul hI1) hA_τ
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ mul_assoc _ _ _), h]
    have hJ : ∀ f : ℝ → ℝ, (∫ u in Ioi (0 : ℝ), f u * (W u * Real.cos (k * x))) =
        (∫ u in Ioi (0 : ℝ), f u * W u) * Real.cos (k * x) := fun f ↦ by
      rw [← integral_mul_const]; congr 1; ext u; ring
    simp only [hJ]
    rw [← ampInt2_def, ← ampInt3_def, ← ampInt4_def, ← ampInt5_def, ← ampInt0_def, ← ampInt1_def]
    dsimp only [P1, P2, P4, PB]; ring
  have hsig_pt : ∀ x : ℝ,
      thirdOrderSignalRHS (fun x' τ' ↦ A τ' * Real.cos (k * x')) x τ * Real.cos (k * x) =
        deriv A τ * Real.cos (k * x) ^ 2 := fun x ↦ by
    have hd : deriv (fun τ' ↦ A τ' * Real.cos (k * x)) τ = deriv A τ * Real.cos (k * x) :=
      (hA_τ.hasDerivAt.mul_const (Real.cos (k * x))).deriv
    rw [thirdOrderSignalRHS_apply, hd]; ring
  rw [funext hinner, funext hsig_pt, intervalIntegral.integral_add
      (((Continuous.intervalIntegrable (by fun_prop) 0 L).add
        (Continuous.intervalIntegrable (by fun_prop) 0 L)).add
        (Continuous.intervalIntegrable (by fun_prop) 0 L))
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop) 0 L).add
      (Continuous.intervalIntegrable (by fun_prop) 0 L))
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  dsimp only [k]
  rw [integral_cos_sq_neumannWavenumber hL hn, integral_cos_two_mul_cos_sq_neumannWavenumber hL hn,
    integral_cos_pow_four_neumannWavenumber hL hn, integral_cos_pow_three_neumannWavenumber hL hn]
  dsimp only [mu, P1, P2, P4, I0, I1, I2, I3, I4, I5]; rw [pitchforkCubicCoeff_def]; ring

/-- Invariance of the second $\mathcal{O}(\delta^3)$ Fredholm solvability integral under adding
a homogeneous $\mathcal{O}(\delta)$ mode $B(\tau) \cos(k_n x) (\eta(u), 1)^T$
to $(\eta_2, c_2)^T$. -/
theorem thirdOrder_solvability_second_hom_invariant {L gp gpp gppp c20 c22 τ : ℝ} {n : ℕ}
    (hL : L ≠ 0) (hn : n ≠ 0) (d nStar η η20 η22 W : ℝ → ℝ) (A B : ℝ → ℝ)
    (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη20_diff : ∀ u > 0, DifferentiableAt ℝ η20 u)
    (hη22_diff : ∀ u > 0, DifferentiableAt ℝ η22 u)
    (hI0 : IntegrableOn (fun u ↦ η u * W u) (Ioi (0 : ℝ)))
    (hI1 : IntegrableOn (fun u ↦ d u * η u * W u) (Ioi (0 : ℝ)))
    (hI2 : IntegrableOn (fun u ↦ deriv nStar u * W u) (Ioi (0 : ℝ)))
    (hI3 : IntegrableOn (fun u ↦ deriv η u * W u) (Ioi (0 : ℝ)))
    (hI4 : IntegrableOn (fun u ↦ deriv η20 u * W u) (Ioi (0 : ℝ)))
    (hI5 : IntegrableOn (fun u ↦ deriv η22 u * W u) (Ioi (0 : ℝ)))
    (hA_τ : DifferentiableAt ℝ A τ) :
    let k := neumannWavenumber L n
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar (fun x u τ ↦ A τ * η u * Real.cos (k * x))
        (fun x u τ ↦ secondOrderDensityMode (A τ) η20 η22 k x u + B τ * η u *
          Real.cos (k * x)) (fun x τ ↦ A τ * Real.cos (k * x)) (fun x τ ↦ secondOrderSignalMode
          (A τ) c20 c22 k x + B τ * Real.cos (k * x)) x u τ * W u * Real.cos (k * x)) =
      (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
        thirdOrderDensityRHS gp gpp gppp d nStar
          (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
          (fun x' u' _ ↦ secondOrderDensityMode (A τ) η20 η22 k x' u')
          (fun x' τ' ↦ A τ' * Real.cos (k * x'))
          (fun x' _ ↦ secondOrderSignalMode (A τ) c20 c22 k x')
          x u τ * W u * Real.cos (k * x)) := by
  intro k
  have hB := thirdOrder_solvability_second_hom_eq (gp := gp) (gpp := gpp) (gppp := gppp)
    (c20 := c20) (c22 := c22) hL hn d nStar η η20 η22 W A B hη_diff hη20_diff hη22_diff
    hI0 hI1 hI2 hI3 hI4 hI5 hA_τ
  have h0 := thirdOrder_solvability_second_hom_eq (gp := gp) (gpp := gpp) (gppp := gppp)
    (c20 := c20) (c22 := c22) hL hn d nStar η η20 η22 W A (fun _ ↦ 0) hη_diff hη20_diff
    hη22_diff hI0 hI1 hI2 hI3 hI4 hI5 hA_τ
  simp only [zero_mul, add_zero] at h0
  have h0_eq : (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      thirdOrderDensityRHS gp gpp gppp d nStar (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
        (fun x' u' τ' ↦ secondOrderDensityMode (A τ') η20 η22 k x' u')
        (fun x' τ' ↦ A τ' * Real.cos (k * x')) (fun x' τ' ↦ secondOrderSignalMode (A τ') c20 c22 k
          x') x u τ * W u * Real.cos (k * x)) =
      (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
        thirdOrderDensityRHS gp gpp gppp d nStar (fun x' u' τ' ↦ A τ' * η u' * Real.cos (k * x'))
          (fun x' u' _ ↦ secondOrderDensityMode (A τ) η20 η22 k x' u')
          (fun x' τ' ↦ A τ' * Real.cos (k * x')) (fun x' _ ↦ secondOrderSignalMode (A τ) c20 c22
            k x') x u τ * W u * Real.cos (k * x)) :=
    intervalIntegral.integral_congr fun x _ ↦ setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp only [thirdOrderDensityRHS_def]
  dsimp only [k] at hB h0 h0_eq ⊢; linarith

/-- Right-hand side of the cubic Stuart–Landau amplitude ODE Eq. (4.43a):
$-\frac{I_1}{I_0 + 1} k^2 A - \frac{\mu}{I_0 + 1} A^3$. -/
def stuartLandauRHS (I0 I1 mu k A : ℝ) : ℝ :=
  -(I1 / (I0 + 1)) * k ^ 2 * A - (mu / (I0 + 1)) * A ^ 3

@[grind =]
theorem stuartLandauRHS_def (I0 I1 mu k A : ℝ) :
    stuartLandauRHS I0 I1 mu k A = -(I1 / (I0 + 1)) * k ^ 2 * A - (mu / (I0 + 1)) * A ^ 3 := by
  rfl

/-- Exact equivalence between the second $\mathcal{O}(\delta^3)$ Fredholm solvability condition
and the cubic Stuart–Landau amplitude ODE Eq. (4.43a) whenever $L > 0$, $n \neq 0$,
and $I_0 + 1 \neq 0$. -/
theorem thirdOrder_solvability_second_iff_stuartLandau {L gp gpp gppp c20 c22 τ : ℝ} {n : ℕ}
    (hL : 0 < L) (hn : n ≠ 0) (d nStar η η20 η22 W : ℝ → ℝ) (A B : ℝ → ℝ)
    (hI0_ne : ampInt0 η W + 1 ≠ 0)
    (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη20_diff : ∀ u > 0, DifferentiableAt ℝ η20 u)
    (hη22_diff : ∀ u > 0, DifferentiableAt ℝ η22 u)
    (hI0 : IntegrableOn (fun u ↦ η u * W u) (Ioi (0 : ℝ)))
    (hI1 : IntegrableOn (fun u ↦ d u * η u * W u) (Ioi (0 : ℝ)))
    (hI2 : IntegrableOn (fun u ↦ deriv nStar u * W u) (Ioi (0 : ℝ)))
    (hI3 : IntegrableOn (fun u ↦ deriv η u * W u) (Ioi (0 : ℝ)))
    (hI4 : IntegrableOn (fun u ↦ deriv η20 u * W u) (Ioi (0 : ℝ)))
    (hI5 : IntegrableOn (fun u ↦ deriv η22 u * W u) (Ioi (0 : ℝ)))
    (hA_τ : DifferentiableAt ℝ A τ) :
    let k := neumannWavenumber L n
    let mu := pitchforkCubicCoeff gp gpp gppp c20 c22
      (ampInt2 nStar W) (ampInt3 η W) (ampInt4 η20 W) (ampInt5 η22 W)
    ((∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
        thirdOrderDensityRHS gp gpp gppp d nStar (fun x u τ ↦ A τ * η u * Real.cos (k * x))
          (fun x u τ ↦ secondOrderDensityMode (A τ) η20 η22 k x u + B τ * η u *
            Real.cos (k * x)) (fun x τ ↦ A τ * Real.cos (k * x)) (fun x τ ↦ secondOrderSignalMode
            (A τ) c20 c22 k x + B τ * Real.cos (k * x)) x u τ * W u * Real.cos (k * x)) +
      (∫ x in (0 : ℝ)..L,
        thirdOrderSignalRHS (fun x' τ' ↦ A τ' * Real.cos (k * x')) x τ * Real.cos (k * x)) = 0) ↔
      deriv A τ = stuartLandauRHS (ampInt0 η W) (ampInt1 d η W) mu k (A τ) := by
  intro k mu
  rw [thirdOrder_solvability_second_hom_eq (c20 := c20) (c22 := c22) hL.ne' hn d nStar η η20
    η22 W A B hη_diff hη20_diff hη22_diff hI0 hI1 hI2 hI3 hI4 hI5 hA_τ]
  have hL2 : L / 2 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hL2, stuartLandauRHS_def]
  constructor
  · intro h; field_simp [hI0_ne]; linarith
  · intro h
    have hmul := congr_arg ((ampInt0 η W + 1) * ·) h
    have hsimp : (ampInt0 η W + 1) *
        (-(ampInt1 d η W / (ampInt0 η W + 1)) * k ^ 2 * A τ -
          mu / (ampInt0 η W + 1) * A τ ^ 3) =
        -(ampInt1 d η W * k ^ 2 * A τ + mu * A τ ^ 3) := by
      field_simp [hI0_ne]; ring
    linarith

/-! ### Part 2: Leading-Order Cubic Coefficient, Positivity, and $\mathcal{O}(\varepsilon)$ Limit -/

/-- Leading-order cubic Stuart–Landau coefficient $\mu_{\mathrm{lead}}$ evaluated at
`c20Lead`, `c22Lead`, and `ampInt2Lead`..`ampInt5Lead`. -/
def pitchforkCubicCoeffLead (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp gppp : ℝ) :
    ℝ :=
  let c20 := c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp
  let c22 := c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp
  let I2 := ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar
  let I3 := ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp
  let I4 := ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20
  let I5 := ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22
  pitchforkCubicCoeff gp gpp gppp c20 c22 I2 I3 I4 I5

@[grind =]
theorem pitchforkCubicCoeffLead_def
    (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp gppp : ℝ) :
    pitchforkCubicCoeffLead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp gppp =
      pitchforkCubicCoeff gp gpp gppp
        (c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp)
        (c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp)
        (ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar)
        (ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp)
        (ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp
          (c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp))
        (ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp
          (c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp)) := by rfl

/-- Leading-order simplified Stuart–Landau amplitude ODE right-hand side. -/
def stuartLandauLeadRHS
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' mu A : ℝ) : ℝ :=
  (-alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * dStar' * k ^ 2 /
    (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
      alpha0 * rhoStar * gp *
        (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)))) * A -
    (mu / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * A ^ 3

@[grind =]
theorem stuartLandauLeadRHS_def
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' mu A : ℝ) :
    stuartLandauLeadRHS D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' mu A =
      (-alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * dStar' * k ^ 2 /
        (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
          alpha0 * rhoStar * gp *
            (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)))) * A -
        (mu / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * A ^ 3 := by rfl

/-- Exact algebraic equivalence between `stuartLandauRHS` at `(ampInt0Lead, ampInt1Lead)` and
the simplified leading-order Stuart–Landau ODE Eq. (4.45). -/
theorem stuartLandauRHS_lead_eq
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' mu A : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    stuartLandauRHS
      (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp)
      (ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar') mu k A =
      stuartLandauLeadRHS D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' mu A := by
  rw [stuartLandauRHS_def,
    neg_ampInt1Lead_div_add_one_mul_sq hD0 hD0' hk hlam halpha0 hrho huStar hgp,
    stuartLandauLeadRHS_def]

/-- Family-level positivity of $I_0(\varepsilon)$ and $I_0(\varepsilon) + 1$ for all
sufficiently small $\varepsilon > 0$ under motility repression $\mathcal{D}_{0*}' \le 0$. -/
theorem eventually_ampInt0_family_pos {D0Jet : ℕ → ℝ} {q W : ℝ → ℝ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hD0' : D0Jet 1 ≤ 0)
    (hk : k ≠ 0) (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (hgp : 0 < gp)
    (hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hW_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (W ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ampInt0 (wkbjEta lam uStar ε (q ε)) (W ε) ∧
      0 < ampInt0 (wkbjEta lam uStar ε (q ε)) (W ε) + 1 := by
  have h0_pos := ampInt0Lead_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hbigO := ampInt0_family_isBigO hlam huStar hD0 hk hq_m hW_m hq0_cd hq1_cd hW0_cd hW1_cd
    hq0_meas hq1_meas hW0_meas hW1_meas hq0_poly hq1_poly hW0_poly hW1_poly hq_rem hW_rem
    hq0_0 hq0_1 hq0_2 hq1_0 hW0_0 hW0_1
  have htend : Tendsto (fun ε ↦ ampInt0 (wkbjEta lam uStar ε (q ε)) (W ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (ampInt0Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp)) := by
    simpa only [sub_add_cancel, zero_add] using
      (hbigO.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const
        (ampInt0Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp)
  filter_upwards [htend.eventually (Ioi_mem_nhds h0_pos)] with ε hε_pos
  exact ⟨hε_pos, by linarith⟩

/-- Positivity of $I_0(\varepsilon)$ and $I_0(\varepsilon) + 1$ for all sufficiently small
$\varepsilon > 0$ under motility repression $\mathcal{D}_{0*}' \le 0$. -/
theorem eventually_ampInt0_pos {D0Jet : ℕ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hD0' : D0Jet 1 ≤ 0)
    (hk : k ≠ 0) (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (hgp : 0 < gp)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ampInt0 (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) ∧
      0 < ampInt0 (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u))
        (fun u ↦ W0 u + ε * W1 u) + 1 :=
  eventually_ampInt0_family_pos (q := fun ε u ↦ q0 u + ε * q1 u) (W := fun ε u ↦ W0 u + ε * W1 u)
    hlam huStar hD0 hD0' hk halpha0 hrho hgp
    (Eventually.of_forall fun ε ↦ hq0_meas.add (hq1_meas.const_mul ε))
    (Eventually.of_forall fun ε ↦ hW0_meas.add (hW1_meas.const_mul ε))
    hq0_cd hq1_cd hW0_cd hW1_cd hq0_meas hq1_meas hW0_meas hW1_meas
    hq0_poly hq1_poly hW0_poly hW1_poly (rem_sub_self _ uStar 2) (rem_sub_self _ uStar 2)
    hq0_0 hq0_1 hq0_2 hq1_0 hW0_0 hW0_1

private lemma isBigO_id_inv_of_sub {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] id) :
    (fun ε ↦ (f ε)⁻¹ - a⁻¹) =O[𝓝[>] (0 : ℝ)] id := by
  have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    simpa only [sub_add_cancel, zero_add] using
      (hf.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const a
  have hhalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |a| / 2 ≤ |f ε| :=
    htend.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr ha)))
  have hfinv : (fun ε ↦ (f ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    IsBigO.of_bound (2 / |a|) (by
      filter_upwards [hhalf] with ε hε
      have hpos := half_pos (abs_pos.mpr ha)
      rw [norm_one, mul_one, Real.norm_eq_abs, abs_inv]
      exact ((inv_le_inv₀ (lt_of_lt_of_le hpos hε) hpos).mpr hε).trans_eq
        (by field_simp [(abs_pos.mpr ha).ne']))
  refine ((hfinv.mul hf).const_mul_left (-a⁻¹)).congr' ?_
    (Eventually.of_forall fun ε ↦ by ring)
  filter_upwards [hhalf] with ε hε
  have hf_ne : f ε ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr ha)) hε)
  field_simp [hf_ne, ha]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ convergence of the cubic Stuart–Landau coefficient $\mu$
to `pitchforkCubicCoeffLead`. -/
theorem pitchforkCubicCoeff_isBigO {D0Jet : ℕ → ℝ}
    {Dc beta k lam alpha0 uStar rhoStar gp gpp gppp : ℝ}
    {c20 c22 I2 I3 I4 I5 : ℝ → ℝ}
    (hc20 : (fun ε ↦ c20 ε - c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp) =O[𝓝[>] (0 : ℝ)] id)
    (hc22 : (fun ε ↦ c22 ε - c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp)
      =O[𝓝[>] (0 : ℝ)] id)
    (hI2 : (fun ε ↦ I2 ε - ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar)
      =O[𝓝[>] (0 : ℝ)] id)
    (hI3 : (fun ε ↦ I3 ε - ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp) =O[𝓝[>] (0 : ℝ)] id)
    (hI4 : (fun ε ↦ I4 ε - ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp
      (c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp)) =O[𝓝[>] (0 : ℝ)] id)
    (hI5 : (fun ε ↦ I5 ε - ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp
      (c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp)) =O[𝓝[>] (0 : ℝ)] id) :
    (fun ε ↦ pitchforkCubicCoeff gp gpp gppp (c20 ε) (c22 ε) (I2 ε) (I3 ε) (I4 ε) (I5 ε) -
      pitchforkCubicCoeffLead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp gppp)
      =O[𝓝[>] (0 : ℝ)] id := by
  have hc : (fun ε ↦ (c20 ε + c22 ε / 2) -
      (c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp +
        c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp / 2)) =O[𝓝[>] (0 : ℝ)] id :=
    (hc20.add (hc22.const_mul_left (1 / 2 : ℝ))).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
  have hg23 : (fun ε ↦ (gpp * I2 ε + gp * I3 ε) -
      (gpp * ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar +
        gp * ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp)) =O[𝓝[>] (0 : ℝ)] id :=
    ((hI2.const_mul_left gpp).add (hI3.const_mul_left gp)).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
  have ht1 := isBigO_id_mul_of_sub hc hg23
  have ht2 := ((hI2.const_mul_left gppp).add (hI3.const_mul_left (3 * gpp))).const_mul_left
    (1 / 8 : ℝ)
  have ht3 := (hI4.add (hI5.const_mul_left (1 / 2 : ℝ))).const_mul_left gp
  refine ((ht1.add ht2).add ht3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [pitchforkCubicCoeff_def, pitchforkCubicCoeffLead_def, pitchforkCubicCoeff_def]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ convergence of both coefficients of the Stuart–Landau
amplitude ODE (Eq. (4.43a) $\to$ Eq. (4.45)), including general
$d(u^*) = d_* \neq 0$ (Section 4.3, line 617). -/
theorem stuartLandau_coeffs_isBigO {D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' : ℝ}
    {I0 I1 mu : ℝ → ℝ} {muLead : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp)
    (hI0 : (fun ε ↦ I0 ε - ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp)
      =O[𝓝[>] (0 : ℝ)] id)
    (hI1 : (fun ε ↦ I1 ε - ampInt1LeadGen D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar')
      =O[𝓝[>] (0 : ℝ)] id)
    (hmu : (fun ε ↦ mu ε - muLead) =O[𝓝[>] (0 : ℝ)] id) :
    (fun ε ↦ -(I1 ε / (I0 ε + 1)) * k ^ 2 -
        (-(ampInt1LeadGen D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' /
          (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * k ^ 2))
      =O[𝓝[>] (0 : ℝ)] id ∧
    (fun ε ↦ -(mu ε / (I0 ε + 1)) -
        (-(muLead / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1))))
      =O[𝓝[>] (0 : ℝ)] id := by
  have hden_pos := ampInt0Lead_add_one_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hI0_add : (fun ε ↦ (I0 ε + 1) -
      (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) =O[𝓝[>] (0 : ℝ)] id :=
    hI0.congr' (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
  have hinv := isBigO_id_inv_of_sub hden_pos.ne' hI0_add
  refine ⟨?_, ?_⟩
  · refine ((isBigO_id_mul_of_sub hI1 hinv).const_mul_left (-k ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  · refine ((isBigO_id_mul_of_sub hmu hinv).const_mul_left (-1 : ℝ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-! ### Part 3: Pitchfork Bifurcation Normal Form and Stability Dichotomy -/

/-- Unfolded scalar Stuart–Landau vector field $F(\theta, \tilde{A})$ parameterized by
$\theta = \mathcal{D}_{0*}' - \mathcal{D}_*'$, where $\theta < 0$
($\mathcal{D}_*' > \mathcal{D}_{0*}'$) is linearly stable and $\theta > 0$
($\mathcal{D}_*' < \mathcal{D}_{0*}'$) is linearly unstable. -/
def pitchforkUnfoldingVF
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ) (p : ℝ × ℝ) : ℝ :=
  let den := D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
    alpha0 * rhoStar * gp *
      (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star))
  let I0L := ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp
  (alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * k ^ 2 / den) * p.1 * p.2 -
    (mu / (I0L + 1)) * p.2 ^ 3

theorem pitchforkUnfoldingVF_def
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ) (p : ℝ × ℝ) :
    pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu p =
      (alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * k ^ 2 /
        (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
          alpha0 * rhoStar * gp *
            (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)))) *
        p.1 * p.2 -
      (mu / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * p.2 ^ 3 := by rfl

@[simp, grind =]
theorem pitchforkUnfoldingVF_apply
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp mu θ A : ℝ) :
    pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu (θ, A) =
      (alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * k ^ 2 /
        (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
          alpha0 * rhoStar * gp *
            (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)))) *
        θ * A -
      (mu / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * A ^ 3 := by rfl

/-- Matching between `stuartLandauLeadRHS` at $d_*' = -\theta$ (corresponding to
$\mathcal{D}_*' = \mathcal{D}_{0*}' - \theta$) and `pitchforkUnfoldingVF`. -/
theorem stuartLandauLeadRHS_eq_pitchforkUnfoldingVF
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp mu θ A : ℝ) :
    stuartLandauLeadRHS D0Star D0Star' k lam alpha0 rhoStar uStar gp (-θ) mu A =
      pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu (θ, A) := by
  rw [stuartLandauLeadRHS_def, pitchforkUnfoldingVF_apply]; ring

private lemma pitchforkUnfoldingVF_den_eq
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ} (hD0 : 0 < D0Star) (hk : k ≠ 0)
    (hlam : 0 < lam) :
    D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
      alpha0 * rhoStar * gp *
        (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) =
      (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1) *
        ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)) := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hDklam : D0Star * k ^ 2 + lam ≠ 0 := by positivity
  rw [ampInt0Lead_def]; field_simp [hD0.ne', hk2, hDklam]; ring

private lemma pitchforkUnfoldingVF_den_pos
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    0 < D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
      alpha0 * rhoStar * gp *
        (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) := by
  have h1 := ampInt0Lead_add_one_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  rw [pitchforkUnfoldingVF_den_eq hD0 hk hlam]; positivity

private lemma pitchforkUnfoldingVF_jets
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    let F := pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu
    let s := alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * k ^ 2 /
      (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 +
        alpha0 * rhoStar * gp *
          (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)))
    let c := mu / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)
    ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) F univ ∧
    Bifurcation.IsTrivialBranch F ∧
    (∀ θ A, F (θ, -A) = -F (θ, A)) ∧
    0 < s ∧
    (∀ θ, deriv (fun A ↦ F (θ, A)) = fun A ↦ s * θ - 3 * c * A ^ 2) ∧
    deriv (fun A ↦ F (0, A)) 0 = 0 ∧
    deriv (fun θ ↦ deriv (fun A ↦ F (θ, A)) 0) 0 = s ∧
    deriv (deriv (fun A ↦ F (0, A))) 0 = 0 ∧
    iteratedDeriv 3 (fun A ↦ F (0, A)) 0 = -6 * c ∧
    -iteratedDeriv 3 (fun A ↦ F (0, A)) 0 / (3 * deriv (fun θ ↦ deriv (fun A ↦ F (θ, A)) 0) 0) =
      2 * mu * D0Star * (D0Star * k ^ 2 + lam) / (alpha0 * rhoStar * gp * uStar) := by
  intro F s c
  have hden := pitchforkUnfoldingVF_den_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hI0 := ampInt0Lead_add_one_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hs_pos : 0 < s := div_pos (by positivity) hden
  have hF_eq : ∀ p : ℝ × ℝ, F p = s * p.1 * p.2 - c * p.2 ^ 3 := fun p ↦ by
    dsimp only [F, s, c]; rw [pitchforkUnfoldingVF_def]
  have hd1 : ∀ θ, deriv (fun A ↦ F (θ, A)) = fun A ↦ s * θ - 3 * c * A ^ 2 := fun θ ↦ by
    ext A
    have hd : HasDerivAt (fun y : ℝ ↦ s * θ * y - c * y ^ 3)
        (s * θ * 1 - c * (3 * A ^ (3 - 1))) A :=
      ((hasDerivAt_id A).const_mul (s * θ)).sub ((hasDerivAt_pow 3 A).const_mul c)
    rw [show (fun y : ℝ ↦ F (θ, y)) = fun y ↦ s * θ * y - c * y ^ 3 from
      funext fun y ↦ hF_eq (θ, y), hd.deriv]; ring
  have hd2 : deriv (deriv (fun A ↦ F (0, A))) = fun A ↦ -6 * c * A := by
    rw [hd1 0]; ext A
    have hd := ((hasDerivAt_const A (s * 0)).sub ((hasDerivAt_pow 2 A).const_mul (3 * c))).deriv
    rw [show (fun y : ℝ ↦ s * 0 - 3 * c * y ^ 2) =
      (fun _ ↦ s * 0) - fun y ↦ 3 * c * y ^ 2 from rfl, hd]; ring
  have hd3 : iteratedDeriv 3 (fun A ↦ F (0, A)) 0 = -6 * c := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2,
      show (fun y : ℝ ↦ -6 * c * y) = fun y ↦ -6 * c * id y from rfl,
      ((hasDerivAt_id (0 : ℝ)).const_mul (-6 * c)).deriv]; ring
  have htr : deriv (fun θ ↦ deriv (fun A ↦ F (θ, A)) 0) 0 = s := by
    rw [show (fun θ ↦ deriv (fun A ↦ F (θ, A)) 0) = fun θ ↦ s * θ from
      funext fun θ ↦ by rw [hd1 θ]; ring]; simp
  have hratio : -iteratedDeriv 3 (fun A ↦ F (0, A)) 0 /
      (3 * deriv (fun θ ↦ deriv (fun A ↦ F (θ, A)) 0) 0) =
      2 * mu * D0Star * (D0Star * k ^ 2 + lam) / (alpha0 * rhoStar * gp * uStar) := by
    rw [hd3, htr]; dsimp only [s, c]; rw [pitchforkUnfoldingVF_den_eq hD0 hk hlam]
    have hDklam : D0Star * k ^ 2 + lam ≠ 0 := by positivity
    field_simp [hI0.ne', hD0.ne', hk2.ne', hDklam, halpha0.ne', hrho.ne', hgp.ne', huStar.ne']; ring
  refine ⟨by rw [funext hF_eq]; fun_prop, fun θ ↦ by simp [hF_eq],
    fun θ A ↦ by simp only [hF_eq]; ring, hs_pos, hd1, by rw [hd1 0]; ring, htr,
    by rw [hd2]; ring, hd3, hratio⟩

/-- Trivial steady-state branch $A = 0$ and bifurcation point at $\theta = 0$
($\mathcal{D}_*' = \mathcal{D}_{0*}'$) for `pitchforkUnfoldingVF` via
`Bifurcation.isBifurcationPoint_of_dividedSlope`. -/
theorem isBifurcationPoint_pitchforkUnfoldingVF
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ} (mu : ℝ)
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    let F := pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu
    Bifurcation.IsTrivialBranch F ∧ Bifurcation.IsBifurcationPoint F 0 := by
  intro F
  obtain ⟨hf, htriv, _, hs_pos, _, hdu0, htrans, _, _, _⟩ :=
    pitchforkUnfoldingVF_jets (mu := mu) hD0 hD0' hk hlam halpha0 hrho huStar hgp
  refine ⟨htriv, Bifurcation.isBifurcationPoint_of_dividedSlope isOpen_univ (mem_univ _)
    (k := ⊤) (by decide) hf (fun θ _ ↦ htriv θ) hdu0 ?_⟩
  rw [htrans]; exact hs_pos.ne'

/-- Supercritical pitchfork bifurcation ($\mu > 0$) via
`Bifurcation.exists_pitchfork_supercritical` and `Bifurcation.pitchfork_roots_neg_eq_of_odd`:
for $\theta \le 0$ ($\mathcal{D}_*' \ge \mathcal{D}_{0*}'$) only the trivial solution $A = 0$ exists
locally, while for $\theta > 0$ ($\mathcal{D}_*' < \mathcal{D}_{0*}'$) symmetric nontrivial steady
branches $A_1 = -A_2 < 0 < A_2$ bifurcate along an even smooth parameter curve $\theta(A)$. -/
theorem exists_supercritical_pitchfork_amplitude
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp)
    (hmu : 0 < mu) :
    let F := pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Ioo (-ε) ε) ∧
      θCurve 0 = 0 ∧ deriv θCurve 0 = 0 ∧ 0 < deriv (deriv θCurve) 0 ∧
      (∀ A ∈ Ioo (-ε) ε, A ≠ 0 → 0 < θCurve A) ∧
      (∀ θ ∈ Ioc (-η) 0, {A ∈ Ioo (-ε) ε | F (θ, A) = 0} = {0}) ∧
      (∃ η₀ ∈ Ioo 0 η, ∀ θ ∈ Ioo 0 η₀, ∃ A₀ ∈ Ioo 0 ε,
        {A ∈ Ioo (-ε) ε | F (θ, A) = 0} = {0, -A₀, A₀}) := by
  intro F
  obtain ⟨hf, htriv, hodd, hs_pos, _, hdu0, htrans, huu0, _, hratio⟩ :=
    pitchforkUnfoldingVF_jets (mu := mu) hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hpitch : 0 < -iteratedDeriv 3 (fun A ↦ F (0, A)) 0 /
      (3 * deriv (fun θ ↦ deriv (fun A ↦ F (θ, A)) 0) 0) := by
    rw [hratio]; positivity
  obtain ⟨ε, hε, η, hη, _, θCurve, hθC, hθC0, hd1, _, hd2_pos, hgt, htriv_set,
    ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_supercritical isOpen_univ (mem_univ _) (k := ⊤) (by decide)
      hf (fun θ _ ↦ htriv θ) hdu0 (by rw [htrans]; exact hs_pos.ne') huu0 hpitch
  simp only [zero_sub, zero_add] at hθC htriv_set htwo
  refine ⟨ε, hε, η, hη, θCurve, hθC, hθC0, hd1, hd2_pos, hgt, htriv_set, ⟨η₀, hη₀, ?_⟩⟩
  intro θ hθ
  obtain ⟨A₁, hA₁, A₂, hA₂, hroots⟩ := htwo θ hθ
  have hneg := Bifurcation.pitchfork_roots_neg_eq_of_odd (fun A _ ↦ hodd θ A) hroots
  subst hneg
  exact ⟨A₂, hA₂, hroots⟩

/-- Subcritical pitchfork bifurcation ($\mu < 0$) via
`Bifurcation.exists_pitchfork_subcritical` and `Bifurcation.pitchfork_roots_neg_eq_of_odd`:
for $\theta \ge 0$ ($\mathcal{D}_*' \le \mathcal{D}_{0*}'$) only the trivial solution $A = 0$ exists
locally, while for $\theta < 0$ ($\mathcal{D}_*' > \mathcal{D}_{0*}'$) symmetric nontrivial steady
branches $A_1 = -A_2 < 0 < A_2$ bifurcate along a downward-curving smooth curve $\theta(A)$. -/
theorem exists_subcritical_pitchfork_amplitude
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp)
    (hmu : mu < 0) :
    let F := pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Ioo (-ε) ε) ∧
      θCurve 0 = 0 ∧ deriv θCurve 0 = 0 ∧ deriv (deriv θCurve) 0 < 0 ∧
      (∀ A ∈ Ioo (-ε) ε, A ≠ 0 → θCurve A < 0) ∧
      (∀ θ ∈ Ico 0 η, {A ∈ Ioo (-ε) ε | F (θ, A) = 0} = {0}) ∧
      (∃ η₀ ∈ Ioo 0 η, ∀ θ ∈ Ioo (-η₀) 0, ∃ A₀ ∈ Ioo 0 ε,
        {A ∈ Ioo (-ε) ε | F (θ, A) = 0} = {0, -A₀, A₀}) := by
  intro F
  obtain ⟨hf, htriv, hodd, hs_pos, _, hdu0, htrans, huu0, _, hratio⟩ :=
    pitchforkUnfoldingVF_jets (mu := mu) hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hpitch : -iteratedDeriv 3 (fun A ↦ F (0, A)) 0 /
      (3 * deriv (fun θ ↦ deriv (fun A ↦ F (θ, A)) 0) 0) < 0 := by
    rw [hratio]
    have hden_pos : 0 < D0Star * (D0Star * k ^ 2 + lam) := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  obtain ⟨ε, hε, η, hη, _, θCurve, hθC, hθC0, hd1, _, hd2_neg, hlt, htriv_set,
    ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_subcritical isOpen_univ (mem_univ _) (k := ⊤) (by decide)
      hf (fun θ _ ↦ htriv θ) hdu0 (by rw [htrans]; exact hs_pos.ne') huu0 hpitch
  simp only [zero_sub, zero_add] at hθC htriv_set htwo
  refine ⟨ε, hε, η, hη, θCurve, hθC, hθC0, hd1, hd2_neg, hlt, htriv_set, ⟨η₀, hη₀, ?_⟩⟩
  intro θ hθ
  obtain ⟨A₁, hA₁, A₂, hA₂, hroots⟩ := htwo θ hθ
  have hneg := Bifurcation.pitchfork_roots_neg_eq_of_odd (fun A _ ↦ hodd θ A) hroots
  subst hneg
  exact ⟨A₂, hA₂, hroots⟩

/-- Global zero-set characterization of `pitchforkUnfoldingVF`: $F(\theta, \tilde{A}) = 0$ if and
only if $\tilde{A} = 0$ or
$\mu \tilde{A}^2 = \alpha_0 \rho^* u^* g_*' \theta /
(\mathcal{D}_{0*} (\mathcal{D}_{0*} k^2 + \lambda))$. -/
theorem pitchforkUnfoldingVF_eq_zero_iff
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp mu θ A : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu (θ, A) = 0 ↔
      A = 0 ∨ mu * A ^ 2 =
        alpha0 * rhoStar * uStar * gp * θ / (D0Star * (D0Star * k ^ 2 + lam)) := by
  have hI0 := ampInt0Lead_add_one_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hDklam : 0 < D0Star * k ^ 2 + lam := by positivity
  rw [pitchforkUnfoldingVF_apply, pitchforkUnfoldingVF_den_eq hD0 hk hlam]
  have hfac : (alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * k ^ 2 /
      ((ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1) *
        ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)))) * θ * A -
      (mu / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * A ^ 3 =
      A * ((alpha0 * rhoStar * uStar * gp * θ / (D0Star * (D0Star * k ^ 2 + lam)) -
        mu * A ^ 2) / (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) := by
    field_simp [hI0.ne', hD0.ne', hk2.ne', hDklam.ne']
  rw [hfac, mul_eq_zero, div_eq_zero_iff, or_iff_left hI0.ne', sub_eq_zero]
  exact or_congr_right eq_comm

/-- Linear stability dichotomy of the trivial and nontrivial steady branches of
`pitchforkUnfoldingVF` (Section 4.3, lines 630–635):
1. The trivial branch $\tilde{A} = 0$ is linearly stable ($\partial_{\tilde{A}} F < 0$) for
   $\mathcal{D}_*' > \mathcal{D}_{0*}'$ ($\theta < 0$) and linearly unstable
   ($\partial_{\tilde{A}} F > 0$) for $\mathcal{D}_*' < \mathcal{D}_{0*}'$ ($\theta > 0$);
2. Any nontrivial steady state $F(\theta, \tilde{A}) = 0$ with $\tilde{A} \neq 0$ satisfies
   $\partial_{\tilde{A}} F(\theta, \tilde{A}) = -2 \frac{\mu}{I_{0,\mathrm{lead}} + 1} \tilde{A}^2$,
   which is linearly stable ($< 0$) in the supercritical regime ($\mu > 0$) and linearly unstable
   ($> 0$) in the subcritical regime ($\mu < 0$). -/
theorem pitchfork_nontrivial_stability_dichotomy
    {D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    let F := pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu
    let I0L := ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp
    (∀ DStar' : ℝ, D0Star' < DStar' → deriv (fun A ↦ F (D0Star' - DStar', A)) 0 < 0) ∧
    (∀ DStar' : ℝ, DStar' < D0Star' → 0 < deriv (fun A ↦ F (D0Star' - DStar', A)) 0) ∧
    (∀ θ A : ℝ, F (θ, A) = 0 → A ≠ 0 →
      deriv (fun A' ↦ F (θ, A')) A = -2 * (mu / (I0L + 1)) * A ^ 2 ∧
      (0 < mu → deriv (fun A' ↦ F (θ, A')) A < 0) ∧
      (mu < 0 → 0 < deriv (fun A' ↦ F (θ, A')) A)) := by
  intro F I0L
  obtain ⟨_, _, _, hs_pos, hd1, _, _, _, _, _⟩ :=
    pitchforkUnfoldingVF_jets (mu := mu) hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hI0 := ampInt0Lead_add_one_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  refine ⟨fun DStar' hgt ↦ ?_, fun DStar' hlt ↦ ?_, fun θ A hzero hAne ↦ ?_⟩
  · rw [hd1 (D0Star' - DStar')]; nlinarith
  · rw [hd1 (D0Star' - DStar')]; nlinarith
  · have hzero' := hzero; dsimp only [F] at hzero'; rw [pitchforkUnfoldingVF_apply] at hzero'
    let lin := (alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * k ^ 2 /
        (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 + alpha0 * rhoStar * gp *
          (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)))) * θ
    have hlin : lin = (mu / (I0L + 1)) * A ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show A * (lin - (mu / (I0L + 1)) * A ^ 2) = 0 by
        dsimp only [lin]; linarith)).resolve_left hAne)
    have hjac : deriv (fun A' ↦ F (θ, A')) A = -2 * (mu / (I0L + 1)) * A ^ 2 := by
      rw [hd1 θ]; dsimp only [I0L, lin] at hlin ⊢; linear_combination hlin
    have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hAne
    refine ⟨hjac, fun hmu ↦ ?_, fun hmu ↦ ?_⟩
    · rw [hjac]; have : 0 < mu / (I0L + 1) := div_pos hmu hI0; nlinarith
    · rw [hjac]; have : mu / (I0L + 1) < 0 := div_neg_of_neg_of_pos hmu hI0; nlinarith

/-! ### Part 4: Nontrivial Density Profiles $\rho(x)$ and Order Parameter $b$ -/

/-- Leading-order bifurcating cell-density profile,
$\rho^*(x) = \rho^* + s \mathcal{D}_{0*}' \sqrt{\cdots} \cos(k x)$,
with branch sign $s \in \{-1, 1\}$. -/
def bifurcatingDensityLead
    (rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar' x : ℝ) : ℝ :=
  rhoStar + s * D0Star' *
    Real.sqrt (-alpha0 * uStar * (rhoStar * gp) ^ 3 * (DStar' - D0Star') /
      (mu * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3)) * Real.cos (k * x)

theorem bifurcatingDensityLead_def
    (rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar' x : ℝ) :
    bifurcatingDensityLead rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar' x =
      rhoStar + s * D0Star' *
        Real.sqrt (-alpha0 * uStar * (rhoStar * gp) ^ 3 * (DStar' - D0Star') /
          (mu * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3)) * Real.cos (k * x) := by rfl

@[simp, grind =]
theorem bifurcatingDensityLead_apply
    (rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar' x : ℝ) :
    bifurcatingDensityLead rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar' x =
      rhoStar + s * D0Star' *
        Real.sqrt (-alpha0 * uStar * (rhoStar * gp) ^ 3 * (DStar' - D0Star') /
          (mu * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3)) * Real.cos (k * x) := by rfl

/-- Exact elimination of the physical mode amplitude $\tilde{A}$ and leading-order state-space
mass $\int_0^\infty \eta(u)\,\mathrm{d}u$ into `bifurcatingDensityLead`. -/
theorem bifurcatingDensityLead_eq_elimination
    {rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar' : ℝ}
    (hD0 : 0 < D0Star) (hlam : 0 < lam) (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar)
    (huStar : 0 < uStar) (hgp : 0 < gp)
    (hsign : mu * (DStar' - D0Star') ≤ 0) (hmu : mu ≠ 0) (x : ℝ) :
    let ATilde := s * Real.sqrt (-alpha0 * rhoStar * uStar * gp * (DStar' - D0Star') /
      (mu * D0Star * (D0Star * k ^ 2 + lam)))
    let etaMassLead := -(D0Star' / D0Star) * (rhoStar * gp / (D0Star * k ^ 2 + lam))
    rhoStar + ATilde * etaMassLead * Real.cos (k * x) =
      bifurcatingDensityLead rhoStar D0Star D0Star' k lam alpha0 uStar gp mu (-s) DStar' x := by
  intro ATilde etaMassLead
  have hDklam : 0 < D0Star * k ^ 2 + lam := by positivity
  have hmul : 0 ≤ -(DStar' - D0Star') / mu := by
    rcases lt_or_gt_of_ne hmu with hlt | hgt
    · exact div_nonneg_of_nonpos (by linarith [nonneg_of_mul_nonpos_right hsign hlt]) hlt.le
    · exact div_nonneg (by linarith [nonpos_of_mul_nonpos_right hsign hgt]) hgt.le
  have hrad_nn : 0 ≤ -alpha0 * rhoStar * uStar * gp * (DStar' - D0Star') /
      (mu * D0Star * (D0Star * k ^ 2 + lam)) := by
    rw [show -alpha0 * rhoStar * uStar * gp * (DStar' - D0Star') /
        (mu * D0Star * (D0Star * k ^ 2 + lam)) =
      (alpha0 * rhoStar * uStar * gp / (D0Star * (D0Star * k ^ 2 + lam))) *
        (-(DStar' - D0Star') / mu) by field_simp [hmu, hD0.ne', hDklam.ne']]
    exact mul_nonneg (by positivity) hmul
  have hfac_pos : 0 < rhoStar * gp / (D0Star * (D0Star * k ^ 2 + lam)) := by positivity
  have hsqrt_eq : Real.sqrt (-alpha0 * rhoStar * uStar * gp * (DStar' - D0Star') /
        (mu * D0Star * (D0Star * k ^ 2 + lam))) *
      (rhoStar * gp / (D0Star * (D0Star * k ^ 2 + lam))) =
      Real.sqrt (-alpha0 * uStar * (rhoStar * gp) ^ 3 * (DStar' - D0Star') /
        (mu * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3)) := by
    rw [← Real.sqrt_sq hfac_pos.le, ← Real.sqrt_mul hrad_nn]
    congr 1; field_simp [hmu, hD0.ne', hDklam.ne']
  rw [bifurcatingDensityLead_apply, ← hsqrt_eq]
  dsimp only [ATilde, etaMassLead]; field_simp [hD0.ne', hDklam.ne']

/-- Family-level $\mathcal{O}(\varepsilon)$ Laplace asymptotic approximation of the bifurcating
cell-density profile $\rho_\varepsilon(x)$ by `bifurcatingDensityLead` for an arbitrary
$\varepsilon$-dependent WKBJ family $q(\varepsilon, u)$. -/
theorem bifurcatingDensity_wkbj_family_isBigO {D0Jet : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    {rhoStar k lam alpha0 uStar gp mu s DStar' : ℝ}
    (hD0 : 0 < D0Jet 0) (hlam : 0 < lam) (huStar : 0 < uStar) (hk : k ≠ 0)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (hgp : 0 < gp)
    (hsign : mu * (DStar' - D0Jet 1) ≤ 0) (hmu : mu ≠ 0)
    (hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0) (x : ℝ) :
    let ATilde := s * Real.sqrt (-alpha0 * rhoStar * uStar * gp * (DStar' - D0Jet 1) /
      (mu * D0Jet 0 * (D0Jet 0 * k ^ 2 + lam)))
    (fun ε ↦ (∫ u in Ioi (0 : ℝ),
        steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) +
      ATilde * (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (q ε) u) * Real.cos (k * x) -
      bifurcatingDensityLead rhoStar (D0Jet 0) (D0Jet 1) k lam alpha0 uStar gp mu
        (-s) DStar' x) =O[𝓝[>] (0 : ℝ)] id := by
  intro ATilde
  have hden2 : 0 < D0Jet 0 * k ^ 2 + 2 * lam := by positivity
  have hmass := (integral_wkbjEta_golden_family_isBigO hlam huStar hD0.ne' hk hden2.ne' hq_m
    hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly hq_rem hq0_0 hq0_2 hq1_0).const_mul_left
    (ATilde * Real.cos (k * x))
  have helim := bifurcatingDensityLead_eq_elimination
    (k := k) (s := s) hD0 hlam halpha0 hrho huStar hgp hsign hmu x
  refine hmass.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_steadyDensity_exactNormFactor rhoStar hlam hε uStar]
  dsimp only [ATilde] at helim ⊢; linarith

/-- Rigorous $\mathcal{O}(\varepsilon)$ Laplace asymptotic approximation of the bifurcating
cell-density profile $\rho_\varepsilon(x)$ by `bifurcatingDensityLead`. -/
theorem bifurcatingDensity_wkbj_isBigO {D0Jet : ℕ → ℝ} {q0 q1 : ℝ → ℝ}
    {rhoStar k lam alpha0 uStar gp mu s DStar' : ℝ}
    (hD0 : 0 < D0Jet 0) (hlam : 0 < lam) (huStar : 0 < uStar) (hk : k ≠ 0)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (hgp : 0 < gp)
    (hsign : mu * (DStar' - D0Jet 1) ≤ 0) (hmu : mu ≠ 0)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_0 : q0 uStar = 0)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0) (x : ℝ) :
    let ATilde := s * Real.sqrt (-alpha0 * rhoStar * uStar * gp * (DStar' - D0Jet 1) /
      (mu * D0Jet 0 * (D0Jet 0 * k ^ 2 + lam)))
    (fun ε ↦ (∫ u in Ioi (0 : ℝ),
        steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) +
      ATilde * (∫ u in Ioi (0 : ℝ),
        wkbjEta lam uStar ε (fun u' ↦ q0 u' + ε * q1 u') u) * Real.cos (k * x) -
      bifurcatingDensityLead rhoStar (D0Jet 0) (D0Jet 1) k lam alpha0 uStar gp mu
        (-s) DStar' x) =O[𝓝[>] (0 : ℝ)] id :=
  bifurcatingDensity_wkbj_family_isBigO (q := fun ε u' ↦ q0 u' + ε * q1 u')
    hD0 hlam huStar hk halpha0 hrho hgp hsign hmu
    (Eventually.of_forall fun ε ↦ hq0_meas.add (hq1_meas.const_mul ε))
    hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly (rem_sub_self _ uStar 2)
    hq0_0 hq0_2 hq1_0 x

/-- Spatial order parameter $\Delta\rho := |\rho(L) - \rho(0)|$ (Section 5,
line 659). -/
def densityOrderParam (rho : ℝ → ℝ) (L : ℝ) : ℝ := |rho L - rho 0|
theorem densityOrderParam_def (rho : ℝ → ℝ) (L : ℝ) :
    densityOrderParam rho L = |rho L - rho 0| := by rfl
@[simp, grind =] theorem densityOrderParam_apply (rho : ℝ → ℝ) (L : ℝ) :
    densityOrderParam rho L = |rho L - rho 0| := by rfl

/-- Leading-order square-root scaling coefficient $b$ in
$\Delta\rho / \rho^* = b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$. -/
def orderParamCoeff (D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ) : ℝ :=
  -2 * D0Star' * Real.sqrt (alpha0 * rhoStar * uStar * gp ^ 3 /
    (|mu| * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3))
@[grind =] theorem orderParamCoeff_def
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ) :
    orderParamCoeff D0Star D0Star' k lam alpha0 rhoStar uStar gp mu = -2 * D0Star' *
      Real.sqrt (alpha0 * rhoStar * uStar * gp ^ 3 /
        (|mu| * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3)) := by rfl

/-- Strict positivity of `orderParamCoeff` when $\mathcal{D}_{0*}' < 0$, $\mu \neq 0$, and all
model parameters are positive. -/
theorem orderParamCoeff_pos {D0Star D0Star' k lam alpha0 rhoStar uStar gp mu : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' < 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp)
    (hmu : mu ≠ 0) :
    0 < orderParamCoeff D0Star D0Star' k lam alpha0 rhoStar uStar gp mu := by
  have hmu_abs : 0 < |mu| := abs_pos.mpr hmu
  have hDklam : 0 < D0Star * k ^ 2 + lam := by positivity
  rw [orderParamCoeff_def]
  have hsqrt : 0 < Real.sqrt (alpha0 * rhoStar * uStar * gp ^ 3 /
      (|mu| * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3)) := Real.sqrt_pos.mpr (by positivity)
  nlinarith

/-- Exact normalized order-parameter scaling law
$\Delta\rho / \rho^* = b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$ for
any odd Neumann mode $n = 2 m + 1$ (in particular $n = 1$, $k = \pi / L$), branch sign
$s \in \{-1, 1\}$, and $\mu (\mathcal{D}_*' - \mathcal{D}_{0*}') \le 0$. -/
theorem densityOrderParam_bifurcatingDensityLead_div
    {L rhoStar D0Star D0Star' lam alpha0 uStar gp mu s DStar' : ℝ} {m : ℕ}
    (hL : L ≠ 0) (hD0 : 0 < D0Star) (hD0' : D0Star' < 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp)
    (hsign : mu * (DStar' - D0Star') ≤ 0) (hmu : mu ≠ 0) (hs : |s| = 1) :
    let k := neumannWavenumber L (2 * m + 1)
    densityOrderParam
        (bifurcatingDensityLead rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar') L /
      rhoStar =
      orderParamCoeff D0Star D0Star' k lam alpha0 rhoStar uStar gp mu *
        Real.sqrt |DStar' - D0Star'| := by
  intro k
  have hkL : k * L = (2 * (m : ℝ) + 1) * Real.pi := by
    dsimp only [k]; rw [neumannWavenumber_def, div_mul_cancel₀ _ hL]; push_cast; ring
  have hcosL : Real.cos (k * L) = -1 := by
    rw [hkL, add_mul, one_mul, Real.cos_add_pi, show 2 * (m : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi)
      by ring, Real.cos_nat_mul_two_pi]
  have hquot : -(DStar' - D0Star') / mu = |DStar' - D0Star'| / |mu| := by
    rcases lt_or_gt_of_ne hmu with hlt | hgt
    · rw [abs_of_nonneg (nonneg_of_mul_nonpos_right hsign hlt), abs_of_neg hlt]; field_simp [hlt.ne]
    · rw [abs_of_nonpos (nonpos_of_mul_nonpos_right hsign hgt), abs_of_pos hgt]
  have hDklam : 0 < D0Star * k ^ 2 + lam := by positivity
  let C : ℝ :=
    alpha0 * rhoStar * uStar * gp ^ 3 / (|mu| * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3)
  have hrad_eq : -alpha0 * uStar * (rhoStar * gp) ^ 3 * (DStar' - D0Star') /
      (mu * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3) = (rhoStar ^ 2 * C) * |DStar' - D0Star'| := by
    have h1 : -alpha0 * uStar * (rhoStar * gp) ^ 3 * (DStar' - D0Star') /
        (mu * D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3) =
        (rhoStar ^ 2 * (alpha0 * rhoStar * uStar * gp ^ 3 /
          (D0Star ^ 3 * (D0Star * k ^ 2 + lam) ^ 3))) * (-(DStar' - D0Star') / mu) := by
      field_simp [hmu, hD0.ne', hDklam.ne']
    rw [h1, hquot]; dsimp only [C]; field_simp [(abs_pos.mpr hmu).ne']
  have hC_nn : 0 ≤ C := by have := abs_pos.mpr hmu; dsimp only [C]; positivity
  rw [densityOrderParam_apply, bifurcatingDensityLead_apply, bifurcatingDensityLead_apply,
    hcosL, show Real.cos (k * 0) = 1 by simp, hrad_eq, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (sq_nonneg rhoStar), Real.sqrt_sq hrho.le,
    show (rhoStar + s * D0Star' * (rhoStar * Real.sqrt C * Real.sqrt |DStar' - D0Star'|) * (-1)) -
        (rhoStar + s * D0Star' * (rhoStar * Real.sqrt C * Real.sqrt |DStar' - D0Star'|) * 1) =
      s * (-2 * D0Star' * Real.sqrt C * Real.sqrt |DStar' - D0Star'|) * rhoStar by ring,
    abs_mul, abs_mul, hs, one_mul, abs_of_pos hrho, ← orderParamCoeff_def, abs_of_nonneg
      (mul_nonneg (orderParamCoeff_pos (k := k) hD0 hD0' hlam halpha0 hrho huStar hgp hmu).le
        (Real.sqrt_nonneg _)), mul_div_cancel_right₀ _ hrho.ne']

/-- Family-level $\mathcal{O}(\varepsilon)$ Laplace asymptotic approximation of the normalized
order parameter $\Delta\rho_\varepsilon / \rho^*$ by $b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$
for any odd Neumann mode $n = 2 m + 1$ and arbitrary $\varepsilon$-dependent WKBJ family
$q(\varepsilon, u)$. -/
theorem densityOrderParam_wkbj_family_isBigO {D0Jet : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    {L rhoStar lam alpha0 uStar gp mu s DStar' : ℝ} {m : ℕ}
    (hL : L ≠ 0) (hD0 : 0 < D0Jet 0) (hD0' : D0Jet 1 < 0) (hlam : 0 < lam)
    (huStar : 0 < uStar) (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (hgp : 0 < gp)
    (hsign : mu * (DStar' - D0Jet 1) ≤ 0) (hmu : mu ≠ 0) (hs : |s| = 1)
    (hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet (neumannWavenumber L (2 * m + 1))
      lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet (neumannWavenumber L (2 * m + 1)) lam rhoStar gp 1 0) :
    let k := neumannWavenumber L (2 * m + 1)
    let ATilde := s * Real.sqrt (-alpha0 * rhoStar * uStar * gp * (DStar' - D0Jet 1) /
      (mu * D0Jet 0 * (D0Jet 0 * k ^ 2 + lam)))
    (fun ε ↦ densityOrderParam (fun x ↦
        (∫ u in Ioi (0 : ℝ), steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) +
        ATilde * (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (q ε) u) * Real.cos (k * x)) L / rhoStar -
      orderParamCoeff (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp mu *
        Real.sqrt |DStar' - D0Jet 1|) =O[𝓝[>] (0 : ℝ)] id := by
  intro k ATilde
  have hlead := densityOrderParam_bifurcatingDensityLead_div (m := m) (s := -s)
    hL hD0 hD0' hlam halpha0 hrho huStar hgp hsign hmu (by rwa [abs_neg])
  have hk_ne : k ≠ 0 := by
    rw [show k = (2 * (m : ℝ) + 1) * Real.pi / L by simp [k]]
    exact div_ne_zero (mul_ne_zero (by positivity) Real.pi_pos.ne') hL
  have hL_bigO := bifurcatingDensity_wkbj_family_isBigO (q := q) (q0 := q0) (q1 := q1) (s := s)
    hD0 hlam huStar hk_ne halpha0 hrho hgp hsign hmu hq_m hq0_cd hq1_cd hq0_meas hq1_meas
    hq0_poly hq1_poly hq_rem hq0_0 hq0_2 hq1_0 L
  have h0_bigO := bifurcatingDensity_wkbj_family_isBigO (q := q) (q0 := q0) (q1 := q1) (s := s)
    hD0 hlam huStar hk_ne halpha0 hrho hgp hsign hmu hq_m hq0_cd hq1_cd hq0_meas hq1_meas
    hq0_poly hq1_poly hq_rem hq0_0 hq0_2 hq1_0 0
  obtain ⟨C, hC⟩ := (hL_bigO.sub h0_bigO).bound
  refine IsBigO.of_bound (C / rhoStar) ?_
  filter_upwards [self_mem_nhdsWithin, hC] with ε (hε : 0 < ε) hCε
  rw [← hlead, densityOrderParam_apply, densityOrderParam_apply, ← sub_div, Real.norm_eq_abs,
    abs_div, abs_of_pos hrho, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrho]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCε
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_; convert hCε using 2; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Laplace asymptotic approximation of the normalized order
parameter $\Delta\rho_\varepsilon / \rho^*$ by $b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$
for any odd Neumann mode $n = 2 m + 1$. -/
theorem densityOrderParam_wkbj_isBigO {D0Jet : ℕ → ℝ} {q0 q1 : ℝ → ℝ}
    {L rhoStar lam alpha0 uStar gp mu s DStar' : ℝ} {m : ℕ}
    (hL : L ≠ 0) (hD0 : 0 < D0Jet 0) (hD0' : D0Jet 1 < 0) (hlam : 0 < lam)
    (huStar : 0 < uStar) (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (hgp : 0 < gp)
    (hsign : mu * (DStar' - D0Jet 1) ≤ 0) (hmu : mu ≠ 0) (hs : |s| = 1)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_0 : q0 uStar = 0)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet (neumannWavenumber L (2 * m + 1))
      lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet (neumannWavenumber L (2 * m + 1)) lam rhoStar gp 1 0) :
    let k := neumannWavenumber L (2 * m + 1)
    let ATilde := s * Real.sqrt (-alpha0 * rhoStar * uStar * gp * (DStar' - D0Jet 1) /
      (mu * D0Jet 0 * (D0Jet 0 * k ^ 2 + lam)))
    (fun ε ↦ densityOrderParam (fun x ↦
        (∫ u in Ioi (0 : ℝ), steadyDensity (exactNormFactor rhoStar lam uStar ε) lam uStar ε u) +
        ATilde * (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (fun u' ↦ q0 u' + ε * q1 u') u) *
          Real.cos (k * x)) L / rhoStar -
      orderParamCoeff (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp mu *
        Real.sqrt |DStar' - D0Jet 1|) =O[𝓝[>] (0 : ℝ)] id :=
  densityOrderParam_wkbj_family_isBigO (q := fun ε u' ↦ q0 u' + ε * q1 u')
    hL hD0 hD0' hlam huStar halpha0 hrho hgp hsign hmu hs
    (Eventually.of_forall fun ε ↦ hq0_meas.add (hq1_meas.const_mul ε))
    hq0_cd hq1_cd hq0_meas hq1_meas hq0_poly hq1_poly (rem_sub_self _ uStar 2)
    hq0_0 hq0_2 hq1_0

end Papers.arxiv_2510_20781
