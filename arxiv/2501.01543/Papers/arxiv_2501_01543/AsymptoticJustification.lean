module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Tro, Ian Grooms, Keith Julien,
   "Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers",
   arXiv:2501.01543 (v1), https://arxiv.org/abs/2501.01543v1, DOI:
   https://doi.org/10.1017/jfm.2024.1207. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2501_01543.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01543.Case3And4

/-!
# Unstable Wavenumber Bounds and Incompressible Navier–Stokes Asymptotic Justification

Formalizes Section 4 (Discussion and Conclusions: unstable wavenumber range comparison between
Ekman pumping and stress-free boundaries, Eqs. (4.1)–(4.2)) and the Appendix
(asymptotic justification for Cases (iii) and (iv) directly from the incompressible Navier–Stokes
equations, Eqs. (A1)–(A11)) of Tro, Grooms, and Julien (`arXiv:2501.01543v1`).

## Main declarations

* `Papers.arxiv_2501_01543.stressFree_unstable_wavenumber_bounds`: unstable horizontal wavenumber
  range `π ^ 2 / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)` above the `n = 1` stress-free marginal
  curve (Section 4, Eq. (4.2)).
* `Papers.arxiv_2501_01543.pumping_unstable_wavenumber_bounds`: unstable horizontal wavenumber
  range `24 * √2 * ε ^ (3 / 2) / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)` for Ekman pumping when
  `Ra_tilde > 2 * √2 / ε ^ (1 / 2)` (Section 4, Eq. (4.1)).
* `Papers.arxiv_2501_01543.pumping_lower_wavenumber_lt_stressFree`: strict widening of the
  low-wavenumber instability threshold `24 * √2 * ε ^ (3 / 2) / Ra_tilde < π ^ 2 / Ra_tilde` in
  the rapidly rotating regime `24 * √2 * ε ^ (3 / 2) < π ^ 2` (Section 4, lines 482–490).
* `Papers.arxiv_2501_01543.horizontalWavenumber`,
  `Papers.arxiv_2501_01543.anisotropicLaplacian`,
  `Papers.arxiv_2501_01543.IsINSENormalMode`,
  `Papers.arxiv_2501_01543.IsRescaledINSENormalMode`,
  `Papers.arxiv_2501_01543.isINSENormalMode_iff_rescaled`: linearized `s = 0` complex
  incompressible Navier–Stokes normal-mode equations (2.2), (2.6) and exact rescaling equivalence
  to Eqs. (A2)–(A4) under Eq. (A1) for Cases (iii) and (iv), without pre-truncating horizontal
  thermal diffusion prior to rescaling.
* `Papers.arxiv_2501_01543.IsAppendixTwoScaleExpansion`,
  `Papers.arxiv_2501_01543.IsAppendixAsymptoticHierarchy`,
  `Papers.arxiv_2501_01543.isAppendixAsymptoticHierarchy_of_rescaled`,
  `Papers.arxiv_2501_01543.isAppendixAsymptoticHierarchy_of_iNSE`,
  `Papers.arxiv_2501_01543.appendix_leading_order_streamfunction`,
  `Papers.arxiv_2501_01543.appendix_first_order_solvability`,
  `Papers.arxiv_2501_01543.appendix_recovers_case3_ode`,
  `Papers.arxiv_2501_01543.appendix_recovers_case4_ode`,
  `Papers.arxiv_2501_01543.appendix_recovers_case3_real_interior_ode`,
  `Papers.arxiv_2501_01543.appendix_recovers_case4_real_interior_ode`,
  `Papers.arxiv_2501_01543.appendix_vertical_velocity_const_on_Icc`: rigorous derivation of the
  two-scale asymptotic hierarchy (Eqs. (A6)–(A11)) by substituting Eq. (A5) into the rescaled iNSE
  normal-mode equations (A2)–(A4) as `ε → 0⁺`, recovering the CQG Case (iii) and Case (iv)
  interior ODE systems (Eqs. (3.12a–c), (3.16a–c)) with geostrophic streamfunction
  `ψ_check₀ = p₀` and constant interior vertical velocity. Unconditional non-vacuity witnesses for
  both regimes are proved in `Papers.arxiv_2501_01543.AppendixWitnesses`.

## Source correspondence

* `main1223.tex`, Section 4 (lines 474–491): Eqs. (4.1)–(4.2).
* `main1223.tex`, Appendix (lines 497–579): Eqs. (A1)–(A11).

## Formalization Notes

* In `main1223.tex`, the normal-mode ansatz Eq. (2.6) (`exp(s*t + i * k_⊥ · x_⊥)`) gives
  horizontal Fourier derivatives `∂_x ↦ i * kx`, `∂_y ↦ i * ky`, whereas Eqs. (A2a,b), (A4),
  (A6), (A8), and line 545 of the Appendix omit the imaginary unit `i`. We formalize the
  complex-valued normal-mode system (`ℝ → ℂ`) with the exact factors `Complex.I * kx` and
  `Complex.I * ky`, matching Eq. (2.2) and `∂_x ψ = v`, `∂_y ψ = -u`.
* In `main1223.tex` Eq. (A3b), the Case (iv) horizontal thermal diffusion term
  `-(k_⊥ ^ 2 / ε ^ 2) * θ_check` is already omitted when writing the rescaled thermal equation.
  Here `IsINSENormalMode` retains full anisotropic thermal diffusion `Δ_⊥Z θ`,
  `IsRescaledINSENormalMode` keeps `-(k_⊥ ^ 2 / ε ^ 2) * θ_check` after rescaling, and
  `isAppendixAsymptoticHierarchy_of_rescaled` proves that it vanishes in the Case (iv) limit
  `k_⊥ / ε → 0`.
* In `main1223.tex` Eqs. (A5a–c), (A6), and (A8), the authors keep `(kx, ky)` unnormalized while
  writing `check_u = check_u₀ + k_⊥ ε^(3/2) check_u₁ + ...` and
  `check_p = p₀ + k_⊥ ε^(3/2) p₁ + ...`; since `check_u₀, check_v₀ = O(k_⊥)` relative to
  `p₀ = O(1)` and `k_⊥ → 0`, we normalize the horizontal velocities by `k_⊥`
  (`u_hat = check_u / k_⊥`, `v_hat = check_v / k_⊥`) along the unit wavevector
  `(kx_hat, ky_hat) = (kx, ky) / k_⊥` and expand `p_check = p₀ + ε^(3/2) p₁ + o(ε^(3/2))`,
  yielding the exact `O(1)` and `O(ε^(3/2))` balance `-v₁_hat + i * kx_hat * p₁ = 0`.
-/

public section

namespace Papers.arxiv_2501_01543

open Set Filter

/-! ### Unstable Wavenumber Range Comparison (Section 4, Eqs. (4.1)–(4.2)) -/

private lemma le_rpow_half_of_sq_le {k_perp Ra_tilde : ℝ} (h : k_perp ^ 4 ≤ Ra_tilde) :
    k_perp ^ 2 ≤ Ra_tilde ^ ((1 : ℝ) / 2) := by
  have hsq_le : (k_perp ^ 2) ^ (2 : ℝ) ≤ Ra_tilde := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    linarith [show (k_perp ^ 2) ^ 2 = k_perp ^ 4 by ring]
  calc k_perp ^ 2 = ((k_perp ^ 2) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (sq_nonneg k_perp)]; norm_num
    _ ≤ Ra_tilde ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)

/-- Above the `n = 1` stress-free marginal stability curve
`Ra_tilde ≥ stressFreeRa k_⊥ 1 = (k_⊥ ^ 6 + π ^ 2) / k_⊥ ^ 2` (Eq. (2.8)), the unstable
horizontal wavenumber squared satisfies `π ^ 2 / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)`
(Section 4, Eq. (4.2), lines 486–489). -/
theorem stressFree_unstable_wavenumber_bounds {k_perp Ra_tilde : ℝ}
    (hk : 0 < k_perp) (hRa : 0 < Ra_tilde)
    (h_above : stressFreeRa k_perp 1 ≤ Ra_tilde) :
    Real.pi ^ 2 / Ra_tilde ≤ k_perp ^ 2 ∧ k_perp ^ 2 ≤ Ra_tilde ^ ((1 : ℝ) / 2) := by
  rw [stressFreeRa_apply] at h_above
  have hk2_pos : 0 < k_perp ^ 2 := sq_pos_of_ne_zero hk.ne'
  have h_clear : k_perp ^ 6 + Real.pi ^ 2 ≤ Ra_tilde * k_perp ^ 2 := by
    have h1 := (div_le_iff₀ hk2_pos).mp h_above; norm_num at h1; linarith
  refine ⟨by rw [div_le_iff₀ hRa]; linarith [show (0 : ℝ) ≤ k_perp ^ 6 by positivity],
    le_rpow_half_of_sq_le (le_of_mul_le_mul_right
      (by linarith [show k_perp ^ 6 = k_perp ^ 4 * k_perp ^ 2 by ring, sq_nonneg Real.pi])
      hk2_pos)⟩

/-- Above the Case (iv) Ekman-pumping marginal stability curve
`Ra_tilde ≥ 24 * √2 * ε ^ (3 / 2) / k_⊥ ^ 2` (Eq. (3.18)) and below the short-wave cutoff
`k_⊥ ^ 4 ≤ Ra_tilde`, when `Ra_tilde > 2 * √2 / ε ^ (1 / 2)` (Eq. (3.11)), the unstable
horizontal wavenumber range is `24 * √2 * ε ^ (3 / 2) / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)`
(Section 4, Eq. (4.1), lines 482–485). -/
theorem pumping_unstable_wavenumber_bounds {ε k_perp Ra_tilde : ℝ}
    (hε : 0 < ε) (hk : 0 < k_perp)
    (hRa_gt : 2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) < Ra_tilde) :
    (24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / k_perp ^ 2 ≤ Ra_tilde ∧ k_perp ^ 4 ≤ Ra_tilde) ↔
      (24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / Ra_tilde ≤ k_perp ^ 2 ∧
        k_perp ^ 2 ≤ Ra_tilde ^ ((1 : ℝ) / 2)) := by
  have hRa_pos : 0 < Ra_tilde :=
    lt_trans (div_pos (by positivity) (Real.rpow_pos_of_pos hε _)) hRa_gt
  refine and_congr (by rw [div_le_iff₀ (sq_pos_of_ne_zero hk.ne'), div_le_iff₀ hRa_pos,
      mul_comm Ra_tilde])
    ⟨le_rpow_half_of_sq_le, fun hk2 ↦ ?_⟩
  have hpow := pow_le_pow_left₀ (sq_nonneg k_perp) hk2 2
  have hrhs : (Ra_tilde ^ ((1 : ℝ) / 2)) ^ 2 = Ra_tilde := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRa_pos.le]; norm_num
  linarith [show (k_perp ^ 2) ^ 2 = k_perp ^ 4 by ring]

/-- Whenever `24 * √2 * ε ^ (3 / 2) < π ^ 2` (i.e. in the rapidly rotating regime `ε ≪ 1`),
the Ekman-pumping lower instability threshold `24 * √2 * ε ^ (3 / 2) / Ra_tilde` (Eq. (4.1)) is
strictly smaller than the stress-free threshold `π ^ 2 / Ra_tilde` (Eq. (4.2)), widening the
range of unstable low wavenumbers (Section 4, lines 482–490). -/
theorem pumping_lower_wavenumber_lt_stressFree {ε Ra_tilde : ℝ} :
    0 < ε → 0 < Ra_tilde →
    24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) < Real.pi ^ 2 →
    24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / Ra_tilde < Real.pi ^ 2 / Ra_tilde :=
  fun _ hRa h_coeff ↦ div_lt_div_of_pos_right h_coeff hRa

/-- Every horizontal wavenumber in the stress-free unstable interval
`[π ^ 2 / Ra_tilde, Ra_tilde ^ (1 / 2)]` (Eq. (4.2)) lies strictly inside the interior of the
Ekman-pumping unstable interval `(24 * √2 * ε ^ (3 / 2) / Ra_tilde, Ra_tilde ^ (1 / 2)]`
(Eq. (4.1)) when `24 * √2 * ε ^ (3 / 2) < π ^ 2` and `Ra_tilde > 2 * √2 / ε ^ (1 / 2)`
(Section 4, lines 482–490). -/
theorem stressFree_unstable_wavenumbers_subset_pumping {ε k_perp Ra_tilde : ℝ}
    (hε : 0 < ε) (hk : 0 < k_perp)
    (h_coeff : 24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) < Real.pi ^ 2)
    (hRa_gt : 2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) < Ra_tilde)
    (h_above : stressFreeRa k_perp 1 ≤ Ra_tilde) :
    24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / Ra_tilde < k_perp ^ 2 ∧
      k_perp ^ 2 ≤ Ra_tilde ^ ((1 : ℝ) / 2) := by
  have hRa_pos : 0 < Ra_tilde :=
    lt_trans (div_pos (by positivity) (Real.rpow_pos_of_pos hε _)) hRa_gt
  obtain ⟨hlow, hhigh⟩ := stressFree_unstable_wavenumber_bounds hk hRa_pos h_above
  exact ⟨lt_of_lt_of_le (pumping_lower_wavenumber_lt_stressFree hε hRa_pos h_coeff) hlow, hhigh⟩

/-! ### Rescaled Incompressible Navier–Stokes Normal-Mode System (Eqs. (2.2), (A1)–(A4)) -/

/-- Horizontal wavenumber magnitude `k_⊥ = √(kx ^ 2 + ky ^ 2)` for horizontal wavevector
`(kx, ky)` (Section 2, line 263). -/
@[expose, nolint defsWithUnderscore]
noncomputable def horizontalWavenumber (kx ky : ℝ) : ℝ :=
  Real.sqrt (kx ^ 2 + ky ^ 2)

@[simp]
lemma horizontalWavenumber_apply (kx ky : ℝ) :
    horizontalWavenumber kx ky = Real.sqrt (kx ^ 2 + ky ^ 2) := rfl

/-- Squared horizontal wavenumber `(horizontalWavenumber kx ky) ^ 2 = kx ^ 2 + ky ^ 2`. -/
theorem horizontalWavenumber_sq (kx ky : ℝ) :
    (horizontalWavenumber kx ky) ^ 2 = kx ^ 2 + ky ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Positivity of `horizontalWavenumber kx ky` for a nonzero horizontal wavevector
`(kx, ky) ≠ (0, 0)`. -/
theorem horizontalWavenumber_pos {kx ky : ℝ} (hk : (kx, ky) ≠ (0, 0)) :
    0 < horizontalWavenumber kx ky := by
  rw [horizontalWavenumber_apply, Real.sqrt_pos]
  by_contra hle
  push Not at hle
  have hkx : kx = 0 := by nlinarith [sq_nonneg kx, sq_nonneg ky]
  have hky : ky = 0 := by nlinarith [sq_nonneg kx, sq_nonneg ky]
  exact hk (Prod.ext hkx hky)

/-- Nonvanishing of `horizontalWavenumber kx ky` for `(kx, ky) ≠ (0, 0)`. -/
theorem horizontalWavenumber_ne_zero {kx ky : ℝ} (hk : (kx, ky) ≠ (0, 0)) :
    horizontalWavenumber kx ky ≠ 0 :=
  (horizontalWavenumber_pos hk).ne'

/-- Anisotropic normal-mode Laplacian `Δ_⊥Z f Z = -k_⊥ ^ 2 * f Z + ε ^ 2 * deriv (deriv f) Z`
corresponding to `∇ ^ 2 = (∂_x, ∂_y, ε ∂_Z) ^ 2` acting on a complex-valued normal-mode amplitude
with horizontal wavenumber `k_⊥ = horizontalWavenumber kx ky` (Section 2, lines 256–263;
Appendix, Eq. (A2)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def anisotropicLaplacian (kx ky ε : ℝ) (f : ℝ → ℂ) (Z : ℝ) : ℂ :=
  -((horizontalWavenumber kx ky : ℂ) ^ 2) * f Z + (ε : ℂ) ^ 2 * deriv (deriv f) Z

@[simp]
lemma anisotropicLaplacian_apply (kx ky ε : ℝ) (f : ℝ → ℂ) (Z : ℝ) :
    anisotropicLaplacian kx ky ε f Z =
      -((horizontalWavenumber kx ky : ℂ) ^ 2) * f Z + (ε : ℂ) ^ 2 * deriv (deriv f) Z := rfl

private lemma anisotropicLaplacian_const_mul (kx ky ε : ℝ) (c : ℂ) {f : ℝ → ℂ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) (Z : ℝ) :
    anisotropicLaplacian kx ky ε (fun x ↦ c * f x) Z = c * anisotropicLaplacian kx ky ε f Z := by
  have hd1 : deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x :=
    funext fun x ↦ deriv_const_mul c (hf1 x)
  rw [anisotropicLaplacian_apply, anisotropicLaplacian_apply, hd1, deriv_const_mul c (hf2 Z)]
  ring

/-- Linearized marginal-stability (`s = 0`) incompressible Navier–Stokes normal-mode system
(Eq. (2.2) under the normal-mode ansatz Eq. (2.6)) for horizontal wavevector `(kx, ky)` and
complex amplitudes `(u, v, w, p, θ : ℝ → ℂ)`, using the fluctuating temperature `θ`
(`θ_NSE = ε * θ` with `Theta_bar = 0` cancels `ε` in Eq. (2.2b), while `(Ra_tilde / σ) * θ` in
Eq. (2.2a) matches Eq. (A2c)). Horizontal Fourier derivatives act as `∂_x ↦ i * kx` and
`∂_y ↦ i * ky`, and full anisotropic thermal diffusion `Δ_⊥Z θ` is retained without Case (iv)
pre-truncation. -/
@[expose, nolint defsWithUnderscore]
def IsINSENormalMode (ε σ kx ky Ra_tilde : ℝ) (u v w p θ : ℝ → ℂ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    ((1 / ε : ℝ) : ℂ) * (-v Z + Complex.I * (kx : ℂ) * p Z) =
      anisotropicLaplacian kx ky ε u Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    ((1 / ε : ℝ) : ℂ) * (u Z + Complex.I * (ky : ℂ) * p Z) =
      anisotropicLaplacian kx ky ε v Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    deriv p Z = anisotropicLaplacian kx ky ε w Z + ((Ra_tilde / σ : ℝ) : ℂ) * θ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -w Z = ((1 / σ : ℝ) : ℂ) * anisotropicLaplacian kx ky ε θ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    Complex.I * (kx : ℂ) * u Z + Complex.I * (ky : ℂ) * v Z + (ε : ℂ) * deriv w Z = 0)

/-- Rescaled incompressible Navier–Stokes normal-mode system for Cases (iii) (`caseIV = false`)
and (iv) (`caseIV = true`) obtained from `IsINSENormalMode` under Eq. (A1) (Appendix,
Eqs. (A2)–(A4), lines 506–525), retaining `Complex.I` in horizontal Fourier derivatives and keeping
the subdominant Case (iv) horizontal thermal diffusion term `-(k_⊥ ^ 2 / ε ^ 2) * θ_check` prior
to taking the `k_⊥ / ε → 0` asymptotic limit. -/
@[expose, nolint defsWithUnderscore]
def IsRescaledINSENormalMode (caseIV : Bool) (ε σ kx ky Ra_hat : ℝ)
    (u_check v_check w p_check θ_check : ℝ → ℂ) : Prop :=
  let k_perp := horizontalWavenumber kx ky
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -v_check Z + Complex.I * (kx : ℂ) * p_check Z =
      (ε : ℂ) * anisotropicLaplacian kx ky ε u_check Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    u_check Z + Complex.I * (ky : ℂ) * p_check Z =
      (ε : ℂ) * anisotropicLaplacian kx ky ε v_check Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    0 = ((k_perp * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      (((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * anisotropicLaplacian kx ky ε w Z +
        ((Ra_hat / σ : ℝ) : ℂ) * θ_check Z - deriv p_check Z)) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    if caseIV then
      0 = ((k_perp * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (w Z + ((1 / σ : ℝ) : ℂ) *
          (deriv (deriv θ_check) Z - ((k_perp ^ 2 / ε ^ 2 : ℝ) : ℂ) * θ_check Z))
    else
      0 = ((k_perp * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (w Z + ((1 / σ : ℝ) : ℂ) *
          (((ε ^ 2 * k_perp ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check) Z - θ_check Z))) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    Complex.I * (kx : ℂ) * u_check Z + Complex.I * (ky : ℂ) * v_check Z +
      ((k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * deriv w Z = 0)

lemma isINSENormalMode_def (ε σ kx ky Ra_tilde : ℝ) (u v w p θ : ℝ → ℂ) :
    IsINSENormalMode ε σ kx ky Ra_tilde u v w p θ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        ((1 / ε : ℝ) : ℂ) * (-v Z + Complex.I * (kx : ℂ) * p Z) =
          anisotropicLaplacian kx ky ε u Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        ((1 / ε : ℝ) : ℂ) * (u Z + Complex.I * (ky : ℂ) * p Z) =
          anisotropicLaplacian kx ky ε v Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        deriv p Z = anisotropicLaplacian kx ky ε w Z + ((Ra_tilde / σ : ℝ) : ℂ) * θ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -w Z = ((1 / σ : ℝ) : ℂ) * anisotropicLaplacian kx ky ε θ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        Complex.I * (kx : ℂ) * u Z + Complex.I * (ky : ℂ) * v Z + (ε : ℂ) * deriv w Z = 0) :=
  Iff.rfl

lemma isRescaledINSENormalMode_def (caseIV : Bool) (ε σ kx ky Ra_hat : ℝ)
    (u_check v_check w p_check θ_check : ℝ → ℂ) :
    IsRescaledINSENormalMode caseIV ε σ kx ky Ra_hat u_check v_check w p_check θ_check ↔
      let k_perp := horizontalWavenumber kx ky
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -v_check Z + Complex.I * (kx : ℂ) * p_check Z =
          (ε : ℂ) * anisotropicLaplacian kx ky ε u_check Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        u_check Z + Complex.I * (ky : ℂ) * p_check Z =
          (ε : ℂ) * anisotropicLaplacian kx ky ε v_check Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        0 = ((k_perp * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          (((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * anisotropicLaplacian kx ky ε w Z +
            ((Ra_hat / σ : ℝ) : ℂ) * θ_check Z - deriv p_check Z)) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        if caseIV then
          0 = ((k_perp * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            (w Z + ((1 / σ : ℝ) : ℂ) *
              (deriv (deriv θ_check) Z - ((k_perp ^ 2 / ε ^ 2 : ℝ) : ℂ) * θ_check Z))
        else
          0 = ((k_perp * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            (w Z + ((1 / σ : ℝ) : ℂ) *
              (((ε ^ 2 * k_perp ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check) Z - θ_check Z))) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        Complex.I * (kx : ℂ) * u_check Z + Complex.I * (ky : ℂ) * v_check Z +
          ((k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * deriv w Z = 0) :=
  Iff.rfl

private lemma inse_horiz_momentum_iff {ε c_uvp kx : ℝ} (hε : ε ≠ 0) (hc : (c_uvp : ℂ) ≠ 0)
    (a b c : ℂ) :
    ((1 / ε : ℝ) : ℂ) * ((c_uvp : ℂ) * a + Complex.I * (kx : ℂ) * ((c_uvp : ℂ) * b)) =
        (c_uvp : ℂ) * c ↔
      a + Complex.I * (kx : ℂ) * b = (ε : ℂ) * c := by
  have hlhs : ((1 / ε : ℝ) : ℂ) *
      ((c_uvp : ℂ) * a + Complex.I * (kx : ℂ) * ((c_uvp : ℂ) * b)) =
      (c_uvp : ℂ) * (((1 / ε : ℝ) : ℂ) * (a + Complex.I * (kx : ℂ) * b)) := by ring
  rw [hlhs, mul_right_inj' hc]
  have hepsC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  push_cast
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hepsC]

private lemma neg_eq_mul_iff_zero_eq {c a b : ℂ} (hc : c ≠ 0) :
    -a = b ↔ 0 = c * (a + b) :=
  ⟨fun h ↦ by rw [← h]; ring,
    fun h ↦ neg_eq_iff_add_eq_zero.mpr ((mul_eq_zero.mp h.symm).resolve_left hc)⟩

/-- Exact equivalence between the linearized `s = 0` incompressible Navier–Stokes normal-mode
system (Eqs. (2.2), (2.6)) and the rescaled system (Eqs. (A2)–(A4)) under
`(u, v, p) = k_⊥ ^ (-2) * ε ^ (-1 / 2) * (u_check, v_check, p_check)` with
`(θ, Ra_tilde) = (k_⊥ ^ (-2) * θ_check, ε ^ (-1 / 2) * Ra_hat)` for Case (iii) (`caseIV = false`)
and `(θ, Ra_tilde) = (ε ^ (-2) * θ_check, ε ^ (3 / 2) * k_⊥ ^ (-2) * Ra_hat)` for Case (iv)
(`caseIV = true`) (Appendix, Eqs. (A1)–(A4), lines 500–525). -/
theorem isINSENormalMode_iff_rescaled (caseIV : Bool) {ε σ kx ky Ra_hat : ℝ}
    (hε : 0 < ε) (hk : (kx, ky) ≠ (0, 0))
    {u_check v_check w p_check θ_check : ℝ → ℂ}
    (hu1 : Differentiable ℝ u_check) (hu2 : Differentiable ℝ (deriv u_check))
    (hv1 : Differentiable ℝ v_check) (hv2 : Differentiable ℝ (deriv v_check))
    (hp1 : Differentiable ℝ p_check)
    (hθ1 : Differentiable ℝ θ_check) (hθ2 : Differentiable ℝ (deriv θ_check)) :
    let k_perp := horizontalWavenumber kx ky
    let c_uvp := k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
    let c_θ := if caseIV then ε ^ (-2 : ℤ) else k_perp ^ (-2 : ℤ)
    let Ra_tilde :=
      if caseIV then ε ^ ((3 : ℝ) / 2) * k_perp ^ (-2 : ℤ) * Ra_hat
      else ε ^ (-(1 : ℝ) / 2) * Ra_hat
    IsINSENormalMode ε σ kx ky Ra_tilde
      (fun Z ↦ (c_uvp : ℂ) * u_check Z) (fun Z ↦ (c_uvp : ℂ) * v_check Z) w
      (fun Z ↦ (c_uvp : ℂ) * p_check Z) (fun Z ↦ (c_θ : ℂ) * θ_check Z) ↔
      IsRescaledINSENormalMode caseIV ε σ kx ky Ra_hat
        u_check v_check w p_check θ_check := by
  dsimp only
  set k_perp := horizontalWavenumber kx ky
  set c_uvp := k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
  set c_θ := if caseIV then ε ^ (-2 : ℤ) else k_perp ^ (-2 : ℤ)
  have hk_ne : k_perp ≠ 0 := horizontalWavenumber_ne_zero hk
  have hc_uvp_ne : (c_uvp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (zpow_ne_zero (-2) hk_ne) (Real.rpow_pos_of_pos hε _).ne')
  have hk_eps_32_ne : ((k_perp * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero hk_ne (Real.rpow_pos_of_pos hε _).ne')
  have hk2_eps_half_ne : ((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hk_ne) (Real.rpow_pos_of_pos hε _).ne')
  have hk2_neg2 : k_perp ^ 2 * k_perp ^ (-2 : ℤ) = 1 := by field_simp [hk_ne]
  have heps_32_eq : ε ^ ((3 : ℝ) / 2) = ε ^ ((1 : ℝ) / 2) * ε := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one]
  have heps_2_neg2 : ε ^ 2 * ε ^ (-2 : ℤ) = 1 := by field_simp [hε.ne']
  have hc_prod : c_uvp * (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2)) = 1 := by
    dsimp only [c_uvp]
    rw [show k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2)) =
      (k_perp ^ 2 * k_perp ^ (-2 : ℤ)) * (ε ^ (-(1 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) by ring,
      hk2_neg2, ← Real.rpow_add hε]
    norm_num
  have hbuoy_coeff : ((if caseIV then ε ^ ((3 : ℝ) / 2) * k_perp ^ (-2 : ℤ) * Ra_hat
      else ε ^ (-(1 : ℝ) / 2) * Ra_hat) / σ) * c_θ = c_uvp * (Ra_hat / σ) := by
    cases caseIV <;> simp only [c_θ, c_uvp, Bool.false_eq_true, ↓reduceIte]
    · ring
    · have h32 : ε ^ ((3 : ℝ) / 2) * ε ^ (-2 : ℤ) = ε ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_intCast ε (-2), ← Real.rpow_add hε]; norm_num
      rw [show (ε ^ ((3 : ℝ) / 2) * k_perp ^ (-2 : ℤ) * Ra_hat / σ) * ε ^ (-2 : ℤ) =
        k_perp ^ (-2 : ℤ) * (ε ^ ((3 : ℝ) / 2) * ε ^ (-2 : ℤ)) * (Ra_hat / σ) by ring, h32]
  have hd2θ : ∀ Z : ℝ,
      deriv (deriv (fun x ↦ (c_θ : ℂ) * θ_check x)) Z = (c_θ : ℂ) * deriv (deriv θ_check) Z :=
    fun Z ↦ by
      rw [show deriv (fun x ↦ (c_θ : ℂ) * θ_check x) = fun x ↦ (c_θ : ℂ) * deriv θ_check x from
        funext fun x ↦ deriv_const_mul (c_θ : ℂ) (hθ1 x), deriv_const_mul (c_θ : ℂ) (hθ2 Z)]
  rw [isINSENormalMode_def, isRescaledINSENormalMode_def]; dsimp only
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · refine forall₂_congr fun Z _ ↦ ?_
    rw [anisotropicLaplacian_const_mul kx ky ε (c_uvp : ℂ) hu1 hu2 Z]
    simpa only [mul_neg] using inse_horiz_momentum_iff hε.ne' hc_uvp_ne (-v_check Z) (p_check Z)
      (anisotropicLaplacian kx ky ε u_check Z)
  · refine forall₂_congr fun Z _ ↦ ?_
    rw [anisotropicLaplacian_const_mul kx ky ε (c_uvp : ℂ) hv1 hv2 Z]
    exact inse_horiz_momentum_iff hε.ne' hc_uvp_ne (u_check Z) (p_check Z)
      (anisotropicLaplacian kx ky ε v_check Z)
  · refine forall₂_congr fun Z _ ↦ ?_
    rw [deriv_const_mul (c_uvp : ℂ) (hp1 Z)]
    have hbuoy : (((if caseIV then ε ^ ((3 : ℝ) / 2) * k_perp ^ (-2 : ℤ) * Ra_hat
          else ε ^ (-(1 : ℝ) / 2) * Ra_hat) / σ : ℝ) : ℂ) * ((c_θ : ℂ) * θ_check Z) =
        (c_uvp : ℂ) * (((Ra_hat / σ : ℝ) : ℂ) * θ_check Z) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, hbuoy_coeff, Complex.ofReal_mul]; ring
    have hcC : (c_uvp : ℂ) * ((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hc_prod
    refine ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩
    · rw [hbuoy] at h3
      have hsub : (c_uvp : ℂ) * (((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            anisotropicLaplacian kx ky ε w Z +
          ((Ra_hat / σ : ℝ) : ℂ) * θ_check Z - deriv p_check Z) = 0 := by
        linear_combination -h3 + anisotropicLaplacian kx ky ε w Z * hcC
      rw [(mul_eq_zero.mp hsub).resolve_left hc_uvp_ne, mul_zero]
    · have hz := (mul_eq_zero.mp h3.symm).resolve_left hk_eps_32_ne
      rw [hbuoy]; linear_combination -(c_uvp : ℂ) * hz + anisotropicLaplacian kx ky ε w Z * hcC
  · refine forall₂_congr fun Z _ ↦ ?_
    cases caseIV <;>
      simp only [Bool.false_eq_true, ↓reduceIte, anisotropicLaplacian_apply, hd2θ Z] <;>
      dsimp only [c_θ] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h1C : ((k_perp : ℂ) ^ 2) * ((k_perp ^ (-2 : ℤ) : ℝ) : ℂ) = 1 := by
        exact_mod_cast hk2_neg2
      have h2C : (ε : ℂ) ^ 2 * ((k_perp ^ (-2 : ℤ) : ℝ) : ℂ) =
          ((ε ^ 2 * k_perp ^ (-2 : ℤ) : ℝ) : ℂ) := by push_cast; rfl
      rw [show ((1 / σ : ℝ) : ℂ) * (-((horizontalWavenumber kx ky : ℂ) ^ 2) *
            (((k_perp ^ (-2 : ℤ) : ℝ) : ℂ) * θ_check Z) +
            (ε : ℂ) ^ 2 * (((k_perp ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check) Z)) =
          ((1 / σ : ℝ) : ℂ) * (((ε ^ 2 * horizontalWavenumber kx ky ^ (-2 : ℤ) : ℝ) : ℂ) *
            deriv (deriv θ_check) Z - θ_check Z) by
        linear_combination ((1 / σ : ℝ) : ℂ) * (-θ_check Z * h1C + deriv (deriv θ_check) Z * h2C)]
      exact neg_eq_mul_iff_zero_eq hk_eps_32_ne
    · have hkC : ((k_perp : ℂ) ^ 2) * ((ε ^ (-2 : ℤ) : ℝ) : ℂ) =
          ((k_perp ^ 2 / ε ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast (by rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
          div_eq_mul_inv] : k_perp ^ 2 * ε ^ (-2 : ℤ) = k_perp ^ 2 / ε ^ 2)
      have h1C : (ε : ℂ) ^ 2 * ((ε ^ (-2 : ℤ) : ℝ) : ℂ) = 1 := by exact_mod_cast heps_2_neg2
      rw [show ((1 / σ : ℝ) : ℂ) * (-((horizontalWavenumber kx ky : ℂ) ^ 2) *
            (((ε ^ (-2 : ℤ) : ℝ) : ℂ) * θ_check Z) +
            (ε : ℂ) ^ 2 * (((ε ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check) Z)) =
          ((1 / σ : ℝ) : ℂ) * (deriv (deriv θ_check) Z -
            ((horizontalWavenumber kx ky ^ 2 / ε ^ 2 : ℝ) : ℂ) * θ_check Z) by
        linear_combination ((1 / σ : ℝ) : ℂ) * (-θ_check Z * hkC + deriv (deriv θ_check) Z * h1C)]
      exact neg_eq_mul_iff_zero_eq hk_eps_32_ne
  · refine forall₂_congr fun Z _ ↦ ?_
    have hk_eps_c : ((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (c_uvp : ℂ) = 1 := by
      exact_mod_cast (mul_comm c_uvp _ ▸ hc_prod)
    have hprod_w : ((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (ε : ℂ) =
        ((k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
      exact_mod_cast (show (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2)) * ε =
        k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) by rw [mul_assoc, ← heps_32_eq])
    have hscale : Complex.I * (kx : ℂ) * u_check Z + Complex.I * (ky : ℂ) * v_check Z +
          ((k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * deriv w Z =
        ((k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.I * (kx : ℂ) * ((c_uvp : ℂ) * u_check Z) +
            Complex.I * (ky : ℂ) * ((c_uvp : ℂ) * v_check Z) + (ε : ℂ) * deriv w Z) := by
      linear_combination (Complex.I * (kx : ℂ) * u_check Z +
        Complex.I * (ky : ℂ) * v_check Z) * hk_eps_c.symm + deriv w Z * hprod_w.symm
    rw [hscale, mul_eq_zero]; exact ⟨fun h5 ↦ Or.inr h5, fun h5 ↦ h5.resolve_left hk2_eps_half_ne⟩

/-! ### Appendix Two-Scale Asymptotic Expansion & Recovery of Cases (iii)–(iv) (Eqs. (A5)–(A11)) -/

/-- Leading-order (`O(1)`) geostrophic balance and horizontal incompressibility
(Appendix, Eq. (A6), lines 538–545): for `(kx, ky) ≠ (0, 0)`, the leading-order horizontal
velocity `(u₀, v₀)` and pressure `p₀` satisfy `-v₀ + i * kx * p₀ = 0`, `u₀ + i * ky * p₀ = 0`,
and `i * kx * u₀ + i * ky * v₀ = 0` if and only if `p₀ = ψ₀`, `u₀ = -(i * ky) * ψ₀`, and
`v₀ = (i * kx) * ψ₀` for a streamfunction `ψ₀`. -/
theorem appendix_leading_order_streamfunction {kx ky : ℝ} {u₀ v₀ p₀ : ℂ}
    (hk : (kx, ky) ≠ (0, 0)) :
    (-v₀ + Complex.I * (kx : ℂ) * p₀ = 0 ∧
      u₀ + Complex.I * (ky : ℂ) * p₀ = 0 ∧
      Complex.I * (kx : ℂ) * u₀ + Complex.I * (ky : ℂ) * v₀ = 0) ↔
      ∃ ψ₀ : ℂ, p₀ = ψ₀ ∧
        u₀ = -(Complex.I * (ky : ℂ)) * ψ₀ ∧
        v₀ = (Complex.I * (kx : ℂ)) * ψ₀ := by
  have hk2_pos : 0 < kx ^ 2 + ky ^ 2 := by
    have hsq := sq_pos_of_ne_zero (horizontalWavenumber_ne_zero hk)
    rwa [horizontalWavenumber_sq] at hsq
  have hk2_ne : ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk2_pos.ne'
  refine ⟨fun ⟨hv, hu, _⟩ ↦ ?_,
    fun ⟨ψ₀, hp, hu, hv⟩ ↦ by subst hp hu hv; exact ⟨by ring, by ring, by ring⟩⟩
  let ψ₀ : ℂ := (-Complex.I * (kx : ℂ) * v₀ + Complex.I * (ky : ℂ) * u₀) /
    ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)
  have hp0 : p₀ = ψ₀ := by
    dsimp only [ψ₀]; rw [eq_div_iff hk2_ne]
    have hc : (Complex.I * (kx : ℂ)) * (-v₀ + Complex.I * (kx : ℂ) * p₀) +
        (Complex.I * (ky : ℂ)) * (u₀ + Complex.I * (ky : ℂ) * p₀) =
        (-Complex.I * (kx : ℂ) * v₀ + Complex.I * (ky : ℂ) * u₀) -
          p₀ * ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) := by
      push_cast; calc (Complex.I * ↑kx) * (-v₀ + Complex.I * ↑kx * p₀) +
            (Complex.I * ↑ky) * (u₀ + Complex.I * ↑ky * p₀)
          = -Complex.I * ↑kx * v₀ + Complex.I * ↑ky * u₀ +
              (Complex.I ^ 2) * (↑kx ^ 2 + ↑ky ^ 2) * p₀ := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hv, hu, mul_zero, mul_zero, add_zero] at hc
    exact (sub_eq_zero.mp hc.symm).symm
  exact ⟨ψ₀, hp0, by linear_combination hu - Complex.I * (ky : ℂ) * hp0,
    by linear_combination -hv + Complex.I * (kx : ℂ) * hp0⟩

/-- First-order (`O(k_⊥ * ε ^ (3 / 2))`) solvability condition (Appendix, Eqs. (A7)–(A9),
lines 548–564): for `(kx, ky) ≠ (0, 0)`, geostrophic balance `-v₁ + i * kx * p₁ = 0`,
`u₁ + i * ky * p₁ = 0` together with `i * kx * u₁ + i * ky * v₁ = -deriv w₀ Z` forces
`deriv w₀ Z = 0`. -/
theorem appendix_first_order_solvability {kx ky Z : ℝ} {u₁ v₁ p₁ : ℂ} {w₀ : ℝ → ℂ}
    (_hk : (kx, ky) ≠ (0, 0))
    (hv1 : -v₁ + Complex.I * (kx : ℂ) * p₁ = 0)
    (hu1 : u₁ + Complex.I * (ky : ℂ) * p₁ = 0)
    (hdiv1 : Complex.I * (kx : ℂ) * u₁ + Complex.I * (ky : ℂ) * v₁ = -deriv w₀ Z) :
    deriv w₀ Z = 0 := by
  have hv1' : v₁ = Complex.I * (kx : ℂ) * p₁ := by linear_combination -hv1
  have hu1' : u₁ = -(Complex.I * (ky : ℂ) * p₁) := by linear_combination hu1
  rw [hv1', hu1'] at hdiv1
  linear_combination hdiv1

/-- Two-scale asymptotic expansion (Appendix, Eq. (A5), lines 527–535) for a family of rescaled
normal-mode fields `(u_check ε, v_check ε, w ε, p_check ε, θ_check ε)` and rescaled Rayleigh
number `Ra_hat ε` as `ε → 0⁺`, with horizontal wavenumber `k_perp ε`:
* `u_check ε Z / k_perp ε = u₀_hat Z + ε ^ (3 / 2) * u₁_hat Z + o(ε ^ (3 / 2))`,
* `v_check ε Z / k_perp ε = v₀_hat Z + ε ^ (3 / 2) * v₁_hat Z + o(ε ^ (3 / 2))`,
* `p_check ε Z = p₀ Z + ε ^ (3 / 2) * p₁ Z + o(ε ^ (3 / 2))`,
* `deriv (p_check ε) Z → deriv p₀ Z`, `w ε Z → w₀ Z`, `deriv (w ε) Z → deriv w₀ Z`,
* `θ_check ε Z → θ_check₀ Z`, `deriv (deriv (θ_check ε)) Z → deriv (deriv θ_check₀) Z`,
* `Ra_hat ε → Ra_hat₀`,
together with `O(1)` pointwise bounds on `deriv (deriv (u_check ε)) Z / k_perp ε`,
`deriv (deriv (v_check ε)) Z / k_perp ε`, and `deriv (deriv (w ε)) Z` on `Z ∈ (0, 1)` ensuring
viscous terms remain subdominant. -/
@[expose, nolint defsWithUnderscore]
def IsAppendixTwoScaleExpansion (k_perp Ra_hat : ℝ → ℝ)
    (u_check v_check w p_check θ_check : ℝ → ℝ → ℂ)
    (Ra_hat₀ : ℝ) (u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ) : Prop :=
  Tendsto Ra_hat (nhdsWithin 0 (Ioi 0)) (nhds Ra_hat₀) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun ε ↦ (u_check ε Z / (k_perp ε : ℂ) - u₀_hat Z) /
        ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds (u₁_hat Z)) ∧
    Tendsto (fun ε ↦ (v_check ε Z / (k_perp ε : ℂ) - v₀_hat Z) /
        ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds (v₁_hat Z)) ∧
    Tendsto (fun ε ↦ (p_check ε Z - p₀ Z) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds (p₁ Z)) ∧
    Tendsto (fun ε ↦ deriv (p_check ε) Z) (nhdsWithin 0 (Ioi 0)) (nhds (deriv p₀ Z)) ∧
    Tendsto (fun ε ↦ w ε Z) (nhdsWithin 0 (Ioi 0)) (nhds (w₀ Z)) ∧
    Tendsto (fun ε ↦ deriv (w ε) Z) (nhdsWithin 0 (Ioi 0)) (nhds (deriv w₀ Z)) ∧
    Tendsto (fun ε ↦ θ_check ε Z) (nhdsWithin 0 (Ioi 0)) (nhds (θ_check₀ Z)) ∧
    Tendsto (fun ε ↦ deriv (deriv (θ_check ε)) Z)
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv (deriv θ_check₀) Z)) ∧
    (∃ M : ℝ, ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ‖deriv (deriv (u_check ε)) Z / (k_perp ε : ℂ)‖ ≤ M ∧
      ‖deriv (deriv (v_check ε)) Z / (k_perp ε : ℂ)‖ ≤ M ∧
      ‖deriv (deriv (w ε)) Z‖ ≤ M))

/-- Asymptotic hierarchy obtained from the rescaled incompressible Navier–Stokes normal-mode
equations (Eqs. (A2)–(A4)) at `O(1)` and `O(k_⊥ * ε ^ (3 / 2))` on `Z ∈ (0, 1)` for Case (iii)
(`caseIV = false`, with aspect ratio `α = lim (k_⊥ / ε)`) and Case (iv) (`caseIV = true`) in terms
of the unit-direction wavevector `(kx_hat, ky_hat)` (Appendix, Eqs. (A6)–(A11), lines 536–577). -/
@[expose, nolint defsWithUnderscore]
def IsAppendixAsymptoticHierarchy (caseIV : Bool) (α σ kx_hat ky_hat Ra_hat₀ : ℝ)
    (u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -v₀_hat Z + Complex.I * (kx_hat : ℂ) * p₀ Z = 0 ∧
    u₀_hat Z + Complex.I * (ky_hat : ℂ) * p₀ Z = 0 ∧
    Complex.I * (kx_hat : ℂ) * u₀_hat Z + Complex.I * (ky_hat : ℂ) * v₀_hat Z = 0) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -v₁_hat Z + Complex.I * (kx_hat : ℂ) * p₁ Z = 0 ∧
    u₁_hat Z + Complex.I * (ky_hat : ℂ) * p₁ Z = 0 ∧
    Complex.I * (kx_hat : ℂ) * u₁_hat Z + Complex.I * (ky_hat : ℂ) * v₁_hat Z = -deriv w₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    if caseIV then
      0 = w₀ Z + ((1 / σ : ℝ) : ℂ) * deriv (deriv θ_check₀) Z
    else
      0 = w₀ Z + ((1 / σ : ℝ) : ℂ) *
        (((α ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z)

lemma isAppendixAsymptoticHierarchy_def (caseIV : Bool) (α σ kx_hat ky_hat Ra_hat₀ : ℝ)
    (u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ) :
    IsAppendixAsymptoticHierarchy caseIV α σ kx_hat ky_hat Ra_hat₀
        u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -v₀_hat Z + Complex.I * (kx_hat : ℂ) * p₀ Z = 0 ∧
        u₀_hat Z + Complex.I * (ky_hat : ℂ) * p₀ Z = 0 ∧
        Complex.I * (kx_hat : ℂ) * u₀_hat Z + Complex.I * (ky_hat : ℂ) * v₀_hat Z = 0) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -v₁_hat Z + Complex.I * (kx_hat : ℂ) * p₁ Z = 0 ∧
        u₁_hat Z + Complex.I * (ky_hat : ℂ) * p₁ Z = 0 ∧
        Complex.I * (kx_hat : ℂ) * u₁_hat Z + Complex.I * (ky_hat : ℂ) * v₁_hat Z =
          -deriv w₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        if caseIV then
          0 = w₀ Z + ((1 / σ : ℝ) : ℂ) * deriv (deriv θ_check₀) Z
        else
          0 = w₀ Z + ((1 / σ : ℝ) : ℂ) *
            (((α ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z) :=
  Iff.rfl

private lemma tendsto_rpow_zero_right (q : ℝ) (hq : 0 < q) :
    Tendsto (fun ε : ℝ ↦ ε ^ q) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h0 := (Real.continuous_rpow_const hq.le).tendsto 0
  rw [Real.zero_rpow hq.ne'] at h0; exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_complex_zero_right (q : ℝ) (hq : 0 < q) :
    Tendsto (fun ε : ℝ ↦ ((ε ^ q : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  (Complex.continuous_ofReal.tendsto 0).comp (tendsto_rpow_zero_right q hq)

private lemma tendsto_zero_of_mul_bounded {g f : ℝ → ℂ}
    (hf : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hg : ∃ M : ℝ, ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ‖g ε‖ ≤ M) :
    Tendsto (fun ε ↦ f ε * g ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨M, hM⟩ := hg
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hM' : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [hM, (Metric.tendsto_nhds.mp hf) (δ / max M 1) (div_pos hδ hM')] with ε hb hs
  rw [dist_zero_right] at hs ⊢
  calc ‖f ε * g ε‖ = ‖f ε‖ * ‖g ε‖ := norm_mul _ _
    _ ≤ ‖f ε‖ * max M 1 := mul_le_mul_of_nonneg_left (hb.trans (le_max_left M 1)) (norm_nonneg _)
    _ < (δ / max M 1) * max M 1 := mul_lt_mul_of_pos_right hs hM'
    _ = δ := div_mul_cancel₀ δ hM'.ne'

private lemma norm_sum_bound_of_tendsto {a b : ℝ → ℂ} {a₀ : ℂ} {M : ℝ}
    (ha : Tendsto a (nhdsWithin 0 (Ioi 0)) (nhds a₀))
    (hb : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ‖b ε‖ ≤ M) :
    ∃ M' : ℝ, ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ‖a ε + b ε‖ ≤ M' := by
  refine ⟨‖a₀‖ + 1 + M, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp ha) 1 zero_lt_one, hb] with ε h1 h2
  rw [dist_eq_norm] at h1
  have h1' : ‖a ε‖ ≤ ‖a₀‖ + 1 := by linarith [norm_le_norm_sub_add (a ε) a₀, h1.le]
  exact (norm_add_le _ _).trans (add_le_add h1' h2)

private lemma tendsto_leading_of_sub_div {f : ℝ → ℂ} {f₀ f₁ : ℂ}
    (h : Tendsto (fun ε : ℝ ↦ (f ε - f₀) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds f₁)) :
    Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds f₀) := by
  have hmul := (tendsto_rpow_complex_zero_right ((3 : ℝ) / 2) (by norm_num)).mul h
  rw [zero_mul] at hmul
  have hsub : Tendsto (fun ε : ℝ ↦ f ε - f₀) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    hmul.congr' (eventually_nhdsWithin_of_forall fun _ hε ↦ mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne'))
  simpa using (hsub.add (tendsto_const_nhds (x := f₀))).congr fun ε ↦ sub_add_cancel (f ε) f₀

private lemma tendsto_viscous_normalized_zero {k_perp : ℝ → ℝ} {kx_hat ky_hat : ℝ}
    {f : ℝ → ℝ → ℂ} {f₀ f₁ : ℝ → ℂ} {Z : ℝ} {α : ℝ}
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    (hk_lim : Tendsto (fun ε : ℝ ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds α))
    (hf_pos : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < k_perp ε)
    (hf_exp : Tendsto (fun ε : ℝ ↦ (f ε Z / (k_perp ε : ℂ) - f₀ Z) /
        ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (f₁ Z)))
    (hf_bound : ∃ M : ℝ, ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ‖deriv (deriv (f ε)) Z / (k_perp ε : ℂ)‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ ((ε : ℂ) *
        anisotropicLaplacian (k_perp ε * kx_hat) (k_perp ε * ky_hat) ε (f ε) Z) /
        ((k_perp ε : ℂ) * ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨M, hM⟩ := hf_bound
  have hquad_lim : Tendsto (fun ε : ℝ ↦ -((k_perp ε / ε : ℝ) : ℂ) ^ 2 * (f ε Z / (k_perp ε : ℂ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (-((α : ℂ) ^ 2) * f₀ Z)) := by
    simpa using (((Complex.continuous_ofReal.tendsto α).comp hk_lim).pow 2).neg.mul
      (tendsto_leading_of_sub_div hf_exp)
  refine (tendsto_zero_of_mul_bounded (tendsto_rpow_complex_zero_right ((3 : ℝ) / 2) (by norm_num))
    (norm_sum_bound_of_tendsto hquad_lim hM)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hf_pos] with ε hε hkpos
  rw [mem_Ioi] at hε
  have hw_eq : horizontalWavenumber (k_perp ε * kx_hat) (k_perp ε * ky_hat) = k_perp ε := by
    rw [horizontalWavenumber_apply, show (k_perp ε * kx_hat) ^ 2 + (k_perp ε * ky_hat) ^ 2 =
      (k_perp ε) ^ 2 by linear_combination (k_perp ε) ^ 2 * hk_norm, Real.sqrt_sq hkpos.le]
  have heps_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hk_ne : (k_perp ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  have heps32_ne : ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hε _).ne'
  have heps_powC : ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ^ 2 = (ε : ℂ) ^ 3 := by
    rw [sq]; exact_mod_cast (by rw [← Real.rpow_add hε]; norm_num :
      ε ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) = ε ^ 3)
  rw [anisotropicLaplacian_apply, hw_eq]
  push_cast; field_simp [heps_ne, hk_ne, heps32_ne]; rw [heps_powC]

private lemma tendsto_viscous_div_kPerp_zero {k_perp : ℝ → ℝ} {kx_hat ky_hat : ℝ}
    {f : ℝ → ℝ → ℂ} {f₀ f₁ : ℝ → ℂ} {Z : ℝ} {α : ℝ}
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    (hk_lim : Tendsto (fun ε : ℝ ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds α))
    (hf_pos : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < k_perp ε)
    (hf_exp : Tendsto (fun ε : ℝ ↦ (f ε Z / (k_perp ε : ℂ) - f₀ Z) /
        ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (f₁ Z)))
    (hf_bound : ∃ M : ℝ, ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ‖deriv (deriv (f ε)) Z / (k_perp ε : ℂ)‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ ((ε : ℂ) *
        anisotropicLaplacian (k_perp ε * kx_hat) (k_perp ε * ky_hat) ε (f ε) Z) / (k_perp ε : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h0 := (tendsto_rpow_complex_zero_right ((3 : ℝ) / 2) (by norm_num)).mul
    (tendsto_viscous_normalized_zero hk_norm hk_lim hf_pos hf_exp hf_bound)
  rw [zero_mul] at h0
  exact h0.congr' (eventually_nhdsWithin_of_forall fun _ hε ↦ by
    rw [div_mul_eq_div_div, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne')])

private lemma tendsto_o32_horiz_momentum {k_perp : ℝ → ℝ} {p_check f g : ℝ → ℝ → ℂ}
    {p₀ p₁ f₀ f₁ g₀ g₁ : ℝ → ℂ} {Z α k_dir kx_hat ky_hat : ℝ} (s : ℂ)
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    (hk_lim : Tendsto (fun ε : ℝ ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds α))
    (hk_pos : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < k_perp ε)
    (hf_exp : Tendsto (fun ε : ℝ ↦ (f ε Z / (k_perp ε : ℂ) - f₀ Z) /
        ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (f₁ Z)))
    (hg_exp : Tendsto (fun ε : ℝ ↦ (g ε Z / (k_perp ε : ℂ) - g₀ Z) /
        ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (g₁ Z)))
    (hp_exp : Tendsto (fun ε : ℝ ↦ (p_check ε Z - p₀ Z) /
        ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (p₁ Z)))
    (h0 : s * f₀ Z + Complex.I * (k_dir : ℂ) * p₀ Z = 0)
    (hbound : ∃ M : ℝ, ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ‖deriv (deriv (g ε)) Z / (k_perp ε : ℂ)‖ ≤ M)
    (heq : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      s * f ε Z + Complex.I * ((k_perp ε * k_dir : ℝ) : ℂ) * p_check ε Z =
        (ε : ℂ) * anisotropicLaplacian (k_perp ε * kx_hat) (k_perp ε * ky_hat) ε (g ε) Z) :
    s * f₁ Z + Complex.I * (k_dir : ℂ) * p₁ Z = 0 := by
  refine tendsto_nhds_unique (((tendsto_const_nhds.mul hf_exp).add
      (tendsto_const_nhds.mul hp_exp)).congr' ?_)
    (tendsto_viscous_normalized_zero hk_norm hk_lim hk_pos hg_exp hbound)
  filter_upwards [self_mem_nhdsWithin, hk_pos, heq] with ε hε hkpos hmode
  have hk_ne : (k_perp ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  have he32 : ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne'
  calc s * ((f ε Z / (k_perp ε : ℂ) - f₀ Z) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) +
        Complex.I * (k_dir : ℂ) * ((p_check ε Z - p₀ Z) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      = ((s * f ε Z + Complex.I * ((k_perp ε * k_dir : ℝ) : ℂ) * p_check ε Z) -
          (k_perp ε : ℂ) * (s * f₀ Z + Complex.I * (k_dir : ℂ) * p₀ Z)) /
          ((k_perp ε : ℂ) * ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) := by
        push_cast; field_simp [hk_ne, he32]; ring
    _ = _ := by rw [h0, mul_zero, sub_zero, hmode]

/-- Derivation of the Appendix asymptotic hierarchy (Eqs. (A6)–(A11)) by substituting the
two-scale expansion (Eq. (A5)) into the rescaled incompressible Navier–Stokes normal-mode
system (Eqs. (A2)–(A4)) as `ε → 0⁺` for Case (iii) (`caseIV = false`, `k_⊥ / ε → α > 0`) and
Case (iv) (`caseIV = true`, `k_⊥ / ε → 0`). In Case (iv), horizontal thermal diffusion
`-(k_⊥ ^ 2 / ε ^ 2) * θ_check` is dropped as subdominant after rescaling. -/
theorem isAppendixAsymptoticHierarchy_of_rescaled (caseIV : Bool)
    {α σ kx_hat ky_hat Ra_hat₀ : ℝ}
    (hα : ¬caseIV → 0 < α)
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    {k_perp Ra_hat : ℝ → ℝ}
    (hk_lim : Tendsto (fun ε ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0))
      (nhds (if caseIV then 0 else α)))
    {u_check v_check w p_check θ_check : ℝ → ℝ → ℂ}
    {u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ}
    (hres : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < k_perp ε ∧
      IsRescaledINSENormalMode caseIV ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) (Ra_hat ε)
        (u_check ε) (v_check ε) (w ε) (p_check ε) (θ_check ε))
    (hexp : IsAppendixTwoScaleExpansion k_perp Ra_hat u_check v_check w p_check θ_check
      Ra_hat₀ u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀) :
    IsAppendixAsymptoticHierarchy caseIV α σ kx_hat ky_hat Ra_hat₀
      u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ := by
  obtain ⟨hRa_lim, hexpZ⟩ := hexp
  have hk_pos_ev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < k_perp ε := hres.mono fun _ h ↦ h.1
  have hw_eq_ev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      horizontalWavenumber (k_perp ε * kx_hat) (k_perp ε * ky_hat) = k_perp ε := by
    filter_upwards [hk_pos_ev] with ε hkpos
    rw [horizontalWavenumber_apply, show (k_perp ε * kx_hat) ^ 2 + (k_perp ε * ky_hat) ^ 2 =
      (k_perp ε) ^ 2 by linear_combination (k_perp ε) ^ 2 * hk_norm, Real.sqrt_sq hkpos.le]
  have hO1 : ∀ Z ∈ Ioo (0 : ℝ) 1,
      -v₀_hat Z + Complex.I * (kx_hat : ℂ) * p₀ Z = 0 ∧
      u₀_hat Z + Complex.I * (ky_hat : ℂ) * p₀ Z = 0 ∧
      Complex.I * (kx_hat : ℂ) * u₀_hat Z + Complex.I * (ky_hat : ℂ) * v₀_hat Z = 0 := by
    intro Z hZ
    obtain ⟨hu_exp, hv_exp, hp_exp, _, _, hdw_lim, _, _, M, hM⟩ := hexpZ Z hZ
    have hu_lead := tendsto_leading_of_sub_div hu_exp
    have hv_lead := tendsto_leading_of_sub_div hv_exp
    have hp_lead := tendsto_leading_of_sub_div hp_exp
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_nhds_unique ((hv_lead.neg.add (tendsto_const_nhds.mul hp_lead)).congr' ?_)
        (tendsto_viscous_div_kPerp_zero hk_norm hk_lim hk_pos_ev hu_exp
          ⟨M, hM.mono fun _ h ↦ h.1⟩)
      filter_upwards [hres] with ε ⟨hkpos, hmode⟩
      rw [← (isRescaledINSENormalMode_def ..).mp hmode |>.1 Z hZ]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hkpos.ne']
    · refine tendsto_nhds_unique ((hu_lead.add (tendsto_const_nhds.mul hp_lead)).congr' ?_)
        (tendsto_viscous_div_kPerp_zero hk_norm hk_lim hk_pos_ev hv_exp
          ⟨M, hM.mono fun _ h ↦ h.2.1⟩)
      filter_upwards [hres] with ε ⟨hkpos, hmode⟩
      rw [← (isRescaledINSENormalMode_def ..).mp hmode |>.2.1 Z hZ]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hkpos.ne']
    · have hlhs := ((tendsto_const_nhds (x := Complex.I * (kx_hat : ℂ)).mul hu_lead).add
        (tendsto_const_nhds (x := Complex.I * (ky_hat : ℂ)).mul hv_lead)).add
        ((tendsto_rpow_complex_zero_right ((3 : ℝ) / 2) (by norm_num)).mul hdw_lim)
      rw [zero_mul, add_zero] at hlhs
      refine tendsto_nhds_unique (hlhs.congr' ?_) tendsto_const_nhds
      filter_upwards [hres, hw_eq_ev] with ε ⟨hkpos, hmode⟩ hweq
      have h5 := (isRescaledINSENormalMode_def ..).mp hmode |>.2.2.2.2 Z hZ
      rw [hweq] at h5
      have hk_ne : (k_perp ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
      rw [show Complex.I * (kx_hat : ℂ) * (u_check ε Z / (k_perp ε : ℂ)) +
          Complex.I * (ky_hat : ℂ) * (v_check ε Z / (k_perp ε : ℂ)) +
          ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * deriv (w ε) Z =
          (Complex.I * ((k_perp ε * kx_hat : ℝ) : ℂ) * u_check ε Z +
            Complex.I * ((k_perp ε * ky_hat : ℝ) : ℂ) * v_check ε Z +
            ((k_perp ε ^ 2 * ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * deriv (w ε) Z) /
            ((k_perp ε : ℂ) ^ 2) by push_cast; field_simp [hk_ne], h5, zero_div]
  rw [isAppendixAsymptoticHierarchy_def]
  refine ⟨hO1, ?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨h0_1, h0_2, h0_3⟩ := hO1 Z hZ
    obtain ⟨hu_exp, hv_exp, hp_exp, _, _, hdw_lim, _, _, M, hM⟩ := hexpZ Z hZ
    refine ⟨?_, ?_, ?_⟩
    · simpa using tendsto_o32_horiz_momentum (-1) hk_norm hk_lim hk_pos_ev hv_exp hu_exp hp_exp
        (by simpa using h0_1) ⟨M, hM.mono fun _ h ↦ h.1⟩
        (hres.mono fun ε ⟨_, hm⟩ ↦ by simpa using (isRescaledINSENormalMode_def ..).mp hm |>.1 Z hZ)
    · simpa using tendsto_o32_horiz_momentum 1 hk_norm hk_lim hk_pos_ev hu_exp hv_exp hp_exp
        (by simpa using h0_2) ⟨M, hM.mono fun _ h ↦ h.2.1⟩
        (hres.mono fun ε ⟨_, hm⟩ ↦ by
          simpa using (isRescaledINSENormalMode_def ..).mp hm |>.2.1 Z hZ)
    · refine tendsto_nhds_unique (((tendsto_const_nhds (x := Complex.I * (kx_hat : ℂ)).mul
        hu_exp).add (tendsto_const_nhds (x := Complex.I * (ky_hat : ℂ)).mul hv_exp)).congr' ?_)
        hdw_lim.neg
      filter_upwards [self_mem_nhdsWithin, hres, hw_eq_ev] with ε hε ⟨hkpos, hmode⟩ hweq
      have h5 := (isRescaledINSENormalMode_def ..).mp hmode |>.2.2.2.2 Z hZ
      rw [hweq] at h5
      have hk_ne : (k_perp ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
      have he32 : ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne'
      push_cast at h5 ⊢; field_simp [hk_ne, he32]
      apply mul_left_cancel₀ hk_ne
      linear_combination h5 - (k_perp ε : ℂ) ^ 2 * h0_3
  · intro Z hZ
    obtain ⟨_, _, _, _, hw_lim, _, hθ_lim, hd2θ_lim, _⟩ := hexpZ Z hZ
    cases caseIV
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk_lim ⊢
      have hratio_inv : Tendsto (fun ε : ℝ ↦ ((ε ^ 2 * (k_perp ε) ^ (-2 : ℤ) : ℝ) : ℂ))
          (nhdsWithin 0 (Ioi 0)) (nhds ((α ^ (-2 : ℤ) : ℝ) : ℂ)) := by
        refine ((Complex.continuous_ofReal.tendsto (α ^ (-2 : ℤ))).comp
          (Tendsto.zpow₀ hk_lim (-2) (Or.inl (hα (by simp)).ne'))).congr' ?_
        filter_upwards [self_mem_nhdsWithin, hk_pos_ev] with ε hε hkpos
        exact congrArg Complex.ofReal (by
          dsimp only; rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
            zpow_natCast, div_pow, inv_div]; field_simp [(mem_Ioi.mp hε).ne', hkpos.ne'])
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
        (hw_lim.add (tendsto_const_nhds.mul ((hratio_inv.mul hd2θ_lim).sub hθ_lim)))
      filter_upwards [self_mem_nhdsWithin, hres, hw_eq_ev] with ε hε ⟨hkpos, hmode⟩ hweq
      have h4 := (isRescaledINSENormalMode_def ..).mp hmode |>.2.2.2.1 Z hZ
      simp only [Bool.false_eq_true, ↓reduceIte, hweq] at h4
      exact ((mul_eq_zero.mp h4.symm).resolve_left (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero hkpos.ne' (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne'))).symm
    · simp only [↓reduceIte] at hk_lim ⊢
      have hratio_sq : Tendsto (fun ε : ℝ ↦ ((k_perp ε ^ 2 / ε ^ 2 : ℝ) : ℂ))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        ((Complex.continuous_ofReal.tendsto 0).comp (by
          have h := hk_lim.pow 2; rwa [zero_pow (by norm_num)] at h)).congr'
          (Eventually.of_forall fun ε ↦ congrArg Complex.ofReal (div_pow (k_perp ε) ε 2))
      have hlim := hw_lim.add ((tendsto_const_nhds (x := ((1 / σ : ℝ) : ℂ))).mul
        (hd2θ_lim.sub (hratio_sq.mul hθ_lim)))
      rw [zero_mul, sub_zero] at hlim
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
      filter_upwards [self_mem_nhdsWithin, hres, hw_eq_ev] with ε hε ⟨hkpos, hmode⟩ hweq
      have h4 := (isRescaledINSENormalMode_def ..).mp hmode |>.2.2.2.1 Z hZ
      simp only [↓reduceIte, hweq] at h4
      exact ((mul_eq_zero.mp h4.symm).resolve_left (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero hkpos.ne' (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne'))).symm
  · intro Z hZ
    obtain ⟨_, _, _, hdp_lim, hw_lim, _, hθ_lim, _, M, hM⟩ := hexpZ Z hZ
    have hlap_w_bound : ∃ M₁ : ℝ, ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        ‖-(((k_perp ε / ε : ℝ) : ℂ) ^ 2) * w ε Z + deriv (deriv (w ε)) Z‖ ≤ M₁ := by
      have hqlim : Tendsto (fun ε : ℝ ↦ -((k_perp ε / ε : ℝ) : ℂ) ^ 2 * w ε Z)
          (nhdsWithin 0 (Ioi 0)) (nhds (-((if caseIV then 0 else α : ℝ) : ℂ) ^ 2 * w₀ Z)) := by
        simpa using (((Complex.continuous_ofReal.tendsto
          (if caseIV then 0 else α)).comp hk_lim).pow 2).neg.mul hw_lim
      exact norm_sum_bound_of_tendsto hqlim (hM.mono fun _ h ↦ h.2.2)
    have hcoeff_lim : Tendsto (fun ε : ℝ ↦ ((((k_perp ε / ε) ^ 2 * ε ^ ((9 : ℝ) / 2) : ℝ) : ℂ)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp (by
        have h := (hk_lim.pow 2).mul (tendsto_rpow_zero_right ((9 : ℝ) / 2) (by norm_num))
        rwa [mul_zero] at h)
    have hvisc_w : Tendsto (fun ε : ℝ ↦ ((k_perp ε ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          anisotropicLaplacian (k_perp ε * kx_hat) (k_perp ε * ky_hat) ε (w ε) Z)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine (tendsto_zero_of_mul_bounded hcoeff_lim hlap_w_bound).congr' ?_
      filter_upwards [self_mem_nhdsWithin, hw_eq_ev] with ε hε hweq
      have heps92 : ε ^ ((9 : ℝ) / 2) = ε ^ ((1 : ℝ) / 2) * ε ^ 4 := by
        rw [← Real.rpow_natCast ε 4, ← Real.rpow_add (mem_Ioi.mp hε)]; norm_num
      rw [anisotropicLaplacian_apply, hweq, heps92]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hε).ne']
    have hrhs := hvisc_w.add (((Complex.continuous_ofReal.tendsto (Ra_hat₀ / σ)).comp
      (hRa_lim.div_const σ)).mul hθ_lim)
    rw [zero_add] at hrhs
    refine tendsto_nhds_unique (hdp_lim.congr' ?_) hrhs
    filter_upwards [self_mem_nhdsWithin, hres, hw_eq_ev] with ε hε ⟨hkpos, hmode⟩ hweq
    have h3 := (isRescaledINSENormalMode_def ..).mp hmode |>.2.2.1 Z hZ
    rw [hweq] at h3
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h3.symm).resolve_left (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero hkpos.ne' (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne')))).symm

private lemma prod_ne_zero_of_sq_add_sq_eq_one {kx_hat ky_hat : ℝ}
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1) : (kx_hat, ky_hat) ≠ (0, 0) := by
  intro h; rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; norm_num at hk_norm

/-- Direct derivation of the Appendix asymptotic hierarchy (Eqs. (A6)–(A11)) from the unrescaled
linearized incompressible Navier–Stokes normal-mode system (`IsINSENormalMode`, Eqs. (2.2), (2.6))
under Eq. (A1) and the two-scale expansion Eq. (A5) as `ε → 0⁺`. -/
theorem isAppendixAsymptoticHierarchy_of_iNSE (caseIV : Bool)
    {α σ kx_hat ky_hat Ra_hat₀ : ℝ}
    (hα : ¬caseIV → 0 < α)
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    {k_perp Ra_hat : ℝ → ℝ}
    (hk_lim : Tendsto (fun ε ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0))
      (nhds (if caseIV then 0 else α)))
    {u_check v_check w p_check θ_check : ℝ → ℝ → ℂ}
    {u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ}
    (hdiff : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      Differentiable ℝ (u_check ε) ∧ Differentiable ℝ (deriv (u_check ε)) ∧
      Differentiable ℝ (v_check ε) ∧ Differentiable ℝ (deriv (v_check ε)) ∧
      Differentiable ℝ (p_check ε) ∧
      Differentiable ℝ (θ_check ε) ∧ Differentiable ℝ (deriv (θ_check ε)))
    (hinse : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < k_perp ε ∧
      let c_uvp := k_perp ε ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
      let c_θ := if caseIV then ε ^ (-2 : ℤ) else k_perp ε ^ (-2 : ℤ)
      let Ra_tilde :=
        if caseIV then ε ^ ((3 : ℝ) / 2) * k_perp ε ^ (-2 : ℤ) * Ra_hat ε
        else ε ^ (-(1 : ℝ) / 2) * Ra_hat ε
      IsINSENormalMode ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) Ra_tilde
        (fun Z ↦ (c_uvp : ℂ) * u_check ε Z) (fun Z ↦ (c_uvp : ℂ) * v_check ε Z) (w ε)
        (fun Z ↦ (c_uvp : ℂ) * p_check ε Z) (fun Z ↦ (c_θ : ℂ) * θ_check ε Z))
    (hexp : IsAppendixTwoScaleExpansion k_perp Ra_hat u_check v_check w p_check θ_check
      Ra_hat₀ u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀) :
    IsAppendixAsymptoticHierarchy caseIV α σ kx_hat ky_hat Ra_hat₀
      u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ := by
  have hk_hat_ne := prod_ne_zero_of_sq_add_sq_eq_one hk_norm
  have hres : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < k_perp ε ∧
      IsRescaledINSENormalMode caseIV ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) (Ra_hat ε)
        (u_check ε) (v_check ε) (w ε) (p_check ε) (θ_check ε) := by
    filter_upwards [self_mem_nhdsWithin, hdiff, hinse] with ε hε hd ⟨hkpos, hmode⟩
    have hk_ne : (k_perp ε * kx_hat, k_perp ε * ky_hat) ≠ (0, 0) := fun h ↦ by
      rw [Prod.ext_iff] at h
      exact hk_hat_ne (Prod.ext ((mul_eq_zero.mp h.1).resolve_left hkpos.ne')
        ((mul_eq_zero.mp h.2).resolve_left hkpos.ne'))
    have hweq : horizontalWavenumber (k_perp ε * kx_hat) (k_perp ε * ky_hat) = k_perp ε := by
      rw [horizontalWavenumber_apply, show (k_perp ε * kx_hat) ^ 2 + (k_perp ε * ky_hat) ^ 2 =
        (k_perp ε) ^ 2 by linear_combination (k_perp ε) ^ 2 * hk_norm, Real.sqrt_sq hkpos.le]
    have hiff := isINSENormalMode_iff_rescaled caseIV (σ := σ) (Ra_hat := Ra_hat ε) (w := w ε)
      (mem_Ioi.mp hε) hk_ne hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2.1 hd.2.2.2.2.2.2
    dsimp only at hiff; rw [hweq] at hiff
    exact ⟨hkpos, hiff.mp hmode⟩
  exact isAppendixAsymptoticHierarchy_of_rescaled caseIV hα hk_norm hk_lim hres hexp

/-- Derivation of the CQG Case (iii) (`k_⊥ ^ 2 ~ ε ^ 2`) interior ODE system (Eq. (3.12a–c))
with geostrophic streamfunction `ψ_check₀ = p₀` from the Appendix asymptotic hierarchy
(Eqs. (A6)–(A11)). -/
theorem appendix_recovers_case3_ode_of_hierarchy {α σ kx_hat ky_hat Ra_hat₀ : ℝ}
    (hk : (kx_hat, ky_hat) ≠ (0, 0))
    {u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ}
    (hhier : IsAppendixAsymptoticHierarchy false α σ kx_hat ky_hat Ra_hat₀
      u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀) :
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      u₀_hat Z = -(Complex.I * (ky_hat : ℂ)) * p₀ Z ∧
      v₀_hat Z = (Complex.I * (kx_hat : ℂ)) * p₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      -w₀ Z = ((1 / σ : ℝ) : ℂ) *
        (((α ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) := by
  rw [isAppendixAsymptoticHierarchy_def] at hhier
  obtain ⟨h0, h1, htemp, hbuoy⟩ := hhier
  refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_, hbuoy, fun Z hZ ↦ ?_⟩
  · obtain ⟨ψ₀, hp0, hu0, hv0⟩ := (appendix_leading_order_streamfunction hk).mp (h0 Z hZ)
    rw [hp0]; exact ⟨hu0, hv0⟩
  · exact appendix_first_order_solvability hk (h1 Z hZ).1 (h1 Z hZ).2.1 (h1 Z hZ).2.2
  · have hT := htemp Z hZ; simp only [Bool.false_eq_true, ↓reduceIte] at hT
    rw [neg_eq_iff_eq_neg]; exact (eq_neg_of_add_eq_zero_left hT.symm).trans (by simp)

/-- Derivation of the CQG Case (iv) (`k_⊥ ^ 2 ≲ ε ^ 2`) interior ODE system (Eq. (3.16a–c))
with geostrophic streamfunction `ψ_check₀ = p₀` from the Appendix asymptotic hierarchy
(Eqs. (A6)–(A11)). -/
theorem appendix_recovers_case4_ode_of_hierarchy {α σ kx_hat ky_hat Ra_hat₀ : ℝ}
    (hk : (kx_hat, ky_hat) ≠ (0, 0))
    {u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ}
    (hhier : IsAppendixAsymptoticHierarchy true α σ kx_hat ky_hat Ra_hat₀
      u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀) :
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      u₀_hat Z = -(Complex.I * (ky_hat : ℂ)) * p₀ Z ∧
      v₀_hat Z = (Complex.I * (kx_hat : ℂ)) * p₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = ((1 / σ : ℝ) : ℂ) * deriv (deriv θ_check₀) Z) := by
  rw [isAppendixAsymptoticHierarchy_def] at hhier
  obtain ⟨h0, h1, htemp, hbuoy⟩ := hhier
  refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_, hbuoy, fun Z hZ ↦ ?_⟩
  · obtain ⟨ψ₀, hp0, hu0, hv0⟩ := (appendix_leading_order_streamfunction hk).mp (h0 Z hZ)
    rw [hp0]; exact ⟨hu0, hv0⟩
  · exact appendix_first_order_solvability hk (h1 Z hZ).1 (h1 Z hZ).2.1 (h1 Z hZ).2.2
  · have hT := htemp Z hZ; simp only [↓reduceIte] at hT
    rw [neg_eq_iff_eq_neg]; exact (eq_neg_of_add_eq_zero_left hT.symm).trans (by simp)

/-- End-to-end derivation of the CQG Case (iii) (`k_⊥ / ε → α > 0`) interior ODE system
(Eq. (3.12a–c)) with geostrophic streamfunction `ψ_check₀ = p₀` directly from the linearized
incompressible Navier–Stokes normal-mode system (`IsINSENormalMode`, Eqs. (2.2), (2.6)) via
rescaling (Eq. (A1)) and the two-scale asymptotic expansion (Eq. (A5)) (Appendix, Eqs.
(A1)–(A11)). -/
theorem appendix_recovers_case3_ode {α σ kx_hat ky_hat Ra_hat₀ : ℝ}
    (hα : 0 < α) (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    {k_perp Ra_hat : ℝ → ℝ}
    (hk_lim : Tendsto (fun ε ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds α))
    {u_check v_check w p_check θ_check : ℝ → ℝ → ℂ}
    {u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ}
    (hdiff : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      Differentiable ℝ (u_check ε) ∧ Differentiable ℝ (deriv (u_check ε)) ∧
      Differentiable ℝ (v_check ε) ∧ Differentiable ℝ (deriv (v_check ε)) ∧
      Differentiable ℝ (p_check ε) ∧
      Differentiable ℝ (θ_check ε) ∧ Differentiable ℝ (deriv (θ_check ε)))
    (hinse : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < k_perp ε ∧
      let c_uvp := k_perp ε ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
      let c_θ := k_perp ε ^ (-2 : ℤ)
      let Ra_tilde := ε ^ (-(1 : ℝ) / 2) * Ra_hat ε
      IsINSENormalMode ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) Ra_tilde
        (fun Z ↦ (c_uvp : ℂ) * u_check ε Z) (fun Z ↦ (c_uvp : ℂ) * v_check ε Z) (w ε)
        (fun Z ↦ (c_uvp : ℂ) * p_check ε Z) (fun Z ↦ (c_θ : ℂ) * θ_check ε Z))
    (hexp : IsAppendixTwoScaleExpansion k_perp Ra_hat u_check v_check w p_check θ_check
      Ra_hat₀ u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀) :
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      u₀_hat Z = -(Complex.I * (ky_hat : ℂ)) * p₀ Z ∧
      v₀_hat Z = (Complex.I * (kx_hat : ℂ)) * p₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      -w₀ Z = ((1 / σ : ℝ) : ℂ) *
        (((α ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) :=
  appendix_recovers_case3_ode_of_hierarchy (prod_ne_zero_of_sq_add_sq_eq_one hk_norm)
    (isAppendixAsymptoticHierarchy_of_iNSE false (fun _ ↦ hα) hk_norm hk_lim hdiff
      (by simpa using hinse) hexp)

/-- End-to-end derivation of the CQG Case (iv) (`k_⊥ / ε → 0`) interior ODE system
(Eq. (3.16a–c)) with geostrophic streamfunction `ψ_check₀ = p₀` directly from the linearized
incompressible Navier–Stokes normal-mode system (`IsINSENormalMode`, Eqs. (2.2), (2.6)) via
rescaling (Eq. (A1)) and the two-scale asymptotic expansion (Eq. (A5)), dropping horizontal
thermal diffusion as subdominant after rescaling (Appendix, Eqs. (A1)–(A11)). -/
theorem appendix_recovers_case4_ode {σ kx_hat ky_hat Ra_hat₀ : ℝ}
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    {k_perp Ra_hat : ℝ → ℝ}
    (hk_lim : Tendsto (fun ε ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {u_check v_check w p_check θ_check : ℝ → ℝ → ℂ}
    {u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ}
    (hdiff : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      Differentiable ℝ (u_check ε) ∧ Differentiable ℝ (deriv (u_check ε)) ∧
      Differentiable ℝ (v_check ε) ∧ Differentiable ℝ (deriv (v_check ε)) ∧
      Differentiable ℝ (p_check ε) ∧
      Differentiable ℝ (θ_check ε) ∧ Differentiable ℝ (deriv (θ_check ε)))
    (hinse : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < k_perp ε ∧
      let c_uvp := k_perp ε ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
      let c_θ := ε ^ (-2 : ℤ)
      let Ra_tilde := ε ^ ((3 : ℝ) / 2) * k_perp ε ^ (-2 : ℤ) * Ra_hat ε
      IsINSENormalMode ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) Ra_tilde
        (fun Z ↦ (c_uvp : ℂ) * u_check ε Z) (fun Z ↦ (c_uvp : ℂ) * v_check ε Z) (w ε)
        (fun Z ↦ (c_uvp : ℂ) * p_check ε Z) (fun Z ↦ (c_θ : ℂ) * θ_check ε Z))
    (hexp : IsAppendixTwoScaleExpansion k_perp Ra_hat u_check v_check w p_check θ_check
      Ra_hat₀ u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀) :
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      u₀_hat Z = -(Complex.I * (ky_hat : ℂ)) * p₀ Z ∧
      v₀_hat Z = (Complex.I * (kx_hat : ℂ)) * p₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = ((1 / σ : ℝ) : ℂ) * deriv (deriv θ_check₀) Z) :=
  appendix_recovers_case4_ode_of_hierarchy (prod_ne_zero_of_sq_add_sq_eq_one hk_norm)
    (isAppendixAsymptoticHierarchy_of_iNSE (α := 1) true (by simp) hk_norm hk_lim hdiff
      (by simpa using hinse) hexp)

private lemma deriv_complex_re {f : ℝ → ℂ} {Z : ℝ} (hf : DifferentiableAt ℝ f Z) :
    deriv (fun t ↦ (f t).re) Z = (deriv f Z).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt Z hf.hasDerivAt).deriv

private lemma deriv2_complex_re {f : ℝ → ℂ} {Z : ℝ} (hZ : Z ∈ Ioo (0 : ℝ) 1)
    (hf1 : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hf2 : DifferentiableAt ℝ (deriv f) Z) :
    deriv (deriv (fun s ↦ (f s).re)) Z = (deriv (deriv f) Z).re := by
  have hd1 : ∀ᶠ t in nhds Z, deriv (fun s ↦ (f s).re) t = (deriv f t).re := by
    filter_upwards [isOpen_Ioo.mem_nhds hZ] with t ht; exact deriv_complex_re (hf1 t ht)
  rw [Filter.EventuallyEq.deriv_eq hd1, deriv_complex_re hf2]

/-- Real-part interior ODE connection for Case (iii): the real parts
`(re ∘ w₀, re ∘ p₀, re ∘ θ_check₀)` of the leading-order fields recovered from the iNSE Appendix
hierarchy satisfy the exact real interior ODE clauses of `IsCase3Mode` (Eq. (3.12a–c)) when
`k_perp / ε = α` and `ε ^ (1 / 2) * Ra₀ = Ra_hat₀`. -/
theorem appendix_recovers_case3_real_interior_ode {ε σ k_perp Ra₀ Ra_hat₀ : ℝ}
    (hε : 0 < ε) (hk : 0 < k_perp) (hRa_eq : ε ^ ((1 : ℝ) / 2) * Ra₀ = Ra_hat₀)
    {w₀ p₀ θ_check₀ : ℝ → ℂ}
    (hw_diff : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ w₀ Z)
    (hp_diff : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ p₀ Z)
    (hθ1 : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ θ_check₀ Z)
    (hθ2 : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv θ_check₀) Z)
    (hdw : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0)
    (hbuoy : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z)
    (htemp : ∀ Z ∈ Ioo (0 : ℝ) 1,
      -w₀ Z = ((1 / σ : ℝ) : ℂ) *
        ((((k_perp / ε) ^ (-2 : ℤ) : ℝ) : ℂ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) :
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv (fun t ↦ (w₀ t).re) Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      deriv (fun t ↦ (p₀ t).re) Z = ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * (θ_check₀ Z).re) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      -(w₀ Z).re = (1 / σ) *
        (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv (fun t ↦ (θ_check₀ t).re)) Z -
          (θ_check₀ Z).re)) := by
  refine ⟨fun Z hZ ↦ by rw [deriv_complex_re (hw_diff Z hZ), hdw Z hZ, Complex.zero_re],
    fun Z hZ ↦ by rw [deriv_complex_re (hp_diff Z hZ), hbuoy Z hZ, hRa_eq]; simp, fun Z hZ ↦ ?_⟩
  have hre := congrArg Complex.re (htemp Z hZ)
  have hratio : (k_perp / ε) ^ (-2 : ℤ) = ε ^ 2 * k_perp ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast,
      div_pow, inv_div]; field_simp [hε.ne', hk.ne']
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re, hratio] at hre
  rw [deriv2_complex_re hZ hθ1 (hθ2 Z hZ), ← hre]

/-- Real-part interior ODE connection for Case (iv): the real parts
`(re ∘ w₀, re ∘ p₀, re ∘ θ_check₀)` of the leading-order fields recovered from the iNSE Appendix
hierarchy satisfy the exact real interior ODE clauses of `IsCase4Mode` (Eq. (3.16a–c)) when
`(k_perp ^ 2 / ε ^ (3 / 2)) * Ra₀ = Ra_hat₀`. -/
theorem appendix_recovers_case4_real_interior_ode {ε σ k_perp Ra₀ Ra_hat₀ : ℝ}
    (hRa_eq : k_perp ^ 2 / ε ^ ((3 : ℝ) / 2) * Ra₀ = Ra_hat₀)
    {w₀ p₀ θ_check₀ : ℝ → ℂ}
    (hw_diff : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ w₀ Z)
    (hp_diff : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ p₀ Z)
    (hθ1 : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ θ_check₀ Z)
    (hθ2 : ∀ Z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv θ_check₀) Z)
    (hdw : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0)
    (hbuoy : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = ((Ra_hat₀ / σ : ℝ) : ℂ) * θ_check₀ Z)
    (htemp : ∀ Z ∈ Ioo (0 : ℝ) 1,
      -w₀ Z = ((1 / σ : ℝ) : ℂ) * deriv (deriv θ_check₀) Z) :
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv (fun t ↦ (w₀ t).re) Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      deriv (fun t ↦ (p₀ t).re) Z = ((k_perp ^ 2 / ε ^ ((3 : ℝ) / 2) * Ra₀) / σ) *
        (θ_check₀ Z).re) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      -(w₀ Z).re = (1 / σ) * deriv (deriv (fun t ↦ (θ_check₀ t).re)) Z) := by
  refine ⟨fun Z hZ ↦ by rw [deriv_complex_re (hw_diff Z hZ), hdw Z hZ, Complex.zero_re],
    fun Z hZ ↦ by rw [deriv_complex_re (hp_diff Z hZ), hbuoy Z hZ, hRa_eq]; simp, fun Z hZ ↦ ?_⟩
  have hre := congrArg Complex.re (htemp Z hZ)
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  rw [deriv2_complex_re hZ hθ1 (hθ2 Z hZ), ← hre]

/-- Any continuous, interior-differentiable leading-order vertical velocity `w₀` obtained from
the iNSE normal-mode system via the Appendix two-scale expansion (Cases (iii) or (iv)) is
constant across the fluid layer `Z ∈ [0, 1]` (Appendix, Eq. (A9); Section 3.3–3.4,
Eqs. (3.12a), (3.16a)). -/
theorem appendix_vertical_velocity_const_on_Icc (caseIV : Bool)
    {α σ kx_hat ky_hat Ra_hat₀ : ℝ}
    (hα : ¬caseIV → 0 < α)
    (hk_norm : kx_hat ^ 2 + ky_hat ^ 2 = 1)
    {k_perp Ra_hat : ℝ → ℝ}
    (hk_lim : Tendsto (fun ε ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0))
      (nhds (if caseIV then 0 else α)))
    {u_check v_check w p_check θ_check : ℝ → ℝ → ℂ}
    {u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1))
    (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hdiff : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      Differentiable ℝ (u_check ε) ∧ Differentiable ℝ (deriv (u_check ε)) ∧
      Differentiable ℝ (v_check ε) ∧ Differentiable ℝ (deriv (v_check ε)) ∧
      Differentiable ℝ (p_check ε) ∧
      Differentiable ℝ (θ_check ε) ∧ Differentiable ℝ (deriv (θ_check ε)))
    (hinse : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < k_perp ε ∧
      let c_uvp := k_perp ε ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
      let c_θ := if caseIV then ε ^ (-2 : ℤ) else k_perp ε ^ (-2 : ℤ)
      let Ra_tilde :=
        if caseIV then ε ^ ((3 : ℝ) / 2) * k_perp ε ^ (-2 : ℤ) * Ra_hat ε
        else ε ^ (-(1 : ℝ) / 2) * Ra_hat ε
      IsINSENormalMode ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) Ra_tilde
        (fun Z ↦ (c_uvp : ℂ) * u_check ε Z) (fun Z ↦ (c_uvp : ℂ) * v_check ε Z) (w ε)
        (fun Z ↦ (c_uvp : ℂ) * p_check ε Z) (fun Z ↦ (c_θ : ℂ) * θ_check ε Z))
    (hexp : IsAppendixTwoScaleExpansion k_perp Ra_hat u_check v_check w p_check θ_check
      Ra_hat₀ u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀) :
    ∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = w₀ 0 := by
  have hk_hat_ne := prod_ne_zero_of_sq_add_sq_eq_one hk_norm
  have hhier := isAppendixAsymptoticHierarchy_of_iNSE caseIV hα hk_norm hk_lim hdiff hinse hexp
  have hdw : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0 := by
    cases caseIV
    · exact (appendix_recovers_case3_ode_of_hierarchy hk_hat_ne hhier).2.1
    · exact (appendix_recovers_case4_ode_of_hierarchy hk_hat_ne hhier).2.1
  have hclm : ∀ L : ℂ →L[ℝ] ℝ, ∀ Z ∈ Icc (0 : ℝ) 1, L (w₀ Z) = L (w₀ 0) := fun L ↦
    eq_const_of_deriv_eq_zero_on_Icc (L.continuous.comp_continuousOn hw_cont)
      (fun Z hZ ↦ (L.differentiableAt.comp Z
        (hw_diff.differentiableAt (isOpen_Ioo.mem_nhds hZ))).differentiableWithinAt)
      (fun Z hZ ↦ by
        rw [show (fun Z ↦ L (w₀ Z)) = ⇑L ∘ w₀ from rfl, (L.hasFDerivAt.comp_hasDerivAt Z
          (hw_diff.differentiableAt (isOpen_Ioo.mem_nhds hZ)).hasDerivAt).deriv,
          hdw Z hZ, map_zero])
  exact fun Z hZ ↦ Complex.ext (hclm Complex.reCLM Z hZ) (hclm Complex.imCLM Z hZ)

end Papers.arxiv_2501_01543

end
