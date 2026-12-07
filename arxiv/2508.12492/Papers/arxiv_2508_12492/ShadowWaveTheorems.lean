module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.ShadowWaveMomentum

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Repaired Viscous and Inviscid Shadow Wave Collapse Theorems

Formalizes the main shadow wave approximation and distributional collapse theorems in Section 2
of Nedeljkov and Ružičić (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines
449–552), together with their exact repaired hypotheses and sharp distributional boundaries:

1. **Asymptotic combinators and weak residual reduction lemmas**:
   - `isLocallyUniformlyBigO_mul_half_of_sq`: square-root-free interpolation proving
     `ρ₁(ε t, t) u₁(ε t, t) = O(ε^(-3/2))` from `ρ₁(ε t, t) = O(ε⁻²)` and
     `ρ₁(ε t, t) u₁(ε t, t)² = O(ε⁻¹)`.
   - `thm_sdw_momentum_weak_bounds`: shows that under `\label{assum3}` (`ρ₁ = O(ε⁻²)`,
     `u₁ = O(1)`), `\label{assum4}` (`cVisc ≠ 0 → ρ₁ ∂_r u₁ = O(ε⁻²)`), and
     `2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0`, all exterior momentum fluxes are `O(ε)` without
     requiring `\label{fake_u_1}` (`u₁² ≈ t ∂_r u₁`), due to `∫_{S²} θ_i = 0` dipole cancellation.
2. **Repaired viscous shadow wave theorems (`cVisc : ℝ`)**:
   - `thm_sdw_repaired_weak_bounds`: full `O(ε)` approximate weak solution theorem for general
     `cVisc, A : ℝ`, general core–outer mass coupling `L(t)` with `(t/3) α' + α + L = 0`, and
     momentum core condition `2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0`.
   - `thm_sdw_repaired` and `thm_sdw_radSys`: repaired `\label{thm:sdw}` under `\label{assum5}`
     (`u₁ = O(ε)`, `∂_r u₁ = O(1)`), `\label{assum6}` (`ρ₁ = O(ε⁻¹)`), constant core mass
     `(t / 3) α'(t) + α(t) = 0`, and `2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0` (`cVisc = 2` for
     `radSys_A`).
   - `thm_sdw_distributional_of_assum56`: shows that for all `1 < ν` (including `1 < ν < 2` with
     `cVisc ≠ 0` and `β ≠ 0`), mass is `O(ε)` and momentum converges distributionally (`o(1)`).
3. **Repaired inviscid Euler–Poisson shadow wave theorems (`cVisc = 0`)**:
   - `thm_sdw0_general`, `thm_sdw0_repaired`, and `thm_sdw0_distributional`: full `O(ε)` mass and
     momentum theorems when `ρ₁ u₁ = O(ε⁻¹)` (or `ε² ρ₁ u₁ - L = O(ε)`), plus distributional
     `O(ε^(1/2))` mass and `O(ε)` momentum convergence under the paper's exact condition
     `\label{novisc_cd}` (`ρ₁ u₁² = O(ε⁻¹)`) combined with `ρ₁ = O(ε⁻²)`.

## Main declarations

- `Papers.arxiv_2508_12492.isLocallyUniformlyBigO_mul_half_of_sq`
- `Papers.arxiv_2508_12492.thm_sdw_momentum_weak_bounds`
- `Papers.arxiv_2508_12492.thm_sdw_repaired_weak_bounds`
- `Papers.arxiv_2508_12492.thm_sdw_repaired`
- `Papers.arxiv_2508_12492.thm_sdw_radSys`
- `Papers.arxiv_2508_12492.thm_sdw_distributional_of_assum56`
- `Papers.arxiv_2508_12492.thm_sdw0_general`
- `Papers.arxiv_2508_12492.thm_sdw0_repaired`
- `Papers.arxiv_2508_12492.thm_sdw0_distributional`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 2:
- Momentum dipole gain (`\label{assum3}`, eliminating `\label{fake_u_1}`):
  `thm_sdw_momentum_weak_bounds`.
- Viscous shadow wave theorem:
  `thm_sdw_repaired_weak_bounds`, `thm_sdw_repaired`, `thm_sdw_radSys`,
  `thm_sdw_distributional_of_assum56`.
- Inviscid Euler–Poisson shadow wave theorem:
  `thm_sdw0_general`, `thm_sdw0_repaired`, `thm_sdw0_distributional`.

## Formalization Notes

- In `\label{thm:sdw}` (`Gravitational_collapse_HE_v2.tex` lines 489–492) and `\label{thm:sdw0}`
  (lines 542–545), the `ν = 1` core mass ODE `(t/3) α'(t) + α(t)(1 - β(t)) = 0` omits the
  non-zero divergence `div(u_ε(t) ω(x)) = (2 / ‖x‖) u_ε(t)`; the true asymptotic mass law is
  `(t / 3) α'(t) + α(t) = 0` for all `ν ≥ 1`.
- In `\label{thm:sdw}` (lines 486, 493–500), the core viscous stress `S_ε` contributes
  `(4 π / 3) cVisc ε^(ν - 1) ∫_a^b t³ α(t) β(t) ∂_{x_i} φ(0, t) dt`, so `O(ε)` momentum
  convergence (`IsApproxWeakSol`) fails at `ν = 1` when `cVisc ≠ 0` and `β ≠ 0` and requires
  `2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0` (while `1 < ν` still yields distributional `o(1)`
  convergence).
- In `\label{thm:sdw0}` (lines 546–550), `\label{novisc_cd}` (`ρ₁ u₁² = O(ε⁻¹)`) with
  `ρ₁ = O(ε⁻²)` yields `ρ₁ u₁ = O(ε^(-3/2))`, giving `O(ε^(1/2))` distributional convergence for
  mass (`thm_sdw0_distributional`), whereas the `O(ε)` rate in `IsApproxWeakSol` additionally uses
  `ρ₁ u₁ = O(ε⁻¹)` (`thm_sdw0_repaired`).
-/

namespace Papers.arxiv_2508_12492

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Asymptotics
open scoped Real ENNReal Distributions

/-! ### 1. Asymptotic Combinators and Residual Bounds -/

section Helpers

private lemma isLocallyUniformlyBigO_zero (w : ℝ → ℝ) :
    IsLocallyUniformlyBigO (fun _ _ ↦ (0 : ℝ)) w := by
  intro a b _ _
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun eps _ _ _ ↦ ?_⟩
  rw [abs_zero]
  exact mul_nonneg zero_le_one (abs_nonneg (w eps))

private lemma isLocallyUniformlyBigO_const_mul {g : ℝ → ℝ → ℝ} {w : ℝ → ℝ} (c : ℝ)
    (hg : IsLocallyUniformlyBigO g w) :
    IsLocallyUniformlyBigO (fun eps t ↦ c * g eps t) w := by
  intro a b ha hab
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hg a b ha hab
  refine ⟨|c| * C + 1, by positivity, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
  have h1 := hbd eps heps t ht
  rw [abs_mul]
  calc |c| * |g eps t| ≤ |c| * (C * |w eps|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = (|c| * C) * |w eps| := by ring
    _ ≤ (|c| * C + 1) * |w eps| := by gcongr; linarith

private lemma isLocallyUniformlyBigO_add {g₁ g₂ : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hg₁ : IsLocallyUniformlyBigO g₁ w) (hg₂ : IsLocallyUniformlyBigO g₂ w) :
    IsLocallyUniformlyBigO (fun eps t ↦ g₁ eps t + g₂ eps t) w := by
  intro a b ha hab
  obtain ⟨C₁, hC₁, ε₁, hε₁, hbd₁⟩ := hg₁ a b ha hab
  obtain ⟨C₂, hC₂, ε₂, hε₂, hbd₂⟩ := hg₂ a b ha hab
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun eps heps t ht ↦ ?_⟩
  have h1 := hbd₁ eps ⟨heps.1, lt_of_lt_of_le heps.2 (min_le_left _ _)⟩ t ht
  have h2 := hbd₂ eps ⟨heps.1, lt_of_lt_of_le heps.2 (min_le_right _ _)⟩ t ht
  calc |g₁ eps t + g₂ eps t| ≤ |g₁ eps t| + |g₂ eps t| := abs_add_le _ _
    _ ≤ C₁ * |w eps| + C₂ * |w eps| := add_le_add h1 h2
    _ = (C₁ + C₂) * |w eps| := by ring

private lemma isLocallyUniformlyBigO_sub {g₁ g₂ : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hg₁ : IsLocallyUniformlyBigO g₁ w) (hg₂ : IsLocallyUniformlyBigO g₂ w) :
    IsLocallyUniformlyBigO (fun eps t ↦ g₁ eps t - g₂ eps t) w := by
  have heq : (fun eps t ↦ g₁ eps t - g₂ eps t) =
      fun eps t ↦ g₁ eps t + (-1 : ℝ) * g₂ eps t := by
    ext eps t; ring
  rw [heq]
  exact isLocallyUniformlyBigO_add hg₁ (isLocallyUniformlyBigO_const_mul (-1) hg₂)

private lemma isLocallyUniformlyBigO_continuous_mul {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Ioi 0)) (hg : IsLocallyUniformlyBigO g w) :
    IsLocallyUniformlyBigO (fun eps t ↦ p t * g eps t) w := by
  intro a b ha hab
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  obtain ⟨Mp_raw, hMp_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hp.mono hIcc_sub)
  let Mp := max Mp_raw 1
  have hMp : 0 < Mp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hg a b ha hab
  refine ⟨Mp * C, mul_pos hMp hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
  have hp_t : |p t| ≤ Mp := (Real.norm_eq_abs _ ▸ hMp_raw t ht).trans (le_max_left _ _)
  rw [abs_mul]
  calc |p t| * |g eps t| ≤ Mp * (C * |w eps|) :=
        mul_le_mul hp_t (hbd eps heps t ht) (abs_nonneg _) hMp.le
    _ = (Mp * C) * |w eps| := by ring

private lemma isLocallyUniformlyBigO_id_mul_rpow {g : ℝ → ℝ → ℝ} {p : ℝ}
    (hg : IsLocallyUniformlyBigO g (fun eps ↦ eps ^ p)) :
    IsLocallyUniformlyBigO (fun eps t ↦ eps * g eps t) (fun eps ↦ eps ^ (p + 1)) := by
  intro a b ha hab
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hg a b ha hab
  refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
  have heps_pos : 0 < eps := heps.1
  have h1 := hbd eps heps t ht
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos p)] at h1
  rw [abs_mul, abs_of_pos heps_pos, abs_of_pos (Real.rpow_pos_of_pos heps_pos (p + 1)),
    Real.rpow_add heps_pos, Real.rpow_one]
  calc eps * |g eps t| ≤ eps * (C * eps ^ p) := mul_le_mul_of_nonneg_left h1 heps_pos.le
    _ = C * (eps ^ p * eps) := by ring

private lemma isLocallyUniformlyBigO_rpow_two_mul_rpow {g : ℝ → ℝ → ℝ} {p : ℝ}
    (hg : IsLocallyUniformlyBigO g (fun eps ↦ eps ^ p)) :
    IsLocallyUniformlyBigO (fun eps t ↦ eps ^ 2 * g eps t) (fun eps ↦ eps ^ (p + 2)) := by
  intro a b ha hab
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hg a b ha hab
  refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
  have heps_pos : 0 < eps := heps.1
  have h1 := hbd eps heps t ht
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos p)] at h1
  rw [abs_mul, abs_of_pos (pow_pos heps_pos 2),
    abs_of_pos (Real.rpow_pos_of_pos heps_pos (p + 2)), Real.rpow_add heps_pos,
    Real.rpow_two]
  calc eps ^ 2 * |g eps t| ≤ eps ^ 2 * (C * eps ^ p) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg eps)
    _ = C * (eps ^ p * eps ^ 2) := by ring

private lemma isLocallyUniformlyBigO_rpow_zero_of_one {g : ℝ → ℝ → ℝ}
    (hg : IsLocallyUniformlyBigO g (fun _ ↦ (1 : ℝ))) :
    IsLocallyUniformlyBigO g (fun eps ↦ eps ^ (0 : ℝ)) := by
  intro a b ha hab
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hg a b ha hab
  refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
  simpa [Real.rpow_zero] using hbd eps heps t ht

private lemma isLocallyUniformlyBigO_id_of_rpow_one {g : ℝ → ℝ → ℝ}
    (hg : IsLocallyUniformlyBigO g (fun eps ↦ eps ^ (1 : ℝ))) :
    IsLocallyUniformlyBigO g id := by
  intro a b ha hab
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hg a b ha hab
  refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
  simpa [Real.rpow_one] using hbd eps heps t ht

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun eps : ℝ ↦ eps ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ hδ ↦ ?_
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ) zero_lt_one
  refine ⟨η ^ p⁻¹, Real.rpow_pos_of_pos hη_pos _, fun eps heps_pos heps_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos] at heps_lt
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos heps_pos p)]
  have h1 : eps ^ p < (η ^ p⁻¹) ^ p := Real.rpow_lt_rpow heps_pos.le heps_lt hp
  rw [Real.rpow_inv_rpow hη_pos.le hp.ne'] at h1
  exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (by linarith))

private lemma tendsto_of_sub_isBigO_id {f g : ℝ → ℝ}
    (hsub : (fun eps ↦ f eps - g eps) =O[𝓝[>] (0 : ℝ)] id)
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub_t : Tendsto (fun eps ↦ f eps - g eps) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hsub.trans_tendsto hid
  have heq : f = fun eps ↦ (f eps - g eps) + g eps :=
    funext fun eps ↦ (sub_add_cancel (f eps) (g eps)).symm
  rw [heq]
  simpa using hsub_t.add hg

/-- Square-root-free interpolation transfer: if `ρ₁(ε t, t) = O(ε⁻²)` and
`ρ₁(ε t, t) u₁(ε t, t)² = O(ε⁻¹)` locally uniformly on compact subsets of `(0, ∞)`, then
`ρ₁(ε t, t) u₁(ε t, t) = O(ε^(-3/2))`. -/
theorem isLocallyUniformlyBigO_mul_half_of_sq {ρ1 u1 : ℝ → ℝ → ℝ}
    (hρ : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hρu2 : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
      (fun eps ↦ eps ^ (-1 : ℝ))) :
    IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (-3 / 2 : ℝ)) := by
  intro a b ha hab
  obtain ⟨C₁, hC₁, ε₁, hε₁, hbd₁⟩ := hρ a b ha hab
  obtain ⟨C₂, hC₂, ε₂, hε₂, hbd₂⟩ := hρu2 a b ha hab
  let M : ℝ := max C₁ C₂
  have hM : 0 < M := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨M, hM, min ε₁ ε₂, lt_min hε₁ hε₂, fun eps heps t ht ↦ ?_⟩
  have heps_pos : 0 < eps := heps.1
  have h1 := hbd₁ eps ⟨heps_pos, lt_of_lt_of_le heps.2 (min_le_left _ _)⟩ t ht
  have h2 := hbd₂ eps ⟨heps_pos, lt_of_lt_of_le heps.2 (min_le_right _ _)⟩ t ht
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-2))] at h1
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-1))] at h2
  have h1' : |ρ1 (eps * t) t| ≤ M * eps ^ (-2 : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_pos_of_pos heps_pos (-2)).le)
  have h2' : |ρ1 (eps * t) t * u1 (eps * t) t ^ 2| ≤ M * eps ^ (-1 : ℝ) :=
    h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_pos_of_pos heps_pos (-1)).le)
  have hpow1 : eps ^ (-2 : ℝ) * eps ^ (-1 : ℝ) = eps ^ (-3 : ℝ) := by
    rw [← Real.rpow_add heps_pos]; norm_num
  have hpow2 : (eps ^ (-3 / 2 : ℝ)) ^ 2 = eps ^ (-3 : ℝ) := by
    rw [sq, ← Real.rpow_add heps_pos]; norm_num
  have hsq : |ρ1 (eps * t) t * u1 (eps * t) t| ^ 2 ≤ (M * eps ^ (-3 / 2 : ℝ)) ^ 2 := by
    calc |ρ1 (eps * t) t * u1 (eps * t) t| ^ 2
        = |ρ1 (eps * t) t| * |ρ1 (eps * t) t * u1 (eps * t) t ^ 2| := by
          rw [sq_abs, mul_pow, abs_mul, abs_of_nonneg (sq_nonneg (u1 (eps * t) t)), ← mul_assoc,
            ← sq, sq_abs]
      _ ≤ (M * eps ^ (-2 : ℝ)) * (M * eps ^ (-1 : ℝ)) :=
          mul_le_mul h1' h2' (abs_nonneg _)
            (mul_nonneg hM.le (Real.rpow_pos_of_pos heps_pos (-2)).le)
      _ = M ^ 2 * (eps ^ (-2 : ℝ) * eps ^ (-1 : ℝ)) := by ring
      _ = M ^ 2 * (eps ^ (-3 / 2 : ℝ)) ^ 2 := by rw [hpow1, hpow2]
      _ = (M * eps ^ (-3 / 2 : ℝ)) ^ 2 := by ring
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-3 / 2 : ℝ))]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg hM.le (Real.rpow_pos_of_pos heps_pos (-3 / 2 : ℝ)).le) hsq

private lemma abs_fderiv_single_le {M₁ : ℝ} (φ : 𝓓(spacetimeDomain, ℝ))
    (hdφ_bd : ∀ p, ‖fderiv ℝ φ p‖ ≤ M₁) (i : Fin 3) (t : ℝ) :
    |fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)| ≤ M₁ := by
  have hs1 :
      ‖((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))‖ = 1 := by
    simp [Prod.norm_mk, PiLp.norm_single]
  calc |fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)|
      ≤ ‖fderiv ℝ φ (0, t)‖ *
          ‖((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))‖ :=
        Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
    _ ≤ M₁ * 1 := by rw [hs1]; exact mul_le_mul_of_nonneg_right (hdφ_bd (0, t)) zero_le_one
    _ = M₁ := mul_one _

private lemma abs_integral_G_fderiv_le {G : ℝ → ℝ → ℝ} {p C M₁ eps a b : ℝ}
    (φ : 𝓓(spacetimeDomain, ℝ)) (i : Fin 3) (hC : 0 < C)
    (heps_pos : 0 < eps) (ha : 0 < a) (hab : a < b)
    (hbd : ∀ t ∈ Set.Icc a b, |G eps t| ≤ C * |eps ^ p|)
    (hdφ_bd : ∀ q, ‖fderiv ℝ φ q‖ ≤ M₁) :
    |∫ t in a..b, t ^ 3 * G eps t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)| ≤
      b ^ 3 * (C * eps ^ p) * M₁ * (b - a) := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hCep : 0 ≤ C * eps ^ p := mul_nonneg hC.le (Real.rpow_pos_of_pos heps_pos p).le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ t ^ 3 * G eps t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0))
    (C := b ^ 3 * (C * eps ^ p) * M₁) fun t ht ↦ by
    rw [Set.uIoc_of_le hab.le] at ht
    have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
    have ht_pos : 0 < t := lt_trans ha ht.1
    have hGt := hbd t htIcc
    rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos p)] at hGt
    have hd1 := abs_fderiv_single_le φ hdφ_bd i t
    have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans hd1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le 3)]
    have ht3 : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht_pos.le ht.2 3
    gcongr
  rwa [Real.norm_eq_abs, abs_of_nonneg hba_nonneg] at h

private lemma isBigO_ext_G_term {G : ℝ → ℝ → ℝ} {p : ℝ} (hp : -2 ≤ p)
    (hG : IsLocallyUniformlyBigO G (fun eps ↦ eps ^ p))
    (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fun eps ↦ (4 * Real.pi / 3) * eps ^ 3 *
      (∫ t in a..b, t ^ 3 * G eps t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0))) =O[
        𝓝[>] (0 : ℝ)] id := by
  obtain ⟨_, _, M₁, hM₁, _, _, _, hdφ_bd, _, _, _⟩ := exists_testFunction_taylor_bounds φ
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hG a b ha hab.le
  have hb_pos : 0 < b := lt_trans ha hab
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  let K : ℝ := (4 * Real.pi / 3) * C * M₁ * b ^ 3 * (b - a)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  refine isBigO_nhdsGT_id_of_Ioo (lt_min hε₀ zero_lt_one) (C := K) fun eps heps ↦ ?_
  have heps_pos : 0 < eps := heps.1
  have heps_le1 : eps ≤ 1 := (lt_of_lt_of_le heps.2 (min_le_right _ _)).le
  have heps_G : eps ∈ Set.Ioo 0 ε₀ := ⟨heps_pos, lt_of_lt_of_le heps.2 (min_le_left _ _)⟩
  have hpow : eps ^ (3 : ℕ) * eps ^ p ≤ eps := by
    calc eps ^ (3 : ℕ) * eps ^ p = eps ^ (p + 3) := by
          rw [← Real.rpow_natCast eps 3, ← Real.rpow_add heps_pos]; ring_nf
      _ ≤ eps ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge heps_pos heps_le1 (by linarith)
      _ = eps := Real.rpow_one eps
  have hint_bd := abs_integral_G_fderiv_le φ i hC heps_pos ha hab (hbd eps heps_G) hdφ_bd
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi / 3),
    abs_of_pos (pow_pos heps_pos 3)]
  calc (4 * Real.pi / 3) * eps ^ 3 *
        |∫ t in a..b, t ^ 3 * G eps t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)|
      ≤ (4 * Real.pi / 3) * eps ^ 3 * (b ^ 3 * (C * eps ^ p) * M₁ * (b - a)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = K * (eps ^ (3 : ℕ) * eps ^ p) := by dsimp [K]; ring
    _ ≤ K * eps := mul_le_mul_of_nonneg_left hpow hK0

private lemma tendsto_ext_G_term_zero {G : ℝ → ℝ → ℝ} {p : ℝ} (hp : -3 < p)
    (hG : IsLocallyUniformlyBigO G (fun eps ↦ eps ^ p))
    (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun eps ↦ (4 * Real.pi / 3) * eps ^ 3 *
      (∫ t in a..b, t ^ 3 * G eps t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨_, _, M₁, hM₁, _, _, _, hdφ_bd, _, _, _⟩ := exists_testFunction_taylor_bounds φ
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hG a b ha hab.le
  have hb_pos : 0 < b := lt_trans ha hab
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  let K : ℝ := (4 * Real.pi / 3) * C * M₁ * b ^ 3 * (b - a)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ hδ ↦ ?_
  have hKpos : 0 < K + 1 := by linarith
  obtain ⟨δ₀, hδ₀, hpow_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_rpow_nhdsGT_zero (p := p + 3) (by linarith)) (δ / (K + 1)) (div_pos hδ hKpos)
  refine ⟨min ε₀ δ₀, lt_min hε₀ hδ₀, fun eps (heps_pos : 0 < eps) heps_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos] at heps_lt
  have heps_G : eps ∈ Set.Ioo 0 ε₀ := ⟨heps_pos, lt_of_lt_of_le heps_lt (min_le_left _ _)⟩
  have heps_δ : eps < δ₀ := lt_of_lt_of_le heps_lt (min_le_right _ _)
  have hrp_lt : eps ^ (p + 3) < δ / (K + 1) := by
    have h1 := hpow_lt heps_pos (by simpa [Real.dist_eq, abs_of_pos heps_pos] using heps_δ)
    simpa [Real.dist_eq, abs_of_pos (Real.rpow_pos_of_pos heps_pos (p + 3))] using h1
  have hpow3 : eps ^ (3 : ℕ) * eps ^ p = eps ^ (p + 3) := by
    rw [← Real.rpow_natCast eps 3, ← Real.rpow_add heps_pos]; ring_nf
  have hint_bd := abs_integral_G_fderiv_le φ i hC heps_pos ha hab (hbd eps heps_G) hdφ_bd
  rw [Real.dist_eq, sub_zero, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * Real.pi / 3), abs_of_pos (pow_pos heps_pos 3)]
  calc (4 * Real.pi / 3) * eps ^ 3 *
        |∫ t in a..b, t ^ 3 * G eps t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)|
      ≤ (4 * Real.pi / 3) * eps ^ 3 * (b ^ 3 * (C * eps ^ p) * M₁ * (b - a)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = K * (eps ^ (3 : ℕ) * eps ^ p) := by dsimp [K]; ring
    _ = K * eps ^ (p + 3) := by rw [hpow3]
    _ < (K + 1) * (δ / (K + 1)) := by
        calc K * eps ^ (p + 3) ≤ (K + 1) * eps ^ (p + 3) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (Real.rpow_pos_of_pos heps_pos (p + 3)).le
          _ < (K + 1) * (δ / (K + 1)) := mul_lt_mul_of_pos_left hrp_lt hKpos
    _ = δ := mul_div_cancel₀ δ hKpos.ne'

private lemma isBigO_core_visc_term {cVisc ν : ℝ} {α β : ℝ → ℝ}
    (hν_mom : 2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0))
    (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fun eps ↦ (4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
      (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0))) =O[
        𝓝[>] (0 : ℝ)] id := by
  rcases hν_mom with hν2 | hβ0 | hc0
  · obtain ⟨_, _, M₁, hM₁, _, _, _, hdφ_bd, _, _, _⟩ := exists_testFunction_taylor_bounds φ
    have hb_pos : 0 < b := lt_trans ha hab
    have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
    obtain ⟨Cα_raw, hCα_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hα.continuousOn.mono hIcc_sub)
    obtain ⟨Cβ_raw, hCβ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ.mono hIcc_sub)
    let Cα := max Cα_raw 0
    let Cβ := max Cβ_raw 0
    have hCα0 : 0 ≤ Cα := le_max_right _ _
    have hCβ0 : 0 ≤ Cβ := le_max_right _ _
    let K : ℝ := (4 * Real.pi / 3) * |cVisc| * b ^ 3 * Cα * Cβ * M₁ * (b - a)
    have hK0 : 0 ≤ K := by dsimp [K]; positivity
    refine isBigO_nhdsGT_id_of_Ioo zero_lt_one (C := K) fun eps heps ↦ ?_
    have heps_pos : 0 < eps := heps.1
    have heps_le1 : eps ≤ 1 := heps.2.le
    have heps_ν : eps ^ (ν - 1) ≤ eps := by
      calc eps ^ (ν - 1) ≤ eps ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge heps_pos heps_le1 (by linarith)
        _ = eps := Real.rpow_one eps
    have hint_bd : |∫ t in a..b, t ^ 3 * α t * β t *
        fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)| ≤
        b ^ 3 * Cα * Cβ * M₁ * (b - a) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0))
        (C := b ^ 3 * Cα * Cβ * M₁) fun t ht ↦ by
        rw [Set.uIoc_of_le hab.le] at ht
        have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
        have ht_pos : 0 < t := lt_trans ha ht.1
        have hαt : |α t| ≤ Cα := (Real.norm_eq_abs _ ▸ hCα_raw t htIcc).trans (le_max_left _ _)
        have hβt : |β t| ≤ Cβ := (Real.norm_eq_abs _ ▸ hCβ_raw t htIcc).trans (le_max_left _ _)
        have hd1 := abs_fderiv_single_le φ hdφ_bd i t
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le 3)]
        have ht3 : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht_pos.le ht.2 3
        have hM₁0 : 0 ≤ M₁ := hM₁.le
        gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg hba_nonneg] at h
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi / 3),
      abs_of_pos (Real.rpow_pos_of_pos heps_pos (ν - 1))]
    calc (4 * Real.pi / 3) * |cVisc| * eps ^ (ν - 1) *
          |∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)|
        ≤ (4 * Real.pi / 3) * |cVisc| * eps ^ (ν - 1) * (b ^ 3 * Cα * Cβ * M₁ * (b - a)) := by
          gcongr
      _ = K * eps ^ (ν - 1) := by dsimp [K]; ring
      _ ≤ K * eps := mul_le_mul_of_nonneg_left heps_ν hK0
  · have hzero : ∫ t in a..b, t ^ 3 * α t * β t *
        fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0) = 0 := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [hβ0 t (lt_trans ha ht.1), mul_zero, zero_mul]
    simp only [hzero, mul_zero]
    exact Asymptotics.isBigO_zero _ _
  · simp only [hc0, mul_zero, zero_mul]
    exact Asymptotics.isBigO_zero _ _

private lemma tendsto_core_visc_term_zero {cVisc ν : ℝ} {α β : ℝ → ℝ} (hν : 1 < ν)
    (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)) (a b : ℝ) :
    Tendsto (fun eps ↦ (4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
      (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := ((tendsto_rpow_nhdsGT_zero (p := ν - 1) (sub_pos.mpr hν)).const_mul
    ((4 * Real.pi / 3) * cVisc)).mul_const
    (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0))
  simpa [mul_assoc] using ht

private lemma weakMassResidual_isApproxWeakSol_of_L {α β L : ℝ → ℝ} {ν : ℝ} {ρ1 u1 : ℝ → ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t + L t = 0)
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hmass : IsRadialMassSol ρ1 u1)
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)))
    (hL_O : IsLocallyUniformlyBigO
      (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t) id) :
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) := by
  rw [isApproxWeakSol_iff]
  intro φ
  obtain ⟨R₀, _, a, b, ha, hab, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Ioo φ
  have hasymp := weakMassResidual_asymptotic hα hβ hν hρ1 hu1 hmass hρ1_O hm1_O φ ha hab hsupp
  obtain ⟨M₀, hM₀, _, _, _, _, hφ_bd, _, _, _, _⟩ := exists_testFunction_taylor_bounds φ
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hL_O a b ha hab.le
  have hb_pos : 0 < b := lt_trans ha hab
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  let K : ℝ := 4 * Real.pi * b ^ 2 * C * M₀ * (b - a)
  have hlead : (fun eps ↦ 4 * Real.pi * ∫ t in a..b,
      t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
        φ (0, t)) =O[𝓝[>] (0 : ℝ)] id := by
    refine isBigO_nhdsGT_id_of_Ioo hε₀ (C := K) fun eps heps ↦ ?_
    have heps_pos : 0 < eps := heps.1
    have hCeps : 0 ≤ C * eps := mul_nonneg hC.le heps_pos.le
    have hM₀0 : 0 ≤ M₀ := hM₀.le
    have hint_eq : (∫ t in a..b,
        t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
          φ (0, t)) =
        ∫ t in a..b, t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t) * φ (0, t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab.le] at ht
      have h0 := hα_ode t (lt_of_lt_of_le ha ht.1)
      have heq : (t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t =
          eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t := by linarith
      rw [heq]
    rw [hint_eq, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    have hint_bd : |∫ t in a..b, t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t) *
        φ (0, t)| ≤ b ^ 2 * (C * eps) * M₀ * (b - a) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t) * φ (0, t))
        (C := b ^ 2 * (C * eps) * M₀) fun t ht ↦ by
        rw [Set.uIoc_of_le hab.le] at ht
        have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
        have ht_pos : 0 < t := lt_trans ha ht.1
        have hLt := hbd eps heps t htIcc
        rw [id_eq, abs_of_pos heps_pos] at hLt
        have hφt : |φ (0, t)| ≤ M₀ := hφ_bd (0, t)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le 2)]
        have ht2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht_pos.le ht.2 2
        gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg hba_nonneg] at h
    calc 4 * Real.pi * |∫ t in a..b,
          t ^ 2 * (eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t) * φ (0, t)|
        ≤ 4 * Real.pi * (b ^ 2 * (C * eps) * M₀ * (b - a)) := by gcongr
      _ = K * eps := by dsimp [K]; ring
  have hsum := hasymp.add hlead
  have heq : (fun eps ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν)
      ρ1 u1 eps φ) = fun eps ↦ (weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ - 4 * Real.pi * ∫ t in a..b,
        t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
          φ (0, t)) + 4 * Real.pi * ∫ t in a..b,
        t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
          φ (0, t) := funext fun eps ↦ (sub_add_cancel _ _).symm
  rw [heq]
  exact hsum

private lemma weakMassResidual_tendsto_zero_of_rpow {α β : ℝ → ℝ} {ν q : ℝ}
    {ρ1 u1 : ℝ → ℝ → ℝ} (hq_ge : -2 ≤ q) (hq_gt : -2 < q)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t = 0)
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hmass : IsRadialMassSol ρ1 u1)
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ q)) (φ : 𝓓(spacetimeDomain, ℝ)) :
    Tendsto (fun eps ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨R₀, _, a, b, ha, hab, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Ioo φ
  have hasymp := weakMassResidual_asymptotic hα hβ hν hρ1 hu1 hmass hρ1_O
    (hm1_O.mono_rpow hq_ge) φ ha hab hsupp
  obtain ⟨M₀, hM₀, _, _, _, _, hφ_bd, _, _, _, _⟩ := exists_testFunction_taylor_bounds φ
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hm1_O a b ha hab.le
  have hb_pos : 0 < b := lt_trans ha hab
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  let K : ℝ := 4 * Real.pi * b ^ 2 * C * M₀ * (b - a)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hlead_t : Tendsto (fun eps ↦ 4 * Real.pi * ∫ t in a..b,
      t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
        φ (0, t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ hδ ↦ ?_
    have hKpos : 0 < K + 1 := by linarith
    have hp : 0 < q + 2 := by linarith
    obtain ⟨δ₀, hδ₀, hpow_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_rpow_nhdsGT_zero hp) (δ / (K + 1)) (div_pos hδ hKpos)
    refine ⟨min ε₀ δ₀, lt_min hε₀ hδ₀, fun eps (heps_pos : 0 < eps) heps_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos] at heps_lt
    have heps_m : eps ∈ Set.Ioo 0 ε₀ := ⟨heps_pos, lt_of_lt_of_le heps_lt (min_le_left _ _)⟩
    have heps_δ : eps < δ₀ := lt_of_lt_of_le heps_lt (min_le_right _ _)
    have hrp_lt : eps ^ (q + 2) < δ / (K + 1) := by
      have h1 := hpow_lt heps_pos (by simpa [Real.dist_eq, abs_of_pos heps_pos] using heps_δ)
      simpa [Real.dist_eq, abs_of_pos (Real.rpow_pos_of_pos heps_pos (q + 2))] using h1
    have hint_eq : (∫ t in a..b,
        t ^ 2 * ((t / 3) * deriv α t + α t + eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t) *
          φ (0, t)) =
        ∫ t in a..b, t ^ 2 * (eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t)) * φ (0, t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab.le] at ht
      rw [hα_ode t (lt_of_lt_of_le ha ht.1), zero_add]
      ring_nf
    have hpow_q2 : eps ^ (2 : ℕ) * eps ^ q = eps ^ (q + 2) := by
      rw [← Real.rpow_natCast eps 2, ← Real.rpow_add heps_pos]; ring_nf
    have hint_bd : |∫ t in a..b,
        t ^ 2 * (eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t)) * φ (0, t)| ≤
        b ^ 2 * (eps ^ (2 : ℕ) * (C * eps ^ q)) * M₀ * (b - a) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ t ^ 2 * (eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t)) * φ (0, t))
        (C := b ^ 2 * (eps ^ (2 : ℕ) * (C * eps ^ q)) * M₀) fun t ht ↦ by
        rw [Set.uIoc_of_le hab.le] at ht
        have htIcc : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
        have ht_pos : 0 < t := lt_trans ha ht.1
        have hmt := hbd eps heps_m t htIcc
        rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos q)] at hmt
        have hφt : |φ (0, t)| ≤ M₀ := hφ_bd (0, t)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg ht_pos.le 2), abs_of_pos (pow_pos heps_pos 2)]
        have ht2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht_pos.le ht.2 2
        have hCepsq : 0 ≤ eps ^ (2 : ℕ) * (C * eps ^ q) := by positivity
        have hM₀0 : 0 ≤ M₀ := hM₀.le
        gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg hba_nonneg] at h
    rw [Real.dist_eq, sub_zero, hint_eq, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    calc 4 * Real.pi * |∫ t in a..b,
          t ^ 2 * (eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t)) * φ (0, t)|
        ≤ 4 * Real.pi * (b ^ 2 * (eps ^ (2 : ℕ) * (C * eps ^ q)) * M₀ * (b - a)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = K * (eps ^ (2 : ℕ) * eps ^ q) := by dsimp [K]; ring
      _ = K * eps ^ (q + 2) := by rw [hpow_q2]
      _ < (K + 1) * (δ / (K + 1)) := by
          calc K * eps ^ (q + 2) ≤ (K + 1) * eps ^ (q + 2) :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (Real.rpow_pos_of_pos heps_pos (q + 2)).le
            _ < (K + 1) * (δ / (K + 1)) := mul_lt_mul_of_pos_left hrp_lt hKpos
      _ = δ := mul_div_cancel₀ δ hKpos.ne'
  exact tendsto_of_sub_isBigO_id hasymp hlead_t

private lemma isLocallyUniformlyBigO_G_of_weak_bounds {cVisc A : ℝ} {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)))
    (hm2_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
      (fun eps ↦ eps ^ (-2 : ℝ)))
    (hu1r_O : cVisc ≠ 0 →
      IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1r (eps * t) t)
        (fun eps ↦ eps ^ (-2 : ℝ))) :
    IsLocallyUniformlyBigO
      (fun eps t ↦ -eps * (ρ1 (eps * t) t * u1 (eps * t) t) +
        ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
        cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
  have h1 : IsLocallyUniformlyBigO (fun eps t ↦ -eps * (ρ1 (eps * t) t * u1 (eps * t) t))
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
    have h1a : IsLocallyUniformlyBigO (fun eps t ↦ eps * (ρ1 (eps * t) t * u1 (eps * t) t))
        (fun eps ↦ eps ^ (-1 : ℝ)) := by
      simpa [(by norm_num : (-2 : ℝ) + 1 = -1)] using isLocallyUniformlyBigO_id_mul_rpow hm1_O
    have h1b := isLocallyUniformlyBigO_const_mul (-1) (h1a.mono_rpow (q := (-2 : ℝ)) (by norm_num))
    have heq : (fun eps t ↦ (-1 : ℝ) * (eps * (ρ1 (eps * t) t * u1 (eps * t) t))) =
        fun eps t ↦ -eps * (ρ1 (eps * t) t * u1 (eps * t) t) := by
      ext eps t; ring
    rwa [heq] at h1b
  have h3 : IsLocallyUniformlyBigO (fun eps t ↦ cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
    by_cases hc0 : cVisc = 0
    · simpa [hc0] using isLocallyUniformlyBigO_zero (fun eps : ℝ ↦ eps ^ (-2 : ℝ))
    · have ht_mul := isLocallyUniformlyBigO_continuous_mul (p := fun t : ℝ ↦ t)
        continuousOn_id (hu1r_O hc0)
      have hct := isLocallyUniformlyBigO_const_mul cVisc ht_mul
      have heq : (fun eps t ↦ cVisc * (t * (ρ1 (eps * t) t * u1r (eps * t) t))) =
          fun eps t ↦ cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t := by
        ext eps t; ring
      rwa [heq] at hct
  have h4 : IsLocallyUniformlyBigO (fun eps t ↦ A * ρ1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)) :=
    isLocallyUniformlyBigO_const_mul A hρ1_O
  exact isLocallyUniformlyBigO_add (isLocallyUniformlyBigO_sub (isLocallyUniformlyBigO_add h1 hm2_O)
    h3) h4

private lemma sdwMomResidual_isApproxWeakSol_of_G {cVisc A : ℝ} {α β : ℝ → ℝ} {ν : ℝ}
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hν_mom : 2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0)
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hG_O : IsLocallyUniformlyBigO
      (fun eps t ↦ -eps * (ρ1 (eps * t) t * u1 (eps * t) t) +
        ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
        cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ))) (i : Fin 3) :
    IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual cVisc A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ) := by
  rw [isApproxWeakSol_iff]
  intro φ
  obtain ⟨R₀, _, a, b, ha, hab, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Ioo φ
  have hasymp := sdwCanonicalMomResidual_asymptotic_of_radNSP hα hβ hν hsol hρ1 hu1 hu1_c2 hu1r
    hf1 (hG_O.mono_rpow (q := (-3 : ℝ)) (by norm_num)) i φ ha hab hsupp
  have hcore := isBigO_core_visc_term (cVisc := cVisc) hν_mom hα hβ i φ ha hab
  have hext := isBigO_ext_G_term (p := (-2 : ℝ)) le_rfl hG_O i φ ha hab
  have hsum := hasymp.add (hcore.add hext)
  have heq : (fun eps ↦ sdwCanonicalMomResidual cVisc A (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ) = fun eps ↦
      (sdwCanonicalMomResidual cVisc A (fun t ↦ α t * eps ^ (-3 : ℝ))
        (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ -
        ((4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
          (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) +
         (4 * Real.pi / 3) * eps ^ 3 *
          (∫ t in a..b, t ^ 3 *
            (-eps * (ρ1 (eps * t) t * u1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
              cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t) *
            fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)))) +
      ((4 * Real.pi / 3) * cVisc * eps ^ (ν - 1) *
        (∫ t in a..b, t ^ 3 * α t * β t * fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0)) +
       (4 * Real.pi / 3) * eps ^ 3 *
        (∫ t in a..b, t ^ 3 *
          (-eps * (ρ1 (eps * t) t * u1 (eps * t) t) + ρ1 (eps * t) t * u1 (eps * t) t ^ 2 -
            cVisc * t * ρ1 (eps * t) t * u1r (eps * t) t + A * ρ1 (eps * t) t) *
          fderiv ℝ φ (0, t) (EuclideanSpace.single i 1, 0))) :=
    funext fun _ ↦ (sub_add_cancel _ _).symm
  rw [heq]
  exact hsum

end Helpers

/-! ### 2. Repaired Viscous Shadow Wave Theorems -/

section ViscousShadowWave

/-- Repaired weak momentum residual theorem (`J_i(ε, φ) = O(ε)` in Section 2): under
`\label{assum3}` (`ρ₁(ε t, t) = O(ε⁻²)`, `u₁(ε t, t) = O(1)`), `\label{assum4}`
(`cVisc ≠ 0 → ρ₁(ε t, t) ∂_r u₁(ε t, t) = O(ε⁻²)`), and the core viscous compatibility condition
`2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0`, all exterior momentum fluxes are `O(ε)` due to
`∫_{S²} θ_i = 0` dipole cancellation without requiring `\label{fake_u_1}`. -/
theorem thm_sdw_momentum_weak_bounds {cVisc A : ℝ} {α β : ℝ → ℝ} {ν : ℝ}
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hν_mom : 2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0)
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hu1_O : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) (fun _ ↦ (1 : ℝ)))
    (hu1r_O : cVisc ≠ 0 →
      IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1r (eps * t) t)
        (fun eps ↦ eps ^ (-2 : ℝ))) (i : Fin 3) :
    IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual cVisc A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ) := by
  have hu1_0 := isLocallyUniformlyBigO_rpow_zero_of_one hu1_O
  have hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
    simpa using hρ1_O.mul_rpow hu1_0
  have hm2_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
    have hu1_sq : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t ^ 2)
        (fun eps ↦ eps ^ (0 : ℝ)) := by
      simpa [sq] using hu1_0.mul_rpow hu1_0
    simpa [mul_assoc] using hρ1_O.mul_rpow hu1_sq
  have hG_O := isLocallyUniformlyBigO_G_of_weak_bounds (cVisc := cVisc) (A := A) (u1r := u1r)
    hρ1_O hm1_O hm2_O hu1r_O
  exact sdwMomResidual_isApproxWeakSol_of_G hα hβ hν hν_mom hsol hρ1 hu1 hu1_c2 hu1r hf1 hG_O i

/-- Repaired general weak-bounds shadow wave theorem for arbitrary `cVisc, A : ℝ` and arbitrary
core–outer mass exchange `L(t)` satisfying `(t / 3) α'(t) + α(t) + L(t) = 0`: establishes core
blowup, outer-to-core density dominance, `I(ε, φ) = O(ε)`, and `J_i(ε, φ) = O(ε)` for `i = 0, 1, 2`.
-/
theorem thm_sdw_repaired_weak_bounds {cVisc A : ℝ} {α β L : ℝ → ℝ} {ν : ℝ}
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα_pos : ∀ t > 0, 0 < α t)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hν_mom : 2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t + L t = 0)
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hu1_O : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) (fun _ ↦ (1 : ℝ)))
    (hL_O : IsLocallyUniformlyBigO
      (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t) id)
    (hu1r_O : cVisc ≠ 0 →
      IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1r (eps * t) t)
        (fun eps ↦ eps ^ (-2 : ℝ))) :
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0)) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) ∧
    (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual cVisc A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ)) := by
  obtain ⟨hmass, _⟩ := isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn hsol
  have hu1_0 := isLocallyUniformlyBigO_rpow_zero_of_one hu1_O
  have hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
    simpa using hρ1_O.mul_rpow hu1_0
  refine ⟨fun t ht ↦ ⟨tendsto_coreRho_atTop (hα_pos t ht),
      tendsto_outer_div_coreRho_zero ht (hα_pos t ht) hρ1_O⟩,
    weakMassResidual_isApproxWeakSol_of_L hα hβ hν hα_ode hρ1 hu1 hmass hρ1_O hm1_O hL_O,
    fun i ↦ thm_sdw_momentum_weak_bounds hα hβ hν hν_mom hsol hρ1 hu1 hu1_c2 hu1r hf1 hρ1_O hu1_O
      hu1r_O i⟩

/-- Repaired viscous shadow wave theorem: under `\label{assum5}`
(`u₁(ε t, t) = O(ε)`, `∂_r u₁(ε t, t) = O(1)`), `\label{assum6}` (`ρ₁(ε t, t) = O(ε⁻¹)`),
constant core mass `(t / 3) α'(t) + α(t) = 0`, and core viscous compatibility
`2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0`, the shadow wave satisfies core blowup, outer-to-core
dominance, and both mass and momentum `O(ε)` approximate weak solution residuals. -/
theorem thm_sdw_repaired {cVisc A : ℝ} {α β : ℝ → ℝ} {ν : ℝ} {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hA : A = 0 ∨ A = 1) (hα_pos : ∀ t > 0, 0 < α t)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hν_mom : 2 ≤ ν ∨ (∀ t > 0, β t = 0) ∨ cVisc = 0)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t = 0)
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_O : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) id)
    (hu1r_O : cVisc ≠ 0 →
      IsLocallyUniformlyBigO (fun eps t ↦ u1r (eps * t) t) (fun _ ↦ (1 : ℝ)))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-1 : ℝ))) :
    (A = 0 ∨ A = 1) ∧
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0)) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) ∧
    (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual cVisc A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ)) := by
  have hu1_1 : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) (fun eps ↦ eps ^ (1 : ℝ)) := by
    intro a b ha hab
    obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hu1_O a b ha hab
    refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
    simpa [Real.rpow_one] using hbd eps heps t ht
  have hu1_one : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) (fun _ ↦ (1 : ℝ)) := by
    intro a b ha hab
    obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := (hu1_1.mono_rpow (q := (0 : ℝ)) zero_le_one) a b ha hab
    refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
    simpa [Real.rpow_zero] using hbd eps heps t ht
  have hρ1_2 := hρ1_O.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hm1_0 : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (0 : ℝ)) := by
    simpa using hρ1_O.mul_rpow hu1_1
  have hL_O : IsLocallyUniformlyBigO
      (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - 0) id := by
    have h2 : IsLocallyUniformlyBigO (fun eps t ↦ eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t))
        (fun eps ↦ eps ^ (2 : ℝ)) := by
      simpa using isLocallyUniformlyBigO_rpow_two_mul_rpow hm1_0
    have heq : (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - 0) =
        fun eps t ↦ eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t) := by
      ext eps t; ring
    rw [heq]
    exact isLocallyUniformlyBigO_id_of_rpow_one (h2.mono_rpow (q := (1 : ℝ)) (by norm_num))
  have hu1r_2 : cVisc ≠ 0 →
      IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1r (eps * t) t)
        (fun eps ↦ eps ^ (-2 : ℝ)) := fun hc ↦ by
    have hr := isLocallyUniformlyBigO_rpow_zero_of_one (hu1r_O hc)
    have hmul : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1r (eps * t) t)
        (fun eps ↦ eps ^ (-1 : ℝ)) := by
      simpa using hρ1_O.mul_rpow hr
    exact hmul.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hα_ode' : ∀ t > 0, (t / 3) * deriv α t + α t + 0 = 0 := fun t ht ↦ by
    simpa using hα_ode t ht
  obtain ⟨hblow, hmass_sol, hmom_sol⟩ := thm_sdw_repaired_weak_bounds hα_pos hα hβ hν hν_mom
    hα_ode' hsol hρ1 hu1 hu1_c2 hu1r hf1 hρ1_2 hu1_one hL_O hu1r_2
  exact ⟨hA, hblow, hmass_sol, hmom_sol⟩

/-- Specialization of `thm_sdw_repaired` directly to the radial Navier–Stokes–Poisson system
`radSys_A A` (`cVisc = 2`, `A ∈ {0, 1}`). -/
theorem thm_sdw_radSys {A : ℝ} {α β : ℝ → ℝ} {ν : ℝ} {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα_pos : ∀ t > 0, 0 < α t)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hν_mom : 2 ≤ ν ∨ (∀ t > 0, β t = 0))
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t = 0)
    (hsol : radSys_A A ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_O : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) id)
    (hu1r_O : IsLocallyUniformlyBigO (fun eps t ↦ u1r (eps * t) t) (fun _ ↦ (1 : ℝ)))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-1 : ℝ))) :
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0)) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) ∧
    (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual 2 A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ)) := by
  rw [radSys_A_iff] at hsol
  obtain ⟨_, hblow, hmass_sol, hmom_sol⟩ := thm_sdw_repaired (cVisc := 2) hsol.1 hα_pos hα hβ hν
    (hν_mom.imp id Or.inl) hα_ode hsol.2 hρ1 (hu1.of_le (by norm_num)) (fun _ ↦ hu1)
    (fun _ ↦ hu1r) hf1 hu1_O (fun _ ↦ hu1r_O) hρ1_O
  exact ⟨hblow, hmass_sol, hmom_sol⟩

/-- Distributional convergence variant of `\label{thm:sdw}` for all `1 < ν` (covering the range
`1 < ν < 2` with `cVisc ≠ 0` and `β ≠ 0`): mass residual remains `O(ε)` (`IsApproxWeakSol`) and
each momentum residual converges to `0` as `ε → 0⁺` for every test function `φ`. -/
theorem thm_sdw_distributional_of_assum56 {cVisc A : ℝ} {α β : ℝ → ℝ} {ν : ℝ}
    {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα_pos : ∀ t > 0, 0 < α t)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 < ν)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t = 0)
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_c2 : cVisc ≠ 0 → ContDiffOn ℝ 2 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1r : cVisc ≠ 0 → ∀ r > 0, ∀ t > 0, u1r r t = deriv (fun s ↦ u1 s t) r)
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1_O : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) id)
    (hu1r_O : cVisc ≠ 0 →
      IsLocallyUniformlyBigO (fun eps t ↦ u1r (eps * t) t) (fun _ ↦ (1 : ℝ)))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-1 : ℝ))) :
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0)) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) ∧
    (∀ (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)),
      Tendsto (fun eps ↦ sdwCanonicalMomResidual cVisc A (fun t ↦ α t * eps ^ (-3 : ℝ))
        (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  have hu1_1 : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t) (fun eps ↦ eps ^ (1 : ℝ)) := by
    intro a b ha hab
    obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hu1_O a b ha hab
    refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
    simpa [Real.rpow_one] using hbd eps heps t ht
  have hρ1_2 := hρ1_O.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hm1_0 : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (0 : ℝ)) := by
    simpa using hρ1_O.mul_rpow hu1_1
  have hL_O : IsLocallyUniformlyBigO
      (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - 0) id := by
    have h2 : IsLocallyUniformlyBigO (fun eps t ↦ eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t))
        (fun eps ↦ eps ^ (2 : ℝ)) := by
      simpa using isLocallyUniformlyBigO_rpow_two_mul_rpow hm1_0
    have heq : (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - 0) =
        fun eps t ↦ eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t) := by
      ext eps t; ring
    rw [heq]
    exact isLocallyUniformlyBigO_id_of_rpow_one (h2.mono_rpow (q := (1 : ℝ)) (by norm_num))
  have hm1_2 := hm1_0.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hm2_2 : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
    have hu1_sq : IsLocallyUniformlyBigO (fun eps t ↦ u1 (eps * t) t ^ 2)
        (fun eps ↦ eps ^ (2 : ℝ)) := by
      simpa [sq, (by norm_num : (1 : ℝ) + 1 = 2)] using hu1_1.mul_rpow hu1_1
    have hmul : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
        (fun eps ↦ eps ^ (1 : ℝ)) := by
      simpa [mul_assoc, (by norm_num : (-1 : ℝ) + 2 = 1)] using hρ1_O.mul_rpow hu1_sq
    exact hmul.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hu1r_2 : cVisc ≠ 0 →
      IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1r (eps * t) t)
        (fun eps ↦ eps ^ (-2 : ℝ)) := fun hc ↦ by
    have hr := isLocallyUniformlyBigO_rpow_zero_of_one (hu1r_O hc)
    have hmul : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1r (eps * t) t)
        (fun eps ↦ eps ^ (-1 : ℝ)) := by
      simpa using hρ1_O.mul_rpow hr
    exact hmul.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hG_O := isLocallyUniformlyBigO_G_of_weak_bounds (cVisc := cVisc) (A := A) (u1r := u1r)
    hρ1_2 hm1_2 hm2_2 hu1r_2
  obtain ⟨hmass, _⟩ := isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn hsol
  have hα_ode' : ∀ t > 0, (t / 3) * deriv α t + α t + 0 = 0 := fun t ht ↦ by
    simpa using hα_ode t ht
  refine ⟨fun t ht ↦ ⟨tendsto_coreRho_atTop (hα_pos t ht),
      tendsto_outer_div_coreRho_zero ht (hα_pos t ht) hρ1_2⟩,
    weakMassResidual_isApproxWeakSol_of_L hα hβ hν.le hα_ode' hρ1 hu1 hmass hρ1_2 hm1_2 hL_O,
    fun i φ ↦ ?_⟩
  obtain ⟨R₀, _, a, b, ha, hab, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Ioo φ
  have hasymp := sdwCanonicalMomResidual_asymptotic_of_radNSP hα hβ hν.le hsol hρ1 hu1 hu1_c2 hu1r
    hf1 (hG_O.mono_rpow (q := (-3 : ℝ)) (by norm_num)) i φ ha hab hsupp
  have hcore_t :=
    tendsto_core_visc_term_zero (cVisc := cVisc) (α := α) (β := β) hν i φ a b
  have hext_t := tendsto_ext_G_term_zero (p := (-2 : ℝ)) (by norm_num) hG_O i φ ha hab
  exact tendsto_of_sub_isBigO_id hasymp (by simpa using hcore_t.add hext_t)

end ViscousShadowWave

/-! ### 3. Repaired Inviscid Euler–Poisson Shadow Wave Theorems -/

section InviscidShadowWave

/-- General inviscid Euler–Poisson shadow wave theorem (`cVisc = 0`): for any
`ν ≥ 1`, any `A ∈ {0, 1}`, and any `C¹` outer `eulerPoisson_A A` solution satisfying
`ρ₁(ε t, t) = O(ε⁻²)`, `ρ₁(ε t, t) u₁(ε t, t)² = O(ε⁻²)`, and
`ε² ρ₁(ε t, t) u₁(ε t, t) - L(t) = O(ε)` with `(t / 3) α'(t) + α(t) + L(t) = 0`, both the mass
and momentum weak residuals are `O(ε)`. -/
theorem thm_sdw0_general {A : ℝ} {α β L : ℝ → ℝ} {ν : ℝ} {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα_pos : ∀ t > 0, 0 < α t)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t + L t = 0)
    (hsol : eulerPoisson_A A ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hnovisc_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
      (fun eps ↦ eps ^ (-2 : ℝ)))
    (hL_O : IsLocallyUniformlyBigO
      (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - L t) id) :
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0)) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) ∧
    (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual 0 A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ)) := by
  rw [eulerPoisson_A_iff] at hsol
  obtain ⟨hmass, _⟩ := isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn hsol.2
  have hm1_O := isLocallyUniformlyBigO_mul_of_sq (ρ1 := ρ1) (u1 := u1) hρ1_O hnovisc_O
  have hG_O := isLocallyUniformlyBigO_G_of_weak_bounds (cVisc := 0) (A := A) (u1r := u1r)
    hρ1_O hm1_O hnovisc_O (fun hc ↦ absurd rfl hc)
  refine ⟨fun t ht ↦ ⟨tendsto_coreRho_atTop (hα_pos t ht),
      tendsto_outer_div_coreRho_zero ht (hα_pos t ht) hρ1_O⟩,
    weakMassResidual_isApproxWeakSol_of_L hα hβ hν hα_ode hρ1 hu1 hmass hρ1_O hm1_O hL_O,
    fun i ↦ sdwMomResidual_isApproxWeakSol_of_G (cVisc := 0) hα hβ hν (Or.inr (Or.inr rfl))
      hsol.2 hρ1 hu1 (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc) hf1 hG_O i⟩

/-- Repaired inviscid Euler–Poisson shadow wave theorem (`cVisc = 0`): under
constant core mass `(t / 3) α'(t) + α(t) = 0`, `ρ₁(ε t, t) = O(ε⁻²)`, `ρ₁ u₁ = O(ε⁻¹)`, and
`ρ₁ u₁² = O(ε⁻¹)` (or `O(ε⁻²)`), both mass and momentum residuals are `O(ε)` for every
`ν ≥ 1`. -/
theorem thm_sdw0_repaired {A : ℝ} {α β : ℝ → ℝ} {ν : ℝ} {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα_pos : ∀ t > 0, 0 < α t)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t = 0)
    (hsol : eulerPoisson_A A ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t)
      (fun eps ↦ eps ^ (-1 : ℝ)))
    (hnovisc_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
      (fun eps ↦ eps ^ (-1 : ℝ))) :
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0)) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
      (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) ∧
    (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual 0 A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ)) := by
  have hnovisc_2 := hnovisc_O.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hL_O : IsLocallyUniformlyBigO
      (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - 0) id := by
    have h2 : IsLocallyUniformlyBigO (fun eps t ↦ eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t))
        (fun eps ↦ eps ^ (1 : ℝ)) := by
      simpa [(by norm_num : (-1 : ℝ) + 2 = 1)] using
        isLocallyUniformlyBigO_rpow_two_mul_rpow hm1_O
    have heq : (fun eps t ↦ eps ^ 2 * ρ1 (eps * t) t * u1 (eps * t) t - 0) =
        fun eps t ↦ eps ^ 2 * (ρ1 (eps * t) t * u1 (eps * t) t) := by
      ext eps t; ring
    rw [heq]
    exact isLocallyUniformlyBigO_id_of_rpow_one h2
  have hα_ode' : ∀ t > 0, (t / 3) * deriv α t + α t + 0 = 0 := fun t ht ↦ by
    simpa using hα_ode t ht
  exact thm_sdw0_general hα_pos hα hβ hν hα_ode' hsol hρ1 hu1 hf1 hρ1_O hnovisc_2 hL_O

/-- Distributional convergence theorem under the exact assumptions of `\label{thm:sdw0}`
(`cVisc = 0`, `ρ₁(ε t, t) = O(ε⁻²)`, and `\label{novisc_cd}` `ρ₁(ε t, t) u₁(ε t, t)² = O(ε⁻¹)`)
together with `(t / 3) α'(t) + α(t) = 0`: proves core blowup, outer-to-core dominance,
`ρ₁ u₁ = O(ε^(-3/2))`, distributional convergence `I(ε, φ) → 0` (at rate `O(ε^(1/2))`), and
`J_i(ε, φ) = O(ε)` for all `ν ≥ 1`. -/
theorem thm_sdw0_distributional {A : ℝ} {α β : ℝ → ℝ} {ν : ℝ} {ρ1 u1 u1r : ℝ → ℝ → ℝ}
    (hα_pos : ∀ t > 0, 0 < α t)
    (hα : ContDiffOn ℝ 1 α (Set.Ioi 0)) (hβ : ContinuousOn β (Set.Ioi 0)) (hν : 1 ≤ ν)
    (hα_ode : ∀ t > 0, (t / 3) * deriv α t + α t = 0)
    (hsol : eulerPoisson_A A ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hf1 : ContinuousOn (Function.uncurry (radialGravityForce ρ1)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t) (fun eps ↦ eps ^ (-2 : ℝ)))
    (hnovisc_O : IsLocallyUniformlyBigO (fun eps t ↦ ρ1 (eps * t) t * u1 (eps * t) t ^ 2)
      (fun eps ↦ eps ^ (-1 : ℝ))) :
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ φ : 𝓓(spacetimeDomain, ℝ),
      Tendsto (fun eps ↦ weakMassResidual (fun t ↦ α t * eps ^ (-3 : ℝ))
        (fun t ↦ β t * eps ^ ν) ρ1 u1 eps φ) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual 0 A
      (fun t ↦ α t * eps ^ (-3 : ℝ)) (fun t ↦ β t * eps ^ ν) ρ1 u1 u1r eps i φ)) := by
  rw [eulerPoisson_A_iff] at hsol
  obtain ⟨hmass, _⟩ := isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn hsol.2
  have hm1_half := isLocallyUniformlyBigO_mul_half_of_sq hρ1_O hnovisc_O
  have hm1_2 := hm1_half.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hnovisc_2 := hnovisc_O.mono_rpow (q := (-2 : ℝ)) (by norm_num)
  have hG_O := isLocallyUniformlyBigO_G_of_weak_bounds (cVisc := 0) (A := A) (u1r := u1r)
    hρ1_O hm1_2 hnovisc_2 (fun hc ↦ absurd rfl hc)
  refine ⟨fun t ht ↦ ⟨tendsto_coreRho_atTop (hα_pos t ht),
      tendsto_outer_div_coreRho_zero ht (hα_pos t ht) hρ1_O⟩,
    fun φ ↦ weakMassResidual_tendsto_zero_of_rpow (q := (-3 / 2 : ℝ)) (by norm_num)
      (by norm_num) hα hβ hν hα_ode hρ1 hu1 hmass hρ1_O hm1_half φ,
    fun i ↦ sdwMomResidual_isApproxWeakSol_of_G (cVisc := 0) hα hβ hν (Or.inr (Or.inr rfl))
      hsol.2 hρ1 hu1 (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc) hf1 hG_O i⟩

end InviscidShadowWave

end

end

end Papers.arxiv_2508_12492
