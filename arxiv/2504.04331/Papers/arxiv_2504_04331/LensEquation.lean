module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_04331.Defs
public import Papers.arxiv_2504_04331.Shadow
public import Papers.arxiv_2504_04331.StrongLensing
public import Papers.arxiv_2504_04331.StrongLensingLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sections 4 & 6.1: Solar-Limb PPN, Weak-Deflection Profiles, Strong Lens Equation, and EHT

Formalization of the Section 4 weak-deflection profile (`Fig. 2`, `main.tex:477–483`) and
solar-limb PPN constraint (`main.tex:483–498`), together with Section 6.1 strong-lensing
observables, Einstein rings, magnifications, EHT `2 θ_∞` bounds, and Erratum 4d
(`eq:lensEq_0`–`eq:rmag_0`, `main.tex:805–892`) of Övgün and Fathi (`arXiv:2504.04331v2`) using
standard Lean axioms:

- **Section 4 weak-deflection profile (`Fig. 2`) & PPN constraint**: `weakDeflectionPaper`,
  `weakDeflectionCorrected`, positivity & monotonicity in `b > 0` (`StrictAntiOn`) and `A₀ > 0`
  (`StrictMonoOn`), `ppnDeflectionAngle`, `ppn_linearized_A0_iff`, `ppn_A0_solar_constraint`,
  `ppn_quadratic_residual_bound`, and `ppn_corrected_weak_deflection_comparison`.
- **Strong lens equation & relativistic images**: `strongLensEqRhs`, `strongDeflectionApprox`,
  `strongDeflectionApprox_eq_lgtStrongDeflectionProfile`, `strongEpsilon`, `strongThetaN0`,
  `strongThetaInf`, `strongThetaN`, exact derivation of `θ_n^0` and
  `Δα_n = -(a_bar D_OL / (b_c ε_n)) Δθ_n`, exact linear solution & `O(κ²)` approximation residual
  for `θ_n`, Einstein ring formulas (`eq:theta_nE_0`, `eq:thetanE_1`), and strict monotonicity in
  `A₀ > 0` (`Fig. 6`, maximal Schwarzschild rings for `A₀² ≤ 1`).
- **Magnification, flux ratio, and Erratum 4d**: `strongMag`, strict monotone decay & `μ_n → 0`,
  `θ_n → θ_∞`, `s = θ_1 - θ_∞`, exact geometric `HasSum` for `μ_1 / ∑_{n≥2} μ_n`, and
  `erratum4d_rmag_counterexample` refuting `eq:rmag_0` (`main.tex:873`) both in magnitude
  (`> 500` vs `< 7`) and on the `2.5 log₁₀` scale.
- **EHT `2 θ_∞` constraints (`Fig. 7`)**: equivalence with `lgtShadowAngularDiameter` and
  concrete M87* and Sgr A* parameter witnesses.
-/

public section

open Filter Topology
open scoped Topology

noncomputable section

namespace Papers.arxiv_2504_04331

section SolarLimbPPN

/-- Paper's weak-deflection formula (`eq:compact_derived`, `main.tex:474`):
`α = 4 A₀ M / b + 3 π A₀³ M² / (4 b²)`. -/
def weakDeflectionPaper (A₀ M b : ℝ) : ℝ :=
  4 * A₀ * M / b + 3 * Real.pi * A₀ ^ 3 * M ^ 2 / (4 * b ^ 2)

theorem weakDeflectionPaper_def (A₀ M b : ℝ) :
    weakDeflectionPaper A₀ M b =
      4 * A₀ * M / b + 3 * Real.pi * A₀ ^ 3 * M ^ 2 / (4 * b ^ 2) := by rfl

@[simp]
theorem weakDeflectionPaper_apply (A₀ M b : ℝ) :
    weakDeflectionPaper A₀ M b =
      4 * A₀ * M / b + 3 * Real.pi * A₀ ^ 3 * M ^ 2 / (4 * b ^ 2) := by rfl

/-- Exact solar-limb rewriting in terms of `δ_GR = 4 M / R` (`main.tex:474, 489`):
`weakDeflectionPaper A₀ M R = A₀ δ_GR + (3 π A₀³ / 64) δ_GR²`
(note: the solar-limb equation at `main.tex:489` prints `(3 π A₀³ / 16) δ_GR²`, a factor-of-`4`
typo that remains negligible relative to `ΔA₀ = 6 × 10⁻⁵`). -/
theorem weakDeflectionPaper_solarLimb_eq (A₀ M R : ℝ) (hR : R ≠ 0) :
    weakDeflectionPaper A₀ M R =
      A₀ * (4 * M / R) + (3 * Real.pi * A₀ ^ 3 / 64) * (4 * M / R) ^ 2 := by
  rw [weakDeflectionPaper_def]
  field_simp [hR]
  ring

/-- Counterexample for the solar-limb `δ_GR²` coefficient in `main.tex:489`:
at `A₀ = 1, M = 1, R = 1`, `weakDeflectionPaper 1 1 1 = 4 + 3 π / 4`, whereas
`1 * 4 + (3 π / 16) * 4² = 4 + 3 π`. -/
theorem erratum_solarLimb_coeff_counterexample :
    weakDeflectionPaper 1 1 1 = 4 + 3 * Real.pi / 4 ∧
      (1 : ℝ) * 4 + (3 * Real.pi * (1 : ℝ) ^ 3 / 16) * (4 : ℝ) ^ 2 = 4 + 3 * Real.pi ∧
      weakDeflectionPaper 1 1 1 ≠
        (1 : ℝ) * 4 + (3 * Real.pi * (1 : ℝ) ^ 3 / 16) * (4 : ℝ) ^ 2 := by
  have h1 : weakDeflectionPaper 1 1 1 = 4 + 3 * Real.pi / 4 := by
    rw [weakDeflectionPaper_def]; ring
  have h2 : (1 : ℝ) * 4 + (3 * Real.pi * (1 : ℝ) ^ 3 / 16) * (4 : ℝ) ^ 2 = 4 + 3 * Real.pi := by
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  linarith [Real.pi_pos]

/-- Corrected leading-order LGT weak-deflection angle from Errata 2b–2c:
`α_true(A₀, M, b) = π (A₀ - 1) + 4 A₀⁴ M / b`. -/
def weakDeflectionCorrected (A₀ M b : ℝ) : ℝ :=
  Real.pi * (A₀ - 1) + 4 * A₀ ^ 4 * M / b

theorem weakDeflectionCorrected_def (A₀ M b : ℝ) :
    weakDeflectionCorrected A₀ M b = Real.pi * (A₀ - 1) + 4 * A₀ ^ 4 * M / b := by rfl

@[simp]
theorem weakDeflectionCorrected_apply (A₀ M b : ℝ) :
    weakDeflectionCorrected A₀ M b = Real.pi * (A₀ - 1) + 4 * A₀ ^ 4 * M / b := by rfl

/-- Positivity of `weakDeflectionPaper` for `A₀ > 0, M > 0, b > 0` (`Fig. 2`, `wd1.pdf`). -/
theorem weakDeflectionPaper_pos {A₀ M b : ℝ} (hA : 0 < A₀) (hM : 0 < M) (hb : 0 < b) :
    0 < weakDeflectionPaper A₀ M b := by
  rw [weakDeflectionPaper_def]
  have hpi := Real.pi_pos
  positivity

/-- For fixed `A₀ > 0, M > 0`, `weakDeflectionPaper` is strictly decreasing in impact parameter
`b > 0` (`Fig. 2`, `wd1.pdf`, `main.tex:477–483`). -/
theorem weakDeflectionPaper_strictAntiOn_b {A₀ M : ℝ} (hA : 0 < A₀) (hM : 0 < M) :
    StrictAntiOn (fun b : ℝ ↦ weakDeflectionPaper A₀ M b) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have h1 : 0 < b₁ := hb₁
  dsimp only
  rw [weakDeflectionPaper_def, weakDeflectionPaper_def]
  have hc1 : 0 < 4 * A₀ * M := by positivity
  have hc2 : 0 < 3 * Real.pi * A₀ ^ 3 * M ^ 2 / 4 := by positivity [Real.pi_pos]
  have ht1 : 4 * A₀ * M / b₂ < 4 * A₀ * M / b₁ := div_lt_div_of_pos_left hc1 h1 hlt
  have hb2_lt : b₁ ^ 2 < b₂ ^ 2 := pow_lt_pow_left₀ hlt h1.le (by norm_num)
  have ht2 : 3 * Real.pi * A₀ ^ 3 * M ^ 2 / (4 * b₂ ^ 2) <
      3 * Real.pi * A₀ ^ 3 * M ^ 2 / (4 * b₁ ^ 2) := by
    rw [show 3 * Real.pi * A₀ ^ 3 * M ^ 2 / (4 * b₂ ^ 2) =
        (3 * Real.pi * A₀ ^ 3 * M ^ 2 / 4) / b₂ ^ 2 by ring,
      show 3 * Real.pi * A₀ ^ 3 * M ^ 2 / (4 * b₁ ^ 2) =
        (3 * Real.pi * A₀ ^ 3 * M ^ 2 / 4) / b₁ ^ 2 by ring]
    exact div_lt_div_of_pos_left hc2 (sq_pos_of_pos h1) hb2_lt
  linarith

/-- For fixed `M > 0, b > 0`, `weakDeflectionPaper` is strictly increasing in `A₀ > 0`
(`Fig. 2`, `wd1.pdf`). -/
theorem weakDeflectionPaper_strictMonoOn_A0 {M b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    StrictMonoOn (fun A₀ : ℝ ↦ weakDeflectionPaper A₀ M b) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  have h1 : 0 < A₁ := hA₁
  dsimp only
  rw [weakDeflectionPaper_def, weakDeflectionPaper_def]
  have hpow : A₁ ^ 3 < A₂ ^ 3 := pow_lt_pow_left₀ hlt h1.le (by norm_num)
  have ht1 : 4 * A₁ * M / b < 4 * A₂ * M / b :=
    div_lt_div_of_pos_right (by nlinarith) hb
  have hc2 : 0 < 3 * Real.pi * M ^ 2 / (4 * b ^ 2) := by positivity [Real.pi_pos]
  have ht2 : 3 * Real.pi * A₁ ^ 3 * M ^ 2 / (4 * b ^ 2) <
      3 * Real.pi * A₂ ^ 3 * M ^ 2 / (4 * b ^ 2) := by
    rw [show 3 * Real.pi * A₁ ^ 3 * M ^ 2 / (4 * b ^ 2) =
        (3 * Real.pi * M ^ 2 / (4 * b ^ 2)) * A₁ ^ 3 by ring,
      show 3 * Real.pi * A₂ ^ 3 * M ^ 2 / (4 * b ^ 2) =
        (3 * Real.pi * M ^ 2 / (4 * b ^ 2)) * A₂ ^ 3 by ring]
    exact mul_lt_mul_of_pos_left hpow hc2
  linarith

/-- The repaired weak deflection `weakDeflectionCorrected` is strictly decreasing in `b > 0`
(for `A₀ ≠ 0, M > 0`), strictly increasing in `A₀ > 0`, and positive for `A₀ ≥ 1, M > 0, b > 0`. -/
theorem weakDeflectionCorrected_fig2_properties :
    (∀ A₀ M : ℝ, A₀ ≠ 0 → 0 < M →
      StrictAntiOn (fun b : ℝ ↦ weakDeflectionCorrected A₀ M b) (Set.Ioi 0)) ∧
    (∀ M b : ℝ, 0 < M → 0 < b →
      StrictMonoOn (fun A₀ : ℝ ↦ weakDeflectionCorrected A₀ M b) (Set.Ioi 0)) ∧
    (∀ A₀ M b : ℝ, 1 ≤ A₀ → 0 < M → 0 < b →
      0 < weakDeflectionCorrected A₀ M b) := by
  refine ⟨fun A₀ M hA hM b₁ hb₁ b₂ hb₂ hlt ↦ ?_,
    fun M b hM hb A₁ hA₁ A₂ hA₂ hlt ↦ ?_,
    fun A₀ M b hA1 hM hb ↦ ?_⟩
  · dsimp only
    rw [weakDeflectionCorrected_def, weakDeflectionCorrected_def]
    have hA4 : 0 < A₀ ^ 4 := by
      have hs : 0 < A₀ ^ 2 := sq_pos_of_ne_zero hA
      nlinarith
    have hc : 0 < 4 * A₀ ^ 4 * M := by positivity
    have hdiv : 4 * A₀ ^ 4 * M / b₂ < 4 * A₀ ^ 4 * M / b₁ :=
      div_lt_div_of_pos_left hc hb₁ hlt
    linarith
  · dsimp only
    rw [weakDeflectionCorrected_def, weakDeflectionCorrected_def]
    have h1 : 0 < A₁ := hA₁
    have hpow : A₁ ^ 4 < A₂ ^ 4 := pow_lt_pow_left₀ hlt h1.le (by norm_num)
    have hpi := Real.pi_pos
    have h1 : Real.pi * (A₁ - 1) < Real.pi * (A₂ - 1) := by nlinarith
    have hc : 0 < 4 * M / b := by positivity
    have h2 : 4 * A₁ ^ 4 * M / b < 4 * A₂ ^ 4 * M / b := by
      rw [show 4 * A₁ ^ 4 * M / b = (4 * M / b) * A₁ ^ 4 by ring,
        show 4 * A₂ ^ 4 * M / b = (4 * M / b) * A₂ ^ 4 by ring]
      exact mul_lt_mul_of_pos_left hpow hc
    linarith
  · rw [weakDeflectionCorrected_def]
    have hpi : 0 ≤ Real.pi * (A₀ - 1) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hA1)
    have hA0 : 0 < A₀ := lt_of_lt_of_le zero_lt_one hA1
    have h2 : 0 < 4 * A₀ ^ 4 * M / b := by positivity
    linarith

/-- Concrete `Fig. 2` (`wd1.pdf`) witness at `M = 1`:
`0 < weakDeflectionPaper (1/2) 1 4 < weakDeflectionPaper (1/2) 1 2 < weakDeflectionPaper 1 1 2`. -/
theorem weakDeflection_fig2_witness :
    0 < weakDeflectionPaper (1 / 2) 1 4 ∧
      weakDeflectionPaper (1 / 2) 1 4 < weakDeflectionPaper (1 / 2) 1 2 ∧
      weakDeflectionPaper (1 / 2) 1 2 < weakDeflectionPaper 1 1 2 := by
  refine ⟨weakDeflectionPaper_pos (by norm_num) one_pos (by norm_num),
    weakDeflectionPaper_strictAntiOn_b (by norm_num) one_pos (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 0) (by norm_num),
    weakDeflectionPaper_strictMonoOn_A0 one_pos (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num)⟩

/-- PPN solar-limb deflection angle `θ = ((1 + γ) / 2) δ_GR` (`main.tex:485`). -/
def ppnDeflectionAngle (γ δ_GR : ℝ) : ℝ :=
  ((1 + γ) / 2) * δ_GR

theorem ppnDeflectionAngle_def (γ δ_GR : ℝ) :
    ppnDeflectionAngle γ δ_GR = ((1 + γ) / 2) * δ_GR := by rfl

@[simp]
theorem ppnDeflectionAngle_apply (γ δ_GR : ℝ) :
    ppnDeflectionAngle γ δ_GR = ((1 + γ) / 2) * δ_GR := by rfl

/-- Linearized PPN inversion (`main.tex:491`): `A₀ δ_GR = ((1 + γ)/2) δ_GR ↔ A₀ = (1 + γ)/2`. -/
theorem ppn_linearized_A0_iff {A₀ γ δ_GR : ℝ} (hδ : δ_GR ≠ 0) :
    A₀ * δ_GR = ppnDeflectionAngle γ δ_GR ↔ A₀ = (1 + γ) / 2 := by
  rw [ppnDeflectionAngle_def]
  exact mul_left_inj' hδ

/-- Exact interval transport `γ ∈ [γ₀ - Δγ, γ₀ + Δγ] ↔ (1 + γ)/2 ∈ [(1+γ₀)/2 - Δγ/2, ...]`. -/
theorem ppn_A0_interval_iff (γ γ₀ Δγ : ℝ) :
    γ ∈ Set.Icc (γ₀ - Δγ) (γ₀ + Δγ) ↔
      (1 + γ) / 2 ∈ Set.Icc ((1 + γ₀) / 2 - Δγ / 2) ((1 + γ₀) / 2 + Δγ / 2) := by
  simp only [Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Solar-limb PPN constraint (`main.tex:487, 491, 496`):
`γ = 0.99992 ± 0.00012` gives `(1 + γ)/2 = 0.99996 ± 0.00006`. -/
theorem ppn_A0_solar_constraint :
    ((1 + (0.99992 : ℝ)) / 2 = 0.99996 ∧ (0.00012 : ℝ) / 2 = 0.00006) ∧
      ∀ γ : ℝ, γ ∈ Set.Icc ((0.99992 : ℝ) - 0.00012) (0.99992 + 0.00012) ↔
        (1 + γ) / 2 ∈ Set.Icc ((0.99996 : ℝ) - 0.00006) (0.99996 + 0.00006) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun γ ↦ ?_⟩
  have h := ppn_A0_interval_iff γ 0.99992 0.00012
  norm_num at h ⊢
  exact h

/-- Rigorous bound on the neglected `O(δ_GR²)` solar-limb term (`main.tex:491`):
at `δ_GR = 8.492 × 10⁻⁶` and `0 ≤ A₀ ≤ 1.0001`, both the exact shift `(3 π A₀³ / 64) δ_GR` and
the paper's printed shift `(3 π A₀³ / 16) δ_GR` lie in `[0, 6 × 10⁻⁶)` (an order of magnitude
below `6 × 10⁻⁵`), so solutions to either equation satisfy `|A₀ - (1 + γ) / 2| < 6 × 10⁻⁶`. -/
theorem ppn_quadratic_residual_bound {A₀ γ : ℝ} (hA0 : 0 ≤ A₀) (hA1 : A₀ ≤ 1.0001) :
    let δ_GR : ℝ := 8.492e-6
    0 ≤ (3 * Real.pi * A₀ ^ 3 / 64) * δ_GR ∧
      (3 * Real.pi * A₀ ^ 3 / 64) * δ_GR ≤ (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR ∧
      (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR < 6e-6 ∧
      (A₀ * δ_GR + (3 * Real.pi * A₀ ^ 3 / 64) * δ_GR ^ 2 = ppnDeflectionAngle γ δ_GR →
        |A₀ - (1 + γ) / 2| < 6e-6) ∧
      (A₀ * δ_GR + (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR ^ 2 = ppnDeflectionAngle γ δ_GR →
        |A₀ - (1 + γ) / 2| < 6e-6) := by
  intro δ_GR
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hA3_nonneg : 0 ≤ A₀ ^ 3 := pow_nonneg hA0 3
  have hA3_le : A₀ ^ 3 ≤ (1.0001 : ℝ) ^ 3 := pow_le_pow_left₀ hA0 hA1 3
  have hδ_pos : 0 < δ_GR := by norm_num [δ_GR]
  have hlb64 : 0 ≤ (3 * Real.pi * A₀ ^ 3 / 64) * δ_GR := by positivity
  have hlb16 : 0 ≤ (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR := by positivity
  have hle_rel : (3 * Real.pi * A₀ ^ 3 / 64) * δ_GR ≤ (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR := by
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hpi_pos.le)
      (mul_nonneg hA3_nonneg hδ_pos.le)]
  have hub16 : (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR < 6e-6 := by
    have h1 : (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR ≤
        (3 * 3.141593 * (1.0001 : ℝ) ^ 3 / 16) * δ_GR := by gcongr
    have h2 : (3 * 3.141593 * (1.0001 : ℝ) ^ 3 / 16) * (8.492e-6 : ℝ) < 6e-6 := by norm_num
    exact h1.trans_lt h2
  refine ⟨hlb64, hle_rel, hub16, fun heq64 ↦ ?_, fun heq16 ↦ ?_⟩
  · rw [ppnDeflectionAngle_def] at heq64
    have hdiff : ((1 + γ) / 2 - A₀) * δ_GR = (3 * Real.pi * A₀ ^ 3 / 64) * δ_GR * δ_GR := by
      linarith
    have hcancel : (1 + γ) / 2 - A₀ = (3 * Real.pi * A₀ ^ 3 / 64) * δ_GR :=
      mul_right_cancel₀ hδ_pos.ne' (by linarith)
    rw [abs_sub_comm, hcancel, abs_of_nonneg hlb64]
    exact hle_rel.trans_lt hub16
  · rw [ppnDeflectionAngle_def] at heq16
    have hdiff : ((1 + γ) / 2 - A₀) * δ_GR = (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR * δ_GR := by
      linarith
    have hcancel : (1 + γ) / 2 - A₀ = (3 * Real.pi * A₀ ^ 3 / 16) * δ_GR :=
      mul_right_cancel₀ hδ_pos.ne' (by linarith)
    rw [abs_sub_comm, hcancel, abs_of_nonneg hlb16]
    exact hub16

/-- Comparison with the corrected leading-order LGT deflection `π (A₀ - 1) + A₀⁴ δ_GR`
(from Errata 2b–2c): `A₀ = 1` remains exact for `γ = 1`, while for `γ ∈ 0.99992 ± 0.00012`
and `δ_GR = 8.492 × 10⁻⁶`, every `A₀ ≥ 0` satisfying `π (A₀ - 1) + A₀⁴ δ_GR = ppnDeflectionAngle`
obeys `|A₀ - 1| < 3 × 10⁻¹⁰`. -/
theorem ppn_corrected_weak_deflection_comparison {A₀ γ : ℝ} (hA0 : 0 ≤ A₀)
    (hγ : γ ∈ Set.Icc ((0.99992 : ℝ) - 0.00012) (0.99992 + 0.00012)) :
    let δ_GR : ℝ := 8.492e-6
    Real.pi * ((1 : ℝ) - 1) + (1 : ℝ) ^ 4 * δ_GR = ppnDeflectionAngle 1 δ_GR ∧
      (Real.pi * (A₀ - 1) + A₀ ^ 4 * δ_GR = ppnDeflectionAngle γ δ_GR →
        |A₀ - 1| < 3e-10) := by
  intro δ_GR
  refine ⟨by rw [ppnDeflectionAngle_def]; ring, fun heq ↦ ?_⟩
  rw [ppnDeflectionAngle_def] at heq
  have hpoly : A₀ ^ 4 - 1 = (A₀ - 1) * (A₀ ^ 3 + A₀ ^ 2 + A₀ + 1) := by ring
  have hfac : (A₀ - 1) * (Real.pi + (A₀ ^ 3 + A₀ ^ 2 + A₀ + 1) * δ_GR) =
      ((γ - 1) / 2) * δ_GR := by
    linear_combination heq - δ_GR * hpoly
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hδ_pos : 0 < δ_GR := by norm_num [δ_GR]
  have hden_ge : (3.141592 : ℝ) < Real.pi + (A₀ ^ 3 + A₀ ^ 2 + A₀ + 1) * δ_GR := by
    have hp : 0 ≤ (A₀ ^ 3 + A₀ ^ 2 + A₀ + 1) * δ_GR := by positivity
    exact lt_of_lt_of_le hpi_lo (le_add_of_nonneg_right hp)
  have habs_eq : |A₀ - 1| * (Real.pi + (A₀ ^ 3 + A₀ ^ 2 + A₀ + 1) * δ_GR) =
      |(γ - 1) / 2| * δ_GR := by
    have hpos_den : 0 < Real.pi + (A₀ ^ 3 + A₀ ^ 2 + A₀ + 1) * δ_GR :=
      lt_trans (by norm_num) hden_ge
    have := congrArg abs hfac
    rw [abs_mul, abs_mul, abs_of_pos hpos_den, abs_of_pos hδ_pos] at this
    exact this
  have hγ_abs : |(γ - 1) / 2| ≤ 0.0001 := by
    rw [abs_le]
    constructor <;> linarith [hγ.1, hγ.2]
  have hmul_le : |A₀ - 1| * 3.141592 ≤ 0.0001 * 8.492e-6 := by
    calc |A₀ - 1| * 3.141592
        ≤ |A₀ - 1| * (Real.pi + (A₀ ^ 3 + A₀ ^ 2 + A₀ + 1) * δ_GR) := by
          exact mul_le_mul_of_nonneg_left hden_ge.le (abs_nonneg _)
      _ = |(γ - 1) / 2| * δ_GR := habs_eq
      _ ≤ 0.0001 * 8.492e-6 := by
          exact mul_le_mul_of_nonneg_right hγ_abs hδ_pos.le
  linarith

end SolarLimbPPN

section StrongLensEquationAndEinsteinRings

/-- Lens equation RHS `θ - (D_LS / D_OS) Δα_n` (`eq:lensEq_0`, `main.tex:810`). -/
def strongLensEqRhs (θ Δα D_LS D_OS : ℝ) : ℝ :=
  θ - (D_LS / D_OS) * Δα

theorem strongLensEqRhs_def (θ Δα D_LS D_OS : ℝ) :
    strongLensEqRhs θ Δα D_LS D_OS = θ - (D_LS / D_OS) * Δα := by rfl

/-- Strong-deflection logarithmic approximation `-a_bar ln(θ D_OL / b_c - 1) + k_bar`. -/
def strongDeflectionApprox (a_bar k_bar b_c D_OL θ : ℝ) : ℝ :=
  -a_bar * Real.log (θ * D_OL / b_c - 1) + k_bar

theorem strongDeflectionApprox_def (a_bar k_bar b_c D_OL θ : ℝ) :
    strongDeflectionApprox a_bar k_bar b_c D_OL θ =
      -a_bar * Real.log (θ * D_OL / b_c - 1) + k_bar := by rfl

/-- Offset parameter `ε_n = exp((k_bar - 2 n π) / a_bar)` (`eq:en`, `main.tex:820`). -/
def strongEpsilon (a_bar k_bar : ℝ) (n : ℝ) : ℝ :=
  Real.exp ((k_bar - 2 * n * Real.pi) / a_bar)

theorem strongEpsilon_def (a_bar k_bar : ℝ) (n : ℝ) :
    strongEpsilon a_bar k_bar n = Real.exp ((k_bar - 2 * n * Real.pi) / a_bar) := by rfl

theorem strongEpsilon_pos (a_bar k_bar n : ℝ) : 0 < strongEpsilon a_bar k_bar n :=
  Real.exp_pos _

/-- Zeroth-order `n`-loop image angle `θ_n^0 = (b_c / D_OL) (1 + ε_n)`
(`eq:thetan0`, `main.tex:815`). -/
def strongThetaN0 (a_bar k_bar b_c D_OL : ℝ) (n : ℝ) : ℝ :=
  (b_c / D_OL) * (1 + strongEpsilon a_bar k_bar n)

theorem strongThetaN0_def (a_bar k_bar b_c D_OL : ℝ) (n : ℝ) :
    strongThetaN0 a_bar k_bar b_c D_OL n =
      (b_c / D_OL) * (1 + strongEpsilon a_bar k_bar n) := by rfl

/-- Asymptotic innermost shadow angle `θ_∞ = b_c / D_OL` (`main.tex:864`). -/
def strongThetaInf (b_c D_OL : ℝ) : ℝ := b_c / D_OL

theorem strongThetaInf_def (b_c D_OL : ℝ) :
    strongThetaInf b_c D_OL = b_c / D_OL := by rfl

theorem strongThetaInf_lt_strongThetaN0 {a_bar k_bar b_c D_OL : ℝ} (hb : 0 < b_c)
    (hD : 0 < D_OL) (n : ℝ) :
    strongThetaInf b_c D_OL < strongThetaN0 a_bar k_bar b_c D_OL n := by
  rw [strongThetaInf_def, strongThetaN0_def]
  have hε := strongEpsilon_pos a_bar k_bar n
  nlinarith [div_pos hb hD]

/-- Exact characterization of `θ_n^0` as the solution of `α(θ) = 2 n π`
(`eq:thetan0`, `eq:en`, `main.tex:815–820`). -/
theorem strongDeflectionApprox_eq_two_pi_mul_iff {a_bar k_bar b_c D_OL θ : ℝ} (ha : a_bar ≠ 0)
    (hb : 0 < b_c) (hD : 0 < D_OL) (hθ : b_c / D_OL < θ) (n : ℝ) :
    strongDeflectionApprox a_bar k_bar b_c D_OL θ = 2 * n * Real.pi ↔
      θ = strongThetaN0 a_bar k_bar b_c D_OL n := by
  have harg_pos : 0 < θ * D_OL / b_c - 1 := by
    have h1 : 1 < θ * D_OL / b_c := (one_lt_div hb).mpr ((div_lt_iff₀ hD).mp hθ)
    linarith
  rw [strongDeflectionApprox_def, strongThetaN0_def, strongEpsilon_def]
  have hlog_iff : -a_bar * Real.log (θ * D_OL / b_c - 1) + k_bar = 2 * n * Real.pi ↔
      Real.log (θ * D_OL / b_c - 1) = (k_bar - 2 * n * Real.pi) / a_bar := by
    constructor <;> intro h
    · exact eq_div_of_mul_eq ha (by linarith)
    · have := congrArg (fun z ↦ a_bar * z) h
      rw [mul_div_cancel₀ _ ha] at this
      linarith
  rw [hlog_iff]
  constructor
  · intro h
    have hexp := congrArg Real.exp h
    rw [Real.exp_log harg_pos] at hexp
    have hθ_eq : θ * D_OL / b_c = 1 + Real.exp ((k_bar - 2 * n * Real.pi) / a_bar) := by
      linarith
    field_simp [hb.ne', hD.ne'] at hθ_eq ⊢
    exact hθ_eq
  · intro h
    rw [h]
    have hexp_eq : (b_c / D_OL) * (1 + Real.exp ((k_bar - 2 * n * Real.pi) / a_bar)) *
        D_OL / b_c - 1 = Real.exp ((k_bar - 2 * n * Real.pi) / a_bar) := by
      field_simp [hb.ne', hD.ne']
      ring
    rw [hexp_eq, Real.log_exp]

/-- Derivative of `Δα_n(θ) = α(θ) - 2 n π` at `θ_n^0` equals `-(a_bar D_OL / (b_c ε_n))`,
justifying `eq:Deltalpha_n` (`main.tex:825`). -/
theorem strongDeflectionApprox_sub_hasDerivAt {a_bar k_bar b_c D_OL : ℝ} (hb : 0 < b_c)
    (hD : 0 < D_OL) (n : ℝ) :
    let θ₀ := strongThetaN0 a_bar k_bar b_c D_OL n
    let ε := strongEpsilon a_bar k_bar n
    HasDerivAt (fun θ : ℝ ↦ strongDeflectionApprox a_bar k_bar b_c D_OL θ - 2 * n * Real.pi)
      (-(a_bar * D_OL / (b_c * ε))) θ₀ := by
  intro θ₀ ε
  have hε_pos : 0 < ε := strongEpsilon_pos a_bar k_bar n
  have harg_at : θ₀ * D_OL / b_c - 1 = ε := by
    dsimp only [θ₀, ε]
    rw [strongThetaN0_def]
    field_simp [hb.ne', hD.ne']
    ring
  have harg : HasDerivAt (fun θ : ℝ ↦ θ * D_OL / b_c - 1) (D_OL / b_c) θ₀ := by
    have hid := ((hasDerivAt_id θ₀).mul_const D_OL).div_const b_c
    simpa [one_mul] using hid.sub_const (1 : ℝ)
  have hlog := (harg.log (harg_at ▸ hε_pos.ne')).const_mul (-a_bar)
  have hfull := (hlog.add_const k_bar).sub_const (2 * n * Real.pi)
  have hfun : (fun θ : ℝ ↦ -a_bar * Real.log (θ * D_OL / b_c - 1) + k_bar - 2 * n * Real.pi) =
      fun θ : ℝ ↦ strongDeflectionApprox a_bar k_bar b_c D_OL θ - 2 * n * Real.pi := by
    funext θ; rw [strongDeflectionApprox_def]
  rw [hfun, harg_at] at hfull
  refine hfull.congr_deriv ?_
  field_simp [hb.ne', hε_pos.ne']

/-- Substitution of `Δα_n = -(a_bar D_OL / (b_c ε_n)) (θ - θ_n^0)` into `eq:lensEq_0` yields
`eq:lensEq_2`: `θ + (a_bar D_LS D_OL / (b_c ε_n D_OS)) (θ - θ_n^0)` (`main.tex:830`). -/
theorem strongLensEq_linearized_eq (a_bar b_c ε D_OL D_LS D_OS θ θ₀ : ℝ) :
    strongLensEqRhs θ (-(a_bar * D_OL / (b_c * ε)) * (θ - θ₀)) D_LS D_OS =
      θ + (a_bar * D_LS * D_OL / (b_c * ε * D_OS)) * (θ - θ₀) := by
  rw [strongLensEqRhs_def]
  ring

/-- Angular position `θ_n` of the `n`-th relativistic image (`eq:theta_n`, `main.tex:835`). -/
def strongThetaN (a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ) (n : ℝ) : ℝ :=
  let θ₀ := strongThetaN0 a_bar k_bar b_c D_OL n
  let ε := strongEpsilon a_bar k_bar n
  θ₀ + b_c * ε * (ψ - θ₀) * D_OS / (a_bar * D_LS * D_OL)

theorem strongThetaN_def (a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ) (n : ℝ) :
    strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ n =
      strongThetaN0 a_bar k_bar b_c D_OL n +
        b_c * strongEpsilon a_bar k_bar n * (ψ - strongThetaN0 a_bar k_bar b_c D_OL n) * D_OS /
          (a_bar * D_LS * D_OL) := by rfl

/-- Exact algebraic solution to `eq:lensEq_2`, plus the `O(κ²)` approximation bound justifying
`eq:theta_n` (`main.tex:835`) when `κ = b_c ε_n D_OS / (a_bar D_LS D_OL) ≪ 1` (`D_OL ≫ b_c`). -/
theorem strongLensEq_linearized_solve {a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ}
    (ha : a_bar ≠ 0) (hb : b_c ≠ 0) (hOL : D_OL ≠ 0) (hLS : D_LS ≠ 0) (hOS : D_OS ≠ 0)
    (n : ℝ) :
    let θ₀ := strongThetaN0 a_bar k_bar b_c D_OL n
    let ε := strongEpsilon a_bar k_bar n
    let κ := b_c * ε * D_OS / (a_bar * D_LS * D_OL)
    let θ_exact := θ₀ + (κ / (1 + κ)) * (ψ - θ₀)
    (1 + κ ≠ 0 → θ_exact + (a_bar * D_LS * D_OL / (b_c * ε * D_OS)) * (θ_exact - θ₀) = ψ) ∧
      (1 + κ ≠ 0 →
        strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ n - θ_exact =
          (κ ^ 2 / (1 + κ)) * (ψ - θ₀)) ∧
      (strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ n +
          (a_bar * D_LS * D_OL / (b_c * ε * D_OS)) *
            (strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ n - θ₀) - ψ =
        κ * (ψ - θ₀)) := by
  intro θ₀ ε κ θ_exact
  have hε : ε ≠ 0 := (strongEpsilon_pos a_bar k_bar n).ne'
  have hκ_ne : κ ≠ 0 := by dsimp only [κ]; positivity
  refine ⟨fun h1κ ↦ ?_, fun h1κ ↦ ?_, ?_⟩
  · have hinv : a_bar * D_LS * D_OL / (b_c * ε * D_OS) = κ⁻¹ := by
      dsimp only [κ]
      rw [inv_div]
    dsimp only [θ_exact]
    rw [hinv]
    field_simp [hκ_ne, h1κ]
    ring
  · rw [strongThetaN_def]
    change θ₀ + b_c * ε * (ψ - θ₀) * D_OS / (a_bar * D_LS * D_OL) -
        (θ₀ + κ / (1 + κ) * (ψ - θ₀)) =
      κ ^ 2 / (1 + κ) * (ψ - θ₀)
    have hrew : b_c * ε * (ψ - θ₀) * D_OS / (a_bar * D_LS * D_OL) = κ * (ψ - θ₀) := by
      dsimp only [κ]; ring
    rw [hrew]
    field_simp [h1κ]
    ring
  · rw [strongThetaN_def]
    change θ₀ + b_c * ε * (ψ - θ₀) * D_OS / (a_bar * D_LS * D_OL) +
        a_bar * D_LS * D_OL / (b_c * ε * D_OS) *
          (θ₀ + b_c * ε * (ψ - θ₀) * D_OS / (a_bar * D_LS * D_OL) - θ₀) - ψ =
      κ * (ψ - θ₀)
    dsimp only [κ]
    field_simp [ha, hb, hOL, hLS, hOS, hε]
    ring

/-- When `ψ = θ_n^0`, the relativistic image coincides with the source (`main.tex:837`). -/
theorem strongThetaN_source_coincides (a_bar k_bar b_c D_OL D_LS D_OS : ℝ) (n : ℝ) :
    strongThetaN a_bar k_bar b_c D_OL D_LS D_OS (strongThetaN0 a_bar k_bar b_c D_OL n) n =
      strongThetaN0 a_bar k_bar b_c D_OL n := by
  rw [strongThetaN_def, sub_self, mul_zero, zero_mul, zero_div, add_zero]

/-- Positivity and strict monotonicity of `θ_n(ψ)` for `ψ ≥ 0` in the small-`κ` regime
`0 < b_c ε_n D_OS < a_bar D_LS D_OL` (`main.tex:837`). -/
theorem strongThetaN_pos_of_nonneg {a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ}
    (ha : 0 < a_bar) (hb : 0 < b_c) (hOL : 0 < D_OL) (hLS : 0 < D_LS) (hOS : 0 < D_OS)
    (n : ℝ) (hκ : b_c * strongEpsilon a_bar k_bar n * D_OS < a_bar * D_LS * D_OL)
    (hψ : 0 ≤ ψ) :
    0 < strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ n := by
  rw [strongThetaN_def]
  set θ₀ := strongThetaN0 a_bar k_bar b_c D_OL n
  set ε := strongEpsilon a_bar k_bar n
  have hθ₀ : 0 < θ₀ := mul_pos (div_pos hb hOL) (by linarith [strongEpsilon_pos a_bar k_bar n])
  have hden : 0 < a_bar * D_LS * D_OL := by positivity
  have hκ0 : 0 < b_c * ε * D_OS / (a_bar * D_LS * D_OL) := by
    have hε : 0 < ε := strongEpsilon_pos a_bar k_bar n
    positivity
  have hκ1 : b_c * ε * D_OS / (a_bar * D_LS * D_OL) < 1 := (div_lt_one hden).mpr hκ
  have hid : θ₀ + b_c * ε * (ψ - θ₀) * D_OS / (a_bar * D_LS * D_OL) =
      (1 - b_c * ε * D_OS / (a_bar * D_LS * D_OL)) * θ₀ +
        (b_c * ε * D_OS / (a_bar * D_LS * D_OL)) * ψ := by
    ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hκ1) hθ₀) (mul_nonneg hκ0.le hψ)

/-- Intermediate Einstein ring expression (`eq:theta_nE_0`, `main.tex:840`). -/
def strongEinsteinRingApprox0 (a_bar k_bar b_c D_OL D_LS D_OS : ℝ) (n : ℝ) : ℝ :=
  (1 - b_c * strongEpsilon a_bar k_bar n * D_OS / (a_bar * D_LS * D_OL)) *
    strongThetaN0 a_bar k_bar b_c D_OL n

/-- Leading Einstein ring angular radius `θ_n^E = b_c (1 + ε_n) / D_OL`
(`eq:thetanE_1`, `main.tex:845`). -/
def strongEinsteinRing (a_bar k_bar b_c D_OL : ℝ) (n : ℝ) : ℝ :=
  b_c * (1 + strongEpsilon a_bar k_bar n) / D_OL

theorem strongEinsteinRingApprox0_eq_psi_zero (a_bar k_bar b_c D_OL D_LS D_OS : ℝ) (n : ℝ) :
    strongThetaN a_bar k_bar b_c D_OL D_LS D_OS 0 n =
      strongEinsteinRingApprox0 a_bar k_bar b_c D_OL D_LS D_OS n := by
  rw [strongThetaN_def, strongEinsteinRingApprox0]
  ring

theorem strongEinsteinRing_eq_strongThetaN0 (a_bar k_bar b_c D_OL : ℝ) (n : ℝ) :
    strongEinsteinRing a_bar k_bar b_c D_OL n = strongThetaN0 a_bar k_bar b_c D_OL n := by
  rw [strongEinsteinRing, strongThetaN0_def]
  ring

theorem strongEinsteinRingApprox0_sub_strongEinsteinRing
    (a_bar k_bar b_c D_OL D_LS D_OS : ℝ) (n : ℝ) :
    strongEinsteinRingApprox0 a_bar k_bar b_c D_OL D_LS D_OS n -
        strongEinsteinRing a_bar k_bar b_c D_OL n =
      -(b_c * strongEpsilon a_bar k_bar n * D_OS / (a_bar * D_LS * D_OL)) *
        strongThetaN0 a_bar k_bar b_c D_OL n := by
  rw [strongEinsteinRingApprox0, strongEinsteinRing_eq_strongThetaN0]
  ring

/-- LGT strong-lensing offset `ε_n(A₀)`. -/
def lgtStrongEpsilon (A₀ : ℝ) (n : ℝ) : ℝ :=
  strongEpsilon |A₀| (lgtStrongKbar A₀) n

/-- LGT `n`-th relativistic Einstein ring angular radius `θ_n^E(A₀)` (`eq:thetanE_1`, Fig. 6). -/
def lgtEinsteinRing (A₀ mS mP D_OL : ℝ) (n : ℝ) : ℝ :=
  strongEinsteinRing |A₀| (lgtStrongKbar A₀) (lgtCriticalImpact A₀ mS mP) D_OL n

/-- Exact simplified exponent for `lgtStrongEpsilon A₀ n` when `0 < A₀`:
`ε_n(A₀) = exp(ln 6 + 4 ln(3 - √3) - (2 n + 1) π / A₀)`. -/
theorem lgtStrongEpsilon_eq {A₀ : ℝ} (hA : 0 < A₀) (n : ℝ) :
    lgtStrongEpsilon A₀ n =
      Real.exp (Real.log 6 + 4 * Real.log (3 - Real.sqrt 3) - (2 * n + 1) * Real.pi / A₀) := by
  rw [lgtStrongEpsilon, strongEpsilon_def, lgtStrongKbar_eq, abs_of_pos hA]
  congr 1
  field_simp [hA.ne']
  ring

/-- `lgtStrongEpsilon A₀ n` is strictly increasing in `A₀ > 0` for all `n ≥ 0`. -/
theorem lgtStrongEpsilon_strictMonoOn {n : ℝ} (hn : 0 ≤ n) :
    StrictMonoOn (fun A₀ : ℝ ↦ lgtStrongEpsilon A₀ n) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  have h1 : 0 < A₁ := hA₁
  have h2 : 0 < A₂ := hA₂
  dsimp only
  rw [lgtStrongEpsilon_eq h1, lgtStrongEpsilon_eq h2, Real.exp_lt_exp]
  have hnum : 0 < (2 * n + 1) * Real.pi := by positivity [Real.pi_pos]
  have hdiv : (2 * n + 1) * Real.pi / A₂ < (2 * n + 1) * Real.pi / A₁ :=
    div_lt_div_of_pos_left hnum h1 hlt
  linarith

/-- Both `b_c(A₀)` and `ε_n(A₀)` strictly increase with `A₀ > 0`, so the LGT Einstein ring
angular radius `θ_n^E(A₀)` strictly increases with `A₀ > 0` (`Fig. 6`, `main.tex:857`). -/
theorem lgtEinsteinRing_strictMonoOn {mS mP D_OL n : ℝ} (hmS : 0 < mS) (hmP : mP ≠ 0)
    (hD : 0 < D_OL) (hn : 0 ≤ n) :
    StrictMonoOn (fun A₀ : ℝ ↦ lgtEinsteinRing A₀ mS mP D_OL n) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  have h1 : 0 < A₁ := hA₁
  have h2 : 0 < A₂ := hA₂
  dsimp only [lgtEinsteinRing, strongEinsteinRing]
  change lgtCriticalImpact A₁ mS mP * (1 + lgtStrongEpsilon A₁ n) / D_OL <
    lgtCriticalImpact A₂ mS mP * (1 + lgtStrongEpsilon A₂ n) / D_OL
  have hbc1_pos : 0 < lgtCriticalImpact A₁ mS mP := lgtCriticalImpact_pos h1 hmS hmP
  have hbc_lt : lgtCriticalImpact A₁ mS mP < lgtCriticalImpact A₂ mS mP := by
    rw [lgtCriticalImpact_eq_mass, lgtCriticalImpact_eq_mass]
    have hM := lgtMass_pos hmS hmP
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hpow : A₁ ^ 3 < A₂ ^ 3 := pow_lt_pow_left₀ hlt h1.le (by norm_num)
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) h3) hM]
  have hε1_pos : 0 < 1 + lgtStrongEpsilon A₁ n := by
    rw [lgtStrongEpsilon]
    linarith [strongEpsilon_pos |A₁| (lgtStrongKbar A₁) n]
  have hε_lt : 1 + lgtStrongEpsilon A₁ n < 1 + lgtStrongEpsilon A₂ n := by
    linarith [lgtStrongEpsilon_strictMonoOn hn hA₁ hA₂ hlt]
  exact div_lt_div_of_pos_right (mul_lt_mul'' hbc_lt hε_lt hbc1_pos.le hε1_pos.le) hD

/-- For `0 < A₀` and `A₀² ≤ 1` (`0 < A₀ ≤ 1`), the Schwarzschild Einstein ring (`A₀ = 1`) is
maximal (`main.tex:857`). -/
theorem lgtEinsteinRing_le_schw {A₀ mS mP D_OL n : ℝ} (hA0 : 0 < A₀) (hA1 : A₀ ^ 2 ≤ 1)
    (hmS : 0 < mS) (hmP : mP ≠ 0) (hD : 0 < D_OL) (hn : 0 ≤ n) :
    lgtEinsteinRing A₀ mS mP D_OL n ≤ lgtEinsteinRing 1 mS mP D_OL n := by
  have hle : A₀ ≤ 1 := by nlinarith
  exact (lgtEinsteinRing_strictMonoOn hmS hmP hD hn).monotoneOn hA0 zero_lt_one hle

end StrongLensEquationAndEinsteinRings

section MagnificationFluxRatioAndErratum4d

/-- Magnification `μ_n` of the `n`-th relativistic image (`eq:mun`, `main.tex:862`). -/
def strongMag (a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ) (n : ℝ) : ℝ :=
  b_c ^ 2 * strongEpsilon a_bar k_bar n * (1 + strongEpsilon a_bar k_bar n) * D_OS /
    (a_bar * ψ * D_LS * D_OL ^ 2)

theorem strongMag_def (a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ) (n : ℝ) :
    strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ n =
      b_c ^ 2 * strongEpsilon a_bar k_bar n * (1 + strongEpsilon a_bar k_bar n) * D_OS /
        (a_bar * ψ * D_LS * D_OL ^ 2) := by rfl

/-- Jacobian factorization of `μ_n` (`eq:mun`, `main.tex:862`):
`μ_n = (θ_n^0 / ψ) * (dψ/dθ_approx)^{-1}`, where `dψ/dθ` of the linearized lens map around
`θ_n^0` is `1 + a_bar D_LS D_OL / (b_c ε_n D_OS)` and simplifies under `D_OL ≫ b_c` to
`a_bar D_LS D_OL / (b_c ε_n D_OS)`. -/
theorem strongMag_eq_jac_factor {a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ}
    (ha : a_bar ≠ 0) (hb : b_c ≠ 0) (hOL : D_OL ≠ 0) (hLS : D_LS ≠ 0) (hOS : D_OS ≠ 0)
    (hψ : ψ ≠ 0) (n : ℝ) :
    let θ₀ := strongThetaN0 a_bar k_bar b_c D_OL n
    let ε := strongEpsilon a_bar k_bar n
    let dψ_full := 1 + a_bar * D_LS * D_OL / (b_c * ε * D_OS)
    HasDerivAt (fun θ : ℝ ↦
        strongLensEqRhs θ (strongDeflectionApprox a_bar k_bar b_c D_OL θ - 2 * n * Real.pi)
          D_LS D_OS) dψ_full θ₀ ∧
      (ψ / θ₀ * (a_bar * D_LS * D_OL / (b_c * ε * D_OS)))⁻¹ =
        strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ n := by
  intro θ₀ ε dψ_full
  have hb_pos : b_c ≠ 0 := hb
  have hε : ε ≠ 0 := (strongEpsilon_pos a_bar k_bar n).ne'
  refine ⟨?_, ?_⟩
  · have harg_at : θ₀ * D_OL / b_c - 1 = ε := by
      dsimp only [θ₀, ε]
      rw [strongThetaN0_def]
      field_simp [hb_pos, hOL]
      ring
    have hε_pos : 0 < ε := strongEpsilon_pos a_bar k_bar n
    have harg : HasDerivAt (fun θ : ℝ ↦ θ * D_OL / b_c - 1) (D_OL / b_c) θ₀ := by
      simpa [one_mul] using (((hasDerivAt_id θ₀).mul_const D_OL).div_const b_c).sub_const 1
    have hα := ((harg.log (harg_at ▸ hε_pos.ne')).const_mul (-a_bar)).add_const k_bar
      |>.sub_const (2 * n * Real.pi)
    have hfull := (hasDerivAt_id θ₀).fun_sub (hα.const_mul (D_LS / D_OS))
    have hfun : (fun θ : ℝ ↦
          θ - (D_LS / D_OS) * (-a_bar * Real.log (θ * D_OL / b_c - 1) + k_bar - 2 * n * Real.pi)) =
        fun θ : ℝ ↦
          strongLensEqRhs θ (strongDeflectionApprox a_bar k_bar b_c D_OL θ - 2 * n * Real.pi)
            D_LS D_OS := by
      funext θ
      rw [strongLensEqRhs_def, strongDeflectionApprox_def]
    dsimp only [id] at hfull
    rw [hfun] at hfull
    refine hfull.congr_deriv ?_
    rw [harg_at]
    dsimp only [dψ_full]
    field_simp [hb, hε, hOS]
    ring
  · rw [strongMag_def]
    dsimp only [θ₀, ε]
    rw [strongThetaN0_def]
    field_simp [ha, hb, hOL, hLS, hOS, hψ, hε]

/-- Higher-order relativistic images dim exponentially: `μ_{n+1} < μ_n` (`main.tex:864`). -/
theorem strongMag_strictAnti_nat {a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ}
    (ha : 0 < a_bar) (hb : 0 < b_c) (hOL : 0 < D_OL) (hLS : 0 < D_LS) (hOS : 0 < D_OS)
    (hψ : 0 < ψ) :
    StrictAnti (fun n : ℕ ↦ strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ n) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [strongMag_def, strongMag_def]
  have hε_lt : strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ) <
      strongEpsilon a_bar k_bar (n : ℝ) := by
    rw [strongEpsilon_def, strongEpsilon_def, Real.exp_lt_exp, Nat.cast_add, Nat.cast_one]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact div_lt_div_of_pos_right (by linarith) ha
  have h1 : 0 < strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ) := strongEpsilon_pos _ _ _
  have hnum : strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ) *
        (1 + strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ)) <
      strongEpsilon a_bar k_bar (n : ℝ) * (1 + strongEpsilon a_bar k_bar (n : ℝ)) := by
    nlinarith
  have hden_pos : 0 < a_bar * ψ * D_LS * D_OL ^ 2 := by positivity
  have hbc2_pos : 0 < b_c ^ 2 := sq_pos_of_ne_zero hb.ne'
  refine div_lt_div_of_pos_right ?_ hden_pos
  calc b_c ^ 2 * strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ) *
        (1 + strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ)) * D_OS
      = (b_c ^ 2 * (strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ) *
          (1 + strongEpsilon a_bar k_bar ((n + 1 : ℕ) : ℝ)))) * D_OS := by ring
    _ < (b_c ^ 2 * (strongEpsilon a_bar k_bar (n : ℝ) *
          (1 + strongEpsilon a_bar k_bar (n : ℝ)))) * D_OS :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hnum hbc2_pos) hOS
    _ = b_c ^ 2 * strongEpsilon a_bar k_bar (n : ℝ) *
          (1 + strongEpsilon a_bar k_bar (n : ℝ)) * D_OS := by ring

private lemma strongEpsilon_eq_mul_pow (a_bar k_bar : ℝ) (n : ℕ) :
    strongEpsilon a_bar k_bar n =
      Real.exp (k_bar / a_bar) * (Real.exp (-2 * Real.pi / a_bar)) ^ n := by
  rw [strongEpsilon_def, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- As `n → ∞`, `ε_n → 0`, `μ_n → 0`, and `θ_n → θ_∞ = b_c / D_OL` (`main.tex:864`). -/
theorem tendsto_strongImages_atTop {a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ} (ha : 0 < a_bar) :
    Tendsto (fun n : ℕ ↦ strongEpsilon a_bar k_bar n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ n) atTop
        (𝓝 (strongThetaInf b_c D_OL)) := by
  set q := Real.exp (-2 * Real.pi / a_bar)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) ha)
  have hε : Tendsto (fun n : ℕ ↦ strongEpsilon a_bar k_bar n) atTop (𝓝 0) := by
    simp only [strongEpsilon_eq_mul_pow]
    have hlim := (tendsto_const_nhds (x := Real.exp (k_bar / a_bar))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    rwa [mul_zero] at hlim
  have hμ : Tendsto (fun n : ℕ ↦ strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ n) atTop (𝓝 0) := by
    simp_rw [strongMag_def]
    have hlim : Tendsto (fun n : ℕ ↦
        b_c ^ 2 * strongEpsilon a_bar k_bar n * (1 + strongEpsilon a_bar k_bar n) * D_OS /
          (a_bar * ψ * D_LS * D_OL ^ 2))
        atTop (𝓝 (b_c ^ 2 * 0 * (1 + 0) * D_OS / (a_bar * ψ * D_LS * D_OL ^ 2))) :=
      (((tendsto_const_nhds.mul hε).mul (tendsto_const_nhds.add hε)).mul
        tendsto_const_nhds).div_const _
    simpa using hlim
  have hθ0 : Tendsto (fun n : ℕ ↦ strongThetaN0 a_bar k_bar b_c D_OL n) atTop
      (𝓝 (strongThetaInf b_c D_OL)) := by
    simp_rw [strongThetaN0_def, strongThetaInf_def]
    have hlim := (tendsto_const_nhds (x := b_c / D_OL)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hε)
    simpa using hlim
  have hθ : Tendsto (fun n : ℕ ↦ strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ n) atTop
      (𝓝 (strongThetaInf b_c D_OL)) := by
    simp_rw [strongThetaN_def]
    have hrem : Tendsto (fun n : ℕ ↦
        b_c * strongEpsilon a_bar k_bar n * (ψ - strongThetaN0 a_bar k_bar b_c D_OL n) * D_OS /
          (a_bar * D_LS * D_OL))
        atTop (𝓝 (b_c * 0 * (ψ - strongThetaInf b_c D_OL) * D_OS / (a_bar * D_LS * D_OL))) :=
      (((tendsto_const_nhds.mul hε).mul (tendsto_const_nhds.sub hθ0)).mul
        tendsto_const_nhds).div_const _
    simpa using hθ0.add hrem
  exact ⟨hε, hμ, hθ⟩

/-- Angular separation `s = θ_1 - θ_∞` (`eq:s_0`, `main.tex:869`). -/
def strongImageSep (a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ) : ℝ :=
  strongThetaN a_bar k_bar b_c D_OL D_LS D_OS ψ 1 - strongThetaInf b_c D_OL

theorem strongImageSep_sub_approx (a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ) :
    strongImageSep a_bar k_bar b_c D_OL D_LS D_OS ψ -
        strongThetaInf b_c D_OL * strongEpsilon a_bar k_bar 1 =
      b_c * strongEpsilon a_bar k_bar 1 * (ψ - strongThetaN0 a_bar k_bar b_c D_OL 1) * D_OS /
        (a_bar * D_LS * D_OL) := by
  rw [strongImageSep, strongThetaN_def, strongThetaN0_def, strongThetaInf_def]
  ring

/-- Relative magnification flux ratio `μ_1 / ∑_{n=2}^∞ μ_n` (`eq:rmag_0` LHS, `main.tex:873`). -/
def strongFluxRatio (a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ) : ℝ :=
  strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ 1 /
    ∑' k : ℕ, strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ ((k : ℝ) + 2)

/-- Paper's RHS `r_mag = 2.5 log₁₀(exp(2 π / a_bar))` (`eq:rmag_0` RHS, `main.tex:873`). -/
def paperRmag (a_bar : ℝ) : ℝ :=
  (5 / 2 : ℝ) * Real.logb 10 (Real.exp (2 * Real.pi / a_bar))

theorem paperRmag_def (a_bar : ℝ) :
    paperRmag a_bar = (5 / 2 : ℝ) * Real.logb 10 (Real.exp (2 * Real.pi / a_bar)) := by rfl

/-- Exact geometric `HasSum` for `∑_{n=2}^∞ μ_n` and exact closed-form flux ratio
`μ_1 / ∑_{n≥2} μ_n = (1 - q²) (1 + ε_1) / (q (1 + q + ε_1 q))`, where `q = exp(-2 π / a_bar)`. -/
theorem strongFluxRatio_hasSum_and_eq {a_bar k_bar b_c D_OL D_LS D_OS ψ : ℝ}
    (ha : 0 < a_bar) (hb : 0 < b_c) (hOL : 0 < D_OL) (hLS : 0 < D_LS) (hOS : 0 < D_OS)
    (hψ : ψ ≠ 0) :
    let q := Real.exp (-2 * Real.pi / a_bar)
    let ε₁ := strongEpsilon a_bar k_bar 1
    let pref := b_c ^ 2 * D_OS / (a_bar * ψ * D_LS * D_OL ^ 2)
    HasSum (fun k : ℕ ↦ strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ ((k : ℝ) + 2))
        (pref * ((ε₁ * q) / (1 - q) + (ε₁ * q) ^ 2 / (1 - q ^ 2))) ∧
      strongFluxRatio a_bar k_bar b_c D_OL D_LS D_OS ψ =
        (1 - q ^ 2) * (1 + ε₁) / (q * (1 + q + ε₁ * q)) := by
  intro q ε₁ pref
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) ha)
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hε_shift : ∀ k : ℕ, strongEpsilon a_bar k_bar ((k : ℝ) + 2) = (ε₁ * q) * q ^ k := fun k ↦ by
    dsimp only [ε₁, q]
    rw [strongEpsilon_def, strongEpsilon_def, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hgeom1 := (hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left (ε₁ * q)
  have hgeom2 := (hasSum_geometric_of_lt_one hq2_pos.le hq2_lt).mul_left ((ε₁ * q) ^ 2)
  have hsum_inner := (hgeom1.add hgeom2).mul_left pref
  have hterm : (fun k : ℕ ↦ strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ ((k : ℝ) + 2)) =
      fun k : ℕ ↦ pref * ((ε₁ * q) * q ^ k + (ε₁ * q) ^ 2 * (q ^ 2) ^ k) := by
    funext k
    rw [strongMag_def, hε_shift k]
    dsimp only [pref]
    rw [← pow_mul, mul_comm 2 k, pow_mul, mul_pow]
    ring
  have hhas : HasSum (fun k : ℕ ↦ strongMag a_bar k_bar b_c D_OL D_LS D_OS ψ ((k : ℝ) + 2))
      (pref * ((ε₁ * q) / (1 - q) + (ε₁ * q) ^ 2 / (1 - q ^ 2))) := by
    rw [hterm]
    simpa [div_eq_mul_inv] using hsum_inner
  refine ⟨hhas, ?_⟩
  rw [strongFluxRatio, hhas.tsum_eq, strongMag_def]
  have hpref_ne : pref ≠ 0 := by dsimp only [pref]; positivity
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
  have h1q2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hq2_lt.ne'
  have hε₁_pos : 0 < ε₁ := strongEpsilon_pos a_bar k_bar 1
  have hden_ne : 1 + q + ε₁ * q ≠ 0 := by positivity
  have hmu1 : b_c ^ 2 * ε₁ * (1 + ε₁) * D_OS / (a_bar * ψ * D_LS * D_OL ^ 2) =
      pref * (ε₁ * (1 + ε₁)) := by
    dsimp only [pref]; ring
  have htsum_eq : pref * ((ε₁ * q) / (1 - q) + (ε₁ * q) ^ 2 / (1 - q ^ 2)) =
      pref * (ε₁ * q * (1 + q + ε₁ * q) / (1 - q ^ 2)) := by
    have hq2_fac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    congr 1
    field_simp [h1q, h1q2]
    ring
  rw [hmu1, htsum_eq]
  field_simp [hpref_ne, hε₁_pos.ne', hq_pos.ne', h1q2, hden_ne]

/-- **Erratum 4d counterexample (`main.tex:873`, `eq:rmag_0`)**:
In `eq:rmag_0`, the paper writes `μ_1 / ∑_{n=2}^∞ μ_n = 2.5 log₁₀(exp(2 π / a_bar))`, conflating
the linear flux ratio with the magnitude difference `2.5 log₁₀(...)` and neglecting the subleading
`q = exp(-2 π / a_bar)` and `ε_1` terms. At `A₀ = 1` (`a_bar = 1`, `k_bar = lgtStrongKbar 1`):
1. `500 < strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1`, while `paperRmag 1 < 7`.
2. Even after taking `2.5 log₁₀`, the exact ratio stays strictly below `exp(2 π)` and hence
   `(5 / 2) log₁₀(strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1) < paperRmag 1`. -/
theorem erratum4d_rmag_counterexample :
    (500 < strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1 ∧
        paperRmag 1 < 7) ∧
      (strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1 < Real.exp (2 * Real.pi) ∧
        (5 / 2 : ℝ) * Real.logb 10 (strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1) <
          paperRmag 1) := by
  have hflux := (strongFluxRatio_hasSum_and_eq (a_bar := 1) (k_bar := lgtStrongKbar 1)
    (b_c := 1) (D_OL := 1) (D_LS := 1) (D_OS := 1) (ψ := 1)
    one_pos one_pos one_pos one_pos one_pos one_ne_zero).2
  set q := Real.exp (-2 * Real.pi / 1)
  set ε₁ := strongEpsilon 1 (lgtStrongKbar 1) 1
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_inv : q = (Real.exp (2 * Real.pi))⁻¹ := by
    dsimp only [q]
    rw [div_one, neg_mul, Real.exp_neg]
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hexp1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp6_gt : (403.428 : ℝ) < Real.exp 6 := by
    have h6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [h6]
    have h1 : (2.7182818283 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hexp1_gt.le 6
    have h2 : (403.428 : ℝ) < (2.7182818283 : ℝ) ^ 6 := by norm_num
    linarith
  have hexp6_lt : Real.exp 6 < 403.43 := by
    have h6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [h6]
    have h1 : (Real.exp 1) ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_lt.le 6
    have h2 : (2.7182818286 : ℝ) ^ 6 < 403.43 := by norm_num
    linarith
  have hexp2pi_gt : (517 : ℝ) < Real.exp (2 * Real.pi) := by
    have hsplit : Real.exp (2 * Real.pi) = Real.exp 6 * Real.exp (2 * Real.pi - 6) := by
      rw [← Real.exp_add]; ring_nf
    have hrem : (1.283 : ℝ) < Real.exp (2 * Real.pi - 6) := by
      have h1 := Real.add_one_le_exp (2 * Real.pi - 6)
      linarith
    rw [hsplit]
    nlinarith
  have hexp2pi_lt : Real.exp (2 * Real.pi) < 600 := by
    have hsplit : Real.exp (2 * Real.pi) = Real.exp 6 * Real.exp (2 * Real.pi - 6) := by
      rw [← Real.exp_add]; ring_nf
    have hneg := Real.add_one_le_exp (-(2 * Real.pi - 6))
    have hpos_neg : (0.7168 : ℝ) < Real.exp (-(2 * Real.pi - 6)) := by linarith
    have hrem_lt : Real.exp (2 * Real.pi - 6) < 1 / 0.7168 := by
      rw [Real.exp_neg] at hpos_neg
      exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.7168)).mpr
        (by
          have hpos_r : 0 < Real.exp (2 * Real.pi - 6) := Real.exp_pos _
          have := mul_lt_mul_of_pos_left hpos_neg hpos_r
          rw [mul_inv_cancel₀ hpos_r.ne'] at this
          exact this)
    rw [hsplit]
    calc Real.exp 6 * Real.exp (2 * Real.pi - 6)
        < 403.43 * (1 / 0.7168) := mul_lt_mul hexp6_lt hrem_lt.le (Real.exp_pos _) (by norm_num)
      _ < 600 := by norm_num
  have hq_lt_bound : q < 1 / 517 := by
    rw [hq_inv, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp2pi_gt
  have hkbar_neg : lgtStrongKbar 1 < 0 := by linarith [lgtStrongKbar_one_bounds.2.1]
  have hε₁_pos : 0 < ε₁ := strongEpsilon_pos 1 (lgtStrongKbar 1) 1
  have hε₁_lt_q : ε₁ < q := by
    dsimp only [ε₁, q]
    rw [strongEpsilon_def, div_one, div_one, Real.exp_lt_exp]
    linarith
  have hq_lt1 : q < 1 := by linarith
  have hflux_gt : 500 < strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1 := by
    rw [hflux]
    have hden_pos : 0 < q * (1 + q + ε₁ * q) := by positivity
    have hnum_ge : 1 - q ^ 2 ≤ (1 - q ^ 2) * (1 + ε₁) :=
      le_mul_of_one_le_right (by nlinarith [hq_pos, hq_lt1]) (by linarith)
    have hden_le : q * (1 + q + ε₁ * q) ≤ q * (1 + 2 * q) := by nlinarith [hq_pos, hq_lt1]
    have hstep : (1 - (1 / 517 : ℝ) ^ 2) / ((1 / 517 : ℝ) * (1 + 2 * (1 / 517))) <
        (1 - q ^ 2) / (q * (1 + q + ε₁ * q)) := by
      have hsub1 : (1 - (1 / 517 : ℝ) ^ 2) < 1 - q ^ 2 := by nlinarith
      have hden0 : 0 < q * (1 + 2 * q) := by positivity
      have hden_ub : q * (1 + 2 * q) < (1 / 517 : ℝ) * (1 + 2 * (1 / 517)) := by nlinarith
      calc (1 - (1 / 517 : ℝ) ^ 2) / ((1 / 517 : ℝ) * (1 + 2 * (1 / 517)))
          < (1 - q ^ 2) / ((1 / 517 : ℝ) * (1 + 2 * (1 / 517))) := by
            exact div_lt_div_of_pos_right hsub1 (by norm_num)
        _ < (1 - q ^ 2) / (q * (1 + 2 * q)) := by
            exact div_lt_div_of_pos_left (by nlinarith) hden0 hden_ub
        _ ≤ (1 - q ^ 2) / (q * (1 + q + ε₁ * q)) := by
            exact div_le_div_of_nonneg_left (by nlinarith) hden_pos hden_le
    have hnum_eval : (500 : ℝ) <
        (1 - (1 / 517 : ℝ) ^ 2) / ((1 / 517 : ℝ) * (1 + 2 * (1 / 517))) := by norm_num
    have hfinal := hstep.trans_le (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
    linarith
  have hrmag_lt : paperRmag 1 < 7 := by
    rw [paperRmag_def, div_one, Real.logb]
    have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hexp_pow : (Real.exp (2 * Real.pi)) ^ 5 < (10 : ℝ) ^ 14 := by
      have h5 : (Real.exp (2 * Real.pi)) ^ 5 < (600 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ hexp2pi_lt (Real.exp_pos _).le (by norm_num)
      have h600 : (600 : ℝ) ^ 5 < (10 : ℝ) ^ 14 := by norm_num
      exact h5.trans h600
    have hlog_lt : 5 * Real.log (Real.exp (2 * Real.pi)) < 14 * Real.log 10 := by
      have hpow_log := (Real.log_lt_log_iff (pow_pos (Real.exp_pos _) 5) (by positivity)).mpr
        hexp_pow
      rw [Real.log_pow, Real.log_pow] at hpow_log
      push_cast at hpow_log
      exact hpow_log
    have hdiv : Real.log (Real.exp (2 * Real.pi)) / Real.log 10 < 14 / 5 := by
      rw [div_lt_div_iff₀ hlog10_pos (by norm_num : (0 : ℝ) < 5)]
      linarith [hlog_lt]
    linarith
  have hflux_lt_exp : strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1 < Real.exp (2 * Real.pi) := by
    rw [hflux, ← inv_inv (Real.exp (2 * Real.pi)), ← hq_inv, inv_eq_one_div]
    have hden_pos : 0 < q * (1 + q + ε₁ * q) := by positivity
    rw [div_lt_div_iff₀ hden_pos hq_pos]
    have hgap : q * (1 + q + ε₁ * q) - (1 - q ^ 2) * (1 + ε₁) * q =
        q * (q * (1 + q) - ε₁ * (1 - q - q ^ 2)) := by ring
    have hq_sub : ε₁ * (1 - q - q ^ 2) < q * (1 + q) := by
      nlinarith [hq_pos, hε₁_pos, hε₁_lt_q, hq_lt_bound]
    linarith [mul_pos hq_pos (sub_pos.mpr hq_sub)]
  have hrmag_strict : (5 / 2 : ℝ) * Real.logb 10
      (strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1) < paperRmag 1 := by
    rw [paperRmag_def, div_one]
    have hflux_pos : 0 < strongFluxRatio 1 (lgtStrongKbar 1) 1 1 1 1 1 := by linarith
    exact mul_lt_mul_of_pos_left
      (Real.logb_lt_logb (b := 10) (by norm_num) hflux_pos hflux_lt_exp) (by norm_num)
  exact ⟨⟨hflux_gt, hrmag_lt⟩, ⟨hflux_lt_exp, hrmag_strict⟩⟩

end MagnificationFluxRatioAndErratum4d

section EHTThetaInfConstraints

/-- Identification of the EHT shadow angular diameter `2 θ_∞` (`main.tex:882`, Fig. 7) with
`lgtShadowAngularDiameter` (`eq:rshcomplete2`, `main.tex:637`):
`2 (b_c / D_OL) = 6 √3 A₀³ M / D_OL`. -/
theorem two_mul_strongThetaInf_eq_shadowAngularDiameter (A₀ mS mP D_OL : ℝ) :
    2 * strongThetaInf (lgtCriticalImpact A₀ mS mP) D_OL =
      lgtShadowAngularDiameter A₀ (lgtMass mS mP) D_OL := by
  rw [strongThetaInf_def, lgtCriticalImpact_eq_mass, lgtShadowAngularDiameter_def]
  ring

/-- Exact `1σ` EHT interval inversion via `2 θ_∞` (`Fig. 7`, `main.tex:882–892`). -/
theorem two_mul_strongThetaInf_mem_Icc_iff {A₀ M D_OL θ_lo θ_hi : ℝ}
    (hA : 0 < A₀) (hM : 0 < M) (hD : 0 < D_OL) (hθ_lo : 0 < θ_lo) (hle : θ_lo ≤ θ_hi) :
    (θ_lo ≤ 2 * (3 * Real.sqrt 3 * A₀ ^ 3 * M / D_OL) ∧
        2 * (3 * Real.sqrt 3 * A₀ ^ 3 * M / D_OL) ≤ θ_hi) ↔
      ((θ_lo * D_OL / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3) ≤ A₀ ∧
        A₀ ≤ (θ_hi * D_OL / (6 * Real.sqrt 3 * M)) ^ ((1 : ℝ) / 3)) := by
  have heq : 2 * (3 * Real.sqrt 3 * A₀ ^ 3 * M / D_OL) = lgtShadowAngularDiameter A₀ M D_OL := by
    rw [lgtShadowAngularDiameter_def]
    ring
  rw [heq]
  exact lgtShadowAngularDiameter_mem_Icc_iff hA hM hD hθ_lo hle

/-- Exact agreement between `strongDeflectionApprox` (`D_OL = 1`) and `lgtStrongDeflectionProfile`
(`Fig. 5`). -/
theorem strongDeflectionApprox_eq_lgtStrongDeflectionProfile (A₀ mS mP b : ℝ) :
    strongDeflectionApprox |A₀| (lgtStrongKbar A₀) (lgtCriticalImpact A₀ mS mP) 1 b =
      lgtStrongDeflectionProfile A₀ mS mP b := by
  rw [strongDeflectionApprox_def, lgtStrongDeflectionProfile_apply, mul_one]

/-- Concrete EHT `2 θ_∞` witnesses (`Fig. 7`, `main.tex:880–892`):
using Schwarzschild prefactor `6 √3 M / D`:
- M87* (`M = 6.5 × 10⁹ M_⊙, D = 16.8 Mpc`, `M/D ≈ 3.8190 μas`, `6 √3 · 3.8190 ≈ 39.688 μas`):
  `A₀ = 1` lies inside the `1σ` EHT band `[39, 45] μas`, and `[39, 45] μas` constrains
  `A₀ ∈ [0.994, 1.043]`.
- Sgr A* (`M = 4 × 10⁶ M_⊙, D = 7.97 kpc`, `M/D ≈ 4.9539 μas`, `6 √3 · 4.9539 ≈ 51.482 μas`):
  `A₀ = 1` lies inside the `1σ` averaged EHT band `[41.7, 55.6] μas`, and `[41.7, 55.6] μas`
  constrains `A₀ ∈ [0.931, 1.027]`
  (for Sec. 5's `4.3 × 10⁶ M_⊙`, `8.2 kpc` claim, see `erratum_sec5_eht_constraints_counterexample`
  in `Shadow.lean`). -/
theorem eht_M87_and_SgrA_two_thetaInf_witness :
    let m87Ratio : ℝ := 3.8190
    let sgrARatio : ℝ := 4.9539
    ((39 : ℝ) ≤ lgtShadowAngularDiameter 1 m87Ratio 1 ∧
        lgtShadowAngularDiameter 1 m87Ratio 1 ≤ 45 ∧
        lgtShadowAngularDiameter 0.994 m87Ratio 1 < 39 ∧
        (45 : ℝ) < lgtShadowAngularDiameter 1.043 m87Ratio 1) ∧
      ((41.7 : ℝ) ≤ lgtShadowAngularDiameter 1 sgrARatio 1 ∧
        lgtShadowAngularDiameter 1 sgrARatio 1 ≤ 55.6 ∧
        lgtShadowAngularDiameter 0.931 sgrARatio 1 < 41.7 ∧
        (55.6 : ℝ) < lgtShadowAngularDiameter 1.027 sgrARatio 1) := by
  have hs3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3_hi : Real.sqrt 3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  simp only [lgtShadowAngularDiameter_apply, one_pow, mul_one, div_one]
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩⟩

end EHTThetaInfConstraints

end Papers.arxiv_2504_04331

end
