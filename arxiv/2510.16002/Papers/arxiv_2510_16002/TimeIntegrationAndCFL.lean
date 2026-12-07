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

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2510_16002.LocalGeostrophicEquilibrium
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TVD Runge–Kutta Time Integration, Spherical CFL Condition, and Scheme Variants

Formalization of the second- and third-order Total Variation Diminishing Runge–Kutta (TVD RK2 /
TVD RK3) time integrators, the spherical shallow-water CFL time-step condition, and the
non-asymptotically well-balanced vs. asymptotically well-balanced scheme configurations
(`Geos-NAWB2`, `Geos-NAWB3`, `Geos-AWB2`, `Geos-AWB3`) from Sections 3 and 5 of
González del Pino, Castro Díaz, and Macías Sánchez (`arXiv:2510.16002v1`), under standard Lean
axioms.

## Main declarations

- **TVD Runge–Kutta time integrators**: `tvdRK2Step`, `tvdRK2Step_zero_rhs`,
  `tvdRK2Step_eq_heunStep`, `tvdRK2Step_eq_explicitStep`, `tvdRK2Step_strong_stability`,
  `tvdRK2Step_eq_rkStep`, `tvdRK3Step`, `tvdRK3Step_zero_rhs`, `tvdRK3Step_eq_shuOsherStages`,
  `tvdRK3Step_eq_explicitStep`, `tvdRK3Step_strong_stability`, `tvdRK3Step_eq_rkStep`.
- **Spherical CFL condition**: `sphericalCellCFL`, `sphericalCellCFL_pos`,
  `sphericalCellCFL_nonneg`, `sphericalCFLStep`, `sphericalCFLStep_pos`, `sphericalCFLStep_le`,
  `sphericalCFLStep_le_of_le_one`.
- **Geos-NAWB2/3 vs. Geos-AWB2/3 comparison**: `geosNAWB2Coeffs`, `geosAWB2CoeffsVec`,
  `geosNAWB3Coeffs`, `geosNAWB3Coeffs_isDivFree`, `geosAWB3Coeffs`,
  `geosNAWB2_reduces_to_flatEta`, `geosNAWB3_reduces_to_flatEta`, `geosAWB2_zero_eq_geosNAWB2`,
  `geosAWB2_ne_geosNAWB2_of_vel_ne_zero`, `geosAWB3_zero_eq_geosNAWB3`,
  `geosAWB3_ne_geosNAWB3_of_vel_ne_zero`.

## Source correspondence

- `review1_ex_article.tex`:
  - Section 3: second- and third-order TVD RK time discretization of the
    semidiscrete system.
  - Section 5: global spherical CFL time-step formula and comparison of the
    four schemes `Geos-NAWB2`, `Geos-NAWB3`, `Geos-AWB2`, and `Geos-AWB3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16002

/-! ### 1. TVD Runge–Kutta Time Integrators -/

section TVDRK
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Second-order Total Variation Diminishing Runge–Kutta (TVD RK2 / Shu–Osher SSP-RK2) time step
for $u' = L(u)$:
$$u^{(1)} = u_0 + \Delta t \, L(u_0), \qquad
u^{n+1} = \frac{1}{2} u_0 + \frac{1}{2}\big(u^{(1)} + \Delta t \, L(u^{(1)})\big).$$ -/
@[expose] noncomputable def tvdRK2Step (L : E → E) (Δt : ℝ) (u₀ : E) : E :=
  let u₁ := u₀ + Δt • L u₀
  (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (u₁ + Δt • L u₁)

/-- Definitional unfolding of `tvdRK2Step`. -/
lemma tvdRK2Step_def (L : E → E) (Δt : ℝ) :
    tvdRK2Step L Δt = fun u₀ ↦
      let u₁ := u₀ + Δt • L u₀; (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (u₁ + Δt • L u₁) := rfl

/-- Evaluation formula for `tvdRK2Step`. -/
@[simp, grind =] lemma tvdRK2Step_apply (L : E → E) (Δt : ℝ) (u₀ : E) :
    tvdRK2Step L Δt u₀ =
      (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • ((u₀ + Δt • L u₀) + Δt • L (u₀ + Δt • L u₀)) := rfl

/-- Exact preservation of discrete steady states (`L u₀ = 0`) by `tvdRK2Step` for every `Δt`. -/
theorem tvdRK2Step_zero_rhs {L : E → E} {u₀ : E} (Δt : ℝ) (hL : L u₀ = 0) :
    tvdRK2Step L Δt u₀ = u₀ := by
  rw [tvdRK2Step_apply, hL, smul_zero, add_zero, hL, smul_zero, add_zero, ← add_smul,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

/-- `tvdRK2Step` coincides with the explicit Heun step `heunStep` over every real module `E`. -/
theorem tvdRK2Step_eq_heunStep (L : E → E) (Δt : ℝ) (u₀ : E) :
    tvdRK2Step L Δt u₀ = heunStep L Δt u₀ := by
  rw [tvdRK2Step_apply, heunStep_apply]; simp only [smul_add, smul_smul, ← add_assoc]
  rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul, add_assoc u₀, ← smul_add,
    show (1 / 2 : ℝ) * Δt = Δt / 2 by ring, smul_add, ← add_assoc]

/-- `tvdRK2Step` coincides with the explicit Butcher step `heunTableau.explicitStep`. -/
theorem tvdRK2Step_eq_explicitStep (L : E → E) (Δt : ℝ) (u₀ : E) :
    tvdRK2Step L Δt u₀ = heunTableau.explicitStep L Δt u₀ := by
  rw [tvdRK2Step_eq_heunStep, heunTableau_explicitStep_eq_heunStep]

/-- Third-order Total Variation Diminishing Runge–Kutta (TVD RK3 / Shu–Osher SSP-RK3) time step
for $u' = L(u)$:
$$u^{(1)} = u_0 + \Delta t \, L(u_0), \quad
u^{(2)} = \frac{3}{4} u_0 + \frac{1}{4}\big(u^{(1)} + \Delta t \, L(u^{(1)})\big), \quad
u^{n+1} = \frac{1}{3} u_0 + \frac{2}{3}\big(u^{(2)} + \Delta t \, L(u^{(2)})\big).$$ -/
@[expose] noncomputable def tvdRK3Step (L : E → E) (Δt : ℝ) (u₀ : E) : E :=
  let u₁ := u₀ + Δt • L u₀
  let u₂ := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • (u₁ + Δt • L u₁)
  (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • (u₂ + Δt • L u₂)

/-- Definitional unfolding of `tvdRK3Step`. -/
lemma tvdRK3Step_def (L : E → E) (Δt : ℝ) :
    tvdRK3Step L Δt = fun u₀ ↦
      let u₁ := u₀ + Δt • L u₀; let u₂ := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • (u₁ + Δt • L u₁)
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • (u₂ + Δt • L u₂) := rfl

/-- Evaluation formula for `tvdRK3Step`. -/
@[simp, grind =] lemma tvdRK3Step_apply (L : E → E) (Δt : ℝ) (u₀ : E) :
    tvdRK3Step L Δt u₀ =
      let u₁ := u₀ + Δt • L u₀; let u₂ := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • (u₁ + Δt • L u₁)
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • (u₂ + Δt • L u₂) := rfl

/-- Exact preservation of discrete steady states (`L u₀ = 0`) by `tvdRK3Step` for every `Δt`. -/
theorem tvdRK3Step_zero_rhs {L : E → E} {u₀ : E} (Δt : ℝ) (hL : L u₀ = 0) :
    tvdRK3Step L Δt u₀ = u₀ := by
  rw [tvdRK3Step_apply]; dsimp only
  rw [hL, smul_zero, add_zero, hL, smul_zero, add_zero, ← add_smul,
    show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, one_smul, hL, smul_zero, add_zero, ← add_smul,
    show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, one_smul]

end TVDRK

section TVDRKGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma rk3_alpha_10 : shuOsherRK3Alpha 1 0 = 1 := rfl
private lemma rk3_alpha_20 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
private lemma rk3_alpha_21 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
private lemma rk3_alpha_30 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
private lemma rk3_alpha_31 : shuOsherRK3Alpha 3 1 = 0 := rfl
private lemma rk3_alpha_32 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
private lemma rk3_beta_10 : shuOsherRK3Beta 1 0 = 1 := rfl
private lemma rk3_beta_20 : shuOsherRK3Beta 2 0 = 0 := rfl
private lemma rk3_beta_21 : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
private lemma rk3_beta_30 : shuOsherRK3Beta 3 0 = 0 := rfl
private lemma rk3_beta_31 : shuOsherRK3Beta 3 1 = 0 := rfl
private lemma rk3_beta_32 : shuOsherRK3Beta 3 2 = 2 / 3 := rfl

/-- Strong stability preservation for `tvdRK2Step`: any convex functional `J : E → ℝ` stabilized
by forward Euler on `[0, τ_FE]` satisfies `J (tvdRK2Step L Δt u₀) ≤ J u₀` for `0 ≤ Δt ≤ τ_FE`. -/
theorem tvdRK2Step_strong_stability {J : E → ℝ} {L : E → E} {τ_FE Δt : ℝ} (u₀ : E)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : E, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    J (tvdRK2Step L Δt u₀) ≤ J u₀ := by
  let u₁ := forwardEulerStep L Δt u₀; let u₂ := forwardEulerStep L Δt u₁
  have hdecomp : tvdRK2Step L Δt u₀ = (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₂ := by
    dsimp only [u₁, u₂]; rw [tvdRK2Step_apply, forwardEulerStep_apply, forwardEulerStep_apply]
  have hmem : Δt ∈ Set.Icc 0 τ_FE := ⟨hΔt_nonneg, hΔt_le⟩
  have hconv := hJ.2 (Set.mem_univ u₀) (Set.mem_univ u₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hu₁ : J u₁ ≤ J u₀ := hFE Δt hmem u₀
  have hu₂ : J u₂ ≤ J u₁ := hFE Δt hmem u₁
  rw [hdecomp]
  calc J ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₂)
      ≤ (1 / 2 : ℝ) • J u₀ + (1 / 2 : ℝ) • J u₂ := hconv
    _ = (1 / 2 : ℝ) * J u₀ + (1 / 2 : ℝ) * J u₂ := by simp only [smul_eq_mul]
    _ ≤ (1 / 2 : ℝ) * J u₀ + (1 / 2 : ℝ) * J u₀ := by linarith
    _ = J u₀ := by ring

/-- `tvdRK3Step` coincides with the 3-stage Shu–Osher SSP-RK3 iteration `shuOsherStages`. -/
theorem tvdRK3Step_eq_shuOsherStages (L : E → E) (Δt : ℝ) (u₀ : E) :
    tvdRK3Step L Δt u₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 := by
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 = u₀ + Δt • L u₀ := by
    rw [shuOsherStages_succ, Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero,
      rk3_alpha_10, rk3_beta_10, one_smul, mul_one]
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • ((u₀ + Δt • L u₀) + Δt • L (u₀ + Δt • L u₀)) := by
    rw [shuOsherStages_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, shuOsherStages_zero,
      hs1, rk3_alpha_20, rk3_beta_20, rk3_alpha_21, rk3_beta_21, mul_zero, zero_smul, add_zero]
    module
  rw [tvdRK3Step_apply, shuOsherStages_succ, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, shuOsherStages_zero, hs1, hs2, rk3_alpha_30, rk3_beta_30, rk3_alpha_31,
    rk3_beta_31, rk3_alpha_32, rk3_beta_32, mul_zero, zero_smul, add_zero]; module

/-- `tvdRK3Step` coincides with the explicit Butcher step `shuOsherRK3Tableau.explicitStep`. -/
theorem tvdRK3Step_eq_explicitStep (L : E → E) (Δt : ℝ) (u₀ : E) :
    tvdRK3Step L Δt u₀ = shuOsherRK3Tableau.explicitStep L Δt u₀ := by
  rw [tvdRK3Step_eq_shuOsherStages, shuOsherStages_three_eq_stageOut,
    ButcherTableau.explicitStep_apply]; congr 1
  exact shuOsherRK3Tableau.eq_explicitStages_of_isStageSolution shuOsherRK3Tableau_isExplicit
    (shuOsherRK3Tableau_isStageSolution L Δt u₀)

/-- Strong stability preservation for `tvdRK3Step` under `0 ≤ Δt ≤ τ_FE`. -/
theorem tvdRK3Step_strong_stability {J : E → ℝ} {L : E → E} {τ_FE Δt : ℝ} (u₀ : E)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : E, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    J (tvdRK3Step L Δt u₀) ≤ J u₀ := by
  rw [tvdRK3Step_eq_shuOsherStages]
  exact (shuOsherRK3_strong_stability u₀ hJ hFE hΔt_nonneg hΔt_le).2

end TVDRKGroup

section TVDRKBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a Banach space `E`, `tvdRK2Step` coincides with `heunTableau.rkStep`. -/
theorem tvdRK2Step_eq_rkStep {L : E → E} {K θ Δt : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hK : 0 ≤ K)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΔt : |Δt| * heunTableau.rowSumNorm * K ≤ θ) (u₀ : E) :
    tvdRK2Step L Δt u₀ = heunTableau.rkStep hL hK hθ hΔt u₀ := by
  rw [tvdRK2Step_eq_heunStep, heunStep_eq_rkStep]

/-- On a Banach space `E`, `tvdRK3Step` coincides with `shuOsherRK3Tableau.rkStep`. -/
theorem tvdRK3Step_eq_rkStep {L : E → E} {K θ Δt : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hK : 0 ≤ K)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hΔt : |Δt| * shuOsherRK3Tableau.rowSumNorm * K ≤ θ) (u₀ : E) :
    tvdRK3Step L Δt u₀ = shuOsherRK3Tableau.rkStep hL hK hθ hΔt u₀ := by
  rw [tvdRK3Step_eq_explicitStep,
    shuOsherRK3Tableau.rkStep_eq_explicitStep shuOsherRK3Tableau_isExplicit hL hK hθ hΔt u₀]

end TVDRKBanach

/-! ### 2. Spherical CFL Time-Step Condition -/

section SphericalCFL

/-- Local CFL wave-speed time scale on a spherical grid cell at latitude $\varphi$ with mesh
widths $\Delta\theta, \Delta\varphi$, water height $h$, and velocities $(u_\theta, u_\varphi)$:
$$\tau_i = \frac{R \, \Delta\theta \, \Delta\varphi \, \cos\varphi}
{(|u_\theta| + \sqrt{g h})\Delta\varphi + (|u_\varphi| + \sqrt{g h})\Delta\theta}.$$ -/
@[expose] noncomputable def sphericalCellCFL (P : SphericalParams) (dθ dφ φ h uθ uφ : ℝ) : ℝ :=
  P.R * dθ * dφ * Real.cos φ /
    ((|uθ| + Real.sqrt (P.g * h)) * dφ + (|uφ| + Real.sqrt (P.g * h)) * dθ)

/-- Definitional unfolding of `sphericalCellCFL`. -/
lemma sphericalCellCFL_def (P : SphericalParams) (dθ dφ φ h uθ uφ : ℝ) :
    sphericalCellCFL P dθ dφ φ h uθ uφ =
      P.R * dθ * dφ * Real.cos φ /
        ((|uθ| + Real.sqrt (P.g * h)) * dφ + (|uφ| + Real.sqrt (P.g * h)) * dθ) := rfl

/-- Positivity of `sphericalCellCFL` on wet cells away from the poles ($\cos\varphi > 0$,
$h > 0$, $\Delta\theta > 0$, $\Delta\varphi > 0$). -/
theorem sphericalCellCFL_pos (P : SphericalParams) {dθ dφ φ h : ℝ} (uθ uφ : ℝ)
    (hdθ : 0 < dθ) (hdφ : 0 < dφ) (hcos : 0 < Real.cos φ) (hh : 0 < h) :
    0 < sphericalCellCFL P dθ dφ φ h uθ uφ := by
  rw [sphericalCellCFL_def]
  have hc : 0 < Real.sqrt (P.g * h) := Real.sqrt_pos.mpr (mul_pos P.hg hh)
  exact div_pos (mul_pos (mul_pos (mul_pos P.hR hdθ) hdφ) hcos)
    (add_pos (mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg uθ) hc) hdφ)
      (mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg uφ) hc) hdθ))

/-- Nonnegativity of `sphericalCellCFL` when $\cos\varphi, \Delta\theta, \Delta\varphi \ge 0$. -/
theorem sphericalCellCFL_nonneg (P : SphericalParams) {dθ dφ φ : ℝ} (h uθ uφ : ℝ)
    (hdθ : 0 ≤ dθ) (hdφ : 0 ≤ dφ) (hcos : 0 ≤ Real.cos φ) :
    0 ≤ sphericalCellCFL P dθ dφ φ h uθ uφ := by
  rw [sphericalCellCFL_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg P.hR.le hdθ) hdφ) hcos)
    (add_nonneg (mul_nonneg (add_nonneg (abs_nonneg uθ) (Real.sqrt_nonneg _)) hdφ)
      (mul_nonneg (add_nonneg (abs_nonneg uφ) (Real.sqrt_nonneg _)) hdθ))

/-- Global spherical CFL time step $\Delta t = \mathrm{CFL} \min_i \tau_i$ over `Fin N`. -/
@[expose] noncomputable def sphericalCFLStep (P : SphericalParams) (cfl dθ dφ : ℝ)
    {N : ℕ} [NeZero N] (φ h uθ uφ : Fin N → ℝ) : ℝ :=
  cfl * Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ sphericalCellCFL P dθ dφ (φ i) (h i) (uθ i) (uφ i))

lemma sphericalCFLStep_def (P : SphericalParams) (cfl dθ dφ : ℝ)
    {N : ℕ} [NeZero N] (φ h uθ uφ : Fin N → ℝ) :
    sphericalCFLStep P cfl dθ dφ φ h uθ uφ =
      cfl * Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ sphericalCellCFL P dθ dφ (φ i) (h i) (uθ i) (uφ i)) := rfl

/-- Positivity of `sphericalCFLStep` when `cfl, dθ, dφ, cos (φ i), h i > 0` on every cell `i`. -/
theorem sphericalCFLStep_pos (P : SphericalParams) {cfl dθ dφ : ℝ}
    {N : ℕ} [NeZero N] {φ h : Fin N → ℝ} (uθ uφ : Fin N → ℝ)
    (hcfl : 0 < cfl) (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (hcos : ∀ i : Fin N, 0 < Real.cos (φ i)) (hh : ∀ i : Fin N, 0 < h i) :
    0 < sphericalCFLStep P cfl dθ dφ φ h uθ uφ := by
  rw [sphericalCFLStep_def]; refine mul_pos hcfl ?_; rw [Finset.lt_inf'_iff]
  exact fun i _ ↦ sphericalCellCFL_pos P (uθ i) (uφ i) hdθ hdφ (hcos i) (hh i)

/-- Cell-wise CFL upper bound `Δt ≤ cfl * τ_i` on every cell `i` for `0 ≤ cfl`. -/
theorem sphericalCFLStep_le (P : SphericalParams) {cfl : ℝ} (dθ dφ : ℝ)
    {N : ℕ} [NeZero N] (φ h uθ uφ : Fin N → ℝ) (hcfl : 0 ≤ cfl) (i : Fin N) :
    sphericalCFLStep P cfl dθ dφ φ h uθ uφ ≤
      cfl * sphericalCellCFL P dθ dφ (φ i) (h i) (uθ i) (uφ i) := by
  rw [sphericalCFLStep_def]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hcfl

/-- When `0 ≤ cfl ≤ 1`, the global CFL step satisfies `Δt ≤ τ_i` on every cell `i`. -/
theorem sphericalCFLStep_le_of_le_one (P : SphericalParams) {cfl dθ dφ : ℝ}
    {N : ℕ} [NeZero N] {φ : Fin N → ℝ} (h uθ uφ : Fin N → ℝ)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (i : Fin N) (hcos : 0 ≤ Real.cos (φ i)) :
    sphericalCFLStep P cfl dθ dφ φ h uθ uφ ≤
      sphericalCellCFL P dθ dφ (φ i) (h i) (uθ i) (uφ i) :=
  (sphericalCFLStep_le P dθ dφ φ h uθ uφ hcfl0 i).trans
    (mul_le_of_le_one_left
      (sphericalCellCFL_nonneg P (h i) (uθ i) (uφ i) hdθ.le hdφ.le hcos) hcfl1)

end SphericalCFL

/-! ### 3. Geos-NAWB2/3 vs. Geos-AWB2/3 Scheme Configurations (Section 5) -/

section SchemeVariants

/-- Zero local geostrophic velocity coefficient tuple `(u_0, u_1, u_2, v_0, v_1) = 0` defining the
second-order non-asymptotically well-balanced comparison scheme `Geos-NAWB2` (Section 5). -/
@[expose] def geosNAWB2Coeffs : Fin 5 → ℝ := 0
lemma geosNAWB2Coeffs_def : geosNAWB2Coeffs = 0 := rfl
@[simp, grind =] lemma geosNAWB2Coeffs_apply (k : Fin 5) : geosNAWB2Coeffs k = 0 := rfl

/-- Five-component vector representation `(u_0, u_1, u_2, v_0, v_1)` of `localCoeffs2` used in the
second-order asymptotically well-balanced scheme `Geos-AWB2`. -/
@[expose] noncomputable def geosAWB2CoeffsVec (dθ dφ : ℝ) (uθ σuφ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let c := localCoeffs2 dθ dφ uθ σuφ; ![c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2]

lemma geosAWB2CoeffsVec_def (dθ dφ : ℝ) (uθ σuφ : Fin 5 → ℝ) :
    geosAWB2CoeffsVec dθ dφ uθ σuφ =
      let c := localCoeffs2 dθ dφ uθ σuφ; ![c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2] := rfl

/-- Zero quadratic local geostrophic velocity coefficient pair `(u, v) = (0, 0)` defining the
third-order non-asymptotically well-balanced comparison scheme `Geos-NAWB3` (Section 5). -/
@[expose] def geosNAWB3Coeffs : (Fin 6 → ℝ) × (Fin 6 → ℝ) := (0, 0)
lemma geosNAWB3Coeffs_def : geosNAWB3Coeffs = (0, 0) := rfl
@[simp, grind =] lemma geosNAWB3Coeffs_fst : geosNAWB3Coeffs.1 = 0 := rfl
@[simp, grind =] lemma geosNAWB3Coeffs_snd : geosNAWB3Coeffs.2 = 0 := rfl

/-- The zero coefficient pair `geosNAWB3Coeffs` trivially satisfies `IsDivFreeCoeffs3`. -/
theorem geosNAWB3Coeffs_isDivFree : IsDivFreeCoeffs3 geosNAWB3Coeffs.1 geosNAWB3Coeffs.2 := by
  rw [isDivFreeCoeffs3_iff, geosNAWB3Coeffs_fst, geosNAWB3Coeffs_snd]; simp

/-- Projected null-divergence quadratic velocity coefficient pair `cwenoDivFreeCoeffs3 u' v'` used
in the third-order asymptotically well-balanced scheme `Geos-AWB3`. -/
@[expose] noncomputable def geosAWB3Coeffs (u' v' : Fin 6 → ℝ) : (Fin 6 → ℝ) × (Fin 6 → ℝ) :=
  cwenoDivFreeCoeffs3 u' v'
lemma geosAWB3Coeffs_def (u' v' : Fin 6 → ℝ) :
    geosAWB3Coeffs u' v' = cwenoDivFreeCoeffs3 u' v' := rfl

/-- In `Geos-NAWB2` (`geosNAWB2Coeffs = 0`), the local geostrophic velocity vanishes identically
and the local substitute free surface `localEta2` collapses to `localC2 ησi φi`. -/
theorem geosNAWB2_reduces_to_flatEta (P : SphericalParams) (ησi θi φi θ φ : ℝ) :
    let c := geosNAWB2Coeffs
    localVelTheta2 (c 0) (c 1) (c 2) θi φi θ φ = 0 ∧
      localSigmaVelPhi2 (c 3) (c 4) (c 1) θi φi θ φ = 0 ∧
      localEta2 P (localC2 ησi φi) (c 0) (c 1) (c 2) (c 3) (c 4) θi φi θ φ =
        localC2 ησi φi := by
  intro c; dsimp only [c]; rw [localVelTheta2_def, localSigmaVelPhi2_def, localEta2_def]
  simp only [geosNAWB2Coeffs_apply]; exact ⟨by ring, by ring, by ring⟩

/-- In `Geos-NAWB3` (`geosNAWB3Coeffs = (0, 0)`), the quadratic local geostrophic velocity vanishes
identically, `localC3` reduces to `ησi / σbar`, and `localEta3` collapses to `ησi / σbar`. -/
theorem geosNAWB3_reduces_to_flatEta (P : SphericalParams) (ησi σbar θi φi dθ dφ θ φ : ℝ) :
    let u := geosNAWB3Coeffs.1; let v := geosNAWB3Coeffs.2
    localVelTheta3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi dθ dφ θ φ = 0 ∧
      localSigmaVelPhi3 (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi dθ dφ θ φ = 0 ∧
      localC3 P ησi σbar (u 0) (u 2) (u 4) (v 1) φi dθ dφ = ησi / σbar ∧
      localEta3 P (localC3 P ησi σbar (u 0) (u 2) (u 4) (v 1) φi dθ dφ)
        (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3) θi φi dθ dφ θ φ = ησi / σbar := by
  intro u v; dsimp only [u, v]
  rw [geosNAWB3Coeffs_fst, geosNAWB3Coeffs_snd, localVelTheta3_def, localSigmaVelPhi3_def,
    localC3_def, localEta3_def]
  simp only [Pi.zero_apply]; exact ⟨by ring, by ring, by ring, by ring⟩

/-- On water-at-rest (`uθ = 0`, `σuφ = 0`), `Geos-AWB2` coincides with `Geos-NAWB2`. -/
theorem geosAWB2_zero_eq_geosNAWB2 (dθ dφ : ℝ) : geosAWB2CoeffsVec dθ dφ 0 0 = geosNAWB2Coeffs := by
  ext k; rw [geosAWB2CoeffsVec_def, localCoeffs2_def, geosNAWB2Coeffs_apply]; fin_cases k <;> simp

/-- Whenever `uθ 0 ≠ 0`, `Geos-AWB2` strictly departs from `Geos-NAWB2`. -/
theorem geosAWB2_ne_geosNAWB2_of_vel_ne_zero (dθ dφ : ℝ) {uθ : Fin 5 → ℝ} (σuφ : Fin 5 → ℝ)
    (hu0 : uθ 0 ≠ 0) : geosAWB2CoeffsVec dθ dφ uθ σuφ ≠ geosNAWB2Coeffs := fun heq ↦ by
  have h0 := congrFun heq 0
  rw [geosAWB2CoeffsVec_def, localCoeffs2_def, geosNAWB2Coeffs_apply] at h0; exact hu0 h0

/-- On water-at-rest (`u' = 0`, `v' = 0`), `Geos-AWB3` coincides with `Geos-NAWB3`. -/
theorem geosAWB3_zero_eq_geosNAWB3 : geosAWB3Coeffs 0 0 = geosNAWB3Coeffs := by
  rw [geosAWB3Coeffs_def, cwenoDivFreeCoeffs3_def, geosNAWB3Coeffs_def]
  ext k <;> fin_cases k <;> simp

/-- Whenever `u' 0 ≠ 0`, `Geos-AWB3` strictly departs from `Geos-NAWB3`. -/
theorem geosAWB3_ne_geosNAWB3_of_vel_ne_zero {u' : Fin 6 → ℝ} (v' : Fin 6 → ℝ)
    (hu0 : u' 0 ≠ 0) : geosAWB3Coeffs u' v' ≠ geosNAWB3Coeffs := fun heq ↦ by
  have h0 := congrFun (congrArg Prod.fst heq) 0
  rw [geosAWB3Coeffs_def, cwenoDivFreeCoeffs3_def, geosNAWB3Coeffs_fst] at h0; exact hu0 h0

end SchemeVariants

end Papers.arxiv_2510_16002
