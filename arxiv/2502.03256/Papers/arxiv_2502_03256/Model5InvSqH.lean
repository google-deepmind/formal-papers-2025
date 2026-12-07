module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03256.CosmologyEquations
public import Papers.arxiv_2502_03256.PhaseSpaceAttractor

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Model 5: Inverse-Squared-Hubble Particle Creation Rate `Γ = Γ₀ H⁻²`

Formalization of Section 3.5 and Table 5 of Halder,
de Haro, Pan, Saha, and Chakraborty (*Matter Creation Cosmologies and Accelerated Expansion*,
`arXiv:2502.03256v2`).

## Main declarations

* `model5RHS`, `model5Reg`, `model5Decel`, `model5_autonomous_reduction`: ODEs (`\ref{DS-5}`,
  `\ref{RG-DS-5}`), deceleration, present-day acceleration, and FLRW reduction (`μ = Γ₀ / H₀³`).
* `contDiff_model5Reg`, `locallyLipschitzOn_model5Reg`,
  `unitSquare_positivelyInvariant_model5Reg`, `interiorUnitSquare_positivelyInvariant_model5Reg`,
  `existsUnique_globalForward_model5Reg`: regularity, invariance, and global well-posedness.
* `model5E₀`–`model5E₇` (`model5E₀_def`, `model5E₁_def`, `model5E₂_def`, `model5E₃_def`,
  `model5E₄_def`, `model5E₅_def`, `model5E₆_def`, `model5E₇_def`), `model5Z₄` (`model5Z₄_def`,
  `model5Z₄_apply`), `model5Reg_eq_zero_iff_of_mem_unitSquare`, `model5_table5_decel_values`,
  `model5_table5_densities`, `model5Decel_model5E₃_tendsto_atBot`: Table 5 equilibria.
* `model5_jacobian_E₀`–`model5_jacobian_E₇` and stability / physical-domain instability theorems.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 3.5
  (`\label{model-5}`, Eqs. (`\ref{DS-5}`)–(`\ref{RG-DS-5}`)) and Table 5.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. System Definitions, Deceleration Parameter, and Autonomous Reduction -/

/-- Autonomous vector field (`\ref{DS-5}`) for Model 5 (`Γ = Γ₀ H⁻²`, `μ = Γ₀ / H₀³`). -/
noncomputable def model5RHS (w μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w + μ * p.2 ^ 3 / (1 - p.2) ^ 3),
    (3 / 2) * p.2 * (1 - p.2) *
      (1 + w * (1 - p.1) - μ * p.1 * p.2 ^ 3 / (3 * (1 - p.2) ^ 3)))

theorem model5RHS_def (w μ : ℝ) : model5RHS w μ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w + μ * p.2 ^ 3 / (1 - p.2) ^ 3),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - μ * p.1 * p.2 ^ 3 / (3 * (1 - p.2) ^ 3))) := by rfl

@[simp] theorem model5RHS_apply (w μ : ℝ) (p : ℝ × ℝ) : model5RHS w μ p =
    (p.1 * (1 - p.1) * (3 * w + μ * p.2 ^ 3 / (1 - p.2) ^ 3),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - μ * p.1 * p.2 ^ 3 / (3 * (1 - p.2) ^ 3))) := by rfl

/-- Regularized vector field (`\ref{RG-DS-5}`) in rescaled time `dN = (1 - z)³ dτ`. -/
noncomputable def model5Reg (w μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3),
    (3 / 2) * p.2 * (1 - p.2) *
      ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3))

theorem model5Reg_def (w μ : ℝ) : model5Reg w μ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3),
      (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3)) := by rfl

@[simp] theorem model5Reg_apply (w μ : ℝ) (p : ℝ × ℝ) : model5Reg w μ p =
    (p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3),
      (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3)) := by rfl

/-- Deceleration parameter `q = (1 + 3 w (1 - x) - μ x z³ / (1 - z)³) / 2` for Model 5. -/
noncomputable def model5Decel (w μ x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - μ * x * z ^ 3 / (1 - z) ^ 3) / 2

theorem model5Decel_def (w μ : ℝ) : model5Decel w μ = fun x z : ℝ ↦
    (1 + 3 * w * (1 - x) - μ * x * z ^ 3 / (1 - z) ^ 3) / 2 := by rfl

@[simp] theorem model5Decel_apply (w μ x z : ℝ) :
    model5Decel w μ x z = (1 + 3 * w * (1 - x) - μ * x * z ^ 3 / (1 - z) ^ 3) / 2 := by rfl

theorem model5RHS_eq_inv_cube_mul_model5Reg {w μ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    model5RHS w μ p = ((1 - p.2) ^ 3)⁻¹ • model5Reg w μ p := by
  have hz1 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp only [model5RHS_apply, model5Reg_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hz1]

theorem model5Decel_present_neg_iff (w μ x : ℝ) :
    model5Decel w μ x (1 / 2) < 0 ↔ (1 - μ) * x + (1 + 3 * w) * (1 - x) < 0 := by
  have h : model5Decel w μ x (1 / 2) = ((1 - μ) * x + (1 + 3 * w) * (1 - x)) / 2 := by
    rw [model5Decel_apply]; ring
  rw [h]; constructor <;> intro hh <;> linarith

theorem model5_autonomous_reduction
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm :
      ρdmd + 3 * (ad t / a t) * (1 - (Γ₀ / (ad t / a t) ^ 2) / (3 * (ad t / a t))) *
        ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ₀ / (ad t / a t) ^ 2) (ad t / a t) (ρ_dm t) +
        w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let μ : ℝ := Γ₀ / H₀ ^ 3
    HasDerivAt x (H t * (model5RHS w μ (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model5RHS w μ (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model5Decel w μ (x t) (z t) ∧
    effectiveDMEoS (Γ₀ / H t ^ 2) (H t) = -(μ * z t ^ 3 / (3 * (1 - z t) ^ 3)) := by
  intro H Hdot x z μ
  obtain ⟨hx', hz'⟩ := autonomous_ode_reduction (Γ := fun u ↦ Γ₀ / (ad u / a u) ^ 2)
    ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
  obtain ⟨hz_ne_one, hHz⟩ := hubble_eq_of_dimlessZ hH hsum hH₀
  dsimp only [H, Hdot, x, z, μ] at hx' hz' hz_ne_one hHz ⊢
  set xt := dimlessX κ (ρ_dm t) (ad t / a t); set zt := dimlessZ H₀ (ad t / a t)
  have hz1 : 1 - zt ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  have hz0 : zt ≠ 0 := by dsimp [zt]; rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have hΓH : Γ₀ / (ad t / a t) ^ 2 / (ad t / a t) =
      (Γ₀ / H₀ ^ 3) * zt ^ 3 / (1 - zt) ^ 3 := by
    rw [hHz]; field_simp [hH₀, hz1, hz0]
  have hdec := decelerationParam_two_fluid hH hH₀ hsum hfried1 hfried2
  dsimp only at hdec
  refine ⟨hx'.congr_deriv ?_, hz'.congr_deriv ?_, ?_, ?_⟩
  · rw [model5RHS_apply]; dsimp only; rw [hΓH]
  · rw [model5RHS_apply]; dsimp only
    rw [show Γ₀ / (ad t / a t) ^ 2 * xt / (3 * (ad t / a t)) =
      (Γ₀ / (ad t / a t) ^ 2 / (ad t / a t)) * xt / 3 by ring, hΓH]; field_simp [hz1]
  · rw [hdec, model5Decel_apply, show Γ₀ / (ad t / a t) ^ 2 * xt * zt / ((1 - zt) * H₀) =
      (Γ₀ / H₀ ^ 3) * xt * zt ^ 3 / (1 - zt) ^ 3 from by
      calc Γ₀ / (ad t / a t) ^ 2 * xt * zt / ((1 - zt) * H₀)
          = Γ₀ / (H₀ * (1 - zt) / zt) ^ 2 * xt * zt / ((1 - zt) * H₀) := by rw [← hHz]
        _ = (Γ₀ / H₀ ^ 3) * xt * zt ^ 3 / (1 - zt) ^ 3 := by field_simp [hH₀, hz1, hz0]]
  · rw [effectiveDMEoS_def, show Γ₀ / (ad t / a t) ^ 2 / (3 * (ad t / a t)) =
      (Γ₀ / (ad t / a t) ^ 2 / (ad t / a t)) / 3 by ring, hΓH]; field_simp [hz1]

/-! ### 2. Regularity, Positive Invariance, and Global Forward Solutions -/

theorem contDiff_model5Reg (w μ : ℝ) : ContDiff ℝ 1 (model5Reg w μ) := by
  rw [model5Reg_def]; fun_prop

theorem locallyLipschitzOn_model5Reg (w μ : ℝ) : LocallyLipschitzOn univ (model5Reg w μ) :=
  locallyLipschitzOn_univ_of_contDiff (contDiff_model5Reg w μ)

private lemma model5Reg_fst_factored (w μ : ℝ) (p : ℝ × ℝ) :
    (model5Reg w μ p).1 = p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3) := by rfl

private lemma model5Reg_snd_factored (w μ : ℝ) (p : ℝ × ℝ) :
    (model5Reg w μ p).2 = p.2 * (1 - p.2) *
      ((3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3)) := by
  rw [model5Reg_apply]; ring

theorem unitSquare_positivelyInvariant_model5Reg (w μ : ℝ) :
    ODE.IsPositivelyInvariant (model5Reg w μ) unitSquare :=
  unitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (model5Reg_fst_factored w μ) (model5Reg_snd_factored w μ)

theorem interiorUnitSquare_positivelyInvariant_model5Reg (w μ : ℝ) :
    ODE.IsPositivelyInvariant (model5Reg w μ) interiorUnitSquare :=
  interiorUnitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (model5Reg_fst_factored w μ) (model5Reg_snd_factored w μ)

theorem existsUnique_globalForward_model5Reg (w μ : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ δ →
        EqOn δ sol (Ici 0) :=
  existsUnique_globalForward_unitSquare (locallyLipschitzOn_model5Reg w μ)
    (by fun_prop) (by fun_prop) (model5Reg_fst_factored w μ) (model5Reg_snd_factored w μ) hp₀

/-! ### 3. Critical Points `E₀`–`E₇`, Classification, and Table 5 Parameters -/

/-- Critical point `E₀ = (0, 0)` (second-fluid dominated). -/
def model5E₀ : ℝ × ℝ := (0, 0)
theorem model5E₀_def : model5E₀ = (0, 0) := by rfl
/-- Critical point `E₁ = (1, 0)` (dark-matter dominated). -/
def model5E₁ : ℝ × ℝ := (1, 0)
theorem model5E₁_def : model5E₁ = (1, 0) := by rfl
/-- Critical point `E₂ = (0, 1)` (second-fluid dominated, `z = 1`). -/
def model5E₂ : ℝ × ℝ := (0, 1)
theorem model5E₂_def : model5E₂ = (0, 1) := by rfl
/-- Critical point `E₃ = (1, 1)` (dark-matter dominated, `z = 1`). -/
def model5E₃ : ℝ × ℝ := (1, 1)
theorem model5E₃_def : model5E₃ = (1, 1) := by rfl

/-- Threshold coordinate `z₄ = 1 / (1 + (μ / 3) ^ (1 / 3))` for Model 5 (`μ > 0`). -/
noncomputable def model5Z₄ (μ : ℝ) : ℝ := 1 / (1 + (μ / 3) ^ (1 / 3 : ℝ))
theorem model5Z₄_def : model5Z₄ = fun μ : ℝ ↦ 1 / (1 + (μ / 3) ^ (1 / 3 : ℝ)) := by rfl
theorem model5Z₄_apply (μ : ℝ) : model5Z₄ μ = 1 / (1 + (μ / 3) ^ (1 / 3 : ℝ)) := by rfl

/-- Critical point `E₄(μ) = (1, z₄)` (late-time dark-matter accelerated attractor). -/
noncomputable def model5E₄ (μ : ℝ) : ℝ × ℝ := (1, model5Z₄ μ)
theorem model5E₄_def : model5E₄ = fun μ : ℝ ↦ (1, model5Z₄ μ) := by rfl
@[simp] theorem model5E₄_apply (μ : ℝ) : model5E₄ μ = (1, model5Z₄ μ) := by rfl
/-- Critical line `E₅(z) = (0, z)` (`w = -1`, second-fluid dominated). -/
def model5E₅ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model5E₅_def : model5E₅ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model5E₅_apply (z : ℝ) : model5E₅ z = (0, z) := by rfl
/-- Critical line `E₆(μ, x) = (x, z₄)` (`w = -1`, scaling attractor). -/
noncomputable def model5E₆ (μ x : ℝ) : ℝ × ℝ := (x, model5Z₄ μ)
theorem model5E₆_def : model5E₆ = fun μ x : ℝ ↦ (x, model5Z₄ μ) := by rfl
@[simp] theorem model5E₆_apply (μ x : ℝ) : model5E₆ μ x = (x, model5Z₄ μ) := by rfl
/-- Critical line `E₇(x) = (x, 0)` (`w = 0`, decelerating scaling line). -/
def model5E₇ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model5E₇_def : model5E₇ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model5E₇_apply (x : ℝ) : model5E₇ x = (x, 0) := by rfl

private lemma cbrt_cube_m5 {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

theorem model5Z₄_pos {μ : ℝ} (hμ : 0 ≤ μ) : 0 < model5Z₄ μ := by
  have hnn : 0 ≤ (μ / 3) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [model5Z₄_apply]; exact div_pos one_pos (by linarith)

theorem model5Z₄_lt_one {μ : ℝ} (hμ : 0 < μ) : model5Z₄ μ < 1 := by
  rw [model5Z₄_apply]
  have hs : 0 < (μ / 3) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem model5Z₄_mem_Ioo {μ : ℝ} (hμ : 0 < μ) : model5Z₄ μ ∈ Ioo 0 1 :=
  ⟨model5Z₄_pos hμ.le, model5Z₄_lt_one hμ⟩

theorem model5E₄_mem_unitSquare {μ : ℝ} (hμ : 0 < μ) : model5E₄ μ ∈ unitSquare := by
  rw [model5E₄_apply, mem_unitSquare_iff]
  exact ⟨by norm_num, le_rfl, (model5Z₄_pos hμ.le).le, (model5Z₄_lt_one hμ).le⟩

theorem model5Z₄_cube_rel {μ : ℝ} (hμ : 0 ≤ μ) :
    μ * model5Z₄ μ ^ 3 = 3 * (1 - model5Z₄ μ) ^ 3 := by
  rw [model5Z₄_apply]; set s : ℝ := (μ / 3) ^ (1 / 3 : ℝ)
  have hs_nn : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hμ_eq : μ = 3 * s ^ 3 := by linarith [cbrt_cube_m5 (by positivity : 0 ≤ μ / 3)]
  have h1s : 1 + s ≠ 0 := by linarith
  change μ * (1 / (1 + s)) ^ 3 = 3 * (1 - 1 / (1 + s)) ^ 3; rw [hμ_eq]; field_simp [h1s]; ring

theorem model5Z₄_poly_factor {μ : ℝ} (hμ : 0 ≤ μ) (z : ℝ) :
    μ * z ^ 3 - 3 * (1 - z) ^ 3 =
      3 * (1 + (μ / 3) ^ (1 / 3 : ℝ)) *
        (((μ / 3) ^ (1 / 3 : ℝ) * z) ^ 2 + (μ / 3) ^ (1 / 3 : ℝ) * z * (1 - z) + (1 - z) ^ 2) *
        (z - model5Z₄ μ) := by
  rw [model5Z₄_apply]; set s : ℝ := (μ / 3) ^ (1 / 3 : ℝ)
  have hs_nn : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hμ_eq : μ = 3 * s ^ 3 := by linarith [cbrt_cube_m5 (by positivity : 0 ≤ μ / 3)]
  have h1s : 1 + s ≠ 0 := by linarith
  change μ * z ^ 3 - 3 * (1 - z) ^ 3 =
    3 * (1 + s) * ((s * z) ^ 2 + s * z * (1 - z) + (1 - z) ^ 2) * (z - 1 / (1 + s))
  rw [hμ_eq]; field_simp [h1s]; ring

private lemma poly_factor_pos_m5 {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    0 < 3 * (1 + (μ / 3) ^ (1 / 3 : ℝ)) *
      (((μ / 3) ^ (1 / 3 : ℝ) * z) ^ 2 + (μ / 3) ^ (1 / 3 : ℝ) * z * (1 - z) + (1 - z) ^ 2) := by
  set s : ℝ := (μ / 3) ^ (1 / 3 : ℝ); have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hsq : 0 < (s * z) ^ 2 + (1 - z) ^ 2 := by
    by_cases hz : z = 1
    · subst hz; simp [sq_pos_of_pos hs]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hz)))
  have hid : 2 * ((s * z) ^ 2 + s * z * (1 - z) + (1 - z) ^ 2) =
      (s * z) ^ 2 + (1 - z) ^ 2 + (s * z + (1 - z)) ^ 2 := by ring
  have hquad : 0 < (s * z) ^ 2 + s * z * (1 - z) + (1 - z) ^ 2 := by
    linarith [sq_nonneg (s * z + (1 - z))]
  positivity

theorem model5Reg_model5E₀ (w μ : ℝ) : model5Reg w μ model5E₀ = 0 := by simp [model5E₀_def]
theorem model5Reg_model5E₁ (w μ : ℝ) : model5Reg w μ model5E₁ = 0 := by simp [model5E₁_def]
theorem model5Reg_model5E₂ (w μ : ℝ) : model5Reg w μ model5E₂ = 0 := by simp [model5E₂_def]
theorem model5Reg_model5E₃ (w μ : ℝ) : model5Reg w μ model5E₃ = 0 := by simp [model5E₃_def]

theorem model5Reg_model5E₄ (w : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) : model5Reg w μ (model5E₄ μ) = 0 := by
  have hrel := model5Z₄_cube_rel hμ
  ext <;> simp only [model5E₄_apply, model5Reg_apply, Prod.fst_zero, Prod.snd_zero]
  · ring
  · rw [show (1 + w * (1 - 1)) * (1 - model5Z₄ μ) ^ 3 - μ * 1 * model5Z₄ μ ^ 3 / 3 =
      (3 * (1 - model5Z₄ μ) ^ 3 - μ * model5Z₄ μ ^ 3) / 3 by ring,
      show 3 * (1 - model5Z₄ μ) ^ 3 - μ * model5Z₄ μ ^ 3 = 0 by linarith]; ring

theorem model5Reg_model5E₅ (μ z : ℝ) : model5Reg (-1) μ (model5E₅ z) = 0 := by ext <;> simp

theorem model5Reg_model5E₆ {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    model5Reg (-1) μ (model5E₆ μ x) = 0 := by
  have hrel := model5Z₄_cube_rel hμ
  ext <;> simp only [model5E₆_apply, model5Reg_apply, Prod.fst_zero, Prod.snd_zero]
  · rw [show 3 * (-1 : ℝ) * (1 - model5Z₄ μ) ^ 3 + μ * model5Z₄ μ ^ 3 =
      μ * model5Z₄ μ ^ 3 - 3 * (1 - model5Z₄ μ) ^ 3 by ring, hrel, sub_self, mul_zero]
  · rw [show (1 + -1 * (1 - x)) * (1 - model5Z₄ μ) ^ 3 - μ * x * model5Z₄ μ ^ 3 / 3 =
      x * (3 * (1 - model5Z₄ μ) ^ 3 - μ * model5Z₄ μ ^ 3) / 3 by ring,
      show 3 * (1 - model5Z₄ μ) ^ 3 - μ * model5Z₄ μ ^ 3 = 0 by linarith]; ring

theorem model5Reg_model5E₇ (μ x : ℝ) : model5Reg 0 μ (model5E₇ x) = 0 := by ext <;> simp

/-- Complete classification of equilibria of `model5Reg w μ` in `unitSquare` for `μ > 0`. -/
theorem model5Reg_eq_zero_iff_of_mem_unitSquare {w μ : ℝ} (hμ : 0 < μ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    model5Reg w μ p = 0 ↔
      p = model5E₀ ∨ p = model5E₁ ∨ p = model5E₂ ∨ p = model5E₃ ∨ p = model5E₄ μ ∨
        (w = -1 ∧ (p = model5E₅ p.2 ∨ p = model5E₆ μ p.1)) ∨ (w = 0 ∧ p = model5E₇ p.1) := by
  constructor
  · rcases p with ⟨x, z⟩; rw [mem_unitSquare_iff] at hp; intro heq
    have h1 : x * (1 - x) * (3 * w * (1 - z) ^ 3 + μ * z ^ 3) = 0 := by
      simpa [model5Reg_apply] using congrArg Prod.fst heq
    have h2 : (3 / 2) * z * (1 - z) *
        ((1 + w * (1 - x)) * (1 - z) ^ 3 - μ * x * z ^ 3 / 3) = 0 := by
      simpa [model5Reg_apply] using congrArg Prod.snd heq
    have hlin_z : μ * z ^ 3 - 3 * (1 - z) ^ 3 = 0 → z = model5Z₄ μ := fun hq ↦ by
      rw [model5Z₄_poly_factor hμ.le z] at hq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (poly_factor_pos_m5 hμ z).ne')
    have h2_simp : 0 < z → z < 1 → (1 + w * (1 - x)) * (1 - z) ^ 3 - μ * x * z ^ 3 / 3 = 0 :=
      fun hz0 hz1 ↦ (mul_eq_zero.mp h2).resolve_left (by nlinarith)
    rcases mul_eq_zero.mp h1 with hxx | hlin
    · rcases mul_eq_zero.mp hxx with rfl | hx1
      · rcases hp.2.2.1.eq_or_lt with rfl | hz0; · exact Or.inl rfl
        rcases hp.2.2.2.eq_or_lt with rfl | hz1; · exact Or.inr (Or.inr (Or.inl rfl))
        have h2' := h2_simp hz0 hz1
        simp only [sub_zero, mul_one, mul_zero, zero_mul, zero_div] at h2'
        have hw : w = -1 := by
          linarith [(mul_eq_zero.mp h2').resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr hz1.ne'))]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, Or.inl rfl⟩)))))
      · have hx : x = 1 := by linarith
        subst hx; rcases hp.2.2.1.eq_or_lt with rfl | hz0; · exact Or.inr (Or.inl rfl)
        rcases hp.2.2.2.eq_or_lt with rfl | hz1; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        have h2' := h2_simp hz0 hz1; simp only [sub_self, mul_zero, add_zero, one_mul] at h2'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hlin_z (by linarith)])))))
    · rcases hp.2.2.1.eq_or_lt with rfl | hz0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, rfl⟩)))))
      rcases hp.2.2.2.eq_or_lt with rfl | hz1; · simp at hlin; linarith
      have h2' := h2_simp hz0 hz1
      have hw1 : (1 + w) * (1 - z) ^ 3 = 0 := by
        have hid : (1 + w) * (1 - z) ^ 3 =
            ((1 + w * (1 - x)) * (1 - z) ^ 3 - μ * x * z ^ 3 / 3) +
              x * (3 * w * (1 - z) ^ 3 + μ * z ^ 3) / 3 := by ring
        rw [hid, h2', hlin]; ring
      have hw : w = -1 := by
        linarith [(mul_eq_zero.mp hw1).resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr hz1.ne'))]
      have hz : z = model5Z₄ μ := by rw [hw] at hlin; exact hlin_z (by linarith)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, Or.inr (by simp [hz])⟩)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨rfl, h5 | h6⟩ | ⟨rfl, h7⟩)
    all_goals first
      | exact model5Reg_model5E₀ w μ | exact model5Reg_model5E₁ w μ
      | exact model5Reg_model5E₂ w μ | exact model5Reg_model5E₃ w μ
      | exact model5Reg_model5E₄ w hμ.le | (rw [h5]; exact model5Reg_model5E₅ μ p.2)
      | (rw [h6]; exact model5Reg_model5E₆ hμ.le p.1) | (rw [h7]; exact model5Reg_model5E₇ μ p.1)

/-- Table 5 deceleration values at `E₀`, `E₁`, `E₄`, `E₅`, `E₆`, `E₇`, plus `E₂` denominator
collapse (`1 - z = 0`). -/
theorem model5_table5_decel_values {w μ x_c z_c : ℝ} (hμ : 0 < μ) (hz_c : z_c ≠ 1) :
    model5Decel w μ model5E₀.1 model5E₀.2 = (1 + 3 * w) / 2 ∧
    (model5Decel w μ model5E₀.1 model5E₀.2 < 0 ↔ w < -(1 / 3)) ∧
    model5Decel w μ model5E₁.1 model5E₁.2 = 1 / 2 ∧ 1 - model5E₂.2 = 0 ∧
    model5Decel w μ (model5E₄ μ).1 (model5E₄ μ).2 = -1 ∧
    model5Decel (-1) μ (model5E₅ z_c).1 (model5E₅ z_c).2 = -1 ∧
    model5Decel (-1) μ (model5E₆ μ x_c).1 (model5E₆ μ x_c).2 = -1 ∧
    model5Decel 0 μ (model5E₇ x_c).1 (model5E₇ x_c).2 = 1 / 2 := by
  have hz1 : 1 - z_c ≠ 0 := sub_ne_zero.mpr hz_c.symm
  have h1z4 : 1 - model5Z₄ μ ≠ 0 := sub_ne_zero.mpr (model5Z₄_lt_one hμ).ne'
  have hrel := model5Z₄_cube_rel hμ.le
  refine ⟨by simp [model5E₀_def], ?_, by simp [model5E₁_def], by simp [model5E₂_def], ?_, ?_, ?_,
    by simp [model5E₇_apply]⟩
  · simp only [model5E₀_def, model5Decel_apply]; constructor <;> intro h <;> linarith
  · simp only [model5E₄_apply, model5Decel_apply]; rw [mul_one, hrel]; field_simp [h1z4]; ring
  · simp only [model5E₅_apply, model5Decel_apply]; field_simp [hz1]; ring
  · simp only [model5E₆_apply, model5Decel_apply]
    rw [show μ * x_c * model5Z₄ μ ^ 3 = x_c * (μ * model5Z₄ μ ^ 3) by ring, hrel]
    field_simp [h1z4]; ring

theorem model5_table5_densities (μ x_c z_c : ℝ) :
    (1 - model5E₀.1 = 1 ∧ model5E₀.1 = 0) ∧ (1 - model5E₁.1 = 0 ∧ model5E₁.1 = 1) ∧
    (1 - model5E₂.1 = 1 ∧ model5E₂.1 = 0) ∧ (1 - model5E₃.1 = 0 ∧ model5E₃.1 = 1) ∧
    (1 - (model5E₄ μ).1 = 0 ∧ (model5E₄ μ).1 = 1) ∧
    (1 - (model5E₅ z_c).1 = 1 ∧ (model5E₅ z_c).1 = 0) ∧
    (1 - (model5E₆ μ x_c).1 = 1 - x_c ∧ (model5E₆ μ x_c).1 = x_c) ∧
    (1 - (model5E₇ x_c).1 = 1 - x_c ∧ (model5E₇ x_c).1 = x_c) := by
  simp [model5E₀_def, model5E₁_def, model5E₂_def, model5E₃_def]

theorem model5Decel_model5E₃_tendsto_atBot {w μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun z ↦ model5Decel w μ 1 z) (𝓝[<] 1) atBot := by
  rw [show (fun z ↦ model5Decel w μ 1 z) = fun z ↦ (1 - μ * z ^ 3 / (1 - z) ^ 3) / 2 by
    funext z; simp [model5Decel_apply], tendsto_atBot]
  intro B; let M := max (1 - 2 * B) 1; have hM : 0 < M := by linarith [le_max_right (1 - 2 * B) 1]
  let δ := min (μ / (8 * M)) (1 / 2); have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with z hz
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hz_half : 1 / 2 < z := by linarith [hz.1, min_le_right (μ / (8 * M)) (1 / 2)]
  have hz_cube : 1 / 8 < z ^ 3 := by nlinarith [sq_nonneg z]
  have h1z_lt : 1 - z < μ / (8 * M) := by linarith [hz.1, min_le_left (μ / (8 * M)) (1 / 2)]
  have h1z_le1 : 1 - z ≤ 1 := by linarith
  have h1z_cube : (1 - z) ^ 3 < μ / (8 * M) :=
    (by nlinarith [sq_nonneg (1 - z)] : (1 - z) ^ 3 ≤ 1 - z).trans_lt h1z_lt
  have hdiv : M < μ * z ^ 3 / (1 - z) ^ 3 := by
    rw [lt_div_iff₀ (pow_pos h1z 3)]
    have hmul : M * (μ / (8 * M)) = μ / 8 := by field_simp [hM.ne']
    nlinarith [mul_lt_mul_of_pos_left h1z_cube hM]
  exact (div_le_div_of_nonneg_right (sub_le_sub_left hdiv.le 1) (by norm_num)).trans
    (by linarith [le_max_left (1 - 2 * B) 1])

/-! ### 4. Jacobians and Characteristic Polynomial Eigenvalues (Table 5) -/

theorem hasFDerivAt_model5Reg (w μ x z : ℝ) :
    let a := (1 - 2 * x) * (3 * w * (1 - z) ^ 3 + μ * z ^ 3)
    let b := x * (1 - x) * (3 * μ * z ^ 2 - 9 * w * (1 - z) ^ 2)
    let c := -(1 / 2) * z * (1 - z) * (3 * w * (1 - z) ^ 3 + μ * z ^ 3)
    let d := (3 / 2) * ((1 - 2 * z) * ((1 + w * (1 - x)) * (1 - z) ^ 3 - μ * x * z ^ 3 / 3) +
      z * (1 - z) * (-3 * (1 + w * (1 - x)) * (1 - z) ^ 2 - μ * x * z ^ 2))
    HasFDerivAt (model5Reg w μ) (ODE.prodMatrixCLM !![a, b; c, d]) (x, z) := by
  intro a b c d; let p₀ : ℝ × ℝ := (x, z)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ; let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) dx p₀ := dx.hasFDerivAt
  have hz : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) dz p₀ := dz.hasFDerivAt
  have h1z3 : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.2) ^ 3) ((-3 * (1 - z) ^ 2) • dz) p₀ :=
    ((hz.const_sub 1).pow 3).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dz])
  have hz3 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 3) ((3 * z ^ 2) • dz) p₀ :=
    (hz.pow 3).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dz])
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model5Reg w μ p).1) (a • dx + b • dz) p₀ :=
    ((hx.fun_mul (hx.const_sub 1)).fun_mul
      ((h1z3.const_mul (3 * w)).add (hz3.const_mul μ))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀, a, b, dx, dz]; ring)
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model5Reg w μ p).2) (c • dx + d • dz) p₀ := by
    have hbr1 := (((hx.const_sub 1).const_mul w).const_add 1).fun_mul h1z3
    have hbr2 : HasFDerivAt (fun p : ℝ × ℝ ↦ μ * p.1 * p.2 ^ 3 / 3)
        ((μ * z ^ 3 / 3) • dx + (μ * x * z ^ 2) • dz) p₀ := by
      simpa only [div_eq_mul_inv, mul_assoc] using
        (((hx.const_mul μ).fun_mul hz3).mul_const (3 : ℝ)⁻¹).congr_fderiv
          (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dx, dz]; ring)
    exact (((hz.const_mul (3 / 2)).fun_mul (hz.const_sub 1)).fun_mul
      (hbr1.sub hbr2)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀, c, d, dx, dz]; ring)
  exact hasFDerivAt_prodMatrixCLM hf1 hf2

private lemma mat2_eq_m5 {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) :
    !![a₁₁, a₁₂; a₂₁, a₂₂] = !![b₁₁, b₁₂; b₂₁, b₂₂] := by subst h₁₁ h₁₂ h₂₁ h₂₂; rfl

theorem model5_jacobian_E₀ (w μ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * w, 0; 0, (3 / 2) * (1 + w)]
    HasFDerivAt (model5Reg w μ) (ODE.prodMatrixCLM M) model5E₀ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ((3 * w : ℝ) : ℂ) ∨ lam = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model5E₀_def]; convert hasFDerivAt_model5Reg w μ 0 0 using 2
  refine mat2_eq_m5 ?_ ?_ ?_ ?_ <;> ring

theorem model5_jacobian_E₁ (w μ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3 * w, 0; 0, 3 / 2]
    HasFDerivAt (model5Reg w μ) (ODE.prodMatrixCLM M) model5E₁ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ((-3 * w : ℝ) : ℂ) ∨ lam = ((3 / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model5E₁_def]; convert hasFDerivAt_model5Reg w μ 1 0 using 2
  refine mat2_eq_m5 ?_ ?_ ?_ ?_ <;> ring

theorem model5_jacobian_E₂ (w μ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![μ, 0; 0, 0]
    HasFDerivAt (model5Reg w μ) (ODE.prodMatrixCLM M) model5E₂ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔ lam = (μ : ℂ) ∨ lam = 0 := by
  intro M; refine ⟨?_, fun lam ↦ ?_⟩
  · rw [model5E₂_def]; convert hasFDerivAt_model5Reg w μ 0 1 using 2
    refine mat2_eq_m5 ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl) lam

theorem model5_jacobian_E₃ (w μ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-μ, 0; 0, μ / 2]
    HasFDerivAt (model5Reg w μ) (ODE.prodMatrixCLM M) model5E₃ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ((-μ : ℝ) : ℂ) ∨ lam = ((μ / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model5E₃_def]; convert hasFDerivAt_model5Reg w μ 1 1 using 2
  refine mat2_eq_m5 ?_ ?_ ?_ ?_ <;> ring

theorem model5_jacobian_E₄ {w μ : ℝ} (hμ : 0 ≤ μ) :
    let m₁₁ := -(μ * (1 + w) / (1 + (μ / 3) ^ (1 / 3 : ℝ)) ^ 3)
    let m₂₁ := -(1 / 2) * model5Z₄ μ * (1 - model5Z₄ μ) *
      (μ * (1 + w) / (1 + (μ / 3) ^ (1 / 3 : ℝ)) ^ 3)
    let m₂₂ := -(3 * μ / (2 * (1 + (μ / 3) ^ (1 / 3 : ℝ)) ^ 3))
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![m₁₁, 0; m₂₁, m₂₂]
    HasFDerivAt (model5Reg w μ) (ODE.prodMatrixCLM M) (model5E₄ μ) ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = (m₁₁ : ℂ) ∨ lam = (m₂₂ : ℂ) := by
  intro m₁₁ m₂₁ m₂₂ M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inr rfl) lam⟩
  rw [model5E₄_apply]; convert hasFDerivAt_model5Reg w μ 1 (model5Z₄ μ) using 2
  dsimp only [M, m₁₁, m₂₁, m₂₂]; rw [model5Z₄_apply]; set s : ℝ := (μ / 3) ^ (1 / 3 : ℝ)
  have hs_nn : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hμ_eq : μ = 3 * s ^ 3 := by linarith [cbrt_cube_m5 (by positivity : 0 ≤ μ / 3)]
  have h1s : 1 + s ≠ 0 := by linarith
  rw [hμ_eq]; refine mat2_eq_m5 ?_ (by ring) ?_ ?_ <;> (field_simp [h1s]; ring)

theorem model5_jacobian_E₅ (μ z_c : ℝ) :
    let m₁₁ := μ * z_c ^ 3 - 3 * (1 - z_c) ^ 3
    let m₂₁ := -(1 / 2) * z_c * (1 - z_c) * (μ * z_c ^ 3 - 3 * (1 - z_c) ^ 3)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![m₁₁, 0; m₂₁, 0]
    HasFDerivAt (model5Reg (-1) μ) (ODE.prodMatrixCLM M) (model5E₅ z_c) ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔ lam = (m₁₁ : ℂ) ∨ lam = 0 := by
  intro m₁₁ m₂₁ M; refine ⟨?_, fun lam ↦ ?_⟩
  · rw [model5E₅_apply]; convert hasFDerivAt_model5Reg (-1) μ 0 z_c using 2
    dsimp only [M, m₁₁, m₂₁]; refine mat2_eq_m5 ?_ ?_ ?_ ?_ <;> ring
  · simpa [M, m₁₁] using charpoly_roots_of_diag_zero (M := M) (Or.inr rfl) lam

theorem model5_jacobian_E₆ {μ : ℝ} (hμ : 0 ≤ μ) (x_c : ℝ) :
    let s := (μ / 3) ^ (1 / 3 : ℝ)
    let m₁₂ := 9 * s ^ 2 * x_c * (1 - x_c) / (1 + s)
    let m₂₂ := -(3 * μ * x_c / (2 * (1 + s) ^ 3))
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, m₁₂; 0, m₂₂]
    HasFDerivAt (model5Reg (-1) μ) (ODE.prodMatrixCLM M) (model5E₆ μ x_c) ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔ lam = 0 ∨ lam = (m₂₂ : ℂ) := by
  intro s m₁₂ m₂₂ M; refine ⟨?_, fun lam ↦ ?_⟩
  · rw [model5E₆_apply]; convert hasFDerivAt_model5Reg (-1) μ x_c (model5Z₄ μ) using 2
    dsimp only [M, m₁₂, m₂₂, s]; rw [model5Z₄_apply]; set t : ℝ := (μ / 3) ^ (1 / 3 : ℝ)
    have ht_nn : 0 ≤ t := Real.rpow_nonneg (by positivity) _
    have hμ_eq : μ = 3 * t ^ 3 := by linarith [cbrt_cube_m5 (by positivity : 0 ≤ μ / 3)]
    have h1t : 1 + t ≠ 0 := by linarith
    rw [hμ_eq]; refine mat2_eq_m5 ?_ ?_ ?_ ?_ <;> (field_simp [h1t]; ring)
  · simpa [M, m₂₂] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl) lam

theorem model5_jacobian_E₇ (μ x_c : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 3 / 2]
    HasFDerivAt (model5Reg 0 μ) (ODE.prodMatrixCLM M) (model5E₇ x_c) ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = 0 ∨ lam = ((3 / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model5E₇_apply]; convert hasFDerivAt_model5Reg 0 μ x_c 0 using 2
  refine mat2_eq_m5 ?_ ?_ ?_ ?_ <;> ring

/-! ### 5. Local Stability and Physical-Domain Instability (Table 5) -/

private lemma min_half_pos_m5 {δ : ℝ} (hδ : 0 < δ) : 0 < min (δ / 2) (1 / 2) :=
  lt_min (half_pos hδ) (by norm_num)

private lemma min_half_ball0_m5 {δ : ℝ} (hδ : 0 < δ) : min (δ / 2) (1 / 2) ∈ ball (0 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (min_half_pos_m5 hδ)]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma min_half_ball1_m5 {δ : ℝ} (hδ : 0 < δ) :
    1 - min (δ / 2) (1 / 2) ∈ ball (1 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (min_half_pos_m5 hδ)]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma ball_prod_m5 {x₀ z₀ x z δ : ℝ} (hx : x ∈ ball x₀ δ) (hz : z ∈ ball z₀ δ) :
    (x, z) ∈ ball (x₀, z₀) δ := by
  rw [mem_ball_iff_norm]; exact max_lt (mem_ball_iff_norm.mp hx) (mem_ball_iff_norm.mp hz)

private lemma ball_pos_of_cont_m5 {g : ℝ → ℝ} (hg : Continuous g) {z₀ : ℝ} (hpos : 0 < g z₀) :
    ∃ r > 0, ∀ z ∈ closedBall z₀ r, 0 < g z := by
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt (Ioi_mem_nhds hpos))
  exact ⟨r₁ / 2, half_pos hr₁, fun z hz ↦ hmem <| by
    rw [mem_ball]; exact (mem_closedBall.mp hz).trans_lt (half_lt_self hr₁)⟩

theorem model5_E₀_isLocallyAsymptoticallyStable {w μ : ℝ} (hw : w < -1) :
    ODE.IsLocallyAsymptoticallyStable (model5Reg w μ) model5E₀ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model5Reg_model5E₀ w μ)
    (model5_jacobian_E₀ w μ).1 (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith)

theorem model5_E₀_not_isLyapunovStableIn {w μ : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStableIn (model5Reg w μ) unitSquare model5E₀ := by
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) ^ 4 * (1 + w)
  refine not_isLyapunovStableIn_edge_z_add (f := model5Reg w μ) (g := g) (x₀ := 0) (z₀ := 0)
    (r₀ := 1 / 2) (by norm_num) (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model5Reg_apply, g]; ring) (fun z hz hpos ↦ by
      have hz_le : z ≤ 1 / 2 := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hz
      have h1z : 0 < 1 - z := (by linarith); have hw1 : 0 < 1 + w := by linarith
      dsimp [g]; positivity)
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), min_half_ball0_m5 hδ, mem_unitSquare_iff.mpr
      ⟨le_rfl, by norm_num, (min_half_pos_m5 hδ).le, (min_le_right _ _).trans (by norm_num)⟩,
      min_half_pos_m5 hδ⟩

theorem model5_E₀_not_isLyapunovStable {w μ : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStable (model5Reg w μ) model5E₀ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (by simp [model5E₀_def])
    (model5_E₀_not_isLyapunovStableIn hw)

theorem model5_E₁_not_isLyapunovStableIn (w μ : ℝ) :
    ¬ ODE.IsLyapunovStableIn (model5Reg w μ) unitSquare model5E₁ := by
  let h : ℝ → ℝ := fun z ↦ (1 - z) ^ 3 - μ * z ^ 3 / 3
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := ball_pos_of_cont_m5 (g := h) (by fun_prop)
    (by dsimp [h]; norm_num : 0 < h 0)
  let r₀ := min (1 / 2) r₁; let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * h z
  refine not_isLyapunovStableIn_edge_z_add (f := model5Reg w μ) (g := g) (x₀ := 1) (z₀ := 0)
    (r₀ := r₀) (lt_min (by norm_num) hr₁)
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model5Reg_apply, g, h]) (fun z hz hpos ↦ by
      have hz_le : z ≤ r₀ := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hz
      have h1z : 0 < 1 - z := by linarith [hz_le.trans (min_le_left _ _)]
      have hh : 0 < h z := hr₁_pos z (closedBall_subset_closedBall (min_le_right _ _) hz)
      dsimp [g]; positivity)
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), min_half_ball0_m5 hδ, mem_unitSquare_iff.mpr
      ⟨by norm_num, le_rfl, (min_half_pos_m5 hδ).le, (min_le_right _ _).trans (by norm_num)⟩,
      min_half_pos_m5 hδ⟩

theorem model5_E₁_not_isLyapunovStable {w μ : ℝ} (hw : w ≠ 0) :
    ¬ ODE.IsLyapunovStable (model5Reg w μ) model5E₁ := by
  rcases hw.lt_or_gt with hlt | hgt
  · exact not_isLyapunovStable_of_diag_pos (model5Reg_model5E₁ w μ)
      (contDiff_model5Reg w μ).contDiffAt (model5_jacobian_E₁ w μ).1 (Or.inl rfl)
      (by dsimp; linarith) (by dsimp; norm_num)
  · exact not_isLyapunovStable_of_diag_opp (model5Reg_model5E₁ w μ)
      (contDiff_model5Reg w μ).contDiffAt (model5_jacobian_E₁ w μ).1 (Or.inl rfl)
      (by dsimp; nlinarith)

theorem model5_E₂_not_isLyapunovStableIn (w : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ¬ ODE.IsLyapunovStableIn (model5Reg w μ) unitSquare model5E₂ := by
  let g : ℝ → ℝ := fun x ↦ x * (1 - x) * μ
  refine not_isLyapunovStableIn_edge_x_add (f := model5Reg w μ) (g := g) (x₀ := 0) (z₀ := 1)
    (r₀ := 1 / 2) (by norm_num) (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun x ↦ by ext <;> simp [model5Reg_apply, g]) (fun x hx hpos ↦ by
      have hx_le : x ≤ 1 / 2 := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hx
      have h1x : 0 < 1 - x := (by linarith); dsimp [g]; positivity)
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), min_half_ball0_m5 hδ, mem_unitSquare_iff.mpr
      ⟨(min_half_pos_m5 hδ).le, (min_le_right _ _).trans (by norm_num), by norm_num, le_rfl⟩,
      min_half_pos_m5 hδ⟩

theorem model5_E₃_not_isLyapunovStableIn (w : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ¬ ODE.IsLyapunovStableIn (model5Reg w μ) unitSquare model5E₃ := by
  let z₄ := model5Z₄ μ; let r₀ := (1 - z₄) / 2
  have hz4_pos := model5Z₄_pos hμ.le; have hz4_lt := model5Z₄_lt_one hμ
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * ((1 - z) ^ 3 - μ * z ^ 3 / 3)
  refine not_isLyapunovStableIn_edge_z_sub (f := model5Reg w μ) (g := g) (x₀ := 1) (z₀ := 1)
    (r₀ := r₀) (by dsimp [r₀]; linarith)
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model5Reg_apply, g]) (fun z hz hlt ↦ by
      have h1z : 0 < 1 - z := sub_pos.mpr hlt
      have habs : |z - 1| ≤ r₀ := by simpa [Real.norm_eq_abs] using mem_closedBall_iff_norm.mp hz
      have hz_gt4 : z₄ < z := by dsimp [r₀] at habs; linarith [(abs_le.mp habs).1]
      have hz_pos : 0 < z := hz4_pos.trans hz_gt4
      have hfac : 0 < μ * z ^ 3 - 3 * (1 - z) ^ 3 := by
        rw [model5Z₄_poly_factor hμ.le z]
        exact mul_pos (poly_factor_pos_m5 hμ z) (sub_pos.mpr hz_gt4)
      dsimp [g]; nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hz_pos) h1z])
    fun δ hδ ↦ ⟨1 - min (δ / 2) (1 / 2), min_half_ball1_m5 hδ, mem_unitSquare_iff.mpr
      ⟨by norm_num, le_rfl, by linarith [min_le_right (δ / 2) (1 / 2)],
        by linarith [min_half_pos_m5 hδ]⟩, by linarith [min_half_pos_m5 hδ]⟩

theorem model5_E₃_not_isLyapunovStable (w : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ¬ ODE.IsLyapunovStable (model5Reg w μ) model5E₃ :=
  not_isLyapunovStable_of_diag_opp (model5Reg_model5E₃ w μ)
    (contDiff_model5Reg w μ).contDiffAt (model5_jacobian_E₃ w μ).1 (Or.inl rfl)
    (by dsimp; nlinarith)

theorem model5_E₄_isLocallyAsymptoticallyStable {w μ : ℝ} (hw : -1 < w) (hμ : 0 < μ) :
    ODE.IsLocallyAsymptoticallyStable (model5Reg w μ) (model5E₄ μ) := by
  have hs : 0 ≤ (μ / 3) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hd : 0 < (1 + (μ / 3) ^ (1 / 3 : ℝ)) ^ 3 := by positivity
  exact isLocallyAsymptoticallyStable_of_diag_neg (model5Reg_model5E₄ w hμ.le)
    (model5_jacobian_E₄ hμ.le).1 (Or.inr rfl)
    (neg_neg_of_pos (div_pos (mul_pos hμ (by linarith)) hd))
    (neg_neg_of_pos (div_pos (by linarith) (by positivity)))

theorem model5_E₄_not_isLyapunovStableIn {w μ : ℝ} (hw : w < -1) (hμ : 0 < μ) :
    ¬ ODE.IsLyapunovStableIn (model5Reg w μ) unitSquare (model5E₄ μ) := by
  let z₄ := model5Z₄ μ; have hz_pos := model5Z₄_pos hμ.le; have hz_lt := model5Z₄_lt_one hμ
  let g : ℝ → ℝ := fun z ↦ -(3 * w * (1 - z) ^ 3 + μ * z ^ 3)
  have hg_pos : 0 < g z₄ := by
    have hrel := model5Z₄_cube_rel hμ.le
    have hpos : 0 < -3 * (1 + w) * (1 - z₄) ^ 3 :=
      mul_pos (by linarith) (pow_pos (sub_pos.mpr hz_lt) 3)
    dsimp [g]; linarith
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := ball_pos_of_cont_m5 (g := g) (by fun_prop) hg_pos
  refine not_isLyapunovStableIn_chetaev_x_sub (r₀ := min (1 / 2) r₁) isOpen_univ
    (lt_min (by norm_num) hr₁) (subset_univ _) (locallyLipschitzOn_model5Reg w μ)
    (fun p hp hlt ↦ ?_) fun δ hδ ↦ ⟨(1 - min (δ / 2) (1 / 2), z₄),
      ⟨ball_prod_m5 (min_half_ball1_m5 hδ) (mem_ball_self hδ), mem_unitSquare_iff.mpr
        ⟨by linarith [min_le_right (δ / 2) (1 / 2)], by linarith [min_half_pos_m5 hδ],
          hz_pos.le, hz_lt.le⟩⟩, by simp only [model5E₄_apply]; linarith [min_half_pos_m5 hδ]⟩
  have hpx : |p.1 - 1| ≤ 1 / 2 :=
    ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_left _ _)
  have hpz : p.2 ∈ closedBall z₄ r₁ := mem_closedBall_iff_norm.mpr <|
    ((le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_right _ _)
  have hx_pos : 0 < p.1 := by linarith [(abs_le.mp hpx).1]
  have h1x : 0 < 1 - p.1 := sub_pos.mpr (by simpa [model5E₄_apply] using hlt)
  rw [model5Reg_apply]
  exact mul_neg_of_pos_of_neg (mul_pos hx_pos h1x)
    (by have := hr₁_pos p.2 hpz; dsimp [g] at this; linarith)

theorem model5_E₄_not_isLyapunovStable {w μ : ℝ} (hw : w < -1) (hμ : 0 < μ) :
    ¬ ODE.IsLyapunovStable (model5Reg w μ) (model5E₄ μ) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (model5E₄_mem_unitSquare hμ)
    (model5_E₄_not_isLyapunovStableIn hw hμ)

theorem model5_E₅_isLyapunovStable {μ z_c : ℝ} (hμ : 0 < μ) (hz : z_c < model5Z₄ μ) :
    ODE.IsLyapunovStable (model5Reg (-1) μ) (model5E₅ z_c) := by
  let gx : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * (3 * (1 - p.2) ^ 3 - μ * p.2 ^ 3)
  have hgx_pos : 0 < gx (0, z_c) := by
    have hfac : μ * z_c ^ 3 - 3 * (1 - z_c) ^ 3 < 0 := by
      rw [model5Z₄_poly_factor hμ.le z_c]
      exact mul_neg_of_pos_of_neg (poly_factor_pos_m5 hμ z_c) (sub_neg.mpr hz)
    dsimp [gx]; linarith
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp ((by fun_prop : Continuous gx).continuousAt
    (x := (0, z_c)) (Ioi_mem_nhds (half_lt_self hgx_pos)))
  let r₀ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  let h : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2) * p.2 * (1 - p.2) * (μ * p.2 ^ 3 - 3 * (1 - p.2) ^ 3)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (model5E₅ z_c) r₀).exists_bound_of_continuousOn
    (by fun_prop : Continuous h).continuousOn
  refine isLyapunovStable_center_x (model5Reg_model5E₅ μ z_c) hr₀ (c₁ := gx (0, z_c) / 2)
    (half_pos hgx_pos) (norm_nonneg _ |>.trans (hC (model5E₅ z_c) (mem_closedBall_self hr₀.le)))
    fun p hp ↦ ⟨⟨gx p, by simp [model5Reg_apply, model5E₅_apply, gx]; ring,
      (hmem ((mem_closedBall.mp hp).trans_lt (half_lt_self hr₁))).le⟩, by
      rw [show (model5Reg (-1) μ p).2 = h p * (p.1 - (model5E₅ z_c).1) by
        simp [model5Reg_apply, model5E₅_apply, h]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC p hp) (abs_nonneg _)⟩

theorem model5_E₅_not_isLyapunovStableIn {μ z_c : ℝ} (hμ : 0 < μ)
    (hz_gt : model5Z₄ μ < z_c) (hz_le : z_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model5Reg (-1) μ) unitSquare (model5E₅ z_c) := by
  let g : ℝ → ℝ := fun z ↦ μ * z ^ 3 - 3 * (1 - z) ^ 3
  have hg_pos : 0 < g z_c := by
    dsimp [g]; rw [model5Z₄_poly_factor hμ.le z_c]
    exact mul_pos (poly_factor_pos_m5 hμ z_c) (sub_pos.mpr hz_gt)
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := ball_pos_of_cont_m5 (g := g) (by fun_prop) hg_pos
  refine not_isLyapunovStableIn_chetaev_x_add (r₀ := min (1 / 2) r₁) isOpen_univ
    (lt_min (by norm_num) hr₁) (subset_univ _) (locallyLipschitzOn_model5Reg (-1) μ)
    (fun p hp hlt ↦ ?_) fun δ hδ ↦ ⟨(min (δ / 2) (1 / 2), z_c),
      ⟨ball_prod_m5 (min_half_ball0_m5 hδ) (mem_ball_self hδ), mem_unitSquare_iff.mpr
        ⟨(min_half_pos_m5 hδ).le, (min_le_right _ _).trans (by norm_num),
          ((model5Z₄_pos hμ.le).trans hz_gt).le, hz_le⟩⟩,
      by simp only [model5E₅_apply]; exact min_half_pos_m5 hδ⟩
  have hpx : |p.1| ≤ 1 / 2 := by
    simpa [model5E₅_apply] using
      ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_left _ _)
  have hpz : p.2 ∈ closedBall z_c r₁ := mem_closedBall_iff_norm.mpr <| by
    simpa [model5E₅_apply] using
      ((le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_right _ _)
  have hx_pos : 0 < p.1 := by simpa [model5E₅_apply] using hlt
  have h1x : 0 < 1 - p.1 := by linarith [(abs_le.mp hpx).2]
  rw [show (model5Reg (-1) μ p).1 = p.1 * (1 - p.1) * g p.2 by
    simp only [model5Reg_apply]; dsimp [g]; ring]
  exact mul_pos (mul_pos hx_pos h1x) (hr₁_pos p.2 hpz)

theorem model5_E₆_isLyapunovStable {μ x_c : ℝ} (hμ : 0 < μ) (hx : 0 < x_c) :
    ODE.IsLyapunovStable (model5Reg (-1) μ) (model5E₆ μ x_c) := by
  let z₄ := model5Z₄ μ; let s : ℝ := (μ / 3) ^ (1 / 3 : ℝ)
  let q : ℝ → ℝ := fun z ↦ 3 * (1 + s) * ((s * z) ^ 2 + s * z * (1 - z) + (1 - z) ^ 2)
  let gz : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * p.1 * p.2 * (1 - p.2) * q p.2
  have hgz_pos : 0 < gz (x_c, z₄) := by
    have hz_pos := model5Z₄_pos hμ.le; have hz_lt := model5Z₄_lt_one hμ
    have hq : 0 < q z₄ := poly_factor_pos_m5 hμ z₄; dsimp [gz, z₄]; positivity
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp ((by fun_prop : Continuous gz).continuousAt
    (x := (x_c, z₄)) (Ioi_mem_nhds (half_lt_self hgz_pos)))
  let r₀ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  let h : ℝ × ℝ → ℝ := fun p ↦ p.1 * (1 - p.1) * q p.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (model5E₆ μ x_c) r₀).exists_bound_of_continuousOn
    (by fun_prop : Continuous h).continuousOn
  refine isLyapunovStable_center_z (model5Reg_model5E₆ hμ.le x_c) hr₀ (c₁ := gz (x_c, z₄) / 2)
    (half_pos hgz_pos) (norm_nonneg _ |>.trans (hC (model5E₆ μ x_c) (mem_closedBall_self hr₀.le)))
    fun p hp ↦ ⟨⟨gz p, ?_, (hmem ((mem_closedBall.mp hp).trans_lt (half_lt_self hr₁))).le⟩, ?_⟩
  · have hpf := model5Z₄_poly_factor hμ.le p.2
    simp only [model5Reg_apply, model5E₆_apply]; dsimp [gz, q, s, z₄]
    rw [show (3 / 2 : ℝ) * p.2 * (1 - p.2) *
        ((1 + -1 * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3) =
        -(1 / 2) * p.1 * p.2 * (1 - p.2) * (μ * p.2 ^ 3 - 3 * (1 - p.2) ^ 3) by ring, hpf]; ring
  · have hfx : (model5Reg (-1) μ p).1 = h p * (p.2 - (model5E₆ μ x_c).2) := by
      have hpf := model5Z₄_poly_factor hμ.le p.2
      simp only [model5Reg_apply, model5E₆_apply]; dsimp [h, q, s, z₄]
      rw [show p.1 * (1 - p.1) * (3 * (-1 : ℝ) * (1 - p.2) ^ 3 + μ * p.2 ^ 3) =
          p.1 * (1 - p.1) * (μ * p.2 ^ 3 - 3 * (1 - p.2) ^ 3) by ring, hpf]; ring
    rw [hfx, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC p hp) (abs_nonneg _)

theorem model5_E₇_not_isLyapunovStableIn (μ : ℝ) {x_c : ℝ} (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model5Reg 0 μ) unitSquare (model5E₇ x_c) := by
  let h : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp ((by fun_prop : Continuous h).continuousAt
    (x := (x_c, 0)) (Ioi_mem_nhds (by dsimp [h]; norm_num : 0 < h (x_c, 0))))
  refine not_isLyapunovStableIn_chetaev_z_add (r₀ := min (1 / 2) (r₁ / 2)) isOpen_univ
    (lt_min (by norm_num) (half_pos hr₁)) (subset_univ _) (locallyLipschitzOn_model5Reg 0 μ)
    (fun p hp hlt ↦ ?_) fun δ hδ ↦ ⟨(x_c, min (δ / 2) (1 / 2)),
      ⟨ball_prod_m5 (mem_ball_self hδ) (min_half_ball0_m5 hδ), mem_unitSquare_iff.mpr
        ⟨hx0, hx1, (min_half_pos_m5 hδ).le, (min_le_right _ _).trans (by norm_num)⟩⟩,
      by simp only [model5E₇_apply]; exact min_half_pos_m5 hδ⟩
  have hp' : ‖p - (x_c, (0 : ℝ))‖ ≤ min (1 / 2) (r₁ / 2) := by
    simpa [model5E₇_apply] using mem_closedBall_iff_norm.mp hp
  have hh : 0 < h p :=
    hmem <| mem_ball_iff_norm.mpr (hp'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁)))
  have hz_pos : 0 < p.2 := by simpa [model5E₇_apply] using hlt
  have hpz : |p.2| ≤ 1 / 2 := by
    simpa using ((le_max_right _ _).trans hp').trans (min_le_left _ _)
  have h1z : 0 < 1 - p.2 := by linarith [(abs_le.mp hpz).2]
  rw [show (model5Reg 0 μ p).2 = (3 / 2) * p.2 * (1 - p.2) * h p by
    simp only [model5Reg_apply]; dsimp [h]; ring]
  positivity

end Papers.arxiv_2502_03256
