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

/-!
# Model 4: Inverse-Hubble Particle Creation Rate `Γ = Γ₀ H⁻¹`

Formalization of Section 3.4 and Table 4 of Halder,
de Haro, Pan, Saha, and Chakraborty (*Matter Creation Cosmologies and Accelerated Expansion*,
`arXiv:2502.03256v2`).

## Main declarations

* `model4RHS`, `model4Reg`, `model4Decel`, `model4_autonomous_reduction`: Model 4 ODE & reduction.
* `model4D₀`–`model4D₇` (`model4D₀_def`, `model4D₁_def`, `model4D₂_def`, `model4D₃_def`,
  `model4D₄_def`, `model4D₅_def`, `model4D₆_def`, `model4D₇_def`), `model4Z₄` (`model4Z₄_def`,
  `model4Z₄_apply`, `model4Z₄_pos`), `model4_table4_decel_values`, `model4_table4_densities`:
  Table 4 equilibria and cosmological parameters.
* `model4_jacobian_D₀`–`model4_jacobian_D₇` and stability/instability theorems for `D₀`–`D₇`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Section 3.4, Eqs. (`\ref{DS-4}`)–(`\ref{RG-DS-4}`).
  - Table 4, critical points `D₀`–`D₇`.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. System Definitions, Deceleration Parameter, and Autonomous Reduction -/

/-- Autonomous vector field (`\ref{DS-4}`) for Model 4 (`Γ = Γ₀ H⁻¹`, `γ = Γ₀ / H₀²`). -/
noncomputable def model4RHS (w γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w + γ * p.2 ^ 2 / (1 - p.2) ^ 2),
    (3 / 2) * p.2 * (1 - p.2) *
      (1 + w * (1 - p.1) - γ * p.1 * p.2 ^ 2 / (3 * (1 - p.2) ^ 2)))

theorem model4RHS_def (w γ : ℝ) : model4RHS w γ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w + γ * p.2 ^ 2 / (1 - p.2) ^ 2),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - γ * p.1 * p.2 ^ 2 / (3 * (1 - p.2) ^ 2))) := by rfl

@[simp] theorem model4RHS_apply (w γ : ℝ) (p : ℝ × ℝ) : model4RHS w γ p =
    (p.1 * (1 - p.1) * (3 * w + γ * p.2 ^ 2 / (1 - p.2) ^ 2),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - γ * p.1 * p.2 ^ 2 / (3 * (1 - p.2) ^ 2))) := by rfl

/-- Regularized vector field (`\ref{RG-DS-4}`) in rescaled time `dN = (1 - z)² dτ`. -/
noncomputable def model4Reg (w γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 2 + γ * p.2 ^ 2),
    (3 / 2) * p.2 * (1 - p.2) *
      ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3))

theorem model4Reg_def (w γ : ℝ) : model4Reg w γ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 2 + γ * p.2 ^ 2),
      (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3)) := by rfl

@[simp] theorem model4Reg_apply (w γ : ℝ) (p : ℝ × ℝ) : model4Reg w γ p =
    (p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 2 + γ * p.2 ^ 2),
      (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3)) := by rfl

/-- Deceleration parameter `q = (1 + 3 w (1 - x) - γ x z² / (1 - z)²) / 2` for Model 4. -/
noncomputable def model4Decel (w γ x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - γ * x * z ^ 2 / (1 - z) ^ 2) / 2

theorem model4Decel_def (w γ : ℝ) : model4Decel w γ = fun x z : ℝ ↦
    (1 + 3 * w * (1 - x) - γ * x * z ^ 2 / (1 - z) ^ 2) / 2 := by rfl

@[simp] theorem model4Decel_apply (w γ x z : ℝ) :
    model4Decel w γ x z = (1 + 3 * w * (1 - x) - γ * x * z ^ 2 / (1 - z) ^ 2) / 2 := by rfl

theorem model4RHS_eq_inv_sq_mul_model4Reg {w γ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    model4RHS w γ p = ((1 - p.2) ^ 2)⁻¹ • model4Reg w γ p := by
  have hz1 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp only [model4RHS_apply, model4Reg_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hz1]

theorem model4Decel_present_neg_iff (w γ x : ℝ) :
    model4Decel w γ x (1 / 2) < 0 ↔ (1 - γ) * x + (1 + 3 * w) * (1 - x) < 0 := by
  have h : model4Decel w γ x (1 / 2) = ((1 - γ) * x + (1 + 3 * w) * (1 - x)) / 2 := by
    rw [model4Decel_apply]; ring
  rw [h]; constructor <;> intro hh <;> linarith

theorem model4_autonomous_reduction
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm :
      ρdmd + 3 * (ad t / a t) * (1 - (Γ₀ / (ad t / a t)) / (3 * (ad t / a t))) *
        ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ₀ / (ad t / a t)) (ad t / a t) (ρ_dm t) +
        w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let γ : ℝ := Γ₀ / H₀ ^ 2
    HasDerivAt x (H t * (model4RHS w γ (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model4RHS w γ (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model4Decel w γ (x t) (z t) ∧
    effectiveDMEoS (Γ₀ / H t) (H t) = -(γ * z t ^ 2 / (3 * (1 - z t) ^ 2)) := by
  intro H Hdot x z γ
  obtain ⟨hx', hz'⟩ := autonomous_ode_reduction (Γ := fun u ↦ Γ₀ / (ad u / a u))
    ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
  obtain ⟨hz_ne_one, hHz⟩ := hubble_eq_of_dimlessZ hH hsum hH₀
  dsimp only [H, Hdot, x, z, γ] at hx' hz' hz_ne_one hHz ⊢
  set xt := dimlessX κ (ρ_dm t) (ad t / a t); set zt := dimlessZ H₀ (ad t / a t)
  have hz1 : 1 - zt ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  have hz0 : zt ≠ 0 := by dsimp [zt]; rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have hΓH : Γ₀ / (ad t / a t) / (ad t / a t) = (Γ₀ / H₀ ^ 2) * zt ^ 2 / (1 - zt) ^ 2 := by
    rw [hHz]; field_simp [hH₀, hz1, hz0]
  have hdec := decelerationParam_two_fluid hH hH₀ hsum hfried1 hfried2
  dsimp only at hdec
  refine ⟨hx'.congr_deriv ?_, hz'.congr_deriv ?_, ?_, ?_⟩
  · rw [model4RHS_apply]; dsimp only; rw [hΓH]
  · rw [model4RHS_apply]; dsimp only
    rw [show Γ₀ / (ad t / a t) * xt / (3 * (ad t / a t)) =
      (Γ₀ / (ad t / a t) / (ad t / a t)) * xt / 3 by ring, hΓH]; field_simp [hz1]
  · rw [hdec, model4Decel_apply, show Γ₀ / (ad t / a t) * xt * zt / ((1 - zt) * H₀) =
      (Γ₀ / H₀ ^ 2) * xt * zt ^ 2 / (1 - zt) ^ 2 from by
      calc Γ₀ / (ad t / a t) * xt * zt / ((1 - zt) * H₀)
          = Γ₀ / (H₀ * (1 - zt) / zt) * xt * zt / ((1 - zt) * H₀) := by rw [← hHz]
        _ = (Γ₀ / H₀ ^ 2) * xt * zt ^ 2 / (1 - zt) ^ 2 := by field_simp [hH₀, hz1, hz0]]
  · rw [effectiveDMEoS_def, show Γ₀ / (ad t / a t) / (3 * (ad t / a t)) =
      (Γ₀ / (ad t / a t) / (ad t / a t)) / 3 by ring, hΓH]; field_simp [hz1]

/-! ### 2. Smoothness, Positive Invariance, and Global Forward Solutions -/

theorem contDiff_model4Reg (w γ : ℝ) : ContDiff ℝ 1 (model4Reg w γ) := by
  rw [model4Reg_def]; fun_prop

theorem locallyLipschitzOn_model4Reg (w γ : ℝ) : LocallyLipschitzOn univ (model4Reg w γ) :=
  locallyLipschitzOn_univ_of_contDiff (contDiff_model4Reg w γ)

private lemma model4Reg_fst_factored (w γ : ℝ) (p : ℝ × ℝ) :
    (model4Reg w γ p).1 = p.1 * (1 - p.1) * (3 * w * (1 - p.2) ^ 2 + γ * p.2 ^ 2) := by rfl

private lemma model4Reg_snd_factored (w γ : ℝ) (p : ℝ × ℝ) :
    (model4Reg w γ p).2 = p.2 * (1 - p.2) *
      ((3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3)) := by
  rw [model4Reg_apply]; ring

theorem unitSquare_positivelyInvariant_model4Reg (w γ : ℝ) :
    ODE.IsPositivelyInvariant (model4Reg w γ) unitSquare :=
  unitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (model4Reg_fst_factored w γ) (model4Reg_snd_factored w γ)

theorem interiorUnitSquare_positivelyInvariant_model4Reg (w γ : ℝ) :
    ODE.IsPositivelyInvariant (model4Reg w γ) interiorUnitSquare :=
  interiorUnitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (model4Reg_fst_factored w γ) (model4Reg_snd_factored w γ)

theorem existsUnique_globalForward_model4Reg (w γ : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ δ →
        EqOn δ sol (Ici 0) :=
  existsUnique_globalForward_unitSquare (locallyLipschitzOn_model4Reg w γ)
    (by fun_prop) (by fun_prop) (model4Reg_fst_factored w γ) (model4Reg_snd_factored w γ) hp₀

/-! ### 3. Critical Points `D₀`–`D₇`, Classification, and Table 4 Parameters -/

/-- Critical point `D₀ = (0, 0)` of Model 4. -/
def model4D₀ : ℝ × ℝ := (0, 0)
theorem model4D₀_def : model4D₀ = (0, 0) := by rfl
/-- Critical point `D₁ = (1, 0)` of Model 4. -/
def model4D₁ : ℝ × ℝ := (1, 0)
theorem model4D₁_def : model4D₁ = (1, 0) := by rfl
/-- Critical point `D₂ = (0, 1)` of Model 4. -/
def model4D₂ : ℝ × ℝ := (0, 1)
theorem model4D₂_def : model4D₂ = (0, 1) := by rfl
/-- Critical point `D₃ = (1, 1)` of Model 4. -/
def model4D₃ : ℝ × ℝ := (1, 1)
theorem model4D₃_def : model4D₃ = (1, 1) := by rfl

/-- Threshold coordinate `z₄ = 1 / (1 + √(γ / 3))` for Model 4 (`γ > 0`). -/
noncomputable def model4Z₄ (γ : ℝ) : ℝ := 1 / (1 + Real.sqrt (γ / 3))
theorem model4Z₄_def : model4Z₄ = fun γ : ℝ ↦ 1 / (1 + Real.sqrt (γ / 3)) := by rfl
theorem model4Z₄_apply (γ : ℝ) : model4Z₄ γ = 1 / (1 + Real.sqrt (γ / 3)) := by rfl

/-- Critical point `D₄ = (1, z₄)` of Model 4. -/
noncomputable def model4D₄ (γ : ℝ) : ℝ × ℝ := (1, model4Z₄ γ)
theorem model4D₄_def : model4D₄ = fun γ : ℝ ↦ (1, model4Z₄ γ) := by rfl
@[simp] theorem model4D₄_apply (γ : ℝ) : model4D₄ γ = (1, model4Z₄ γ) := by rfl
/-- Critical point line `D₅ = (0, z)` of Model 4 (`w = -1`). -/
def model4D₅ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model4D₅_def : model4D₅ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model4D₅_apply (z : ℝ) : model4D₅ z = (0, z) := by rfl
/-- Critical point line `D₆ = (x, z₄)` of Model 4 (`w = -1`). -/
noncomputable def model4D₆ (γ x : ℝ) : ℝ × ℝ := (x, model4Z₄ γ)
theorem model4D₆_def : model4D₆ = fun γ x : ℝ ↦ (x, model4Z₄ γ) := by rfl
@[simp] theorem model4D₆_apply (γ x : ℝ) : model4D₆ γ x = (x, model4Z₄ γ) := by rfl
/-- Critical point line `D₇ = (x, 0)` of Model 4 (`w = 0`). -/
def model4D₇ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model4D₇_def : model4D₇ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model4D₇_apply (x : ℝ) : model4D₇ x = (x, 0) := by rfl

theorem model4Z₄_pos (γ : ℝ) : 0 < model4Z₄ γ := by
  rw [model4Z₄_apply]; exact div_pos one_pos (by linarith [Real.sqrt_nonneg (γ / 3)])

theorem model4Z₄_lt_one {γ : ℝ} (hγ : 0 < γ) : model4Z₄ γ < 1 := by
  rw [model4Z₄_apply]
  have hs := Real.sqrt_pos.mpr (by positivity : 0 < γ / 3)
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem model4Z₄_mem_Ioo {γ : ℝ} (hγ : 0 < γ) : model4Z₄ γ ∈ Ioo 0 1 :=
  ⟨model4Z₄_pos γ, model4Z₄_lt_one hγ⟩

theorem model4D₄_mem_unitSquare {γ : ℝ} (hγ : 0 < γ) : model4D₄ γ ∈ unitSquare := by
  rw [model4D₄_apply, mem_unitSquare_iff]
  exact ⟨by norm_num, le_rfl, (model4Z₄_pos γ).le, (model4Z₄_lt_one hγ).le⟩

theorem model4Z₄_sq_rel {γ : ℝ} (hγ : 0 < γ) :
    γ * model4Z₄ γ ^ 2 = 3 * (1 - model4Z₄ γ) ^ 2 := by
  have hz4 : model4Z₄ γ = 1 / (1 + Real.sqrt (γ / 3)) := model4Z₄_apply γ
  set s := Real.sqrt (γ / 3)
  have hγ_eq : γ = 3 * s ^ 2 := by linarith [Real.sq_sqrt (by positivity : 0 ≤ γ / 3)]
  have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (γ / 3)]
  rw [hz4]; change γ * (1 / (1 + s)) ^ 2 = 3 * (1 - 1 / (1 + s)) ^ 2
  rw [hγ_eq]; field_simp [h1s]; ring

theorem model4Z₄_poly_factor {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    γ * z ^ 2 - 3 * (1 - z) ^ 2 =
      (Real.sqrt γ + Real.sqrt 3) * (Real.sqrt γ * z + Real.sqrt 3 * (1 - z)) *
        (z - model4Z₄ γ) := by
  have hz4 : model4Z₄ γ = 1 / (1 + Real.sqrt (γ / 3)) := model4Z₄_apply γ
  set s := Real.sqrt (γ / 3); have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hγ_eq : γ = 3 * s ^ 2 := by linarith [Real.sq_sqrt (by positivity : 0 ≤ γ / 3)]
  have hsγ : Real.sqrt γ = Real.sqrt 3 * s := by
    rw [hγ_eq, mul_comm 3 (s ^ 2), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_nn, mul_comm]
  have h1s : 1 + s ≠ 0 := by linarith
  rw [hz4, hsγ]; change γ * z ^ 2 - 3 * (1 - z) ^ 2 =
    (Real.sqrt 3 * s + Real.sqrt 3) * (Real.sqrt 3 * s * z + Real.sqrt 3 * (1 - z)) *
      (z - 1 / (1 + s))
  rw [show γ = 3 * s ^ 2 from hγ_eq]; field_simp [h1s]; ring_nf
  rw [show Real.sqrt 3 ^ 2 = 3 from Real.sq_sqrt (by norm_num)]; ring

theorem model4Reg_model4D₀ (w γ : ℝ) : model4Reg w γ model4D₀ = 0 := by
  simp [model4D₀_def, model4Reg_apply]
theorem model4Reg_model4D₁ (w γ : ℝ) : model4Reg w γ model4D₁ = 0 := by
  simp [model4D₁_def, model4Reg_apply]
theorem model4Reg_model4D₂ (w γ : ℝ) : model4Reg w γ model4D₂ = 0 := by
  simp [model4D₂_def, model4Reg_apply]
theorem model4Reg_model4D₃ (w γ : ℝ) : model4Reg w γ model4D₃ = 0 := by
  simp [model4D₃_def, model4Reg_apply]

theorem model4Reg_model4D₄ (w : ℝ) {γ : ℝ} (hγ : 0 < γ) : model4Reg w γ (model4D₄ γ) = 0 := by
  have hrel := model4Z₄_sq_rel hγ
  ext <;> simp only [model4D₄_apply, model4Reg_apply, Prod.fst_zero, Prod.snd_zero]
  · ring
  · rw [show (1 + w * (1 - 1)) * (1 - model4Z₄ γ) ^ 2 - γ * 1 * model4Z₄ γ ^ 2 / 3 =
      ((1 - model4Z₄ γ) ^ 2 * 3 - γ * model4Z₄ γ ^ 2) / 3 by ring,
      show (1 - model4Z₄ γ) ^ 2 * 3 - γ * model4Z₄ γ ^ 2 = 0 by linarith]; ring

theorem model4Reg_model4D₅ (γ z : ℝ) : model4Reg (-1) γ (model4D₅ z) = 0 := by
  ext <;> simp [model4D₅_apply, model4Reg_apply]

theorem model4Reg_model4D₆ {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    model4Reg (-1) γ (model4D₆ γ x) = 0 := by
  have hrel := model4Z₄_sq_rel hγ
  ext <;> simp only [model4D₆_apply, model4Reg_apply, Prod.fst_zero, Prod.snd_zero]
  · rw [show 3 * (-1) * (1 - model4Z₄ γ) ^ 2 + γ * model4Z₄ γ ^ 2 =
      γ * model4Z₄ γ ^ 2 - 3 * (1 - model4Z₄ γ) ^ 2 by ring, hrel, sub_self, mul_zero]
  · rw [show (1 + -1 * (1 - x)) * (1 - model4Z₄ γ) ^ 2 - γ * x * model4Z₄ γ ^ 2 / 3 =
      x * (3 * (1 - model4Z₄ γ) ^ 2 - γ * model4Z₄ γ ^ 2) / 3 by ring,
      show 3 * (1 - model4Z₄ γ) ^ 2 - γ * model4Z₄ γ ^ 2 = 0 by linarith]; ring

theorem model4Reg_model4D₇ (γ x : ℝ) : model4Reg 0 γ (model4D₇ x) = 0 := by
  ext <;> simp [model4D₇_apply, model4Reg_apply]

private lemma poly_factor_pos_of_mem {γ z : ℝ} (hγ : 0 < γ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < (Real.sqrt γ + Real.sqrt 3) * (Real.sqrt γ * z + Real.sqrt 3 * (1 - z)) := by
  have h1 : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hm : 0 < min (Real.sqrt γ) (Real.sqrt 3) :=
    lt_min (Real.sqrt_pos.mpr hγ) (Real.sqrt_pos.mpr (by norm_num))
  have hm_le1 := min_le_left (Real.sqrt γ) (Real.sqrt 3)
  have hm_le2 := min_le_right (Real.sqrt γ) (Real.sqrt 3)
  exact mul_pos (by positivity) (by nlinarith)

/-- Complete classification of equilibria of `model4Reg w γ` in `unitSquare` for `γ > 0`. -/
theorem model4Reg_eq_zero_iff_of_mem_unitSquare {w γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    model4Reg w γ p = 0 ↔
      p = model4D₀ ∨ p = model4D₁ ∨ p = model4D₂ ∨ p = model4D₃ ∨ p = model4D₄ γ ∨
        (w = -1 ∧ (p = model4D₅ p.2 ∨ p = model4D₆ γ p.1)) ∨ (w = 0 ∧ p = model4D₇ p.1) := by
  constructor
  · rcases p with ⟨x, z⟩; rw [mem_unitSquare_iff] at hp; intro heq
    have h1 : x * (1 - x) * (3 * w * (1 - z) ^ 2 + γ * z ^ 2) = 0 := by
      simpa [model4Reg_apply] using congrArg Prod.fst heq
    have h2 : (3 / 2) * z * (1 - z) *
        ((1 + w * (1 - x)) * (1 - z) ^ 2 - γ * x * z ^ 2 / 3) = 0 := by
      simpa [model4Reg_apply] using congrArg Prod.snd heq
    have hlin_z : 0 < z → z < 1 → γ * z ^ 2 - 3 * (1 - z) ^ 2 = 0 → z = model4Z₄ γ :=
      fun hz0 hz1 hq ↦ by
        rw [model4Z₄_poly_factor hγ z] at hq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left
          (poly_factor_pos_of_mem hγ hz0.le hz1.le).ne')
    have h2_simp : 0 < z → z < 1 → (1 + w * (1 - x)) * (1 - z) ^ 2 - γ * x * z ^ 2 / 3 = 0 :=
      fun hz0 hz1 ↦ (mul_eq_zero.mp h2).resolve_left (by nlinarith)
    rcases mul_eq_zero.mp h1 with hxx | hlin
    · rcases mul_eq_zero.mp hxx with rfl | hx1
      · rcases hp.2.2.1.eq_or_lt with rfl | hz0; · exact Or.inl rfl
        rcases hp.2.2.2.eq_or_lt with rfl | hz1; · exact Or.inr (Or.inr (Or.inl rfl))
        have h2' := h2_simp hz0 hz1
        simp only [sub_zero, mul_one, mul_zero, zero_mul, zero_div] at h2'
        have hw : w = -1 := by
          linarith [(mul_eq_zero.mp h2').resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hz1.ne'))]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, Or.inl rfl⟩)))))
      · have hx : x = 1 := by linarith
        subst hx; rcases hp.2.2.1.eq_or_lt with rfl | hz0; · exact Or.inr (Or.inl rfl)
        rcases hp.2.2.2.eq_or_lt with rfl | hz1; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        have h2' := h2_simp hz0 hz1; simp only [sub_self, mul_zero, add_zero, one_mul] at h2'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simp [hlin_z hz0 hz1 (by linarith)])))))
    · rcases hp.2.2.1.eq_or_lt with rfl | hz0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, rfl⟩)))))
      rcases hp.2.2.2.eq_or_lt with rfl | hz1; · simp at hlin; linarith
      have h2' := h2_simp hz0 hz1
      have hw1 : (1 + w) * (1 - z) ^ 2 = 0 := by
        have hid : (1 + w) * (1 - z) ^ 2 =
            ((1 + w * (1 - x)) * (1 - z) ^ 2 - γ * x * z ^ 2 / 3) +
              x * (3 * w * (1 - z) ^ 2 + γ * z ^ 2) / 3 := by ring
        rw [hid, h2', hlin]; ring
      have hw : w = -1 := by
        linarith [(mul_eq_zero.mp hw1).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hz1.ne'))]
      have hz : z = model4Z₄ γ := by rw [hw] at hlin; exact hlin_z hz0 hz1 (by linarith)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, Or.inr (by simp [hz])⟩)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨rfl, h5 | h6⟩ | ⟨rfl, h7⟩)
    all_goals first
      | exact model4Reg_model4D₀ w γ | exact model4Reg_model4D₁ w γ
      | exact model4Reg_model4D₂ w γ | exact model4Reg_model4D₃ w γ
      | exact model4Reg_model4D₄ w hγ | (rw [h5]; exact model4Reg_model4D₅ γ p.2)
      | (rw [h6]; exact model4Reg_model4D₆ hγ p.1) | (rw [h7]; exact model4Reg_model4D₇ γ p.1)

/-- Table 4 cosmological parameters (`Ω_f = 1 - x`, `Ω_dm^eff = x`, `q = model4Decel`) at
`D₀..D₇`, plus `D₂` denominator collapse (`1 - z = 0`). -/
theorem model4_table4_decel_values {w γ x_c z_c : ℝ} (hγ : 0 < γ) (hz_c : z_c ≠ 1) :
    model4Decel w γ model4D₀.1 model4D₀.2 = (1 + 3 * w) / 2 ∧
    (model4Decel w γ model4D₀.1 model4D₀.2 < 0 ↔ w < -(1 / 3)) ∧
    model4Decel w γ model4D₁.1 model4D₁.2 = 1 / 2 ∧ 1 - model4D₂.2 = 0 ∧
    model4Decel w γ (model4D₄ γ).1 (model4D₄ γ).2 = -1 ∧
    model4Decel (-1) γ (model4D₅ z_c).1 (model4D₅ z_c).2 = -1 ∧
    model4Decel (-1) γ (model4D₆ γ x_c).1 (model4D₆ γ x_c).2 = -1 ∧
    model4Decel 0 γ (model4D₇ x_c).1 (model4D₇ x_c).2 = 1 / 2 := by
  have hz1 : 1 - z_c ≠ 0 := sub_ne_zero.mpr hz_c.symm
  have h1z4 : 1 - model4Z₄ γ ≠ 0 := sub_ne_zero.mpr (model4Z₄_lt_one hγ).ne'
  have hrel := model4Z₄_sq_rel hγ
  refine ⟨by simp [model4D₀_def], ?_, by simp [model4D₁_def], by simp [model4D₂_def], ?_, ?_, ?_,
    by simp [model4D₇_apply]⟩
  · simp only [model4D₀_def, model4Decel_apply]; constructor <;> intro h <;> linarith
  · simp only [model4D₄_apply, model4Decel_apply]; rw [mul_one, hrel]; field_simp [h1z4]; ring
  · simp only [model4D₅_apply, model4Decel_apply]; field_simp [hz1]; ring
  · simp only [model4D₆_apply, model4Decel_apply]
    rw [show γ * x_c * model4Z₄ γ ^ 2 = x_c * (γ * model4Z₄ γ ^ 2) by ring, hrel]
    field_simp [h1z4]; ring

theorem model4_table4_densities (γ x_c z_c : ℝ) :
    (1 - model4D₀.1 = 1 ∧ model4D₀.1 = 0) ∧ (1 - model4D₁.1 = 0 ∧ model4D₁.1 = 1) ∧
    (1 - model4D₂.1 = 1 ∧ model4D₂.1 = 0) ∧ (1 - model4D₃.1 = 0 ∧ model4D₃.1 = 1) ∧
    (1 - (model4D₄ γ).1 = 0 ∧ (model4D₄ γ).1 = 1) ∧
    (1 - (model4D₅ z_c).1 = 1 ∧ (model4D₅ z_c).1 = 0) ∧
    (1 - (model4D₆ γ x_c).1 = 1 - x_c ∧ (model4D₆ γ x_c).1 = x_c) ∧
    (1 - (model4D₇ x_c).1 = 1 - x_c ∧ (model4D₇ x_c).1 = x_c) := by
  simp [model4D₀_def, model4D₁_def, model4D₂_def, model4D₃_def]

theorem model4Decel_model4D₃_tendsto_atBot {w γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun z ↦ model4Decel w γ 1 z) (𝓝[<] 1) atBot := by
  rw [show (fun z ↦ model4Decel w γ 1 z) = fun z ↦ (1 - γ * z ^ 2 / (1 - z) ^ 2) / 2 by
    funext z; simp [model4Decel_apply], tendsto_atBot]
  intro B; let M := max (1 - 2 * B) 1; have hM : 0 < M := by linarith [le_max_right (1 - 2 * B) 1]
  let δ := min (Real.sqrt (γ / (4 * M))) (1 / 2)
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by
    linarith [lt_min (Real.sqrt_pos.mpr (by positivity : 0 < γ / (4 * M)))
      (by norm_num : (0 : ℝ) < 1 / 2)])] with z hz
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hz_sq : 1 / 4 < z ^ 2 := by
    nlinarith [hz.1, min_le_right (Real.sqrt (γ / (4 * M))) (1 / 2)]
  have h1z_sq : (1 - z) ^ 2 < γ / (4 * M) := by
    have hlt : 1 - z < Real.sqrt (γ / (4 * M)) := by
      linarith [hz.1, min_le_left (Real.sqrt (γ / (4 * M))) (1 / 2)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ γ / (4 * M))]
  have hdiv : M < γ * z ^ 2 / (1 - z) ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos h1z)]
    have hmul : M * (γ / (4 * M)) = γ / 4 := by field_simp [hM.ne']
    nlinarith [mul_lt_mul_of_pos_left h1z_sq hM]
  exact (div_le_div_of_nonneg_right (sub_le_sub_left hdiv.le 1) (by norm_num)).trans
    (by linarith [le_max_left (1 - 2 * B) 1])

/-! ### 4. Jacobians and Characteristic Polynomial Eigenvalues (Table 4) -/

theorem hasFDerivAt_model4Reg (w γ x z : ℝ) :
    let a := (1 - 2 * x) * (3 * w * (1 - z) ^ 2 + γ * z ^ 2)
    let b := x * (1 - x) * (2 * γ * z - 6 * w * (1 - z))
    let c := -(1 / 2) * z * (1 - z) * (3 * w * (1 - z) ^ 2 + γ * z ^ 2)
    let d := (3 / 2) * ((1 - 2 * z) * ((1 + w * (1 - x)) * (1 - z) ^ 2 - γ * x * z ^ 2 / 3) +
      z * (1 - z) * (-2 * (1 + w * (1 - x)) * (1 - z) - 2 * γ * x * z / 3))
    HasFDerivAt (model4Reg w γ) (ODE.prodMatrixCLM !![a, b; c, d]) (x, z) := by
  intro a b c d; let p₀ : ℝ × ℝ := (x, z)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ; let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) dx p₀ := dx.hasFDerivAt
  have hz : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) dz p₀ := dz.hasFDerivAt
  have h1z2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - p.2) ^ 2) ((-2 * (1 - z)) • dz) p₀ :=
    ((hz.const_sub 1).pow 2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dz])
  have hz2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2) ((2 * z) • dz) p₀ :=
    (hz.pow 2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dz])
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model4Reg w γ p).1) (a • dx + b • dz) p₀ :=
    ((hx.fun_mul (hx.const_sub 1)).fun_mul
      ((h1z2.const_mul (3 * w)).add (hz2.const_mul γ))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀, a, b, dx, dz]; ring)
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model4Reg w γ p).2) (c • dx + d • dz) p₀ := by
    have hbr1 := (((hx.const_sub 1).const_mul w).const_add 1).fun_mul h1z2
    have hbr2 : HasFDerivAt (fun p : ℝ × ℝ ↦ γ * p.1 * p.2 ^ 2 / 3)
        ((γ * z ^ 2 / 3) • dx + (2 * γ * x * z / 3) • dz) p₀ := by
      simpa only [div_eq_mul_inv, mul_assoc] using
        (((hx.const_mul γ).fun_mul hz2).mul_const (3 : ℝ)⁻¹).congr_fderiv
          (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dx, dz]; ring)
    exact (((hz.const_mul (3 / 2)).fun_mul (hz.const_sub 1)).fun_mul
      (hbr1.sub hbr2)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀, c, d, dx, dz]; ring)
  exact hasFDerivAt_prodMatrixCLM hf1 hf2

private lemma mat2_eq_m4 {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) :
    !![a₁₁, a₁₂; a₂₁, a₂₂] = !![b₁₁, b₁₂; b₂₁, b₂₂] := by subst h₁₁ h₁₂ h₂₁ h₂₂; rfl

theorem model4_jacobian_D₀ (w γ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * w, 0; 0, (3 / 2) * (1 + w)]
    HasFDerivAt (model4Reg w γ) (ODE.prodMatrixCLM M) model4D₀ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * w : ℝ) : ℂ) ∨ μ = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inl rfl) μ⟩
  rw [model4D₀_def]; convert hasFDerivAt_model4Reg w γ 0 0 using 2
  refine mat2_eq_m4 ?_ ?_ ?_ ?_ <;> ring

theorem model4_jacobian_D₁ (w γ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3 * w, 0; 0, 3 / 2]
    HasFDerivAt (model4Reg w γ) (ODE.prodMatrixCLM M) model4D₁ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-3 * w : ℝ) : ℂ) ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inl rfl) μ⟩
  rw [model4D₁_def]; convert hasFDerivAt_model4Reg w γ 1 0 using 2
  refine mat2_eq_m4 ?_ ?_ ?_ ?_ <;> ring

theorem model4_jacobian_D₂ (w γ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![γ, 0; 0, 0]
    HasFDerivAt (model4Reg w γ) (ODE.prodMatrixCLM M) model4D₂ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (γ : ℂ) ∨ μ = 0 := by
  intro M; refine ⟨?_, fun μ ↦ ?_⟩
  · rw [model4D₂_def]; convert hasFDerivAt_model4Reg w γ 0 1 using 2
    refine mat2_eq_m4 ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl) μ

theorem model4_jacobian_D₃ (w γ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-γ, 0; 0, γ / 2]
    HasFDerivAt (model4Reg w γ) (ODE.prodMatrixCLM M) model4D₃ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-γ : ℝ) : ℂ) ∨ μ = ((γ / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inl rfl) μ⟩
  rw [model4D₃_def]; convert hasFDerivAt_model4Reg w γ 1 1 using 2
  refine mat2_eq_m4 ?_ ?_ ?_ ?_ <;> ring

theorem model4_jacobian_D₄ {w γ : ℝ} (hγ : 0 < γ) :
    let m₁₁ := -(γ * (1 + w) / (1 + Real.sqrt (γ / 3)) ^ 2)
    let m₂₁ := -(1 / 2) * model4Z₄ γ * (1 - model4Z₄ γ) *
      (γ * (1 + w) / (1 + Real.sqrt (γ / 3)) ^ 2)
    let m₂₂ := -(γ / (1 + Real.sqrt (γ / 3)) ^ 2)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![m₁₁, 0; m₂₁, m₂₂]
    HasFDerivAt (model4Reg w γ) (ODE.prodMatrixCLM M) (model4D₄ γ) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ) := by
  intro m₁₁ m₂₁ m₂₂ M; refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inr rfl) μ⟩
  rw [model4D₄_apply]; convert hasFDerivAt_model4Reg w γ 1 (model4Z₄ γ) using 2
  dsimp only [M, m₁₁, m₂₁, m₂₂]; rw [model4Z₄_apply]; set s := Real.sqrt (γ / 3)
  have hγ_eq : γ = 3 * s ^ 2 := by linarith [Real.sq_sqrt (by positivity : 0 ≤ γ / 3)]
  have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (γ / 3)]
  rw [show γ = 3 * s ^ 2 from hγ_eq]; refine mat2_eq_m4 ?_ (by ring) ?_ ?_ <;>
    (field_simp [h1s]; ring)

theorem model4_jacobian_D₅ (γ z_c : ℝ) :
    let m₁₁ := γ * z_c ^ 2 - 3 * (1 - z_c) ^ 2
    let m₂₁ := -(1 / 2) * z_c * (1 - z_c) * (γ * z_c ^ 2 - 3 * (1 - z_c) ^ 2)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![m₁₁, 0; m₂₁, 0]
    HasFDerivAt (model4Reg (-1) γ) (ODE.prodMatrixCLM M) (model4D₅ z_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = 0 := by
  intro m₁₁ m₂₁ M; refine ⟨?_, fun μ ↦ ?_⟩
  · rw [model4D₅_apply]; convert hasFDerivAt_model4Reg (-1) γ 0 z_c using 2
    dsimp only [M, m₁₁, m₂₁]; refine mat2_eq_m4 ?_ ?_ ?_ ?_ <;> ring
  · simpa [M, m₁₁] using charpoly_roots_of_diag_zero (M := M) (Or.inr rfl) μ

theorem model4_jacobian_D₆ {γ : ℝ} (hγ : 0 < γ) (x_c : ℝ) :
    let m₁₂ := 6 * Real.sqrt (γ / 3) * x_c * (1 - x_c)
    let m₂₂ := -(γ * x_c / (1 + Real.sqrt (γ / 3)) ^ 2)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, m₁₂; 0, m₂₂]
    HasFDerivAt (model4Reg (-1) γ) (ODE.prodMatrixCLM M) (model4D₆ γ x_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (m₂₂ : ℂ) := by
  intro m₁₂ m₂₂ M; refine ⟨?_, fun μ ↦ ?_⟩
  · rw [model4D₆_apply]; convert hasFDerivAt_model4Reg (-1) γ x_c (model4Z₄ γ) using 2
    dsimp only [M, m₁₂, m₂₂]; rw [model4Z₄_apply]; set s := Real.sqrt (γ / 3)
    have hγ_eq : γ = 3 * s ^ 2 := by linarith [Real.sq_sqrt (by positivity : 0 ≤ γ / 3)]
    have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (γ / 3)]
    rw [show γ = 3 * s ^ 2 from hγ_eq]; refine mat2_eq_m4 ?_ ?_ ?_ ?_ <;>
      (field_simp [h1s]; ring)
  · simpa [M, m₂₂] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl) μ

theorem model4_jacobian_D₇ (γ x_c : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 3 / 2]
    HasFDerivAt (model4Reg 0 γ) (ODE.prodMatrixCLM M) (model4D₇ x_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inl rfl) μ⟩
  rw [model4D₇_apply]; convert hasFDerivAt_model4Reg 0 γ x_c 0 using 2
  refine mat2_eq_m4 ?_ ?_ ?_ ?_ <;> ring

/-! ### 5. Local Stability and Physical-Domain Instability (Table 4) -/

private lemma min_half_pos_m4 {δ : ℝ} (hδ : 0 < δ) : 0 < min (δ / 2) (1 / 2) :=
  lt_min (half_pos hδ) (by norm_num)

private lemma min_half_ball0 {δ : ℝ} (hδ : 0 < δ) : min (δ / 2) (1 / 2) ∈ ball (0 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (min_half_pos_m4 hδ)]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma min_half_ball1 {δ : ℝ} (hδ : 0 < δ) :
    1 - min (δ / 2) (1 / 2) ∈ ball (1 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (min_half_pos_m4 hδ)]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma ball_prod_m4 {x₀ z₀ x z δ : ℝ} (hx : x ∈ ball x₀ δ) (hz : z ∈ ball z₀ δ) :
    (x, z) ∈ ball (x₀, z₀) δ := by
  rw [mem_ball_iff_norm]; exact max_lt (mem_ball_iff_norm.mp hx) (mem_ball_iff_norm.mp hz)

private lemma ball_pos_of_cont {g : ℝ → ℝ} (hg : Continuous g) {z₀ : ℝ} (hpos : 0 < g z₀) :
    ∃ r > 0, ∀ z ∈ closedBall z₀ r, 0 < g z := by
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt (Ioi_mem_nhds hpos))
  exact ⟨r₁ / 2, half_pos hr₁, fun z hz ↦ hmem <| by
    rw [mem_ball]; exact (mem_closedBall.mp hz).trans_lt (half_lt_self hr₁)⟩

theorem model4_D₀_isLocallyAsymptoticallyStable {w γ : ℝ} (hw : w < -1) :
    ODE.IsLocallyAsymptoticallyStable (model4Reg w γ) model4D₀ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model4Reg_model4D₀ w γ)
    (model4_jacobian_D₀ w γ).1 (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith)

theorem model4_D₀_not_isLyapunovStableIn {w γ : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStableIn (model4Reg w γ) unitSquare model4D₀ := by
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) ^ 3 * (1 + w)
  refine not_isLyapunovStableIn_edge_z_add (f := model4Reg w γ) (g := g)
    (x₀ := 0) (z₀ := 0) (r₀ := 1 / 2) (by norm_num)
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model4Reg_apply, g]; ring) (fun z hz hpos ↦ by
      have hz_le : z ≤ 1 / 2 := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hz
      have h1z : 0 < 1 - z := by linarith
      have hw1 : 0 < 1 + w := by linarith
      dsimp [g]; positivity)
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), min_half_ball0 hδ,
      mem_unitSquare_iff.mpr ⟨le_rfl, by norm_num, (min_half_pos_m4 hδ).le,
        (min_le_right _ _).trans (by norm_num)⟩, min_half_pos_m4 hδ⟩

theorem model4_D₀_not_isLyapunovStable {w γ : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStable (model4Reg w γ) model4D₀ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (by simp [model4D₀_def])
    (model4_D₀_not_isLyapunovStableIn hw)

theorem model4_D₁_not_isLyapunovStableIn (w γ : ℝ) :
    ¬ ODE.IsLyapunovStableIn (model4Reg w γ) unitSquare model4D₁ := by
  let h : ℝ → ℝ := fun z ↦ (1 - z) ^ 2 - γ * z ^ 2 / 3
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := ball_pos_of_cont (g := h) (by fun_prop) (by dsimp [h]; norm_num :
    0 < h 0)
  let r₀ := min (1 / 2) r₁; let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * h z
  refine not_isLyapunovStableIn_edge_z_add (f := model4Reg w γ) (g := g) (x₀ := 1) (z₀ := 0)
    (r₀ := r₀) (lt_min (by norm_num) hr₁)
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model4Reg_apply, g, h]) (fun z hz hpos ↦ by
      have hz_le : z ≤ r₀ := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hz
      have h1z : 0 < 1 - z := by linarith [hz_le.trans (min_le_left _ _)]
      have hh : 0 < h z := hr₁_pos z (closedBall_subset_closedBall (min_le_right _ _) hz)
      dsimp [g]; positivity)
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), min_half_ball0 hδ,
      mem_unitSquare_iff.mpr ⟨by norm_num, le_rfl, (min_half_pos_m4 hδ).le,
        (min_le_right _ _).trans (by norm_num)⟩, min_half_pos_m4 hδ⟩

theorem model4_D₁_not_isLyapunovStable {w γ : ℝ} (hw : w ≠ 0) :
    ¬ ODE.IsLyapunovStable (model4Reg w γ) model4D₁ := by
  rcases hw.lt_or_gt with hlt | hgt
  · exact not_isLyapunovStable_of_diag_pos (model4Reg_model4D₁ w γ)
      (contDiff_model4Reg w γ).contDiffAt (model4_jacobian_D₁ w γ).1 (Or.inl rfl)
      (by dsimp; linarith) (by dsimp; norm_num)
  · exact not_isLyapunovStable_of_diag_opp (model4Reg_model4D₁ w γ)
      (contDiff_model4Reg w γ).contDiffAt (model4_jacobian_D₁ w γ).1 (Or.inl rfl)
      (by dsimp; nlinarith)

theorem model4_D₂_not_isLyapunovStableIn (w : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ¬ ODE.IsLyapunovStableIn (model4Reg w γ) unitSquare model4D₂ := by
  let g : ℝ → ℝ := fun x ↦ x * (1 - x) * γ
  refine not_isLyapunovStableIn_edge_x_add (f := model4Reg w γ) (g := g) (x₀ := 0) (z₀ := 1)
    (r₀ := 1 / 2) (by norm_num) (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun x ↦ by ext <;> simp [model4Reg_apply, g]) (fun x hx hpos ↦ by
      have hx_le : x ≤ 1 / 2 := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hx
      have h1x : 0 < 1 - x := by linarith
      dsimp [g]; positivity)
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), min_half_ball0 hδ,
      mem_unitSquare_iff.mpr ⟨(min_half_pos_m4 hδ).le, (min_le_right _ _).trans (by norm_num),
        by norm_num, le_rfl⟩, min_half_pos_m4 hδ⟩

theorem model4_D₃_not_isLyapunovStableIn (w : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ¬ ODE.IsLyapunovStableIn (model4Reg w γ) unitSquare model4D₃ := by
  let z₄ := model4Z₄ γ; let r₀ := (1 - z₄) / 2
  have hz4_pos := model4Z₄_pos γ; have hz4_lt := model4Z₄_lt_one hγ
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * ((1 - z) ^ 2 - γ * z ^ 2 / 3)
  refine not_isLyapunovStableIn_edge_z_sub (f := model4Reg w γ) (g := g) (x₀ := 1) (z₀ := 1)
    (r₀ := r₀) (by dsimp [r₀]; linarith)
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model4Reg_apply, g]) (fun z hz hlt ↦ by
      have h1z : 0 < 1 - z := sub_pos.mpr hlt
      have habs : |z - 1| ≤ r₀ := by simpa [Real.norm_eq_abs] using mem_closedBall_iff_norm.mp hz
      have hz_gt4 : z₄ < z := by dsimp [r₀] at habs; linarith [(abs_le.mp habs).1]
      have hz_pos : 0 < z := hz4_pos.trans hz_gt4
      have hfac : 0 < γ * z ^ 2 - 3 * (1 - z) ^ 2 := by
        rw [model4Z₄_poly_factor hγ z]
        exact mul_pos (poly_factor_pos_of_mem hγ hz_pos.le hlt.le) (sub_pos.mpr hz_gt4)
      dsimp [g]; nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hz_pos) h1z])
    fun δ hδ ↦ ⟨1 - min (δ / 2) (1 / 2), min_half_ball1 hδ,
      mem_unitSquare_iff.mpr ⟨by norm_num, le_rfl, by linarith [min_le_right (δ / 2) (1 / 2)],
        by linarith [min_half_pos_m4 hδ]⟩, by linarith [min_half_pos_m4 hδ]⟩

theorem model4_D₃_not_isLyapunovStable (w : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ¬ ODE.IsLyapunovStable (model4Reg w γ) model4D₃ :=
  not_isLyapunovStable_of_diag_opp (model4Reg_model4D₃ w γ)
    (contDiff_model4Reg w γ).contDiffAt (model4_jacobian_D₃ w γ).1 (Or.inl rfl)
    (by dsimp; nlinarith)

theorem model4_D₄_isLocallyAsymptoticallyStable {w γ : ℝ} (hw : -1 < w) (hγ : 0 < γ) :
    ODE.IsLocallyAsymptoticallyStable (model4Reg w γ) (model4D₄ γ) := by
  have hd : 0 < (1 + Real.sqrt (γ / 3)) ^ 2 := by positivity
  exact isLocallyAsymptoticallyStable_of_diag_neg (model4Reg_model4D₄ w hγ)
    (model4_jacobian_D₄ hγ).1 (Or.inr rfl)
    (neg_neg_of_pos (div_pos (mul_pos hγ (by linarith)) hd)) (neg_neg_of_pos (div_pos hγ hd))

theorem model4_D₄_not_isLyapunovStableIn {w γ : ℝ} (hw : w < -1) (hγ : 0 < γ) :
    ¬ ODE.IsLyapunovStableIn (model4Reg w γ) unitSquare (model4D₄ γ) := by
  let z₄ := model4Z₄ γ; have hz_pos := model4Z₄_pos γ; have hz_lt := model4Z₄_lt_one hγ
  let g : ℝ → ℝ := fun z ↦ -(3 * w * (1 - z) ^ 2 + γ * z ^ 2)
  have hg_pos : 0 < g z₄ := by
    have hrel := model4Z₄_sq_rel hγ
    have hpos : 0 < -3 * (1 + w) * (1 - z₄) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hz_lt))
    dsimp [g]; linarith
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := ball_pos_of_cont (g := g) (by fun_prop) hg_pos
  refine not_isLyapunovStableIn_chetaev_x_sub (r₀ := min (1 / 2) r₁) isOpen_univ
    (lt_min (by norm_num) hr₁) (subset_univ _) (locallyLipschitzOn_model4Reg w γ)
    (fun p hp hlt ↦ ?_) fun δ hδ ↦ ⟨(1 - min (δ / 2) (1 / 2), z₄),
      ⟨ball_prod_m4 (min_half_ball1 hδ) (mem_ball_self hδ), mem_unitSquare_iff.mpr
        ⟨by linarith [min_le_right (δ / 2) (1 / 2)], by linarith [min_half_pos_m4 hδ],
          hz_pos.le, hz_lt.le⟩⟩, by simp only [model4D₄_apply]; linarith [min_half_pos_m4 hδ]⟩
  have hpx : |p.1 - 1| ≤ 1 / 2 :=
    ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_left _ _)
  have hpz : p.2 ∈ closedBall z₄ r₁ := mem_closedBall_iff_norm.mpr <|
    ((le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_right _ _)
  have hx_pos : 0 < p.1 := by linarith [(abs_le.mp hpx).1]
  have h1x : 0 < 1 - p.1 := sub_pos.mpr (by simpa [model4D₄_apply] using hlt)
  have hgn := hr₁_pos p.2 hpz
  rw [model4Reg_apply]
  exact mul_neg_of_pos_of_neg (mul_pos hx_pos h1x) (by dsimp [g] at hgn; linarith)

theorem model4_D₄_not_isLyapunovStable {w γ : ℝ} (hw : w < -1) (hγ : 0 < γ) :
    ¬ ODE.IsLyapunovStable (model4Reg w γ) (model4D₄ γ) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (model4D₄_mem_unitSquare hγ)
    (model4_D₄_not_isLyapunovStableIn hw hγ)

theorem model4_D₅_isLyapunovStable {γ z_c : ℝ} (hγ : 0 < γ) (hz0 : 0 ≤ z_c)
    (hz : z_c < model4Z₄ γ) : ODE.IsLyapunovStable (model4Reg (-1) γ) (model4D₅ z_c) := by
  let gx : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * (3 * (1 - p.2) ^ 2 - γ * p.2 ^ 2)
  have hgx_pos : 0 < gx (0, z_c) := by
    have hfac : γ * z_c ^ 2 - 3 * (1 - z_c) ^ 2 < 0 := by
      rw [model4Z₄_poly_factor hγ z_c]
      exact mul_neg_of_pos_of_neg
        (poly_factor_pos_of_mem hγ hz0 (hz.trans (model4Z₄_lt_one hγ)).le) (sub_neg.mpr hz)
    dsimp [gx]; linarith
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp
    ((by fun_prop : Continuous gx).continuousAt (x := (0, z_c))
      (Ioi_mem_nhds (half_lt_self hgx_pos)))
  let r₀ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  let h : ℝ × ℝ → ℝ :=
    fun p ↦ -(1 / 2) * p.2 * (1 - p.2) * (γ * p.2 ^ 2 - 3 * (1 - p.2) ^ 2)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (model4D₅ z_c) r₀).exists_bound_of_continuousOn
    (by fun_prop : Continuous h).continuousOn
  refine isLyapunovStable_center_x (model4Reg_model4D₅ γ z_c) hr₀ (c₁ := gx (0, z_c) / 2)
    (half_pos hgx_pos) (norm_nonneg _ |>.trans (hC (model4D₅ z_c) (mem_closedBall_self hr₀.le)))
    fun p hp ↦ ⟨⟨gx p, by simp [model4Reg_apply, model4D₅_apply, gx]; ring,
      (hmem ((mem_closedBall.mp hp).trans_lt (half_lt_self hr₁))).le⟩, by
      rw [show (model4Reg (-1) γ p).2 = h p * (p.1 - (model4D₅ z_c).1) by
        simp [model4Reg_apply, model4D₅_apply, h]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC p hp)
        (abs_nonneg _)⟩

theorem model4_D₅_not_isLyapunovStableIn {γ z_c : ℝ} (hγ : 0 < γ)
    (hz_gt : model4Z₄ γ < z_c) (hz_le : z_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model4Reg (-1) γ) unitSquare (model4D₅ z_c) := by
  let g : ℝ → ℝ := fun z ↦ γ * z ^ 2 - 3 * (1 - z) ^ 2
  have hg_pos : 0 < g z_c := by
    dsimp [g]; rw [model4Z₄_poly_factor hγ z_c]
    exact mul_pos (poly_factor_pos_of_mem hγ ((model4Z₄_pos γ).trans hz_gt).le hz_le)
      (sub_pos.mpr hz_gt)
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := ball_pos_of_cont (g := g) (by fun_prop) hg_pos
  refine not_isLyapunovStableIn_chetaev_x_add (r₀ := min (1 / 2) r₁) isOpen_univ
    (lt_min (by norm_num) hr₁) (subset_univ _) (locallyLipschitzOn_model4Reg (-1) γ)
    (fun p hp hlt ↦ ?_) fun δ hδ ↦ ⟨(min (δ / 2) (1 / 2), z_c),
      ⟨ball_prod_m4 (min_half_ball0 hδ) (mem_ball_self hδ), mem_unitSquare_iff.mpr
        ⟨(min_half_pos_m4 hδ).le, (min_le_right _ _).trans (by norm_num),
          ((model4Z₄_pos γ).trans hz_gt).le, hz_le⟩⟩,
      by simp only [model4D₅_apply]; exact min_half_pos_m4 hδ⟩
  have hpx : |p.1| ≤ 1 / 2 := by
    simpa [model4D₅_apply] using
      ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_left _ _)
  have hpz : p.2 ∈ closedBall z_c r₁ := mem_closedBall_iff_norm.mpr <| by
    simpa [model4D₅_apply] using
      ((le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)).trans (min_le_right _ _)
  have hx_pos : 0 < p.1 := by simpa [model4D₅_apply] using hlt
  have h1x : 0 < 1 - p.1 := by linarith [(abs_le.mp hpx).2]
  rw [show (model4Reg (-1) γ p).1 = p.1 * (1 - p.1) * g p.2 by
    simp only [model4Reg_apply]; dsimp [g]; ring]
  exact mul_pos (mul_pos hx_pos h1x) (hr₁_pos p.2 hpz)

theorem model4_D₆_isLyapunovStable {γ x_c : ℝ} (hγ : 0 < γ) (hx : 0 < x_c) :
    ODE.IsLyapunovStable (model4Reg (-1) γ) (model4D₆ γ x_c) := by
  let z₄ := model4Z₄ γ; let a := Real.sqrt γ; let b := Real.sqrt 3
  let gz : ℝ × ℝ → ℝ :=
    fun p ↦ (1 / 2) * p.1 * p.2 * (1 - p.2) * (a + b) * (a * p.2 + b * (1 - p.2))
  have hgz_pos : 0 < gz (x_c, z₄) := by
    have hz_pos := model4Z₄_pos γ; have hz_lt := model4Z₄_lt_one hγ
    have hfac := poly_factor_pos_of_mem hγ hz_pos.le hz_lt.le
    dsimp [gz, z₄, a, b]; nlinarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hx)
      hz_pos) (sub_pos.mpr hz_lt)]
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp
    ((by fun_prop : Continuous gz).continuousAt (x := (x_c, z₄))
      (Ioi_mem_nhds (half_lt_self hgz_pos)))
  let r₀ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  let h : ℝ × ℝ → ℝ := fun p ↦ p.1 * (1 - p.1) * (a + b) * (a * p.2 + b * (1 - p.2))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (model4D₆ γ x_c) r₀).exists_bound_of_continuousOn
    (by fun_prop : Continuous h).continuousOn
  refine isLyapunovStable_center_z (model4Reg_model4D₆ hγ x_c) hr₀ (c₁ := gz (x_c, z₄) / 2)
    (half_pos hgz_pos) (norm_nonneg _ |>.trans (hC (model4D₆ γ x_c) (mem_closedBall_self hr₀.le)))
    fun p hp ↦ ⟨⟨gz p, ?_, (hmem ((mem_closedBall.mp hp).trans_lt (half_lt_self hr₁))).le⟩, ?_⟩
  · have hpf := model4Z₄_poly_factor hγ p.2
    simp only [model4Reg_apply, model4D₆_apply]; dsimp [gz, z₄, a, b]
    rw [show (3 / 2 : ℝ) * p.2 * (1 - p.2) *
        ((1 + -1 * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3) =
        -(1 / 2) * p.1 * p.2 * (1 - p.2) * (γ * p.2 ^ 2 - 3 * (1 - p.2) ^ 2) by ring, hpf]; ring
  · have hfx : (model4Reg (-1) γ p).1 = h p * (p.2 - (model4D₆ γ x_c).2) := by
      have hpf := model4Z₄_poly_factor hγ p.2
      simp only [model4Reg_apply, model4D₆_apply]; dsimp [h, z₄, a, b]
      rw [show p.1 * (1 - p.1) * (3 * (-1 : ℝ) * (1 - p.2) ^ 2 + γ * p.2 ^ 2) =
          p.1 * (1 - p.1) * (γ * p.2 ^ 2 - 3 * (1 - p.2) ^ 2) by ring, hpf]; ring
    rw [hfx, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC p hp) (abs_nonneg _)

theorem model4_D₇_not_isLyapunovStableIn (γ : ℝ) {x_c : ℝ} (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model4Reg 0 γ) unitSquare (model4D₇ x_c) := by
  let h : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp
    ((by fun_prop : Continuous h).continuousAt (x := (x_c, 0))
      (Ioi_mem_nhds (by dsimp [h]; norm_num : 0 < h (x_c, 0))))
  let r₀ := min (1 / 2) (r₁ / 2)
  refine not_isLyapunovStableIn_chetaev_z_add (r₀ := r₀) isOpen_univ
    (lt_min (by norm_num) (half_pos hr₁)) (subset_univ _) (locallyLipschitzOn_model4Reg 0 γ)
    (fun p hp hlt ↦ ?_) fun δ hδ ↦ ⟨(x_c, min (δ / 2) (1 / 2)),
      ⟨ball_prod_m4 (mem_ball_self hδ) (min_half_ball0 hδ), mem_unitSquare_iff.mpr
        ⟨hx0, hx1, (min_half_pos_m4 hδ).le, (min_le_right _ _).trans (by norm_num)⟩⟩,
      by simp only [model4D₇_apply]; exact min_half_pos_m4 hδ⟩
  have hp' : ‖p - (x_c, (0 : ℝ))‖ ≤ r₀ := by
    simpa [model4D₇_apply] using mem_closedBall_iff_norm.mp hp
  have hh : 0 < h p :=
    hmem <| mem_ball_iff_norm.mpr (hp'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁)))
  have hz_pos : 0 < p.2 := by simpa [model4D₇_apply] using hlt
  have hpz : |p.2| ≤ 1 / 2 := by
    simpa using ((le_max_right _ _).trans hp').trans (min_le_left _ _)
  have h1z : 0 < 1 - p.2 := by linarith [(abs_le.mp hpz).2]
  rw [show (model4Reg 0 γ p).2 = (3 / 2) * p.2 * (1 - p.2) * h p by
    simp only [model4Reg_apply]; dsimp [h]; ring]
  positivity

end Papers.arxiv_2502_03256
