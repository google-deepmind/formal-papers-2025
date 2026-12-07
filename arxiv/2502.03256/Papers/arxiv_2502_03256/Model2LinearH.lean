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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Model 2: Linear Particle Creation Rate `Γ = Γ₀ H`

Formalization of Section 3.2 and Table 2 of Halder, de Haro, Pan, Saha, and Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `model2RHS`, `model2Decel`, `model2_autonomous_reduction`, `model2Decel_neg_iff`:
  autonomous dynamical system `(\ref{DS-2})`, deceleration parameter, and effective dark-matter
  equation of state `w_dm^eff = -Γ₀ / 3` for `Γ = Γ₀ H`.
* `contDiff_model2RHS`, `locallyLipschitzOn_model2RHS`,
  `unitSquare_positivelyInvariant_model2RHS`, `interiorUnitSquare_positivelyInvariant_model2RHS`,
  `existsUnique_globalForward_model2RHS`: smoothness, invariant manifolds, and global forward
  well-posedness on `[0, 1] × [0, 1]`.
* `model2B₀`..`model2B₈` (with unfolding lemmas `model2B₀_def`, `model2B₁_def`, `model2B₂_def`,
  `model2B₃_def`, `model2B₄_def`, `model2B₅_def`, `model2B₆_def`, `model2B₇_def`, `model2B₈_def`):
  all nine critical points and critical lines of Table 2, full equilibrium classification,
  cosmological parameters (`Ω_f`, `Ω_dm^eff`, `q`), and acceleration conditions.
* `hasFDerivAt_model2RHS`, Jacobian characteristic polynomial roots, local asymptotic stability,
  boundary/degenerate Lyapunov stability, and physical-domain `unitSquare` instability for all
  entries of Table 2.
* Global phase-space attractor theorems on `interiorUnitSquare` across `3w + Γ₀ < 0`,
  `3w + Γ₀ = 0`, and `3w + Γ₀ > 0`, including exact conserved first integrals for convergence to
  `B₄` (`w = -1`) and `B₅` (`Γ₀ = 3`).

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Section 3.2, Eq. (`\ref{DS-2}`), lines 313–335.
  - Table 2, critical points `B₀`–`B₈`, lines 338–381.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. Dynamical System, Deceleration Parameter, and Autonomous Reduction -/

/-- Right-hand side of Model 2 (`Γ = Γ₀ H`), Eq. (`\ref{DS-2}`). -/
noncomputable def model2RHS (w Γ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((3 * w + Γ₀) * p.1 * (1 - p.1),
    (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3))

theorem model2RHS_def (w Γ₀ : ℝ) :
    model2RHS w Γ₀ = fun p : ℝ × ℝ ↦
      ((3 * w + Γ₀) * p.1 * (1 - p.1),
        (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3)) := by rfl

@[simp] theorem model2RHS_apply (w Γ₀ : ℝ) (p : ℝ × ℝ) :
    model2RHS w Γ₀ p =
      ((3 * w + Γ₀) * p.1 * (1 - p.1),
        (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3)) := by rfl

/-- Deceleration parameter `q = (1 + 3w(1 - x) - Γ₀ x) / 2` for Model 2. -/
noncomputable def model2Decel (w Γ₀ x : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - Γ₀ * x) / 2

theorem model2Decel_def (w Γ₀ : ℝ) :
    model2Decel w Γ₀ = fun x : ℝ ↦ (1 + 3 * w * (1 - x) - Γ₀ * x) / 2 := by rfl

@[simp] theorem model2Decel_apply (w Γ₀ x : ℝ) :
    model2Decel w Γ₀ x = (1 + 3 * w * (1 - x) - Γ₀ * x) / 2 := by rfl

/-- Acceleration condition `q < 0 ↔ (1 - Γ₀) x + (1 + 3w)(1 - x) < 0`. -/
theorem model2Decel_neg_iff (w Γ₀ x : ℝ) :
    model2Decel w Γ₀ x < 0 ↔ (1 - Γ₀) * x + (1 + 3 * w) * (1 - x) < 0 := by
  rw [model2Decel_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Effective dark-matter equation of state `w_dm^eff = -Γ₀ / 3` for `Γ = Γ₀ H`. -/
theorem effectiveDMEoS_model2 {Γ₀ H : ℝ} (hH : H ≠ 0) :
    effectiveDMEoS (Γ₀ * H) H = -Γ₀ / 3 := by
  rw [effectiveDMEoS_def]; field_simp [hH]

/-- Reduction of the flat two-fluid FLRW equations with `Γ = Γ₀ H` to `model2RHS`,
`model2Decel`, and `effectiveDMEoS = -Γ₀ / 3`. -/
theorem model2_autonomous_reduction
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm :
      ρdmd + 3 * (ad t / a t) * (1 - (Γ₀ * (ad t / a t)) / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ₀ * (ad t / a t)) (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    HasDerivAt x (H t * (model2RHS w Γ₀ (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model2RHS w Γ₀ (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model2Decel w Γ₀ (x t) ∧
    effectiveDMEoS (Γ₀ * H t) (H t) = -Γ₀ / 3 := by
  intro H Hdot x z
  have hred := autonomous_ode_reduction (Γ := fun u ↦ Γ₀ * (ad u / a u))
    ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
  dsimp only at hred
  have hq := decelerationParam_two_fluid (Γ := Γ₀ * H t) hH hH₀ hsum hfried1 hfried2
  dsimp only at hq
  have hHt : H t ≠ 0 := hH
  have hHz := (hubble_eq_of_dimlessZ hH hsum hH₀).2
  have hz_ne_zero : z t ≠ 0 := by dsimp [z]; rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have hz_ne_one : 1 - z t ≠ 0 := sub_ne_zero.mpr (hubble_eq_of_dimlessZ hH hsum hH₀).1.symm
  change H t = H₀ * (1 - z t) / z t at hHz
  have hΓ_div : Γ₀ * H t / H t = Γ₀ := mul_div_cancel_right₀ Γ₀ hHt
  have hΓ_x : Γ₀ * H t * x t / (3 * H t) = Γ₀ * x t / 3 := by field_simp [hHt]
  have hΓ_z : (Γ₀ * H t) * x t * z t / ((1 - z t) * H₀) = Γ₀ * x t := by
    rw [hHz]; field_simp [hH₀, hz_ne_zero, hz_ne_one]
  refine ⟨?_, ?_, ?_, effectiveDMEoS_model2 hH⟩
  · refine hred.1.congr_deriv ?_; rw [model2RHS_apply, hΓ_div]; ring
  · refine hred.2.congr_deriv ?_; rw [model2RHS_apply, hΓ_x]
  · rw [hq, hΓ_z, model2Decel_apply]

/-! ### 2. Smoothness, Invariant Manifolds, and Global Forward Solutions -/

/-- `model2RHS w Γ₀` is smooth (`C^∞`) on `ℝ × ℝ`. -/
theorem contDiff_model2RHS (w Γ₀ : ℝ) : ContDiff ℝ ⊤ (model2RHS w Γ₀) := by
  have hx : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hz : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (3 * w + Γ₀) * p.1 * (1 - p.1)) :=
    ((contDiff_const.mul hx).mul (contDiff_const.sub hx))
  have h2 : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3)) :=
    (((contDiff_const.mul hz).mul (contDiff_const.sub hz)).mul
      ((contDiff_const.add (contDiff_const.mul (contDiff_const.sub hx))).sub
        ((contDiff_const.mul hx).div_const 3)))
  rw [model2RHS_def]
  exact h1.prodMk h2

theorem locallyLipschitzOn_model2RHS (w Γ₀ : ℝ) :
    LocallyLipschitzOn univ (model2RHS w Γ₀) :=
  locallyLipschitzOn_univ_of_contDiff ((contDiff_model2RHS w Γ₀).of_le le_top)

private lemma model2RHS_fst_factored (w Γ₀ : ℝ) (p : ℝ × ℝ) :
    (model2RHS w Γ₀ p).1 = p.1 * (1 - p.1) * (3 * w + Γ₀) := by rw [model2RHS_apply]; ring

private lemma model2RHS_snd_factored (w Γ₀ : ℝ) (p : ℝ × ℝ) :
    (model2RHS w Γ₀ p).2 = p.2 * (1 - p.2) * ((3 / 2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3)) := by
  rw [model2RHS_apply]; ring

private lemma continuous_model2_g2 (w Γ₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ (3 / 2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3)) := by fun_prop

theorem unitSquare_positivelyInvariant_model2RHS (w Γ₀ : ℝ) :
    ODE.IsPositivelyInvariant (model2RHS w Γ₀) unitSquare :=
  unitSquare_positivelyInvariant_of_factored continuous_const (continuous_model2_g2 w Γ₀)
    (model2RHS_fst_factored w Γ₀) (model2RHS_snd_factored w Γ₀)

theorem interiorUnitSquare_positivelyInvariant_model2RHS (w Γ₀ : ℝ) :
    ODE.IsPositivelyInvariant (model2RHS w Γ₀) interiorUnitSquare :=
  interiorUnitSquare_positivelyInvariant_of_factored continuous_const (continuous_model2_g2 w Γ₀)
    (model2RHS_fst_factored w Γ₀) (model2RHS_snd_factored w Γ₀)

theorem invariant_x_zero_model2RHS (w Γ₀ : ℝ) :
    ODE.IsPositivelyInvariant (model2RHS w Γ₀) {p : ℝ × ℝ | p.1 = 0} := fun _ hγ h0 t ht ↦
  local_x_eq_zero_of_factored (hγ.restrict_Icc ht) h0 continuousOn_const
    (fun p _ ↦ model2RHS_fst_factored w Γ₀ p) t ⟨ht, le_rfl⟩

theorem invariant_x_one_model2RHS (w Γ₀ : ℝ) :
    ODE.IsPositivelyInvariant (model2RHS w Γ₀) {p : ℝ × ℝ | p.1 = 1} := fun _ hγ h0 t ht ↦
  local_x_eq_one_of_factored (hγ.restrict_Icc ht) h0 continuousOn_const
    (fun p _ ↦ model2RHS_fst_factored w Γ₀ p) t ⟨ht, le_rfl⟩

theorem invariant_z_zero_model2RHS (w Γ₀ : ℝ) :
    ODE.IsPositivelyInvariant (model2RHS w Γ₀) {p : ℝ × ℝ | p.2 = 0} := fun _ hγ h0 t ht ↦
  local_z_eq_zero_of_factored (hγ.restrict_Icc ht) h0 (continuous_model2_g2 w Γ₀).continuousOn
    (fun p _ ↦ model2RHS_snd_factored w Γ₀ p) t ⟨ht, le_rfl⟩

theorem invariant_z_one_model2RHS (w Γ₀ : ℝ) :
    ODE.IsPositivelyInvariant (model2RHS w Γ₀) {p : ℝ × ℝ | p.2 = 1} := fun _ hγ h0 t ht ↦
  local_z_eq_one_of_factored (hγ.restrict_Icc ht) h0 (continuous_model2_g2 w Γ₀).continuousOn
    (fun p _ ↦ model2RHS_snd_factored w Γ₀ p) t ⟨ht, le_rfl⟩

theorem existsUnique_globalForward_model2RHS (w Γ₀ : ℝ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) :
    ∃ γ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ ∧
      (∀ t ∈ Ici 0, γ t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ δ →
        EqOn δ γ (Ici 0) :=
  existsUnique_globalForward_unitSquare (locallyLipschitzOn_model2RHS w Γ₀) continuous_const
    (continuous_model2_g2 w Γ₀) (model2RHS_fst_factored w Γ₀) (model2RHS_snd_factored w Γ₀) hp₀

/-! ### 3. Critical Points `B₀`–`B₈` and Table 2 Cosmological Parameters -/

/-- Critical point `B₀ = (0, 0)`. -/
def model2B₀ : ℝ × ℝ := (0, 0)

theorem model2B₀_def : model2B₀ = (0, 0) := by rfl

/-- Critical point `B₁ = (1, 0)`. -/
def model2B₁ : ℝ × ℝ := (1, 0)

theorem model2B₁_def : model2B₁ = (1, 0) := by rfl

/-- Critical point `B₂ = (0, 1)`. -/
def model2B₂ : ℝ × ℝ := (0, 1)

theorem model2B₂_def : model2B₂ = (0, 1) := by rfl

/-- Critical point `B₃ = (1, 1)`. -/
def model2B₃ : ℝ × ℝ := (1, 1)

theorem model2B₃_def : model2B₃ = (1, 1) := by rfl

/-- Critical line `B₄(z_c) = (0, z_c)` (exists when `w = -1`). -/
def model2B₄ (z : ℝ) : ℝ × ℝ := (0, z)

theorem model2B₄_def : model2B₄ = fun z : ℝ ↦ (0, z) := by rfl

@[simp] theorem model2B₄_apply (z : ℝ) : model2B₄ z = (0, z) := by rfl

/-- Critical line `B₅(z_c) = (1, z_c)` (exists when `Γ₀ = 3`). -/
def model2B₅ (z : ℝ) : ℝ × ℝ := (1, z)

theorem model2B₅_def : model2B₅ = fun z : ℝ ↦ (1, z) := by rfl

@[simp] theorem model2B₅_apply (z : ℝ) : model2B₅ z = (1, z) := by rfl

/-- Critical line `B₆(x_c) = (x_c, 0)` (exists when `3w + Γ₀ = 0`). -/
def model2B₆ (x : ℝ) : ℝ × ℝ := (x, 0)

theorem model2B₆_def : model2B₆ = fun x : ℝ ↦ (x, 0) := by rfl

@[simp] theorem model2B₆_apply (x : ℝ) : model2B₆ x = (x, 0) := by rfl

/-- Critical line `B₇(x_c) = (x_c, 1)` (exists when `3w + Γ₀ = 0`). -/
def model2B₇ (x : ℝ) : ℝ × ℝ := (x, 1)

theorem model2B₇_def : model2B₇ = fun x : ℝ ↦ (x, 1) := by rfl

@[simp] theorem model2B₇_apply (x : ℝ) : model2B₇ x = (x, 1) := by rfl

/-- Degenerate critical plane `B₈(x_c, z_c) = (x_c, z_c)` (when `w = -1` and `Γ₀ = 3`). -/
def model2B₈ (x z : ℝ) : ℝ × ℝ := (x, z)

theorem model2B₈_def : model2B₈ = fun x z : ℝ ↦ (x, z) := by rfl

@[simp] theorem model2B₈_apply (x z : ℝ) : model2B₈ x z = (x, z) := by rfl

theorem model2RHS_B₀ (w Γ₀ : ℝ) : model2RHS w Γ₀ model2B₀ = 0 := by rw [model2B₀_def]; simp
theorem model2RHS_B₁ (w Γ₀ : ℝ) : model2RHS w Γ₀ model2B₁ = 0 := by rw [model2B₁_def]; simp
theorem model2RHS_B₂ (w Γ₀ : ℝ) : model2RHS w Γ₀ model2B₂ = 0 := by rw [model2B₂_def]; simp
theorem model2RHS_B₃ (w Γ₀ : ℝ) : model2RHS w Γ₀ model2B₃ = 0 := by rw [model2B₃_def]; simp

theorem model2RHS_B₄ {w : ℝ} (hw : w = -1) (Γ₀ z : ℝ) : model2RHS w Γ₀ (model2B₄ z) = 0 := by
  subst hw; simp

theorem model2RHS_B₅ (w : ℝ) {Γ₀ : ℝ} (hΓ : Γ₀ = 3) (z : ℝ) :
    model2RHS w Γ₀ (model2B₅ z) = 0 := by subst hΓ; simp

theorem model2RHS_B₆ {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (x : ℝ) :
    model2RHS w Γ₀ (model2B₆ x) = 0 := by simp [h]

theorem model2RHS_B₇ {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (x : ℝ) :
    model2RHS w Γ₀ (model2B₇ x) = 0 := by simp [h]

theorem model2RHS_B₈ (p : ℝ × ℝ) : model2RHS (-1) 3 p = 0 := by
  rw [model2RHS_apply, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  exact ⟨by ring, by ring⟩

/-- Complete classification of equilibria of `model2RHS w Γ₀` in `ℝ × ℝ`. -/
theorem model2RHS_eq_zero_iff (w Γ₀ : ℝ) (p : ℝ × ℝ) :
    model2RHS w Γ₀ p = 0 ↔
      p = model2B₀ ∨ p = model2B₁ ∨ p = model2B₂ ∨ p = model2B₃ ∨
      (w = -1 ∧ p = model2B₄ p.2) ∨
      (Γ₀ = 3 ∧ p = model2B₅ p.2) ∨
      (3 * w + Γ₀ = 0 ∧ (p = model2B₆ p.1 ∨ p = model2B₇ p.1 ∨ (w = -1 ∧ Γ₀ = 3))) := by
  constructor
  · intro hp
    rw [model2RHS_apply] at hp
    have hp1 : (3 * w + Γ₀) * p.1 * (1 - p.1) = 0 := congrArg Prod.fst hp
    have hp2 : (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3) = 0 :=
      congrArg Prod.snd hp
    have h1 : 3 * w + Γ₀ = 0 ∨ p.1 = 0 ∨ p.1 = 1 := by
      rcases mul_eq_zero.mp hp1 with h12 | h3
      · rcases mul_eq_zero.mp h12 with hA | hx0
        · exact Or.inl hA
        · exact Or.inr (Or.inl hx0)
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3).symm)
    have h2 : p.2 = 0 ∨ p.2 = 1 ∨ 1 + w * (1 - p.1) - Γ₀ * p.1 / 3 = 0 := by
      rcases mul_eq_zero.mp hp2 with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | hz1
        · rcases mul_eq_zero.mp h12 with hc | hz0
          · norm_num at hc
          · exact Or.inl hz0
        · exact Or.inr (Or.inl (sub_eq_zero.mp hz1).symm)
      · exact Or.inr (Or.inr h4)
    rcases p with ⟨x, z⟩; dsimp only at h1 h2 ⊢
    rcases h1 with hsum | rfl | rfl
    · rcases h2 with rfl | rfl | hfac
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hsum, Or.inl (by simp [model2B₆_apply])⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hsum, Or.inr (Or.inl (by simp [model2B₇_apply]))⟩)))))
      · have hΓ : Γ₀ = -3 * w := by linarith
        rw [hΓ] at hfac
        have hw : w = -1 := by linarith
        have hΓ3 : Γ₀ = 3 := by linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hsum, Or.inr (Or.inr ⟨hw, hΓ3⟩)⟩)))))
    · rcases h2 with rfl | rfl | hfac
      · exact Or.inl (by rw [model2B₀_def])
      · exact Or.inr (Or.inr (Or.inl (by rw [model2B₂_def])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by simp [model2B₄_apply]⟩))))
    · rcases h2 with rfl | rfl | hfac
      · exact Or.inr (Or.inl (by rw [model2B₁_def]))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [model2B₃_def]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by linarith, by simp [model2B₅_apply]⟩)))))
  · rintro (rfl | rfl | rfl | rfl | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨hsum, hp⟩)
    · exact model2RHS_B₀ w Γ₀
    · exact model2RHS_B₁ w Γ₀
    · exact model2RHS_B₂ w Γ₀
    · exact model2RHS_B₃ w Γ₀
    · rw [hp]; exact model2RHS_B₄ rfl Γ₀ p.2
    · rw [hp]; exact model2RHS_B₅ w rfl p.2
    · rcases hp with hp6 | hp7 | ⟨rfl, rfl⟩
      · rw [hp6]; exact model2RHS_B₆ hsum p.1
      · rw [hp7]; exact model2RHS_B₇ hsum p.1
      · exact model2RHS_B₈ p

/-- Generic-regime equilibrium set: when `3w + Γ₀ ≠ 0`, `w ≠ -1`, `Γ₀ ≠ 3`,
the only equilibria are `B₀, B₁, B₂, B₃`. -/
theorem model2RHS_eq_zero_generic_iff {w Γ₀ : ℝ}
    (hsum : 3 * w + Γ₀ ≠ 0) (hw : w ≠ -1) (hΓ : Γ₀ ≠ 3) (p : ℝ × ℝ) :
    model2RHS w Γ₀ p = 0 ↔
      p = model2B₀ ∨ p = model2B₁ ∨ p = model2B₂ ∨ p = model2B₃ := by
  rw [model2RHS_eq_zero_iff]
  constructor
  · rintro (h | h | h | h | ⟨hw', _⟩ | ⟨hΓ', _⟩ | ⟨hs', _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd hw' hw
    · exact absurd hΓ' hΓ
    · exact absurd hs' hsum
  · rintro (h | h | h | h) <;> tauto

/-- Cosmological parameters `(Ω_f, Ω_dm^eff, q)` and acceleration condition for `B₀`–`B₈`. -/
theorem model2_params_B₀ (w Γ₀ : ℝ) :
    1 - model2B₀.1 = 1 ∧ model2B₀.1 = 0 ∧
      model2Decel w Γ₀ model2B₀.1 = (1 + 3 * w) / 2 ∧
      (model2Decel w Γ₀ model2B₀.1 < 0 ↔ w < -(1 / 3)) := by
  rw [model2B₀_def, model2Decel_apply]
  exact ⟨by norm_num, rfl, by ring, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

theorem model2_params_B₁ (w Γ₀ : ℝ) :
    1 - model2B₁.1 = 0 ∧ model2B₁.1 = 1 ∧
      model2Decel w Γ₀ model2B₁.1 = (1 - Γ₀) / 2 ∧
      (model2Decel w Γ₀ model2B₁.1 < 0 ↔ 1 < Γ₀) := by
  rw [model2B₁_def, model2Decel_apply]
  exact ⟨by norm_num, rfl, by ring, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

theorem model2_params_B₂ (w Γ₀ : ℝ) :
    1 - model2B₂.1 = 1 ∧ model2B₂.1 = 0 ∧
      model2Decel w Γ₀ model2B₂.1 = (1 + 3 * w) / 2 ∧
      (model2Decel w Γ₀ model2B₂.1 < 0 ↔ w < -(1 / 3)) := by
  rw [model2B₂_def, model2Decel_apply]
  exact ⟨by norm_num, rfl, by ring, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

theorem model2_params_B₃ (w Γ₀ : ℝ) :
    1 - model2B₃.1 = 0 ∧ model2B₃.1 = 1 ∧
      model2Decel w Γ₀ model2B₃.1 = (1 - Γ₀) / 2 ∧
      (model2Decel w Γ₀ model2B₃.1 < 0 ↔ 1 < Γ₀) := by
  rw [model2B₃_def, model2Decel_apply]
  exact ⟨by norm_num, rfl, by ring, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

theorem model2_params_B₄ (Γ₀ z : ℝ) :
    1 - (model2B₄ z).1 = 1 ∧ (model2B₄ z).1 = 0 ∧
      model2Decel (-1) Γ₀ (model2B₄ z).1 = -1 ∧
      model2Decel (-1) Γ₀ (model2B₄ z).1 < 0 := by
  rw [model2B₄_apply, model2Decel_apply]
  exact ⟨by norm_num, rfl, by ring, by norm_num⟩

theorem model2_params_B₅ (w z : ℝ) :
    1 - (model2B₅ z).1 = 0 ∧ (model2B₅ z).1 = 1 ∧
      model2Decel w 3 (model2B₅ z).1 = -1 ∧
      model2Decel w 3 (model2B₅ z).1 < 0 := by
  rw [model2B₅_apply, model2Decel_apply]
  exact ⟨by norm_num, rfl, by ring, by norm_num⟩

theorem model2_params_B₆ {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (x : ℝ) :
    1 - (model2B₆ x).1 = 1 - x ∧ (model2B₆ x).1 = x ∧
      model2Decel w Γ₀ (model2B₆ x).1 = (1 + 3 * w) / 2 ∧
      (model2Decel w Γ₀ (model2B₆ x).1 < 0 ↔ w < -(1 / 3)) := by
  rw [model2B₆_apply, model2Decel_apply]
  have hΓ : Γ₀ = -3 * w := by linarith
  refine ⟨rfl, rfl, by rw [hΓ]; ring, ?_⟩
  rw [hΓ]; exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩

theorem model2_params_B₇ {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (x : ℝ) :
    1 - (model2B₇ x).1 = 1 - x ∧ (model2B₇ x).1 = x ∧
      model2Decel w Γ₀ (model2B₇ x).1 = (1 + 3 * w) / 2 ∧
      (model2Decel w Γ₀ (model2B₇ x).1 < 0 ↔ w < -(1 / 3)) := by
  rw [model2B₇_apply, model2Decel_apply]
  have hΓ : Γ₀ = -3 * w := by linarith
  refine ⟨rfl, rfl, by rw [hΓ]; ring, ?_⟩
  rw [hΓ]; exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩

theorem model2_params_B₈ (x z : ℝ) :
    1 - (model2B₈ x z).1 = 1 - x ∧ (model2B₈ x z).1 = x ∧
      model2Decel (-1) 3 (model2B₈ x z).1 = -1 ∧
      model2Decel (-1) 3 (model2B₈ x z).1 < 0 := by
  rw [model2B₈_apply, model2Decel_apply]
  refine ⟨rfl, rfl, by ring, by linarith⟩

/-! ### 4. Jacobians, Characteristic Polynomial Roots, and Table 2 Stability -/

theorem hasFDerivAt_model2RHS (w Γ₀ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (model2RHS w Γ₀)
      (ODE.prodMatrixCLM !![(3 * w + Γ₀) * (1 - 2 * p.1), 0;
        -((3 * w + Γ₀) / 2) * p.2 * (1 - p.2),
        (3 / 2) * (1 - 2 * p.2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3)]) p := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hpx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fstL p := fstL.hasFDerivAt
  have hpz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) sndL p := sndL.hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (3 * w + Γ₀) * q.1 * (1 - q.1))
      (((3 * w + Γ₀) * (1 - 2 * p.1)) • fstL + (0 : ℝ) • sndL) p := by
    refine ((hpx.const_mul (3 * w + Γ₀)).fun_mul (hpx.const_sub 1)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q; simp [fstL, sndL]; ring
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (3 / 2) * q.2 * (1 - q.2) * (1 + w * (1 - q.1) - Γ₀ * q.1 / 3))
      ((-((3 * w + Γ₀) / 2) * p.2 * (1 - p.2)) • fstL +
        ((3 / 2) * (1 - 2 * p.2) * (1 + w * (1 - p.1) - Γ₀ * p.1 / 3)) • sndL) p := by
    have hzprod := (hpz.const_mul (3 / 2)).fun_mul (hpz.const_sub 1)
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦ Γ₀ * q.1 / 3) ((Γ₀ / 3) • fstL) p := by
      have heq : (fun q : ℝ × ℝ ↦ Γ₀ * q.1 / 3) = fun q ↦ (Γ₀ / 3) * q.1 := funext fun q ↦ by ring
      rw [heq]; exact hpx.const_mul (Γ₀ / 3)
    have hfac := ((hpx.const_sub 1).const_mul w |>.const_add 1).sub hdiv
    refine (hzprod.fun_mul hfac).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q; simp [fstL, sndL]; ring
  rw [model2RHS_def]
  exact hasFDerivAt_prodMatrixCLM h1 h2

theorem model2_jacobian_B₀ (w Γ₀ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * w + Γ₀, 0; 0, (3 / 2) * (1 + w)]
    HasFDerivAt (model2RHS w Γ₀) (ODE.prodMatrixCLM M) model2B₀ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((3 * w + Γ₀ : ℝ) : ℂ) ∨ μ = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)⟩
  have hd := hasFDerivAt_model2RHS w Γ₀ model2B₀; rw [model2B₀_def] at hd ⊢
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> simp [M]

theorem model2_jacobian_B₁ (w Γ₀ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-(3 * w + Γ₀), 0; 0, (3 - Γ₀) / 2]
    HasFDerivAt (model2RHS w Γ₀) (ODE.prodMatrixCLM M) model2B₁ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((-(3 * w + Γ₀) : ℝ) : ℂ) ∨ μ = (((3 - Γ₀) / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)⟩
  have hd := hasFDerivAt_model2RHS w Γ₀ model2B₁; rw [model2B₁_def] at hd ⊢
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> ring

theorem model2_jacobian_B₂ (w Γ₀ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * w + Γ₀, 0; 0, -(3 / 2) * (1 + w)]
    HasFDerivAt (model2RHS w Γ₀) (ODE.prodMatrixCLM M) model2B₂ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((3 * w + Γ₀ : ℝ) : ℂ) ∨ μ = ((-(3 / 2) * (1 + w) : ℝ) : ℂ) := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)⟩
  have hd := hasFDerivAt_model2RHS w Γ₀ model2B₂; rw [model2B₂_def] at hd ⊢
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> simp [M]; ring

theorem model2_jacobian_B₃ (w Γ₀ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-(3 * w + Γ₀), 0; 0, (Γ₀ - 3) / 2]
    HasFDerivAt (model2RHS w Γ₀) (ODE.prodMatrixCLM M) model2B₃ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((-(3 * w + Γ₀) : ℝ) : ℂ) ∨ μ = (((Γ₀ - 3) / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)⟩
  have hd := hasFDerivAt_model2RHS w Γ₀ model2B₃; rw [model2B₃_def] at hd ⊢
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> ring

theorem model2_jacobian_B₄ (Γ₀ z : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Γ₀ - 3, 0; -((Γ₀ - 3) / 2) * z * (1 - z), 0]
    HasFDerivAt (model2RHS (-1) Γ₀) (ODE.prodMatrixCLM M) (model2B₄ z) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((Γ₀ - 3 : ℝ) : ℂ) ∨ μ = 0 := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inr rfl)⟩
  have hd := hasFDerivAt_model2RHS (-1) Γ₀ (model2B₄ z); rw [model2B₄_apply] at hd ⊢
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> dsimp [M] <;> ring

theorem model2_jacobian_B₅ (w z : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-3 * (1 + w), 0; -((3 * (1 + w)) / 2) * z * (1 - z), 0]
    HasFDerivAt (model2RHS w 3) (ODE.prodMatrixCLM M) (model2B₅ z) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((-3 * (1 + w) : ℝ) : ℂ) ∨ μ = 0 := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inr rfl)⟩
  have hd := hasFDerivAt_model2RHS w 3 (model2B₅ z); rw [model2B₅_apply] at hd ⊢
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> dsimp [M] <;> ring

theorem model2_jacobian_B₆ {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (x : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, (3 - Γ₀) / 2]
    HasFDerivAt (model2RHS w Γ₀) (ODE.prodMatrixCLM M) (model2B₆ x) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = 0 ∨ μ = (((3 - Γ₀) / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)⟩
  have hd := hasFDerivAt_model2RHS w Γ₀ (model2B₆ x); rw [model2B₆_apply] at hd ⊢
  have hΓ : Γ₀ = -3 * w := by linarith
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> dsimp [M] <;> rw [hΓ] <;> ring

theorem model2_jacobian_B₇ {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (x : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, (Γ₀ - 3) / 2]
    HasFDerivAt (model2RHS w Γ₀) (ODE.prodMatrixCLM M) (model2B₇ x) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = 0 ∨ μ = (((Γ₀ - 3) / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, by simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)⟩
  have hd := hasFDerivAt_model2RHS w Γ₀ (model2B₇ x); rw [model2B₇_apply] at hd ⊢
  have hΓ : Γ₀ = -3 * w := by linarith
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> dsimp [M] <;> rw [hΓ] <;> ring

theorem model2_jacobian_B₈ (x z : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    HasFDerivAt (model2RHS (-1) 3) (ODE.prodMatrixCLM M) (model2B₈ x z) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 := by
  intro M; refine ⟨?_, fun μ ↦ by simp [M]⟩
  have hd := hasFDerivAt_model2RHS (-1) 3 (model2B₈ x z); rw [model2B₈_apply] at hd ⊢
  convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> dsimp [M] <;> simp

/-! #### Table 2 Stability and Physical-Domain Instability Theorems -/

private lemma coord_const_of_deriv_zero {g : ℝ → ℝ} {t : ℝ} (ht_pos : 0 < t)
    (hc : ContinuousOn g (Icc 0 t)) (hd : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s) :
    g t = g 0 := by
  obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hc hd
  rcases div_eq_zero_iff.mp h.symm with hsub | hbot
  · linarith
  · exact absurd hbot (sub_ne_zero.mpr ht_pos.ne')

private lemma model2B₈_isLyapunovStable_aux (p₀ : ℝ × ℝ) :
    ODE.IsLyapunovStable (model2RHS (-1) 3) p₀ := by
  rw [ODE.isLyapunovStable_iff]
  refine ⟨model2RHS_B₈ p₀, fun ε hε ↦ ⟨ε, hε, fun T _ γ hγ h0 t ht ↦ ?_⟩⟩
  have hconst : γ t = γ 0 := by
    rcases eq_or_lt_of_le ht.1 with h0t | ht_pos
    · rw [← h0t]
    · have h1 := coord_const_of_deriv_zero ht_pos
        (continuous_fst.comp_continuousOn (hγ.continuousOn.mono (Icc_subset_Icc_right ht.2)))
        (fun s hs ↦ by
          have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩)
          simpa [model2RHS_B₈] using hd)
      have h2 := coord_const_of_deriv_zero ht_pos
        (continuous_snd.comp_continuousOn (hγ.continuousOn.mono (Icc_subset_Icc_right ht.2)))
        (fun s hs ↦ by
          have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hγ.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩)
          simpa [model2RHS_B₈] using hd)
      exact Prod.ext h1 h2
  rwa [hconst]

private lemma prod_abs_mul_bound {p₂ z : ℝ} (h : |p₂ - z| ≤ 1 / 2) :
    |p₂| * |1 - p₂| ≤ (|z| + 1 / 2) * (|1 - z| + 1 / 2) := by
  have hz_abs : |p₂| ≤ |z| + 1 / 2 := by
    simpa [sub_add_cancel] using (abs_add_le (p₂ - z) z).trans (by linarith)
  have h1z_abs : |1 - p₂| ≤ |1 - z| + 1 / 2 := by
    rw [show 1 - p₂ = (1 - z) - (p₂ - z) by ring]
    have h0 : |0 - (p₂ - z)| = |p₂ - z| := by rw [zero_sub, abs_neg]
    exact (abs_sub_le (1 - z) 0 (p₂ - z)).trans (by rw [sub_zero, h0]; linarith)
  exact mul_le_mul hz_abs h1z_abs (abs_nonneg _) (by positivity)

private lemma acc_ball_pos {δ : ℝ} (hδ : 0 < δ) :
    let t := min (δ / 2) (1 / 2)
    0 < t ∧ t ≤ 1 / 2 ∧ t < δ :=
  ⟨lt_min (half_pos hδ) (by norm_num), min_le_right _ _, (min_le_left _ _).trans_lt (by linarith)⟩

private lemma not_stabIn_x_zero_of_sum_pos {w Γ₀ z₀ : ℝ} (hz₀ : z₀ ∈ Icc 0 1)
    (h : 0 < 3 * w + Γ₀) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare (0, z₀) := by
  refine not_isLyapunovStableIn_chetaev_x_add isOpen_univ (by norm_num : (0 : ℝ) < 1 / 2)
    (subset_univ _) (locallyLipschitzOn_model2RHS w Γ₀) (fun p hp hp1 ↦ ?_) (fun δ hδ ↦ ?_)
  · have hle : p.1 ≤ 1 / 2 := by
      have hn : ‖p - (0, z₀)‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
      have h1 : |p.1 - 0| ≤ 1 / 2 := (le_max_left _ _).trans hn
      linarith [(abs_le.mp h1).2]
    rw [model2RHS_apply]; dsimp only at hp1 ⊢
    exact mul_pos (mul_pos h hp1) (by linarith)
  · obtain ⟨ht_pos, ht_le, ht_lt⟩ := acc_ball_pos hδ
    let t := min (δ / 2) (1 / 2)
    refine ⟨(t, z₀), ⟨mem_ball_iff_norm.mpr ?_, ?_⟩, ht_pos⟩
    · change max |t - 0| |z₀ - z₀| < δ
      rw [sub_zero, abs_of_pos ht_pos, sub_self, abs_zero]
      exact max_lt ht_lt hδ
    · rw [mem_unitSquare_iff]; exact ⟨ht_pos.le, by linarith, hz₀.1, hz₀.2⟩

private lemma not_stabIn_x_one_of_sum_neg {w Γ₀ z₀ : ℝ} (hz₀ : z₀ ∈ Icc 0 1)
    (h : 3 * w + Γ₀ < 0) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare (1, z₀) := by
  refine not_isLyapunovStableIn_chetaev_x_sub isOpen_univ (by norm_num : (0 : ℝ) < 1 / 2)
    (subset_univ _) (locallyLipschitzOn_model2RHS w Γ₀) (fun p hp hp1 ↦ ?_) (fun δ hδ ↦ ?_)
  · have hge : 1 / 2 ≤ p.1 := by
      have hn : ‖p - (1, z₀)‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
      have h1 : |p.1 - 1| ≤ 1 / 2 := (le_max_left _ _).trans hn
      linarith [(abs_le.mp h1).1]
    rw [model2RHS_apply]; dsimp only at hp1 ⊢
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (by linarith)) (by linarith)
  · obtain ⟨ht_pos, ht_le, ht_lt⟩ := acc_ball_pos hδ
    let t := min (δ / 2) (1 / 2)
    refine ⟨(1 - t, z₀), ⟨mem_ball_iff_norm.mpr ?_, ?_⟩, by dsimp [t]; linarith⟩
    · change max |(1 - t) - 1| |z₀ - z₀| < δ
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos, sub_self, abs_zero]
      exact max_lt ht_lt hδ
    · rw [mem_unitSquare_iff]; exact ⟨by linarith, by linarith, hz₀.1, hz₀.2⟩

private lemma locallyLipschitzOn_edge_z (c : ℝ) :
    LocallyLipschitzOn univ (fun z : ℝ ↦ (3 / 2) * z * (1 - z) * c) :=
  locallyLipschitzOn_univ_of_contDiff
    (((contDiff_const.mul (contDiff_id : ContDiff ℝ 1 id)).mul
      (contDiff_const.sub contDiff_id)).mul contDiff_const)

private lemma not_stabIn_edge_z_zero {w Γ₀ x₀ c : ℝ} (hx₀ : x₀ ∈ Icc 0 1) (hc : 0 < c)
    (hedge : ∀ z, model2RHS w Γ₀ (x₀, z) = (0, (3 / 2) * z * (1 - z) * c)) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare (x₀, 0) := by
  refine not_isLyapunovStableIn_edge_z_add (by norm_num : (0 : ℝ) < 1 / 2)
    (locallyLipschitzOn_edge_z c) hedge (fun z hz hz0 ↦ ?_) (fun δ hδ ↦ ?_)
  · have hle : z ≤ 1 / 2 := by
      have h1 : |z - 0| ≤ 1 / 2 := mem_closedBall_iff_norm.mp hz
      linarith [(abs_le.mp h1).2]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hz0) (by linarith)) hc
  · obtain ⟨ht_pos, ht_le, ht_lt⟩ := acc_ball_pos hδ
    let t := min (δ / 2) (1 / 2)
    refine ⟨t, mem_ball_iff_norm.mpr ?_, ?_, ht_pos⟩
    · change |t - 0| < δ; rw [sub_zero, abs_of_pos ht_pos]; exact ht_lt
    · rw [mem_unitSquare_iff]; exact ⟨hx₀.1, hx₀.2, ht_pos.le, by linarith⟩

private lemma not_stabIn_edge_z_one {w Γ₀ x₀ c : ℝ} (hx₀ : x₀ ∈ Icc 0 1) (hc : c < 0)
    (hedge : ∀ z, model2RHS w Γ₀ (x₀, z) = (0, (3 / 2) * z * (1 - z) * c)) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare (x₀, 1) := by
  refine not_isLyapunovStableIn_edge_z_sub (by norm_num : (0 : ℝ) < 1 / 2)
    (locallyLipschitzOn_edge_z c) hedge (fun z hz hz1 ↦ ?_) (fun δ hδ ↦ ?_)
  · have hge : 1 / 2 ≤ z := by
      have h1 : |z - 1| ≤ 1 / 2 := mem_closedBall_iff_norm.mp hz
      linarith [(abs_le.mp h1).1]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) hc
  · obtain ⟨ht_pos, ht_le, ht_lt⟩ := acc_ball_pos hδ
    let t := min (δ / 2) (1 / 2)
    refine ⟨1 - t, mem_ball_iff_norm.mpr ?_, ?_, by dsimp [t]; linarith⟩
    · change |(1 - t) - 1| < δ
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]; exact ht_lt
    · rw [mem_unitSquare_iff]; exact ⟨hx₀.1, hx₀.2, by linarith, by linarith⟩

/-- Table 2 stability for `B₄(0, z_c)` when `w = -1` and `Γ₀ < 3`. -/
theorem model2B₄_isLyapunovStable {Γ₀ : ℝ} (hΓ : Γ₀ < 3) (z : ℝ) :
    ODE.IsLyapunovStable (model2RHS (-1) Γ₀) (model2B₄ z) := by
  let c₁ : ℝ := (3 - Γ₀) / 2
  let C : ℝ := ((3 - Γ₀) / 2) * (|z| + 1 / 2) * (|1 - z| + 1 / 2)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  refine isLyapunovStable_center_x (c₁ := c₁) (C := C) (model2RHS_B₄ rfl Γ₀ z)
    (by norm_num : (0 : ℝ) < 1 / 2) (by dsimp [c₁]; linarith) hC (fun p hp ↦ ?_)
  have hn : ‖p - model2B₄ z‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
  rw [model2B₄_apply] at hn ⊢
  have hp1_le : p.1 ≤ 1 / 2 := by
    have hx1 : |p.1 - 0| ≤ 1 / 2 := (le_max_left _ _).trans hn
    linarith [(abs_le.mp hx1).2]
  have hz1 : |p.2 - z| ≤ 1 / 2 := (le_max_right _ _).trans hn
  refine ⟨⟨(3 - Γ₀) * (1 - p.1), ?_, ?_⟩, ?_⟩
  · rw [model2RHS_apply]; dsimp only; ring
  · dsimp [c₁]; nlinarith
  · rw [model2RHS_apply]
    have h2 : (3 / 2 : ℝ) * p.2 * (1 - p.2) * (1 + -1 * (1 - p.1) - Γ₀ * p.1 / 3) =
        ((3 - Γ₀) / 2) * p.2 * (1 - p.2) * p.1 := by ring
    dsimp only
    rw [h2, sub_zero, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < (3 - Γ₀) / 2)]
    have hmul : ((3 - Γ₀) / 2) * |p.2| * |1 - p.2| ≤ C := by
      dsimp [C]; rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (prod_abs_mul_bound hz1) (by linarith)
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg p.1)

/-- Table 2 instability for `B₄(0, z_c)` in `unitSquare` when `w = -1` and `Γ₀ > 3`. -/
theorem model2B₄_not_isLyapunovStableIn_unitSquare {Γ₀ z : ℝ} (hΓ : 3 < Γ₀) (hz : z ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStableIn (model2RHS (-1) Γ₀) unitSquare (model2B₄ z) := by
  rw [model2B₄_apply]; exact not_stabIn_x_zero_of_sum_pos hz (by linarith)

/-- Table 2 stability for `B₅(1, z_c)` when `Γ₀ = 3` and `w > -1`. -/
theorem model2B₅_isLyapunovStable {w : ℝ} (hw : -1 < w) (z : ℝ) :
    ODE.IsLyapunovStable (model2RHS w 3) (model2B₅ z) := by
  let c₁ : ℝ := (3 / 2) * (1 + w)
  let C : ℝ := ((3 / 2) * (1 + w)) * (|z| + 1 / 2) * (|1 - z| + 1 / 2)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  refine isLyapunovStable_center_x (c₁ := c₁) (C := C) (model2RHS_B₅ w rfl z)
    (by norm_num : (0 : ℝ) < 1 / 2) (by dsimp [c₁]; linarith) hC (fun p hp ↦ ?_)
  have hn : ‖p - model2B₅ z‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
  rw [model2B₅_apply] at hn ⊢
  have hp1_ge : 1 / 2 ≤ p.1 := by
    have hx1 : |p.1 - 1| ≤ 1 / 2 := (le_max_left _ _).trans hn
    linarith [(abs_le.mp hx1).1]
  have hz1 : |p.2 - z| ≤ 1 / 2 := (le_max_right _ _).trans hn
  refine ⟨⟨3 * (1 + w) * p.1, ?_, ?_⟩, ?_⟩
  · rw [model2RHS_apply]; dsimp only; ring
  · dsimp [c₁]; nlinarith
  · rw [model2RHS_apply]
    have h2 : (3 / 2 : ℝ) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - 3 * p.1 / 3) =
        -((3 / 2) * (1 + w) * p.2 * (1 - p.2) * (p.1 - 1)) := by ring
    dsimp only
    rw [h2, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < (3 / 2) * (1 + w))]
    have hmul : (3 / 2) * (1 + w) * |p.2| * |1 - p.2| ≤ C := by
      dsimp [C]
      calc (3 / 2) * (1 + w) * |p.2| * |1 - p.2|
          = ((3 / 2) * (1 + w)) * (|p.2| * |1 - p.2|) := by ring
        _ ≤ ((3 / 2) * (1 + w)) * ((|z| + 1 / 2) * (|1 - z| + 1 / 2)) :=
            mul_le_mul_of_nonneg_left (prod_abs_mul_bound hz1) (by linarith)
        _ = ((3 / 2) * (1 + w)) * (|z| + 1 / 2) * (|1 - z| + 1 / 2) := by ring
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg (p.1 - 1))

/-- Table 2 instability for `B₅(1, z_c)` in `unitSquare` when `Γ₀ = 3` and `w < -1`. -/
theorem model2B₅_not_isLyapunovStableIn_unitSquare {w z : ℝ} (hw : w < -1) (hz : z ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w 3) unitSquare (model2B₅ z) := by
  rw [model2B₅_apply]; exact not_stabIn_x_one_of_sum_neg hz (by linarith)

/-- Table 2 stability for `B₆(x_c, 0)` when `3w + Γ₀ = 0` and `Γ₀ > 3`. -/
theorem model2B₆_isLyapunovStable {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (hΓ : 3 < Γ₀) (x : ℝ) :
    ODE.IsLyapunovStable (model2RHS w Γ₀) (model2B₆ x) := by
  let c₁ : ℝ := (Γ₀ - 3) / 4
  refine isLyapunovStable_center_z (c₁ := c₁) (C := 0) (model2RHS_B₆ h x)
    (by norm_num : (0 : ℝ) < 1 / 2) (by dsimp [c₁]; linarith) le_rfl (fun p hp ↦ ?_)
  have hn : ‖p - model2B₆ x‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
  rw [model2B₆_apply] at hn ⊢
  have hp2_le : p.2 ≤ 1 / 2 := by
    have hz1 : |p.2 - 0| ≤ 1 / 2 := (le_max_right _ _).trans hn
    linarith [(abs_le.mp hz1).2]
  have hΓw : Γ₀ = -3 * w := by linarith
  refine ⟨⟨((Γ₀ - 3) / 2) * (1 - p.2), ?_, ?_⟩, ?_⟩
  · rw [model2RHS_apply, hΓw]; dsimp only; ring
  · dsimp [c₁]; nlinarith
  · rw [model2RHS_apply, h]; simp

/-- Table 2 instability for `B₆(x_c, 0)` in `unitSquare` when `3w + Γ₀ = 0` and `Γ₀ < 3`. -/
theorem model2B₆_not_isLyapunovStableIn_unitSquare {w Γ₀ x : ℝ} (h : 3 * w + Γ₀ = 0)
    (hΓ : Γ₀ < 3) (hx : x ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare (model2B₆ x) := by
  rw [model2B₆_apply]
  refine not_isLyapunovStableIn_chetaev_z_add isOpen_univ (by norm_num : (0 : ℝ) < 1 / 2)
    (subset_univ _) (locallyLipschitzOn_model2RHS w Γ₀) (fun p hp hp2 ↦ ?_) (fun δ hδ ↦ ?_)
  · have hle : p.2 ≤ 1 / 2 := by
      have hn : ‖p - (x, 0)‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
      have h2 : |p.2 - 0| ≤ 1 / 2 := (le_max_right _ _).trans hn
      linarith [(abs_le.mp h2).2]
    have hΓw : Γ₀ = -3 * w := by linarith
    rw [model2RHS_apply, hΓw]; dsimp only at hp2 ⊢
    rw [show (3 / 2 : ℝ) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - -3 * w * p.1 / 3) =
        ((3 - Γ₀) / 2) * p.2 * (1 - p.2) by rw [hΓw]; ring]
    exact mul_pos (mul_pos (by linarith) hp2) (by linarith)
  · obtain ⟨ht_pos, ht_le, ht_lt⟩ := acc_ball_pos hδ
    let t := min (δ / 2) (1 / 2)
    refine ⟨(x, t), ⟨mem_ball_iff_norm.mpr ?_, ?_⟩, ht_pos⟩
    · change max |x - x| |t - 0| < δ
      rw [sub_self, abs_zero, sub_zero, abs_of_pos ht_pos]; exact max_lt hδ ht_lt
    · rw [mem_unitSquare_iff]; exact ⟨hx.1, hx.2, ht_pos.le, by linarith⟩

/-- Table 2 stability for `B₇(x_c, 1)` when `3w + Γ₀ = 0` and `Γ₀ < 3`. -/
theorem model2B₇_isLyapunovStable {w Γ₀ : ℝ} (h : 3 * w + Γ₀ = 0) (hΓ : Γ₀ < 3) (x : ℝ) :
    ODE.IsLyapunovStable (model2RHS w Γ₀) (model2B₇ x) := by
  let c₁ : ℝ := (3 - Γ₀) / 4
  refine isLyapunovStable_center_z (c₁ := c₁) (C := 0) (model2RHS_B₇ h x)
    (by norm_num : (0 : ℝ) < 1 / 2) (by dsimp [c₁]; linarith) le_rfl (fun p hp ↦ ?_)
  have hn : ‖p - model2B₇ x‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
  rw [model2B₇_apply] at hn ⊢
  have hp2_ge : 1 / 2 ≤ p.2 := by
    have hz1 : |p.2 - 1| ≤ 1 / 2 := (le_max_right _ _).trans hn
    linarith [(abs_le.mp hz1).1]
  have hΓw : Γ₀ = -3 * w := by linarith
  refine ⟨⟨((3 - Γ₀) / 2) * p.2, ?_, ?_⟩, ?_⟩
  · rw [model2RHS_apply, hΓw]; dsimp only; ring
  · dsimp [c₁]; nlinarith
  · rw [model2RHS_apply, h]; simp

/-- Table 2 instability for `B₇(x_c, 1)` in `unitSquare` when `3w + Γ₀ = 0` and `Γ₀ > 3`. -/
theorem model2B₇_not_isLyapunovStableIn_unitSquare {w Γ₀ x : ℝ} (h : 3 * w + Γ₀ = 0)
    (hΓ : 3 < Γ₀) (hx : x ∈ Icc 0 1) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare (model2B₇ x) := by
  rw [model2B₇_apply]
  refine not_isLyapunovStableIn_chetaev_z_sub isOpen_univ (by norm_num : (0 : ℝ) < 1 / 2)
    (subset_univ _) (locallyLipschitzOn_model2RHS w Γ₀) (fun p hp hp2 ↦ ?_) (fun δ hδ ↦ ?_)
  · have hge : 1 / 2 ≤ p.2 := by
      have hn : ‖p - (x, 1)‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hp
      have h2 : |p.2 - 1| ≤ 1 / 2 := (le_max_right _ _).trans hn
      linarith [(abs_le.mp h2).1]
    have hΓw : Γ₀ = -3 * w := by linarith
    rw [model2RHS_apply, hΓw]; dsimp only at hp2 ⊢
    rw [show (3 / 2 : ℝ) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - -3 * w * p.1 / 3) =
        ((3 - Γ₀) / 2) * p.2 * (1 - p.2) by rw [hΓw]; ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
  · obtain ⟨ht_pos, ht_le, ht_lt⟩ := acc_ball_pos hδ
    let t := min (δ / 2) (1 / 2)
    refine ⟨(x, 1 - t), ⟨mem_ball_iff_norm.mpr ?_, ?_⟩, by dsimp [t]; linarith⟩
    · change max |x - x| |(1 - t) - 1| < δ
      rw [sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
      exact max_lt hδ ht_lt
    · rw [mem_unitSquare_iff]; exact ⟨hx.1, hx.2, by linarith, by linarith⟩

/-- Table 2 stability for `B₈(x_c, z_c)` when `w = -1` and `Γ₀ = 3`. -/
theorem model2B₈_isLyapunovStable (x z : ℝ) :
    ODE.IsLyapunovStable (model2RHS (-1) 3) (model2B₈ x z) :=
  model2B₈_isLyapunovStable_aux (model2B₈ x z)

private lemma stabIn_unitSquare_iff_of {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {P Q : Prop}
    (hp : p ∈ unitSquare) (hstab : P ∧ Q → ODE.IsLyapunovStable f p)
    (hunstab : ¬ P ∨ ¬ Q → ¬ ODE.IsLyapunovStableIn f unitSquare p) :
    ODE.IsLyapunovStableIn f unitSquare p ↔ P ∧ Q := by
  refine ⟨fun h ↦ ?_, fun hPQ ↦ (ODE.isLyapunovStableIn_univ_iff.mpr (hstab hPQ)).mono_set
    (subset_univ _) hp⟩
  by_contra hnot; rw [not_and_or] at hnot; exact hunstab hnot h

theorem model2B₀_isLocallyAsymptoticallyStable {w Γ₀ : ℝ}
    (hsum : 3 * w + Γ₀ < 0) (hw : w < -1) :
    ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₀ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model2RHS_B₀ w Γ₀)
    (model2_jacobian_B₀ w Γ₀).1 (Or.inl rfl) (by dsimp; exact hsum) (by dsimp; linarith)

theorem model2B₀_isLyapunovStable {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ ≤ 0) (hw : w ≤ -1) :
    ODE.IsLyapunovStable (model2RHS w Γ₀) model2B₀ := by
  rcases hsum.lt_or_eq with hlt | heq
  · rcases hw.lt_or_eq with hwlt | rfl
    · exact (model2B₀_isLocallyAsymptoticallyStable hlt hwlt).isLyapunovStable
    · rw [model2B₀_def, ← model2B₄_apply 0]; exact model2B₄_isLyapunovStable (by linarith) 0
  · rcases hw.lt_or_eq with hwlt | rfl
    · rw [model2B₀_def, ← model2B₆_apply 0]; exact model2B₆_isLyapunovStable heq (by linarith) 0
    · have hΓ : Γ₀ = 3 := by linarith
      subst hΓ; exact model2B₈_isLyapunovStable_aux model2B₀

theorem model2B₀_not_isLyapunovStableIn_unitSquare {w Γ₀ : ℝ}
    (h : 0 < 3 * w + Γ₀ ∨ -1 < w) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₀ := by
  rw [model2B₀_def]
  rcases h with hsum | hw
  · exact not_stabIn_x_zero_of_sum_pos ⟨le_rfl, by norm_num⟩ hsum
  · exact not_stabIn_edge_z_zero (c := 1 + w) ⟨le_rfl, by norm_num⟩ (by linarith)
      (fun z ↦ by rw [model2RHS_apply]; exact Prod.ext (by dsimp; ring) (by dsimp; ring))

theorem model2B₀_isLyapunovStableIn_unitSquare_iff (w Γ₀ : ℝ) :
    ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₀ ↔
      3 * w + Γ₀ ≤ 0 ∧ w ≤ -1 :=
  stabIn_unitSquare_iff_of (by rw [model2B₀_def, mem_unitSquare_iff]; norm_num)
    (fun ⟨h1, h2⟩ ↦ model2B₀_isLyapunovStable h1 h2)
    (fun h ↦ model2B₀_not_isLyapunovStableIn_unitSquare (h.imp not_le.mp not_le.mp))

theorem model2B₁_isLocallyAsymptoticallyStable {w Γ₀ : ℝ}
    (hsum : 0 < 3 * w + Γ₀) (hΓ : 3 < Γ₀) :
    ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₁ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model2RHS_B₁ w Γ₀)
    (model2_jacobian_B₁ w Γ₀).1 (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith)

theorem model2B₁_isLyapunovStable {w Γ₀ : ℝ} (hsum : 0 ≤ 3 * w + Γ₀) (hΓ : 3 ≤ Γ₀) :
    ODE.IsLyapunovStable (model2RHS w Γ₀) model2B₁ := by
  rcases hsum.lt_or_eq with hgt | heq
  · rcases hΓ.lt_or_eq with hΓgt | hΓeq
    · exact (model2B₁_isLocallyAsymptoticallyStable hgt hΓgt).isLyapunovStable
    · subst hΓeq; rw [model2B₁_def, ← model2B₅_apply 0]
      exact model2B₅_isLyapunovStable (by linarith) 0
  · rcases hΓ.lt_or_eq with hΓgt | hΓeq
    · rw [model2B₁_def, ← model2B₆_apply 1]; exact model2B₆_isLyapunovStable heq.symm hΓgt 1
    · have hw : w = -1 := by linarith
      subst hw hΓeq; exact model2B₈_isLyapunovStable_aux model2B₁

theorem model2B₁_not_isLyapunovStableIn_unitSquare {w Γ₀ : ℝ}
    (h : 3 * w + Γ₀ < 0 ∨ Γ₀ < 3) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₁ := by
  rw [model2B₁_def]
  rcases h with hsum | hΓ
  · exact not_stabIn_x_one_of_sum_neg ⟨le_rfl, by norm_num⟩ hsum
  · exact not_stabIn_edge_z_zero (c := 1 - Γ₀ / 3) ⟨by norm_num, le_rfl⟩ (by linarith)
      (fun z ↦ by rw [model2RHS_apply]; exact Prod.ext (by dsimp; ring) (by dsimp; ring))

theorem model2B₁_isLyapunovStableIn_unitSquare_iff (w Γ₀ : ℝ) :
    ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₁ ↔
      0 ≤ 3 * w + Γ₀ ∧ 3 ≤ Γ₀ :=
  stabIn_unitSquare_iff_of (by rw [model2B₁_def, mem_unitSquare_iff]; norm_num)
    (fun ⟨h1, h2⟩ ↦ model2B₁_isLyapunovStable h1 h2)
    (fun h ↦ model2B₁_not_isLyapunovStableIn_unitSquare (h.imp not_le.mp not_le.mp))

theorem model2B₂_isLocallyAsymptoticallyStable {w Γ₀ : ℝ}
    (hsum : 3 * w + Γ₀ < 0) (hw : -1 < w) :
    ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₂ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model2RHS_B₂ w Γ₀)
    (model2_jacobian_B₂ w Γ₀).1 (Or.inl rfl) (by dsimp; exact hsum) (by dsimp; linarith)

theorem model2B₂_isLyapunovStable {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ ≤ 0) (hw : -1 ≤ w) :
    ODE.IsLyapunovStable (model2RHS w Γ₀) model2B₂ := by
  rcases hsum.lt_or_eq with hlt | heq
  · rcases hw.lt_or_eq with hwgt | hweq
    · exact (model2B₂_isLocallyAsymptoticallyStable hlt hwgt).isLyapunovStable
    · rw [← hweq, model2B₂_def, ← model2B₄_apply 1]
      exact model2B₄_isLyapunovStable (by linarith) 1
  · rcases hw.lt_or_eq with hwgt | hweq
    · rw [model2B₂_def, ← model2B₇_apply 0]; exact model2B₇_isLyapunovStable heq (by linarith) 0
    · have hΓ : Γ₀ = 3 := by linarith
      rw [← hweq, hΓ]; exact model2B₈_isLyapunovStable_aux model2B₂

theorem model2B₂_not_isLyapunovStableIn_unitSquare {w Γ₀ : ℝ}
    (h : 0 < 3 * w + Γ₀ ∨ w < -1) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₂ := by
  rw [model2B₂_def]
  rcases h with hsum | hw
  · exact not_stabIn_x_zero_of_sum_pos ⟨by norm_num, le_rfl⟩ hsum
  · exact not_stabIn_edge_z_one (c := 1 + w) ⟨le_rfl, by norm_num⟩ (by linarith)
      (fun z ↦ by rw [model2RHS_apply]; exact Prod.ext (by dsimp; ring) (by dsimp; ring))

theorem model2B₂_isLyapunovStableIn_unitSquare_iff (w Γ₀ : ℝ) :
    ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₂ ↔
      3 * w + Γ₀ ≤ 0 ∧ -1 ≤ w :=
  stabIn_unitSquare_iff_of (by rw [model2B₂_def, mem_unitSquare_iff]; norm_num)
    (fun ⟨h1, h2⟩ ↦ model2B₂_isLyapunovStable h1 h2)
    (fun h ↦ model2B₂_not_isLyapunovStableIn_unitSquare (h.imp not_le.mp not_le.mp))

theorem model2B₃_isLocallyAsymptoticallyStable {w Γ₀ : ℝ}
    (hsum : 0 < 3 * w + Γ₀) (hΓ : Γ₀ < 3) :
    ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₃ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model2RHS_B₃ w Γ₀)
    (model2_jacobian_B₃ w Γ₀).1 (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith)

theorem model2B₃_isLyapunovStable {w Γ₀ : ℝ} (hsum : 0 ≤ 3 * w + Γ₀) (hΓ : Γ₀ ≤ 3) :
    ODE.IsLyapunovStable (model2RHS w Γ₀) model2B₃ := by
  rcases hsum.lt_or_eq with hgt | heq
  · rcases hΓ.lt_or_eq with hΓlt | hΓeq
    · exact (model2B₃_isLocallyAsymptoticallyStable hgt hΓlt).isLyapunovStable
    · subst hΓeq; rw [model2B₃_def, ← model2B₅_apply 1]
      exact model2B₅_isLyapunovStable (by linarith) 1
  · rcases hΓ.lt_or_eq with hΓlt | hΓeq
    · rw [model2B₃_def, ← model2B₇_apply 1]; exact model2B₇_isLyapunovStable heq.symm hΓlt 1
    · have hw : w = -1 := by linarith
      subst hw hΓeq; exact model2B₈_isLyapunovStable_aux model2B₃

theorem model2B₃_not_isLyapunovStableIn_unitSquare {w Γ₀ : ℝ}
    (h : 3 * w + Γ₀ < 0 ∨ 3 < Γ₀) :
    ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₃ := by
  rw [model2B₃_def]
  rcases h with hsum | hΓ
  · exact not_stabIn_x_one_of_sum_neg ⟨by norm_num, le_rfl⟩ hsum
  · exact not_stabIn_edge_z_one (c := 1 - Γ₀ / 3) ⟨by norm_num, le_rfl⟩ (by linarith)
      (fun z ↦ by rw [model2RHS_apply]; exact Prod.ext (by dsimp; ring) (by dsimp; ring))

theorem model2B₃_isLyapunovStableIn_unitSquare_iff (w Γ₀ : ℝ) :
    ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₃ ↔
      0 ≤ 3 * w + Γ₀ ∧ Γ₀ ≤ 3 :=
  stabIn_unitSquare_iff_of (by rw [model2B₃_def, mem_unitSquare_iff]; norm_num)
    (fun ⟨h1, h2⟩ ↦ model2B₃_isLyapunovStable h1 h2)
    (fun h ↦ model2B₃_not_isLyapunovStableIn_unitSquare (h.imp not_le.mp not_le.mp))

/-! ### 5. Global Phase-Space Dynamics and Exact Conserved Integrals -/

private lemma hasDerivWithinAt_fst_model2 {w Γ₀ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ (γ u).1) ((3 * w + Γ₀) * (γ t).1 * (1 - (γ t).1)) (Ici t) t := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ.hasDerivWithinAt_Ici ht)
  simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, model2RHS_apply] using hd

private lemma hasDerivWithinAt_snd_model2 {w Γ₀ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ (γ u).2)
      ((3 / 2) * (γ t).2 * (1 - (γ t).2) * (1 + w * (1 - (γ t).1) - Γ₀ * (γ t).1 / 3))
      (Ici t) t := by
  have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ.hasDerivWithinAt_Ici ht)
  simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, model2RHS_apply] using hd

private lemma hasDerivAt_fst_model2 {w Γ₀ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ (γ u).1) ((3 * w + Γ₀) * (γ t).1 * (1 - (γ t).1)) t := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt ht)
  simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, model2RHS_apply] using hd

private lemma hasDerivAt_snd_model2 {w Γ₀ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ (γ u).2)
      ((3 / 2) * (γ t).2 * (1 - (γ t).2) * (1 + w * (1 - (γ t).1) - Γ₀ * (γ t).1 / 3)) t := by
  have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt ht)
  simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, model2RHS_apply] using hd

private lemma interior_mem_of_global_model2 {w Γ₀ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ)
    {t : ℝ} (ht : 0 ≤ t) : γ t ∈ interiorUnitSquare := by
  have hγ' : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ (γ 0) γ := by rwa [hγ.apply_zero]
  exact interiorUnitSquare_positivelyInvariant_model2RHS w Γ₀ γ hγ' (by rwa [hγ.apply_zero]) t ht

private lemma strictMonoOn_Ici_of_hasDerivAt_pos {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t) (hg_pos : ∀ t > 0, 0 < g' t) :
    StrictMonoOn g (Ici 0) := by
  intro a ha b hb hab
  have hc : ContinuousOn g (Icc a b) :=
    hg_cont.mono fun _ hx ↦ mem_Ici.mpr ((mem_Ici.mp ha).trans hx.1)
  have hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s := fun s hs ↦
    hg_deriv s (lt_of_le_of_lt (mem_Ici.mp ha) hs.1)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hab hc hd
  have hpos : 0 < g' c := hg_pos c (lt_of_le_of_lt (mem_Ici.mp ha) hc_mem.1)
  have hnum : 0 < (g b - g a) / (b - a) := hc_eq ▸ hpos
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hnum]

private lemma strictAntiOn_Ici_of_hasDerivAt_neg {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t) (hg_neg : ∀ t > 0, g' t < 0) :
    StrictAntiOn g (Ici 0) := by
  have hmono := strictMonoOn_Ici_of_hasDerivAt_pos (g := fun t ↦ -g t) (g' := fun t ↦ -g' t)
    hg_cont.neg (fun t ht ↦ (hg_deriv t ht).neg) (fun t ht ↦ neg_pos.mpr (hg_neg t ht))
  intro a ha b hb hab; linarith [hmono ha hb hab]

private lemma const_of_hasDerivWithinAt_zero_Ici {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ t ≥ 0, HasDerivWithinAt g 0 (Ici t) t) :
    ∀ t ≥ 0, g t = g 0 := by
  intro t ht
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V' := fun _ ↦ 0) hg_cont hg_deriv
    (lam := 0) (fun s _ ↦ by simp) ht
  have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun t ↦ -g t) (V' := fun _ ↦ 0)
    hg_cont.neg (fun s hs ↦ (hg_deriv s hs).neg.congr_deriv (by simp)) (lam := 0)
    (fun s _ ↦ by simp) ht
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1 h2
  linarith

private lemma tendsto_limit_of_conserved_ratio {z y : ℝ → ℝ} {z₀ y₀ C₀ : ℝ}
    (hz_lt1 : ∀ t ≥ 0, z t < 1) (hy_pos : ∀ t ≥ 0, 0 < y t)
    (hy0_pos : 0 < y₀) (hy0_lt1 : y₀ < 1) (hz0_pos : 0 < z₀) (hz0_lt1 : z₀ < 1)
    (hC₀ : C₀ = (z₀ / (1 - z₀)) / Real.sqrt y₀)
    (hinv : ∀ t ≥ 0, (z t / (1 - z t)) / Real.sqrt (y t) = C₀)
    (hy_lim : Tendsto y atTop (𝓝 1)) :
    let z_inf : ℝ := C₀ / (1 + C₀)
    z_inf ∈ Ioo 0 1 ∧ z₀ < z_inf ∧ Tendsto z atTop (𝓝 z_inf) := by
  intro z_inf
  have hC₀_pos : 0 < C₀ := by
    rw [hC₀]; exact div_pos (div_pos hz0_pos (by linarith)) (Real.sqrt_pos.mpr hy0_pos)
  have hz_inf_mem : z_inf ∈ Ioo 0 1 := by
    dsimp [z_inf]
    exact ⟨div_pos hC₀_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hz0_lt : z₀ < z_inf := by
    have hsq_lt : Real.sqrt y₀ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hy0_lt1
    have hratio : z₀ / (1 - z₀) < C₀ := by
      rw [hC₀, lt_div_iff₀ (Real.sqrt_pos.mpr hy0_pos)]
      exact mul_lt_of_lt_one_right (div_pos hz0_pos (by linarith)) hsq_lt
    dsimp [z_inf]; rw [lt_div_iff₀ (by linarith)]
    have hmul : z₀ < C₀ * (1 - z₀) := by rwa [div_lt_iff₀ (by linarith : 0 < 1 - z₀)] at hratio
    linarith
  have hz_eq : ∀ t ≥ 0, z t = (C₀ * Real.sqrt (y t)) / (1 + C₀ * Real.sqrt (y t)) := by
    intro t ht
    have hrt_pos : 0 < Real.sqrt (y t) := Real.sqrt_pos.mpr (hy_pos t ht)
    have h1z_ne : 1 - z t ≠ 0 := by linarith [hz_lt1 t ht]
    have hden_pos : 0 < 1 + C₀ * Real.sqrt (y t) := by positivity
    have hratio : z t / (1 - z t) = C₀ * Real.sqrt (y t) :=
      (div_eq_iff hrt_pos.ne').mp (hinv t ht)
    have hcross : z t = C₀ * Real.sqrt (y t) * (1 - z t) := (div_eq_iff h1z_ne).mp hratio
    rw [eq_div_iff hden_pos.ne']; linarith
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (y t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hy_lim
  have hz_lim : Tendsto z atTop (𝓝 z_inf) := by
    have hnum : Tendsto (fun t ↦ C₀ * Real.sqrt (y t)) atTop (𝓝 C₀) := by
      simpa only [mul_one] using tendsto_const_nhds.mul hsqrt_lim
    have hden : Tendsto (fun t ↦ 1 + C₀ * Real.sqrt (y t)) atTop (𝓝 (1 + C₀)) :=
      tendsto_const_nhds.add hnum
    have hfrac : Tendsto (fun t ↦ (C₀ * Real.sqrt (y t)) / (1 + C₀ * Real.sqrt (y t)))
        atTop (𝓝 z_inf) := hnum.div hden (by linarith)
    refine hfrac.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hz_eq t ht).symm
  exact ⟨hz_inf_mem, hz0_lt, hz_lim⟩

/-- Case `3w + Γ₀ < 0`: `x(t)` is strictly decreasing on `[0, ∞)` and converges to `0`. -/
theorem tendsto_fst_zero_of_model2_neg {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ < 0) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    StrictAntiOn (fun t ↦ (γ t).1) (Ici 0) ∧ Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
  have hmem : ∀ t ≥ 0, γ t ∈ interiorUnitSquare := fun _ ht ↦
    interior_mem_of_global_model2 hp₀ hγ ht
  refine ⟨?_, ?_⟩
  · refine strictAntiOn_Ici_of_hasDerivAt_neg (continuous_fst.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ hasDerivAt_fst_model2 hγ ht)
      (fun t ht ↦ by
        obtain ⟨hx0, hx1, _, _⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht.le)
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsum hx0) (by linarith))
  · refine tendsto_zero_of_logistic_le (c := -(3 * w + Γ₀)) (by linarith)
      (by rw [hγ.apply_zero]; exact (mem_interiorUnitSquare_iff.mp hp₀).2.1)
      (fun t ht ↦ let h := mem_interiorUnitSquare_iff.mp (hmem t ht); ⟨h.1.le, h.2.1.le⟩)
      (continuous_fst.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ hasDerivWithinAt_fst_model2 hγ ht) (fun t ht ↦ by ring_nf; rfl)

private lemma tendsto_snd_zero_of_model2 {w Γ₀ : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ)
    {err : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (herr_eq : ∀ t ≥ 0, (3 / 2 : ℝ) * (γ t).2 * (1 - (γ t).2) *
        (1 + w * (1 - (γ t).1) - Γ₀ * (γ t).1 / 3) =
      (γ t).2 * (1 - (γ t).2) * (-c + err t))
    (herr_lim : Tendsto err atTop (𝓝 0)) :
    Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) :=
  tendsto_zero_of_logistic_affine_le hc
    (fun _ ht ↦ (mem_interiorUnitSquare_iff.mp
      (interior_mem_of_global_model2 hp₀ hγ ht)).2.2.1.le)
    (fun _ ht ↦ (mem_interiorUnitSquare_iff.mp
      (interior_mem_of_global_model2 hp₀ hγ ht)).2.2.2)
    (continuous_snd.comp_continuousOn hγ.continuousOn)
    (fun _ ht ↦ hasDerivWithinAt_snd_model2 hγ ht) (fun t ht ↦ (herr_eq t ht).le) herr_lim

private lemma tendsto_snd_one_of_model2 {w Γ₀ : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ)
    {err : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (herr_eq : ∀ t ≥ 0, (3 / 2 : ℝ) * (γ t).2 * (1 - (γ t).2) *
        (1 + w * (1 - (γ t).1) - Γ₀ * (γ t).1 / 3) =
      (γ t).2 * (1 - (γ t).2) * (c + err t))
    (herr_lim : Tendsto err atTop (𝓝 0)) :
    Tendsto (fun t ↦ (γ t).2) atTop (𝓝 1) :=
  tendsto_one_of_logistic_affine_ge hc
    (fun _ ht ↦ (mem_interiorUnitSquare_iff.mp
      (interior_mem_of_global_model2 hp₀ hγ ht)).2.2.1)
    (fun _ ht ↦ (mem_interiorUnitSquare_iff.mp
      (interior_mem_of_global_model2 hp₀ hγ ht)).2.2.2.le)
    (continuous_snd.comp_continuousOn hγ.continuousOn)
    (fun _ ht ↦ hasDerivWithinAt_snd_model2 hγ ht) (fun t ht ↦ (herr_eq t ht).ge) herr_lim

/-- Case `3w + Γ₀ < 0` and `w < -1`: `B₀(0, 0)` attracts all solutions in `interiorUnitSquare`. -/
theorem model2_globalAttractor_B₀ {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ < 0) (hw : w < -1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model2B₀) := by
  have hx_lim := (tendsto_fst_zero_of_model2_neg hsum hp₀ hγ).2
  have hz_lim := tendsto_snd_zero_of_model2 hp₀ hγ
    (err := fun t ↦ -((3 * w + Γ₀) / 2) * (γ t).1) (c := -(3 / 2) * (1 + w)) (by linarith)
    (fun t _ ↦ by ring) (by simpa only [mul_zero] using tendsto_const_nhds.mul hx_lim)
  rw [model2B₀_def]; exact hx_lim.prodMk_nhds hz_lim

/-- Case `3w + Γ₀ < 0` and `-1 < w`: `B₂(0, 1)` attracts all solutions in `interiorUnitSquare`. -/
theorem model2_globalAttractor_B₂ {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ < 0) (hw : -1 < w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model2B₂) := by
  have hx_lim := (tendsto_fst_zero_of_model2_neg hsum hp₀ hγ).2
  have hz_lim := tendsto_snd_one_of_model2 hp₀ hγ
    (err := fun t ↦ -((3 * w + Γ₀) / 2) * (γ t).1) (c := (3 / 2) * (1 + w)) (by linarith)
    (fun t _ ↦ by ring) (by simpa only [mul_zero] using tendsto_const_nhds.mul hx_lim)
  rw [model2B₂_def]; exact hx_lim.prodMk_nhds hz_lim

private lemma converge_of_sq_ratio_const {γ : ℝ → ℝ × ℝ} {y : ℝ → ℝ} {p₀ : ℝ × ℝ} {y₀ : ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) (hγ0 : γ 0 = p₀)
    (hz_cont : ContinuousOn (fun t ↦ (γ t).2) (Ici 0))
    (hy_cont : ContinuousOn y (Ici 0)) (hy0_eq : y 0 = y₀) (hy0_mem : y₀ ∈ Ioo 0 1)
    (hz_mem : ∀ t ≥ 0, (γ t).2 ∈ Ioo 0 1) (hy_pos : ∀ t ≥ 0, 0 < y t)
    (hJ_deriv : ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ ((γ s).2 / (1 - (γ s).2)) ^ 2 / y s) 0 (Ici t) t)
    (hy_lim : Tendsto y atTop (𝓝 1)) :
    let C₀ : ℝ := (p₀.2 / (1 - p₀.2)) / Real.sqrt y₀
    let z_inf : ℝ := C₀ / (1 + C₀)
    (∀ t ≥ 0, ((γ t).2 / (1 - (γ t).2)) / Real.sqrt (y t) = C₀) ∧
      z_inf ∈ Ioo 0 1 ∧ p₀.2 < z_inf ∧ Tendsto (fun t ↦ (γ t).2) atTop (𝓝 z_inf) := by
  intro C₀ z_inf
  let J : ℝ → ℝ := fun t ↦ ((γ t).2 / (1 - (γ t).2)) ^ 2 / y t
  have h1z_cont : ContinuousOn (fun t ↦ 1 - (γ t).2) (Ici 0) := continuousOn_const.sub hz_cont
  have hJ_cont : ContinuousOn J (Ici 0) :=
    ((hz_cont.div h1z_cont fun t ht ↦ by linarith [(hz_mem t ht).2]).pow 2).div hy_cont
      fun t ht ↦ (hy_pos t ht).ne'
  have hJ_const : ∀ t ≥ 0, J t = J 0 := const_of_hasDerivWithinAt_zero_Ici hJ_cont hJ_deriv
  obtain ⟨_, _, hz00, hz10⟩ := mem_interiorUnitSquare_iff.mp hp₀
  have hI_const : ∀ t ≥ 0, ((γ t).2 / (1 - (γ t).2)) / Real.sqrt (y t) = C₀ := by
    intro t ht
    obtain ⟨hz0, _⟩ := hz_mem t ht
    have hl_pos : 0 < ((γ t).2 / (1 - (γ t).2)) / Real.sqrt (y t) :=
      div_pos (div_pos hz0 (by linarith)) (Real.sqrt_pos.mpr (hy_pos t ht))
    have hr_pos : 0 < C₀ :=
      div_pos (div_pos hz00 (by linarith)) (Real.sqrt_pos.mpr hy0_mem.1)
    have hsq : (((γ t).2 / (1 - (γ t).2)) / Real.sqrt (y t)) ^ 2 = C₀ ^ 2 := by
      dsimp [C₀]
      rw [div_pow, Real.sq_sqrt (hy_pos t ht).le]
      symm; rw [div_pow, Real.sq_sqrt hy0_mem.1.le]
      have hJt := hJ_const t ht; dsimp [J] at hJt; rw [hγ0, hy0_eq] at hJt; exact hJt.symm
    exact (sq_eq_sq₀ hl_pos.le hr_pos.le).mp hsq
  have hrest := tendsto_limit_of_conserved_ratio (fun t ht ↦ (hz_mem t ht).2) hy_pos
    hy0_mem.1 hy0_mem.2 hz00 hz10 rfl hI_const hy_lim
  exact ⟨hI_const, hrest⟩

/-- Case `w = -1` and `Γ₀ < 3` (`3w + Γ₀ < 0`): on `interiorUnitSquare`, `z` is strictly
increasing, `(z / (1 - z)) / √(1 - x)` is an exact conserved first integral, and trajectories
converge to `(0, z_∞)` on the critical line `B₄`. -/
theorem model2_converge_B₄_of_w_eq_neg_one {Γ₀ : ℝ} (hΓ : Γ₀ < 3)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS (-1) Γ₀) univ p₀ γ) :
    let C₀ : ℝ := (p₀.2 / (1 - p₀.2)) / Real.sqrt (1 - p₀.1)
    let z_inf : ℝ := C₀ / (1 + C₀)
    StrictMonoOn (fun t ↦ (γ t).2) (Ici 0) ∧
    (∀ t ≥ 0, ((γ t).2 / (1 - (γ t).2)) / Real.sqrt (1 - (γ t).1) = C₀) ∧
    z_inf ∈ Ioo 0 1 ∧ p₀.2 < z_inf ∧ Tendsto γ atTop (𝓝 (model2B₄ z_inf)) := by
  intro C₀ z_inf
  have hx_lim := (tendsto_fst_zero_of_model2_neg (by linarith) hp₀ hγ).2
  have hmem : ∀ t ≥ 0, γ t ∈ interiorUnitSquare := fun _ ht ↦
    interior_mem_of_global_model2 hp₀ hγ ht
  have hx_cont : ContinuousOn (fun t ↦ (γ t).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hγ.continuousOn
  have hz_cont : ContinuousOn (fun t ↦ (γ t).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hγ.continuousOn
  have hz_mono : StrictMonoOn (fun t ↦ (γ t).2) (Ici 0) := by
    refine strictMonoOn_Ici_of_hasDerivAt_pos hz_cont (fun t ht ↦ hasDerivAt_snd_model2 hγ ht) ?_
    intro t ht
    obtain ⟨hx0, _, hz0, hz1⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht.le)
    rw [show (3 / 2 : ℝ) * (γ t).2 * (1 - (γ t).2) * (1 + -1 * (1 - (γ t).1) - Γ₀ * (γ t).1 / 3) =
        ((3 - Γ₀) / 2) * (γ t).1 * (γ t).2 * (1 - (γ t).2) by ring]
    exact mul_pos (mul_pos (mul_pos (by linarith) hx0) hz0) (by linarith)
  have hJ_deriv : ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ ((γ s).2 / (1 - (γ s).2)) ^ 2 / (1 - (γ s).1)) 0 (Ici t) t := by
    intro t ht
    obtain ⟨_, hx1, _, hz1⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht)
    have h1z_ne : 1 - (γ t).2 ≠ 0 := by linarith
    have h1x_ne : 1 - (γ t).1 ≠ 0 := by linarith
    have hu_d : HasDerivWithinAt (fun s ↦ (γ s).2 / (1 - (γ s).2))
        (((3 - Γ₀) / 2) * (γ t).1 * ((γ t).2 / (1 - (γ t).2))) (Ici t) t := by
      have hz_d := hasDerivWithinAt_snd_model2 hγ ht
      refine (hz_d.fun_div (hz_d.const_sub 1) h1z_ne).congr_deriv ?_; field_simp [h1z_ne]; ring
    have husq_d : HasDerivWithinAt (fun s ↦ ((γ s).2 / (1 - (γ s).2)) ^ 2)
        ((3 - Γ₀) * (γ t).1 * ((γ t).2 / (1 - (γ t).2)) ^ 2) (Ici t) t := by
      simpa only [sq] using (hu_d.fun_mul hu_d).congr_deriv (by ring)
    have h1x_d : HasDerivWithinAt (fun s ↦ 1 - (γ s).1)
        ((3 - Γ₀) * (γ t).1 * (1 - (γ t).1)) (Ici t) t :=
      ((hasDerivWithinAt_fst_model2 hγ ht).const_sub 1).congr_deriv (by ring)
    refine (husq_d.fun_div h1x_d h1x_ne).congr_deriv ?_; field_simp [h1x_ne, h1z_ne]; ring
  obtain ⟨hx00, hx10, _, _⟩ := mem_interiorUnitSquare_iff.mp hp₀
  have h1x_cont : ContinuousOn (fun t ↦ 1 - (γ t).1) (Ici 0) := continuousOn_const.sub hx_cont
  have h1x_lim : Tendsto (fun t ↦ 1 - (γ t).1) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hx_lim
  obtain ⟨hI_const, hz_inf_mem, hz0_lt, hz_lim⟩ := converge_of_sq_ratio_const
    (y := fun t ↦ 1 - (γ t).1) (y₀ := 1 - p₀.1) hp₀ hγ.apply_zero hz_cont h1x_cont
    (by simp [hγ.apply_zero]) ⟨by linarith, by linarith⟩
    (fun t ht ↦ ⟨(mem_interiorUnitSquare_iff.mp (hmem t ht)).2.2.1,
      (mem_interiorUnitSquare_iff.mp (hmem t ht)).2.2.2⟩)
    (fun t ht ↦ by linarith [(mem_interiorUnitSquare_iff.mp (hmem t ht)).2.1]) hJ_deriv h1x_lim
  refine ⟨hz_mono, hI_const, hz_inf_mem, hz0_lt, ?_⟩
  rw [model2B₄_apply]; exact hx_lim.prodMk_nhds hz_lim

private lemma tendsto_model2Decel_lt_zero {w Γ₀ x_lim q_lim : ℝ} {γ : ℝ → ℝ × ℝ}
    (hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 x_lim))
    (hq_eq : (1 + 3 * w * (1 - x_lim) - Γ₀ * x_lim) / 2 = q_lim) (hq_neg : q_lim < 0) :
    Tendsto (fun t ↦ model2Decel w Γ₀ (γ t).1) atTop (𝓝 q_lim) ∧
      ∃ T ≥ 0, ∀ t ≥ T, model2Decel w Γ₀ (γ t).1 < 0 := by
  have hlim : Tendsto (fun t ↦ model2Decel w Γ₀ (γ t).1) atTop (𝓝 q_lim) := by
    have h1 : Tendsto (fun t ↦ (1 + 3 * w * (1 - (γ t).1) - Γ₀ * (γ t).1) / 2)
        atTop (𝓝 ((1 + 3 * w * (1 - x_lim) - Γ₀ * x_lim) / 2)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hx_lim))).sub
        (tendsto_const_nhds.mul hx_lim)).div_const 2
    rw [hq_eq] at h1; simpa [model2Decel_apply] using h1
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (-q_lim) (by linarith)
  refine ⟨hlim, max T 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hdist := hT t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, abs_lt] at hdist; linarith

/-- Decelerating-to-accelerating cosmological transition when
`3w + Γ₀ < 0`, `w < -1/3`, `Γ₀ < 1`. -/
theorem model2_decel_to_accel_transition {w Γ₀ : ℝ}
    (hsum : 3 * w + Γ₀ < 0) (hw : w < -(1 / 3)) (hΓ : Γ₀ < 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    0 < model2Decel w Γ₀ 1 ∧ model2Decel w Γ₀ 0 < 0 ∧
      Tendsto (fun t ↦ model2Decel w Γ₀ (γ t).1) atTop (𝓝 ((1 + 3 * w) / 2)) ∧
      ∃ T ≥ 0, ∀ t ≥ T, model2Decel w Γ₀ (γ t).1 < 0 := by
  obtain ⟨hlim, htail⟩ := tendsto_model2Decel_lt_zero (w := w) (Γ₀ := Γ₀)
    (q_lim := (1 + 3 * w) / 2) (tendsto_fst_zero_of_model2_neg hsum hp₀ hγ).2 (by ring)
    (by linarith)
  exact ⟨by rw [model2Decel_apply]; linarith, by rw [model2Decel_apply]; linarith, hlim, htail⟩

/-- Case `3w + Γ₀ = 0`: `x(t)` is constant along all solutions, and `q = (1 + 3w) / 2`. -/
theorem model2_fst_const_of_sum_zero {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ = 0)
    {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    (∀ t ≥ 0, (γ t).1 = p₀.1) ∧ ∀ x : ℝ, model2Decel w Γ₀ x = (1 + 3 * w) / 2 := by
  refine ⟨fun t ht ↦ ?_, fun x ↦ ?_⟩
  · have hc := const_of_hasDerivWithinAt_zero_Ici
      (continuous_fst.comp_continuousOn hγ.continuousOn : ContinuousOn (fun s ↦ (γ s).1) (Ici 0))
      (fun s hs ↦ by
        have hd := hasDerivWithinAt_fst_model2 hγ hs; rwa [hsum, zero_mul, zero_mul] at hd) t ht
    change (γ t).1 = (γ 0).1 at hc; rwa [hγ.apply_zero] at hc
  · have hΓ : Γ₀ = -3 * w := by linarith
    rw [model2Decel_apply, hΓ]; ring

/-- Case `3w + Γ₀ = 0` and `w < -1` (`Γ₀ > 3`): `z` strictly decreases to `0` (`B₆`). -/
theorem model2_globalAttractor_B₆ {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ = 0) (hw : w < -1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    (∀ t ≥ 0, (γ t).1 = p₀.1) ∧ StrictAntiOn (fun t ↦ (γ t).2) (Ici 0) ∧
      Tendsto γ atTop (𝓝 (model2B₆ p₀.1)) := by
  have hx_const := (model2_fst_const_of_sum_zero hsum hγ).1
  have hmem : ∀ t ≥ 0, γ t ∈ interiorUnitSquare := fun _ ht ↦
    interior_mem_of_global_model2 hp₀ hγ ht
  have hΓ : Γ₀ = -3 * w := by linarith
  have hz_anti : StrictAntiOn (fun t ↦ (γ t).2) (Ici 0) :=
    strictAntiOn_Ici_of_hasDerivAt_neg (continuous_snd.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ hasDerivAt_snd_model2 hγ ht)
      (fun t ht ↦ by
        obtain ⟨_, _, hz0, hz1⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht.le)
        rw [hΓ, show (3 / 2 : ℝ) * (γ t).2 * (1 - (γ t).2) *
            (1 + w * (1 - (γ t).1) - -3 * w * (γ t).1 / 3) =
            (3 / 2) * (1 + w) * (γ t).2 * (1 - (γ t).2) by ring]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hz0) (by linarith))
  have hz_lim := tendsto_snd_zero_of_model2 hp₀ hγ (err := fun _ ↦ 0) (c := -(3 / 2) * (1 + w))
    (by linarith) (fun t _ ↦ by rw [hΓ]; ring) tendsto_const_nhds
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 p₀.1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_const t ht).symm)
  refine ⟨hx_const, hz_anti, ?_⟩
  rw [model2B₆_apply]; exact hx_lim.prodMk_nhds hz_lim

/-- Case `3w + Γ₀ = 0` and `-1 < w` (`Γ₀ < 3`): `z` strictly increases to `1` (`B₇`). -/
theorem model2_globalAttractor_B₇ {w Γ₀ : ℝ} (hsum : 3 * w + Γ₀ = 0) (hw : -1 < w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    (∀ t ≥ 0, (γ t).1 = p₀.1) ∧ StrictMonoOn (fun t ↦ (γ t).2) (Ici 0) ∧
      Tendsto γ atTop (𝓝 (model2B₇ p₀.1)) := by
  have hx_const := (model2_fst_const_of_sum_zero hsum hγ).1
  have hmem : ∀ t ≥ 0, γ t ∈ interiorUnitSquare := fun _ ht ↦
    interior_mem_of_global_model2 hp₀ hγ ht
  have hΓ : Γ₀ = -3 * w := by linarith
  have hz_mono : StrictMonoOn (fun t ↦ (γ t).2) (Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos (continuous_snd.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ hasDerivAt_snd_model2 hγ ht)
      (fun t ht ↦ by
        obtain ⟨_, _, hz0, hz1⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht.le)
        rw [hΓ, show (3 / 2 : ℝ) * (γ t).2 * (1 - (γ t).2) *
            (1 + w * (1 - (γ t).1) - -3 * w * (γ t).1 / 3) =
            (3 / 2) * (1 + w) * (γ t).2 * (1 - (γ t).2) by ring]
        exact mul_pos (mul_pos (by linarith) hz0) (by linarith))
  have hz_lim := tendsto_snd_one_of_model2 hp₀ hγ (err := fun _ ↦ 0) (c := (3 / 2) * (1 + w))
    (by linarith) (fun t _ ↦ by rw [hΓ]; ring) tendsto_const_nhds
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 p₀.1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_const t ht).symm)
  refine ⟨hx_const, hz_mono, ?_⟩
  rw [model2B₇_apply]; exact hx_lim.prodMk_nhds hz_lim

/-- Case `w = -1` and `Γ₀ = 3` (`B₈`): every trajectory is constant. -/
theorem model2_const_of_B₈ {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS (-1) 3) univ p₀ γ) :
    ∀ t ≥ 0, γ t = model2B₈ p₀.1 p₀.2 := by
  intro t ht
  have h1 : ∀ s ≥ 0, (γ s).1 = (γ 0).1 := const_of_hasDerivWithinAt_zero_Ici
    (continuous_fst.comp_continuousOn hγ.continuousOn)
    (fun s hs ↦ (hasDerivWithinAt_fst_model2 hγ hs).congr_deriv (by ring))
  have h2 : ∀ s ≥ 0, (γ s).2 = (γ 0).2 := const_of_hasDerivWithinAt_zero_Ici
    (continuous_snd.comp_continuousOn hγ.continuousOn)
    (fun s hs ↦ (hasDerivWithinAt_snd_model2 hγ hs).congr_deriv (by ring))
  have h1t := h1 t ht; have h2t := h2 t ht
  rw [hγ.apply_zero] at h1t h2t; rw [model2B₈_apply]; exact Prod.ext h1t h2t

/-- Case `3w + Γ₀ > 0`: `x(t)` is strictly increasing on `[0, ∞)` and converges to `1`. -/
theorem tendsto_fst_one_of_model2_pos {w Γ₀ : ℝ} (hsum : 0 < 3 * w + Γ₀) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    StrictMonoOn (fun t ↦ (γ t).1) (Ici 0) ∧ Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
  have hmem : ∀ t ≥ 0, γ t ∈ interiorUnitSquare := fun _ ht ↦
    interior_mem_of_global_model2 hp₀ hγ ht
  refine ⟨?_, ?_⟩
  · refine strictMonoOn_Ici_of_hasDerivAt_pos (continuous_fst.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ hasDerivAt_fst_model2 hγ ht)
      (fun t ht ↦ by
        obtain ⟨hx0, hx1, _, _⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht.le)
        exact mul_pos (mul_pos hsum hx0) (by linarith))
  · refine tendsto_one_of_logistic_ge (c := 3 * w + Γ₀) hsum
      (by rw [hγ.apply_zero]; exact (mem_interiorUnitSquare_iff.mp hp₀).1)
      (fun t ht ↦ let h := mem_interiorUnitSquare_iff.mp (hmem t ht); ⟨h.1.le, h.2.1.le⟩)
      (continuous_fst.comp_continuousOn hγ.continuousOn)
      (fun t ht ↦ hasDerivWithinAt_fst_model2 hγ ht) (fun t ht ↦ by ring_nf; rfl)

/-- Case `3w + Γ₀ > 0` and `Γ₀ < 3`: `B₃(1, 1)` attracts all solutions in `interiorUnitSquare`. -/
theorem model2_globalAttractor_B₃ {w Γ₀ : ℝ} (hsum : 0 < 3 * w + Γ₀) (hΓ : Γ₀ < 3)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model2B₃) := by
  have hx_lim := (tendsto_fst_one_of_model2_pos hsum hp₀ hγ).2
  have herr_lim : Tendsto (fun t ↦ ((3 * w + Γ₀) / 2) * (1 - (γ t).1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 1 - (γ t).1) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hx_lim
    simpa only [sub_self, mul_zero] using tendsto_const_nhds.mul h1
  have hz_lim := tendsto_snd_one_of_model2 hp₀ hγ (c := (3 - Γ₀) / 2) (by linarith)
    (fun t _ ↦ by ring) herr_lim
  rw [model2B₃_def]; exact hx_lim.prodMk_nhds hz_lim

/-- Case `3w + Γ₀ > 0` and `Γ₀ > 3`: `B₁(1, 0)` attracts all solutions in `interiorUnitSquare`. -/
theorem model2_globalAttractor_B₁ {w Γ₀ : ℝ} (hsum : 0 < 3 * w + Γ₀) (hΓ : 3 < Γ₀)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model2B₁) := by
  have hx_lim := (tendsto_fst_one_of_model2_pos hsum hp₀ hγ).2
  have herr_lim : Tendsto (fun t ↦ ((3 * w + Γ₀) / 2) * (1 - (γ t).1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 1 - (γ t).1) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hx_lim
    simpa only [sub_self, mul_zero] using tendsto_const_nhds.mul h1
  have hz_lim := tendsto_snd_zero_of_model2 hp₀ hγ (c := (Γ₀ - 3) / 2) (by linarith)
    (fun t _ ↦ by ring) herr_lim
  rw [model2B₁_def]; exact hx_lim.prodMk_nhds hz_lim

/-- Case `Γ₀ = 3` and `w > -1` (`3w + Γ₀ > 0`): on `interiorUnitSquare`, `z` is strictly
increasing, `(z / (1 - z)) / √x` is an exact conserved first integral, and trajectories converge
to `(1, z_∞)` on the critical line `B₅`. -/
theorem model2_converge_B₅_of_gamma_eq_three {w : ℝ} (hw : -1 < w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w 3) univ p₀ γ) :
    let C₀ : ℝ := (p₀.2 / (1 - p₀.2)) / Real.sqrt p₀.1
    let z_inf : ℝ := C₀ / (1 + C₀)
    StrictMonoOn (fun t ↦ (γ t).2) (Ici 0) ∧
    (∀ t ≥ 0, ((γ t).2 / (1 - (γ t).2)) / Real.sqrt (γ t).1 = C₀) ∧
    z_inf ∈ Ioo 0 1 ∧ p₀.2 < z_inf ∧ Tendsto γ atTop (𝓝 (model2B₅ z_inf)) := by
  intro C₀ z_inf
  have hx_lim := (tendsto_fst_one_of_model2_pos (by linarith) hp₀ hγ).2
  have hmem : ∀ t ≥ 0, γ t ∈ interiorUnitSquare := fun _ ht ↦
    interior_mem_of_global_model2 hp₀ hγ ht
  have hx_cont : ContinuousOn (fun t ↦ (γ t).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hγ.continuousOn
  have hz_cont : ContinuousOn (fun t ↦ (γ t).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hγ.continuousOn
  have hz_mono : StrictMonoOn (fun t ↦ (γ t).2) (Ici 0) := by
    refine strictMonoOn_Ici_of_hasDerivAt_pos hz_cont (fun t ht ↦ hasDerivAt_snd_model2 hγ ht) ?_
    intro t ht
    obtain ⟨_, hx1, hz0, hz1⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht.le)
    rw [show (3 / 2 : ℝ) * (γ t).2 * (1 - (γ t).2) * (1 + w * (1 - (γ t).1) - 3 * (γ t).1 / 3) =
        ((3 / 2) * (1 + w)) * (1 - (γ t).1) * (γ t).2 * (1 - (γ t).2) by ring]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hz0) (by linarith)
  have hJ_deriv : ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ ((γ s).2 / (1 - (γ s).2)) ^ 2 / (γ s).1) 0 (Ici t) t := by
    intro t ht
    obtain ⟨hx0, _, _, hz1⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht)
    have h1z_ne : 1 - (γ t).2 ≠ 0 := by linarith
    have hx_ne : (γ t).1 ≠ 0 := hx0.ne'
    have hu_d : HasDerivWithinAt (fun s ↦ (γ s).2 / (1 - (γ s).2))
        (((3 / 2) * (1 + w)) * (1 - (γ t).1) * ((γ t).2 / (1 - (γ t).2))) (Ici t) t := by
      have hz_d := hasDerivWithinAt_snd_model2 hγ ht
      refine (hz_d.fun_div (hz_d.const_sub 1) h1z_ne).congr_deriv ?_; field_simp [h1z_ne]; ring
    have husq_d : HasDerivWithinAt (fun s ↦ ((γ s).2 / (1 - (γ s).2)) ^ 2)
        (3 * (1 + w) * (1 - (γ t).1) * ((γ t).2 / (1 - (γ t).2)) ^ 2) (Ici t) t := by
      simpa only [sq] using (hu_d.fun_mul hu_d).congr_deriv (by ring)
    have hx_d : HasDerivWithinAt (fun s ↦ (γ s).1)
        (3 * (1 + w) * (1 - (γ t).1) * (γ t).1) (Ici t) t :=
      (hasDerivWithinAt_fst_model2 hγ ht).congr_deriv (by ring)
    refine (husq_d.fun_div hx_d hx_ne).congr_deriv ?_; field_simp [hx_ne, h1z_ne]; ring
  obtain ⟨hx00, hx10, _, _⟩ := mem_interiorUnitSquare_iff.mp hp₀
  obtain ⟨hI_const, hz_inf_mem, hz0_lt, hz_lim⟩ := converge_of_sq_ratio_const
    (y := fun t ↦ (γ t).1) (y₀ := p₀.1) hp₀ hγ.apply_zero hz_cont hx_cont
    (by simp [hγ.apply_zero]) ⟨hx00, hx10⟩
    (fun t ht ↦ ⟨(mem_interiorUnitSquare_iff.mp (hmem t ht)).2.2.1,
      (mem_interiorUnitSquare_iff.mp (hmem t ht)).2.2.2⟩)
    (fun t ht ↦ (mem_interiorUnitSquare_iff.mp (hmem t ht)).1) hJ_deriv hx_lim
  refine ⟨hz_mono, hI_const, hz_inf_mem, hz0_lt, ?_⟩
  rw [model2B₅_apply]; exact hx_lim.prodMk_nhds hz_lim

/-- Decelerating-to-accelerating cosmological transition when
`3w + Γ₀ > 0`, `-1/3 < w`, `1 < Γ₀`. -/
theorem model2_decel_to_accel_transition_pos {w Γ₀ : ℝ}
    (hsum : 0 < 3 * w + Γ₀) (hw : -(1 / 3) < w) (hΓ : 1 < Γ₀) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ) :
    0 < model2Decel w Γ₀ 0 ∧ model2Decel w Γ₀ 1 < 0 ∧
      Tendsto (fun t ↦ model2Decel w Γ₀ (γ t).1) atTop (𝓝 ((1 - Γ₀) / 2)) ∧
      ∃ T ≥ 0, ∀ t ≥ T, model2Decel w Γ₀ (γ t).1 < 0 := by
  obtain ⟨hlim, htail⟩ := tendsto_model2Decel_lt_zero (w := w) (Γ₀ := Γ₀) (q_lim := (1 - Γ₀) / 2)
    (tendsto_fst_one_of_model2_pos hsum hp₀ hγ).2 (by ring) (by linarith)
  exact ⟨by rw [model2Decel_apply]; linarith, by rw [model2Decel_apply]; linarith, hlim, htail⟩

end Papers.arxiv_2502_03256
