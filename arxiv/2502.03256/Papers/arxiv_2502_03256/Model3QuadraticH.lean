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
# Model 3: Quadratic Particle Creation Rate `Γ = Γ₀ H²`

Formalization of Section 3.3 and Table 3 of Halder, de Haro, Pan, Saha, and Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `model3RHS`, `model3Reg`, `model3Decel`, `model3_autonomous_reduction`,
  `model3RHS_eq_inv_mul_model3Reg`, `model3Decel_present_neg_iff`, `model3Decel_lt_neg_one_iff`,
  `model3Decel_gt_neg_one_iff`: autonomous dynamical system `(\ref{DS-3})`, time-regularized
  system `(\ref{RG-DS-3})` under `dN = z dτ`, deceleration parameter, `q = -1` locus, and
  present-day acceleration condition for `Γ = Γ₀ H²` (`β = Γ₀ H₀`).
* `contDiff_model3Reg`, `locallyLipschitzOn_model3Reg`,
  `unitSquare_positivelyInvariant_model3Reg`, `interiorUnitSquare_positivelyInvariant_model3Reg`,
  `existsUnique_globalForward_model3Reg`: smoothness, invariant manifolds, and global forward
  well-posedness on `[0, 1] × [0, 1]`.
* `model3C₀`..`model3C₇`, `model3C₀_def`, `model3C₁_def`, `model3C₂_def`, `model3C₃_def`,
  `model3C₄_def`, `model3C₅_def`, `model3C₆_def`, `model3C₇_def`,
  `model3_params_C₀`..`model3_params_C₇`: all eight critical points and critical lines of
  Table 3, equilibrium classification for `β > 0`, cosmological parameters (`Ω_f`, `Ω_dm^eff`,
  `q`), and `z → 0⁺` phantom-acceleration limit at `C₁`.
* `hasFDerivAt_model3Reg`, `model3_jacobian_C₀`..`model3_jacobian_C₇`, `model3_C₀_edge_z_tendsto`,
  stability and physical-domain `unitSquare` instability theorems for all entries of Table 3
  (global basin and attractor classification across all `w` regimes follows in
  `Model3QuadraticHAttractors`).

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Section 3.3, Eqs. (`\ref{DS-3}`)–(`\ref{RG-DS-3}`), lines 409–509.
  - Table 3, critical points `C₀`–`C₇`, lines 430–463.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. Dynamical Systems `(\ref{DS-3})`, `(\ref{RG-DS-3})`, and Autonomous Reduction -/

/-- Right-hand side of Model 3 (`Γ = Γ₀ H²`, `β = Γ₀ H₀`), Eq. (`\ref{DS-3}`). -/
noncomputable def model3RHS (w β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w + β * (1 - p.2) / p.2),
    (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - β * p.1 * (1 - p.2) / (3 * p.2)))

theorem model3RHS_def (w β : ℝ) :
    model3RHS w β = fun p : ℝ × ℝ ↦
      (p.1 * (1 - p.1) * (3 * w + β * (1 - p.2) / p.2),
        (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - β * p.1 * (1 - p.2) / (3 * p.2))) := by
  rfl

@[simp] theorem model3RHS_apply (w β : ℝ) (p : ℝ × ℝ) :
    model3RHS w β p =
      (p.1 * (1 - p.1) * (3 * w + β * (1 - p.2) / p.2),
        (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - β * p.1 * (1 - p.2) / (3 * p.2))) := by
  rfl

/-- Regularized right-hand side of Model 3 under `dN = z dτ`, Eq. (`\ref{RG-DS-3}`). -/
noncomputable def model3Reg (w β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w * p.2 + β * (1 - p.2)),
    (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3))

theorem model3Reg_def (w β : ℝ) :
    model3Reg w β = fun p : ℝ × ℝ ↦
      (p.1 * (1 - p.1) * (3 * w * p.2 + β * (1 - p.2)),
        (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3)) := by
  rfl

@[simp] theorem model3Reg_apply (w β : ℝ) (p : ℝ × ℝ) :
    model3Reg w β p =
      (p.1 * (1 - p.1) * (3 * w * p.2 + β * (1 - p.2)),
        (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3)) := by
  rfl

/-- Deceleration parameter `q = (1 + 3w(1 - x) - β x (1 - z) / z) / 2` for Model 3. -/
noncomputable def model3Decel (w β x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2

theorem model3Decel_def (w β : ℝ) :
    model3Decel w β = fun x z : ℝ ↦ (1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 := by
  rfl

@[simp] theorem model3Decel_apply (w β x z : ℝ) :
    model3Decel w β x z = (1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 := by
  rfl

/-- Time-reparametrization relation `model3RHS w β p = p.2⁻¹ • model3Reg w β p` for `p.2 ≠ 0`. -/
theorem model3RHS_eq_inv_mul_model3Reg {w β : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 0) :
    model3RHS w β p = p.2⁻¹ • model3Reg w β p := by
  rw [model3RHS_apply, model3Reg_apply]
  ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hz]

/-- Present-day acceleration (`z = 1/2`): `q < 0 ↔ (1 - β) x + (1 + 3w)(1 - x) < 0`. -/
theorem model3Decel_present_neg_iff (w β x : ℝ) :
    model3Decel w β x (1 / 2) < 0 ↔ (1 - β) * x + (1 + 3 * w) * (1 - x) < 0 := by
  rw [model3Decel_apply]
  constructor <;> intro h <;> linarith

/-- When `0 < β + 3w`, present-day acceleration (`z = 1/2`) holds iff `(1 + 3w)/(β + 3w) < x`. -/
theorem model3Decel_present_neg_iff_gt {w β x : ℝ} (hpos : 0 < β + 3 * w) :
    model3Decel w β x (1 / 2) < 0 ↔ (1 + 3 * w) / (β + 3 * w) < x := by
  rw [model3Decel_present_neg_iff, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- For `0 < z < 1`, super-acceleration (`q < -1`) holds iff `dz/dτ < 0` in `model3Reg`. -/
theorem model3Decel_lt_neg_one_iff {w β x z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    model3Decel w β x z < -1 ↔ (model3Reg w β (x, z)).2 < 0 := by
  rw [model3Decel_apply, model3Reg_apply]
  have hpos : 0 < (3 / 2 : ℝ) * z * (1 - z) := by nlinarith
  have hfac : (1 + w * (1 - x)) * z - β * x * (1 - z) / 3 =
      (2 / 3) * z * ((1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 + 1) := by
    field_simp [hz0.ne']; ring
  dsimp only
  rw [hfac]
  constructor
  · intro hq
    exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
  · intro hdz
    have hneg : (2 / 3) * z * ((1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 + 1) < 0 := by
      by_contra hge
      rw [not_lt] at hge
      exact absurd (mul_nonneg hpos.le hge) hdz.not_ge
    have hq1 : (1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 + 1 < 0 := by
      by_contra hge
      rw [not_lt] at hge
      exact absurd (mul_nonneg (by positivity : 0 ≤ (2 / 3) * z) hge) hneg.not_ge
    linarith

/-- For `0 < z < 1`, non-super-accelerating expansion (`-1 < q`) holds iff `0 < dz/dτ`. -/
theorem model3Decel_gt_neg_one_iff {w β x z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    -1 < model3Decel w β x z ↔ 0 < (model3Reg w β (x, z)).2 := by
  rw [model3Decel_apply, model3Reg_apply]
  have hpos : 0 < (3 / 2 : ℝ) * z * (1 - z) := by nlinarith
  have hfac : (1 + w * (1 - x)) * z - β * x * (1 - z) / 3 =
      (2 / 3) * z * ((1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 + 1) := by
    field_simp [hz0.ne']; ring
  dsimp only
  rw [hfac]
  constructor
  · intro hq
    exact mul_pos hpos (mul_pos (by positivity) (by linarith))
  · intro hdz
    have hpos2 : 0 < (2 / 3) * z * ((1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 + 1) := by
      by_contra hle
      rw [not_lt] at hle
      exact absurd (mul_nonpos_of_nonneg_of_nonpos hpos.le hle) hdz.not_ge
    have hq1 : 0 < (1 + 3 * w * (1 - x) - β * x * (1 - z) / z) / 2 + 1 := by
      by_contra hle
      rw [not_lt] at hle
      exact absurd (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2 / 3) * z) hle)
        hpos2.not_ge
    linarith

/-- Reduction of the flat two-fluid FLRW equations with `Γ = Γ₀ H²` (`β = Γ₀ H₀`) to
`model3RHS` and `model3Decel`. -/
theorem model3_autonomous_reduction
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm :
      ρdmd + 3 * (ad t / a t) * (1 - (Γ₀ * (ad t / a t) ^ 2) / (3 * (ad t / a t))) *
        ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ₀ * (ad t / a t) ^ 2) (ad t / a t) (ρ_dm t) +
        w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let β : ℝ := Γ₀ * H₀
    HasDerivAt x (H t * (model3RHS w β (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model3RHS w β (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model3Decel w β (x t) (z t) := by
  intro H Hdot x z β
  have hred := autonomous_ode_reduction (Γ := fun u ↦ Γ₀ * (ad u / a u) ^ 2)
    ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
  dsimp only at hred
  have hq := decelerationParam_two_fluid (Γ := Γ₀ * H t ^ 2) hH hH₀ hsum hfried1 hfried2
  dsimp only at hq
  have hHz := (hubble_eq_of_dimlessZ hH hsum hH₀).2
  have hz_def : z t = H₀ / (H₀ + H t) := dimlessZ_def _ _
  have hz_ne_zero : z t ≠ 0 := by rw [hz_def]; exact div_ne_zero hH₀ hsum
  have hz_ne_one : 1 - z t ≠ 0 := sub_ne_zero.mpr (hubble_eq_of_dimlessZ hH hsum hH₀).1.symm
  change H t = H₀ * (1 - z t) / z t at hHz
  have hΓ_div : Γ₀ * H t ^ 2 / H t = β * (1 - z t) / z t := by
    rw [hHz]; dsimp [β]; field_simp [hH₀, hz_ne_zero, hz_ne_one]
  have hΓ_x : Γ₀ * H t ^ 2 * x t / (3 * H t) = β * x t * (1 - z t) / (3 * z t) := by
    rw [hHz]; dsimp [β]; field_simp [hH₀, hz_ne_zero, hz_ne_one]
  have hΓ_z : (Γ₀ * H t ^ 2) * x t * z t / ((1 - z t) * H₀) =
      β * x t * (1 - z t) / z t := by
    rw [hHz]; dsimp [β]; field_simp [hH₀, hz_ne_zero, hz_ne_one]
  refine ⟨?_, ?_, ?_⟩
  · refine hred.1.congr_deriv ?_
    rw [model3RHS_apply, hΓ_div]
  · refine hred.2.congr_deriv ?_
    rw [model3RHS_apply, hΓ_x]
  · rw [hq, hΓ_z, model3Decel_apply]

/-! ### 2. Smoothness, Invariant Manifolds, and Global Forward Solutions -/

/-- `model3Reg w β` is smooth (`C^∞`) on `ℝ × ℝ`. -/
theorem contDiff_model3Reg (w β : ℝ) : ContDiff ℝ ⊤ (model3Reg w β) := by
  have hx : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hz : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have h1 : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ p.1 * (1 - p.1) * (3 * w * p.2 + β * (1 - p.2))) :=
    (hx.mul (contDiff_const.sub hx)).mul
      ((contDiff_const.mul hz).add (contDiff_const.mul (contDiff_const.sub hz)))
  have h2 : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3)) :=
    (((contDiff_const.mul hz).mul (contDiff_const.sub hz)).mul
      (((contDiff_const.add (contDiff_const.mul (contDiff_const.sub hx))).mul hz).sub
        (((contDiff_const.mul hx).mul (contDiff_const.sub hz)).div_const 3)))
  rw [model3Reg_def]
  exact h1.prodMk h2

theorem locallyLipschitzOn_model3Reg (w β : ℝ) :
    LocallyLipschitzOn univ (model3Reg w β) :=
  locallyLipschitzOn_univ_of_contDiff ((contDiff_model3Reg w β).of_le le_top)

private lemma model3Reg_fst_factored (w β : ℝ) (p : ℝ × ℝ) :
    (model3Reg w β p).1 = p.1 * (1 - p.1) * (3 * w * p.2 + β * (1 - p.2)) := by
  rw [model3Reg_apply]

private lemma model3Reg_snd_factored (w β : ℝ) (p : ℝ × ℝ) :
    (model3Reg w β p).2 = p.2 * (1 - p.2) *
      ((3 / 2) * ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3)) := by
  rw [model3Reg_apply]; ring

private lemma continuous_model3_g1 (w β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ 3 * w * p.2 + β * (1 - p.2)) := by
  fun_prop

private lemma continuous_model3_g2 (w β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      (3 / 2) * ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3)) := by
  fun_prop

theorem unitSquare_positivelyInvariant_model3Reg (w β : ℝ) :
    ODE.IsPositivelyInvariant (model3Reg w β) unitSquare :=
  unitSquare_positivelyInvariant_of_factored (continuous_model3_g1 w β)
    (continuous_model3_g2 w β) (model3Reg_fst_factored w β) (model3Reg_snd_factored w β)

theorem interiorUnitSquare_positivelyInvariant_model3Reg (w β : ℝ) :
    ODE.IsPositivelyInvariant (model3Reg w β) interiorUnitSquare :=
  interiorUnitSquare_positivelyInvariant_of_factored (continuous_model3_g1 w β)
    (continuous_model3_g2 w β) (model3Reg_fst_factored w β) (model3Reg_snd_factored w β)

theorem invariant_x_zero_model3Reg (w β : ℝ) :
    ODE.IsPositivelyInvariant (model3Reg w β) {p : ℝ × ℝ | p.1 = 0} := fun _ hγ h0 t ht ↦
  local_x_eq_zero_of_factored (hγ.restrict_Icc ht) h0 (continuous_model3_g1 w β).continuousOn
    (fun p _ ↦ model3Reg_fst_factored w β p) t ⟨ht, le_rfl⟩

theorem invariant_x_one_model3Reg (w β : ℝ) :
    ODE.IsPositivelyInvariant (model3Reg w β) {p : ℝ × ℝ | p.1 = 1} := fun _ hγ h0 t ht ↦
  local_x_eq_one_of_factored (hγ.restrict_Icc ht) h0 (continuous_model3_g1 w β).continuousOn
    (fun p _ ↦ model3Reg_fst_factored w β p) t ⟨ht, le_rfl⟩

theorem invariant_z_zero_model3Reg (w β : ℝ) :
    ODE.IsPositivelyInvariant (model3Reg w β) {p : ℝ × ℝ | p.2 = 0} := fun _ hγ h0 t ht ↦
  local_z_eq_zero_of_factored (hγ.restrict_Icc ht) h0 (continuous_model3_g2 w β).continuousOn
    (fun p _ ↦ model3Reg_snd_factored w β p) t ⟨ht, le_rfl⟩

theorem invariant_z_one_model3Reg (w β : ℝ) :
    ODE.IsPositivelyInvariant (model3Reg w β) {p : ℝ × ℝ | p.2 = 1} := fun _ hγ h0 t ht ↦
  local_z_eq_one_of_factored (hγ.restrict_Icc ht) h0 (continuous_model3_g2 w β).continuousOn
    (fun p _ ↦ model3Reg_snd_factored w β p) t ⟨ht, le_rfl⟩

theorem existsUnique_globalForward_model3Reg (w β : ℝ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) :
    ∃ γ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ ∧
      (∀ t ∈ Ici 0, γ t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ δ →
        EqOn δ γ (Ici 0) :=
  existsUnique_globalForward_unitSquare (locallyLipschitzOn_model3Reg w β)
    (continuous_model3_g1 w β) (continuous_model3_g2 w β)
    (model3Reg_fst_factored w β) (model3Reg_snd_factored w β) hp₀

/-! ### 3. Critical Points `C₀`–`C₇` and Table 3 Cosmological Parameters -/

/-- Critical point `C₀ = (0, 0)`. -/
def model3C₀ : ℝ × ℝ := (0, 0)

theorem model3C₀_def : model3C₀ = (0, 0) := by rfl

/-- Critical point `C₁ = (1, 0)`. -/
def model3C₁ : ℝ × ℝ := (1, 0)

theorem model3C₁_def : model3C₁ = (1, 0) := by rfl

/-- Critical point `C₂ = (0, 1)`. -/
def model3C₂ : ℝ × ℝ := (0, 1)

theorem model3C₂_def : model3C₂ = (0, 1) := by rfl

/-- Critical point `C₃ = (1, 1)`. -/
def model3C₃ : ℝ × ℝ := (1, 1)

theorem model3C₃_def : model3C₃ = (1, 1) := by rfl

/-- Critical point `C₄ = (1, β / (β + 3))` (in `unitSquare` when `β ≥ 0`). -/
noncomputable def model3C₄ (β : ℝ) : ℝ × ℝ := (1, β / (β + 3))

theorem model3C₄_def : model3C₄ = fun β : ℝ ↦ (1, β / (β + 3)) := by rfl

@[simp] theorem model3C₄_apply (β : ℝ) : model3C₄ β = (1, β / (β + 3)) := by rfl

/-- Critical line `C₅(z_c) = (0, z_c)` (exists when `w = -1`). -/
def model3C₅ (z : ℝ) : ℝ × ℝ := (0, z)

theorem model3C₅_def : model3C₅ = fun z : ℝ ↦ (0, z) := by rfl

@[simp] theorem model3C₅_apply (z : ℝ) : model3C₅ z = (0, z) := by rfl

/-- Critical line `C₆(x_c) = (x_c, β / (β + 3))` (exists when `w = -1`). -/
noncomputable def model3C₆ (β x : ℝ) : ℝ × ℝ := (x, β / (β + 3))

theorem model3C₆_def : model3C₆ = fun β x : ℝ ↦ (x, β / (β + 3)) := by rfl

@[simp] theorem model3C₆_apply (β x : ℝ) : model3C₆ β x = (x, β / (β + 3)) := by rfl

/-- Critical line `C₇(x_c) = (x_c, 1)` (exists when `w = 0`). -/
def model3C₇ (x : ℝ) : ℝ × ℝ := (x, 1)

theorem model3C₇_def : model3C₇ = fun x : ℝ ↦ (x, 1) := by rfl

@[simp] theorem model3C₇_apply (x : ℝ) : model3C₇ x = (x, 1) := by rfl

theorem model3Reg_C₀ (w β : ℝ) : model3Reg w β model3C₀ = 0 := by
  rw [model3C₀_def, model3Reg_apply]; simp

theorem model3Reg_C₁ (w β : ℝ) : model3Reg w β model3C₁ = 0 := by
  rw [model3C₁_def, model3Reg_apply]; simp

theorem model3Reg_C₂ (w β : ℝ) : model3Reg w β model3C₂ = 0 := by
  rw [model3C₂_def, model3Reg_apply]; simp

theorem model3Reg_C₃ (w β : ℝ) : model3Reg w β model3C₃ = 0 := by
  rw [model3C₃_def, model3Reg_apply]; simp

theorem model3Reg_C₄ (w : ℝ) {β : ℝ} (hβ : β + 3 ≠ 0) :
    model3Reg w β (model3C₄ β) = 0 := by
  rw [model3C₄_apply, model3Reg_apply, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  exact ⟨by simp, by field_simp [hβ]; ring⟩

theorem model3Reg_C₅ {w : ℝ} (hw : w = -1) (β z : ℝ) :
    model3Reg w β (model3C₅ z) = 0 := by
  subst hw; rw [model3C₅_apply, model3Reg_apply]; simp

theorem model3Reg_C₆ {w : ℝ} (hw : w = -1) {β : ℝ} (hβ : β + 3 ≠ 0) (x : ℝ) :
    model3Reg w β (model3C₆ β x) = 0 := by
  subst hw; rw [model3C₆_apply, model3Reg_apply, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor <;> field_simp [hβ] <;> ring

theorem model3Reg_C₇ {w : ℝ} (hw : w = 0) (β x : ℝ) :
    model3Reg w β (model3C₇ x) = 0 := by
  subst hw; rw [model3C₇_apply, model3Reg_apply]; simp

/-- Complete classification of equilibria of `model3Reg w β` when `β > 0`. -/
theorem model3Reg_eq_zero_iff {w β : ℝ} (hβ : 0 < β) (p : ℝ × ℝ) :
    model3Reg w β p = 0 ↔
      p = model3C₀ ∨ p = model3C₁ ∨ p = model3C₂ ∨ p = model3C₃ ∨
      p = model3C₄ β ∨
      (w = -1 ∧ (p = model3C₅ p.2 ∨ p = model3C₆ β p.1)) ∨
      (w = 0 ∧ p = model3C₇ p.1) := by
  have hβ3 : β + 3 ≠ 0 := by linarith
  constructor
  · intro hp
    rw [model3Reg_apply, Prod.ext_iff] at hp
    simp only [Prod.fst_zero, Prod.snd_zero] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have h1 : p.1 = 0 ∨ p.1 = 1 ∨ 3 * w * p.2 + β * (1 - p.2) = 0 := by
      rcases mul_eq_zero.mp hp1 with h12 | h3
      · rcases mul_eq_zero.mp h12 with hx0 | hx1
        · exact Or.inl hx0
        · exact Or.inr (Or.inl (sub_eq_zero.mp hx1).symm)
      · exact Or.inr (Or.inr h3)
    have h2 : p.2 = 0 ∨ p.2 = 1 ∨ (1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3 = 0 := by
      rcases mul_eq_zero.mp hp2 with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | hz1
        · rcases mul_eq_zero.mp h12 with hc | hz0
          · norm_num at hc
          · exact Or.inl hz0
        · exact Or.inr (Or.inl (sub_eq_zero.mp hz1).symm)
      · exact Or.inr (Or.inr h4)
    rcases p with ⟨x, z⟩
    dsimp only at h1 h2 ⊢
    rcases h1 with rfl | rfl | hfac1
    · rcases h2 with rfl | rfl | hfac2
      · exact Or.inl (by rw [model3C₀_def])
      · exact Or.inr (Or.inr (Or.inl (by rw [model3C₂_def])))
      · have hw_or : w = -1 ∨ z = 0 := by
          have : (1 + w) * z = 0 := by linarith
          rcases mul_eq_zero.mp this with h1w | hz
          · exact Or.inl (by linarith)
          · exact Or.inr hz
        rcases hw_or with hw | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, Or.inl (by simp)⟩)))))
        · exact Or.inl (by rw [model3C₀_def])
    · rcases h2 with rfl | rfl | hfac2
      · exact Or.inr (Or.inl (by rw [model3C₁_def]))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [model3C₃_def]))))
      · have hz : z = β / (β + 3) := by
          rw [eq_div_iff hβ3]
          linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hz, model3C₄_apply])))))
    · rcases h2 with rfl | rfl | hfac2
      · exfalso; linarith
      · have hw : w = 0 := by linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, by simp⟩)))))
      · have hcomb : (1 + w) * z = 0 := by nlinarith
        have hw : w = -1 := by
          rcases mul_eq_zero.mp hcomb with h1w | rfl
          · linarith
          · exfalso; linarith
        have hz : z = β / (β + 3) := by
          rw [eq_div_iff hβ3]
          subst hw
          linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hw, Or.inr (by rw [hz, model3C₆_apply])⟩)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨rfl, hp5 | hp6⟩ | ⟨rfl, hp7⟩)
    · exact model3Reg_C₀ w β
    · exact model3Reg_C₁ w β
    · exact model3Reg_C₂ w β
    · exact model3Reg_C₃ w β
    · exact model3Reg_C₄ w hβ3
    · rw [hp5]; exact model3Reg_C₅ rfl β p.2
    · rw [hp6]; exact model3Reg_C₆ rfl hβ3 p.1
    · rw [hp7]; exact model3Reg_C₇ rfl β p.1

/-- Cosmological parameters at `C₀`: `Ω_f = 1`, `Ω_dm^eff = 0`, and denominator `z = 0` (`q`
undefined). -/
theorem model3_params_C₀ :
    1 - model3C₀.1 = 1 ∧ model3C₀.1 = 0 ∧ model3C₀.2 = 0 := by
  rw [model3C₀_def]; norm_num

/-- Cosmological parameters at `C₁`: `Ω_f = 0`, `Ω_dm^eff = 1`, and `q → -∞` as `z → 0⁺` for
`β > 0`. -/
theorem model3_params_C₁ (w : ℝ) {β : ℝ} (hβ : 0 < β) :
    1 - model3C₁.1 = 0 ∧ model3C₁.1 = 1 ∧
      Tendsto (fun z : ℝ ↦ model3Decel w β 1 z) (𝓝[>] 0) atBot := by
  rw [model3C₁_def]
  refine ⟨by norm_num, rfl, ?_⟩
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun z : ℝ ↦ -((β / 2) * z⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (hinv.const_mul_atTop (half_pos hβ))
  have hlin : Tendsto (fun z : ℝ ↦ (1 + β) / 2 + -((β / 2) * z⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_const_nhds.add_atBot hneg
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [model3Decel_apply]
  field_simp [hz.ne']
  ring

/-- Cosmological parameters at `C₂`: `Ω_f = 1`, `Ω_dm^eff = 0`, `q = (1 + 3w)/2`, accelerating
iff `w < -1/3`. -/
theorem model3_params_C₂ (w β : ℝ) :
    1 - model3C₂.1 = 1 ∧ model3C₂.1 = 0 ∧
      model3Decel w β model3C₂.1 model3C₂.2 = (1 + 3 * w) / 2 ∧
      (model3Decel w β model3C₂.1 model3C₂.2 < 0 ↔ w < -(1 / 3)) := by
  rw [model3C₂_def, model3Decel_apply]
  refine ⟨by norm_num, rfl, by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-- Cosmological parameters at `C₃`: `Ω_f = 0`, `Ω_dm^eff = 1`, `q = 1/2` (no acceleration). -/
theorem model3_params_C₃ (w β : ℝ) :
    1 - model3C₃.1 = 0 ∧ model3C₃.1 = 1 ∧
      model3Decel w β model3C₃.1 model3C₃.2 = 1 / 2 ∧
      ¬ (model3Decel w β model3C₃.1 model3C₃.2 < 0) := by
  rw [model3C₃_def, model3Decel_apply]
  refine ⟨by norm_num, rfl, by ring, by norm_num⟩

/-- Cosmological parameters at `C₄`: `Ω_f = 0`, `Ω_dm^eff = 1`, `q = -1 < 0` for `β > 0`. -/
theorem model3_params_C₄ (w : ℝ) {β : ℝ} (hβ : 0 < β) :
    1 - (model3C₄ β).1 = 0 ∧ (model3C₄ β).1 = 1 ∧
      model3Decel w β (model3C₄ β).1 (model3C₄ β).2 = -1 ∧
      model3Decel w β (model3C₄ β).1 (model3C₄ β).2 < 0 := by
  rw [model3C₄_apply, model3Decel_apply]
  dsimp only
  have hβ3 : β + 3 ≠ 0 := by linarith
  have hq : (1 + 3 * w * (1 - 1) - β * 1 * (1 - β / (β + 3)) / (β / (β + 3))) / 2 = -1 := by
    field_simp [hβ.ne', hβ3]; ring
  exact ⟨by norm_num, rfl, hq, by linarith⟩

/-- Cosmological parameters at `C₅(z_c)` (`w = -1`, `z_c ≠ 0`): `Ω_f = 1`, `Ω_dm^eff = 0`,
`q = -1 < 0`. -/
theorem model3_params_C₅ (β : ℝ) {z : ℝ} (hz : z ≠ 0) :
    1 - (model3C₅ z).1 = 1 ∧ (model3C₅ z).1 = 0 ∧
      model3Decel (-1) β (model3C₅ z).1 (model3C₅ z).2 = -1 ∧
      model3Decel (-1) β (model3C₅ z).1 (model3C₅ z).2 < 0 := by
  rw [model3C₅_apply, model3Decel_apply]
  refine ⟨by norm_num, rfl, ?_, by norm_num⟩
  dsimp only
  field_simp [hz]
  ring

/-- Cosmological parameters at `C₆(x_c)` (`w = -1`, `β > 0`): `Ω_f = 1 - x_c`, `Ω_dm^eff = x_c`,
`q = -1 < 0`. -/
theorem model3_params_C₆ {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    1 - (model3C₆ β x).1 = 1 - x ∧ (model3C₆ β x).1 = x ∧
      model3Decel (-1) β (model3C₆ β x).1 (model3C₆ β x).2 = -1 ∧
      model3Decel (-1) β (model3C₆ β x).1 (model3C₆ β x).2 < 0 := by
  rw [model3C₆_apply, model3Decel_apply]
  dsimp only
  have hβ3 : β + 3 ≠ 0 := by linarith
  have hq : (1 + 3 * (-1) * (1 - x) - β * x * (1 - β / (β + 3)) / (β / (β + 3))) / 2 = -1 := by
    field_simp [hβ.ne', hβ3]; ring
  exact ⟨rfl, rfl, hq, by linarith⟩

/-- Cosmological parameters at `C₇(x_c)` (`w = 0`): `Ω_f = 1 - x_c`, `Ω_dm^eff = x_c`, `q = 1/2`
(no acceleration). -/
theorem model3_params_C₇ (β x : ℝ) :
    1 - (model3C₇ x).1 = 1 - x ∧ (model3C₇ x).1 = x ∧
      model3Decel 0 β (model3C₇ x).1 (model3C₇ x).2 = 1 / 2 ∧
      ¬ (model3Decel 0 β (model3C₇ x).1 (model3C₇ x).2 < 0) := by
  rw [model3C₇_apply, model3Decel_apply]
  refine ⟨rfl, rfl, by ring, by norm_num⟩

/-! ### 4. Jacobians, Characteristic Polynomial Roots, and Table 3 Stability -/

theorem hasFDerivAt_model3Reg (w β : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (model3Reg w β)
      (ODE.prodMatrixCLM !![(1 - 2 * p.1) * (3 * w * p.2 + β * (1 - p.2)),
        p.1 * (1 - p.1) * (3 * w - β);
        -(1 / 2) * p.2 * (1 - p.2) * (3 * w * p.2 + β * (1 - p.2)),
        (3 / 2) * (1 - 2 * p.2) * ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3) +
          (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) + β * p.1 / 3)]) p := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hpx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fstL p := fstL.hasFDerivAt
  have hpz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) sndL p := sndL.hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (1 - q.1) * (3 * w * q.2 + β * (1 - q.2)))
      (((1 - 2 * p.1) * (3 * w * p.2 + β * (1 - p.2))) • fstL +
        (p.1 * (1 - p.1) * (3 * w - β)) • sndL) p := by
    have hxprod := hpx.fun_mul (hpx.const_sub 1)
    have hlin := (hpz.const_mul (3 * w)).add ((hpz.const_sub 1).const_mul β)
    refine (hxprod.fun_mul hlin).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    simp [fstL, sndL, add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (3 / 2) * q.2 * (1 - q.2) *
        ((1 + w * (1 - q.1)) * q.2 - β * q.1 * (1 - q.2) / 3))
      ((-(1 / 2) * p.2 * (1 - p.2) * (3 * w * p.2 + β * (1 - p.2))) • fstL +
        ((3 / 2) * (1 - 2 * p.2) * ((1 + w * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3) +
          (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) + β * p.1 / 3)) • sndL) p := by
    have hzprod := (hpz.const_mul (3 / 2)).fun_mul (hpz.const_sub 1)
    have hfac1 := (((hpx.const_sub 1).const_mul w).const_add 1).fun_mul hpz
    have hfac2 := ((hpx.const_mul β).fun_mul (hpz.const_sub 1)).mul_const (3 : ℝ)⁻¹
    simpa only [div_eq_mul_inv] using
      (hzprod.fun_mul (hfac1.fun_sub hfac2)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by
        simp [fstL, sndL, add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
        ring)
  rw [model3Reg_def]
  exact hasFDerivAt_prodMatrixCLM h1 h2

private lemma mat2_eq {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) :
    !![a₁₁, a₁₂; a₂₁, a₂₂] = !![b₁₁, b₁₂; b₂₁, b₂₂] := by
  subst h₁₁ h₁₂ h₂₁ h₂₂; rfl

theorem model3_jacobian_C₀ (w β : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![β, 0; 0, 0]
    HasFDerivAt (model3Reg w β) (ODE.prodMatrixCLM M) model3C₀ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = (β : ℂ) ∨ μ = 0 := by
  intro M
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg w β model3C₀
    rw [model3C₀_def] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)

theorem model3_jacobian_C₁ (w β : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-β, 0; 0, -(β / 2)]
    HasFDerivAt (model3Reg w β) (ODE.prodMatrixCLM M) model3C₁ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((-β : ℝ) : ℂ) ∨ μ = ((-(β / 2) : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg w β model3C₁
    rw [model3C₁_def] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)

theorem model3_jacobian_C₂ (w β : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * w, 0; 0, -(3 / 2) * (1 + w)]
    HasFDerivAt (model3Reg w β) (ODE.prodMatrixCLM M) model3C₂ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((3 * w : ℝ) : ℂ) ∨ μ = ((-(3 / 2) * (1 + w) : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg w β model3C₂
    rw [model3C₂_def] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)

theorem model3_jacobian_C₃ (w β : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3 * w, 0; 0, -(3 / 2)]
    HasFDerivAt (model3Reg w β) (ODE.prodMatrixCLM M) model3C₃ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((-3 * w : ℝ) : ℂ) ∨ μ = ((-(3 / 2) : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg w β model3C₃
    rw [model3C₃_def] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)

theorem model3_jacobian_C₄ (w : ℝ) {β : ℝ} (hβ : β + 3 ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-(3 * β * (1 + w) / (3 + β)), 0;
        -(9 * β ^ 2 * (1 + w) / (2 * (β + 3) ^ 3)), 3 * β / (2 * (3 + β))]
    HasFDerivAt (model3Reg w β) (ODE.prodMatrixCLM M) (model3C₄ β) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((-(3 * β * (1 + w) / (3 + β)) : ℝ) : ℂ) ∨
          μ = ((3 * β / (2 * (3 + β)) : ℝ) : ℂ) := by
  intro M
  have h3β : 3 + β ≠ 0 := by rwa [add_comm]
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg w β (model3C₄ β)
    rw [model3C₄_apply] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> (field_simp [hβ, h3β]; ring)
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inr rfl)

theorem model3_jacobian_C₅ (β z : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![β - (β + 3) * z, 0; -(1 / 2) * z * (1 - z) * (β - (β + 3) * z), 0]
    HasFDerivAt (model3Reg (-1) β) (ODE.prodMatrixCLM M) (model3C₅ z) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((β - (β + 3) * z : ℝ) : ℂ) ∨ μ = 0 := by
  intro M
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg (-1) β (model3C₅ z)
    rw [model3C₅_apply] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inr rfl)

theorem model3_jacobian_C₆ {β : ℝ} (hβ : β + 3 ≠ 0) (x : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![0, -((β + 3) * x * (1 - x)); 0, 3 * β * x / (2 * (3 + β))]
    HasFDerivAt (model3Reg (-1) β) (ODE.prodMatrixCLM M) (model3C₆ β x) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = 0 ∨ μ = ((3 * β * x / (2 * (3 + β)) : ℝ) : ℂ) := by
  intro M
  have h3β : 3 + β ≠ 0 := by rwa [add_comm]
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg (-1) β (model3C₆ β x)
    rw [model3C₆_apply] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> (field_simp [hβ, h3β]; ring)
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)

theorem model3_jacobian_C₇ (β x : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, -β * x * (1 - x); 0, -(3 / 2)]
    HasFDerivAt (model3Reg 0 β) (ODE.prodMatrixCLM M) (model3C₇ x) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = 0 ∨ μ = ((-(3 / 2) : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_model3Reg 0 β (model3C₇ x)
    rw [model3C₇_apply] at hd ⊢
    convert hd using 2
    dsimp only [M]
    refine mat2_eq ?_ ?_ ?_ ?_ <;> ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl)

/-! #### Table 3 Stability and Physical-Domain Instability Theorems -/

private lemma locallyLipschitzOn_const_mul_id_mul_one_sub (c : ℝ) :
    LocallyLipschitzOn univ (fun x : ℝ ↦ c * x * (1 - x)) := by
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ c * x * (1 - x)) := by
    have hid : ContDiff ℝ 1 (fun x : ℝ ↦ x) := contDiff_id
    exact (contDiff_const.mul hid).mul (contDiff_const.sub hid)
  exact locallyLipschitzOn_univ_of_contDiff hcd

/-- `C₀(0, 0)` is unstable in `unitSquare` for all `w` when `β > 0`. -/
theorem model3_C₀_not_isLyapunovStableIn (w : ℝ) {β : ℝ} (hβ : 0 < β) :
    ¬ ODE.IsLyapunovStableIn (model3Reg w β) unitSquare model3C₀ := by
  let g : ℝ → ℝ := fun x ↦ β * x * (1 - x)
  rw [model3C₀_def]
  refine not_isLyapunovStableIn_edge_x_add (f := model3Reg w β) (g := g)
    (S := unitSquare) (x₀ := 0) (z₀ := 0) (r₀ := 1 / 2) (by norm_num)
    (locallyLipschitzOn_const_mul_id_mul_one_sub β)
    (fun x ↦ by rw [model3Reg_apply]; ext <;> simp [g]; ring)
    (fun x hx hx_pos ↦ by
      rw [mem_closedBall_iff_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos] at hx
      dsimp only [g]
      exact mul_pos (mul_pos hβ hx_pos) (by linarith))
    (fun δ hδ ↦ ?_)
  refine ⟨min (δ / 2) (1 / 2), ?_, ?_, ?_⟩
  · rw [mem_ball_iff_norm, sub_zero, Real.norm_eq_abs,
      abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · rw [mem_unitSquare_iff]
    exact ⟨(lt_min (half_pos hδ) (by norm_num)).le, (min_le_right _ _).trans (by norm_num),
      le_rfl, by norm_num⟩
  · exact lt_min (half_pos hδ) (by norm_num)

/-- Along the invariant axis `x = 0` (`0 ≤ z₀ < 1`), when `w < -1` every trajectory converges
to `C₀(0, 0)`, exhibiting the non-hyperbolic saddle behavior in Table 3 (`C₀` attracts along
`x = 0` and repels along `z = 0`). -/
theorem model3_C₀_edge_z_tendsto {w : ℝ} (hw : w < -1) (β : ℝ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hx₀ : p₀.1 = 0) (hz₀ : p₀.2 < 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model3C₀) := by
  have hγ0 : ODE.IsGlobalForwardODESol (model3Reg w β) univ (γ 0) γ := by rwa [hγ.apply_zero]
  have hunit : ∀ t ≥ 0, γ t ∈ unitSquare := fun t ht ↦
    unitSquare_positivelyInvariant_model3Reg w β γ hγ0 (by rwa [hγ.apply_zero]) t ht
  have hx_zero : ∀ t ≥ 0, (γ t).1 = 0 := fun t ht ↦
    invariant_x_zero_model3Reg w β γ hγ0 (by rwa [hγ.apply_zero]) t ht
  have hz_cont : ContinuousOn (fun u ↦ (γ u).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hγ.continuousOn
  have hz_deriv : ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ (γ u).2)
      ((3 / 2) * (1 + w) * (γ s).2 ^ 2 * (1 - (γ s).2)) (Ici s) s := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun u ↦ (γ u).2) (model3Reg w β (γ s)).2 (Ici s) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ.hasDerivWithinAt_Ici hs)
    refine hd.congr_deriv ?_
    rw [model3Reg_apply, hx_zero s hs]
    ring
  have hz_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (γ b).2 ≤ (γ a).2 := fun a b ha hab ↦ by
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun u ↦ (γ (u + a)).2)
      (y' := fun u ↦ (3 / 2) * (1 + w) * (γ (u + a)).2 ^ 2 * (1 - (γ (u + a)).2))
      (B := (γ a).2)
      (hz_cont.comp (continuous_id.add continuous_const).continuousOn
        fun u hu ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hu) ha))
      (fun u hu ↦ by
        have hmaps : MapsTo (fun s ↦ s + a) (Ici u) (Ici (u + a)) :=
          fun s hs ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hs) le_rfl)
        exact ((hz_deriv (u + a) (add_nonneg hu ha)).scomp u
          ((hasDerivAt_id' u).add_const a).hasDerivWithinAt hmaps).congr_deriv (one_smul _ _))
      (by simp) fun u hu _ ↦ by
        obtain ⟨_, _, hz0, hz1⟩ := mem_unitSquare_iff.mp (hunit (u + a) (add_nonneg hu ha))
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (by linarith)) (sq_nonneg _)) (by linarith)
    have h1 := hbar (b - a) (sub_nonneg.mpr hab)
    simpa only [sub_add_cancel] using h1
  let S : Set ℝ := (fun t ↦ (γ t).2) '' Ici 0
  let L : ℝ := sInf S
  have hS_ne : S.Nonempty := ⟨(γ 0).2, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (mem_unitSquare_iff.mp (hunit t ht)).2.2.1⟩
  have hL_nn : 0 ≤ L :=
    le_csInf hS_ne fun _ ⟨t, ht, heq⟩ ↦ heq ▸ (mem_unitSquare_iff.mp (hunit t ht)).2.2.1
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hLT⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : L < L + ε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hle : L ≤ (γ t).2 := csInf_le hS_bdd ⟨t, hT.trans ht, rfl⟩
    have hanti : (γ t).2 ≤ (γ T).2 := hz_anti T t hT ht
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    have hz_ge : ∀ t ≥ 0, L ≤ (γ t).2 := fun t ht ↦ csInf_le hS_bdd ⟨t, ht, rfl⟩
    have hz_to_zero : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
      refine tendsto_zero_of_logistic_le (c := -((3 / 2) * (1 + w)) * L)
        (mul_pos (by linarith) hL_pos) (by rw [hγ.apply_zero]; exact hz₀)
        (fun t ht ↦ ⟨(mem_unitSquare_iff.mp (hunit t ht)).2.2.1,
          (mem_unitSquare_iff.mp (hunit t ht)).2.2.2⟩)
        hz_cont hz_deriv fun t ht ↦ ?_
      have hzt := hz_ge t ht
      have hz1 : 0 ≤ 1 - (γ t).2 := by linarith [(mem_unitSquare_iff.mp (hunit t ht)).2.2.2]
      have hz0 : 0 ≤ (γ t).2 := (mem_unitSquare_iff.mp (hunit t ht)).2.2.1
      have hc : 0 ≤ -((3 / 2) * (1 + w)) := by linarith
      calc (3 / 2) * (1 + w) * (γ t).2 ^ 2 * (1 - (γ t).2)
          = -(-((3 / 2) * (1 + w)) * (γ t).2) * (γ t).2 * (1 - (γ t).2) := by ring
        _ ≤ -(-((3 / 2) * (1 + w)) * L) * (γ t).2 * (1 - (γ t).2) := by
            have hmul : -((3 / 2) * (1 + w)) * L ≤ -((3 / 2) * (1 + w)) * (γ t).2 :=
              mul_le_mul_of_nonneg_left hzt hc
            nlinarith [mul_nonneg hz0 hz1]
    have hEq : L = 0 := tendsto_nhds_unique hz_lim hz_to_zero
    exact hne hEq
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hx_zero t ht).symm)
  rw [model3C₀_def]
  exact hx_lim.prodMk_nhds (hL_zero ▸ hz_lim)

/-- `C₁(1, 0)` is locally asymptotically stable for all `w` when `β > 0`. -/
theorem model3_C₁_isLocallyAsymptoticallyStable (w : ℝ) {β : ℝ} (hβ : 0 < β) :
    ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₁ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model3Reg_C₁ w β)
    (model3_jacobian_C₁ w β).1 (Or.inl rfl) (by simp; linarith) (by simp; linarith)

/-- `C₂(0, 1)` is locally asymptotically stable when `-1 < w < 0`. -/
theorem model3_C₂_isLocallyAsymptoticallyStable {w : ℝ} (hw1 : -1 < w) (hw0 : w < 0)
    (β : ℝ) :
    ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₂ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model3Reg_C₂ w β)
    (model3_jacobian_C₂ w β).1 (Or.inl rfl) (by simp; linarith) (by simp; linarith)

/-- `C₂(0, 1)` is unstable in `unitSquare` (saddle) when `w < -1`. -/
theorem model3_C₂_not_isLyapunovStableIn_of_lt {w : ℝ} (hw : w < -1) (β : ℝ) :
    ¬ ODE.IsLyapunovStableIn (model3Reg w β) unitSquare model3C₂ := by
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * ((1 + w) * z)
  have hg : LocallyLipschitzOn univ g := by
    have hcd : ContDiff ℝ 1 g := by
      have hid : ContDiff ℝ 1 (fun z : ℝ ↦ z) := contDiff_id
      exact ((contDiff_const.mul hid).mul (contDiff_const.sub hid)).mul
        (contDiff_const.mul hid)
    exact locallyLipschitzOn_univ_of_contDiff hcd
  rw [model3C₂_def]
  refine not_isLyapunovStableIn_edge_z_sub (f := model3Reg w β) (g := g)
    (S := unitSquare) (x₀ := 0) (z₀ := 1) (r₀ := 1 / 2) (by norm_num) hg
    (fun z ↦ by rw [model3Reg_apply]; ext <;> simp [g])
    (fun z hz hz_lt ↦ by
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hz_lt)] at hz
      dsimp only [g]
      have hz_pos : 0 < z := by linarith
      have h1z : 0 < 1 - z := sub_pos.mpr hz_lt
      have hw1 : (1 + w) * z < 0 := mul_neg_of_neg_of_pos (by linarith) hz_pos
      nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hz_pos) h1z])
    (fun δ hδ ↦ ?_)
  refine ⟨1 - min (δ / 2) (1 / 2), ?_, ?_, ?_⟩
  · rw [mem_ball_iff_norm, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg,
      abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · rw [mem_unitSquare_iff]
    exact ⟨le_rfl, by norm_num, by linarith [min_le_right (δ / 2) (1 / 2)],
      by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  · linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `C₂(0, 1)` is unstable in `unitSquare` (saddle) when `w > 0`. -/
theorem model3_C₂_not_isLyapunovStableIn_of_pos {w : ℝ} (hw : 0 < w) (β : ℝ) :
    ¬ ODE.IsLyapunovStableIn (model3Reg w β) unitSquare model3C₂ := by
  let g : ℝ → ℝ := fun x ↦ 3 * w * x * (1 - x)
  rw [model3C₂_def]
  refine not_isLyapunovStableIn_edge_x_add (f := model3Reg w β) (g := g)
    (S := unitSquare) (x₀ := 0) (z₀ := 1) (r₀ := 1 / 2) (by norm_num)
    (locallyLipschitzOn_const_mul_id_mul_one_sub (3 * w))
    (fun x ↦ by rw [model3Reg_apply]; ext <;> simp [g]; ring)
    (fun x hx hx_pos ↦ by
      rw [mem_closedBall_iff_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos] at hx
      dsimp only [g]
      exact mul_pos (mul_pos (mul_pos (by norm_num) hw) hx_pos) (by linarith))
    (fun δ hδ ↦ ?_)
  refine ⟨min (δ / 2) (1 / 2), ?_, ?_, ?_⟩
  · rw [mem_ball_iff_norm, sub_zero, Real.norm_eq_abs,
      abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · rw [mem_unitSquare_iff]
    exact ⟨(lt_min (half_pos hδ) (by norm_num)).le, (min_le_right _ _).trans (by norm_num),
      by norm_num, le_rfl⟩
  · exact lt_min (half_pos hδ) (by norm_num)

/-- `C₃(1, 1)` is locally asymptotically stable when `w > 0`. -/
theorem model3_C₃_isLocallyAsymptoticallyStable {w : ℝ} (hw : 0 < w) (β : ℝ) :
    ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₃ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model3Reg_C₃ w β)
    (model3_jacobian_C₃ w β).1 (Or.inl rfl) (by simp; linarith) (by simp)

/-- `C₃(1, 1)` is unstable in `unitSquare` (saddle) when `w < 0`. -/
theorem model3_C₃_not_isLyapunovStableIn_of_neg {w : ℝ} (hw : w < 0) (β : ℝ) :
    ¬ ODE.IsLyapunovStableIn (model3Reg w β) unitSquare model3C₃ := by
  let g : ℝ → ℝ := fun x ↦ 3 * w * x * (1 - x)
  rw [model3C₃_def]
  refine not_isLyapunovStableIn_edge_x_sub (f := model3Reg w β) (g := g)
    (S := unitSquare) (x₀ := 1) (z₀ := 1) (r₀ := 1 / 2) (by norm_num)
    (locallyLipschitzOn_const_mul_id_mul_one_sub (3 * w))
    (fun x ↦ by rw [model3Reg_apply]; ext <;> simp [g]; ring)
    (fun x hx hx_lt ↦ by
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hx_lt)] at hx
      dsimp only [g]
      have hx_pos : 0 < x := by linarith
      have h1x : 0 < 1 - x := sub_pos.mpr hx_lt
      nlinarith [mul_pos hx_pos h1x])
    (fun δ hδ ↦ ?_)
  refine ⟨1 - min (δ / 2) (1 / 2), ?_, ?_, ?_⟩
  · rw [mem_ball_iff_norm, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg,
      abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · rw [mem_unitSquare_iff]
    exact ⟨by linarith [min_le_right (δ / 2) (1 / 2)],
      by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)],
      by norm_num, le_rfl⟩
  · linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `C₄(1, β/(β+3))` is unstable in `unitSquare` for all `w` when `β > 0`. -/
theorem model3_C₄_not_isLyapunovStableIn (w : ℝ) {β : ℝ} (hβ : 0 < β) :
    ¬ ODE.IsLyapunovStableIn (model3Reg w β) unitSquare (model3C₄ β) := by
  let zstar : ℝ := β / (β + 3)
  let r₀ : ℝ := (1 - zstar) / 2
  have hz_pos : 0 < zstar := div_pos hβ (by linarith)
  have hz_lt : zstar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * (z - β * (1 - z) / 3)
  have hg : LocallyLipschitzOn univ g := by
    have hcd : ContDiff ℝ 1 g := by
      have hid : ContDiff ℝ 1 (fun z : ℝ ↦ z) := contDiff_id
      have h1z : ContDiff ℝ 1 (fun z : ℝ ↦ 1 - z) := contDiff_const.sub hid
      exact ((contDiff_const.mul hid).mul h1z).mul
        (hid.sub ((contDiff_const.mul h1z).div_const 3))
    exact locallyLipschitzOn_univ_of_contDiff hcd
  rw [model3C₄_apply]
  refine not_isLyapunovStableIn_edge_z_add (f := model3Reg w β) (g := g)
    (S := unitSquare) (x₀ := 1) (z₀ := zstar) (r₀ := r₀) hr₀ hg
    (fun z ↦ by rw [model3Reg_apply]; ext <;> simp [g])
    (fun z hz hz_gt ↦ by
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz_gt)] at hz
      dsimp only [g]
      have hz_lt1 : z < 1 := by dsimp [r₀] at hz; linarith
      have hfac : 0 < z - β * (1 - z) / 3 := by
        have hβ3 : β + 3 ≠ 0 := by linarith
        have hrel : z - β * (1 - z) / 3 = (β + 3) / 3 * (z - zstar) := by
          dsimp [zstar]; field_simp [hβ3]; ring
        rw [hrel]
        exact mul_pos (by linarith) (sub_pos.mpr hz_gt)
      exact mul_pos (mul_pos (mul_pos (by norm_num) (hz_pos.trans hz_gt)) (sub_pos.mpr hz_lt1))
        hfac)
    (fun δ hδ ↦ ?_)
  refine ⟨zstar + min (δ / 2) r₀, ?_, ?_, ?_⟩
  · rw [mem_ball_iff_norm, Real.norm_eq_abs, add_sub_cancel_left,
      abs_of_pos (lt_min (half_pos hδ) hr₀)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · rw [mem_unitSquare_iff]
    have hle1 : zstar + min (δ / 2) r₀ ≤ 1 := by
      have h1 : min (δ / 2) r₀ ≤ r₀ := min_le_right _ _
      dsimp [r₀] at h1
      linarith
    exact ⟨by norm_num, le_rfl,
      (hz_pos.trans (lt_add_of_pos_right _ (lt_min (half_pos hδ) hr₀))).le, hle1⟩
  · exact lt_add_of_pos_right _ (lt_min (half_pos hδ) hr₀)

/-- `C₅(0, z_c)` (`w = -1`, `β > 0`) is Lyapunov stable whenever `z_c > β / (β + 3)`. -/
theorem model3_C₅_isLyapunovStable {β z_c : ℝ} (hβ : 0 < β) (hz : β / (β + 3) < z_c) :
    ODE.IsLyapunovStable (model3Reg (-1) β) (model3C₅ z_c) := by
  let Δ : ℝ := (β + 3) * z_c - β
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    have := (div_lt_iff₀ (by linarith : 0 < β + 3)).mp hz
    linarith
  let r₀ : ℝ := min (1 / 2) (Δ / (2 * (β + 3)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (div_pos hΔ (by linarith))
  let Bz : ℝ := |z_c| + r₀
  let C : ℝ := Bz * (1 + Bz) * ((β + 3) * Bz + β) / 2
  have hC : 0 ≤ C := by dsimp [C, Bz]; positivity
  refine isLyapunovStable_center_x (model3Reg_C₅ rfl β z_c) hr₀ (by positivity : 0 < Δ / 4) hC
    fun p hp ↦ ?_
  rw [model3C₅_apply, mem_closedBall_iff_norm] at hp
  have hp1 : |p.1 - 0| ≤ r₀ := (le_max_left _ _).trans hp
  have hp2 : |p.2 - z_c| ≤ r₀ := (le_max_right _ _).trans hp
  rw [model3C₅_apply]
  dsimp only
  refine ⟨⟨(1 - p.1) * ((β + 3) * p.2 - β), ?_, ?_⟩, ?_⟩
  · rw [model3Reg_apply]; ring
  · have hx1 : 1 / 2 ≤ 1 - p.1 := by
      have : |p.1| ≤ 1 / 2 := by simpa using hp1.trans (min_le_left _ _)
      linarith [(abs_le.mp this).2]
    have hdz : (β + 3) * |p.2 - z_c| ≤ Δ / 2 := by
      have h1 : |p.2 - z_c| ≤ Δ / (2 * (β + 3)) := hp2.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ β + 3)
      have hβ3 : β + 3 ≠ 0 := by linarith
      have h3 : (β + 3) * (Δ / (2 * (β + 3))) = Δ / 2 := by field_simp [hβ3]
      linarith
    have hlin : Δ / 2 ≤ (β + 3) * p.2 - β := by
      have hab : -((β + 3) * |p.2 - z_c|) ≤ (β + 3) * (p.2 - z_c) := by
        nlinarith [neg_abs_le (p.2 - z_c)]
      have heq : (β + 3) * p.2 - β = Δ + (β + 3) * (p.2 - z_c) := by dsimp [Δ]; ring
      linarith
    nlinarith
  · rw [model3Reg_apply]
    have hfac : (3 / 2) * p.2 * (1 - p.2) * ((1 + -1 * (1 - p.1)) * p.2 -
        β * p.1 * (1 - p.2) / 3) =
        (p.2 * (1 - p.2) * ((β + 3) * p.2 - β) / 2) * (p.1 - 0) := by ring
    rw [hfac, abs_mul]
    have hp2_abs : |p.2| ≤ Bz := by
      have htri : |p.2| ≤ |p.2 - z_c| + |z_c| := by
        simpa [sub_add_cancel] using abs_add_le (p.2 - z_c) z_c
      linarith
    have h1 : |p.2 * (1 - p.2) * ((β + 3) * p.2 - β) / 2| ≤ C := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul]
      have ha : |1 - p.2| ≤ 1 + Bz := by
        have htri : |1 + (-p.2)| ≤ |(1 : ℝ)| + |-p.2| := abs_add_le (1 : ℝ) (-p.2)
        rw [← sub_eq_add_neg, abs_one, abs_neg] at htri
        linarith
      have hb : |(β + 3) * p.2 - β| ≤ (β + 3) * Bz + β := by
        have htri := abs_add_le ((β + 3) * p.2) (-β)
        rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < β + 3),
          abs_of_pos hβ] at htri
        nlinarith
      have hc : |p.2| * |1 - p.2| * |(β + 3) * p.2 - β| ≤
          Bz * (1 + Bz) * ((β + 3) * Bz + β) :=
        mul_le_mul (mul_le_mul hp2_abs ha (abs_nonneg _) (by positivity))
          hb (abs_nonneg _) (by positivity)
      dsimp [C]
      linarith
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- `C₅(0, z_c)` (`w = -1`, `β > 0`) is unstable in `unitSquare` when `0 ≤ z_c < β / (β + 3)`. -/
theorem model3_C₅_not_isLyapunovStableIn {β z_c : ℝ} (hβ : 0 < β) (hz0 : 0 ≤ z_c)
    (hz : z_c < β / (β + 3)) :
    ¬ ODE.IsLyapunovStableIn (model3Reg (-1) β) unitSquare (model3C₅ z_c) := by
  let Δ : ℝ := β - (β + 3) * z_c
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    have := (lt_div_iff₀ (by linarith : 0 < β + 3)).mp hz
    linarith
  let r₀ : ℝ := min (1 / 2) (Δ / (2 * (β + 3)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (div_pos hΔ (by linarith))
  rw [model3C₅_apply]
  refine not_isLyapunovStableIn_chetaev_x_add isOpen_univ hr₀ (subset_univ _)
    (locallyLipschitzOn_model3Reg (-1) β) (fun p hp_cb hp_gt ↦ ?_) (fun δ hδ ↦ ?_)
  · rw [mem_closedBall_iff_norm] at hp_cb
    have hp1 : |p.1 - 0| ≤ r₀ := (le_max_left _ _).trans hp_cb
    have hp2 : |p.2 - z_c| ≤ r₀ := (le_max_right _ _).trans hp_cb
    have hx_lt : p.1 < 1 := by
      have : |p.1| ≤ 1 / 2 := by simpa using hp1.trans (min_le_left _ _)
      linarith [(abs_le.mp this).2]
    have hdz : (β + 3) * |p.2 - z_c| ≤ Δ / 2 := by
      have h1 : |p.2 - z_c| ≤ Δ / (2 * (β + 3)) := hp2.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ β + 3)
      have hβ3 : β + 3 ≠ 0 := by linarith
      have h3 : (β + 3) * (Δ / (2 * (β + 3))) = Δ / 2 := by field_simp [hβ3]
      linarith
    have hlin : Δ / 2 ≤ β - (β + 3) * p.2 := by
      have hab : -((β + 3) * |p.2 - z_c|) ≤ -((β + 3) * (p.2 - z_c)) := by
        nlinarith [neg_le_abs (p.2 - z_c), le_abs_self (p.2 - z_c)]
      have heq : β - (β + 3) * p.2 = Δ - (β + 3) * (p.2 - z_c) := by dsimp [Δ]; ring
      linarith
    rw [model3Reg_apply]
    have hfac : p.1 * (1 - p.1) * (3 * (-1) * p.2 + β * (1 - p.2)) =
        p.1 * (1 - p.1) * (β - (β + 3) * p.2) := by ring
    dsimp only at hp_gt
    rw [hfac]
    exact mul_pos (mul_pos hp_gt (sub_pos.mpr hx_lt)) (by linarith)
  · refine ⟨(min (δ / 2) (1 / 2), z_c), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_norm]
      change max |min (δ / 2) (1 / 2) - 0| |z_c - z_c| < δ
      rw [sub_self, abs_zero, sub_zero, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
      exact max_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)) hδ
    · rw [mem_unitSquare_iff]
      have hz1 : z_c ≤ 1 := hz.le.trans ((div_le_one (by linarith)).mpr (by linarith))
      exact ⟨(lt_min (half_pos hδ) (by norm_num)).le, (min_le_right _ _).trans (by norm_num),
        hz0, hz1⟩
    · exact lt_min (half_pos hδ) (by norm_num)

private lemma model3_C₆_zero_not_isLyapunovStableIn {β : ℝ} (hβ : 0 < β) :
    ¬ ODE.IsLyapunovStableIn (model3Reg (-1) β) unitSquare (model3C₆ β 0) := by
  let zstar : ℝ := β / (β + 3)
  have hz_pos : 0 < zstar := div_pos hβ (by linarith)
  have hz_lt : zstar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hβ3 : β + 3 ≠ 0 := by linarith
  let ε : ℝ := min (1 / 4) (zstar / 2)
  have hε : 0 < ε := lt_min (by norm_num) (half_pos hz_pos)
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 ε hε
  let d : ℝ := min (δ / 2) ε
  have hd : 0 < d := lt_min (half_pos hδ) hε
  let p₀ : ℝ × ℝ := (d, zstar - d)
  have hp₀_int : p₀ ∈ interiorUnitSquare := by
    rw [mem_interiorUnitSquare_iff]
    refine ⟨hd, ?_, ?_, ?_⟩
    · linarith [min_le_right (δ / 2) ε, min_le_left (1 / 4) (zstar / 2)]
    · linarith [min_le_right (δ / 2) ε, min_le_right (1 / 4) (zstar / 2)]
    · linarith
  have hp₀_unit : p₀ ∈ unitSquare := interiorUnitSquare_subset_unitSquare hp₀_int
  have hp₀_ball : ‖p₀ - model3C₆ β 0‖ < δ := by
    rw [model3C₆_apply]
    change max |d - 0| |(zstar - d) - zstar| < δ
    have hd_lt : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    simpa [abs_of_pos hd] using hd_lt
  obtain ⟨γ, hγ_sol, hγ_unit, _⟩ := existsUnique_globalForward_model3Reg (-1) β hp₀_unit
  have hγ_sol0 : ODE.IsGlobalForwardODESol (model3Reg (-1) β) univ (γ 0) γ := by
    rwa [hγ_sol.apply_zero]
  have hγ_int : ∀ t ≥ 0, γ t ∈ interiorUnitSquare := fun t ht ↦
    interiorUnitSquare_positivelyInvariant_model3Reg (-1) β γ hγ_sol0
      (by rwa [hγ_sol.apply_zero]) t ht
  have hx_lt_half : ∀ t ≥ 0, (γ t).1 < 1 / 4 := fun t ht ↦ by
    have hγ_loc : ODE.IsLocalForwardODESol (model3Reg (-1) β) univ (γ 0) t γ :=
      hγ_sol0.restrict_Icc ht
    have hγ_ball : ‖γ t - model3C₆ β 0‖ < ε :=
      hδ_stab t ht γ hγ_loc (by rwa [hγ_sol.apply_zero])
        (by rwa [hγ_sol.apply_zero]) t ⟨ht, le_rfl⟩
    have hnorm : ‖γ t - model3C₆ β 0‖ < 1 / 4 := hγ_ball.trans_le (min_le_left _ _)
    rw [model3C₆_apply] at hnorm
    have h1 : |(γ t).1 - 0| < 1 / 4 := (le_max_left _ _).trans_lt hnorm
    rw [sub_zero] at h1
    exact (abs_lt.mp h1).2
  have hz_cont : ContinuousOn (fun u ↦ (γ u).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hγ_sol.continuousOn
  have hx_cont : ContinuousOn (fun u ↦ (γ u).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hγ_sol.continuousOn
  have hz_deriv : ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ (γ u).2)
      ((model3Reg (-1) β (γ s)).2) (Ici s) s := fun s hs ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hγ_sol.hasDerivWithinAt_Ici hs)
  have hz_lt_star : ∀ t ≥ 0, (γ t).2 < zstar := fun t ht ↦ by
    have hneg := neg_on_Icc_of_hasDerivWithinAt_mul
      (y := fun u ↦ (γ u).2 - zstar)
      (g := fun u ↦ (1 / 2) * (γ u).1 * (γ u).2 * (1 - (γ u).2) * (β + 3)) ht
      (hz_cont.mono Icc_subset_Ici_self |>.sub continuousOn_const)
      ((((continuousOn_const.mul (hx_cont.mono Icc_subset_Ici_self)).mul
        (hz_cont.mono Icc_subset_Ici_self)).mul
        (continuousOn_const.sub (hz_cont.mono Icc_subset_Ici_self))).mul continuousOn_const)
      (fun s hs ↦ by
        refine ((hz_deriv s hs.1).sub_const zstar).congr_deriv ?_
        rw [model3Reg_apply]; dsimp [zstar]; field_simp [hβ3]; ring)
      (by rw [hγ_sol.apply_zero]; dsimp [p₀]; linarith) t ⟨ht, le_rfl⟩
    linarith
  have hz_dec : ∀ t ≥ 0, (γ t).2 ≤ zstar - d :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hz_cont hz_deriv
      (by rw [hγ_sol.apply_zero]) fun s hs _ ↦ by
        obtain ⟨hx0, _, hz0, hz1⟩ := mem_interiorUnitSquare_iff.mp (hγ_int s hs)
        have hzs : (γ s).2 < zstar := hz_lt_star s hs
        rw [model3Reg_apply]
        have hfac : (3 / 2) * (γ s).2 * (1 - (γ s).2) *
            ((1 + -1 * (1 - (γ s).1)) * (γ s).2 - β * (γ s).1 * (1 - (γ s).2) / 3) =
            (1 / 2) * (γ s).1 * (γ s).2 * (1 - (γ s).2) * ((β + 3) * ((γ s).2 - zstar)) := by
          dsimp [zstar]; field_simp [hβ3]; ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0.le) hz0.le) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge
      (y' := fun s ↦ (model3Reg (-1) β (γ s)).1) (c := (β + 3) * d) (by positivity)
      (by rw [hγ_sol.apply_zero]; exact hd)
      (fun t ht ↦ ⟨(mem_unitSquare_iff.mp (hγ_unit t ht)).1,
        (mem_unitSquare_iff.mp (hγ_unit t ht)).2.1⟩) hx_cont
      (fun s hs ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ_sol.hasDerivWithinAt_Ici hs))
      fun s hs ↦ ?_
    obtain ⟨hx0, _, _, _⟩ := mem_unitSquare_iff.mp (hγ_unit s hs)
    have hzd : d ≤ zstar - (γ s).2 := by linarith [hz_dec s hs]
    rw [model3Reg_apply]
    have hfac : (γ s).1 * (1 - (γ s).1) * (3 * (-1) * (γ s).2 + β * (1 - (γ s).2)) =
        (β + 3) * (zstar - (γ s).2) * (γ s).1 * (1 - (γ s).1) := by
      dsimp [zstar]; field_simp [hβ3]; ring
    rw [hfac]
    have hprod : 0 ≤ (γ s).1 * (1 - (γ s).1) := mul_nonneg hx0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hzd (by linarith : 0 ≤ β + 3)]
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hx_lim (1 / 2) (by norm_num)
  have ht0 : 0 ≤ max T 0 := le_max_right _ _
  have hdist := hT (max T 0) (le_max_left _ _)
  rw [Real.dist_eq, abs_lt] at hdist
  linarith [hx_lt_half (max T 0) ht0]

/-- `C₆(x_c, β/(β+3))` (`w = -1`, `β > 0`) is unstable in `unitSquare` for `0 ≤ x_c ≤ 1`. -/
theorem model3_C₆_not_isLyapunovStableIn {β x_c : ℝ} (hβ : 0 < β) (hx0 : 0 ≤ x_c)
    (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model3Reg (-1) β) unitSquare (model3C₆ β x_c) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · exact model3_C₆_zero_not_isLyapunovStableIn hβ
  let zstar : ℝ := β / (β + 3)
  have hz_pos : 0 < zstar := div_pos hβ (by linarith)
  have hz_lt : zstar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let r₀ : ℝ := min (x_c / 2) (min (zstar / 2) ((1 - zstar) / 2))
  have hr₀ : 0 < r₀ := lt_min (half_pos hx_pos) (lt_min (half_pos hz_pos) (by linarith))
  rw [model3C₆_apply]
  refine not_isLyapunovStableIn_chetaev_z_add isOpen_univ hr₀ (subset_univ _)
    (locallyLipschitzOn_model3Reg (-1) β) (fun p hp_cb hp_gt ↦ ?_) (fun δ hδ ↦ ?_)
  · rw [mem_closedBall_iff_norm] at hp_cb
    have hp1 : |p.1 - x_c| ≤ r₀ := (le_max_left _ _).trans hp_cb
    have hp2 : |p.2 - zstar| ≤ r₀ := (le_max_right _ _).trans hp_cb
    have hx_p : 0 < p.1 := by
      have : |p.1 - x_c| ≤ x_c / 2 := hp1.trans (min_le_left _ _)
      linarith [(abs_le.mp this).1]
    have hz_p : 0 < p.2 := by
      have : |p.2 - zstar| ≤ zstar / 2 := hp2.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(abs_le.mp this).1]
    have hz_l : p.2 < 1 := by
      have : |p.2 - zstar| ≤ (1 - zstar) / 2 :=
        hp2.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(abs_le.mp this).2]
    rw [model3Reg_apply]
    dsimp only at hp_gt
    have hfac : (3 / 2) * p.2 * (1 - p.2) *
        ((1 + -1 * (1 - p.1)) * p.2 - β * p.1 * (1 - p.2) / 3) =
        (1 / 2) * p.1 * p.2 * (1 - p.2) * ((β + 3) * (p.2 - zstar)) := by
      have hβ3 : β + 3 ≠ 0 := by linarith
      dsimp [zstar]; field_simp [hβ3]; ring
    rw [hfac]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hx_p) hz_p) (sub_pos.mpr hz_l))
      (mul_pos (by linarith) (sub_pos.mpr hp_gt))
  · let dz : ℝ := min (δ / 2) ((1 - zstar) / 2)
    have hdz : 0 < dz := lt_min (half_pos hδ) (by linarith)
    refine ⟨(x_c, zstar + dz), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_norm]
      change max |x_c - x_c| |zstar + dz - zstar| < δ
      rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hdz]
      exact max_lt hδ ((min_le_left _ _).trans_lt (half_lt_self hδ))
    · rw [mem_unitSquare_iff]
      exact ⟨hx0, hx1, (hz_pos.trans (lt_add_of_pos_right _ hdz)).le,
        by linarith [min_le_right (δ / 2) ((1 - zstar) / 2)]⟩
    · exact lt_add_of_pos_right _ hdz

/-- `C₇(x_c, 1)` (`w = 0`) is Lyapunov stable for all `x_c` and `β`. -/
theorem model3_C₇_isLyapunovStable (β x_c : ℝ) :
    ODE.IsLyapunovStable (model3Reg 0 β) (model3C₇ x_c) := by
  let B : ℝ := |β| * (|x_c| + 1) + 1
  have hB : 0 < B := by positivity
  let r₀ : ℝ := min (1 / 2) (3 / (4 * B))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (div_pos (by norm_num) (by positivity))
  let C : ℝ := (|x_c| + 1) * (1 + |x_c| + 1) * |β|
  have hC : 0 ≤ C := by positivity
  refine isLyapunovStable_center_z (model3Reg_C₇ rfl β x_c) hr₀
    (by norm_num : (0 : ℝ) < 3 / 16) hC fun p hp ↦ ?_
  rw [model3C₇_apply, mem_closedBall_iff_norm] at hp
  have hp1 : |p.1 - x_c| ≤ r₀ := (le_max_left _ _).trans hp
  have hp2 : |p.2 - 1| ≤ r₀ := (le_max_right _ _).trans hp
  rw [model3C₇_apply]
  have hr1 : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr2 : r₀ ≤ 3 / (4 * B) := min_le_right _ _
  have hx_bound : |p.1| ≤ |x_c| + 1 := by
    have htri : |p.1| ≤ |p.1 - x_c| + |x_c| := by
      simpa [sub_add_cancel] using abs_add_le (p.1 - x_c) x_c
    linarith
  refine ⟨⟨(3 / 2) * p.2 * (p.2 - β * p.1 * (1 - p.2) / 3), ?_, ?_⟩, ?_⟩
  · rw [model3Reg_apply]; ring
  · have hp2_ge : 1 / 2 ≤ p.2 := by linarith [(abs_le.mp (hp2.trans hr1)).1]
    have hterm_le : |β * p.1 * (1 - p.2) / 3| ≤ 1 / 4 := by
      have h1z : |1 - p.2| ≤ r₀ := by simpa [abs_sub_comm] using hp2
      have hprod : |β| * |p.1| * |1 - p.2| ≤ B * r₀ := by
        have hbx : |β| * |p.1| ≤ B := by
          have : |β| * |p.1| ≤ |β| * (|x_c| + 1) :=
            mul_le_mul_of_nonneg_left hx_bound (abs_nonneg _)
          dsimp [B]; linarith
        exact (mul_le_mul hbx h1z (abs_nonneg _) hB.le)
      have hBr : B * r₀ ≤ 3 / 4 := by
        calc B * r₀ ≤ B * (3 / (4 * B)) := mul_le_mul_of_nonneg_left hr2 hB.le
          _ = 3 / 4 := by field_simp [hB.ne']
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_mul]
      linarith
    have hdiff : 1 / 4 ≤ p.2 - β * p.1 * (1 - p.2) / 3 := by
      linarith [(abs_le.mp hterm_le).2]
    nlinarith
  · rw [model3Reg_apply]
    have hfac : p.1 * (1 - p.1) * (3 * 0 * p.2 + β * (1 - p.2)) =
        -(p.1 * (1 - p.1) * β) * (p.2 - 1) := by ring
    rw [hfac, abs_mul, abs_neg]
    have h1x : |1 - p.1| ≤ 1 + |x_c| + 1 := by
      have htri : |1 + (-p.1)| ≤ |(1 : ℝ)| + |-p.1| := abs_add_le (1 : ℝ) (-p.1)
      rw [← sub_eq_add_neg, abs_one, abs_neg] at htri
      linarith
    have hcoef : |p.1 * (1 - p.1) * β| ≤ C := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hx_bound h1x (abs_nonneg _) (by positivity))
        (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

end Papers.arxiv_2502_03256
