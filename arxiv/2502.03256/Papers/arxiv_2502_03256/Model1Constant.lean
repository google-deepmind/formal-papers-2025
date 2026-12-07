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

/-!
# Model 1: Constant Particle Creation Rate `Γ = Γ₀`

Formalization of Section 3.1 and Table 1 of Halder,
de Haro, Pan, Saha, and Chakraborty (*Matter Creation Cosmologies and Accelerated Expansion*,
`arXiv:2502.03256v2`).

## Main declarations

* `model1RHS`, `model1Reg`, `model1Decel`, `model1Separatrix`, `model1_autonomous_reduction`:
  autonomous system (`\ref{DS-1}`), regularized system (`\ref{RG-DS-1}`), deceleration parameter,
  present-day acceleration condition, and `w = -1` separatrix function.
* `contDiff_model1Reg`, `locallyLipschitzOn_model1Reg`,
  `unitSquare_positivelyInvariant_model1Reg`, `interiorUnitSquare_positivelyInvariant_model1Reg`,
  `existsUnique_globalForward_model1Reg`: smoothness, positive invariance of `R = [0, 1]^2` and
  `(0, 1)^2`, and global well-posedness.
* `model1A₀`..`model1A₇` (`model1A₀_def`, `model1A₁_def`, `model1A₂_def`, `model1A₃_def`,
  `model1A₄_def`, `model1A₅_def`, `model1A₆_def`, `model1A₇_def`): Table 1 equilibria, complete
  classification in `[0, 1]^2` for `α > 0`, cosmological density/deceleration values, Jacobians,
  and `charpoly` eigenvalues.
* Stability and physical-domain instability (`¬ ODE.IsLyapunovStableIn ... unitSquare`) of
  `A₀..A₇`, including refutation of the Section 3.1 `w = 0` prose slip claiming `A₃` is globally
  stable.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Table 1 and Section 3.1,
  Eqs. (`\ref{DS-1}`)–(`\ref{RG-DS-1}`).
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. System Definitions, Deceleration Parameter, and Autonomous Reduction -/

/-- Autonomous vector field (`\ref{DS-1}`) for Model 1 (`Γ = Γ₀`, `α = Γ₀ / H₀`) in `(x, z)`
with respect to `N = ln a`. -/
noncomputable def model1RHS (w α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w + α * p.2 / (1 - p.2)),
    (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - α * p.1 * p.2 / (3 * (1 - p.2))))

theorem model1RHS_def (w α : ℝ) :
    model1RHS w α = fun p : ℝ × ℝ ↦
      (p.1 * (1 - p.1) * (3 * w + α * p.2 / (1 - p.2)),
        (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - α * p.1 * p.2 / (3 * (1 - p.2)))) := by
  rfl

@[simp] theorem model1RHS_apply (w α : ℝ) (p : ℝ × ℝ) :
    model1RHS w α p =
      (p.1 * (1 - p.1) * (3 * w + α * p.2 / (1 - p.2)),
        (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - α * p.1 * p.2 / (3 * (1 - p.2)))) := by
  rfl

/-- Regularized autonomous vector field (`\ref{RG-DS-1}`) for Model 1 in rescaled time `τ`
(`dN = (1 - z) dτ`). -/
noncomputable def model1Reg (w α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
    (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3))

theorem model1Reg_def (w α : ℝ) :
    model1Reg w α = fun p : ℝ × ℝ ↦
      (p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
        (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rfl

@[simp] theorem model1Reg_apply (w α : ℝ) (p : ℝ × ℝ) :
    model1Reg w α p =
      (p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
        (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rfl

/-- Deceleration parameter `q = (1 + 3 * w * (1 - x) - α * x * z / (1 - z)) / 2` for Model 1. -/
noncomputable def model1Decel (w α x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - α * x * z / (1 - z)) / 2

theorem model1Decel_def (w α : ℝ) :
    model1Decel w α = fun x z : ℝ ↦ (1 + 3 * w * (1 - x) - α * x * z / (1 - z)) / 2 := by
  rfl

@[simp] theorem model1Decel_apply (w α x z : ℝ) :
    model1Decel w α x z = (1 + 3 * w * (1 - x) - α * x * z / (1 - z)) / 2 := by
  rfl

/-- Exact invariant `Φ(x, z) = z / ((1 - z) * √(1 - x))` for Model 1 when `w = -1`. -/
noncomputable def model1Separatrix (p : ℝ × ℝ) : ℝ :=
  p.2 / ((1 - p.2) * Real.sqrt (1 - p.1))

theorem model1Separatrix_def :
    model1Separatrix = fun p : ℝ × ℝ ↦ p.2 / ((1 - p.2) * Real.sqrt (1 - p.1)) := by
  rfl

@[simp] theorem model1Separatrix_apply (p : ℝ × ℝ) :
    model1Separatrix p = p.2 / ((1 - p.2) * Real.sqrt (1 - p.1)) := by
  rfl

/-- Separatrix curve equivalence on `[0, 1) × (0, 1)`:
`Φ(x, z) = 3 / α ↔ z = (3 / α) * (1 - z) * √(1 - x)`. -/
theorem model1Separatrix_eq_iff {α : ℝ} {p : ℝ × ℝ} (hx : p.1 < 1) (hz : p.2 ≠ 1) :
    model1Separatrix p = 3 / α ↔ p.2 = (3 / α) * (1 - p.2) * Real.sqrt (1 - p.1) := by
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  have hsq : Real.sqrt (1 - p.1) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx)).ne'
  rw [model1Separatrix_apply, div_eq_iff (mul_ne_zero h1z hsq)]
  ring_nf

/-- Equivalence between `model1RHS` and `(1 - z)⁻¹ • model1Reg` away from `z = 1`. -/
theorem model1RHS_eq_inv_mul_model1Reg {w α : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    model1RHS w α p = (1 - p.2)⁻¹ • model1Reg w α p := by
  have hz1 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp only [model1RHS_apply, model1Reg_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hz1]

/-- Present-day acceleration condition (`z = 1/2`):
`q < 0 ↔ (1 - α) * x + (1 + 3 * w) * (1 - x) < 0`. -/
theorem model1Decel_present_neg_iff (w α x : ℝ) :
    model1Decel w α x (1 / 2) < 0 ↔ (1 - α) * x + (1 + 3 * w) * (1 - x) < 0 := by
  have h : model1Decel w α x (1 / 2) = ((1 - α) * x + (1 + 3 * w) * (1 - x)) / 2 := by
    rw [model1Decel_apply]
    ring
  rw [h]
  constructor <;> intro hh <;> linarith

/-- Specialization of `autonomous_ode_reduction` to constant creation rate `Γ = Γ₀` with
`α = Γ₀ / H₀`. -/
theorem model1_autonomous_reduction
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - Γ₀ / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure Γ₀ (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let α := Γ₀ / H₀
    HasDerivAt x (H t * (model1RHS w α (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model1RHS w α (x t, z t)).2) t ∧
    decelerationParam (H t) ((add t * a t - ad t * ad t) / a t ^ 2) =
      model1Decel w α (x t) (z t) ∧
    effectiveDMEoS Γ₀ (H t) = -(α * z t / (3 * (1 - z t))) := by
  intro H x z α
  obtain ⟨hx', hz'⟩ := autonomous_ode_reduction (Γ := fun _ ↦ Γ₀) ha hH hH₀ hsum ha' had'
    hdm' hcons_dm hfried1 hfried2
  obtain ⟨hz_ne_one, hHz⟩ := hubble_eq_of_dimlessZ hH hsum hH₀
  dsimp only [H, x, z, α] at hx' hz' hz_ne_one hHz ⊢
  have hz1 : 1 - dimlessZ H₀ (ad t / a t) ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  have hz0 : dimlessZ H₀ (ad t / a t) ≠ 0 := by
    rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have hΓH : Γ₀ / (ad t / a t) = (Γ₀ / H₀) * dimlessZ H₀ (ad t / a t) /
      (1 - dimlessZ H₀ (ad t / a t)) := by
    conv_lhs => rw [hHz]
    field_simp [hH₀, hz1, hz0]
  have hdec := decelerationParam_two_fluid hH hH₀ hsum hfried1 hfried2
  dsimp only at hdec
  have heos : effectiveDMEoS Γ₀ (ad t / a t) =
      -((Γ₀ / H₀) * dimlessZ H₀ (ad t / a t) / (3 * (1 - dimlessZ H₀ (ad t / a t)))) := by
    rw [effectiveDMEoS_def, show Γ₀ / (3 * (ad t / a t)) = (Γ₀ / (ad t / a t)) / 3 by ring, hΓH]
    field_simp [hz1]
  refine ⟨?_, ?_, ?_, heos⟩
  · rw [model1RHS_apply, ← hΓH]; exact hx'
  · have hz_coeff : Γ₀ * dimlessX κ (ρ_dm t) (ad t / a t) / (3 * (ad t / a t)) =
        (Γ₀ / H₀) * dimlessX κ (ρ_dm t) (ad t / a t) * dimlessZ H₀ (ad t / a t) /
          (3 * (1 - dimlessZ H₀ (ad t / a t))) := by
      rw [show Γ₀ * dimlessX κ (ρ_dm t) (ad t / a t) / (3 * (ad t / a t)) =
        (Γ₀ / (ad t / a t)) * dimlessX κ (ρ_dm t) (ad t / a t) / 3 by ring, hΓH]
      field_simp [hz1]
    rw [model1RHS_apply, ← hz_coeff]
    exact hz'
  · rw [hdec, model1Decel_apply]
    have hnum : Γ₀ * dimlessX κ (ρ_dm t) (ad t / a t) * dimlessZ H₀ (ad t / a t) /
          ((1 - dimlessZ H₀ (ad t / a t)) * H₀) =
        (Γ₀ / H₀) * dimlessX κ (ρ_dm t) (ad t / a t) * dimlessZ H₀ (ad t / a t) /
          (1 - dimlessZ H₀ (ad t / a t)) := by
      field_simp [hH₀, hz1]
    rw [hnum]

/-! ### 2. Regularity, Positive Invariance, and Global Well-Posedness -/

theorem contDiff_model1Reg (w α : ℝ) : ContDiff ℝ 1 (model1Reg w α) := by
  have hx : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hz : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have h1x : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 1 - p.1) := contDiff_const.sub hx
  have h1z : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 1 - p.2) := contDiff_const.sub hz
  have hf₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2)) :=
    (hx.mul h1x).mul ((contDiff_const.mul h1z).add (contDiff_const.mul hz))
  have hf₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) :=
    (((contDiff_const.mul hz).mul h1z).mul
      (((contDiff_const.add (contDiff_const.mul h1x)).mul h1z).sub
        (((contDiff_const.mul hx).mul hz).div_const 3)))
  rw [model1Reg_def]
  exact hf₁.prodMk hf₂

theorem locallyLipschitzOn_model1Reg (w α : ℝ) : LocallyLipschitzOn univ (model1Reg w α) :=
  locallyLipschitzOn_univ_of_contDiff (contDiff_model1Reg w α)

theorem unitSquare_positivelyInvariant_model1Reg (w α : ℝ) :
    ODE.IsPositivelyInvariant (model1Reg w α) unitSquare :=
  unitSquare_positivelyInvariant_of_factored
    (g₁ := fun p ↦ 3 * w * (1 - p.2) + α * p.2)
    (g₂ := fun p ↦ (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3))
    (by fun_prop) (by fun_prop) (fun p ↦ rfl) (fun p ↦ by simp [model1Reg_apply]; ring)

theorem interiorUnitSquare_positivelyInvariant_model1Reg (w α : ℝ) :
    ODE.IsPositivelyInvariant (model1Reg w α) interiorUnitSquare :=
  interiorUnitSquare_positivelyInvariant_of_factored
    (g₁ := fun p ↦ 3 * w * (1 - p.2) + α * p.2)
    (g₂ := fun p ↦ (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3))
    (by fun_prop) (by fun_prop) (fun p ↦ rfl) (fun p ↦ by simp [model1Reg_apply]; ring)

theorem existsUnique_globalForward_model1Reg (w α : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ γ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ ∧
      (∀ t ∈ Ici 0, γ t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ δ → EqOn δ γ (Ici 0) :=
  existsUnique_globalForward_unitSquare (locallyLipschitzOn_model1Reg w α)
    (g₁ := fun p ↦ 3 * w * (1 - p.2) + α * p.2)
    (g₂ := fun p ↦ (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3))
    (by fun_prop) (by fun_prop) (fun p ↦ by simp [model1Reg_apply])
    (fun p ↦ by simp [model1Reg_apply]; ring) hp₀

theorem model1_x_continuousOn {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) :
    ContinuousOn (fun t ↦ (γ t).1) (Ici 0) :=
  continuous_fst.comp_continuousOn hγ.continuousOn

theorem model1_z_continuousOn {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) :
    ContinuousOn (fun t ↦ (γ t).2) (Ici 0) :=
  continuous_snd.comp_continuousOn hγ.continuousOn

theorem model1_x_hasDerivWithinAt {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ (γ u).1) ((model1Reg w α (γ t)).1) (Ici t) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ.hasDerivWithinAt_Ici ht)

theorem model1_z_hasDerivWithinAt {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ (γ u).2) ((model1Reg w α (γ t)).2) (Ici t) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ.hasDerivWithinAt_Ici ht)

theorem model1_x_pos {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) (hx0 : 0 < p₀.1) :
    ∀ t ≥ 0, 0 < (γ t).1 := fun t ht ↦
  pos_on_Icc_of_hasDerivWithinAt_mul ht
    ((model1_x_continuousOn hγ).mono (Icc_subset_Ici_self))
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (1 - p.1) * (3 * w * (1 - p.2) + α * p.2)).continuousOn.comp
      (hγ.continuousOn.mono (Icc_subset_Ici_self)) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ (model1_x_hasDerivWithinAt hγ hs.1).congr_deriv (by
      simp only [model1Reg_apply, Function.comp_apply]; ring))
    (by simpa [hγ.apply_zero] using hx0) t ⟨ht, le_rfl⟩

theorem model1_x_lt_one {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) (hx1 : p₀.1 < 1) :
    ∀ t ≥ 0, (γ t).1 < 1 := fun t ht ↦ by
  have h := pos_on_Icc_of_hasDerivWithinAt_mul ht
    ((continuousOn_const.sub (model1_x_continuousOn hγ)).mono (Icc_subset_Ici_self))
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -p.1 * (3 * w * (1 - p.2) + α * p.2)).continuousOn.comp
      (hγ.continuousOn.mono (Icc_subset_Ici_self)) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ ((model1_x_hasDerivWithinAt hγ hs.1).const_sub 1).congr_deriv (by
      simp only [model1Reg_apply, Function.comp_apply, Pi.sub_apply]; ring))
    (by simpa [hγ.apply_zero] using sub_pos.mpr hx1) t ⟨ht, le_rfl⟩
  change 0 < 1 - (γ t).1 at h
  linarith

theorem model1_x_eq_one {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) (hx1 : p₀.1 = 1) :
    ∀ t ≥ 0, (γ t).1 = 1 := fun t ht ↦
  local_x_eq_one_of_factored (hγ.restrict_Icc ht) (by simpa [hγ.apply_zero] using hx1)
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 3 * w * (1 - p.2) + α * p.2).continuousOn
    (fun p _ ↦ rfl) t ⟨ht, le_rfl⟩

theorem model1_x_eq_zero {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) (hx0 : p₀.1 = 0) :
    ∀ t ≥ 0, (γ t).1 = 0 := fun t ht ↦
  local_x_eq_zero_of_factored (hγ.restrict_Icc ht) (by simpa [hγ.apply_zero] using hx0)
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 3 * w * (1 - p.2) + α * p.2).continuousOn
    (fun p _ ↦ rfl) t ⟨ht, le_rfl⟩

theorem model1_z_pos {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) (hz0 : 0 < p₀.2) :
    ∀ t ≥ 0, 0 < (γ t).2 := fun t ht ↦
  pos_on_Icc_of_hasDerivWithinAt_mul ht
    ((model1_z_continuousOn hγ).mono (Icc_subset_Ici_self))
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (3 / 2) * (1 - p.2) *
      ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)).continuousOn.comp
      (hγ.continuousOn.mono (Icc_subset_Ici_self)) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ (model1_z_hasDerivWithinAt hγ hs.1).congr_deriv (by
      simp only [model1Reg_apply, Function.comp_apply]; ring))
    (by simpa [hγ.apply_zero] using hz0) t ⟨ht, le_rfl⟩

theorem model1_z_lt_one {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) (hz1 : p₀.2 < 1) :
    ∀ t ≥ 0, (γ t).2 < 1 := fun t ht ↦ by
  have h := pos_on_Icc_of_hasDerivWithinAt_mul ht
    ((continuousOn_const.sub (model1_z_continuousOn hγ)).mono (Icc_subset_Ici_self))
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ -(3 / 2) * p.2 *
      ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)).continuousOn.comp
      (hγ.continuousOn.mono (Icc_subset_Ici_self)) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ ((model1_z_hasDerivWithinAt hγ hs.1).const_sub 1).congr_deriv (by
      simp only [model1Reg_apply, Function.comp_apply, Pi.sub_apply]; ring))
    (by simpa [hγ.apply_zero] using sub_pos.mpr hz1) t ⟨ht, le_rfl⟩
  change 0 < 1 - (γ t).2 at h
  linarith

theorem model1_z_eq_zero {w α : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) (hz0 : p₀.2 = 0) :
    ∀ t ≥ 0, (γ t).2 = 0 := fun t ht ↦
  local_z_eq_zero_of_factored (hγ.restrict_Icc ht) (by simpa [hγ.apply_zero] using hz0)
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)).continuousOn
    (fun p _ ↦ by simp [model1Reg_apply]; ring) t ⟨ht, le_rfl⟩

/-! ### 3. Critical Points, Classification, and Cosmological Parameters (Table 1) -/

/-- Critical point `A₀ = (0, 0)` (second-fluid dominated). -/
def model1A₀ : ℝ × ℝ := (0, 0)
theorem model1A₀_def :
    model1A₀ = (0, 0) := by
  rfl

/-- Critical point `A₁ = (1, 0)` (dark-matter dominated). -/
def model1A₁ : ℝ × ℝ := (1, 0)
theorem model1A₁_def :
    model1A₁ = (1, 0) := by
  rfl

/-- Critical point `A₂ = (0, 1)` (second-fluid dominated, `z = 1` boundary). -/
def model1A₂ : ℝ × ℝ := (0, 1)
theorem model1A₂_def :
    model1A₂ = (0, 1) := by
  rfl

/-- Critical point `A₃ = (1, 1)` (dark-matter dominated, `z = 1` boundary). -/
def model1A₃ : ℝ × ℝ := (1, 1)
theorem model1A₃_def :
    model1A₃ = (1, 1) := by
  rfl

/-- Critical point `A₄ = (1, 3 / (3 + α))` (late-time dark-matter accelerated attractor). -/
noncomputable def model1A₄ (α : ℝ) : ℝ × ℝ := (1, 3 / (3 + α))
theorem model1A₄_def :
    model1A₄ = fun α : ℝ ↦ (1, 3 / (3 + α)) := by
  rfl
@[simp] theorem model1A₄_apply (α : ℝ) : model1A₄ α = (1, 3 / (3 + α)) := by rfl

/-- Critical line `A₅(z) = (0, z)` (`w = -1`, second-fluid dominated). -/
def model1A₅ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model1A₅_def :
    model1A₅ = fun z : ℝ ↦ (0, z) := by
  rfl
@[simp] theorem model1A₅_apply (z : ℝ) : model1A₅ z = (0, z) := by rfl

/-- Critical line `A₆(α, x) = (x, 3 / (3 + α))` (`w = -1`, scaling attractor). -/
noncomputable def model1A₆ (α x : ℝ) : ℝ × ℝ := (x, 3 / (3 + α))
theorem model1A₆_def :
    model1A₆ = fun α x : ℝ ↦ (x, 3 / (3 + α)) := by
  rfl
@[simp] theorem model1A₆_apply (α x : ℝ) : model1A₆ α x = (x, 3 / (3 + α)) := by rfl

/-- Critical line `A₇(x) = (x, 0)` (`w = 0`, decelerating dust-like scaling line). -/
def model1A₇ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model1A₇_def :
    model1A₇ = fun x : ℝ ↦ (x, 0) := by
  rfl
@[simp] theorem model1A₇_apply (x : ℝ) : model1A₇ x = (x, 0) := by rfl

theorem model1Reg_model1A₀ (w α : ℝ) : model1Reg w α model1A₀ = 0 := by
  simp [model1A₀_def, model1Reg_apply]

theorem model1Reg_model1A₁ (w α : ℝ) : model1Reg w α model1A₁ = 0 := by
  simp [model1A₁_def, model1Reg_apply]

theorem model1Reg_model1A₂ (w α : ℝ) : model1Reg w α model1A₂ = 0 := by
  simp [model1A₂_def, model1Reg_apply]

theorem model1Reg_model1A₃ (w α : ℝ) : model1Reg w α model1A₃ = 0 := by
  simp [model1A₃_def, model1Reg_apply]

theorem model1Reg_model1A₄ {w α : ℝ} (hα : 3 + α ≠ 0) :
    model1Reg w α (model1A₄ α) = 0 := by
  ext
  · simp only [model1A₄_apply, model1Reg_apply, Prod.fst_zero]
    ring
  · simp only [model1A₄_apply, model1Reg_apply, Prod.snd_zero]
    field_simp [hα]
    ring

theorem model1Reg_model1A₅ (α z : ℝ) : model1Reg (-1) α (model1A₅ z) = 0 := by
  ext <;> simp [model1A₅_apply, model1Reg_apply]

theorem model1Reg_model1A₆ {α : ℝ} (hα : 3 + α ≠ 0) (x : ℝ) :
    model1Reg (-1) α (model1A₆ α x) = 0 := by
  ext
  · simp only [model1A₆_apply, model1Reg_apply, Prod.fst_zero]
    field_simp [hα]
    ring
  · simp only [model1A₆_apply, model1Reg_apply, Prod.snd_zero]
    field_simp [hα]
    ring

theorem model1Reg_model1A₇ (α x : ℝ) : model1Reg 0 α (model1A₇ x) = 0 := by
  ext <;> simp [model1A₇_apply, model1Reg_apply]

theorem model1A₄_mem_unitSquare {α : ℝ} (hα : 0 < α) : model1A₄ α ∈ unitSquare := by
  rw [model1A₄_apply, mem_unitSquare_iff]
  refine ⟨by norm_num, le_rfl, (div_pos (by norm_num) (by linarith)).le, ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- Complete classification of equilibria of `model1Reg w α` in `unitSquare` for `α > 0`. -/
theorem model1Reg_eq_zero_iff_of_mem_unitSquare {w α : ℝ} (hα : 0 < α) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    model1Reg w α p = 0 ↔
      p = model1A₀ ∨ p = model1A₁ ∨ p = model1A₂ ∨ p = model1A₃ ∨ p = model1A₄ α ∨
        (w = -1 ∧ (p = model1A₅ p.2 ∨ p = model1A₆ α p.1)) ∨ (w = 0 ∧ p = model1A₇ p.1) := by
  constructor
  · rcases p with ⟨x, z⟩
    rw [mem_unitSquare_iff] at hp
    dsimp only at hp
    intro heq
    have h1 : x * (1 - x) * (3 * w * (1 - z) + α * z) = 0 := by
      simpa [model1Reg_apply] using congrArg Prod.fst heq
    have h2 : (3 / 2) * z * (1 - z) * ((1 + w * (1 - x)) * (1 - z) - α * x * z / 3) = 0 := by
      simpa [model1Reg_apply] using congrArg Prod.snd heq
    rcases mul_eq_zero.mp h1 with hxx | hlin
    · rcases mul_eq_zero.mp hxx with rfl | hx1
      · rcases hp.2.2.1.eq_or_lt with rfl | hz0
        · exact Or.inl rfl
        · rcases hp.2.2.2.eq_or_lt with rfl | hz1
          · exact Or.inr (Or.inr (Or.inl rfl))
          · have h2' : (1 + w) * (1 - z) = 0 := by
              rcases mul_eq_zero.mp h2 with h32 | hbr
              · exfalso
                rcases mul_eq_zero.mp h32 with h3z | h1z
                · linarith [(mul_eq_zero.mp h3z).resolve_left (by norm_num)]
                · linarith
              · simpa using hbr
            have hw : w = -1 := by
              have := (mul_eq_zero.mp h2').resolve_right (sub_ne_zero.mpr hz1.ne')
              linarith
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, Or.inl rfl⟩)))))
      · have hx : x = 1 := by linarith
        subst hx
        rcases hp.2.2.1.eq_or_lt with rfl | hz0
        · exact Or.inr (Or.inl rfl)
        · rcases hp.2.2.2.eq_or_lt with rfl | hz1
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · have h2' : (1 - z) - α * z / 3 = 0 := by
              rcases mul_eq_zero.mp h2 with h32 | hbr
              · exfalso
                rcases mul_eq_zero.mp h32 with h3z | h1z
                · linarith [(mul_eq_zero.mp h3z).resolve_left (by norm_num)]
                · linarith
              · simpa using hbr
            have hz : z = 3 / (3 + α) := by
              field_simp [show (3 + α) ≠ 0 by linarith]
              linarith
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hz])))))
    · rcases hp.2.2.1.eq_or_lt with rfl | hz0
      · have hw : w = 0 := by linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, rfl⟩)))))
      · rcases hp.2.2.2.eq_or_lt with rfl | hz1
        · linarith
        · have h2' : (1 + w * (1 - x)) * (1 - z) - α * x * z / 3 = 0 := by
            rcases mul_eq_zero.mp h2 with h32 | hbr
            · exfalso
              rcases mul_eq_zero.mp h32 with h3z | h1z
              · linarith [(mul_eq_zero.mp h3z).resolve_left (by norm_num)]
              · linarith
            · exact hbr
          have hw1 : (1 + w) * (1 - z) = 0 := by
            have : (1 + w) * (1 - z) =
                ((1 + w * (1 - x)) * (1 - z) - α * x * z / 3) +
                  x * (α * z + 3 * w * (1 - z)) / 3 := by ring
            rw [this, h2', show α * z + 3 * w * (1 - z) = 0 by linarith]
            ring
          have hw : w = -1 := by
            have := (mul_eq_zero.mp hw1).resolve_right (sub_ne_zero.mpr hz1.ne')
            linarith
          have hz : z = 3 / (3 + α) := by
            rw [hw] at hlin
            field_simp [show (3 + α) ≠ 0 by linarith]
            linarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, Or.inr (by simp [hz])⟩)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨rfl, h5 | h6⟩ | ⟨rfl, h7⟩)
    · exact model1Reg_model1A₀ w α
    · exact model1Reg_model1A₁ w α
    · exact model1Reg_model1A₂ w α
    · exact model1Reg_model1A₃ w α
    · exact model1Reg_model1A₄ (by linarith)
    · rw [h5]; exact model1Reg_model1A₅ α p.2
    · rw [h6]; exact model1Reg_model1A₆ (by linarith) p.1
    · rw [h7]; exact model1Reg_model1A₇ α p.1

/-- Table 1 cosmological parameter values at `A₀`, `A₁`, `A₄`, `A₅`, `A₆`, `A₇`, plus `A₂`
denominator collapse and `A₃` deceleration divergence `q → -∞` as `z → 1⁻`. -/
theorem model1_table1_decel_values {w α x_c z_c : ℝ} (hα : 0 < α) (hz_c : z_c ≠ 1) :
    model1Decel w α model1A₀.1 model1A₀.2 = (1 + 3 * w) / 2 ∧
    (model1Decel w α model1A₀.1 model1A₀.2 < 0 ↔ w < -(1 / 3)) ∧
    model1Decel w α model1A₁.1 model1A₁.2 = 1 / 2 ∧
    1 - model1A₂.2 = 0 ∧
    model1Decel w α (model1A₄ α).1 (model1A₄ α).2 = -1 ∧
    model1Decel (-1) α (model1A₅ z_c).1 (model1A₅ z_c).2 = -1 ∧
    model1Decel (-1) α (model1A₆ α x_c).1 (model1A₆ α x_c).2 = -1 ∧
    model1Decel 0 α (model1A₇ x_c).1 (model1A₇ x_c).2 = 1 / 2 := by
  have h3α : 3 + α ≠ 0 := by linarith
  have hz1 : 1 - z_c ≠ 0 := sub_ne_zero.mpr hz_c.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [model1A₀_def]
  · simp only [model1A₀_def, model1Decel_apply]
    constructor <;> intro h <;> linarith
  · simp [model1A₁_def]
  · simp [model1A₂_def]
  · simp only [model1A₄_apply, model1Decel_apply]
    field_simp [hα.ne', h3α]
    ring
  · simp only [model1A₅_apply, model1Decel_apply]
    field_simp [hz1]
    ring
  · simp only [model1A₆_apply, model1Decel_apply]
    field_simp [hα.ne', h3α]
    ring
  · simp [model1A₇_apply]

theorem model1Decel_model1A₃_tendsto_atBot {w α : ℝ} (hα : 0 < α) :
    Tendsto (fun z ↦ model1Decel w α 1 z) (𝓝[<] 1) atBot := by
  have heq : (fun z ↦ model1Decel w α 1 z) = fun z ↦ (1 - α * z / (1 - z)) / 2 := by
    funext z; simp [model1Decel_apply]
  rw [heq, tendsto_atBot]
  intro B
  let M : ℝ := max (1 - 2 * B) 1
  let δ : ℝ := (α / 2) / (M + 1)
  have hδ : 0 < δ := div_pos (half_pos hα) (by linarith [le_max_right (1 - 2 * B) 1])
  have hlt1 : 1 - min δ (1 / 2) < 1 := by linarith [lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)]
  filter_upwards [Ioo_mem_nhdsLT hlt1] with z hz
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hz_half : 1 / 2 < z := by linarith [hz.1, min_le_right δ (1 / 2)]
  have h1z_lt : 1 - z < δ := by linarith [hz.1, min_le_left δ (1 / 2)]
  have hnum : α / 2 < α * z := by nlinarith
  have hdiv : M + 1 < α * z / (1 - z) := by
    rw [lt_div_iff₀ h1z]
    have hM1 : 0 < M + 1 := by linarith [le_max_right (1 - 2 * B) 1]
    calc (M + 1) * (1 - z) < (M + 1) * δ := mul_lt_mul_of_pos_left h1z_lt hM1
      _ = α / 2 := by dsimp [δ]; field_simp [hM1.ne']
      _ < α * z := hnum
  have h12B : 1 - 2 * B ≤ M := le_max_left _ _
  linarith

/-! ### 4. Jacobians and Characteristic Polynomial Eigenvalues (Table 1) -/

private lemma hasFDerivAt_model1Reg (w α x z : ℝ) :
    let a := (1 - 2 * x) * (3 * w * (1 - z) + α * z)
    let b := x * (1 - x) * (α - 3 * w)
    let c := -(1 / 2) * z * (1 - z) * (3 * w * (1 - z) + α * z)
    let d := (3 / 2) * ((1 - 2 * z) * ((1 + w * (1 - x)) * (1 - z) - α * x * z / 3) +
      z * (1 - z) * (-(1 + w * (1 - x)) - α * x / 3))
    HasFDerivAt (model1Reg w α) (ODE.prodMatrixCLM !![a, b; c, d]) (x, z) := by
  intro a b c d
  let p₀ : ℝ × ℝ := (x, z)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) dx p₀ := dx.hasFDerivAt
  have hz : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) dz p₀ := dz.hasFDerivAt
  have h1x : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - p.1) (-dx) p₀ := hx.const_sub 1
  have h1z : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - p.2) (-dz) p₀ := hz.const_sub 1
  have hx1x := hx.fun_mul h1x
  have hg1 := (h1z.const_mul (3 * w)).add (hz.const_mul α)
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model1Reg w α p).1) (a • dx + b • dz) p₀ := by
    refine (hx1x.fun_mul hg1).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp [p₀, a, b, dx, dz]
    ring
  have hz1z := (hz.const_mul (3 / 2)).fun_mul h1z
  have hbr1 := ((h1x.const_mul w).const_add 1).fun_mul h1z
  have hbr2 : HasFDerivAt (fun p : ℝ × ℝ ↦ α * p.1 * p.2 / 3)
      ((α * z / 3) • dx + (α * x / 3) • dz) p₀ := by
    have hm := ((hx.const_mul α).fun_mul hz).mul_const (3⁻¹)
    have hfun : (fun p : ℝ × ℝ ↦ α * p.1 * p.2 * 3⁻¹) = fun p ↦ α * p.1 * p.2 / 3 := by
      funext p; ring
    rw [hfun] at hm
    refine hm.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp [p₀, dx, dz]
    ring
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model1Reg w α p).2) (c • dx + d • dz) p₀ := by
    refine (hz1z.fun_mul (hbr1.sub hbr2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp [p₀, c, d, dx, dz]
    ring
  exact hasFDerivAt_prodMatrixCLM hf1 hf2

theorem model1_jacobian_A₀ (w α : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * w, 0; 0, (3 / 2) * (1 + w)]
    HasFDerivAt (model1Reg w α) (ODE.prodMatrixCLM M) model1A₀ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * w : ℝ) : ℂ) ∨ μ = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inl rfl) μ⟩
  rw [model1A₀_def]
  convert hasFDerivAt_model1Reg w α 0 0 using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [M]

theorem model1_jacobian_A₁ (w α : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3 * w, 0; 0, 3 / 2]
    HasFDerivAt (model1Reg w α) (ODE.prodMatrixCLM M) model1A₁ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-3 * w : ℝ) : ℂ) ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inl rfl) μ⟩
  rw [model1A₁_def]
  convert hasFDerivAt_model1Reg w α 1 0 using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [M]; ring

theorem model1_jacobian_A₂ (w α : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![α, 0; 0, 0]
    HasFDerivAt (model1Reg w α) (ODE.prodMatrixCLM M) model1A₂ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (α : ℂ) ∨ μ = 0 := by
  intro M
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [model1A₂_def]
    convert hasFDerivAt_model1Reg w α 0 1 using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  · rw [charpoly_roots_of_diag_zero (Or.inl rfl)]
    simp [M]

theorem model1_jacobian_A₃ (w α : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-α, 0; 0, α / 2]
    HasFDerivAt (model1Reg w α) (ODE.prodMatrixCLM M) model1A₃ ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-α : ℝ) : ℂ) ∨ μ = ((α / 2 : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inl rfl) μ⟩
  rw [model1A₃_def]
  convert hasFDerivAt_model1Reg w α 1 1 using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> ring

theorem model1_jacobian_A₄ {w α : ℝ} (hα : 3 + α ≠ 0) :
    let m₁₁ := -3 * α * (1 + w) / (3 + α)
    let m₂₁ := -(1 / 2) * (3 / (3 + α)) * (1 - 3 / (3 + α)) * (3 * α * (1 + w) / (3 + α))
    let m₂₂ := -3 * α / (2 * (3 + α))
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![m₁₁, 0; m₂₁, m₂₂]
    HasFDerivAt (model1Reg w α) (ODE.prodMatrixCLM M) (model1A₄ α) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ) := by
  intro m₁₁ m₂₁ m₂₂ M
  refine ⟨?_, fun μ ↦ charpoly_roots_of_diag_zero (Or.inr rfl) μ⟩
  rw [model1A₄_apply]
  convert hasFDerivAt_model1Reg w α 1 (3 / (3 + α)) using 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [M, m₁₁, m₂₁, m₂₂, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff,
      -mul_eq_zero, -div_eq_zero_iff] <;>
    field_simp [hα] <;> ring

theorem model1_jacobian_A₅ (α z_c : ℝ) :
    let m₁₁ := (3 + α) * z_c - 3
    let m₂₁ := -(1 / 2) * z_c * (1 - z_c) * ((3 + α) * z_c - 3)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![m₁₁, 0; m₂₁, 0]
    HasFDerivAt (model1Reg (-1) α) (ODE.prodMatrixCLM M) (model1A₅ z_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = 0 := by
  intro m₁₁ m₂₁ M
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [model1A₅_apply]
    convert hasFDerivAt_model1Reg (-1) α 0 z_c using 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, m₁₁, m₂₁, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff,
        -mul_eq_zero, -div_eq_zero_iff] <;>
      ring
  · rw [charpoly_roots_of_diag_zero (Or.inr rfl)]
    simp [M, m₁₁]

theorem model1_jacobian_A₆ {α : ℝ} (hα : 3 + α ≠ 0) (x_c : ℝ) :
    let m₁₂ := x_c * (1 - x_c) * (α + 3)
    let m₂₂ := -3 * α * x_c / (2 * (3 + α))
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, m₁₂; 0, m₂₂]
    HasFDerivAt (model1Reg (-1) α) (ODE.prodMatrixCLM M) (model1A₆ α x_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (m₂₂ : ℂ) := by
  intro m₁₂ m₂₂ M
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [model1A₆_apply]
    convert hasFDerivAt_model1Reg (-1) α x_c (3 / (3 + α)) using 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, m₁₂, m₂₂, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff,
        -mul_eq_zero, -zero_eq_mul, -div_eq_zero_iff] <;>
      field_simp [hα] <;> ring
  · rw [charpoly_roots_of_diag_zero (Or.inl rfl)]
    simp [M, m₂₂]

theorem model1_jacobian_A₇ (α x_c : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, x_c * (1 - x_c) * α; 0, 3 / 2]
    HasFDerivAt (model1Reg 0 α) (ODE.prodMatrixCLM M) (model1A₇ x_c) ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [model1A₇_apply]
    convert hasFDerivAt_model1Reg 0 α x_c 0 using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  · rw [charpoly_roots_of_diag_zero (Or.inl rfl)]
    simp [M]

/-! ### 5. Local Stability and Physical-Domain Instability (Table 1 + Sec 3.1) -/

private lemma min_half_pos {δ : ℝ} (hδ : 0 < δ) : 0 < min (δ / 2) (1 / 2) :=
  lt_min (half_pos hδ) (by norm_num)

private lemma min_half_lt {δ : ℝ} (hδ : 0 < δ) : min (δ / 2) (1 / 2) < δ :=
  (min_le_left _ _).trans_lt (half_lt_self hδ)

theorem model1_A₀_isLocallyAsymptoticallyStable {w α : ℝ} (hw : w < -1) :
    ODE.IsLocallyAsymptoticallyStable (model1Reg w α) model1A₀ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model1Reg_model1A₀ w α)
    (model1_jacobian_A₀ w α).1 (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith)

theorem model1_A₀_not_isLyapunovStableIn {w α : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStableIn (model1Reg w α) unitSquare model1A₀ := by
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) ^ 2 * (1 + w)
  refine not_isLyapunovStableIn_edge_z_add (f := model1Reg w α) (g := g)
    (x₀ := 0) (z₀ := 0) (r₀ := 1 / 2) (by norm_num)
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model1Reg_apply, g]; ring)
    (fun z hz hpos ↦ by
      have hz_le : z ≤ 1 / 2 := by
        simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hz
      have h1z : 0 < 1 - z := by linarith
      have hw1 : 0 < 1 + w := by linarith
      dsimp [g]; positivity)
    (fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (min_half_pos hδ)]
      exact min_half_lt hδ,
      ⟨mem_unitSquare_iff.mpr ⟨le_rfl, by norm_num, (min_half_pos hδ).le,
        (min_le_right _ _).trans (by norm_num)⟩, min_half_pos hδ⟩⟩)

theorem model1_A₀_not_isLyapunovStable {w α : ℝ} (hw : -1 < w) :
    ¬ ODE.IsLyapunovStable (model1Reg w α) model1A₀ :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (by simp [model1A₀_def])
    (model1_A₀_not_isLyapunovStableIn hw)

theorem model1_A₁_not_isLyapunovStableIn (w α : ℝ) :
    ¬ ODE.IsLyapunovStableIn (model1Reg w α) unitSquare model1A₁ := by
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * ((1 - z) - α * z / 3)
  let r₀ : ℝ := min (1 / 2) (1 / (2 * (|α| / 3 + 1)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_right : r₀ ≤ 1 / (2 * (|α| / 3 + 1)) := min_le_right _ _
  refine not_isLyapunovStableIn_edge_z_add (f := model1Reg w α) (g := g)
    (x₀ := 1) (z₀ := 0) (r₀ := r₀) hr₀
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model1Reg_apply, g])
    (fun z hz hpos ↦ by
      have hz_le : z ≤ r₀ := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hz
      have hz_half : z ≤ 1 / 2 := hz_le.trans hr₀_half
      have hz_bd : z * (|α| / 3 + 1) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right (hz_le.trans hr₀_right)
          (by positivity : 0 ≤ |α| / 3 + 1)
        calc z * (|α| / 3 + 1) ≤ 1 / (2 * (|α| / 3 + 1)) * (|α| / 3 + 1) := this
          _ = 1 / 2 := by field_simp
      have hαz : α * z / 3 ≤ |α| * z / 3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self α) hpos.le) (by norm_num)
      have hbr : 0 < (1 - z) - α * z / 3 := by linarith
      have h1z : 0 < 1 - z := by linarith
      dsimp [g]; positivity)
    (fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (min_half_pos hδ)]
      exact min_half_lt hδ,
      ⟨mem_unitSquare_iff.mpr ⟨by norm_num, le_rfl, (min_half_pos hδ).le,
        (min_le_right _ _).trans (by norm_num)⟩, min_half_pos hδ⟩⟩)

theorem model1_A₁_not_isLyapunovStable {w α : ℝ} (hw : w ≠ 0) :
    ¬ ODE.IsLyapunovStable (model1Reg w α) model1A₁ := by
  rcases hw.lt_or_gt with hlt | hgt
  · exact not_isLyapunovStable_of_diag_pos (model1Reg_model1A₁ w α)
      (contDiff_model1Reg w α).contDiffAt (model1_jacobian_A₁ w α).1 (Or.inl rfl)
      (by dsimp; linarith) (by dsimp; norm_num)
  · exact not_isLyapunovStable_of_diag_opp (model1Reg_model1A₁ w α)
      (contDiff_model1Reg w α).contDiffAt (model1_jacobian_A₁ w α).1 (Or.inl rfl)
      (by dsimp; nlinarith)

theorem model1_A₂_not_isLyapunovStableIn (w : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (model1Reg w α) unitSquare model1A₂ := by
  let g : ℝ → ℝ := fun x ↦ x * (1 - x) * α
  refine not_isLyapunovStableIn_edge_x_add (f := model1Reg w α) (g := g)
    (x₀ := 0) (z₀ := 1) (r₀ := 1 / 2) (by norm_num)
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun x ↦ by ext <;> simp [model1Reg_apply, g])
    (fun x hx hpos ↦ by
      have hx_le : x ≤ 1 / 2 := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos hpos] using hx
      have h1x : 0 < 1 - x := by linarith
      dsimp [g]; positivity)
    (fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (min_half_pos hδ)]
      exact min_half_lt hδ,
      ⟨mem_unitSquare_iff.mpr ⟨(min_half_pos hδ).le, (min_le_right _ _).trans (by norm_num),
        by norm_num, le_rfl⟩, min_half_pos hδ⟩⟩)

theorem model1_A₃_not_isLyapunovStableIn (w : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (model1Reg w α) unitSquare model1A₃ := by
  let g : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z) * ((1 - z) - α * z / 3)
  let r₀ : ℝ := min (1 / 2) (α / (2 * (3 + α)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_right : r₀ ≤ α / (2 * (3 + α)) := min_le_right _ _
  refine not_isLyapunovStableIn_edge_z_sub (f := model1Reg w α) (g := g)
    (x₀ := 1) (z₀ := 1) (r₀ := r₀) hr₀
    (locallyLipschitzOn_univ_of_contDiff (by unfold_projs; fun_prop))
    (fun z ↦ by ext <;> simp [model1Reg_apply, g])
    (fun z hz hlt ↦ by
      have h1z_pos : 0 < 1 - z := sub_pos.mpr hlt
      have habs : |z - 1| ≤ r₀ := by simpa [Real.norm_eq_abs] using mem_closedBall_iff_norm.mp hz
      have h1z_le : 1 - z ≤ r₀ := by linarith [(abs_le.mp habs).1]
      have hz_pos : 0 < z := by linarith [h1z_le.trans hr₀_half]
      have hbd : (3 + α) * (1 - z) ≤ α / 2 := by
        have := mul_le_mul_of_nonneg_left (h1z_le.trans hr₀_right) (by linarith : 0 ≤ 3 + α)
        calc (3 + α) * (1 - z) ≤ (3 + α) * (α / (2 * (3 + α))) := this
          _ = α / 2 := by field_simp [show (3 + α) ≠ 0 by linarith]
      have hbr : (1 - z) - α * z / 3 < 0 := by linarith
      dsimp [g]
      nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hz_pos) h1z_pos])
    (fun δ hδ ↦ ⟨1 - min (δ / 2) (1 / 2), by
      rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (min_half_pos hδ)]
      exact min_half_lt hδ,
      ⟨mem_unitSquare_iff.mpr ⟨by norm_num, le_rfl, by linarith [min_le_right (δ / 2) (1 / 2)],
        by linarith [min_half_pos hδ]⟩, by linarith [min_half_pos hδ]⟩⟩)

theorem model1_A₃_not_isLyapunovStable (w : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStable (model1Reg w α) model1A₃ :=
  not_isLyapunovStable_of_diag_opp (model1Reg_model1A₃ w α)
    (contDiff_model1Reg w α).contDiffAt (model1_jacobian_A₃ w α).1 (Or.inl rfl)
    (by dsimp; nlinarith)

/-- Refutation of the Section 3.1 `w = 0` prose slip claiming `A₃` is the only globally stable
equilibrium: `A₃` is neither Lyapunov stable in `unitSquare` nor globally stable for `w = 0`. -/
theorem model1_A₃_not_globallyStable_w_zero {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (model1Reg 0 α) unitSquare model1A₃ ∧
    ¬ ODE.IsGloballyAsymptoticallyStableIn (model1Reg 0 α) unitSquare model1A₃ :=
  ⟨model1_A₃_not_isLyapunovStableIn 0 hα,
    fun h ↦ model1_A₃_not_isLyapunovStable 0 hα h.isLyapunovStable⟩

theorem model1_A₄_isLocallyAsymptoticallyStable {w α : ℝ} (hw : -1 < w) (hα : 0 < α) :
    ODE.IsLocallyAsymptoticallyStable (model1Reg w α) (model1A₄ α) := by
  have h3α : 0 < 3 + α := by linarith
  exact isLocallyAsymptoticallyStable_of_diag_neg (model1Reg_model1A₄ h3α.ne')
    (model1_jacobian_A₄ h3α.ne').1 (Or.inr rfl)
    (div_neg_of_neg_of_pos (by nlinarith) h3α) (div_neg_of_neg_of_pos (by linarith) (by linarith))

theorem model1_A₄_not_isLyapunovStableIn {w α : ℝ} (hw : w < -1) (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (model1Reg w α) unitSquare (model1A₄ α) := by
  let zstar : ℝ := 3 / (3 + α)
  have h3α : 0 < 3 + α := by linarith
  have hz_pos : 0 < zstar := div_pos (by norm_num) h3α
  have hz_lt : zstar < 1 := (div_lt_one h3α).mpr (by linarith)
  let c₀ : ℝ := -3 * α * (1 + w) / (3 + α)
  have hc₀ : 0 < c₀ := div_pos (by nlinarith) h3α
  let r₀ : ℝ := min (1 / 2) (c₀ / (2 * (|α - 3 * w| + 1)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_right : r₀ ≤ c₀ / (2 * (|α - 3 * w| + 1)) := min_le_right _ _
  refine not_isLyapunovStableIn_chetaev_x_sub isOpen_univ hr₀ (subset_univ _)
    (locallyLipschitzOn_model1Reg w α) (fun p hp hlt ↦ ?_) (fun δ hδ ↦ ?_)
  · have hpx : |p.1 - 1| ≤ r₀ := (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
    have hpz : |p.2 - zstar| ≤ r₀ := (le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)
    have hx_pos : 0 < p.1 := by linarith [(abs_le.mp hpx).1, hr₀_half]
    have h1x : 0 < 1 - p.1 := sub_pos.mpr (by simpa [model1A₄_apply] using hlt)
    have hval : 3 * w * (1 - zstar) + α * zstar = -c₀ := by
      dsimp [zstar, c₀]; field_simp [h3α.ne']; ring
    have hdiff : |(3 * w * (1 - p.2) + α * p.2) - (3 * w * (1 - zstar) + α * zstar)| =
        |(α - 3 * w) * (p.2 - zstar)| := by congr 1; ring
    have hbd : |(α - 3 * w) * (p.2 - zstar)| ≤ c₀ / 2 := by
      rw [abs_mul]
      calc |α - 3 * w| * |p.2 - zstar|
          ≤ (|α - 3 * w| + 1) * (c₀ / (2 * (|α - 3 * w| + 1))) :=
            mul_le_mul (by linarith) (hpz.trans hr₀_right) (abs_nonneg _) (by positivity)
        _ = c₀ / 2 := by field_simp [show |α - 3 * w| + 1 ≠ 0 by positivity]
    have hlin : 3 * w * (1 - p.2) + α * p.2 < 0 := by
      have := (abs_le.mp (hdiff ▸ hbd)).2; linarith
    simp only [model1Reg_apply]
    exact mul_neg_of_pos_of_neg (mul_pos hx_pos h1x) hlin
  · let eps : ℝ := min (δ / 2) (1 / 2)
    have h1m : 0 ≤ 1 - eps := by linarith [min_le_right (δ / 2) (1 / 2)]
    refine ⟨(1 - eps, zstar), ⟨?_, mem_unitSquare_iff.mpr ⟨h1m,
      by linarith [min_half_pos hδ], hz_pos.le, hz_lt.le⟩⟩, ?_⟩
    · rw [mem_ball_iff_norm]
      change max |(1 - eps) - 1| |zstar - zstar| < δ
      rw [max_lt_iff, sub_sub_cancel_left, abs_neg, abs_of_pos (min_half_pos hδ), sub_self,
        abs_zero]
      exact ⟨min_half_lt hδ, hδ⟩
    · simp only [model1A₄_apply]; linarith [min_half_pos hδ]

theorem model1_A₄_not_isLyapunovStable {w α : ℝ} (hw : w < -1) (hα : 0 < α) :
    ¬ ODE.IsLyapunovStable (model1Reg w α) (model1A₄ α) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn (model1A₄_mem_unitSquare hα)
    (model1_A₄_not_isLyapunovStableIn hw hα)

theorem model1_A₅_isLyapunovStable {α z_c : ℝ} (hα : 0 < α) (hz : z_c < 3 / (3 + α)) :
    ODE.IsLyapunovStable (model1Reg (-1) α) (model1A₅ z_c) := by
  have h3α : 0 < 3 + α := by linarith
  have hgap : 0 < 3 - (3 + α) * z_c := by
    have := mul_lt_mul_of_pos_left hz h3α
    rw [mul_div_cancel₀ _ h3α.ne'] at this; linarith
  let r₀ : ℝ := min (1 / 2) ((3 - (3 + α) * z_c) / (2 * (3 + α)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_right : r₀ ≤ (3 - (3 + α) * z_c) / (2 * (3 + α)) := min_le_right _ _
  let B : ℝ := |z_c| + r₀
  let C : ℝ := (1 / 2) * B * (1 + B) * (3 + (3 + α) * B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine isLyapunovStable_center_x (model1Reg_model1A₅ α z_c) hr₀
    (c₁ := (1 / 2) * ((3 - (3 + α) * z_c) / 2)) (by positivity) hC fun p hp ↦ ?_
  have hpx : |p.1| ≤ r₀ := by
    simpa [model1A₅_apply] using (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
  have hpz : |p.2 - z_c| ≤ r₀ := by
    simpa [model1A₅_apply] using (le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)
  have h1x : 1 / 2 ≤ 1 - p.1 := by linarith [(abs_le.mp hpx).2, hr₀_half]
  have hgap_p : (3 - (3 + α) * z_c) / 2 ≤ 3 - (3 + α) * p.2 := by
    have hmul : (3 + α) * (p.2 - z_c) ≤ (3 + α) * ((3 - (3 + α) * z_c) / (2 * (3 + α))) :=
      mul_le_mul_of_nonneg_left ((abs_le.mp hpz).2.trans hr₀_right) h3α.le
    have hcancel : (3 + α) * ((3 - (3 + α) * z_c) / (2 * (3 + α))) =
        (3 - (3 + α) * z_c) / 2 := by
      field_simp [h3α.ne']
    linarith
  refine ⟨⟨(1 - p.1) * (3 - (3 + α) * p.2), ?_, ?_⟩, ?_⟩
  · simp only [model1Reg_apply, model1A₅_apply]; ring
  · exact mul_le_mul h1x hgap_p (by positivity) (by linarith)
  · rw [show (model1Reg (-1) α p).2 =
        (p.1 - (model1A₅ z_c).1) * (-(1 / 2) * p.2 * (1 - p.2) * ((3 + α) * p.2 - 3)) by
      simp [model1Reg_apply, model1A₅_apply]; ring]
    rw [abs_mul, mul_comm |p.1 - (model1A₅ z_c).1|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hpB : |p.2| ≤ B := by
      have h0 := abs_add_le (p.2 - z_c) z_c
      rw [sub_add_cancel] at h0
      dsimp [B]; linarith
    have h1pB : |1 - p.2| ≤ 1 + B := by
      calc |1 - p.2| = |1 + -p.2| := by rw [sub_eq_add_neg]
        _ ≤ |1| + |-p.2| := abs_add_le 1 (-p.2)
        _ = 1 + |p.2| := by rw [abs_one, abs_neg]
        _ ≤ 1 + B := by linarith
    have hlinB : |(3 + α) * p.2 - 3| ≤ 3 + (3 + α) * B := by
      calc |(3 + α) * p.2 - 3| ≤ |(3 + α) * p.2| + |(-3 : ℝ)| := abs_add_le _ _
        _ = (3 + α) * |p.2| + 3 := by
            rw [abs_mul, abs_of_pos h3α, show |(-3 : ℝ)| = 3 by norm_num]
        _ ≤ 3 + (3 + α) * B := by nlinarith [h3α]
    rw [abs_mul, abs_mul, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    dsimp [C]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpB (by norm_num)) h1pB
      (abs_nonneg _) (by positivity)) hlinB (abs_nonneg _) (by positivity)

theorem model1_A₅_not_isLyapunovStableIn {α z_c : ℝ} (hα : 0 < α)
    (hz_gt : 3 / (3 + α) < z_c) (hz_le : z_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model1Reg (-1) α) unitSquare (model1A₅ z_c) := by
  have h3α : 0 < 3 + α := by linarith
  have hgap : 0 < (3 + α) * z_c - 3 := by
    have := mul_lt_mul_of_pos_left hz_gt h3α
    rw [mul_div_cancel₀ _ h3α.ne'] at this; linarith
  let r₀ : ℝ := min (1 / 2) (((3 + α) * z_c - 3) / (2 * (3 + α)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_right : r₀ ≤ ((3 + α) * z_c - 3) / (2 * (3 + α)) := min_le_right _ _
  refine not_isLyapunovStableIn_chetaev_x_add isOpen_univ hr₀ (subset_univ _)
    (locallyLipschitzOn_model1Reg (-1) α) (fun p hp hlt ↦ ?_) (fun δ hδ ↦ ?_)
  · have hpx : |p.1| ≤ r₀ := by
      simpa [model1A₅_apply] using (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
    have hpz : |p.2 - z_c| ≤ r₀ := by
      simpa [model1A₅_apply] using (le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)
    have hx_pos : 0 < p.1 := by simpa [model1A₅_apply] using hlt
    have h1x : 0 < 1 - p.1 := by linarith [(abs_le.mp hpx).2, hr₀_half]
    have hgap_p : 0 < (3 + α) * p.2 - 3 := by
      have h1 : (3 + α) * (-r₀) ≤ (3 + α) * (p.2 - z_c) :=
        mul_le_mul_of_nonneg_left (abs_le.mp hpz).1 h3α.le
      have h2 : (3 + α) * r₀ ≤ ((3 + α) * z_c - 3) / 2 := by
        have := mul_le_mul_of_nonneg_left hr₀_right h3α.le
        rwa [show (3 + α) * (((3 + α) * z_c - 3) / (2 * (3 + α))) =
          ((3 + α) * z_c - 3) / 2 by field_simp [h3α.ne']] at this
      linarith
    rw [show (model1Reg (-1) α p).1 = p.1 * (1 - p.1) * ((3 + α) * p.2 - 3) by
      simp only [model1Reg_apply]; ring]
    positivity
  · let eps : ℝ := min (δ / 2) (1 / 2)
    have hz_nn : 0 ≤ z_c := ((div_pos (by norm_num) h3α).trans hz_gt).le
    refine ⟨(eps, z_c), ⟨?_, mem_unitSquare_iff.mpr ⟨(min_half_pos hδ).le,
      (min_le_right (δ / 2) (1 / 2)).trans (by norm_num), hz_nn, hz_le⟩⟩, min_half_pos hδ⟩
    rw [mem_ball_iff_norm]
    change max |eps - 0| |z_c - z_c| < δ
    rw [max_lt_iff, sub_zero, abs_of_pos (min_half_pos hδ), sub_self, abs_zero]
    exact ⟨min_half_lt hδ, hδ⟩

theorem model1_A₆_isLyapunovStable {α x_c : ℝ} (hα : 0 < α) (hx : 0 < x_c) :
    ODE.IsLyapunovStable (model1Reg (-1) α) (model1A₆ α x_c) := by
  let zstar : ℝ := 3 / (3 + α)
  have h3α : 0 < 3 + α := by linarith
  have hz_pos : 0 < zstar := div_pos (by norm_num) h3α
  have hz_lt : zstar < 1 := (div_lt_one h3α).mpr (by linarith)
  let r₀ : ℝ := min (x_c / 2) (min (zstar / 2) ((1 - zstar) / 2))
  have hr₀ : 0 < r₀ :=
    lt_min (half_pos hx) (lt_min (half_pos hz_pos) (half_pos (sub_pos.mpr hz_lt)))
  have hr₀_x : r₀ ≤ x_c / 2 := min_le_left _ _
  have hr₀_z : r₀ ≤ zstar / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_1z : r₀ ≤ (1 - zstar) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let c₁ : ℝ := (1 / 2) * (3 + α) * (x_c / 2) * (zstar / 2) * ((1 - zstar) / 2)
  let B : ℝ := |x_c| + r₀
  let C : ℝ := (3 + α) * B * (1 + B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine isLyapunovStable_center_z (model1Reg_model1A₆ h3α.ne' x_c) hr₀ (c₁ := c₁)
    (by positivity) hC fun p hp ↦ ?_
  have hpx : |p.1 - x_c| ≤ r₀ := by
    simpa [model1A₆_apply] using (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
  have hpz : |p.2 - zstar| ≤ r₀ := by
    simpa [model1A₆_apply] using (le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)
  have hx_low : x_c / 2 ≤ p.1 := by linarith [(abs_le.mp hpx).1, hr₀_x]
  have hz_low : zstar / 2 ≤ p.2 := by linarith [(abs_le.mp hpz).1, hr₀_z]
  have h1z_low : (1 - zstar) / 2 ≤ 1 - p.2 := by linarith [(abs_le.mp hpz).2, hr₀_1z]
  have hp1_nn : 0 ≤ p.1 := by linarith
  have hp2_nn : 0 ≤ p.2 := by linarith
  refine ⟨⟨(1 / 2) * (3 + α) * p.1 * p.2 * (1 - p.2), ?_, ?_⟩, ?_⟩
  · simp only [model1Reg_apply, model1A₆_apply]
    change (3 / 2) * p.2 * (1 - p.2) * ((1 + -1 * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) =
      -(p.2 - zstar) * ((1 / 2) * (3 + α) * p.1 * p.2 * (1 - p.2))
    dsimp [zstar]; field_simp [h3α.ne']; ring
  · dsimp [c₁]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx_low (by positivity)) hz_low
      (by positivity) (by positivity)) h1z_low (by positivity) (by positivity)
  · have hfx : (model1Reg (-1) α p).1 = (p.2 - zstar) * ((3 + α) * p.1 * (1 - p.1)) := by
      simp only [model1Reg_apply]; dsimp [zstar]; field_simp [h3α.ne']; ring
    rw [hfx, model1A₆_apply, abs_mul, mul_comm |p.2 - zstar|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hpB : |p.1| ≤ B := by
      have h0 := abs_add_le (p.1 - x_c) x_c
      rw [sub_add_cancel] at h0
      dsimp [B]; linarith
    have h1pB : |1 - p.1| ≤ 1 + B := by
      calc |1 - p.1| = |1 + -p.1| := by rw [sub_eq_add_neg]
        _ ≤ |1| + |-p.1| := abs_add_le 1 (-p.1)
        _ = 1 + |p.1| := by rw [abs_one, abs_neg]
        _ ≤ 1 + B := by linarith
    rw [abs_mul, abs_mul, abs_of_pos h3α]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpB h3α.le) h1pB (abs_nonneg _) (by positivity)

theorem model1_A₇_not_isLyapunovStableIn (α : ℝ) {x_c : ℝ} (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model1Reg 0 α) unitSquare (model1A₇ x_c) := by
  let B : ℝ := |x_c| + 1
  let r₀ : ℝ := min (1 / 2) (1 / (2 * (1 + |α| * B / 3)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_right : r₀ ≤ 1 / (2 * (1 + |α| * B / 3)) := min_le_right _ _
  refine not_isLyapunovStableIn_chetaev_z_add isOpen_univ hr₀ (subset_univ _)
    (locallyLipschitzOn_model1Reg 0 α) (fun p hp hlt ↦ ?_) (fun δ hδ ↦ ?_)
  · have hpx : |p.1 - x_c| ≤ r₀ := by
      simpa [model1A₇_apply] using (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
    have hpz : |p.2| ≤ r₀ := by
      simpa [model1A₇_apply] using (le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp)
    have hz_pos : 0 < p.2 := by simpa [model1A₇_apply] using hlt
    have h1z : 0 < 1 - p.2 := by linarith [(abs_le.mp hpz).2, hr₀_half]
    have hpB : |p.1| ≤ B := by
      have h0 := (abs_add_le (p.1 - x_c) x_c).trans (add_le_add hpx le_rfl)
      rw [sub_add_cancel] at h0
      have hr1 : r₀ ≤ 1 := hr₀_half.trans (by norm_num)
      dsimp [B]; linarith
    have hαxz : α * p.1 * p.2 / 3 ≤ |α| * B * r₀ / 3 := by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      calc α * p.1 * p.2 ≤ |α * p.1| * p.2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hz_pos.le
        _ = |α| * |p.1| * p.2 := by rw [abs_mul]
        _ ≤ |α| * B * r₀ := mul_le_mul (mul_le_mul_of_nonneg_left hpB (abs_nonneg _))
            ((abs_le.mp hpz).2) hz_pos.le (by positivity)
    have hbd : r₀ * (1 + |α| * B / 3) ≤ 1 / 2 := by
      have hne : 3 + |α| * B ≠ 0 := by positivity
      have := mul_le_mul_of_nonneg_right hr₀_right (by positivity : 0 ≤ 1 + |α| * B / 3)
      calc r₀ * (1 + |α| * B / 3)
          ≤ 1 / (2 * (1 + |α| * B / 3)) * (1 + |α| * B / 3) := this
        _ = 1 / 2 := by field_simp [hne]
    have hbr : 0 < (1 - p.2) - α * p.1 * p.2 / 3 := by linarith [(abs_le.mp hpz).2]
    simp only [model1Reg_apply]
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hz_pos) h1z]
  · let eps : ℝ := min (δ / 2) (1 / 2)
    refine ⟨(x_c, eps), ⟨?_, mem_unitSquare_iff.mpr ⟨hx0, hx1, (min_half_pos hδ).le,
      (min_le_right (δ / 2) (1 / 2)).trans (by norm_num)⟩⟩, min_half_pos hδ⟩
    rw [mem_ball_iff_norm]
    change max |x_c - x_c| |eps - 0| < δ
    rw [max_lt_iff, sub_self, abs_zero, sub_zero, abs_of_pos (min_half_pos hδ)]
    exact ⟨hδ, min_half_lt hδ⟩

end Papers.arxiv_2502_03256
