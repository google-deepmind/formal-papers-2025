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
# Model 6: Logarithmic-Hubble Creation Rate `Γ = 2 (1 - 1/ξ) Hdot / H` (`ξ > 0`)

Formalization of Section 3.6 and the positive-`ξ` part of Table 6 of Halder, de Haro, Pan, Saha,
and Chakraborty (*Matter Creation
Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `model6RHS`, `model6SingX`, `model6Decel`, `model6_autonomous_reduction`: autonomous ODE
  (`\ref{DS-6-new}`), singular coordinate `ξ / (ξ - 1)`, deceleration parameter, and flat FLRW
  reduction under standard Lean axioms.
* `model6_paper_decel_erratum`: verification of the `Main_Rev.tex` line 716 prose typo missing
  `ξ` in the numerator term `3 * ξ * w * (1 - x)`.
* `model6PosDomain`, `contDiffOn_model6RHS`, `locallyLipschitzOn_model6RHS`,
  `unitSquare_positivelyInvariant_model6RHS`, `interiorUnitSquare_positivelyInvariant_model6RHS`,
  `existsUnique_globalForward_model6RHS`: regularity, invariance, and global forward solutions on
  `[0, 1]^2` for `ξ > 0`.
* `model6N₁`–`model6N₇` (`model6N₁_def`, `model6N₂_def`, `model6N₃_def`, `model6N₄_def`,
  `model6N₅_def`, `model6N₆_def`, `model6N₇_def`, `@[simp] _apply`),
  `model6RHS_eq_zero_iff_of_mem_unitSquare`, `model6_table6_pos_params`: Table 6 equilibria,
  classification, and cosmological parameters (confirming `N₃` is second-fluid dominated `Ω_f = 1`
  and `N₄` is DM dominated `Ω_dm^eff = 1`).
* `hasFDerivAt_model6RHS`, `model6_jacobian_N₁`–`model6_jacobian_N₇`, stability, physical-domain
  instability, global attractors, and the `w = -1` conserved first integral for `ξ > 0`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 3.6
  (`\label{model-6}`, Eqs. (`\ref{DS-6-new}`), lines 706–716 and 841–856) and Table 6
  (`\label{six-table}`, lines 718–761).

## Formalization Notes

- `Main_Rev.tex` line 716 writes `(ξ + 2(ξ - 1)x + 3w(1 - x)) / (2(ξ - (ξ - 1)x))`, omitting `ξ`
  in the final numerator term `3ξw(1 - x)`.
- `Main_Rev.tex` lines 847 and 849 swap fluid dominance between `N₃(0, 1)` (`Ω_f = 1`,
  second-fluid dominated) and `N₄(1, 1)` (`Ω_dm^eff = 1`, DM dominated); Table 6 lines 732 and 735
  are correct.
- `Main_Rev.tex` line 853 writes "`N₅` and `N₆` exist for `ξ = 1 + w`" instead of `N₆` and `N₇`.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. System Definitions, Deceleration Parameter, Reduction, and Erratum -/

/-- Autonomous vector field (`\ref{DS-6-new}`) for Model 6 (`Γ = 2(1 - 1/ξ) Hdot / H`). -/
noncomputable def model6RHS (w ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 * p.1 * (1 - p.1) * (1 + w - ξ) / (ξ * (1 - p.1) + p.1),
    3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (ξ * (1 - p.1) + p.1)))

theorem model6RHS_def (w ξ : ℝ) : model6RHS w ξ = fun p : ℝ × ℝ ↦
    (3 * p.1 * (1 - p.1) * (1 + w - ξ) / (ξ * (1 - p.1) + p.1),
      3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (ξ * (1 - p.1) + p.1))) := by rfl

@[simp] theorem model6RHS_apply (w ξ : ℝ) (p : ℝ × ℝ) : model6RHS w ξ p =
    (3 * p.1 * (1 - p.1) * (1 + w - ξ) / (ξ * (1 - p.1) + p.1),
      3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)) / (2 * (ξ * (1 - p.1) + p.1))) := by rfl

/-- Singular line coordinate `x_s = ξ / (ξ - 1)` for Model 6. -/
noncomputable def model6SingX (ξ : ℝ) : ℝ := ξ / (ξ - 1)
theorem model6SingX_def : model6SingX = fun ξ : ℝ ↦ ξ / (ξ - 1) := by rfl
@[simp] theorem model6SingX_apply (ξ : ℝ) : model6SingX ξ = ξ / (ξ - 1) := by rfl

/-- Deceleration parameter `q = (ξ + 2(ξ - 1)x + 3ξw(1 - x)) / (2(ξ(1 - x) + x))` for Model 6. -/
noncomputable def model6Decel (w ξ x : ℝ) : ℝ :=
  (ξ + 2 * (ξ - 1) * x + 3 * ξ * w * (1 - x)) / (2 * (ξ * (1 - x) + x))

theorem model6Decel_def (w ξ : ℝ) : model6Decel w ξ = fun x : ℝ ↦
    (ξ + 2 * (ξ - 1) * x + 3 * ξ * w * (1 - x)) / (2 * (ξ * (1 - x) + x)) := by rfl

@[simp] theorem model6Decel_apply (w ξ x : ℝ) : model6Decel w ξ x =
    (ξ + 2 * (ξ - 1) * x + 3 * ξ * w * (1 - x)) / (2 * (ξ * (1 - x) + x)) := by rfl

theorem model6SingX_mem_Ioo {ξ : ℝ} (hξ : ξ < 0) : model6SingX ξ ∈ Ioo 0 1 := by
  rw [model6SingX_apply]; have hden : ξ - 1 < 0 := by linarith
  exact ⟨div_pos_of_neg_of_neg hξ hden, by rw [div_lt_one_of_neg hden]; linarith⟩

theorem model6_denom_eq_sub {ξ x : ℝ} (hξ : ξ ≠ 1) :
    ξ * (1 - x) + x = (1 - ξ) * (x - model6SingX ξ) := by
  rw [model6SingX_apply]; field_simp [sub_ne_zero.mpr hξ]; ring

/-- Reduction of flat two-fluid FLRW cosmology with `Γ = 2 (1 - 1/ξ) Hdot / H` to `model6RHS`,
`model6Decel`, and effective DM equation of state. -/
theorem model6_autonomous_reduction
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w ξ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (hξ : ξ ≠ 0)
    (hden : ξ * (1 - dimlessX κ (ρ_dm t) (ad t / a t)) +
      dimlessX κ (ρ_dm t) (ad t / a t) ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 -
      (2 * (1 - 1 / ξ) * (((add t * a t - ad t * ad t) / a t ^ 2) / (ad t / a t))) /
        (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure
        (2 * (1 - 1 / ξ) * (((add t * a t - ad t * ad t) / a t ^ 2) / (ad t / a t)))
        (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let Γ : ℝ := 2 * (1 - 1 / ξ) * (Hdot / H t)
    HasDerivAt x (H t * (model6RHS w ξ (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model6RHS w ξ (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model6Decel w ξ (x t) ∧
    effectiveDMEoS Γ (H t) = (ξ - 1) * (1 + w * (1 - x t)) / (ξ * (1 - x t) + x t) := by
  intro H Hdot x z Γ
  obtain ⟨hx', hz'⟩ := autonomous_ode_reduction (Γ := fun _ ↦ Γ)
    ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
  have hq := decelerationParam_two_fluid (Γ := Γ) hH hH₀ hsum hfried1 hfried2
  obtain ⟨hz_ne_one, hHz⟩ := hubble_eq_of_dimlessZ hH hsum hH₀
  dsimp only [H, Hdot, x, z] at hx' hz' hq hz_ne_one hHz ⊢
  let Ht := ad t / a t; let Hd := (add t * a t - ad t * ad t) / a t ^ 2
  let xt := dimlessX κ (ρ_dm t) Ht; let zt := dimlessZ H₀ Ht
  let r := Hd / Ht ^ 2
  have hz1 : 1 - zt ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  have hz0 : zt ≠ 0 := by dsimp [zt]; rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have hΓ_div : Γ / Ht = 2 * (1 - 1 / ξ) * r := by
    dsimp [Γ, Hdot, H, Ht, Hd, r]; field_simp [hH]
  have hHz' : Ht = H₀ * (1 - zt) / zt := hHz
  have hden' : ξ * (1 - xt) + xt ≠ 0 := hden
  have hΓ_z : Γ * xt * zt / ((1 - zt) * H₀) = (Γ / Ht) * xt := by
    rw [hHz']; field_simp [hH₀, hz1, hz0]
  have hr_eq : 2 * (ξ * (1 - xt) + xt) * r = -(3 * ξ * (1 + w * (1 - xt))) := by
    have hq' := hq; rw [decelerationParam_def] at hq'
    change -1 - r = (1 + 3 * w * (1 - xt) - Γ * xt * zt / ((1 - zt) * H₀)) / 2 at hq'
    rw [hΓ_z, hΓ_div] at hq'
    have hmul := congrArg (2 * ξ * ·) hq'
    have h1 : 2 * ξ * ((1 + 3 * w * (1 - xt) - 2 * (1 - 1 / ξ) * r * xt) / 2) =
        ξ + 3 * ξ * w * (1 - xt) - 2 * (ξ - 1) * r * xt := by field_simp [hξ]
    rw [h1] at hmul; linarith
  have hr_val : r = -(3 * ξ * (1 + w * (1 - xt))) / (2 * (ξ * (1 - xt) + xt)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hden')]; linarith
  have hΓH_val : Γ / Ht = -(3 * (ξ - 1) * (1 + w * (1 - xt))) / (ξ * (1 - xt) + xt) := by
    rw [hΓ_div, hr_val]; field_simp [hξ, hden']
  have h1_rhs : 3 * w + Γ / Ht = 3 * (1 + w - ξ) / (ξ * (1 - xt) + xt) := by
    rw [hΓH_val, eq_div_iff hden', add_mul, div_mul_cancel₀ _ hden']; ring
  have hΓxt : Γ * xt / (3 * Ht) =
      (-(ξ - 1) * (1 + w * (1 - xt)) * xt) / (ξ * (1 - xt) + xt) := by
    rw [show Γ * xt / (3 * Ht) = (Γ / Ht) * xt / 3 by ring, hΓH_val]; ring
  have h2_rhs : 1 + w * (1 - xt) - Γ * xt / (3 * Ht) =
      ξ * (1 + w * (1 - xt)) / (ξ * (1 - xt) + xt) := by
    rw [hΓxt, eq_div_iff hden', sub_mul, div_mul_cancel₀ _ hden']; ring
  refine ⟨hx'.congr_deriv ?_, hz'.congr_deriv ?_, ?_, ?_⟩
  · change Ht * (xt * (1 - xt) * (3 * w + Γ / Ht)) = Ht * (model6RHS w ξ (xt, zt)).1
    rw [model6RHS_apply, h1_rhs]; dsimp only; ring
  · change Ht * ((3 / 2) * zt * (1 - zt) * (1 + w * (1 - xt) - Γ * xt / (3 * Ht))) =
      Ht * (model6RHS w ξ (xt, zt)).2
    rw [model6RHS_apply, h2_rhs]; dsimp only; field_simp [hden']
  · rw [decelerationParam_def]; change -1 - r = model6Decel w ξ xt
    rw [hr_val, model6Decel_apply]; field_simp [hden']; ring
  · rw [effectiveDMEoS_def]
    change -(Γ / (3 * Ht)) = (ξ - 1) * (1 + w * (1 - xt)) / (ξ * (1 - xt) + xt)
    rw [show Γ / (3 * Ht) = (Γ / Ht) / 3 by ring, hΓH_val]; field_simp [hden']

/-- Erratum verification for `Main_Rev.tex` line 716: the prose deceleration expression omits
the factor `ξ` in `3ξw(1 - x)` and disagrees with `model6Decel 1 2 0 = 2` at
`x = 0, w = 1, ξ = 2`. -/
theorem model6_paper_decel_erratum :
    let proseDecel : ℝ → ℝ → ℝ → ℝ := fun w ξ x ↦
      (ξ + 2 * (ξ - 1) * x + 3 * w * (1 - x)) / (2 * (ξ - (ξ - 1) * x))
    proseDecel 1 2 0 = 5 / 4 ∧ model6Decel 1 2 0 = 2 ∧ proseDecel 1 2 0 ≠ model6Decel 1 2 0 := by
  intro proseDecel; refine ⟨?_, ?_, ?_⟩ <;> norm_num [proseDecel, model6Decel_apply]

/-! ### 2. Regularity, Positive Invariance, and Global Solutions for `ξ > 0` -/

/-- Open domain `{p | 0 < ξ(1 - x) + x}` where the denominator of `model6RHS` is positive. -/
def model6PosDomain (ξ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < ξ * (1 - p.1) + p.1}
theorem model6PosDomain_def (ξ : ℝ) :
    model6PosDomain ξ = {p : ℝ × ℝ | 0 < ξ * (1 - p.1) + p.1} := by rfl
@[simp] theorem mem_model6PosDomain_iff {ξ : ℝ} {p : ℝ × ℝ} :
    p ∈ model6PosDomain ξ ↔ 0 < ξ * (1 - p.1) + p.1 := by rfl

theorem isOpen_model6PosDomain (ξ : ℝ) : IsOpen (model6PosDomain ξ) :=
  isOpen_lt continuous_const ((continuous_const.mul (continuous_const.sub continuous_fst)).add
    continuous_fst)

theorem model6Denom_bounds_of_mem {ξ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    min ξ 1 ≤ ξ * (1 - x) + x ∧ ξ * (1 - x) + x ≤ max ξ 1 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  refine ⟨?_, ?_⟩
  · calc min ξ 1 = min ξ 1 * (1 - x) + min ξ 1 * x := by ring
      _ ≤ ξ * (1 - x) + 1 * x := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) h1x)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0)
      _ = ξ * (1 - x) + x := by ring
  · calc ξ * (1 - x) + x = ξ * (1 - x) + 1 * x := by ring
      _ ≤ max ξ 1 * (1 - x) + max ξ 1 * x := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h1x)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
      _ = max ξ 1 := by ring

theorem unitSquare_subset_model6PosDomain {ξ : ℝ} (hξ : 0 < ξ) :
    unitSquare ⊆ model6PosDomain ξ := fun p hp ↦ by
  rw [mem_unitSquare_iff] at hp
  exact lt_of_lt_of_le (lt_min hξ one_pos) (model6Denom_bounds_of_mem (ξ := ξ) hp.1 hp.2.1).1

private lemma m6_ball_r_pos {ξ : ℝ} (hξ : 0 < ξ) :
    0 < min (1 / 2) ((min ξ 1) / (2 * (|1 - ξ| + 1))) :=
  lt_min (by norm_num) (div_pos (lt_min hξ one_pos) (by positivity))

private lemma m6_denom_ball {ξ x₀ : ℝ} (hξ : 0 < ξ) (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1) {x : ℝ}
    (hx : |x - x₀| ≤ min (1 / 2) ((min ξ 1) / (2 * (|1 - ξ| + 1)))) :
    (min ξ 1) / 2 ≤ ξ * (1 - x) + x := by
  have hm : 0 < min ξ 1 := lt_min hξ one_pos
  have hle : |x - x₀| ≤ (min ξ 1) / (2 * (|1 - ξ| + 1)) := hx.trans (min_le_right _ _)
  have hmul : |1 - ξ| * |x - x₀| ≤ (min ξ 1) / 2 := by
    calc |1 - ξ| * |x - x₀|
        ≤ (|1 - ξ| + 1) * ((min ξ 1) / (2 * (|1 - ξ| + 1))) :=
          mul_le_mul (by linarith) hle (abs_nonneg _) (by positivity)
      _ = (min ξ 1) / 2 := by
          have hpos : |1 - ξ| + 1 ≠ 0 := by positivity
          field_simp [hpos]
  have hab : -((min ξ 1) / 2) ≤ (1 - ξ) * (x - x₀) := (abs_le.mp (by rwa [abs_mul])).1
  have hd0 := (model6Denom_bounds_of_mem (ξ := ξ) hx0 hx1).1
  linarith [show ξ * (1 - x) + x = ξ * (1 - x₀) + x₀ + (1 - ξ) * (x - x₀) by ring]

theorem contDiffOn_model6RHS (w ξ : ℝ) :
    ContDiffOn ℝ ⊤ (model6RHS w ξ) (model6PosDomain ξ) := by
  rw [model6RHS_def]
  have hf1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 3 * p.1 * (1 - p.1) * (1 + w - ξ))
      (model6PosDomain ξ) := by fun_prop
  have hf2 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)))
      (model6PosDomain ξ) := by fun_prop
  have hd1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ ξ * (1 - p.1) + p.1) (model6PosDomain ξ) := by
    fun_prop
  have hd2 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ 2 * (ξ * (1 - p.1) + p.1)) (model6PosDomain ξ) := by
    fun_prop
  exact (hf1.div hd1 fun _ hp ↦ hp.ne').prodMk
    (hf2.div hd2 fun _ hp ↦ mul_ne_zero (by norm_num) hp.ne')

theorem locallyLipschitzOn_model6RHS (w ξ : ℝ) :
    LocallyLipschitzOn (model6PosDomain ξ) (model6RHS w ξ) :=
  locallyLipschitzOn_of_contDiffOn (isOpen_model6PosDomain ξ)
    ((contDiffOn_model6RHS w ξ).of_le le_top)

private noncomputable def m6_g₁ (w ξ : ℝ) (p : ℝ × ℝ) : ℝ :=
  3 * (1 + w - ξ) / (ξ * (1 - p.1) + p.1)

private noncomputable def m6_g₂ (w ξ : ℝ) (p : ℝ × ℝ) : ℝ :=
  3 * ξ * (1 + w * (1 - p.1)) / (2 * (ξ * (1 - p.1) + p.1))

private lemma m6_g₁_contOn (w ξ : ℝ) : ContinuousOn (m6_g₁ w ξ) (model6PosDomain ξ) :=
  continuousOn_const.div ((continuous_const.mul (continuous_const.sub continuous_fst)).add
    continuous_fst).continuousOn fun _ hp ↦ hp.ne'

private lemma m6_g₂_contOn (w ξ : ℝ) : ContinuousOn (m6_g₂ w ξ) (model6PosDomain ξ) :=
  (continuous_const.mul (continuous_const.add (continuous_const.mul
    (continuous_const.sub continuous_fst)))).continuousOn.div
    (continuous_const.mul ((continuous_const.mul (continuous_const.sub continuous_fst)).add
      continuous_fst)).continuousOn fun _ hp ↦ mul_ne_zero (by norm_num) hp.ne'

private lemma m6_fst (w ξ : ℝ) (p : ℝ × ℝ) :
    (model6RHS w ξ p).1 = p.1 * (1 - p.1) * m6_g₁ w ξ p := by
  rw [model6RHS_apply]; dsimp [m6_g₁]; ring

private lemma m6_snd (w ξ : ℝ) (p : ℝ × ℝ) :
    (model6RHS w ξ p).2 = p.2 * (1 - p.2) * m6_g₂ w ξ p := by
  rw [model6RHS_apply]; dsimp [m6_g₂]; ring

private lemma m6_sol_Icc_mem_posDomain {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol)
    {t : ℝ} (_ht : 0 ≤ t) : ∀ s ∈ Icc 0 t, sol s ∈ model6PosDomain ξ := by
  let C : Set ℝ := {s ∈ Icc 0 t | sol s ∉ model6PosDomain ξ}
  have hC_closed : IsClosed C :=
    (hsol.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc (isOpen_model6PosDomain ξ).isClosed_compl
  by_contra hnot; push Not at hnot; obtain ⟨s₀, hs₀, hns₀⟩ := hnot
  let tstar : ℝ := sInf C
  have hmem : tstar ∈ C := hC_closed.csInf_mem ⟨s₀, hs₀, hns₀⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have h0_mem : sol 0 ∈ model6PosDomain ξ :=
    unitSquare_subset_model6PosDomain hξ (by rwa [hsol.apply_zero])
  have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ hmem.2 (by rwa [← h])
  have hsq_before : ∀ s ∈ Ico 0 tstar, sol s ∈ unitSquare := fun s hs ↦ by
    have hs_mem : ∀ u ∈ Icc 0 s, sol u ∈ model6PosDomain ξ := fun u hu ↦ by
      by_contra hnotu
      exact (not_le_of_gt (hu.2.trans_lt hs.2))
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hu.1, hu.2.trans (hs.2.le.trans hmem.1.2)⟩, hnotu⟩)
    have hloc : ODE.IsLocalForwardODESol (model6RHS w ξ) (model6PosDomain ξ) p₀ s sol :=
      ⟨hs.1, hsol.apply_zero, hs_mem,
        fun u hu ↦ (hsol.hasDerivWithinAt hu.1).mono Icc_subset_Ici_self⟩
    exact local_unitSquare_invariant_of_factored hloc hp₀ (m6_g₁_contOn w ξ) (m6_g₂_contOn w ξ)
      (fun p _ ↦ m6_fst w ξ p) (fun p _ ↦ m6_snd w ξ p) s ⟨hs.1, le_rfl⟩
  have hcont : ContinuousWithinAt sol (Ico 0 tstar) tstar :=
    (hsol.continuousOn tstar (mem_Ici.mpr hmem.1.1)).mono fun _ hs ↦ mem_Ici.mpr hs.1
  have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
  exact hmem.2 (unitSquare_subset_model6PosDomain hξ (isCompact_unitSquare.isClosed.mem_of_tendsto
    hcont (eventually_nhdsWithin_of_forall hsq_before)))

theorem unitSquare_positivelyInvariant_model6RHS {w ξ : ℝ} (hξ : 0 < ξ) :
    ODE.IsPositivelyInvariant (model6RHS w ξ) unitSquare := fun _ hsol h0 t ht ↦
  local_unitSquare_invariant_of_factored
    ⟨ht, rfl, m6_sol_Icc_mem_posDomain hξ h0 hsol ht,
      fun _ hu ↦ (hsol.hasDerivWithinAt hu.1).mono Icc_subset_Ici_self⟩
    h0 (m6_g₁_contOn w ξ) (m6_g₂_contOn w ξ)
    (fun p _ ↦ m6_fst w ξ p) (fun p _ ↦ m6_snd w ξ p) t ⟨ht, le_rfl⟩

theorem interiorUnitSquare_positivelyInvariant_model6RHS {w ξ : ℝ} (hξ : 0 < ξ) :
    ODE.IsPositivelyInvariant (model6RHS w ξ) interiorUnitSquare := fun _ hsol h0 t ht ↦
  local_interiorUnitSquare_invariant_of_factored
    ⟨ht, rfl, m6_sol_Icc_mem_posDomain hξ (interiorUnitSquare_subset_unitSquare h0) hsol ht,
      fun _ hu ↦ (hsol.hasDerivWithinAt hu.1).mono Icc_subset_Ici_self⟩
    h0 (m6_g₁_contOn w ξ) (m6_g₂_contOn w ξ)
    (fun p _ ↦ m6_fst w ξ p) (fun p _ ↦ m6_snd w ξ p) t ⟨ht, le_rfl⟩

theorem existsUnique_globalForward_model6RHS {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ δ →
        EqOn δ sol (Ici 0) := by
  obtain ⟨sol, hsol, huniv_trap, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    (isOpen_model6PosDomain ξ) (locallyLipschitzOn_model6RHS w ξ) isCompact_unitSquare
    (unitSquare_subset_model6PosDomain hξ) hp₀ fun T hT γ hγ t ht ↦
      local_unitSquare_invariant_of_factored hγ hp₀ (m6_g₁_contOn w ξ) (m6_g₂_contOn w ξ)
        (fun p _ ↦ m6_fst w ξ p) (fun p _ ↦ m6_snd w ξ p) t ht
  exact ⟨sol, hsol.mono_domain (subset_univ _), huniv_trap, fun δ hδ t ht ↦ huniq δ
    ⟨hδ.apply_zero, fun s hs ↦ m6_sol_Icc_mem_posDomain hξ hp₀ hδ hs s ⟨hs, le_rfl⟩,
      fun s hs ↦ hδ.hasDerivWithinAt hs⟩ ht⟩

/-! ### 3. Table 6 (`ξ > 0`) Critical Points `N₁`–`N₇`, Classification, and Parameters -/

/-- Critical point `N₁ = (0, 0)` of Model 6 (`ξ > 0`). -/
def model6N₁ : ℝ × ℝ := (0, 0)
theorem model6N₁_def : model6N₁ = (0, 0) := by rfl
/-- Critical point `N₂ = (1, 0)` of Model 6 (`ξ > 0`). -/
def model6N₂ : ℝ × ℝ := (1, 0)
theorem model6N₂_def : model6N₂ = (1, 0) := by rfl
/-- Critical point `N₃ = (0, 1)` of Model 6 (`ξ > 0`). -/
def model6N₃ : ℝ × ℝ := (0, 1)
theorem model6N₃_def : model6N₃ = (0, 1) := by rfl
/-- Critical point `N₄ = (1, 1)` of Model 6 (`ξ > 0`). -/
def model6N₄ : ℝ × ℝ := (1, 1)
theorem model6N₄_def : model6N₄ = (1, 1) := by rfl
/-- Critical point line `N₅ = (0, z)` of Model 6 (`w = -1`, `ξ > 0`). -/
def model6N₅ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model6N₅_def : model6N₅ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model6N₅_apply (z : ℝ) : model6N₅ z = (0, z) := by rfl
/-- Critical point line `N₆ = (x, 0)` of Model 6 (`ξ = 1 + w`, `ξ > 0`). -/
def model6N₆ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model6N₆_def : model6N₆ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model6N₆_apply (x : ℝ) : model6N₆ x = (x, 0) := by rfl
/-- Critical point line `N₇ = (x, 1)` of Model 6 (`ξ = 1 + w`, `ξ > 0`). -/
def model6N₇ (x : ℝ) : ℝ × ℝ := (x, 1)
theorem model6N₇_def : model6N₇ = fun x : ℝ ↦ (x, 1) := by rfl
@[simp] theorem model6N₇_apply (x : ℝ) : model6N₇ x = (x, 1) := by rfl

theorem model6RHS_N₁ (w ξ : ℝ) : model6RHS w ξ model6N₁ = 0 := by
  simp [model6N₁_def, model6RHS_apply]
theorem model6RHS_N₂ (w ξ : ℝ) : model6RHS w ξ model6N₂ = 0 := by
  simp [model6N₂_def, model6RHS_apply]
theorem model6RHS_N₃ (w ξ : ℝ) : model6RHS w ξ model6N₃ = 0 := by
  simp [model6N₃_def, model6RHS_apply]
theorem model6RHS_N₄ (w ξ : ℝ) : model6RHS w ξ model6N₄ = 0 := by
  simp [model6N₄_def, model6RHS_apply]
theorem model6RHS_N₅ (ξ z : ℝ) : model6RHS (-1) ξ (model6N₅ z) = 0 := by
  ext <;> simp [model6N₅_apply, model6RHS_apply]
theorem model6RHS_N₆ {w ξ : ℝ} (h : ξ = 1 + w) (x : ℝ) : model6RHS w ξ (model6N₆ x) = 0 := by
  ext <;> simp [model6N₆_apply, model6RHS_apply, h]
theorem model6RHS_N₇ {w ξ : ℝ} (h : ξ = 1 + w) (x : ℝ) : model6RHS w ξ (model6N₇ x) = 0 := by
  ext <;> simp [model6N₇_apply, model6RHS_apply, h]

/-- Complete classification of equilibria of `model6RHS w ξ` in `unitSquare` for `ξ > 0`. -/
theorem model6RHS_eq_zero_iff_of_mem_unitSquare {w ξ : ℝ} (hξ : 0 < ξ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    model6RHS w ξ p = 0 ↔
      p = model6N₁ ∨ p = model6N₂ ∨ p = model6N₃ ∨ p = model6N₄ ∨
        (w = -1 ∧ p = model6N₅ p.2) ∨ (ξ = 1 + w ∧ (p = model6N₆ p.1 ∨ p = model6N₇ p.1)) := by
  constructor
  · rcases p with ⟨x, z⟩; intro heq
    have hden_pos : 0 < ξ * (1 - x) + x := unitSquare_subset_model6PosDomain hξ hp
    have h1_div : 3 * x * (1 - x) * (1 + w - ξ) / (ξ * (1 - x) + x) = 0 := by
      simpa [model6RHS_apply] using congrArg Prod.fst heq
    have h1 : 3 * x * (1 - x) * (1 + w - ξ) = 0 :=
      (div_eq_zero_iff.mp h1_div).resolve_right hden_pos.ne'
    have h2_div : 3 * ξ * z * (1 - z) * (1 + w * (1 - x)) / (2 * (ξ * (1 - x) + x)) = 0 := by
      simpa [model6RHS_apply] using congrArg Prod.snd heq
    have h2 : 3 * ξ * z * (1 - z) * (1 + w * (1 - x)) = 0 :=
      (div_eq_zero_iff.mp h2_div).resolve_right (mul_ne_zero (by norm_num) hden_pos.ne')
    rcases mul_eq_zero.mp h1 with hxx | hξw
    · rcases mul_eq_zero.mp hxx with hx3 | hx1
      · obtain rfl : x = 0 := (mul_eq_zero.mp hx3).resolve_left (by norm_num)
        rcases mul_eq_zero.mp h2 with hzz | hw1
        · rcases mul_eq_zero.mp hzz with hz3 | hz1
          · obtain rfl : z = 0 :=
              (mul_eq_zero.mp hz3).resolve_left (mul_ne_zero (by norm_num) hξ.ne')
            exact Or.inl (by simp [model6N₁_def])
          · obtain rfl : z = 1 := (sub_eq_zero.mp hz1).symm
            exact Or.inr (Or.inr (Or.inl (by simp [model6N₃_def])))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩))))
      · obtain rfl : x = 1 := (sub_eq_zero.mp hx1).symm
        rcases mul_eq_zero.mp h2 with hzz | hw1
        · rcases mul_eq_zero.mp hzz with hz3 | hz1
          · obtain rfl : z = 0 :=
              (mul_eq_zero.mp hz3).resolve_left (mul_ne_zero (by norm_num) hξ.ne')
            exact Or.inr (Or.inl (by simp [model6N₂_def]))
          · obtain rfl : z = 1 := (sub_eq_zero.mp hz1).symm
            exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [model6N₄_def]))))
        · simp at hw1
    · have hξeq : ξ = 1 + w := by linarith
      rcases mul_eq_zero.mp h2 with hzz | hw1
      · rcases mul_eq_zero.mp hzz with hz3 | hz1
        · obtain rfl : z = 0 :=
            (mul_eq_zero.mp hz3).resolve_left (mul_ne_zero (by norm_num) hξ.ne')
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hξeq, Or.inl rfl⟩))))
        · obtain rfl : z = 1 := (sub_eq_zero.mp hz1).symm
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hξeq, Or.inr rfl⟩))))
      · linarith [show 1 + w * (1 - x) = ξ * (1 - x) + x by rw [hξeq]; ring]
  · rintro (rfl | rfl | rfl | rfl | ⟨rfl, h5⟩ | ⟨rfl, h6 | h7⟩)
    all_goals first
      | exact model6RHS_N₁ w ξ | exact model6RHS_N₂ w ξ | exact model6RHS_N₃ w ξ
      | exact model6RHS_N₄ w ξ | (rw [h5]; exact model6RHS_N₅ ξ p.2)
      | (rw [h6]; exact model6RHS_N₆ rfl p.1) | (rw [h7]; exact model6RHS_N₇ rfl p.1)

/-- Table 6 (`ξ > 0`) cosmological parameters `(Ω_f, Ω_dm^eff, q)` and acceleration conditions
for `N₁`–`N₇` (`N₃` is second-fluid dominated `Ω_f = 1` and `N₄` is DM dominated `Ω_dm^eff = 1`,
vs prose swaps in lines 847 and 849). -/
theorem model6_table6_pos_params {w ξ x_c z_c : ℝ} (hξ : 0 < ξ) (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    (1 - model6N₁.1 = 1 ∧ model6N₁.1 = 0 ∧ model6Decel w ξ model6N₁.1 = (1 + 3 * w) / 2 ∧
      (model6Decel w ξ model6N₁.1 < 0 ↔ w < -(1 / 3))) ∧
    (1 - model6N₂.1 = 0 ∧ model6N₂.1 = 1 ∧ model6Decel w ξ model6N₂.1 = 3 * ξ / 2 - 1 ∧
      (model6Decel w ξ model6N₂.1 < 0 ↔ ξ < 2 / 3)) ∧
    (1 - model6N₃.1 = 1 ∧ model6N₃.1 = 0 ∧ model6Decel w ξ model6N₃.1 = (1 + 3 * w) / 2 ∧
      (model6Decel w ξ model6N₃.1 < 0 ↔ w < -(1 / 3))) ∧
    (1 - model6N₄.1 = 0 ∧ model6N₄.1 = 1 ∧ model6Decel w ξ model6N₄.1 = 3 * ξ / 2 - 1 ∧
      (model6Decel w ξ model6N₄.1 < 0 ↔ ξ < 2 / 3)) ∧
    (1 - (model6N₅ z_c).1 = 1 ∧ (model6N₅ z_c).1 = 0 ∧
      model6Decel (-1) ξ (model6N₅ z_c).1 = -1) ∧
    (1 - (model6N₆ x_c).1 = 1 - x_c ∧ (model6N₆ x_c).1 = x_c ∧
      (ξ = 1 + w → model6Decel w ξ (model6N₆ x_c).1 = (1 + 3 * w) / 2 ∧
        (model6Decel w ξ (model6N₆ x_c).1 < 0 ↔ w < -(1 / 3)))) ∧
    (1 - (model6N₇ x_c).1 = 1 - x_c ∧ (model6N₇ x_c).1 = x_c ∧
      (ξ = 1 + w → model6Decel w ξ (model6N₇ x_c).1 = (1 + 3 * w) / 2 ∧
        (model6Decel w ξ (model6N₇ x_c).1 < 0 ↔ w < -(1 / 3)))) := by
  have hq0 : model6Decel w ξ 0 = (1 + 3 * w) / 2 := by
    rw [model6Decel_apply]; field_simp [hξ.ne']; ring
  have hq1 : model6Decel w ξ 1 = 3 * ξ / 2 - 1 := by rw [model6Decel_apply]; ring
  have hden67 : ξ = 1 + w → model6Decel w ξ x_c = (1 + 3 * w) / 2 := fun h67 ↦ by
    have hd : 0 < ξ * (1 - x_c) + x_c :=
      mem_model6PosDomain_iff.mp (unitSquare_subset_model6PosDomain hξ
        ((mem_unitSquare_iff (p := (x_c, 0))).mpr ⟨hx0, hx1, le_rfl, zero_le_one⟩))
    rw [model6Decel_apply, h67, show 1 + w + 2 * (1 + w - 1) * x_c + 3 * (1 + w) * w * (1 - x_c) =
      (1 + 3 * w) * ((1 + w) * (1 - x_c) + x_c) by ring]
    rw [h67] at hd; field_simp [hd.ne']
  refine ⟨⟨by norm_num [model6N₁_def], rfl, by simpa [model6N₁_def] using hq0,
      by rw [model6N₁_def]; dsimp only; rw [hq0]; constructor <;> intro h <;> linarith⟩,
    ⟨by norm_num [model6N₂_def], rfl, by simpa [model6N₂_def] using hq1,
      by rw [model6N₂_def]; dsimp only; rw [hq1]; constructor <;> intro h <;> linarith⟩,
    ⟨by norm_num [model6N₃_def], rfl, by simpa [model6N₃_def] using hq0,
      by rw [model6N₃_def]; dsimp only; rw [hq0]; constructor <;> intro h <;> linarith⟩,
    ⟨by norm_num [model6N₄_def], rfl, by simpa [model6N₄_def] using hq1,
      by rw [model6N₄_def]; dsimp only; rw [hq1]; constructor <;> intro h <;> linarith⟩,
    ⟨by norm_num, rfl, by rw [model6N₅_apply, model6Decel_apply]; field_simp [hξ.ne']; ring⟩,
    ⟨rfl, rfl, fun h67 ↦ ⟨by rw [model6N₆_apply, hden67 h67],
      by rw [model6N₆_apply, hden67 h67]; constructor <;> intro h <;> linarith⟩⟩,
    ⟨rfl, rfl, fun h67 ↦ ⟨by rw [model6N₇_apply, hden67 h67],
      by rw [model6N₇_apply, hden67 h67]; constructor <;> intro h <;> linarith⟩⟩⟩

/-! ### 4. Jacobians and Characteristic Polynomial Eigenvalues (`N₁`–`N₇`) -/

theorem hasFDerivAt_model6RHS {w ξ x z : ℝ} (hden : ξ * (1 - x) + x ≠ 0) :
    let D := ξ * (1 - x) + x
    let a := 3 * (1 + w - ξ) * ((1 - 2 * x) * D - x * (1 - x) * (1 - ξ)) / D ^ 2
    let c := -(3 * ξ * (1 + w - ξ) * z * (1 - z)) / (2 * D ^ 2)
    let d := 3 * ξ * (1 - 2 * z) * (1 + w * (1 - x)) / (2 * D)
    HasFDerivAt (model6RHS w ξ) (ODE.prodMatrixCLM !![a, 0; c, d]) (x, z) := by
  intro D a c d; let p₀ : ℝ × ℝ := (x, z)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ; let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) dx p₀ := dx.hasFDerivAt
  have hz : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) dz p₀ := dz.hasFDerivAt
  have hD : HasFDerivAt (fun p : ℝ × ℝ ↦ ξ * (1 - p.1) + p.1) ((1 - ξ) • dx) p₀ :=
    (((hx.const_sub 1).const_mul ξ).add hx).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [dx]; ring)
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model6RHS w ξ p).1) (a • dx + (0 : ℝ) • dz) p₀ := by
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ 3 * p.1 * (1 - p.1) * (1 + w - ξ))
        ((3 * (1 - 2 * x) * (1 + w - ξ)) • dx) p₀ :=
      (((hx.const_mul 3).fun_mul (hx.const_sub 1)).mul_const (1 + w - ξ)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dx]; ring)
    refine (hnum.fun_mul ((hasDerivAt_inv hden).comp_hasFDerivAt p₀ hD)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ ?_)
    simp only [p₀, dx, dz, a, D, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, zero_mul, add_zero, Function.comp_apply]
    field_simp [hden]; ring
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (model6RHS w ξ p).2) (c • dx + d • dz) p₀ := by
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ 3 * ξ * p.2 * (1 - p.2) * (1 + w * (1 - p.1)))
        ((-(3 * ξ * w * z * (1 - z))) • dx +
          (3 * ξ * (1 - 2 * z) * (1 + w * (1 - x))) • dz) p₀ :=
      (((hz.const_mul (3 * ξ)).fun_mul (hz.const_sub 1)).fun_mul
        (((hx.const_sub 1).const_mul w).const_add 1)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀, dx, dz]; ring)
    refine (hnum.fun_mul ((hasDerivAt_inv (mul_ne_zero (by norm_num) hden)).comp_hasFDerivAt p₀
      (hD.const_mul 2))).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    simp only [p₀, dx, dz, c, d, D, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
    field_simp [hden]; ring
  exact hasFDerivAt_prodMatrixCLM hf1 hf2

private lemma mat2_eq_m6 {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) :
    !![a₁₁, a₁₂; a₂₁, a₂₂] = !![b₁₁, b₁₂; b₂₁, b₂₂] := by subst h₁₁ h₁₂ h₂₁ h₂₂; rfl

theorem model6_jacobian_N₁ {w ξ : ℝ} (hξ : ξ ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * (1 + w - ξ) / ξ, 0; 0, 3 * (1 + w) / 2]
    HasFDerivAt (model6RHS w ξ) (ODE.prodMatrixCLM M) model6N₁ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ((3 * (1 + w - ξ) / ξ : ℝ) : ℂ) ∨ lam = ((3 * (1 + w) / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model6N₁_def]; convert hasFDerivAt_model6RHS (w := w) (ξ := ξ) (x := 0) (z := 0)
    (by simpa using hξ) using 2
  refine mat2_eq_m6 ?_ rfl ?_ ?_ <;> (field_simp [hξ]; ring)

theorem model6_jacobian_N₂ (w ξ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3 * (1 + w - ξ), 0; 0, 3 * ξ / 2]
    HasFDerivAt (model6RHS w ξ) (ODE.prodMatrixCLM M) model6N₂ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ((-3 * (1 + w - ξ) : ℝ) : ℂ) ∨ lam = ((3 * ξ / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model6N₂_def]; convert hasFDerivAt_model6RHS (w := w) (ξ := ξ) (x := 1) (z := 0)
    (by norm_num) using 2
  refine mat2_eq_m6 ?_ rfl ?_ ?_ <;> ring

theorem model6_jacobian_N₃ {w ξ : ℝ} (hξ : ξ ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![3 * (1 + w - ξ) / ξ, 0; 0, -(3 * (1 + w) / 2)]
    HasFDerivAt (model6RHS w ξ) (ODE.prodMatrixCLM M) model6N₃ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ((3 * (1 + w - ξ) / ξ : ℝ) : ℂ) ∨ lam = ((-(3 * (1 + w) / 2) : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model6N₃_def]; convert hasFDerivAt_model6RHS (w := w) (ξ := ξ) (x := 0) (z := 1)
    (by simpa using hξ) using 2
  refine mat2_eq_m6 ?_ rfl ?_ ?_ <;> (field_simp [hξ]; ring)

theorem model6_jacobian_N₄ (w ξ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3 * (1 + w - ξ), 0; 0, -(3 * ξ / 2)]
    HasFDerivAt (model6RHS w ξ) (ODE.prodMatrixCLM M) model6N₄ ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ((-3 * (1 + w - ξ) : ℝ) : ℂ) ∨ lam = ((-(3 * ξ / 2) : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ charpoly_roots_of_diag_zero (Or.inl rfl) lam⟩
  rw [model6N₄_def]; convert hasFDerivAt_model6RHS (w := w) (ξ := ξ) (x := 1) (z := 1)
    (by norm_num) using 2
  refine mat2_eq_m6 ?_ rfl ?_ ?_ <;> ring

theorem model6_jacobian_N₅ {ξ : ℝ} (hξ : ξ ≠ 0) (z_c : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 0; (3 / 2) * z_c * (1 - z_c), 0]
    HasFDerivAt (model6RHS (-1) ξ) (ODE.prodMatrixCLM M) (model6N₅ z_c) ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔ lam = (-3 : ℂ) ∨ lam = 0 := by
  intro M; refine ⟨?_, fun lam ↦ ?_⟩
  · rw [model6N₅_apply]; convert hasFDerivAt_model6RHS (w := -1) (ξ := ξ) (x := 0) (z := z_c)
      (by simpa using hξ) using 2
    refine mat2_eq_m6 ?_ rfl ?_ ?_ <;> (field_simp [hξ]; ring)
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inr rfl) lam

theorem model6_jacobian_N₆ {w ξ x_c : ℝ} (h6 : ξ = 1 + w) (hden : ξ * (1 - x_c) + x_c ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 3 * (1 + w) / 2]
    HasFDerivAt (model6RHS w ξ) (ODE.prodMatrixCLM M) (model6N₆ x_c) ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = 0 ∨ lam = ((3 * (1 + w) / 2 : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ ?_⟩
  · rw [model6N₆_apply]; convert hasFDerivAt_model6RHS (w := w) (ξ := ξ) (x := x_c) (z := 0)
      hden using 2
    refine mat2_eq_m6 (by simp [h6]) rfl (by simp [h6]) ?_
    rw [h6] at hden ⊢; rw [show 1 + w * (1 - x_c) = (1 + w) * (1 - x_c) + x_c by ring]
    field_simp [hden]; ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl) lam

theorem model6_jacobian_N₇ {w ξ x_c : ℝ} (h6 : ξ = 1 + w) (hden : ξ * (1 - x_c) + x_c ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, -(3 * (1 + w) / 2)]
    HasFDerivAt (model6RHS w ξ) (ODE.prodMatrixCLM M) (model6N₇ x_c) ∧
    ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = 0 ∨ lam = ((-(3 * (1 + w) / 2) : ℝ) : ℂ) := by
  intro M; refine ⟨?_, fun lam ↦ ?_⟩
  · rw [model6N₇_apply]; convert hasFDerivAt_model6RHS (w := w) (ξ := ξ) (x := x_c) (z := 1)
      hden using 2
    refine mat2_eq_m6 (by simp [h6]) rfl (by simp [h6]) ?_
    rw [h6] at hden ⊢; rw [show 1 + w * (1 - x_c) = (1 + w) * (1 - x_c) + x_c by ring]
    field_simp [hden]; ring
  · simpa [M] using charpoly_roots_of_diag_zero (M := M) (Or.inl rfl) lam

/-! ### 5. Local Stability and Physical-Domain Instability (`N₁`–`N₇`) -/

private lemma m6_contDiffAt {w ξ : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ model6PosDomain ξ) :
    ContDiffAt ℝ 1 (model6RHS w ξ) p₀ :=
  ((contDiffOn_model6RHS w ξ).contDiffAt ((isOpen_model6PosDomain ξ).mem_nhds hp₀)).of_le le_top

private lemma m6_ball_pos_zero {δ : ℝ} (hδ : 0 < δ) : min (δ / 2) (1 / 2) ∈ ball (0 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma m6_ball_pos_one {δ : ℝ} (hδ : 0 < δ) :
    1 - min (δ / 2) (1 / 2) ∈ ball (1 : ℝ) δ := by
  rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
    abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma m6_ball_prod {x₀ z₀ x z δ : ℝ} (hx : x ∈ ball x₀ δ) (hz : z ∈ ball z₀ δ) :
    (x, z) ∈ ball (x₀, z₀) δ := by
  rw [mem_ball_iff_norm]; exact max_lt (mem_ball_iff_norm.mp hx) (mem_ball_iff_norm.mp hz)

private lemma m6_edge_lip (c : ℝ) : LocallyLipschitzOn univ (fun z : ℝ ↦ c * z * (1 - z)) :=
  locallyLipschitzOn_univ_of_contDiff
    (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).of_le le_top)

private lemma m6_not_stabIn_edge_z0 {f : ℝ × ℝ → ℝ × ℝ} {x₀ c : ℝ} (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1)
    (hc : 0 < c) (hedge : ∀ z, f (x₀, z) = (0, c * z * (1 - z))) :
    ¬ ODE.IsLyapunovStableIn f unitSquare (x₀, 0) :=
  not_isLyapunovStableIn_edge_z_add (by norm_num : (0 : ℝ) < 1 / 2) (m6_edge_lip c) hedge
    (fun z hz h0 ↦ by
      have hle : z ≤ 1 / 2 := by simpa [mem_closedBall, Real.dist_eq, abs_of_pos h0] using hz
      exact mul_pos (mul_pos hc h0) (by linarith))
    fun δ hδ ↦ ⟨min (δ / 2) (1 / 2), m6_ball_pos_zero hδ, mem_unitSquare_iff.mpr
      ⟨hx0, hx1, (lt_min (half_pos hδ) (by norm_num)).le, (min_le_right _ _).trans (by norm_num)⟩,
      lt_min (half_pos hδ) (by norm_num)⟩

private lemma m6_not_stabIn_edge_z1 {f : ℝ × ℝ → ℝ × ℝ} {x₀ c : ℝ} (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1)
    (hc : c < 0) (hedge : ∀ z, f (x₀, z) = (0, c * z * (1 - z))) :
    ¬ ODE.IsLyapunovStableIn f unitSquare (x₀, 1) :=
  not_isLyapunovStableIn_edge_z_sub (by norm_num : (0 : ℝ) < 1 / 2) (m6_edge_lip c) hedge
    (fun z hz h1 ↦ by
      have hge : 1 / 2 ≤ z := by linarith [(abs_le.mp (mem_closedBall_iff_norm.mp hz)).1]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (by linarith)) (sub_pos.mpr h1))
    fun δ hδ ↦
      have hm : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
      ⟨1 - min (δ / 2) (1 / 2), m6_ball_pos_one hδ,
        (mem_unitSquare_iff (p := (x₀, 1 - min (δ / 2) (1 / 2)))).mpr
          ⟨hx0, hx1, by dsimp; linarith [min_le_right (δ / 2) (1 / 2)], by dsimp; linarith⟩,
        by linarith⟩

private lemma m6_not_stabIn_x_zero_lt {w ξ z₀ : ℝ} (hξ : 0 < ξ) (h : ξ < 1 + w)
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare (0, z₀) := by
  let r₀ := min (1 / 2) ((min ξ 1) / (2 * (|1 - ξ| + 1)))
  refine not_isLyapunovStableIn_chetaev_x_add (isOpen_model6PosDomain ξ) (m6_ball_r_pos hξ)
    (fun p hp ↦ lt_of_lt_of_le (half_pos (lt_min hξ one_pos)) (m6_denom_ball hξ le_rfl zero_le_one
      ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp))))
    (locallyLipschitzOn_model6RHS w ξ) (fun p hp hp1 ↦ ?_) fun δ hδ ↦
      have hm : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
      ⟨(min (δ / 2) (1 / 2), z₀), ⟨m6_ball_prod (m6_ball_pos_zero hδ) (mem_ball_self hδ),
        mem_unitSquare_iff.mpr ⟨hm.le, (min_le_right _ _).trans (by norm_num), hz0, hz1⟩⟩, hm⟩
  have hpx : |p.1 - 0| ≤ r₀ := (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
  have hp_le : p.1 ≤ 1 / 2 := by linarith [(abs_le.mp (hpx.trans (min_le_left _ _))).2]
  rw [model6RHS_apply]; exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hp1)
    (by linarith)) (by linarith))
    (lt_of_lt_of_le (half_pos (lt_min hξ one_pos)) (m6_denom_ball hξ le_rfl zero_le_one hpx))

private lemma m6_not_stabIn_x_one_gt {w ξ z₀ : ℝ} (hξ : 0 < ξ) (h : 1 + w < ξ)
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare (1, z₀) := by
  let r₀ := min (1 / 2) ((min ξ 1) / (2 * (|1 - ξ| + 1)))
  refine not_isLyapunovStableIn_chetaev_x_sub (isOpen_model6PosDomain ξ) (m6_ball_r_pos hξ)
    (fun p hp ↦ lt_of_lt_of_le (half_pos (lt_min hξ one_pos)) (m6_denom_ball hξ zero_le_one le_rfl
      ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp))))
    (locallyLipschitzOn_model6RHS w ξ) (fun p hp hp1 ↦ ?_) fun δ hδ ↦
      have hm : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
      ⟨(1 - min (δ / 2) (1 / 2), z₀), ⟨m6_ball_prod (m6_ball_pos_one hδ) (mem_ball_self hδ),
        (mem_unitSquare_iff (p := (1 - min (δ / 2) (1 / 2), z₀))).mpr
          ⟨by dsimp; linarith [min_le_right (δ / 2) (1 / 2)], by dsimp; linarith, hz0, hz1⟩⟩,
        by dsimp; linarith⟩
  have hpx : |p.1 - 1| ≤ r₀ := (le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)
  have hp_ge : 1 / 2 ≤ p.1 := by linarith [(abs_le.mp (hpx.trans (min_le_left _ _))).1]
  rw [model6RHS_apply]; exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
      (by linarith))
    (lt_of_lt_of_le (half_pos (lt_min hξ one_pos)) (m6_denom_ball hξ zero_le_one le_rfl hpx))

theorem model6_N₅_isLyapunovStable {ξ : ℝ} (hξ : 0 < ξ) (z_c : ℝ) :
    ODE.IsLyapunovStable (model6RHS (-1) ξ) (model6N₅ z_c) := by
  let gx : ℝ × ℝ → ℝ := fun p ↦ 3 * ξ * (1 - p.1) / (ξ * (1 - p.1) + p.1)
  have hgx_cont : ContinuousAt gx (0, z_c) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hξ.ne')
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp (hgx_cont (Ioi_mem_nhds
    (by dsimp [gx]; rw [sub_zero, mul_one, add_zero]; field_simp [hξ.ne']; norm_num :
      (3 / 2 : ℝ) < gx (0, z_c))))
  let r₂ := min (1 / 2) ((min ξ 1) / (2 * (|1 - ξ| + 1)))
  let r₀ := min (r₁ / 2) r₂; have hr₀ : 0 < r₀ := lt_min (half_pos hr₁) (m6_ball_r_pos hξ)
  let h : ℝ × ℝ → ℝ := fun p ↦ 3 * ξ * p.2 * (1 - p.2) / (2 * (ξ * (1 - p.1) + p.1))
  have hh_cont : ContinuousOn h (closedBall (0, z_c) r₀) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 3 * ξ * p.2 * (1 - p.2)).continuousOn.div
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * (ξ * (1 - p.1) + p.1)).continuousOn
      fun p hp ↦ mul_ne_zero (by norm_num) (lt_of_lt_of_le (half_pos (lt_min hξ one_pos))
        (m6_denom_ball hξ le_rfl zero_le_one (((le_max_left _ _).trans
          (mem_closedBall_iff_norm.mp hp)).trans (min_le_right _ _)))).ne'
  obtain ⟨C, hC⟩ := (isCompact_closedBall ((0 : ℝ), z_c) r₀).exists_bound_of_continuousOn hh_cont
  refine isLyapunovStable_center_x (model6RHS_N₅ ξ z_c) hr₀ (c₁ := 3 / 2) (by norm_num)
    (norm_nonneg _ |>.trans (hC (0, z_c) (mem_closedBall_self hr₀.le))) fun p hp ↦ ?_
  have hd : ξ * (1 - p.1) + p.1 ≠ 0 := (lt_of_lt_of_le (half_pos (lt_min hξ one_pos))
    (m6_denom_ball hξ le_rfl zero_le_one (((le_max_left _ _).trans
      (mem_closedBall_iff_norm.mp hp)).trans (min_le_right _ _)))).ne'
  refine ⟨⟨gx p, ?_, (hmem ((mem_closedBall.mp hp).trans_lt ((min_le_left _ _).trans_lt
    (half_lt_self hr₁)))).le⟩, ?_⟩
  · rw [model6RHS_apply, model6N₅_apply]; dsimp [gx]; field_simp [hd]; ring
  · rw [model6RHS_apply, model6N₅_apply, show 3 * ξ * p.2 * (1 - p.2) * (1 + -1 * (1 - p.1)) /
      (2 * (ξ * (1 - p.1) + p.1)) = h p * (p.1 - 0) by dsimp [h]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC p hp) (abs_nonneg _)

theorem model6_N₇_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ) (h7 : ξ = 1 + w) {x_c : ℝ}
    (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    ODE.IsLyapunovStable (model6RHS w ξ) (model6N₇ x_c) := by
  let r₀ := min (1 / 2) ((min ξ 1) / (2 * (|1 - ξ| + 1)))
  refine isLyapunovStable_center_z (model6RHS_N₇ h7 x_c) (m6_ball_r_pos hξ) (c₁ := (3 / 4) * ξ)
    (by positivity) le_rfl fun p hp ↦ ⟨⟨(3 / 2) * ξ * p.2, ?_, ?_⟩, ?_⟩
  · have hd : ξ * (1 - p.1) + p.1 ≠ 0 := (lt_of_lt_of_le (half_pos (lt_min hξ one_pos))
      (m6_denom_ball hξ hx0 hx1 ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)))).ne'
    have h1w : 1 + w * (1 - p.1) = ξ * (1 - p.1) + p.1 := by rw [h7]; ring
    rw [model6RHS_apply, model6N₇_apply, h1w]; dsimp only; field_simp [hd]; ring
  · have hp' : p ∈ closedBall (x_c, 1) r₀ := by simpa only [model6N₇_apply] using hp
    have hpz_sub : |(p - (x_c, 1)).2| ≤ 1 / 2 :=
      ((le_max_right _ _).trans (mem_closedBall_iff_norm.mp hp')).trans (min_le_left _ _)
    have hpz_abs : |p.2 - 1| ≤ 1 / 2 := by simpa using hpz_sub
    have hpz : 1 / 2 ≤ p.2 := by linarith [(abs_le.mp hpz_abs).1]
    nlinarith
  · rw [model6RHS_apply, h7]; simp

theorem model6_N₁_isLocallyAsymptoticallyStable {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ)
    (hw : w < -1) : ODE.IsLocallyAsymptoticallyStable (model6RHS w ξ) model6N₁ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model6RHS_N₁ w ξ)
    (model6_jacobian_N₁ hξ.ne').1 (Or.inl rfl)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h1)) hξ)
    (by simp; linarith)

theorem model6_N₁_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ) (hw : w ≤ -1) :
    ODE.IsLyapunovStable (model6RHS w ξ) model6N₁ := by
  rcases hw.lt_or_eq with hlt | rfl
  · exact (model6_N₁_isLocallyAsymptoticallyStable hξ h1 hlt).isLyapunovStable
  · rw [model6N₁_def, ← model6N₅_apply 0]; exact model6_N₅_isLyapunovStable hξ 0

theorem model6_N₁_not_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ)
    (h : ξ < 1 + w ∨ (1 + w < ξ ∧ -1 < w)) : ¬ ODE.IsLyapunovStable (model6RHS w ξ) model6N₁ := by
  have hc1 := m6_contDiffAt (w := w) (p₀ := model6N₁)
    (unitSquare_subset_model6PosDomain hξ (by simp [model6N₁_def]))
  rcases h with hlt | ⟨hgt, hw⟩
  · exact not_isLyapunovStable_of_diag_pos (model6RHS_N₁ w ξ) hc1
      (model6_jacobian_N₁ hξ.ne').1 (Or.inl rfl) (div_pos (by linarith) hξ) (by simp; linarith)
  · exact not_isLyapunovStable_of_diag_opp (model6RHS_N₁ w ξ) hc1
      (model6_jacobian_N₁ hξ.ne').1 (Or.inl rfl)
      (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hξ) (by simp; linarith))

theorem model6_N₁_not_isLyapunovStableIn_unitSquare {w ξ : ℝ} (hξ : 0 < ξ)
    (h : ξ < 1 + w ∨ -1 < w) : ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₁ := by
  rw [model6N₁_def]
  rcases h with hlt | hw
  · exact m6_not_stabIn_x_zero_lt hξ hlt le_rfl zero_le_one
  · exact m6_not_stabIn_edge_z0 le_rfl zero_le_one (by linarith : 0 < (3 / 2) * (1 + w))
      fun z ↦ by
        rw [model6RHS_apply]; ext
        · dsimp; ring
        · dsimp; field_simp [hξ.ne']; ring

theorem model6_N₁_isLyapunovStableIn_unitSquare_iff {w ξ : ℝ} (hξ : 0 < ξ) :
    ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₁ ↔ 1 + w < ξ ∧ w ≤ -1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ (ODE.isLyapunovStableIn_univ_iff.mpr
    (model6_N₁_isLyapunovStable hξ h1 h2)).mono_set (subset_univ _) (by simp [model6N₁_def])⟩
  by_contra hnot; rw [not_and_or] at hnot
  rcases hnot with h1 | h2
  · rcases (not_lt.mp h1).lt_or_eq with hlt | heq
    · exact model6_N₁_not_isLyapunovStableIn_unitSquare hξ (Or.inl hlt) h
    · exact model6_N₁_not_isLyapunovStableIn_unitSquare hξ (Or.inr (by linarith)) h
  · exact model6_N₁_not_isLyapunovStableIn_unitSquare hξ (Or.inr (not_le.mp h2)) h

theorem model6_N₂_not_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ) (hne : ξ ≠ 1 + w) :
    ¬ ODE.IsLyapunovStable (model6RHS w ξ) model6N₂ := by
  have hc1 := m6_contDiffAt (w := w) (p₀ := model6N₂)
    (unitSquare_subset_model6PosDomain hξ (by simp [model6N₂_def]))
  rcases hne.lt_or_gt with hlt | hgt
  · exact not_isLyapunovStable_of_diag_opp (model6RHS_N₂ w ξ) hc1
      (model6_jacobian_N₂ w ξ).1 (Or.inl rfl)
      (mul_neg_of_neg_of_pos (by simp; linarith) (by simp; linarith))
  · exact not_isLyapunovStable_of_diag_pos (model6RHS_N₂ w ξ) hc1
      (model6_jacobian_N₂ w ξ).1 (Or.inl rfl) (by simp; linarith) (by simp; linarith)

theorem model6_N₂_not_isLyapunovStableIn_unitSquare {w ξ : ℝ} (hξ : 0 < ξ) :
    ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₂ := by
  rw [model6N₂_def]
  exact m6_not_stabIn_edge_z0 zero_le_one le_rfl (by linarith : 0 < (3 / 2) * ξ)
    fun z ↦ by rw [model6RHS_apply]; ext <;> dsimp <;> ring

theorem model6_N₃_isLocallyAsymptoticallyStable {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ)
    (hw : -1 < w) : ODE.IsLocallyAsymptoticallyStable (model6RHS w ξ) model6N₃ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model6RHS_N₃ w ξ)
    (model6_jacobian_N₃ hξ.ne').1 (Or.inl rfl) (div_neg_of_neg_of_pos (by linarith) hξ)
    (by simp; linarith)

theorem model6_N₃_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w ≤ ξ) (hw : -1 ≤ w) :
    ODE.IsLyapunovStable (model6RHS w ξ) model6N₃ := by
  rcases h1.lt_or_eq with hlt | heq
  · rcases hw.lt_or_eq with hgt | rfl
    · exact (model6_N₃_isLocallyAsymptoticallyStable hξ hlt hgt).isLyapunovStable
    · rw [model6N₃_def, ← model6N₅_apply 1]; exact model6_N₅_isLyapunovStable hξ 1
  · rw [model6N₃_def, ← model6N₇_apply 0]
    exact model6_N₇_isLyapunovStable hξ heq.symm le_rfl zero_le_one

theorem model6_N₃_not_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ)
    (h : ξ < 1 + w ∨ (1 + w < ξ ∧ w < -1)) : ¬ ODE.IsLyapunovStable (model6RHS w ξ) model6N₃ := by
  have hc1 := m6_contDiffAt (w := w) (p₀ := model6N₃)
    (unitSquare_subset_model6PosDomain hξ (by simp [model6N₃_def]))
  rcases h with hlt | ⟨hgt, hw⟩
  · exact not_isLyapunovStable_of_diag_opp (model6RHS_N₃ w ξ) hc1
      (model6_jacobian_N₃ hξ.ne').1 (Or.inl rfl)
      (mul_neg_of_pos_of_neg (div_pos (by linarith) hξ) (by simp; linarith))
  · exact not_isLyapunovStable_of_diag_opp (model6RHS_N₃ w ξ) hc1
      (model6_jacobian_N₃ hξ.ne').1 (Or.inl rfl)
      (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hξ) (by simp; linarith))

theorem model6_N₃_not_isLyapunovStableIn_unitSquare {w ξ : ℝ} (hξ : 0 < ξ)
    (h : ξ < 1 + w ∨ w < -1) : ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₃ := by
  rw [model6N₃_def]
  rcases h with hlt | hw
  · exact m6_not_stabIn_x_zero_lt hξ hlt zero_le_one le_rfl
  · exact m6_not_stabIn_edge_z1 le_rfl zero_le_one (by linarith : (3 / 2) * (1 + w) < 0)
      fun z ↦ by
        rw [model6RHS_apply]; ext
        · dsimp; ring
        · dsimp; field_simp [hξ.ne']; ring

theorem model6_N₃_isLyapunovStableIn_unitSquare_iff {w ξ : ℝ} (hξ : 0 < ξ) :
    ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₃ ↔ 1 + w ≤ ξ ∧ -1 ≤ w := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ (ODE.isLyapunovStableIn_univ_iff.mpr
    (model6_N₃_isLyapunovStable hξ h1 h2)).mono_set (subset_univ _) (by simp [model6N₃_def])⟩
  by_contra hnot; rw [not_and_or] at hnot
  exact model6_N₃_not_isLyapunovStableIn_unitSquare hξ (hnot.imp not_le.mp not_le.mp) h

theorem model6_N₄_isLocallyAsymptoticallyStable {w ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ < 1 + w) :
    ODE.IsLocallyAsymptoticallyStable (model6RHS w ξ) model6N₄ :=
  isLocallyAsymptoticallyStable_of_diag_neg (model6RHS_N₄ w ξ)
    (model6_jacobian_N₄ w ξ).1 (Or.inl rfl) (by simp; linarith) (by simp; linarith)

theorem model6_N₄_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ ≤ 1 + w) :
    ODE.IsLyapunovStable (model6RHS w ξ) model6N₄ := by
  rcases h1.lt_or_eq with hlt | heq
  · exact (model6_N₄_isLocallyAsymptoticallyStable hξ hlt).isLyapunovStable
  · rw [model6N₄_def, ← model6N₇_apply 1]
    exact model6_N₇_isLyapunovStable hξ heq zero_le_one le_rfl

theorem model6_N₄_not_isLyapunovStable {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ) :
    ¬ ODE.IsLyapunovStable (model6RHS w ξ) model6N₄ :=
  not_isLyapunovStable_of_diag_opp (model6RHS_N₄ w ξ)
    (m6_contDiffAt (unitSquare_subset_model6PosDomain hξ (by simp [model6N₄_def])))
    (model6_jacobian_N₄ w ξ).1 (Or.inl rfl)
    (mul_neg_of_pos_of_neg (by simp; linarith) (by simp; linarith))

theorem model6_N₄_not_isLyapunovStableIn_unitSquare {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ) :
    ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₄ := by
  rw [model6N₄_def]; exact m6_not_stabIn_x_one_gt hξ h1 zero_le_one le_rfl

theorem model6_N₄_isLyapunovStableIn_unitSquare_iff {w ξ : ℝ} (hξ : 0 < ξ) :
    ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₄ ↔ ξ ≤ 1 + w := by
  refine ⟨fun h ↦ by
    by_contra hgt
    exact model6_N₄_not_isLyapunovStableIn_unitSquare hξ (not_le.mp hgt) h,
    fun h ↦ (ODE.isLyapunovStableIn_univ_iff.mpr
      (model6_N₄_isLyapunovStable hξ h)).mono_set (subset_univ _) (by simp [model6N₄_def])⟩

theorem model6_N₆_not_isLyapunovStableIn_unitSquare {w ξ x_c : ℝ} (hξ : 0 < ξ) (h6 : ξ = 1 + w)
    (hx0 : 0 ≤ x_c) (hx1 : x_c ≤ 1) :
    ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare (model6N₆ x_c) := by
  rw [model6N₆_apply]
  refine not_isLyapunovStableIn_chetaev_z_add (isOpen_model6PosDomain ξ) (m6_ball_r_pos hξ)
    (fun p hp ↦ lt_of_lt_of_le (half_pos (lt_min hξ one_pos)) (m6_denom_ball hξ hx0 hx1
      ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp))))
    (locallyLipschitzOn_model6RHS w ξ) (fun p hp hp2 ↦ ?_) fun δ hδ ↦
      have hm : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
      ⟨(x_c, min (δ / 2) (1 / 2)), ⟨m6_ball_prod (mem_ball_self hδ) (m6_ball_pos_zero hδ),
        mem_unitSquare_iff.mpr ⟨hx0, hx1, hm.le, (min_le_right _ _).trans (by norm_num)⟩⟩, hm⟩
  have hpz : p.2 ≤ 1 / 2 := by
    simpa using (abs_le.mp (((le_max_right _ _).trans
      (mem_closedBall_iff_norm.mp hp)).trans (min_le_left _ _))).2
  have hd_pos : 0 < ξ * (1 - p.1) + p.1 := lt_of_lt_of_le (half_pos (lt_min hξ one_pos))
    (m6_denom_ball hξ hx0 hx1 ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hp)))
  have h1w : 1 + w * (1 - p.1) = ξ * (1 - p.1) + p.1 := by rw [h6]; ring
  rw [model6RHS_apply, h1w]; dsimp only at hp2 ⊢
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hξ) hp2) (by linarith)) hd_pos)
    (mul_pos (by norm_num) hd_pos)

/-! ### 6. Global Phase-Space Attractors and `w = -1` Conserved Integral (`ξ > 0`) -/

private lemma m6_sol_mem {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol)
    {t : ℝ} (ht : 0 ≤ t) : sol t ∈ unitSquare :=
  unitSquare_positivelyInvariant_model6RHS hξ sol (by rwa [hsol.apply_zero])
    (by rwa [hsol.apply_zero]) t ht

private lemma m6_fst_deriv {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (h : ODE.IsGlobalForwardODESol f univ p₀ sol) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ (sol u).1) (f (sol s)).1 (Ici s) s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h.hasDerivWithinAt_Ici hs)

private lemma m6_snd_deriv {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (h : ODE.IsGlobalForwardODESol f univ p₀ sol) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ (sol u).2) (f (sol s)).2 (Ici s) s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h.hasDerivWithinAt_Ici hs)

private lemma m6_pos_Ici {y g : ℝ → ℝ} (hy0 : 0 < y 0) (hyc : ContinuousOn y (Ici 0))
    (hgc : ContinuousOn g (Ici 0)) (hyd : ∀ s ≥ 0, HasDerivWithinAt y (y s * g s) (Ici s) s)
    {t : ℝ} (ht : 0 ≤ t) : 0 < y t :=
  pos_on_Icc_of_hasDerivWithinAt_mul ht (hyc.mono Icc_subset_Ici_self)
    (hgc.mono Icc_subset_Ici_self) (fun _ hs ↦ hyd _ hs.1) hy0 t ⟨ht, le_rfl⟩

theorem model6_x_pos {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    (hx0 : 0 < p₀.1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    0 < (sol t).1 :=
  m6_pos_Ici (by dsimp; rwa [hsol.apply_zero])
    (continuous_fst.comp_continuousOn hsol.continuousOn)
    (((continuousOn_const (c := (1 : ℝ))).sub
      (continuous_fst.comp_continuousOn hsol.continuousOn)).fun_mul
      ((m6_g₁_contOn w ξ).comp hsol.continuousOn fun _ h ↦
        unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀ hsol h)))
    (fun _ hs ↦ (m6_fst_deriv hsol hs).congr_deriv
      (by dsimp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply]; rw [m6_fst]; ring)) ht

theorem model6_x_lt_one {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    (hx1 : p₀.1 < 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    (sol t).1 < 1 := by
  have h := m6_pos_Ici (y := fun t ↦ 1 - (sol t).1) (by rw [hsol.apply_zero]; linarith)
    (continuousOn_const.sub (continuous_fst.comp_continuousOn hsol.continuousOn))
    ((continuous_fst.comp_continuousOn hsol.continuousOn).neg.fun_mul
      ((m6_g₁_contOn w ξ).comp hsol.continuousOn fun _ h ↦
        unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀ hsol h)))
    (fun _ hs ↦ ((m6_fst_deriv hsol hs).const_sub 1).congr_deriv
      (by dsimp only [Function.comp_def, Pi.mul_apply, Pi.neg_apply]; rw [m6_fst]; ring)) ht
  linarith

theorem model6_z_pos {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    (hz0 : 0 < p₀.2) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    0 < (sol t).2 :=
  m6_pos_Ici (by dsimp; rwa [hsol.apply_zero])
    (continuous_snd.comp_continuousOn hsol.continuousOn)
    (((continuousOn_const (c := (1 : ℝ))).sub
      (continuous_snd.comp_continuousOn hsol.continuousOn)).fun_mul
      ((m6_g₂_contOn w ξ).comp hsol.continuousOn fun _ h ↦
        unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀ hsol h)))
    (fun _ hs ↦ (m6_snd_deriv hsol hs).congr_deriv
      (by dsimp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply]; rw [m6_snd]; ring)) ht

theorem model6_z_lt_one {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    (hz1 : p₀.2 < 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) {t : ℝ} (ht : 0 ≤ t) :
    (sol t).2 < 1 := by
  have h := m6_pos_Ici (y := fun t ↦ 1 - (sol t).2) (by rw [hsol.apply_zero]; linarith)
    (continuousOn_const.sub (continuous_snd.comp_continuousOn hsol.continuousOn))
    ((continuous_snd.comp_continuousOn hsol.continuousOn).neg.fun_mul
      ((m6_g₂_contOn w ξ).comp hsol.continuousOn fun _ h ↦
        unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀ hsol h)))
    (fun _ hs ↦ ((m6_snd_deriv hsol hs).const_sub 1).congr_deriv
      (by dsimp only [Function.comp_def, Pi.mul_apply, Pi.neg_apply]; rw [m6_snd]; ring)) ht
  linarith

private lemma m6_tendsto_fst_zero {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) (hx1 : p₀.1 < 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) :
    Tendsto (fun t ↦ (sol t).1) atTop (𝓝 0) := by
  have hM : 0 < max ξ 1 := lt_max_of_lt_left hξ
  refine tendsto_zero_of_logistic_le (c := 3 * (ξ - 1 - w) / max ξ 1)
    (div_pos (by linarith) hM) (by rwa [hsol.apply_zero])
    (fun t ht ↦ let h := mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀ hsol ht); ⟨h.1, h.2.1⟩)
    (continuous_fst.comp_continuousOn hsol.continuousOn) (fun t ht ↦ m6_fst_deriv hsol ht)
    fun t ht ↦ ?_
  have hst := mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀ hsol ht)
  have hd := model6Denom_bounds_of_mem (ξ := ξ) hst.1 hst.2.1
  have hinv := inv_anti₀ (lt_of_lt_of_le (lt_min hξ one_pos) hd.1) hd.2
  have hmul := mul_le_mul_of_nonneg_left hinv
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hst.1)
      (sub_nonneg.mpr hst.2.1)) (by linarith : 0 ≤ ξ - 1 - w))
  rw [model6RHS_apply]; calc 3 * (sol t).1 * (1 - (sol t).1) * (1 + w - ξ) /
      (ξ * (1 - (sol t).1) + (sol t).1)
      = -(3 * (sol t).1 * (1 - (sol t).1) * (ξ - 1 - w) *
        (ξ * (1 - (sol t).1) + (sol t).1)⁻¹) := by ring
    _ ≤ -(3 * (sol t).1 * (1 - (sol t).1) * (ξ - 1 - w) * (max ξ 1)⁻¹) := by linarith [hmul]
    _ = -(3 * (ξ - 1 - w) / max ξ 1) * (sol t).1 * (1 - (sol t).1) := by ring

private lemma m6_tendsto_fst_one {w ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ < 1 + w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) (hx0 : 0 < p₀.1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) :
    Tendsto (fun t ↦ (sol t).1) atTop (𝓝 1) := by
  have hM : 0 < max ξ 1 := lt_max_of_lt_left hξ
  refine tendsto_one_of_logistic_ge (c := 3 * (1 + w - ξ) / max ξ 1)
    (div_pos (by linarith) hM) (by rwa [hsol.apply_zero])
    (fun t ht ↦ let h := mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀ hsol ht); ⟨h.1, h.2.1⟩)
    (continuous_fst.comp_continuousOn hsol.continuousOn) (fun t ht ↦ m6_fst_deriv hsol ht)
    fun t ht ↦ ?_
  have hst := mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀ hsol ht)
  have hd := model6Denom_bounds_of_mem (ξ := ξ) hst.1 hst.2.1
  have hinv := inv_anti₀ (lt_of_lt_of_le (lt_min hξ one_pos) hd.1) hd.2
  have hmul := mul_le_mul_of_nonneg_left hinv
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hst.1)
      (sub_nonneg.mpr hst.2.1)) (by linarith : 0 ≤ 1 + w - ξ))
  rw [model6RHS_apply]; calc 3 * (1 + w - ξ) / max ξ 1 * (sol t).1 * (1 - (sol t).1)
      = 3 * (sol t).1 * (1 - (sol t).1) * (1 + w - ξ) * (max ξ 1)⁻¹ := by ring
    _ ≤ 3 * (sol t).1 * (1 - (sol t).1) * (1 + w - ξ) *
        (ξ * (1 - (sol t).1) + (sol t).1)⁻¹ := hmul
    _ = 3 * (sol t).1 * (1 - (sol t).1) * (1 + w - ξ) /
        (ξ * (1 - (sol t).1) + (sol t).1) := by ring

private lemma m6_err_tendsto_zero {ξ a : ℝ} (hξ : 0 < ξ) {sol : ℝ → ℝ × ℝ} {y : ℝ → ℝ}
    (hmem : ∀ t ≥ 0, sol t ∈ unitSquare) (hy_nn : ∀ t ≥ 0, 0 ≤ y t)
    (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun t ↦ a * y t / (2 * (ξ * (1 - (sol t).1) + (sol t).1))) atTop (𝓝 0) := by
  let m := min ξ 1; have hm : 0 < m := lt_min hξ one_pos
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [mul_zero] using hy.const_mul (|a| / (2 * m)))
    (by filter_upwards with t; exact norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hst := mem_unitSquare_iff.mp (hmem t ht)
        have hd := (model6Denom_bounds_of_mem (ξ := ξ) hst.1 hst.2.1).1
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (lt_of_lt_of_le hm hd), abs_of_nonneg (hy_nn t ht),
          show |a| / (2 * m) * y t = |a| * y t / (2 * m) by ring]
        exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (hy_nn t ht)) (by positivity)
          (by linarith)))

private lemma m6_snd_eq_x0 (w ξ : ℝ) {p : ℝ × ℝ} (hd : p ∈ model6PosDomain ξ) :
    (model6RHS w ξ p).2 = p.2 * (1 - p.2) *
      ((3 / 2) * (1 + w) + 3 * (ξ - 1 - w) * p.1 / (2 * (ξ * (1 - p.1) + p.1))) := by
  rw [model6RHS_apply]; field_simp [(mem_model6PosDomain_iff.mp hd).ne']; ring

private lemma m6_snd_eq_x1 (w ξ : ℝ) {p : ℝ × ℝ} (hd : p ∈ model6PosDomain ξ) :
    (model6RHS w ξ p).2 = p.2 * (1 - p.2) *
      ((3 / 2) * ξ + 3 * ξ * (1 + w - ξ) * (1 - p.1) / (2 * (ξ * (1 - p.1) + p.1))) := by
  rw [model6RHS_apply]; field_simp [(mem_model6PosDomain_iff.mp hd).ne']; ring

private lemma m6_tendsto_snd_zero {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ}
    (hp₀_sq : p₀ ∈ unitSquare) (hz1 : p₀.2 < 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol)
    {c a : ℝ} (hc : 0 < c) {y : ℝ → ℝ}
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hy : Tendsto y atTop (𝓝 0))
    (heq : ∀ t ≥ 0, (model6RHS w ξ (sol t)).2 = (sol t).2 * (1 - (sol t).2) *
      (-c + a * y t / (2 * (ξ * (1 - (sol t).1) + (sol t).1)))) :
    Tendsto (fun t ↦ (sol t).2) atTop (𝓝 0) :=
  tendsto_zero_of_logistic_affine_le hc
    (fun _ ht ↦ (mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀_sq hsol ht)).2.2.1)
    (fun _ ht ↦ model6_z_lt_one hξ hp₀_sq hz1 hsol ht)
    (continuous_snd.comp_continuousOn hsol.continuousOn) (fun _ ht ↦ m6_snd_deriv hsol ht)
    (fun t ht ↦ (heq t ht).le)
    (m6_err_tendsto_zero hξ (fun _ ht ↦ m6_sol_mem hξ hp₀_sq hsol ht) hy_nn hy)

private lemma m6_tendsto_snd_one {w ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ}
    (hp₀_sq : p₀ ∈ unitSquare) (hz0 : 0 < p₀.2) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol)
    {c a : ℝ} (hc : 0 < c) {y : ℝ → ℝ}
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hy : Tendsto y atTop (𝓝 0))
    (heq : ∀ t ≥ 0, (model6RHS w ξ (sol t)).2 = (sol t).2 * (1 - (sol t).2) *
      (c + a * y t / (2 * (ξ * (1 - (sol t).1) + (sol t).1)))) :
    Tendsto (fun t ↦ (sol t).2) atTop (𝓝 1) :=
  tendsto_one_of_logistic_affine_ge hc
    (fun _ ht ↦ model6_z_pos hξ hp₀_sq hz0 hsol ht)
    (fun _ ht ↦ (mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀_sq hsol ht)).2.2.2)
    (continuous_snd.comp_continuousOn hsol.continuousOn) (fun _ ht ↦ m6_snd_deriv hsol ht)
    (fun t ht ↦ (heq t ht).ge)
    (m6_err_tendsto_zero hξ (fun _ ht ↦ m6_sol_mem hξ hp₀_sq hsol ht) hy_nn hy)

theorem model6_globalAttractor_N₁ {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ) (hw : w < -1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 model6N₁) := by
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1, hp₀.1.2.le, hp₀.2.1, hp₀.2.2.le⟩
  have hx_lim := m6_tendsto_fst_zero hξ h1 hp₀_sq hp₀.1.2 hsol
  have hz_lim := m6_tendsto_snd_zero hξ hp₀_sq hp₀.2.2 hsol (c := -(3 / 2) * (1 + w))
    (a := 3 * (ξ - 1 - w)) (by linarith)
    (fun _ ht ↦ (mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀_sq hsol ht)).1) hx_lim
    fun t ht ↦ by
      simpa [neg_neg] using
        m6_snd_eq_x0 w ξ (unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀_sq hsol ht))
  rw [model6N₁_def]; exact hx_lim.prodMk_nhds hz_lim

theorem model6_N₁_isGloballyAsymptoticallyStableIn {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ)
    (hw : w < -1) :
    ODE.IsGloballyAsymptoticallyStableIn (model6RHS w ξ) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
      model6N₁ :=
  ⟨by simp [model6N₁_def], model6_N₁_isLyapunovStable hξ h1 hw.le,
    fun _ hsol hx0 ↦ model6_globalAttractor_N₁ hξ h1 hw hx0 hsol⟩

theorem model6_globalAttractor_N₃ {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ) (hw : -1 < w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 model6N₃) := by
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1, hp₀.1.2.le, hp₀.2.1.le, hp₀.2.2⟩
  have hx_lim := m6_tendsto_fst_zero hξ h1 hp₀_sq hp₀.1.2 hsol
  have hz_lim := m6_tendsto_snd_one hξ hp₀_sq hp₀.2.1 hsol (c := (3 / 2) * (1 + w))
    (a := 3 * (ξ - 1 - w)) (by linarith)
    (fun _ ht ↦ (mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀_sq hsol ht)).1) hx_lim
    fun t ht ↦
      m6_snd_eq_x0 w ξ (unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀_sq hsol ht))
  rw [model6N₃_def]; exact hx_lim.prodMk_nhds hz_lim

theorem model6_N₃_isGloballyAsymptoticallyStableIn {w ξ : ℝ} (hξ : 0 < ξ) (h1 : 1 + w < ξ)
    (hw : -1 < w) :
    ODE.IsGloballyAsymptoticallyStableIn (model6RHS w ξ) (Ico (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
      model6N₃ :=
  ⟨by simp [model6N₃_def], model6_N₃_isLyapunovStable hξ h1.le hw.le,
    fun _ hsol hx0 ↦ model6_globalAttractor_N₃ hξ h1 hw hx0 hsol⟩

theorem model6_globalAttractor_N₄ {w ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ < 1 + w)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 model6N₄) := by
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1.le, hp₀.1.2, hp₀.2.1.le, hp₀.2.2⟩
  have hx_lim := m6_tendsto_fst_one hξ h1 hp₀_sq hp₀.1.1 hsol
  have hz_lim := m6_tendsto_snd_one hξ hp₀_sq hp₀.2.1 hsol (c := (3 / 2) * ξ)
    (a := 3 * ξ * (1 + w - ξ)) (by linarith)
    (fun _ ht ↦ sub_nonneg.mpr (mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀_sq hsol ht)).2.1)
    (by simpa only [sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) _ _).sub hx_lim)
    fun t ht ↦
      m6_snd_eq_x1 w ξ (unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀_sq hsol ht))
  rw [model6N₄_def]; exact hx_lim.prodMk_nhds hz_lim

theorem model6_N₄_isGloballyAsymptoticallyStableIn {w ξ : ℝ} (hξ : 0 < ξ) (h1 : ξ < 1 + w) :
    ODE.IsGloballyAsymptoticallyStableIn (model6RHS w ξ) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
      model6N₄ :=
  ⟨by simp [model6N₄_def], model6_N₄_isLyapunovStable hξ h1.le,
    fun _ hsol hx0 ↦ model6_globalAttractor_N₄ hξ h1 hx0 hsol⟩

/-- Case `w = -1`, `ξ > 0`: `(z / (1 - z)) / √(1 - x)` is an exact conserved first integral
on `interiorUnitSquare` and trajectories converge to `(0, z_∞)` on `N₅`. -/
theorem model6_converge_N₅_of_w_eq_neg_one {ξ : ℝ} (hξ : 0 < ξ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interiorUnitSquare) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS (-1) ξ) univ p₀ sol) :
    let C₀ : ℝ := (p₀.2 / (1 - p₀.2)) / Real.sqrt (1 - p₀.1)
    let z_inf : ℝ := C₀ / (1 + C₀)
    (∀ t ≥ 0, ((sol t).2 / (1 - (sol t).2)) / Real.sqrt (1 - (sol t).1) = C₀) ∧
    z_inf ∈ Ioo 0 1 ∧ p₀.2 < z_inf ∧ Tendsto sol atTop (𝓝 (model6N₅ z_inf)) := by
  intro C₀ z_inf
  have hp₀_sq := interiorUnitSquare_subset_unitSquare hp₀
  have hmem : ∀ t ≥ 0, sol t ∈ interiorUnitSquare := fun t ht ↦
    interiorUnitSquare_positivelyInvariant_model6RHS hξ sol (by rwa [hsol.apply_zero])
      (by rwa [hsol.apply_zero]) t ht
  have hx_lim := m6_tendsto_fst_zero hξ (by linarith) hp₀_sq
    (mem_interiorUnitSquare_iff.mp hp₀).2.1 hsol
  let J : ℝ → ℝ := fun t ↦ ((sol t).2 / (1 - (sol t).2)) ^ 2 / (1 - (sol t).1)
  have hJ_cont : ContinuousOn J (Ici 0) :=
    (((continuous_snd.comp_continuousOn hsol.continuousOn).div
      (continuousOn_const.sub (continuous_snd.comp_continuousOn hsol.continuousOn))
      fun t ht ↦ by change 1 - (sol t).2 ≠ 0; linarith [(mem_interiorUnitSquare_iff.mp
        (hmem t ht)).2.2.2]).pow 2).div
      (continuousOn_const.sub (continuous_fst.comp_continuousOn hsol.continuousOn))
      fun t ht ↦ by change 1 - (sol t).1 ≠ 0; linarith [(mem_interiorUnitSquare_iff.mp
        (hmem t ht)).2.1]
  have hJ_deriv : ∀ t ≥ 0, HasDerivWithinAt J 0 (Ici t) t := fun t ht ↦ by
    obtain ⟨_, hx1, _, hz1⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht)
    have h1x_ne : 1 - (sol t).1 ≠ 0 := by linarith
    have h1z_ne : 1 - (sol t).2 ≠ 0 := by linarith
    have hd_pos := mem_model6PosDomain_iff.mp
      (unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀_sq hsol ht))
    have h2d : 2 * (ξ * (1 - (sol t).1) + (sol t).1) ≠ 0 := by linarith
    have hu_d : HasDerivWithinAt (fun s ↦ (sol s).2 / (1 - (sol s).2))
        ((3 * ξ * (sol t).1 / (2 * (ξ * (1 - (sol t).1) + (sol t).1))) *
          ((sol t).2 / (1 - (sol t).2))) (Ici t) t := by
      have hz_d := m6_snd_deriv hsol ht
      refine (hz_d.fun_div (hz_d.const_sub 1) h1z_ne).congr_deriv ?_
      rw [model6RHS_apply]; field_simp [h1z_ne, hd_pos.ne', h2d]; ring
    have husq_d : HasDerivWithinAt (fun s ↦ ((sol s).2 / (1 - (sol s).2)) ^ 2)
        ((3 * ξ * (sol t).1 / (ξ * (1 - (sol t).1) + (sol t).1)) *
          ((sol t).2 / (1 - (sol t).2)) ^ 2) (Ici t) t := by
      simpa only [sq] using
        (hu_d.fun_mul hu_d).congr_deriv (by field_simp [h2d, hd_pos.ne']; ring)
    have h1x_d : HasDerivWithinAt (fun s ↦ 1 - (sol s).1)
        ((3 * ξ * (sol t).1 / (ξ * (1 - (sol t).1) + (sol t).1)) * (1 - (sol t).1))
        (Ici t) t :=
      ((m6_fst_deriv hsol ht).const_sub 1).congr_deriv
        (by rw [model6RHS_apply]; field_simp [hd_pos.ne']; ring)
    refine (husq_d.fun_div h1x_d h1x_ne).congr_deriv ?_
    field_simp [h1x_ne, h1z_ne, hd_pos.ne']; ring
  have hJ_const : ∀ t ≥ 0, J t = J 0 := fun t ht ↦ by
    have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V' := fun _ ↦ 0) hJ_cont hJ_deriv
      (lam := 0) (fun _ _ ↦ by simp) ht
    have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -J s) (V' := fun _ ↦ 0)
      hJ_cont.neg (fun s hs ↦ (hJ_deriv s hs).neg.congr_deriv (by simp)) (lam := 0)
      (fun _ _ ↦ by simp) ht
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1 h2; linarith
  obtain ⟨hx00, hx10, hz00, hz10⟩ := mem_interiorUnitSquare_iff.mp hp₀
  have hC₀_pos : 0 < C₀ :=
    div_pos (div_pos hz00 (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hI_const : ∀ t ≥ 0, ((sol t).2 / (1 - (sol t).2)) / Real.sqrt (1 - (sol t).1) = C₀ := by
    intro t ht; obtain ⟨_, hx1t, hz0t, _⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht)
    have hsq : (((sol t).2 / (1 - (sol t).2)) / Real.sqrt (1 - (sol t).1)) ^ 2 = C₀ ^ 2 := by
      have hL : (((sol t).2 / (1 - (sol t).2)) / Real.sqrt (1 - (sol t).1)) ^ 2 = J t := by
        dsimp [J]; rw [div_pow, Real.sq_sqrt (by linarith)]
      have hR : C₀ ^ 2 = J 0 := by
        dsimp [C₀, J]; rw [div_pow, Real.sq_sqrt (by linarith), hsol.apply_zero]
      rw [hL, hR, hJ_const t ht]
    exact (sq_eq_sq₀ (div_nonneg (div_nonneg hz0t.le (by linarith)) (Real.sqrt_nonneg _))
      hC₀_pos.le).mp hsq
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (1 - (sol t).1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (by simpa only [sub_zero] using
        (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) _ _).sub hx_lim)
  have hz_lim : Tendsto (fun t ↦ (sol t).2) atTop (𝓝 z_inf) := by
    have hnum : Tendsto (fun t ↦ C₀ * Real.sqrt (1 - (sol t).1)) atTop (𝓝 C₀) := by
      simpa only [mul_one] using tendsto_const_nhds.mul hsqrt_lim
    refine (hnum.div (tendsto_const_nhds.add hnum) (by linarith)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨_, hx1t, _, hz1t⟩ := mem_interiorUnitSquare_iff.mp (hmem t ht)
    have hrt := Real.sqrt_pos.mpr (by linarith : 0 < 1 - (sol t).1)
    have hcross : (sol t).2 = C₀ * Real.sqrt (1 - (sol t).1) * (1 - (sol t).2) :=
      (div_eq_iff (by linarith : 1 - (sol t).2 ≠ 0)).mp ((div_eq_iff hrt.ne').mp (hI_const t ht))
    dsimp only [Pi.div_apply]; symm; rw [eq_div_iff (by positivity)]; linarith
  have hz0_lt : p₀.2 < z_inf := by
    have hrt : Real.sqrt (1 - p₀.1) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    have hrat : p₀.2 / (1 - p₀.2) < C₀ := by
      dsimp [C₀]; rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      exact mul_lt_of_lt_one_right (div_pos hz00 (by linarith)) hrt
    dsimp [z_inf]; rw [lt_div_iff₀ (by linarith)]
    linarith [(div_lt_iff₀ (by linarith : 0 < 1 - p₀.2)).mp hrat]
  refine ⟨hI_const, ⟨div_pos hC₀_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
    hz0_lt, ?_⟩
  rw [model6N₅_apply]; exact hx_lim.prodMk_nhds hz_lim

theorem model6_globalAttractor_N₇ {w ξ : ℝ} (hξ : 0 < ξ) (h67 : ξ = 1 + w) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model6RHS w ξ) univ p₀ sol) :
    (∀ t ≥ 0, (sol t).1 = p₀.1) ∧ Tendsto sol atTop (𝓝 (model6N₇ p₀.1)) := by
  have hp₀_sq : p₀ ∈ unitSquare := mem_unitSquare_iff.mpr ⟨hp₀.1.1, hp₀.1.2, hp₀.2.1.le, hp₀.2.2⟩
  have hx_const : ∀ t ≥ 0, (sol t).1 = p₀.1 := fun t ht ↦ by
    have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ (sol s).1)
      (V' := fun _ ↦ 0) (continuous_fst.comp_continuousOn hsol.continuousOn) (fun s hs ↦ by
        have hd := m6_fst_deriv hsol hs; rw [model6RHS_apply, h67] at hd; simpa using hd)
      (lam := 0) (fun _ _ ↦ by simp) ht
    have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -(sol s).1)
      (V' := fun _ ↦ 0) (continuous_fst.comp_continuousOn hsol.continuousOn).neg (fun s hs ↦ by
        refine ((m6_fst_deriv hsol hs).neg).congr_deriv ?_
        rw [model6RHS_apply, h67]; simp)
      (lam := 0) (fun _ _ ↦ by simp) ht
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1 h2
    have h0 : (sol 0).1 = p₀.1 := congrArg Prod.fst hsol.apply_zero
    linarith
  have hz_lim : Tendsto (fun t ↦ (sol t).2) atTop (𝓝 1) :=
    tendsto_one_of_logistic_ge (c := (3 / 2) * ξ) (by positivity)
      (by rw [hsol.apply_zero]; exact hp₀.2.1)
      (fun t ht ↦
        let h := mem_unitSquare_iff.mp (m6_sol_mem hξ hp₀_sq hsol ht); ⟨h.2.2.1, h.2.2.2⟩)
      (continuous_snd.comp_continuousOn hsol.continuousOn) (fun t ht ↦ m6_snd_deriv hsol ht)
      fun t ht ↦ by
        have hd := mem_model6PosDomain_iff.mp
          (unitSquare_subset_model6PosDomain hξ (m6_sol_mem hξ hp₀_sq hsol ht))
        have h1w : 1 + w * (1 - (sol t).1) = ξ * (1 - (sol t).1) + (sol t).1 := by rw [h67]; ring
        refine le_of_eq ?_
        rw [model6RHS_apply, h1w]; dsimp only; field_simp [hd.ne']
  have hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 p₀.1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_const t ht).symm)
  refine ⟨hx_const, ?_⟩
  rw [model6N₇_apply]; exact hx_lim.prodMk_nhds hz_lim

end Papers.arxiv_2502_03256
