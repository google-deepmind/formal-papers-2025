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

public import Papers.arxiv_2502_03256.Model5InvSqH

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Model 5: Global Attractors and `w = -1` Separatrix Classification

Global phase-space convergence, boundary/nullcline monotonicity, and exact `w = -1` invariant
separatrix theorems for Model 5 (`Γ = Γ₀ H⁻²`, `μ = Γ₀ / H₀³`) in Section 3.5
of Halder, de Haro, Pan, Saha, and Chakraborty (*Matter Creation Cosmologies and Accelerated
Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `model5_x_eq_zero`, `model5_x_eq_one`, `model5_z_eq_zero`, `model5_z_eq_one`, `model5_x_pos`,
  `model5_x_lt_one`, `model5_z_pos`, `model5_z_lt_one`, `model5_edge_signs`,
  `model5_w_zero_signs`: invariant boundaries, persistence, and `w = 0` nullcline signs.
* `model5_tendsto_E₄_of_w_gt_neg_one`, `model5_E₄_isGloballyAsymptoticallyStableIn`:
  global convergence to `E₄ = (1, model5Z₄ μ)` on `(0, 1] × (0, 1)` for `w > -1, μ > 0`.
* `model5_tendsto_E₀_of_w_lt_neg_one`, `model5_E₀_isGloballyAsymptoticallyStableIn`:
  global convergence to `E₀ = (0, 0)` on `[0, 1) × [0, 1)` for `w < -1, μ > 0`.
* `model5Separatrix` (`model5Separatrix_def`, `model5Separatrix_apply`),
  `model5Separatrix_eq_iff`, `model5Separatrix_const`, `model5Separatrix_curve_endpoints`,
  `model5_const_E₆_of_z_eq_z4`, `model5_tendsto_E₆_of_above_separatrix`,
  `model5_tendsto_E₆_of_z_gt_z4`, `model5_tendsto_E₅_of_below_separatrix`,
  `model5_tendsto_on_separatrix`: conserved `Φ(x, z) = z / ((1 - z) * √(1 - x))` at `w = -1`
  and convergence classification relative to `Φ = (3 / μ) ^ (1 / 3)`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 3.5
  (`\label{model-5}`, Eq. (`\ref{RG-DS-5}`)) and Table 5.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Metric Set Topology

/-! ### 1. Coordinate Helpers, Invariant Boundaries, and Nullcline Signs -/

private lemma tendsto_add_shift_iff_m5 {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (T₀ : ℝ) {L : α} :
    Tendsto (fun t ↦ f (t + T₀)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
  have heq : f = fun t ↦ f ((t - T₀) + T₀) := by funext t; simp [sub_add_cancel]
  rw [heq]; exact h.comp (tendsto_id.atTop_add tendsto_const_nhds)

private lemma tendsto_of_sq_sub_shift_m5 {f : ℝ → ℝ} (T₀ c : ℝ)
    (hV : Tendsto (fun s ↦ (f (s + T₀) - c) ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 c) := by
  refine (tendsto_add_shift_iff_m5 T₀).mp ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun s ↦ Real.sqrt ((f (s + T₀) - c) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hV
  simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt

private lemma model5_mem_unitSquare {w μ : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ)
    {t : ℝ} (ht : 0 ≤ t) : γ t ∈ unitSquare := by
  have hγ' : ODE.IsGlobalForwardODESol (model5Reg w μ) univ (γ 0) γ := by
    simpa only [hγ.apply_zero] using hγ
  exact unitSquare_positivelyInvariant_model5Reg w μ γ hγ'
    (by simpa only [hγ.apply_zero] using hp₀) t ht

private lemma model5_x_cont {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) :
    ContinuousOn (fun t ↦ (γ t).1) (Ici 0) := continuous_fst.comp_continuousOn hγ.continuousOn

private lemma model5_z_cont {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) :
    ContinuousOn (fun t ↦ (γ t).2) (Ici 0) := continuous_snd.comp_continuousOn hγ.continuousOn

private lemma model5_x_deriv {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ (γ u).1) ((model5Reg w μ (γ t)).1) (Ici t) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ.hasDerivWithinAt_Ici ht)

private lemma model5_z_deriv {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ (γ u).2) ((model5Reg w μ (γ t)).2) (Ici t) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ.hasDerivWithinAt_Ici ht)

private noncomputable def q_m5 (μ z : ℝ) : ℝ :=
  3 * (1 + (μ / 3) ^ (1 / 3 : ℝ)) *
    (((μ / 3) ^ (1 / 3 : ℝ) * z) ^ 2 + (μ / 3) ^ (1 / 3 : ℝ) * z * (1 - z) + (1 - z) ^ 2)

private lemma q_m5_pos {μ : ℝ} (hμ : 0 < μ) (z : ℝ) : 0 < q_m5 μ z := by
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
  dsimp [q_m5]; positivity

private lemma q_m5_ge_min {μ : ℝ} (hμ : 0 < μ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    3 * (1 + (μ / 3) ^ (1 / 3 : ℝ)) * (min ((μ / 3) ^ (1 / 3 : ℝ)) 1) ^ 2 / 2 ≤ q_m5 μ z := by
  set s : ℝ := (μ / 3) ^ (1 / 3 : ℝ); have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  let m : ℝ := min s 1; have hm : 0 < m := lt_min hs zero_lt_one
  have hlin : m ≤ s * z + (1 - z) := by
    calc m = m * z + m * (1 - z) := by ring
      _ ≤ s * z + 1 * (1 - z) := add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hz0)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hz1))
      _ = s * z + (1 - z) := by ring
  have hsq := pow_le_pow_left₀ hm.le hlin 2
  have hid : 2 * ((s * z) ^ 2 + s * z * (1 - z) + (1 - z) ^ 2) =
      (s * z) ^ 2 + (1 - z) ^ 2 + (s * z + (1 - z)) ^ 2 := by ring
  have hq : m ^ 2 / 2 ≤ (s * z) ^ 2 + s * z * (1 - z) + (1 - z) ^ 2 := by
    nlinarith [sq_nonneg (s * z), sq_nonneg (1 - z)]
  have h3s : 0 ≤ 3 * (1 + s) := by positivity
  calc 3 * (1 + s) * m ^ 2 / 2 = 3 * (1 + s) * (m ^ 2 / 2) := by ring
    _ ≤ 3 * (1 + s) * ((s * z) ^ 2 + s * z * (1 - z) + (1 - z) ^ 2) :=
        mul_le_mul_of_nonneg_left hq h3s
    _ = q_m5 μ z := by dsimp [q_m5, s]

private lemma q_m5_mul_sub {μ : ℝ} (hμ : 0 ≤ μ) (z : ℝ) :
    q_m5 μ z * (z - model5Z₄ μ) = μ * z ^ 3 - 3 * (1 - z) ^ 3 := by
  dsimp [q_m5]; exact (model5Z₄_poly_factor hμ z).symm

private lemma q_m5_mul_sub_rev {μ : ℝ} (hμ : 0 ≤ μ) (z : ℝ) :
    3 * (1 - z) ^ 3 - μ * z ^ 3 = q_m5 μ z * (model5Z₄ μ - z) := by
  have h := q_m5_mul_sub hμ z
  calc 3 * (1 - z) ^ 3 - μ * z ^ 3 = -(μ * z ^ 3 - 3 * (1 - z) ^ 3) := by ring
    _ = -(q_m5 μ z * (z - model5Z₄ μ)) := by rw [h]
    _ = q_m5 μ z * (model5Z₄ μ - z) := by ring

private lemma model5_L_comb (w μ x z : ℝ) :
    (1 + w * (1 - x)) * (1 - z) ^ 3 - μ * x * z ^ 3 / 3 =
      (1 - x) * ((1 + w) * (1 - z) ^ 3) + x * ((3 * (1 - z) ^ 3 - μ * z ^ 3) / 3) := by ring

private lemma cbrt_cube_m5_a {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

private lemma model5Z₄_eq_div_r {μ : ℝ} (hμ : 0 < μ) :
    model5Z₄ μ = (3 / μ) ^ (1 / 3 : ℝ) / (1 + (3 / μ) ^ (1 / 3 : ℝ)) := by
  set r : ℝ := (3 / μ) ^ (1 / 3 : ℝ); have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hm : (μ / 3) ^ (1 / 3 : ℝ) * r = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : μ / 3 * (3 / μ) = 1 := by field_simp [hμ.ne']
    rw [h1, Real.one_rpow]
  rw [model5Z₄_apply]
  have h1s : 1 + (μ / 3) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
  have h1r : 1 + r ≠ 0 := by positivity
  rw [div_eq_div_iff h1s h1r, one_mul]
  calc 1 + r = (μ / 3) ^ (1 / 3 : ℝ) * r + r := by rw [hm]
    _ = r * (1 + (μ / 3) ^ (1 / 3 : ℝ)) := by ring

theorem model5_x_pos {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hx0 : 0 < p₀.1) :
    ∀ t ≥ 0, 0 < (γ t).1 := fun t ht ↦
  pos_on_Icc_of_hasDerivWithinAt_mul ht ((model5_x_cont hγ).mono Icc_subset_Ici_self)
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (1 - p.1) * (3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3)).continuousOn.comp
      (hγ.continuousOn.mono Icc_subset_Ici_self) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ (model5_x_deriv hγ hs.1).congr_deriv (by
      simp only [model5Reg_apply, Function.comp_apply]; ring))
    (by simpa [hγ.apply_zero] using hx0) t ⟨ht, le_rfl⟩

theorem model5_x_lt_one {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hx1 : p₀.1 < 1) :
    ∀ t ≥ 0, (γ t).1 < 1 := fun t ht ↦ by
  have h := pos_on_Icc_of_hasDerivWithinAt_mul ht
    ((continuousOn_const.sub (model5_x_cont hγ)).mono Icc_subset_Ici_self)
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -p.1 * (3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3)).continuousOn.comp
      (hγ.continuousOn.mono Icc_subset_Ici_self) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ ((model5_x_deriv hγ hs.1).const_sub 1).congr_deriv (by
      simp only [model5Reg_apply, Function.comp_apply, Pi.sub_apply]; ring))
    (by simpa [hγ.apply_zero] using sub_pos.mpr hx1) t ⟨ht, le_rfl⟩
  change 0 < 1 - (γ t).1 at h; linarith

theorem model5_x_eq_zero {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hx0 : p₀.1 = 0) :
    ∀ t ≥ 0, (γ t).1 = 0 := fun t ht ↦
  local_x_eq_zero_of_factored (hγ.restrict_Icc ht) (by simpa [hγ.apply_zero] using hx0)
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3).continuousOn
    (fun p _ ↦ by simp only [model5Reg_apply]) t ⟨ht, le_rfl⟩

theorem model5_x_eq_one {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hx1 : p₀.1 = 1) :
    ∀ t ≥ 0, (γ t).1 = 1 := fun t ht ↦
  local_x_eq_one_of_factored (hγ.restrict_Icc ht) (by simpa [hγ.apply_zero] using hx1)
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 3 * w * (1 - p.2) ^ 3 + μ * p.2 ^ 3).continuousOn
    (fun p _ ↦ by simp only [model5Reg_apply]) t ⟨ht, le_rfl⟩

theorem model5_z_pos {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hz0 : 0 < p₀.2) :
    ∀ t ≥ 0, 0 < (γ t).2 := fun t ht ↦
  pos_on_Icc_of_hasDerivWithinAt_mul ht ((model5_z_cont hγ).mono Icc_subset_Ici_self)
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (3 / 2) * (1 - p.2) *
      ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3)).continuousOn.comp
      (hγ.continuousOn.mono Icc_subset_Ici_self) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ (model5_z_deriv hγ hs.1).congr_deriv (by
      simp only [model5Reg_apply, Function.comp_apply]; ring))
    (by simpa [hγ.apply_zero] using hz0) t ⟨ht, le_rfl⟩

theorem model5_z_lt_one {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hz1 : p₀.2 < 1) :
    ∀ t ≥ 0, (γ t).2 < 1 := fun t ht ↦ by
  have h := pos_on_Icc_of_hasDerivWithinAt_mul ht
    ((continuousOn_const.sub (model5_z_cont hγ)).mono Icc_subset_Ici_self)
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ -(3 / 2) * p.2 *
      ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3)).continuousOn.comp
      (hγ.continuousOn.mono Icc_subset_Ici_self) fun _ _ ↦ mem_univ _)
    (fun s hs ↦ ((model5_z_deriv hγ hs.1).const_sub 1).congr_deriv (by
      simp only [model5Reg_apply, Function.comp_apply, Pi.sub_apply]; ring))
    (by simpa [hγ.apply_zero] using sub_pos.mpr hz1) t ⟨ht, le_rfl⟩
  change 0 < 1 - (γ t).2 at h; linarith

theorem model5_z_eq_zero {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hz0 : p₀.2 = 0) :
    ∀ t ≥ 0, (γ t).2 = 0 := fun t ht ↦
  local_z_eq_zero_of_factored (hγ.restrict_Icc ht) (by simpa [hγ.apply_zero] using hz0)
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3)).continuousOn
    (fun p _ ↦ by simp [model5Reg_apply]; ring) t ⟨ht, le_rfl⟩

theorem model5_z_eq_one {w μ : ℝ} {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) (hz1 : p₀.2 = 1) :
    ∀ t ≥ 0, (γ t).2 = 1 := fun t ht ↦
  local_z_eq_one_of_factored (hγ.restrict_Icc ht) (by simpa [hγ.apply_zero] using hz1)
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 3 - μ * p.1 * p.2 ^ 3 / 3)).continuousOn
    (fun p _ ↦ by simp [model5Reg_apply]; ring) t ⟨ht, le_rfl⟩

theorem model5_edge_signs (w μ x z : ℝ) :
    ((model5Reg w μ (x, 0)).1 = 3 * w * x * (1 - x) ∧ (model5Reg w μ (x, 0)).2 = 0) ∧
    ((model5Reg w μ (x, 1)).1 = μ * x * (1 - x) ∧ (model5Reg w μ (x, 1)).2 = 0) ∧
    ((model5Reg w μ (0, z)).1 = 0 ∧
      (model5Reg w μ (0, z)).2 = (3 / 2) * z * (1 - z) ^ 4 * (1 + w)) ∧
    ((model5Reg w μ (1, z)).1 = 0 ∧
      (model5Reg w μ (1, z)).2 = (1 / 2) * z * (1 - z) * (3 * (1 - z) ^ 3 - μ * z ^ 3)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [model5Reg_apply] <;> ring

theorem model5_w_zero_signs {μ x z : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < (model5Reg 0 μ (x, z)).1 ∧
    (z < model5Z₄ (μ * x) → 0 < (model5Reg 0 μ (x, z)).2) ∧
    (model5Z₄ (μ * x) < z → (model5Reg 0 μ (x, z)).2 < 0) := by
  have hx0 := hx.1; have h1x := sub_pos.mpr hx.2
  have hz0 := hz.1; have h1z := sub_pos.mpr hz.2; have hμx := mul_pos hμ hx0
  have hfac : (model5Reg 0 μ (x, z)).2 =
      -(1 / 2) * z * (1 - z) * (q_m5 (μ * x) z * (z - model5Z₄ (μ * x))) := by
    rw [q_m5_mul_sub hμx.le z, model5Reg_apply]; ring
  have hq := q_m5_pos hμx z
  refine ⟨?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [model5Reg_apply]; dsimp only
    rw [mul_zero, zero_mul, zero_add]
    exact mul_pos (mul_pos hx0 h1x) (mul_pos hμ (pow_pos hz0 3))
  · rw [hfac]; have := mul_neg_of_pos_of_neg hq (sub_neg.mpr hlt); nlinarith [mul_pos hz0 h1z]
  · rw [hfac]; have := mul_pos hq (sub_pos.mpr hgt); nlinarith [mul_pos hz0 h1z]

/-! ### 2. Global Attractor `E₄` for `w > -1` -/

theorem model5_tendsto_E₄_of_w_gt_neg_one {w μ : ℝ} (hw : -1 < w) (hμ : 0 < μ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) :
    Tendsto γ atTop (𝓝 (model5E₄ μ)) := by
  let z₄ : ℝ := model5Z₄ μ
  have hw1 : 0 < 1 + w := by linarith
  have hz4_pos := model5Z₄_pos hμ.le; have hz4_lt := model5Z₄_lt_one hμ
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1.le, hp₀.1.2, hp₀.2.1.le, hp₀.2.2.le⟩
  have hx_pos := model5_x_pos hγ hp₀.1.1
  have hx_le : ∀ t ≥ 0, (γ t).1 ≤ 1 := fun t ht ↦
    (mem_unitSquare_iff.mp (model5_mem_unitSquare hp₀_sq hγ ht)).2.1
  have hz_pos := model5_z_pos hγ hp₀.2.1; have hz_lt := model5_z_lt_one hγ hp₀.2.2
  set s : ℝ := (μ / 3) ^ (1 / 3 : ℝ); have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  let qmin : ℝ := 3 * (1 + s) * (min s 1) ^ 2 / 2; have hqmin_pos : 0 < qmin := by positivity
  let f₁ : ℝ → ℝ := fun z ↦ 3 * w * (1 - z) ^ 3 + μ * z ^ 3
  let ψstar : ℝ := 3 * (1 + w) * (1 - z₄) ^ 3
  have hψstar : 0 < ψstar := mul_pos (by linarith) (pow_pos (sub_pos.mpr hz4_lt) 3)
  have hf₁_z4 : f₁ z₄ = ψstar := by
    have := model5Z₄_cube_rel hμ.le; dsimp [f₁, ψstar, z₄]; linarith
  obtain ⟨r₁, hr₁, hmem⟩ := Metric.mem_nhds_iff.mp ((by fun_prop : Continuous f₁).continuousAt
    (x := z₄) (Ioi_mem_nhds (hf₁_z4 ▸ half_lt_self hψstar)))
  let zmid : ℝ := max (z₄ / 2) (z₄ - r₁ / 2)
  have hzmid_pos : 0 < zmid := lt_of_lt_of_le (half_pos hz4_pos) (le_max_left _ _)
  have hzmid_lt : zmid < z₄ := max_lt (half_lt_self hz4_pos) (by linarith)
  have hzmid_lt1 : zmid < 1 := hzmid_lt.trans hz4_lt
  let cx : ℝ := min (ψstar / 2)
    (min (3 * (1 + w) * ((1 - z₄) / 2) ^ 3) (qmin * ((1 - z₄) / 2)))
  have h1z4 : 0 < 1 - z₄ := sub_pos.mpr hz4_lt
  have hcx_pos : 0 < cx :=
    lt_min (half_pos hψstar) (lt_min (by positivity) (by positivity))
  have hf₁_ge : ∀ z ∈ Icc zmid 1, cx ≤ f₁ z := fun z hz ↦ by
    have hfac : f₁ z = 3 * (1 + w) * (1 - z) ^ 3 + q_m5 μ z * (z - z₄) := by
      dsimp [f₁, z₄]; rw [q_m5_mul_sub hμ.le z]; ring
    rcases le_or_gt z z₄ with hle4 | hgt4
    · have hz_ball : z ∈ ball z₄ r₁ := by
        rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle4), neg_sub]
        linarith [hz.1, le_max_right (z₄ / 2) (z₄ - r₁ / 2)]
      exact (min_le_left _ _).trans (hf₁_z4 ▸ (hmem hz_ball).le)
    · have hq_z := q_m5_ge_min hμ (hzmid_pos.le.trans hz.1) hz.2
      rcases le_or_gt z ((1 + z₄) / 2) with hle_m | hgt_m
      · have h2 : 3 * (1 + w) * ((1 - z₄) / 2) ^ 3 ≤ 3 * (1 + w) * (1 - z) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by linarith)
        have h3 : 0 ≤ q_m5 μ z * (z - z₄) := mul_nonneg (q_m5_pos hμ z).le (by linarith)
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by rw [hfac]; linarith)
      · have h2 : qmin * ((1 - z₄) / 2) ≤ q_m5 μ z * (z - z₄) :=
          mul_le_mul hq_z (by linarith) (by linarith) (q_m5_pos hμ z).le
        have h3 : 0 ≤ 3 * (1 + w) * (1 - z) ^ 3 :=
          mul_nonneg (by linarith) (pow_nonneg (sub_nonneg.mpr hz.2) 3)
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by rw [hfac]; linarith)
  let cz : ℝ := (3 / 2) * min ((1 + w) * (1 - zmid) ^ 3) (qmin * (z₄ - zmid) / 3)
  have hcz_pos : 0 < cz :=
    mul_pos (by norm_num) (lt_min (mul_pos (by linarith) (pow_pos (sub_pos.mpr hzmid_lt1) 3))
      (div_pos (mul_pos hqmin_pos (sub_pos.mpr hzmid_lt)) (by norm_num)))
  have hz_drift_low : ∀ t ≥ 0, (γ t).2 ≤ zmid →
      cz * (γ t).2 * (1 - (γ t).2) ≤ (model5Reg w μ (γ t)).2 := fun t ht _ ↦ by
    have hx0 := (hx_pos t ht).le; have h1x : 0 ≤ 1 - (γ t).1 := by linarith [hx_le t ht]
    have h1 : min ((1 + w) * (1 - zmid) ^ 3) (qmin * (z₄ - zmid) / 3) ≤
        (1 + w) * (1 - (γ t).2) ^ 3 := (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by linarith))
    have hq_z := q_m5_ge_min hμ (hz_pos t ht).le (hz_lt t ht).le
    have h2 : min ((1 + w) * (1 - zmid) ^ 3) (qmin * (z₄ - zmid) / 3) ≤
        (3 * (1 - (γ t).2) ^ 3 - μ * (γ t).2 ^ 3) / 3 := by
      have hfac : 3 * (1 - (γ t).2) ^ 3 - μ * (γ t).2 ^ 3 = q_m5 μ (γ t).2 * (z₄ - (γ t).2) :=
        q_m5_mul_sub_rev hμ.le (γ t).2
      rw [hfac]; exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (mul_le_mul hq_z (by linarith) (sub_nonneg.mpr hzmid_lt.le) (q_m5_pos hμ (γ t).2).le)
        (by norm_num))
    have hL : min ((1 + w) * (1 - zmid) ^ 3) (qmin * (z₄ - zmid) / 3) ≤
        (1 + w * (1 - (γ t).1)) * (1 - (γ t).2) ^ 3 - μ * (γ t).1 * (γ t).2 ^ 3 / 3 := by
      rw [model5_L_comb]; nlinarith
    have hz_prod := mul_nonneg (hz_pos t ht).le (sub_nonneg.mpr (hz_lt t ht).le)
    rw [model5Reg_apply]; dsimp [cz]; nlinarith
  have hreach : ∃ t₁ ≥ 0, zmid ≤ (γ t₁).2 := by
    by_contra hnone; push Not at hnone
    have hlim1 : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 1) :=
      tendsto_one_of_logistic_ge hcz_pos (by simpa only [hγ.apply_zero] using hp₀.2.1)
        (fun t ht ↦ ⟨(hz_pos t ht).le, (hz_lt t ht).le⟩) (model5_z_cont hγ)
        (fun t ht ↦ model5_z_deriv hγ ht) (fun t ht ↦ hz_drift_low t ht (hnone t ht).le)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim1 (1 - zmid) (by linarith)
    have hdist := hN (max N 0) (le_max_left _ _); rw [Real.dist_eq, abs_lt] at hdist
    linarith [hnone (max N 0) (le_max_right _ _)]
  obtain ⟨t₁, ht₁, hzt₁⟩ := hreach
  have hstay_lo : ∀ t ≥ t₁, zmid ≤ (γ t).2 := by
    let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁); have hγ₁ := hγ.shift ht₁
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ -(γ₁ s).2) (y' := fun s ↦ -(model5Reg w μ (γ₁ s)).2) (B := -zmid)
      (model5_z_cont hγ₁).neg (fun s hs ↦ (model5_z_deriv hγ₁ hs).neg) (by simp [γ₁, hzt₁])
      fun s hs hgt ↦ by
        have hpos_rhs := hz_drift_low (s + t₁) (add_nonneg hs ht₁)
          (by dsimp [γ₁] at hgt; linarith)
        have hz_prod : 0 ≤ (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) :=
          mul_nonneg (hz_pos _ (add_nonneg hs ht₁)).le (by linarith [hz_lt _ (add_nonneg hs ht₁)])
        have hnn : 0 ≤ cz * (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) := by
          rw [mul_assoc]; exact mul_nonneg hcz_pos.le hz_prod
        dsimp [γ₁]; linarith
    intro t ht
    simpa only [γ₁, sub_add_cancel, neg_le_neg_iff] using hbar (t - t₁) (sub_nonneg.mpr ht)
  let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁); have hγ₁ := hγ.shift ht₁
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) := by
    refine (tendsto_add_shift_iff_m5 t₁).mp <| tendsto_one_of_logistic_ge hcx_pos
      (by simpa only [γ₁, zero_add] using hx_pos t₁ ht₁)
      (fun s hs ↦ ⟨(hx_pos _ (add_nonneg hs ht₁)).le, hx_le _ (add_nonneg hs ht₁)⟩)
      (model5_x_cont hγ₁) (fun s hs ↦ model5_x_deriv hγ₁ hs) fun s hs ↦ ?_
    have hge := hf₁_ge _ ⟨hstay_lo (s + t₁) (by linarith [show 0 ≤ s from hs]),
      (hz_lt _ (add_nonneg hs ht₁)).le⟩
    have hx_prod : 0 ≤ (γ₁ s).1 * (1 - (γ₁ s).1) :=
      mul_nonneg (hx_pos _ (add_nonneg hs ht₁)).le (by linarith [hx_le _ (add_nonneg hs ht₁)])
    rw [model5Reg_apply]; calc cx * (γ₁ s).1 * (1 - (γ₁ s).1)
        = (γ₁ s).1 * (1 - (γ₁ s).1) * cx := by ring
      _ ≤ (γ₁ s).1 * (1 - (γ₁ s).1) * f₁ (γ₁ s).2 := mul_le_mul_of_nonneg_left hge hx_prod
  let hi : ℝ := (1 + z₄) / 2; have hhi_gt : z₄ < hi := by dsimp [hi]; linarith
  have hhi_lt : hi < 1 := by dsimp [hi]; linarith
  let cmin : ℝ := qmin / 4; have hcmin : 0 < cmin := by positivity
  let η : ℝ := cmin * (hi - z₄) / 2; have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_lim (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hx_lim (η / (3 * (1 + w))) (by positivity)
  let T₀ : ℝ := max t₁ (max N₁ N₂); have hT₀ : 0 ≤ T₀ := ht₁.trans (le_max_left _ _)
  have herr_bd : ∀ t ≥ 0,
      0 ≤ (3 / 2) * (1 - (γ t).1) * (1 + w) * (1 - (γ t).2) ^ 3 ∧
      (3 / 2) * (1 - (γ t).1) * (1 + w) * (1 - (γ t).2) ^ 3 ≤
        (3 / 2) * (1 + w) * (1 - (γ t).1) := fun t ht ↦ by
    have h1x := sub_nonneg.mpr (hx_le t ht); have h1z := sub_nonneg.mpr (hz_lt t ht).le
    have h1z3 : (1 - (γ t).2) ^ 3 ≤ 1 :=
      (pow_le_pow_left₀ h1z (by linarith [hz_pos t ht]) 3).trans_eq (one_pow 3)
    refine ⟨by positivity, ?_⟩
    calc (3 / 2) * (1 - (γ t).1) * (1 + w) * (1 - (γ t).2) ^ 3
        ≤ (3 / 2) * (1 - (γ t).1) * (1 + w) * 1 :=
          mul_le_mul_of_nonneg_left h1z3 (by positivity)
      _ = (3 / 2) * (1 + w) * (1 - (γ t).1) := by ring
  have hz_deriv_eq : ∀ t ≥ 0, (model5Reg w μ (γ t)).2 = (γ t).2 * (1 - (γ t).2) *
      ((1 / 2) * (γ t).1 * q_m5 μ (γ t).2 * (z₄ - (γ t).2) +
        (3 / 2) * (1 - (γ t).1) * (1 + w) * (1 - (γ t).2) ^ 3) := fun t _ ↦ by
    have hfac : 3 * (1 - (γ t).2) ^ 3 - μ * (γ t).2 ^ 3 = q_m5 μ (γ t).2 * (z₄ - (γ t).2) :=
      q_m5_mul_sub_rev hμ.le (γ t).2
    rw [model5Reg_apply, model5_L_comb, hfac]; ring
  have hdrift_hi : ∀ t ≥ T₀, hi ≤ (γ t).2 →
      (model5Reg w μ (γ t)).2 ≤ -η * (γ t).2 * (1 - (γ t).2) := fun t ht hzt ↦ by
    have h0 := hT₀.trans ht
    have hx_half : 1 / 2 ≤ (γ t).1 := by
      have := hN₁ t ((le_max_left N₁ N₂).trans ((le_max_right t₁ (max N₁ N₂)).trans ht))
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hc : cmin ≤ (1 / 2) * (γ t).1 * q_m5 μ (γ t).2 := by
      have hqm : qmin ≤ q_m5 μ (γ t).2 := q_m5_ge_min hμ (hz_pos t h0).le (hz_lt t h0).le
      calc cmin = (1 / 2) * (1 / 2) * qmin := by dsimp [cmin]; ring
        _ ≤ (1 / 2) * (γ t).1 * q_m5 μ (γ t).2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx_half (by norm_num)) hqm hqmin_pos.le
            (by have := (hx_pos t h0).le; positivity)
    have h1x : 1 - (γ t).1 ≤ η / (3 * (1 + w)) := by
      have := hN₂ t ((le_max_right N₁ N₂).trans ((le_max_right t₁ (max N₁ N₂)).trans ht))
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hη_bd : (3 / 2) * (1 - (γ t).1) * (1 + w) * (1 - (γ t).2) ^ 3 ≤ η / 2 := by
      have h1 := (herr_bd t h0).2
      have h2 : (3 / 2) * (1 + w) * (1 - (γ t).1) ≤ (3 / 2) * (1 + w) * (η / (3 * (1 + w))) :=
        mul_le_mul_of_nonneg_left h1x (by positivity)
      have h3 : (3 / 2) * (1 + w) * (η / (3 * (1 + w))) = η / 2 := by
        field_simp [show 1 + w ≠ 0 by linarith]
      linarith
    have h1 :=
      mul_le_mul hc (by linarith : hi - z₄ ≤ (γ t).2 - z₄) (by linarith) (hcmin.le.trans hc)
    have hcoeff : (1 / 2) * (γ t).1 * q_m5 μ (γ t).2 * (z₄ - (γ t).2) +
        (3 / 2) * (1 - (γ t).1) * (1 + w) * (1 - (γ t).2) ^ 3 ≤ -η := by dsimp [η] at *; linarith
    have hprod := mul_nonneg (hz_pos t h0).le (sub_nonneg.mpr (hz_lt t h0).le)
    rw [hz_deriv_eq t h0]; calc (γ t).2 * (1 - (γ t).2) * _ ≤ (γ t).2 * (1 - (γ t).2) * (-η) :=
        mul_le_mul_of_nonneg_left hcoeff hprod
      _ = -η * (γ t).2 * (1 - (γ t).2) := by ring
  have hreach_hi : ∃ t₂ ≥ T₀, (γ t₂).2 ≤ hi := by
    by_contra hnone; push Not at hnone
    let γ₀ : ℝ → ℝ × ℝ := fun s ↦ γ (s + T₀); have hγ₀ := hγ.shift hT₀
    have hlim0 := tendsto_zero_of_logistic_le hη (by simpa only [γ₀, zero_add] using hz_lt T₀ hT₀)
      (fun s hs ↦ ⟨(hz_pos _ (add_nonneg hs hT₀)).le, (hz_lt _ (add_nonneg hs hT₀)).le⟩)
      (model5_z_cont hγ₀) (fun s hs ↦ model5_z_deriv hγ₀ hs)
      (fun s hs ↦ hdrift_hi (s + T₀) (by linarith [show 0 ≤ s from hs])
        (hnone _ (by linarith [show 0 ≤ s from hs])).le)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 hi (by positivity)
    have hdist := hN (max N 0) (le_max_left _ _); rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith [hnone (max N 0 + T₀) (by linarith [le_max_right N 0])]
  obtain ⟨t₂, ht₂, hyt₂⟩ := hreach_hi; have ht₂_nn : 0 ≤ t₂ := hT₀.trans ht₂
  have hstay_hi : ∀ t ≥ t₂, (γ t).2 ≤ hi := by
    let γ₂ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₂); have hγ₂ := hγ.shift ht₂_nn
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (model5_z_cont hγ₂)
      (fun s hs ↦ model5_z_deriv hγ₂ hs) (by simpa only [γ₂, zero_add] using hyt₂) fun s hs hgt ↦
        (hdrift_hi (s + t₂) (by linarith [show 0 ≤ s from hs]) (le_of_lt hgt)).trans (by
          have h0 := add_nonneg hs ht₂_nn
          have := mul_nonneg (hz_pos _ h0).le (sub_nonneg.mpr (hz_lt _ h0).le)
          nlinarith)
    intro t ht; simpa only [γ₂, sub_add_cancel] using hbar (t - t₂) (sub_nonneg.mpr ht)
  let γ₂ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₂); have hγ₂ := hγ.shift ht₂_nn
  let m : ℝ := zmid * (1 - hi); have hm : 0 < m := mul_pos hzmid_pos (by linarith)
  let err : ℝ → ℝ := fun s ↦ 2 * ((3 / 2) * (1 - (γ₂ s).1) * (1 + w) * (1 - (γ₂ s).2) ^ 3)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have h1x_lim : Tendsto (fun s ↦ 1 - (γ₂ s).1) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_add_shift_iff_m5 t₂).mpr hx_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_const_nhds.mul h1x_lim :
        Tendsto (fun s ↦ 3 * (1 + w) * (1 - (γ₂ s).1)) atTop (𝓝 0))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          dsimp [err, γ₂]; linarith [(herr_bd _ (add_nonneg hs ht₂_nn)).1])
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          dsimp [err, γ₂]; linarith [(herr_bd _ (add_nonneg hs ht₂_nn)).2])
  have hV_lim : Tendsto (fun s ↦ ((γ₂ s).2 - z₄) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add_tendsto_zero
      (V' := fun s ↦ 2 * ((γ₂ s).2 - z₄) * (model5Reg w μ (γ₂ s)).2) (e := err)
      (μ := 2 * cmin * m)
      (by positivity) (fun _ _ ↦ sq_nonneg _) (((model5_z_cont hγ₂).sub continuousOn_const).pow 2)
      (fun s hs ↦ by
        have hd := (model5_z_deriv hγ₂ hs).sub_const z₄
        simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring))
      (fun s hs ↦ ?_) herr_lim
    have h0 := add_nonneg hs ht₂_nn
    have hst : T₀ ≤ s + t₂ := by linarith [ht₂, show 0 ≤ s from hs]
    have hz_lo : zmid ≤ (γ₂ s).2 := hstay_lo _ ((le_max_left t₁ (max N₁ N₂)).trans hst)
    have hz_hi : (γ₂ s).2 ≤ hi := hstay_hi _ (by linarith [show 0 ≤ s from hs])
    have hm_le := mul_le_mul hz_lo (by linarith : 1 - hi ≤ 1 - (γ₂ s).2)
      (by linarith) (hz_pos _ h0).le
    have hx_half : 1 / 2 ≤ (γ₂ s).1 := by
      have := hN₁ (s + t₂) ((le_max_left N₁ N₂).trans ((le_max_right t₁ (max N₁ N₂)).trans hst))
      rw [Real.dist_eq, abs_lt] at this; dsimp [γ₂]; linarith
    have hc : cmin ≤ (1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2 := by
      have hqm : qmin ≤ q_m5 μ (γ₂ s).2 := q_m5_ge_min hμ (hz_pos _ h0).le (hz_lt _ h0).le
      calc cmin = (1 / 2) * (1 / 2) * qmin := by dsimp [cmin]; ring
        _ ≤ (1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx_half (by norm_num)) hqm hqmin_pos.le
            (by have := (hx_pos _ h0).le; dsimp [γ₂]; positivity)
    have hc_nn : 0 ≤ 2 * ((1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2) := by
      linarith only [hcmin, hc]
    have hcm : 2 * cmin * m ≤ 2 * ((1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2) *
        ((γ₂ s).2 * (1 - (γ₂ s).2)) := mul_le_mul (by linarith only [hc]) hm_le hm.le hc_nn
    have hquad : -2 * ((1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2) * ((γ₂ s).2 * (1 - (γ₂ s).2)) *
        ((γ₂ s).2 - z₄) ^ 2 ≤ -(2 * cmin * m) * ((γ₂ s).2 - z₄) ^ 2 := by
      have hneg : -(2 * ((1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2) * ((γ₂ s).2 * (1 - (γ₂ s).2))) ≤
          -(2 * cmin * m) := neg_le_neg hcm
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right hneg (sq_nonneg ((γ₂ s).2 - z₄))
    have hz_s_pos : 0 < (γ₂ s).2 := hz_pos _ h0
    have hz_s_lt : (γ₂ s).2 < 1 := hz_lt _ h0
    have hz_prod_nn : 0 ≤ (γ₂ s).2 * (1 - (γ₂ s).2) :=
      mul_nonneg hz_s_pos.le (sub_nonneg.mpr hz_s_lt.le)
    have hz_prod_le1 : (γ₂ s).2 * (1 - (γ₂ s).2) ≤ 1 := by
      calc (γ₂ s).2 * (1 - (γ₂ s).2) ≤ 1 * 1 :=
            mul_le_mul hz_s_lt.le (by linarith only [hz_s_pos])
              (sub_nonneg.mpr hz_s_lt.le) zero_le_one
        _ = 1 := one_mul 1
    have hdiff_le1 : (γ₂ s).2 - z₄ ≤ 1 := by linarith only [hz_s_lt, hz4_pos]
    have hlin : ((γ₂ s).2 - z₄) * ((γ₂ s).2 * (1 - (γ₂ s).2)) ≤ 1 := by
      rcases le_total 0 ((γ₂ s).2 - z₄) with hdn | hdn
      · exact (mul_le_mul hdiff_le1 hz_prod_le1 hz_prod_nn zero_le_one).trans_eq (one_mul 1)
      · exact (mul_nonpos_of_nonpos_of_nonneg hdn hz_prod_nn).trans zero_le_one
    have herr_t : 2 * ((γ₂ s).2 - z₄) * ((γ₂ s).2 * (1 - (γ₂ s).2)) *
        ((3 / 2) * (1 - (γ₂ s).1) * (1 + w) * (1 - (γ₂ s).2) ^ 3) ≤ err s := by
      have h1 := mul_le_mul_of_nonneg_right hlin (herr_bd _ h0).1
      rw [one_mul] at h1
      calc 2 * ((γ₂ s).2 - z₄) * ((γ₂ s).2 * (1 - (γ₂ s).2)) *
            ((3 / 2) * (1 - (γ₂ s).1) * (1 + w) * (1 - (γ₂ s).2) ^ 3)
          = 2 * (((γ₂ s).2 - z₄) * ((γ₂ s).2 * (1 - (γ₂ s).2)) *
              ((3 / 2) * (1 - (γ₂ s).1) * (1 + w) * (1 - (γ₂ s).2) ^ 3)) := by ring
        _ ≤ err s := by dsimp [err, γ₂]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    rw [hz_deriv_eq _ h0]; linarith only [hquad, herr_t, show
        2 * ((γ₂ s).2 - z₄) * ((γ₂ s).2 * (1 - (γ₂ s).2) *
          ((1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2 * (z₄ - (γ₂ s).2) +
            (3 / 2) * (1 - (γ₂ s).1) * (1 + w) * (1 - (γ₂ s).2) ^ 3)) =
        -2 * ((1 / 2) * (γ₂ s).1 * q_m5 μ (γ₂ s).2) * ((γ₂ s).2 * (1 - (γ₂ s).2)) *
          ((γ₂ s).2 - z₄) ^ 2 + 2 * ((γ₂ s).2 - z₄) * ((γ₂ s).2 * (1 - (γ₂ s).2)) *
          ((3 / 2) * (1 - (γ₂ s).1) * (1 + w) * (1 - (γ₂ s).2) ^ 3) by ring]
  rw [model5E₄_apply]; exact hx_lim.prodMk_nhds (tendsto_of_sq_sub_shift_m5 t₂ z₄ hV_lim)

theorem model5_E₄_isGloballyAsymptoticallyStableIn {w μ : ℝ} (hw : -1 < w) (hμ : 0 < μ) :
    ODE.IsGloballyAsymptoticallyStableIn (model5Reg w μ)
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model5E₄ μ) := by
  refine ⟨?_, (model5_E₄_isLocallyAsymptoticallyStable hw hμ).isLyapunovStable, fun γ hγ hp₀ ↦ ?_⟩
  · rw [model5E₄_apply]; exact ⟨⟨by norm_num, le_rfl⟩, model5Z₄_mem_Ioo hμ⟩
  · exact model5_tendsto_E₄_of_w_gt_neg_one hw hμ hp₀ hγ

/-! ### 3. Global Attractor `E₀` for `w < -1` -/

theorem model5_tendsto_E₀_of_w_lt_neg_one {w μ : ℝ} (hw : w < -1) (hμ : 0 < μ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg w μ) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model5E₀) := by
  let z₄ : ℝ := model5Z₄ μ
  have hz4_pos := model5Z₄_pos hμ.le; have hz4_lt := model5Z₄_lt_one hμ
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1, hp₀.1.2.le, hp₀.2.1, hp₀.2.2.le⟩
  have hx_nn : ∀ t ≥ 0, 0 ≤ (γ t).1 := fun t ht ↦
    (mem_unitSquare_iff.mp (model5_mem_unitSquare hp₀_sq hγ ht)).1
  have hx_lt := model5_x_lt_one hγ hp₀.1.2
  have hz_nn : ∀ t ≥ 0, 0 ≤ (γ t).2 := fun t ht ↦
    (mem_unitSquare_iff.mp (model5_mem_unitSquare hp₀_sq hγ ht)).2.2.1
  have hz_lt := model5_z_lt_one hγ hp₀.2.2
  set s : ℝ := (μ / 3) ^ (1 / 3 : ℝ); have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  let qmin : ℝ := 3 * (1 + s) * (min s 1) ^ 2 / 2; have hqmin_pos : 0 < qmin := by positivity
  let zmax : ℝ := max p₀.2 ((1 + z₄) / 2)
  have hzmax_gt : z₄ < zmax := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hzmax_lt1 : zmax < 1 := max_lt hp₀.2.2 (by linarith)
  have hz_upper : ∀ t ≥ 0, (γ t).2 ≤ zmax := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (model5_z_cont hγ)
      (fun s hs ↦ model5_z_deriv hγ hs) (by rw [hγ.apply_zero]; exact le_max_left _ _)
      fun u hu hgt ↦ ?_
    have hz_gt4 := hzmax_gt.trans hgt
    have h1x := sub_nonneg.mpr (hx_lt u hu).le; have h1z := sub_nonneg.mpr (hz_lt u hu).le
    have hfac : 3 * (1 - (γ u).2) ^ 3 - μ * (γ u).2 ^ 3 = q_m5 μ (γ u).2 * (z₄ - (γ u).2) :=
      q_m5_mul_sub_rev hμ.le (γ u).2
    have hL : (1 + w * (1 - (γ u).1)) * (1 - (γ u).2) ^ 3 -
        μ * (γ u).1 * (γ u).2 ^ 3 / 3 ≤ 0 := by
      rw [model5_L_comb, hfac]
      have ht1 : (1 - (γ u).1) * ((1 + w) * (1 - (γ u).2) ^ 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1x
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg h1z 3))
      have ht2 : (γ u).1 * (q_m5 μ (γ u).2 * (z₄ - (γ u).2) / 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hx_nn u hu) (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (q_m5_pos hμ (γ u).2).le (by linarith)) (by norm_num))
      linarith
    rw [model5Reg_apply]; exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (hz_nn u hu)) h1z) hL
  let r_turn : ℝ := (μ / (-3 * w)) ^ (1 / 3 : ℝ)
  have hr_turn : 0 < r_turn := Real.rpow_pos_of_pos (div_pos hμ (by linarith)) _
  let zturn : ℝ := 1 / (1 + r_turn)
  have hzturn_gt : z₄ < zturn := by
    have hlt_r : r_turn < s := Real.rpow_lt_rpow (div_pos hμ (by linarith)).le
      (div_lt_div_of_pos_left hμ (by norm_num) (by linarith)) (by norm_num)
    rw [show z₄ = 1 / (1 + s) from model5Z₄_apply μ]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hzturn_lt1 : zturn < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let zmid : ℝ := (z₄ + zturn) / 2; have hzmid_gt : z₄ < zmid := by dsimp [zmid]; linarith
  have hzmid_lt : zmid < zturn := by dsimp [zmid]; linarith
  have hzmid_lt1 : zmid < 1 := hzmid_lt.trans hzturn_lt1
  let cz : ℝ := (3 / 2) * min (-(1 + w) * (1 - zmax) ^ 3) (qmin * (zmid - z₄) / 3)
  have hcz_pos : 0 < cz := mul_pos (by norm_num) (lt_min (mul_pos (by linarith)
    (pow_pos (sub_pos.mpr hzmax_lt1) 3))
    (div_pos (mul_pos hqmin_pos (sub_pos.mpr hzmid_gt)) (by norm_num)))
  have hz_drift_high : ∀ t ≥ 0, zmid ≤ (γ t).2 →
      (model5Reg w μ (γ t)).2 ≤ -cz * (γ t).2 * (1 - (γ t).2) := fun t ht hzt ↦ by
    have hzm := hz_upper t ht; have h1x : 0 ≤ 1 - (γ t).1 := sub_nonneg.mpr (hx_lt t ht).le
    have h1 : (1 + w) * (1 - (γ t).2) ^ 3 ≤
        -min (-(1 + w) * (1 - zmax) ^ 3) (qmin * (zmid - z₄) / 3) := by
      have hle := min_le_left (-(1 + w) * (1 - zmax) ^ 3) (qmin * (zmid - z₄) / 3)
      have hpow : (1 - zmax) ^ 3 ≤ (1 - (γ t).2) ^ 3 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hzmax_lt1.le) (by linarith) 3
      have hmul := mul_le_mul_of_nonpos_left hpow (by linarith : 1 + w ≤ 0)
      linarith
    have h2 : (3 * (1 - (γ t).2) ^ 3 - μ * (γ t).2 ^ 3) / 3 ≤
        -min (-(1 + w) * (1 - zmax) ^ 3) (qmin * (zmid - z₄) / 3) := by
      have hle := min_le_right (-(1 + w) * (1 - zmax) ^ 3) (qmin * (zmid - z₄) / 3)
      have hq_z : qmin ≤ q_m5 μ (γ t).2 := q_m5_ge_min hμ (hz_nn t ht) (hz_lt t ht).le
      have hfac : 3 * (1 - (γ t).2) ^ 3 - μ * (γ t).2 ^ 3 = q_m5 μ (γ t).2 * (z₄ - (γ t).2) :=
        q_m5_mul_sub_rev hμ.le (γ t).2
      rw [hfac]
      have hmul := mul_le_mul hq_z (by linarith : zmid - z₄ ≤ (γ t).2 - z₄)
        (sub_nonneg.mpr hzmid_gt.le) (q_m5_pos hμ (γ t).2).le
      linarith
    have hL : (1 + w * (1 - (γ t).1)) * (1 - (γ t).2) ^ 3 - μ * (γ t).1 * (γ t).2 ^ 3 / 3 ≤
        -min (-(1 + w) * (1 - zmax) ^ 3) (qmin * (zmid - z₄) / 3) := by
      rw [model5_L_comb]; have := hx_nn t ht; nlinarith
    have hz_prod := mul_nonneg (hz_nn t ht) (sub_nonneg.mpr (hz_lt t ht).le)
    rw [model5Reg_apply]; dsimp [cz]; nlinarith
  have hreach : ∃ t₁ ≥ 0, (γ t₁).2 ≤ zmid := by
    by_contra hnone; push Not at hnone
    have hlim0 := tendsto_zero_of_logistic_le hcz_pos
      (by simpa only [hγ.apply_zero] using hp₀.2.2)
      (fun t ht ↦ ⟨hz_nn t ht, (hz_lt t ht).le⟩) (model5_z_cont hγ)
      (fun t ht ↦ model5_z_deriv hγ ht) (fun t ht ↦ hz_drift_high t ht (hnone t ht).le)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 zmid (hz4_pos.trans hzmid_gt)
    have hdist := hN (max N 0) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist; linarith [hnone (max N 0) (le_max_right _ _)]
  obtain ⟨t₁, ht₁, hzt₁⟩ := hreach
  have hstay : ∀ t ≥ t₁, (γ t).2 ≤ zmid := by
    let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁); have hγ₁ := hγ.shift ht₁
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := zmid) (model5_z_cont hγ₁)
      (fun s hs ↦ model5_z_deriv hγ₁ hs) (by simpa only [γ₁, zero_add] using hzt₁)
      fun s hs hgt ↦ by
        have hneg_rhs := hz_drift_high (s + t₁) (add_nonneg hs ht₁) (by linarith)
        have hz_prod : 0 ≤ (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) :=
          mul_nonneg (hz_nn _ (add_nonneg hs ht₁)) (by linarith [hz_lt _ (add_nonneg hs ht₁)])
        have hnn : 0 ≤ cz * (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) := by
          rw [mul_assoc]; exact mul_nonneg hcz_pos.le hz_prod
        linarith
    intro t ht; simpa [γ₁, sub_add_cancel] using hbar (t - t₁) (sub_nonneg.mpr ht)
  let cx : ℝ := -(3 * w * (1 - zmid) ^ 3 + μ * zmid ^ 3)
  have hcx_pos : 0 < cx := by
    have hμ_eq : μ = (-3 * w) * r_turn ^ 3 := by
      have hc := cbrt_cube_m5_a (div_pos hμ (by linarith : 0 < -3 * w)).le
      change r_turn ^ 3 = μ / (-3 * w) at hc
      calc μ = (-3 * w) * (μ / (-3 * w)) := (mul_div_cancel₀ μ (show -3 * w ≠ 0 by linarith)).symm
        _ = (-3 * w) * r_turn ^ 3 := by rw [hc]
    have hturn0 : 3 * w * (1 - zturn) ^ 3 + μ * zturn ^ 3 = 0 := by
      dsimp [zturn]; rw [hμ_eq]; field_simp [show 1 + r_turn ≠ 0 by positivity]; ring
    have := pow_lt_pow_left₀ hzmid_lt (hz4_pos.trans hzmid_gt).le (by norm_num : 3 ≠ 0)
    have := pow_lt_pow_left₀ (by linarith : 1 - zturn < 1 - zmid)
      (sub_nonneg.mpr hzturn_lt1.le) (by norm_num : 3 ≠ 0)
    dsimp [cx]; nlinarith
  let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁); have hγ₁ := hγ.shift ht₁
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    refine (tendsto_add_shift_iff_m5 t₁).mp <| tendsto_zero_of_logistic_le hcx_pos
      (by simpa only [γ₁, zero_add] using hx_lt t₁ ht₁)
      (fun s hs ↦ ⟨hx_nn _ (add_nonneg hs ht₁), (hx_lt _ (add_nonneg hs ht₁)).le⟩)
      (model5_x_cont hγ₁) (fun s hs ↦ model5_x_deriv hγ₁ hs) fun s hs ↦ ?_
    have hzm := hstay (s + t₁) (by linarith [show 0 ≤ s from hs])
    have hzm3 : (γ₁ s).2 ^ 3 ≤ zmid ^ 3 :=
      pow_le_pow_left₀ (hz_nn _ (add_nonneg hs ht₁)) hzm 3
    have h1zm3 : (1 - zmid) ^ 3 ≤ (1 - (γ₁ s).2) ^ 3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hzmid_lt1.le) (by linarith : 1 - zmid ≤ 1 - (γ₁ s).2) 3
    have h1w3 : 3 * w * (1 - (γ₁ s).2) ^ 3 ≤ 3 * w * (1 - zmid) ^ 3 :=
      mul_le_mul_of_nonpos_left h1zm3 (by linarith)
    have hμ3 : μ * (γ₁ s).2 ^ 3 ≤ μ * zmid ^ 3 := mul_le_mul_of_nonneg_left hzm3 hμ.le
    have hlin : 3 * w * (1 - (γ₁ s).2) ^ 3 + μ * (γ₁ s).2 ^ 3 ≤ -cx := by dsimp [cx]; linarith
    have hx_prod : 0 ≤ (γ₁ s).1 * (1 - (γ₁ s).1) :=
      mul_nonneg (hx_nn _ (add_nonneg hs ht₁))
        (sub_nonneg.mpr (hx_lt _ (add_nonneg hs ht₁)).le)
    rw [model5Reg_apply]; calc (γ₁ s).1 * (1 - (γ₁ s).1) * (3 * w * (1 - (γ₁ s).2) ^ 3 +
          μ * (γ₁ s).2 ^ 3) ≤ (γ₁ s).1 * (1 - (γ₁ s).1) * (-cx) :=
        mul_le_mul_of_nonneg_left hlin hx_prod
      _ = -cx * (γ₁ s).1 * (1 - (γ₁ s).1) := by ring
  let c₀ : ℝ := -(3 / 2) * (1 + w) * (1 - zmax) ^ 3
  have hc₀_pos : 0 < c₀ := mul_pos (by linarith) (pow_pos (sub_pos.mpr hzmax_lt1) 3)
  let err : ℝ → ℝ := fun t ↦ (3 / 2) * (|w| + μ / 3) * (γ t).1
  have herr_lim : Tendsto err atTop (𝓝 0) := by simpa [err] using tendsto_const_nhds.mul hx_lim
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_affine_le hc₀_pos hz_nn hz_lt (model5_z_cont hγ)
      (fun t ht ↦ model5_z_deriv hγ ht) (fun t ht ↦ ?_) herr_lim
    have hzm := hz_upper t ht; have h1z := sub_nonneg.mpr (hz_lt t ht).le
    have hz_prod := mul_nonneg (hz_nn t ht) h1z
    have h1z_le1 : (1 - (γ t).2) ^ 3 ≤ 1 :=
      (pow_le_pow_left₀ h1z (by linarith [hz_nn t ht]) 3).trans_eq (one_pow 3)
    have h1w : (1 + w) * (1 - (γ t).2) ^ 3 ≤ (1 + w) * (1 - zmax) ^ 3 :=
      mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hzmax_lt1.le) (by linarith) 3) (by linarith)
    have hw_term : -w * (1 - (γ t).2) ^ 3 - μ * (γ t).2 ^ 3 / 3 ≤ |w| + μ / 3 := by
      have h1 := mul_le_mul (neg_le_abs w) h1z_le1 (pow_nonneg h1z 3) (abs_nonneg w)
      have h2 : 0 ≤ μ * (γ t).2 ^ 3 / 3 := by have := hz_nn t ht; positivity
      linarith
    have hmul_x := mul_le_mul_of_nonneg_left hw_term (hx_nn t ht)
    have hL : (3 / 2) * ((1 + w * (1 - (γ t).1)) * (1 - (γ t).2) ^ 3 -
          μ * (γ t).1 * (γ t).2 ^ 3 / 3) ≤ -c₀ + err t := by
      have hid : (1 + w * (1 - (γ t).1)) * (1 - (γ t).2) ^ 3 - μ * (γ t).1 * (γ t).2 ^ 3 / 3 =
          (1 + w) * (1 - (γ t).2) ^ 3 +
            (γ t).1 * (-w * (1 - (γ t).2) ^ 3 - μ * (γ t).2 ^ 3 / 3) := by ring
      dsimp [c₀, err]; linarith
    rw [model5Reg_apply]; calc (3 / 2) * (γ t).2 * (1 - (γ t).2) * _ =
          (γ t).2 * (1 - (γ t).2) * _ := by ring
      _ ≤ (γ t).2 * (1 - (γ t).2) * (-c₀ + err t) := mul_le_mul_of_nonneg_left hL hz_prod
  rw [model5E₀_def]; exact hx_lim.prodMk_nhds hz_lim

theorem model5_E₀_isGloballyAsymptoticallyStableIn {w μ : ℝ} (hw : w < -1) (hμ : 0 < μ) :
    ODE.IsGloballyAsymptoticallyStableIn (model5Reg w μ)
      (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) model5E₀ := by
  refine ⟨?_, (model5_E₀_isLocallyAsymptoticallyStable hw).isLyapunovStable, fun γ hγ hp₀ ↦ ?_⟩
  · rw [model5E₀_def]; exact ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩⟩
  · exact model5_tendsto_E₀_of_w_lt_neg_one hw hμ hp₀ hγ

/-! ### 4. Exact `w = -1` Separatrix Invariant and Convergence Classification -/

/-- Exact conserved quantity `Φ(x, z) = z / ((1 - z) * √(1 - x))` for Model 5 at `w = -1`. -/
noncomputable def model5Separatrix (p : ℝ × ℝ) : ℝ :=
  p.2 / ((1 - p.2) * Real.sqrt (1 - p.1))

theorem model5Separatrix_def :
    model5Separatrix = fun p : ℝ × ℝ ↦ p.2 / ((1 - p.2) * Real.sqrt (1 - p.1)) := by
  rfl

@[simp] theorem model5Separatrix_apply (p : ℝ × ℝ) :
    model5Separatrix p = p.2 / ((1 - p.2) * Real.sqrt (1 - p.1)) := by
  rfl

theorem model5Separatrix_eq_iff {μ : ℝ} {p : ℝ × ℝ} (hx : p.1 < 1) (hz : p.2 ≠ 1) :
    model5Separatrix p = (3 / μ) ^ (1 / 3 : ℝ) ↔
      p.2 = (3 / μ) ^ (1 / 3 : ℝ) * (1 - p.2) * Real.sqrt (1 - p.1) := by
  have h1z := sub_ne_zero.mpr hz.symm
  have hsq := (Real.sqrt_pos.mpr (sub_pos.mpr hx)).ne'
  rw [model5Separatrix_apply, div_eq_iff (mul_ne_zero h1z hsq)]; ring_nf

theorem model5Separatrix_const (μ : ℝ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ γ) :
    ∀ t ≥ 0, model5Separatrix (γ t) = model5Separatrix p₀ := by
  have hx_lt := model5_x_lt_one hγ hp₀.1.2; have hz_lt := model5_z_lt_one hγ hp₀.2.2
  have hcont : ContinuousOn (fun u ↦ model5Separatrix (γ u)) (Ici 0) := by
    have hfun : (fun u ↦ model5Separatrix (γ u)) =
        fun u ↦ (γ u).2 / ((1 - (γ u).2) * Real.sqrt (1 - (γ u).1)) := by
      funext u; simp [model5Separatrix_apply]
    rw [hfun]; refine (model5_z_cont hγ).div ((continuousOn_const.sub (model5_z_cont hγ)).mul
      (continuousOn_const.sub (model5_x_cont hγ)).sqrt) fun t ht ↦ ?_
    exact mul_ne_zero (sub_ne_zero.mpr (hz_lt t ht).ne')
      (Real.sqrt_pos.mpr (sub_pos.mpr (hx_lt t ht))).ne'
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ model5Separatrix (γ u)) 0 (Ici t) t := fun t ht ↦ by
    have h1x := sub_pos.mpr (hx_lt t ht); have h1z := sub_pos.mpr (hz_lt t ht)
    have hsq := Real.sqrt_pos.mpr h1x
    have hx' := model5_x_deriv hγ ht; have hz' := model5_z_deriv hγ ht
    have hden := (hz'.const_sub 1).fun_mul (HasDerivWithinAt.sqrt (hx'.const_sub 1) h1x.ne')
    refine ((hz'.fun_div hden (mul_ne_zero h1z.ne' hsq.ne')).congr
      (fun u _ ↦ model5Separatrix_apply (γ u)) (model5Separatrix_apply (γ t))).congr_deriv ?_
    have hsq2 : Real.sqrt (1 - (γ t).1) ^ 2 = 1 - (γ t).1 := Real.sq_sqrt h1x.le
    have hx_eq : (model5Reg (-1) μ (γ t)).1 =
        (γ t).1 * (1 - (γ t).1) * (μ * (γ t).2 ^ 3 - 3 * (1 - (γ t).2) ^ 3) := by
      simp only [model5Reg_apply]; ring
    have hz_eq : (model5Reg (-1) μ (γ t)).2 = -(1 / 2) * (γ t).1 * (γ t).2 * (1 - (γ t).2) *
        (μ * (γ t).2 ^ 3 - 3 * (1 - (γ t).2) ^ 3) := by simp only [model5Reg_apply]; ring
    rw [hx_eq, hz_eq]; field_simp [h1z.ne', hsq.ne', h1x.ne']; rw [hsq2]; ring
  intro t ht
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hcont.sub (continuousOn_const (c := model5Separatrix p₀)))
    (fun s hs ↦ (hderiv s hs).sub_const _) (fun _ _ ↦ by simp) ht
  have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    ((continuousOn_const (c := model5Separatrix p₀)).sub hcont)
    (fun s hs ↦ (hderiv s hs).const_sub _) (fun _ _ ↦ by simp) ht
  simp only [Pi.sub_apply, hγ.apply_zero, sub_self, zero_mul] at h1 h2; linarith

private lemma model5_z_eq_of_sep {Φ₀ x z : ℝ} (hx : x < 1) (hz : z < 1)
    (hsep : model5Separatrix (x, z) = Φ₀) :
    z = Φ₀ * Real.sqrt (1 - x) / (1 + Φ₀ * Real.sqrt (1 - x)) ∧
      1 + Φ₀ * Real.sqrt (1 - x) ≠ 0 := by
  have h1z := sub_ne_zero.mpr hz.ne'; have hsq := (Real.sqrt_pos.mpr (sub_pos.mpr hx)).ne'
  have hz_eq : z = Φ₀ * (1 - z) * Real.sqrt (1 - x) := by
    rw [model5Separatrix_apply] at hsep; dsimp only at hsep; rw [← hsep]; field_simp [h1z, hsq]
  have hden : 1 + Φ₀ * Real.sqrt (1 - x) ≠ 0 := fun h0 ↦ by
    have hmul : z * (1 + Φ₀ * Real.sqrt (1 - x)) = Φ₀ * Real.sqrt (1 - x) := by linarith
    rw [h0, mul_zero] at hmul; linarith
  refine ⟨?_, hden⟩; field_simp [hden]; linarith

private lemma model5_sep_f1_eq {μ Φ₀ x z : ℝ} (hx : x < 1) (hz : z < 1)
    (hsep : model5Separatrix (x, z) = Φ₀) (hΦ₀ : 0 ≤ Φ₀) :
    3 * (-1 : ℝ) * (1 - z) ^ 3 + μ * z ^ 3 =
      (μ * Φ₀ ^ 3 * Real.sqrt (1 - x) ^ 3 - 3) / (1 + Φ₀ * Real.sqrt (1 - x)) ^ 3 := by
  obtain ⟨hz_eq, _⟩ := model5_z_eq_of_sep hx hz hsep
  set u := Real.sqrt (1 - x); have hu := Real.sqrt_nonneg (1 - x)
  have hden : 0 < 1 + Φ₀ * u := by positivity
  have h1z_eq : 1 - z = 1 / (1 + Φ₀ * u) := by rw [hz_eq]; field_simp [hden.ne']; ring
  rw [h1z_eq, hz_eq]; field_simp [hden.ne']; ring

private lemma model5_tendsto_z_of_sep {Φ₀ : ℝ} (hΦ₀ : 0 ≤ Φ₀) {x z : ℝ → ℝ} {x_lim : ℝ}
    (_hx_lim_lt : x_lim < 1) (hx_lim : Tendsto x atTop (𝓝 x_lim))
    (hx_lt : ∀ t ≥ 0, x t < 1) (hz_lt : ∀ t ≥ 0, z t < 1)
    (hsep : ∀ t ≥ 0, model5Separatrix (x t, z t) = Φ₀) :
    Tendsto z atTop (𝓝 (Φ₀ * Real.sqrt (1 - x_lim) / (1 + Φ₀ * Real.sqrt (1 - x_lim)))) := by
  have hden_pos : 0 < 1 + Φ₀ * Real.sqrt (1 - x_lim) := by positivity
  have hsqrt_t : Tendsto (fun t ↦ Real.sqrt (1 - x t)) atTop (𝓝 (Real.sqrt (1 - x_lim))) :=
    (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim)
  have hcont_fn : Tendsto (fun t ↦ Φ₀ * Real.sqrt (1 - x t) / (1 + Φ₀ * Real.sqrt (1 - x t)))
      atTop (𝓝 (Φ₀ * Real.sqrt (1 - x_lim) / (1 + Φ₀ * Real.sqrt (1 - x_lim)))) :=
    ((tendsto_const_nhds (x := Φ₀)).mul hsqrt_t).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := Φ₀)).mul hsqrt_t))
      hden_pos.ne'
  refine hcont_fn.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (model5_z_eq_of_sep (hx_lt t ht) (hz_lt t ht) (hsep t ht)).1.symm

theorem model5Separatrix_curve_endpoints {μ : ℝ} (hμ : 0 < μ) :
    let r : ℝ := (3 / μ) ^ (1 / 3 : ℝ)
    let zsep : ℝ → ℝ := fun x ↦ r * Real.sqrt (1 - x) / (1 + r * Real.sqrt (1 - x))
    (∀ x ∈ Ico (0 : ℝ) 1, zsep x ∈ Ioo (0 : ℝ) 1 ∧ model5Separatrix (x, zsep x) = r) ∧
    (0, zsep 0) = model5E₅ (model5Z₄ μ) ∧
    Tendsto (fun x ↦ (x, zsep x)) (𝓝[<] 1) (𝓝 model5E₁) := by
  intro r zsep; have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · have hsq := Real.sqrt_pos.mpr (sub_pos.mpr hx.2)
    have hden : 0 < 1 + r * Real.sqrt (1 - x) := by positivity
    exact ⟨⟨div_pos (mul_pos hr hsq) hden, (div_lt_one hden).mpr (by linarith [mul_pos hr hsq])⟩,
      by rw [model5Separatrix_apply]; dsimp only [zsep]; field_simp [hden.ne', hsq.ne']; ring⟩
  · ext
    · simp [model5E₅_apply]
    · simp only [model5E₅_apply, zsep, sub_zero, Real.sqrt_one, mul_one]
      exact (model5Z₄_eq_div_r hμ).symm
  · have hid1 : Tendsto (fun x : ℝ ↦ x) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds
    have h1x : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid1
    have hsq : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h1x
    have hz_lim : Tendsto zsep (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hdiv : Tendsto (fun x ↦ r * Real.sqrt (1 - x) / (1 + r * Real.sqrt (1 - x)))
          (𝓝[<] (1 : ℝ)) (𝓝 (r * 0 / (1 + r * 0))) :=
        ((tendsto_const_nhds (x := r)).mul hsq).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := r)).mul hsq))
          (by simp)
      simpa [zsep] using hdiv
    rw [model5E₁_def]; exact hid1.prodMk_nhds hz_lim

theorem model5_const_E₆_of_z_eq_z4 {μ : ℝ} (hμ : 0 ≤ μ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀.1 ∈ Icc (0 : ℝ) 1) (hz : p₀.2 = model5Z₄ μ) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ γ) :
    ∀ t ≥ 0, γ t = model5E₆ μ p₀.1 := by
  have hp₀_eq : p₀ = model5E₆ μ p₀.1 := by ext <;> simp [model5E₆_apply, hz]
  have hp₀_sq : p₀ ∈ unitSquare := by
    rcases hμ.eq_or_lt with rfl | hμ_pos
    · have hz1 : model5Z₄ 0 = 1 := by simp [model5Z₄_apply]
      rw [mem_unitSquare_iff]; exact ⟨hp₀.1, hp₀.2, by linarith [hz, hz1], by linarith [hz, hz1]⟩
    · have hmem := model5Z₄_mem_Ioo hμ_pos
      rw [mem_unitSquare_iff]; exact ⟨hp₀.1, hp₀.2, hz ▸ hmem.1.le, hz ▸ hmem.2.le⟩
  obtain ⟨_, _, _, huniq⟩ := existsUnique_globalForward_model5Reg (-1) μ hp₀_sq
  have hconst : ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ (fun _ ↦ p₀) := by
    rw [ODE.isGlobalForwardODESol_iff]; refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    rw [hp₀_eq, model5Reg_model5E₆ hμ p₀.1]; exact (hasDerivAt_const t _).hasDerivWithinAt
  have heq1 := huniq γ hγ; have heq2 := huniq (fun _ ↦ p₀) hconst
  intro t ht; rw [heq1 ht, ← heq2 ht]; exact hp₀_eq

theorem model5_tendsto_E₆_of_above_separatrix {μ : ℝ} (hμ : 0 < μ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (habove : (3 / μ) ^ (1 / 3 : ℝ) < model5Separatrix p₀)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ γ) :
    let x_c : ℝ := 1 - ((3 / μ) ^ (1 / 3 : ℝ) / model5Separatrix p₀) ^ 2
    0 < x_c ∧ x_c < 1 ∧ Tendsto γ atTop (𝓝 (model5E₆ μ x_c)) := by
  intro x_c
  let r : ℝ := (3 / μ) ^ (1 / 3 : ℝ); have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  let Φ₀ : ℝ := model5Separatrix p₀; have hΦ₀_pos : 0 < Φ₀ := hr.trans habove
  let sc : ℝ := r / Φ₀; have hsc_pos : 0 < sc := div_pos hr hΦ₀_pos
  have hsc_lt : sc < 1 := (div_lt_one hΦ₀_pos).mpr habove
  have hxc_pos : 0 < x_c := by
    have hsc2 : sc ^ 2 < 1 := by nlinarith
    change 0 < 1 - sc ^ 2; linarith
  have hxc_lt : x_c < 1 := by have := sq_pos_of_pos hsc_pos; change 1 - sc ^ 2 < 1; linarith
  have hsc_eq : Real.sqrt (1 - x_c) = sc := by
    change Real.sqrt (1 - (1 - sc ^ 2)) = sc; rw [sub_sub_cancel, Real.sqrt_sq hsc_pos.le]
  have hΦsc : μ * Φ₀ ^ 3 * sc ^ 3 = 3 := by
    have hc := cbrt_cube_m5_a (by positivity : 0 ≤ 3 / μ); change r ^ 3 = 3 / μ at hc
    calc μ * Φ₀ ^ 3 * sc ^ 3 = μ * (Φ₀ * sc) ^ 3 := by ring
      _ = μ * r ^ 3 := by dsimp [sc]; rw [mul_div_cancel₀ _ hΦ₀_pos.ne']
      _ = μ * (3 / μ) := by rw [hc]
      _ = 3 := by field_simp [hμ.ne']
  have hx_pos := model5_x_pos hγ hp₀.1.1; have hx_lt := model5_x_lt_one hγ hp₀.1.2
  have hz_lt := model5_z_lt_one hγ hp₀.2.2
  have hsep := model5Separatrix_const μ ⟨Ioo_subset_Ico_self hp₀.1, Ioo_subset_Ico_self hp₀.2⟩ hγ
  have hx_deriv_eq : ∀ t ≥ 0, (model5Reg (-1) μ (γ t)).1 =
      -(γ t).1 * (1 - (γ t).1) * (μ * Φ₀ ^ 3 * ((1 - (γ t).1) +
        Real.sqrt (1 - (γ t).1) * sc + sc ^ 2) * ((γ t).1 - x_c)) /
        ((1 + Φ₀ * Real.sqrt (1 - (γ t).1)) ^ 3 * (Real.sqrt (1 - (γ t).1) + sc)) := fun t ht ↦ by
    set u := Real.sqrt (1 - (γ t).1); have h1x := sub_pos.mpr (hx_lt t ht)
    have hu := Real.sqrt_pos.mpr h1x; have hu2 : u ^ 2 = 1 - (γ t).1 := Real.sq_sqrt h1x.le
    have hden1 : 0 < 1 + Φ₀ * u := by positivity
    have hden2 : 0 < u + sc := by positivity
    have hdiff : (u - sc) * (u + sc) = -((γ t).1 - x_c) := by
      change (u - sc) * (u + sc) = -((γ t).1 - (1 - sc ^ 2)); linarith [hu2]
    have hpoly : 3 * (-1 : ℝ) * (1 - (γ t).2) ^ 3 + μ * (γ t).2 ^ 3 =
        (μ * Φ₀ ^ 3 * u ^ 3 - 3) / (1 + Φ₀ * u) ^ 3 :=
      model5_sep_f1_eq (μ := μ) (hx_lt t ht) (hz_lt t ht) (hsep t ht) hΦ₀_pos.le
    have hnum : μ * Φ₀ ^ 3 * u ^ 3 - 3 =
        μ * Φ₀ ^ 3 * (u ^ 2 + u * sc + sc ^ 2) * (u - sc) := by rw [← hΦsc]; ring
    rw [model5Reg_apply]; dsimp only; rw [hpoly, hnum]
    calc (γ t).1 * (1 - (γ t).1) *
          ((μ * Φ₀ ^ 3 * (u ^ 2 + u * sc + sc ^ 2) * (u - sc)) / (1 + Φ₀ * u) ^ 3)
        = (γ t).1 * (1 - (γ t).1) *
            (μ * Φ₀ ^ 3 * (u ^ 2 + u * sc + sc ^ 2) * (u - sc)) / (1 + Φ₀ * u) ^ 3 :=
          mul_div_assoc' _ _ _
      _ = ((γ t).1 * (1 - (γ t).1) *
            (μ * Φ₀ ^ 3 * (u ^ 2 + u * sc + sc ^ 2) * (u - sc)) * (u + sc)) /
            ((1 + Φ₀ * u) ^ 3 * (u + sc)) := (mul_div_mul_right _ _ hden2.ne').symm
      _ = -(γ t).1 * (1 - (γ t).1) *
            (μ * Φ₀ ^ 3 * ((1 - (γ t).1) + u * sc + sc ^ 2) * ((γ t).1 - x_c)) /
            ((1 + Φ₀ * u) ^ 3 * (u + sc)) := by
          rw [show (γ t).1 * (1 - (γ t).1) *
              (μ * Φ₀ ^ 3 * (u ^ 2 + u * sc + sc ^ 2) * (u - sc)) * (u + sc) =
              (γ t).1 * (1 - (γ t).1) * μ * Φ₀ ^ 3 * (u ^ 2 + u * sc + sc ^ 2) *
                ((u - sc) * (u + sc)) by ring, hdiff, hu2]; ring
  let xMin := min p₀.1 x_c; let xMax := max p₀.1 x_c
  have hxMin_pos : 0 < xMin := lt_min hp₀.1.1 hxc_pos
  have hxMax_lt : xMax < 1 := max_lt hp₀.1.2 hxc_lt
  have hx_le_max : ∀ t ≥ 0, (γ t).1 ≤ xMax := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (model5_x_cont hγ)
      (fun s hs ↦ model5_x_deriv hγ hs) (by rw [hγ.apply_zero]; exact le_max_left _ _)
      fun s hs hgt ↦ ?_
    have hgt_xc := lt_of_le_of_lt (le_max_right p₀.1 x_c) hgt
    rw [hx_deriv_eq s hs]; have h1x := sub_pos.mpr (hx_lt s hs)
    have hxs := hx_pos s hs; have hdiff_nn : 0 ≤ (γ s).1 - x_c := sub_nonneg.mpr hgt_xc.le
    have hu := Real.sqrt_nonneg (1 - (γ s).1)
    have hden : 0 < (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) ^ 3 *
        (Real.sqrt (1 - (γ s).1) + sc) := by positivity
    have hnum : 0 ≤ (γ s).1 * (1 - (γ s).1) * (μ * Φ₀ ^ 3 * ((1 - (γ s).1) +
        Real.sqrt (1 - (γ s).1) * sc + sc ^ 2) * ((γ s).1 - x_c)) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hx_ge_min : ∀ t ≥ 0, xMin ≤ (γ t).1 := by
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ -(γ s).1) (y' := fun s ↦ -(model5Reg (-1) μ (γ s)).1) (B := -xMin)
      (model5_x_cont hγ).neg (fun s hs ↦ (model5_x_deriv hγ hs).neg)
      (by rw [hγ.apply_zero]; exact neg_le_neg (min_le_left _ _)) fun s hs hgt ↦ by
        have hlt_xc : (γ s).1 < x_c := lt_of_lt_of_le (by linarith) (min_le_right p₀.1 x_c)
        rw [hx_deriv_eq s hs]; have h1x := sub_pos.mpr (hx_lt s hs)
        have hxs := hx_pos s hs; have hu := Real.sqrt_nonneg (1 - (γ s).1)
        have hden : 0 < (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) ^ 3 *
            (Real.sqrt (1 - (γ s).1) + sc) := by positivity
        have hp1 : 0 ≤ (γ s).1 * (1 - (γ s).1) * (μ * Φ₀ ^ 3 * ((1 - (γ s).1) +
            Real.sqrt (1 - (γ s).1) * sc + sc ^ 2)) := by positivity
        have hnum : 0 ≤ -(γ s).1 * (1 - (γ s).1) * (μ * Φ₀ ^ 3 * ((1 - (γ s).1) +
            Real.sqrt (1 - (γ s).1) * sc + sc ^ 2) * ((γ s).1 - x_c)) := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hp1 (sub_nonpos.mpr hlt_xc.le)]
        exact neg_nonpos.mpr (div_nonneg hnum hden.le)
    intro t ht; linarith [hbar t ht]
  let k : ℝ := 2 * μ * Φ₀ ^ 3 * sc ^ 2 * xMin * (1 - xMax) / ((1 + Φ₀) ^ 3 * (1 + sc))
  have hk_pos : 0 < k := by have h1m := sub_pos.mpr hxMax_lt; dsimp [k]; positivity
  have hV_exp : ∀ t ≥ 0, ((γ t).1 - x_c) ^ 2 ≤ ((γ 0).1 - x_c) ^ 2 * Real.exp (-k * t) :=
    fun t ht ↦ by
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun u ↦ ((γ u).1 - x_c) ^ 2)
      (V' := fun u ↦ 2 * ((γ u).1 - x_c) * (model5Reg (-1) μ (γ u)).1) (a := 0) (lam := k)
      (((model5_x_cont hγ).sub continuousOn_const).pow 2)
      (fun s hs ↦ by
        have hd := (model5_x_deriv hγ hs).sub_const x_c
        simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring))
      (fun s hs ↦ by
        rw [hx_deriv_eq s hs]; have h1x := sub_pos.mpr (hx_lt s hs)
        have hu_nn := Real.sqrt_nonneg (1 - (γ s).1)
        have hu_le1 : Real.sqrt (1 - (γ s).1) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith [(hx_pos s hs).le])).trans_eq Real.sqrt_one
        have hden_pos : 0 < (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) ^ 3 *
            (Real.sqrt (1 - (γ s).1) + sc) := by positivity
        have hden_le : (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) ^ 3 *
            (Real.sqrt (1 - (γ s).1) + sc) ≤ (1 + Φ₀) ^ 3 * (1 + sc) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) 3) (by linarith)
            (by positivity) (by positivity)
        have hprod := mul_le_mul (hx_ge_min s hs)
          (by linarith [hx_le_max s hs] : 1 - xMax ≤ 1 - (γ s).1)
          (sub_pos.mpr hxMax_lt).le (hx_pos s hs).le
        have hq_ge : sc ^ 2 ≤ (1 - (γ s).1) + Real.sqrt (1 - (γ s).1) * sc + sc ^ 2 := by
          have hnn : 0 ≤ Real.sqrt (1 - (γ s).1) * sc := by positivity
          linarith
        have hnum_ge : 2 * μ * Φ₀ ^ 3 * sc ^ 2 * xMin * (1 - xMax) ≤
            2 * μ * Φ₀ ^ 3 * ((1 - (γ s).1) + Real.sqrt (1 - (γ s).1) * sc + sc ^ 2) *
              (γ s).1 * (1 - (γ s).1) := by
          have h1 := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ 2 * μ * Φ₀ ^ 3)
          have h2 := mul_le_mul h1 hprod (mul_nonneg hxMin_pos.le (sub_pos.mpr hxMax_lt).le)
            (by positivity)
          linarith only [h2]
        have hcoeff_ge : k ≤ 2 * μ * Φ₀ ^ 3 * ((1 - (γ s).1) + Real.sqrt (1 - (γ s).1) * sc +
            sc ^ 2) * (γ s).1 * (1 - (γ s).1) /
            ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) ^ 3 * (Real.sqrt (1 - (γ s).1) + sc)) :=
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans
            (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
        have hid : 2 * ((γ s).1 - x_c) * (-(γ s).1 * (1 - (γ s).1) * (μ * Φ₀ ^ 3 *
            ((1 - (γ s).1) + Real.sqrt (1 - (γ s).1) * sc + sc ^ 2) * ((γ s).1 - x_c)) /
            ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) ^ 3 * (Real.sqrt (1 - (γ s).1) + sc))) =
            -(2 * μ * Φ₀ ^ 3 * ((1 - (γ s).1) + Real.sqrt (1 - (γ s).1) * sc + sc ^ 2) *
              (γ s).1 * (1 - (γ s).1) /
              ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) ^ 3 * (Real.sqrt (1 - (γ s).1) + sc))) *
              ((γ s).1 - x_c) ^ 2 := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right (by linarith only [hcoeff_ge]) (sq_nonneg _)) ht
    simpa only [sub_zero] using hgr
  have hV_lim : Tendsto (fun t ↦ ((γ t).1 - x_c) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ Real.exp (-k * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := ((γ 0).1 - x_c) ^ 2)).mul h0)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; exact sq_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hV_exp t ht)
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 x_c) :=
    tendsto_of_sq_sub_shift_m5 0 x_c (by simpa only [add_zero] using hV_lim)
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 (model5Z₄ μ)) := by
    have hz_raw := model5_tendsto_z_of_sep hΦ₀_pos.le hxc_lt hx_lim hx_lt hz_lt hsep
    have hval : Φ₀ * Real.sqrt (1 - x_c) / (1 + Φ₀ * Real.sqrt (1 - x_c)) = model5Z₄ μ := by
      rw [hsc_eq, model5Z₄_eq_div_r hμ]; dsimp [sc]; rw [mul_div_cancel₀ _ hΦ₀_pos.ne']
    rwa [hval] at hz_raw
  refine ⟨hxc_pos, hxc_lt, ?_⟩; rw [model5E₆_apply]; exact hx_lim.prodMk_nhds hz_lim

theorem model5_tendsto_E₆_of_z_gt_z4 {μ : ℝ} (hμ : 0 < μ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (hz : model5Z₄ μ < p₀.2)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ γ) :
    let x_c : ℝ := 1 - ((3 / μ) ^ (1 / 3 : ℝ) / model5Separatrix p₀) ^ 2
    0 < x_c ∧ x_c < 1 ∧ Tendsto γ atTop (𝓝 (model5E₆ μ x_c)) := by
  have hsq_pos := Real.sqrt_pos.mpr (sub_pos.mpr hp₀.1.2)
  have hsq_lt : Real.sqrt (1 - p₀.1) < 1 :=
    (Real.sqrt_lt_sqrt (sub_pos.mpr hp₀.1.2).le (by linarith [hp₀.1.1])).trans_eq Real.sqrt_one
  have h1z := sub_pos.mpr hp₀.2.2; have h1z4 := sub_pos.mpr (model5Z₄_lt_one hμ)
  have hdiv1 : model5Z₄ μ / (1 - model5Z₄ μ) < p₀.2 / (1 - p₀.2) := by
    rw [div_lt_div_iff₀ h1z4 h1z]; nlinarith
  have heq_r : model5Z₄ μ / (1 - model5Z₄ μ) = (3 / μ) ^ (1 / 3 : ℝ) := by
    rw [model5Z₄_eq_div_r hμ]
    field_simp [show 1 + (3 / μ) ^ (1 / 3 : ℝ) ≠ 0 by positivity]; ring
  have hdiv2 : p₀.2 / (1 - p₀.2) < model5Separatrix p₀ := by
    rw [model5Separatrix_apply, ← div_div]
    exact (lt_div_iff₀ hsq_pos).mpr (mul_lt_of_lt_one_right (div_pos hp₀.2.1 h1z) hsq_lt)
  exact model5_tendsto_E₆_of_above_separatrix hμ hp₀ ((heq_r ▸ hdiv1).trans hdiv2) hγ

theorem model5_tendsto_E₅_of_below_separatrix {μ : ℝ} (hμ : 0 < μ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hbelow : model5Separatrix p₀ < (3 / μ) ^ (1 / 3 : ℝ))
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ γ) :
    let z_c : ℝ := model5Separatrix p₀ / (1 + model5Separatrix p₀)
    0 < z_c ∧ z_c < model5Z₄ μ ∧ Tendsto γ atTop (𝓝 (model5E₅ z_c)) := by
  intro z_c
  let r : ℝ := (3 / μ) ^ (1 / 3 : ℝ); have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  let Φ₀ : ℝ := model5Separatrix p₀
  have h1z₀ := sub_pos.mpr hp₀.2.2; have hsq₀ := Real.sqrt_pos.mpr (sub_pos.mpr hp₀.1.2)
  have hΦ₀_pos : 0 < Φ₀ := by
    dsimp [Φ₀]; rw [model5Separatrix_apply]; exact div_pos hp₀.2.1 (mul_pos h1z₀ hsq₀)
  have hzc_pos : 0 < z_c := div_pos hΦ₀_pos (by linarith)
  have hzc_lt : z_c < model5Z₄ μ := by
    rw [model5Z₄_eq_div_r hμ]; change Φ₀ / (1 + Φ₀) < r / (1 + r)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [show Φ₀ < r from hbelow]
  have hΦ3_lt : μ * Φ₀ ^ 3 < 3 := by
    have hc := cbrt_cube_m5_a (by positivity : 0 ≤ 3 / μ); change r ^ 3 = 3 / μ at hc
    have hr3 : μ * r ^ 3 = 3 := by rw [hc]; field_simp [hμ.ne']
    have hlt3 := pow_lt_pow_left₀ hbelow hΦ₀_pos.le (by norm_num : 3 ≠ 0); nlinarith
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1, hp₀.1.2.le, hp₀.2.1.le, hp₀.2.2.le⟩
  have hx_nn : ∀ t ≥ 0, 0 ≤ (γ t).1 := fun t ht ↦
    (mem_unitSquare_iff.mp (model5_mem_unitSquare hp₀_sq hγ ht)).1
  have hx_lt := model5_x_lt_one hγ hp₀.1.2; have hz_lt := model5_z_lt_one hγ hp₀.2.2
  have hsep := model5Separatrix_const μ ⟨hp₀.1, Ioo_subset_Ico_self hp₀.2⟩ hγ
  let cx : ℝ := (3 - μ * Φ₀ ^ 3) / (1 + Φ₀) ^ 3; have hcx_pos : 0 < cx := by positivity
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le hcx_pos (by simpa only [hγ.apply_zero] using hp₀.1.2)
      (fun t ht ↦ ⟨hx_nn t ht, (hx_lt t ht).le⟩) (model5_x_cont hγ)
      (fun t ht ↦ model5_x_deriv hγ ht) fun t ht ↦ ?_
    set u := Real.sqrt (1 - (γ t).1); have h1x := sub_pos.mpr (hx_lt t ht)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_le1 : u ≤ 1 := (Real.sqrt_le_sqrt (by linarith [hx_nn t ht])).trans_eq Real.sqrt_one
    have hden_pos : 0 < (1 + Φ₀ * u) ^ 3 := by positivity
    have hden_le : (1 + Φ₀ * u) ^ 3 ≤ (1 + Φ₀) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have hpoly := model5_sep_f1_eq (μ := μ) (hx_lt t ht) (hz_lt t ht) (hsep t ht) hΦ₀_pos.le
    have hu3 : u ^ 3 ≤ 1 := (pow_le_pow_left₀ hu_nn hu_le1 3).trans_eq (one_pow 3)
    have hnum_neg : μ * Φ₀ ^ 3 * u ^ 3 - 3 ≤ -(3 - μ * Φ₀ ^ 3) := by
      nlinarith [show 0 ≤ μ * Φ₀ ^ 3 by positivity]
    have hle : 3 * (-1 : ℝ) * (1 - (γ t).2) ^ 3 + μ * (γ t).2 ^ 3 ≤ -cx := by
      rw [hpoly]; calc (μ * Φ₀ ^ 3 * u ^ 3 - 3) / (1 + Φ₀ * u) ^ 3
          ≤ -(3 - μ * Φ₀ ^ 3) / (1 + Φ₀ * u) ^ 3 :=
            div_le_div_of_nonneg_right hnum_neg hden_pos.le
        _ ≤ -(3 - μ * Φ₀ ^ 3) / (1 + Φ₀) ^ 3 := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
        _ = -cx := by dsimp [cx]; ring
    have hx_prod := mul_nonneg (hx_nn t ht) h1x.le
    rw [model5Reg_apply]; calc (γ t).1 * (1 - (γ t).1) * _ ≤ (γ t).1 * (1 - (γ t).1) * (-cx) :=
        mul_le_mul_of_nonneg_left hle hx_prod
      _ = -cx * (γ t).1 * (1 - (γ t).1) := by ring
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 z_c) := by
    simpa [z_c, Φ₀] using model5_tendsto_z_of_sep hΦ₀_pos.le zero_lt_one hx_lim hx_lt hz_lt hsep
  refine ⟨hzc_pos, hzc_lt, ?_⟩; rw [model5E₅_apply]; exact hx_lim.prodMk_nhds hz_lim

theorem model5_tendsto_on_separatrix {μ : ℝ} (hμ : 0 < μ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hon : model5Separatrix p₀ = (3 / μ) ^ (1 / 3 : ℝ))
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ γ) :
    Tendsto γ atTop (𝓝 (model5E₅ (model5Z₄ μ))) := by
  let r : ℝ := (3 / μ) ^ (1 / 3 : ℝ); have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr3 : μ * r ^ 3 = 3 := by
    have hc := cbrt_cube_m5_a (by positivity : 0 ≤ 3 / μ); change r ^ 3 = 3 / μ at hc
    rw [hc]; field_simp [hμ.ne']
  have hx_lt := model5_x_lt_one hγ hp₀.1.2; have hz_lt := model5_z_lt_one hγ hp₀.2.2
  have hsep : ∀ t ≥ 0, model5Separatrix (γ t) = r := fun t ht ↦
    (model5Separatrix_const μ ⟨hp₀.1, Ioo_subset_Ico_self hp₀.2⟩ hγ t ht).trans hon
  rcases hp₀.1.1.eq_or_lt with hx0 | hx0_pos
  · have hx_const := model5_x_eq_zero hγ hx0.symm
    have hev : γ =ᶠ[atTop] fun _ ↦ model5E₅ (model5Z₄ μ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hxt := hx_const t ht
      have hzt := (model5_z_eq_of_sep (hx_lt t ht) (hz_lt t ht) (hsep t ht)).1
      rw [hxt, sub_zero, Real.sqrt_one, mul_one] at hzt
      ext
      · simp [model5E₅_apply, hxt]
      · simp only [model5E₅_apply]; rw [hzt, model5Z₄_eq_div_r hμ]
    exact tendsto_const_nhds.congr' hev.symm
  · have hx_pos := model5_x_pos hγ hx0_pos
    have hx_deriv_eq : ∀ t ≥ 0, (model5Reg (-1) μ (γ t)).1 =
        -((γ t).1 ^ 2) * (3 * (1 - (γ t).1) * ((1 - (γ t).1) +
          Real.sqrt (1 - (γ t).1) + 1)) /
          ((1 + r * Real.sqrt (1 - (γ t).1)) ^ 3 * (1 + Real.sqrt (1 - (γ t).1))) := fun t ht ↦ by
      set u := Real.sqrt (1 - (γ t).1); have h1x := sub_pos.mpr (hx_lt t ht)
      have hu := Real.sqrt_nonneg (1 - (γ t).1)
      have hu2 : u ^ 2 = 1 - (γ t).1 := Real.sq_sqrt h1x.le
      have hden1 : 0 < 1 + r * u := by positivity
      have hden2 : 0 < 1 + u := by positivity
      have hdiff : (u - 1) * (1 + u) = -(γ t).1 := by linarith [hu2]
      have hpoly : 3 * (-1 : ℝ) * (1 - (γ t).2) ^ 3 + μ * (γ t).2 ^ 3 =
          (μ * r ^ 3 * u ^ 3 - 3) / (1 + r * u) ^ 3 :=
        model5_sep_f1_eq (μ := μ) (hx_lt t ht) (hz_lt t ht) (hsep t ht) hr.le
      have hnum : μ * r ^ 3 * u ^ 3 - 3 = 3 * (u ^ 2 + u + 1) * (u - 1) := by rw [hr3]; ring
      rw [model5Reg_apply]; dsimp only; rw [hpoly, hnum]
      calc (γ t).1 * (1 - (γ t).1) * ((3 * (u ^ 2 + u + 1) * (u - 1)) / (1 + r * u) ^ 3)
          = (γ t).1 * (1 - (γ t).1) * (3 * (u ^ 2 + u + 1) * (u - 1)) / (1 + r * u) ^ 3 :=
            mul_div_assoc' _ _ _
        _ = ((γ t).1 * (1 - (γ t).1) * (3 * (u ^ 2 + u + 1) * (u - 1)) * (1 + u)) /
              ((1 + r * u) ^ 3 * (1 + u)) := (mul_div_mul_right _ _ hden2.ne').symm
        _ = -((γ t).1 ^ 2) * (3 * (1 - (γ t).1) * ((1 - (γ t).1) + u + 1)) /
              ((1 + r * u) ^ 3 * (1 + u)) := by
            rw [show (γ t).1 * (1 - (γ t).1) * (3 * (u ^ 2 + u + 1) * (u - 1)) * (1 + u) =
                (γ t).1 * (3 * (1 - (γ t).1) * (u ^ 2 + u + 1)) * ((u - 1) * (1 + u)) by ring,
              hdiff, hu2]; ring
    have hx_anti : ∀ t ≥ 0, (γ t).1 ≤ p₀.1 := by
      refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (model5_x_cont hγ)
        (fun s hs ↦ model5_x_deriv hγ hs) (by simp [hγ.apply_zero]) fun s hs _ ↦ ?_
      rw [hx_deriv_eq s hs]; have h1x := sub_pos.mpr (hx_lt s hs)
      have hu := Real.sqrt_nonneg (1 - (γ s).1)
      have hden : 0 < (1 + r * Real.sqrt (1 - (γ s).1)) ^ 3 *
          (1 + Real.sqrt (1 - (γ s).1)) := by positivity
      have hpos1 : 0 ≤ (γ s).1 ^ 2 * (3 * (1 - (γ s).1) *
          ((1 - (γ s).1) + Real.sqrt (1 - (γ s).1) + 1)) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    let c : ℝ := 3 * (1 - p₀.1) / (2 * (1 + r) ^ 3)
    have hc_pos : 0 < c := by have h1x₀ := sub_pos.mpr hp₀.1.2; dsimp [c]; positivity
    have hx_sq_le : ∀ t ≥ 0, (model5Reg (-1) μ (γ t)).1 ≤ -c * (γ t).1 ^ 2 := fun t ht ↦ by
      rw [hx_deriv_eq t ht]; have h1x := sub_pos.mpr (hx_lt t ht)
      have hu := Real.sqrt_nonneg (1 - (γ t).1)
      have hu_le1 : Real.sqrt (1 - (γ t).1) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith [hx_pos t ht])).trans_eq Real.sqrt_one
      have hden_pos : 0 < (1 + r * Real.sqrt (1 - (γ t).1)) ^ 3 *
          (1 + Real.sqrt (1 - (γ t).1)) := by positivity
      have hden_le : (1 + r * Real.sqrt (1 - (γ t).1)) ^ 3 *
          (1 + Real.sqrt (1 - (γ t).1)) ≤ 2 * (1 + r) ^ 3 := by
        have h1 : (1 + r * Real.sqrt (1 - (γ t).1)) ^ 3 ≤ (1 + r) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) 3
        nlinarith [mul_le_mul h1 (by linarith : 1 + Real.sqrt (1 - (γ t).1) ≤ 2)
          (by positivity) (by positivity)]
      have hnum_ge : 3 * (1 - p₀.1) ≤ 3 * (1 - (γ t).1) *
          ((1 - (γ t).1) + Real.sqrt (1 - (γ t).1) + 1) := by
        have h1 := mul_le_mul (show 1 - p₀.1 ≤ 1 - (γ t).1 by linarith [hx_anti t ht])
          (by linarith : 1 ≤ (1 - (γ t).1) + Real.sqrt (1 - (γ t).1) + 1) (by norm_num) h1x.le
        nlinarith
      have hfrac : c ≤ 3 * (1 - (γ t).1) * ((1 - (γ t).1) + Real.sqrt (1 - (γ t).1) + 1) /
          ((1 + r * Real.sqrt (1 - (γ t).1)) ^ 3 * (1 + Real.sqrt (1 - (γ t).1))) :=
        (div_le_div_of_nonneg_left (by linarith [sub_pos.mpr hp₀.1.2]) hden_pos hden_le).trans
          (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
      rw [show -((γ t).1 ^ 2) * (3 * (1 - (γ t).1) *
            ((1 - (γ t).1) + Real.sqrt (1 - (γ t).1) + 1)) /
          ((1 + r * Real.sqrt (1 - (γ t).1)) ^ 3 * (1 + Real.sqrt (1 - (γ t).1))) =
          -(3 * (1 - (γ t).1) * ((1 - (γ t).1) + Real.sqrt (1 - (γ t).1) + 1) /
            ((1 + r * Real.sqrt (1 - (γ t).1)) ^ 3 * (1 + Real.sqrt (1 - (γ t).1)))) *
            (γ t).1 ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hu_ge : ∀ t ≥ 0, (γ 0).1⁻¹ + c * t ≤ (γ t).1⁻¹ := fun t ht ↦ by
      let V : ℝ → ℝ := fun s ↦ (γ 0).1⁻¹ + c * s - (γ s).1⁻¹
      have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := V)
        (V' := fun s ↦ c - -(model5Reg (-1) μ (γ s)).1 / (γ s).1 ^ 2) (lam := 0)
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
          ((model5_x_cont hγ).inv₀ fun s hs ↦ (hx_pos s hs).ne'))
        (fun s hs ↦
          ((((hasDerivAt_id' s).const_mul c).const_add ((γ 0).1⁻¹)).congr_deriv
            (mul_one c)).hasDerivWithinAt.sub ((model5_x_deriv hγ hs).inv (hx_pos s hs).ne'))
        (fun s hs ↦ by
          have hdiv : c ≤ -(model5Reg (-1) μ (γ s)).1 / (γ s).1 ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos (hx_pos s hs))]; linarith [hx_sq_le s hs]
          simp only [neg_zero, zero_mul]; linarith) ht
      have hV0 : V 0 = 0 := by simp [V]
      rw [hV0, zero_mul] at hle; dsimp [V] at hle; linarith
    have hinv_lim : Tendsto (fun t ↦ ((γ 0).1⁻¹ + c * t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hc_pos))
    have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_lim
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_pos t ht).le)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            have hpos1 : 0 < (γ 0).1⁻¹ + c * t := by
              have := inv_pos.mpr (hx_pos 0 le_rfl); positivity
            simpa only [inv_inv] using inv_anti₀ hpos1 (hu_ge t ht))
    have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 (model5Z₄ μ)) := by
      have hz_raw := model5_tendsto_z_of_sep hr.le zero_lt_one hx_lim hx_lt hz_lt hsep
      have hval : r * Real.sqrt (1 - 0) / (1 + r * Real.sqrt (1 - 0)) = model5Z₄ μ := by
        rw [sub_zero, Real.sqrt_one, mul_one, model5Z₄_eq_div_r hμ]
      rwa [hval] at hz_raw
    rw [model5E₅_apply]; exact hx_lim.prodMk_nhds hz_lim

end Papers.arxiv_2502_03256
