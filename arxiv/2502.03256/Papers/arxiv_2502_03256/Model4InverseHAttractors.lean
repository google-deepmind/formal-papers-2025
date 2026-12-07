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

public import Papers.arxiv_2502_03256.Model4InverseH

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Model 4: Invariant Manifolds, Global Attractors, and `w = -1` Separatrix

Global phase-space dynamics for Model 4 (`Γ = Γ₀ H⁻¹`) from Section 3.4
of Halder, de Haro, Pan, Saha, and Chakraborty (*Matter Creation Cosmologies and Accelerated
Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `model4_x_eq_zero`, `model4_x_eq_one`, `model4_z_eq_zero`, `model4_z_eq_one`,
  `model4_x_pos`, `model4_x_lt_one`, `model4_z_pos`, `model4_z_lt_one`: invariant manifolds.
* `model4_edge_signs`, `model4_w_zero_signs`, `model4_w_neg_one_signs`: vector-field sign laws.
* `model4_tendsto_D₄_of_w_gt_neg_one`, `model4_D₄_isGloballyAsymptoticallyStableIn`: global
  attraction to `D₄(1, z₄)` on `(0, 1] × (0, 1)` for `w > -1`, `γ > 0`.
* `model4_tendsto_D₀_of_w_lt_neg_one`, `model4_D₀_isGloballyAsymptoticallyStableIn`: global
  attraction to `D₀(0, 0)` on `[0, 1) × [0, 1)` for `w < -1`, `γ > 0`.
* `model4Separatrix`, `model4Separatrix_def`, `model4Separatrix_apply`,
  `model4Separatrix_eq_iff`, `model4Separatrix_const`, `model4_const_D₆_of_z_eq_z4`,
  `model4_tendsto_D₆_of_above_separatrix`, `model4_tendsto_D₆_of_z_gt_z4`,
  `model4_tendsto_D₅_of_below_separatrix`, `model4_tendsto_on_separatrix`,
  `model4_separatrix_endpoint_erratum`: exact `w = -1` separatrix invariant and erratum.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 3.4, lines 527 and 591–600.

## Formalization Notes

- `Main_Rev.tex` line 598 writes `(0, 1 / \sqrt{\gamma / 3})` for the `x = 0` endpoint of the
  `w = -1` separatrix `z = \sqrt{3/\gamma}(1-z)\sqrt{1-x}`; the correct endpoint is
  `(0, 1 / (1 + \sqrt{\gamma / 3})) = (0, model4Z₄ γ)`.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Metric Set Topology

/-! ### 1. Private ODE Helpers, Invariant Manifolds, and Sign Laws -/

private noncomputable def m4_g₁ (w γ : ℝ) (p : ℝ × ℝ) : ℝ := 3 * w * (1 - p.2) ^ 2 + γ * p.2 ^ 2

private noncomputable def m4_g₂ (w γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3)

private lemma m4_g₁_cont (w γ : ℝ) : Continuous (m4_g₁ w γ) := by
  rw [show m4_g₁ w γ = fun p ↦ 3 * w * (1 - p.2) ^ 2 + γ * p.2 ^ 2 from rfl]; fun_prop

private lemma m4_g₂_cont (w γ : ℝ) : Continuous (m4_g₂ w γ) := by
  rw [show m4_g₂ w γ = fun p ↦ (3 / 2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 -
    γ * p.1 * p.2 ^ 2 / 3) from rfl]; fun_prop

private lemma m4_fst (w γ : ℝ) (p : ℝ × ℝ) :
    (model4Reg w γ p).1 = p.1 * (1 - p.1) * m4_g₁ w γ p := by rw [model4Reg_apply]; dsimp [m4_g₁]

private lemma m4_snd (w γ : ℝ) (p : ℝ × ℝ) :
    (model4Reg w γ p).2 = p.2 * (1 - p.2) * m4_g₂ w γ p := by
  rw [model4Reg_apply]; dsimp [m4_g₂]; ring

private lemma m4_fst_cont {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (h : ODE.IsGlobalForwardODESol f univ p₀ sol) : ContinuousOn (fun t ↦ (sol t).1) (Ici 0) :=
  continuous_fst.comp_continuousOn h.continuousOn

private lemma m4_snd_cont {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (h : ODE.IsGlobalForwardODESol f univ p₀ sol) : ContinuousOn (fun t ↦ (sol t).2) (Ici 0) :=
  continuous_snd.comp_continuousOn h.continuousOn

private lemma m4_fst_deriv {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (h : ODE.IsGlobalForwardODESol f univ p₀ sol) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ (sol u).1) (f (sol s)).1 (Ici s) s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h.hasDerivWithinAt_Ici hs)

private lemma m4_snd_deriv {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (h : ODE.IsGlobalForwardODESol f univ p₀ sol) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ (sol u).2) (f (sol s)).2 (Ici s) s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h.hasDerivWithinAt_Ici hs)

private lemma m4_tendsto_shift_iff {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (T₀ : ℝ) {L : α} : Tendsto (fun t ↦ f (t + T₀)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
  rw [show f = fun t ↦ f ((t - T₀) + T₀) by funext t; simp [sub_add_cancel]]
  exact h.comp (tendsto_id.atTop_add tendsto_const_nhds)

private lemma m4_tendsto_of_sq_sub_zero {y : ℝ → ℝ} {L : ℝ}
    (hsq : Tendsto (fun t ↦ (y t - L) ^ 2) atTop (𝓝 0)) : Tendsto y atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma m4_tendsto_of_sq_le_exp {y : ℝ → ℝ} {L lam : ℝ} (hlam : 0 < lam)
    (hle : ∀ t ≥ 0, (y t - L) ^ 2 ≤ (y 0 - L) ^ 2 * Real.exp (-lam * t)) :
    Tendsto y atTop (𝓝 L) := by
  have hlim : Tendsto (fun t ↦ (y 0 - L) ^ 2 * Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
      (tendsto_const_nhds (x := (y 0 - L) ^ 2)).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam))
  exact m4_tendsto_of_sq_sub_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hlim (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; exact sq_nonneg _)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hle t ht))

private lemma m4_unitSquare_coords {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hp₀ : p₀ ∈ unitSquare) :
    ∀ t ≥ 0, 0 ≤ (sol t).1 ∧ (sol t).1 ≤ 1 ∧ 0 ≤ (sol t).2 ∧ (sol t).2 ≤ 1 := fun t ht ↦ by
  have h0 : sol 0 ∈ unitSquare := by rwa [hsol.apply_zero]
  have hsol' : ODE.IsGlobalForwardODESol (model4Reg w γ) univ (sol 0) sol := by
    rwa [hsol.apply_zero]
  exact mem_unitSquare_iff.mp ((ODE.isPositivelyInvariant_iff.mp
    (unitSquare_positivelyInvariant_model4Reg w γ)) sol hsol' h0 t ht)

private lemma m4_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a ^ 2 ≤ b ^ 2 ∧ (1 - b) ^ 2 ≤ (1 - a) ^ 2 :=
  ⟨sq_le_sq' (by linarith) hab, sq_le_sq' (by linarith) (by linarith)⟩

private lemma m4_sq_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    a ^ 2 < b ^ 2 ∧ (1 - b) ^ 2 < (1 - a) ^ 2 := by constructor <;> nlinarith only [ha, hab, hb]

private lemma m4_barrier_ge {y y' : ℝ → ℝ} {B : ℝ} (h0 : B ≤ y 0)
    (hyc : ContinuousOn y (Ici 0)) (hyd : ∀ s ≥ 0, HasDerivWithinAt y (y' s) (Ici s) s)
    (hinc : ∀ s ≥ 0, y s < B → 0 ≤ y' s) : ∀ t ≥ 0, B ≤ y t := fun t ht ↦ by
  have h := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hyc.neg (fun s hs ↦ (hyd s hs).neg)
    (neg_le_neg h0) (fun s hs hgt ↦ by
      simp only [Pi.neg_apply] at hgt; exact neg_nonpos.mpr (hinc s hs (by linarith only [hgt])))
    t ht
  simp only [Pi.neg_apply] at h; linarith only [h]

private lemma m4_reach_ge_of_logistic {y y' : ℝ → ℝ} {B c : ℝ} (hc : 0 < c) (hy0 : 0 < y 0)
    (hB : B < 1) (hmem : ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 1) (hyc : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ≥ 0, y t < B → c * y t * (1 - y t) ≤ y' t) : ∃ T ≥ 0, B ≤ y T := by
  by_contra hnone; push Not at hnone
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_one_of_logistic_ge hc hy0 hmem hyc hyd
    fun t ht ↦ hle t ht (hnone t ht)) (1 - B) (sub_pos.mpr hB)
  have hd := hN (max N 0) (le_max_left _ _)
  rw [Real.dist_eq, abs_lt] at hd; linarith [hnone (max N 0) (le_max_right _ _)]

private lemma m4_reach_le_of_logistic {y y' : ℝ → ℝ} {B c : ℝ} (hc : 0 < c) (hy0 : y 0 < 1)
    (hB : 0 < B) (hmem : ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 1) (hyc : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ≥ 0, B < y t → y' t ≤ -c * y t * (1 - y t)) : ∃ T ≥ 0, y T ≤ B := by
  by_contra hnone; push Not at hnone
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_zero_of_logistic_le hc hy0 hmem hyc hyd
    fun t ht ↦ hle t ht (hnone t ht)) B hB
  have hd := hN (max N 0) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_lt] at hd; linarith [hnone (max N 0) (le_max_right _ _)]

private lemma m4_thresh_sq_rel {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    let z := 1 / (1 + Real.sqrt (γ / (3 * a)))
    γ * z ^ 2 = 3 * a * (1 - z) ^ 2 := by
  intro z; set s := Real.sqrt (γ / (3 * a))
  have hγ_eq : γ = 3 * a * s ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [(by positivity : 3 * a ≠ 0)]
  have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (γ / (3 * a))]
  change γ * (1 / (1 + s)) ^ 2 = 3 * a * (1 - 1 / (1 + s)) ^ 2
  rw [hγ_eq]; field_simp [h1s]; ring

private lemma m4_pos_of_factored {y g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hy0 : 0 < y 0)
    (hyc : ContinuousOn y (Ici 0)) (hgc : ContinuousOn g (Ici 0))
    (hyd : ∀ s ∈ Icc 0 t, HasDerivWithinAt y (y s * (1 - y s) * g s) (Ici s) s) : 0 < y t := by
  have hg' : ContinuousOn (fun s ↦ (1 - y s) * g s) (Icc 0 t) :=
    ((continuousOn_const.sub hyc).fun_mul hgc).mono Icc_subset_Ici_self
  exact pos_on_Icc_of_hasDerivWithinAt_mul ht (hyc.mono Icc_subset_Ici_self) hg'
    (fun s hs ↦ (hyd s (Ico_subset_Icc_self hs)).congr_deriv (by ring)) hy0 t ⟨ht, le_rfl⟩

private lemma m4_lt_one_of_factored {y g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hy1 : y 0 < 1)
    (hyc : ContinuousOn y (Ici 0)) (hgc : ContinuousOn g (Ici 0))
    (hyd : ∀ s ∈ Icc 0 t, HasDerivWithinAt y (y s * (1 - y s) * g s) (Ici s) s) : y t < 1 := by
  have hy1c : ContinuousOn (fun s ↦ 1 - y s) (Icc 0 t) :=
    (continuousOn_const.sub hyc).mono Icc_subset_Ici_self
  have hg' : ContinuousOn (fun s ↦ -(y s * g s)) (Icc 0 t) :=
    (hyc.fun_mul hgc).neg.mono Icc_subset_Ici_self
  have h := pos_on_Icc_of_hasDerivWithinAt_mul ht hy1c hg'
    (fun s hs ↦ ((hyd s (Ico_subset_Icc_self hs)).const_sub 1).congr_deriv (by ring))
    (sub_pos.mpr hy1) t ⟨ht, le_rfl⟩
  linarith

theorem model4_x_eq_zero {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hx0 : p₀.1 = 0)
    {t : ℝ} (ht : 0 ≤ t) : (sol t).1 = 0 :=
  local_x_eq_zero_of_factored (hsol.restrict_Icc ht) hx0 (m4_g₁_cont w γ).continuousOn
    (fun p _ ↦ m4_fst w γ p) t ⟨ht, le_rfl⟩

theorem model4_x_eq_one {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hx1 : p₀.1 = 1)
    {t : ℝ} (ht : 0 ≤ t) : (sol t).1 = 1 :=
  local_x_eq_one_of_factored (hsol.restrict_Icc ht) hx1 (m4_g₁_cont w γ).continuousOn
    (fun p _ ↦ m4_fst w γ p) t ⟨ht, le_rfl⟩

theorem model4_z_eq_zero {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hz0 : p₀.2 = 0)
    {t : ℝ} (ht : 0 ≤ t) : (sol t).2 = 0 :=
  local_z_eq_zero_of_factored (hsol.restrict_Icc ht) hz0 (m4_g₂_cont w γ).continuousOn
    (fun p _ ↦ m4_snd w γ p) t ⟨ht, le_rfl⟩

theorem model4_z_eq_one {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hz1 : p₀.2 = 1)
    {t : ℝ} (ht : 0 ≤ t) : (sol t).2 = 1 :=
  local_z_eq_one_of_factored (hsol.restrict_Icc ht) hz1 (m4_g₂_cont w γ).continuousOn
    (fun p _ ↦ m4_snd w γ p) t ⟨ht, le_rfl⟩

theorem model4_x_pos {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hx0 : 0 < p₀.1)
    {t : ℝ} (ht : 0 ≤ t) : 0 < (sol t).1 :=
  m4_pos_of_factored ht (by rwa [hsol.apply_zero]) (m4_fst_cont hsol)
    ((m4_g₁_cont w γ).comp_continuousOn hsol.continuousOn)
    fun s hs ↦ (m4_fst_deriv hsol hs.1).congr_deriv (m4_fst w γ (sol s))

theorem model4_x_lt_one {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hx1 : p₀.1 < 1)
    {t : ℝ} (ht : 0 ≤ t) : (sol t).1 < 1 :=
  m4_lt_one_of_factored ht (by rwa [hsol.apply_zero]) (m4_fst_cont hsol)
    ((m4_g₁_cont w γ).comp_continuousOn hsol.continuousOn)
    fun s hs ↦ (m4_fst_deriv hsol hs.1).congr_deriv (m4_fst w γ (sol s))

theorem model4_z_pos {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hz0 : 0 < p₀.2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < (sol t).2 :=
  m4_pos_of_factored ht (by rwa [hsol.apply_zero]) (m4_snd_cont hsol)
    ((m4_g₂_cont w γ).comp_continuousOn hsol.continuousOn)
    fun s hs ↦ (m4_snd_deriv hsol hs.1).congr_deriv (m4_snd w γ (sol s))

theorem model4_z_lt_one {w γ : ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) (hz1 : p₀.2 < 1)
    {t : ℝ} (ht : 0 ≤ t) : (sol t).2 < 1 :=
  m4_lt_one_of_factored ht (by rwa [hsol.apply_zero]) (m4_snd_cont hsol)
    ((m4_g₂_cont w γ).comp_continuousOn hsol.continuousOn)
    fun s hs ↦ (m4_snd_deriv hsol hs.1).congr_deriv (m4_snd w γ (sol s))

theorem model4_edge_signs (w γ : ℝ) :
    (∀ {z : ℝ}, -1 < w → 0 < z → z < 1 →
      (model4Reg w γ (0, z)).1 = 0 ∧ 0 < (model4Reg w γ (0, z)).2) ∧
    (∀ {x : ℝ}, 0 < γ → 0 < x → x < 1 →
      (model4Reg w γ (x, 1)).2 = 0 ∧ 0 < (model4Reg w γ (x, 1)).1) := by
  refine ⟨fun {z} hw hz0 hz1 ↦ ⟨by simp [model4Reg_apply], ?_⟩,
    fun {x} hγ hx0 hx1 ↦ ⟨by simp [model4Reg_apply], ?_⟩⟩
  · have h1z : 0 < 1 - z := sub_pos.mpr hz1; have hw1 : 0 < 1 + w := by linarith
    rw [model4Reg_apply]; dsimp only
    simp only [sub_zero, mul_one, mul_zero, zero_mul, zero_div]; positivity
  · rw [model4Reg_apply]; dsimp only; nlinarith only [mul_pos (mul_pos hx0 (sub_pos.mpr hx1)) hγ]

theorem model4_w_zero_signs {γ x z : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    0 < (model4Reg 0 γ (x, z)).1 ∧
    (0 < (model4Reg 0 γ (x, z)).2 ↔ z < 1 / (1 + Real.sqrt (γ / 3) * Real.sqrt x)) ∧
    ((model4Reg 0 γ (x, z)).2 < 0 ↔ 1 / (1 + Real.sqrt (γ / 3) * Real.sqrt x) < z) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1; have h1z : 0 < 1 - z := sub_pos.mpr hz1
  let k := Real.sqrt (γ / 3) * Real.sqrt x
  have hk_pos : 0 < k := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hx0)
  have hk_sq : k ^ 2 = γ * x / 3 := by
    dsimp [k]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx0.le]; ring
  have hfac : (1 - z) ^ 2 - γ * x * z ^ 2 / 3 = ((1 - z) + k * z) * (1 + k) * (1 / (1 + k) - z) :=
    by rw [show γ * x * z ^ 2 / 3 = k ^ 2 * z ^ 2 by rw [hk_sq]; ring]
       field_simp [(by positivity : 1 + k ≠ 0)]; ring
  have hpre : 0 < (3 / 2) * z * (1 - z) * (((1 - z) + k * z) * (1 + k)) := by positivity
  have hid : (model4Reg 0 γ (x, z)).2 =
      ((3 / 2) * z * (1 - z) * (((1 - z) + k * z) * (1 + k))) * (1 / (1 + k) - z) := by
    rw [model4Reg_apply]; dsimp only; rw [zero_mul, add_zero, one_mul, hfac]; ring
  refine ⟨by rw [model4Reg_apply]; dsimp only; positivity,
    by rw [hid, mul_pos_iff_of_pos_left hpre, sub_pos],
    by rw [hid, mul_neg_iff]
       simp only [hpre, not_lt_of_gt hpre, true_and, false_and, or_false, sub_neg]; rfl⟩

theorem model4_w_neg_one_signs {γ x z : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    (0 < (model4Reg (-1) γ (x, z)).1 ↔ model4Z₄ γ < z) ∧
    ((model4Reg (-1) γ (x, z)).2 < 0 ↔ model4Z₄ γ < z) ∧
    ((model4Reg (-1) γ (x, z)).1 < 0 ↔ z < model4Z₄ γ) ∧
    (0 < (model4Reg (-1) γ (x, z)).2 ↔ z < model4Z₄ γ) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1; have h1z : 0 < 1 - z := sub_pos.mpr hz1
  let F := (Real.sqrt γ + Real.sqrt 3) * (Real.sqrt γ * z + Real.sqrt 3 * (1 - z))
  have hF : 0 < F := by
    have hm := lt_min (Real.sqrt_pos.mpr hγ) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    have h1 := min_le_left (Real.sqrt γ) (Real.sqrt 3)
    have h2 := min_le_right (Real.sqrt γ) (Real.sqrt 3)
    exact mul_pos (by positivity) (by nlinarith only [hm, h1, h2, hz0, h1z])
  have hpx : 0 < x * (1 - x) * F := by positivity
  have hpz : 0 < (1 / 2 : ℝ) * x * z * (1 - z) * F := by positivity
  have h1 : (model4Reg (-1) γ (x, z)).1 = (x * (1 - x) * F) * (z - model4Z₄ γ) := by
    rw [model4Reg_apply]; dsimp only
    rw [show x * (1 - x) * (3 * (-1) * (1 - z) ^ 2 + γ * z ^ 2) =
      x * (1 - x) * (γ * z ^ 2 - 3 * (1 - z) ^ 2) by ring, model4Z₄_poly_factor hγ z]
    dsimp [F]; ring
  have h2 : (model4Reg (-1) γ (x, z)).2 =
      ((1 / 2 : ℝ) * x * z * (1 - z) * F) * (model4Z₄ γ - z) := by
    rw [model4Reg_apply]; dsimp only
    rw [show (3 / 2) * z * (1 - z) * ((1 + -1 * (1 - x)) * (1 - z) ^ 2 - γ * x * z ^ 2 / 3) =
      -((1 / 2 : ℝ) * x * z * (1 - z) * (γ * z ^ 2 - 3 * (1 - z) ^ 2)) by ring,
      model4Z₄_poly_factor hγ z]
    dsimp [F]; ring
  refine ⟨by rw [h1, mul_pos_iff_of_pos_left hpx, sub_pos], ?_, ?_,
    by rw [h2, mul_pos_iff_of_pos_left hpz, sub_pos]⟩
  · rw [h2, mul_neg_iff]
    simp only [hpz, not_lt_of_gt hpz, true_and, false_and, or_false, sub_neg]
  · rw [h1, mul_neg_iff]
    simp only [hpx, not_lt_of_gt hpx, true_and, false_and, or_false, sub_neg]

/-! ### 2. Global Attraction to `D₄` for `w > -1`, `γ > 0` -/

private lemma m4_d4_err_eq {w γ : ℝ} (hγ : 0 < γ) (x z : ℝ) :
    (model4Reg w γ (x, z)).2 = (3 / 2) * z * (1 - z) *
      (-(1 / 3) * (Real.sqrt γ + Real.sqrt 3) * (Real.sqrt γ * z + Real.sqrt 3 * (1 - z)) *
        (z - model4Z₄ γ) + (1 - x) * (w * (1 - z) ^ 2 + γ * z ^ 2 / 3)) := by
  rw [model4Reg_apply]; dsimp only
  rw [show (1 + w * (1 - x)) * (1 - z) ^ 2 - γ * x * z ^ 2 / 3 =
    -(1 / 3) * (γ * z ^ 2 - 3 * (1 - z) ^ 2) + (1 - x) * (w * (1 - z) ^ 2 + γ * z ^ 2 / 3)
    by ring, model4Z₄_poly_factor hγ z]; ring

private lemma m4_d4_z_lower {w γ α θ z_low : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hαθ : 1 - θ = α) (h1w : α ≤ 1 + w) (hz1 : z_low < 1)
    (hsq_rel : γ * z_low ^ 2 = 3 * θ * (1 - z_low) ^ 2)
    {p : ℝ × ℝ} (hx0 : 0 ≤ p.1) (hx1 : p.1 ≤ 1) (hz0 : 0 ≤ p.2) (hpz : p.2 ≤ z_low) :
    ((3 / 2) * α * (1 - z_low) ^ 2) * p.2 * (1 - p.2) ≤ (model4Reg w γ p).2 := by
  obtain ⟨hz_sq, h1z_sq⟩ := m4_sq_mono hz0 hpz hz1.le
  have ht1 := mul_le_mul_of_nonneg_left (mul_le_mul h1w h1z_sq (sq_nonneg _)
    (by linarith only [hα, h1w])) (by linarith only [hx1] : 0 ≤ 1 - p.1)
  have h3 : γ * p.2 ^ 2 / 3 ≤ θ * (1 - z_low) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hz_sq hγ.le, hsq_rel]
  have hθa : θ * (1 - z_low) ^ 2 + α * (1 - z_low) ^ 2 = (1 - z_low) ^ 2 := by rw [← hαθ]; ring
  have ht2 := mul_le_mul_of_nonneg_left (show α * (1 - z_low) ^ 2 ≤
    (1 - p.2) ^ 2 - γ * p.2 ^ 2 / 3 by linarith only [h1z_sq, h3, hθa]) hx0
  have hid : (1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3 =
      (1 - p.1) * ((1 + w) * (1 - p.2) ^ 2) + p.1 * ((1 - p.2) ^ 2 - γ * p.2 ^ 2 / 3) := by ring
  rw [model4Reg_apply, show ((3 / 2) * α * (1 - z_low) ^ 2) * p.2 * (1 - p.2) =
    (3 / 2) * p.2 * (1 - p.2) * ((1 - p.1) * (α * (1 - z_low) ^ 2) +
      p.1 * (α * (1 - z_low) ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hid, ht1, ht2])
    (mul_nonneg (mul_nonneg (by norm_num) hz0) (by linarith only [hpz, hz1]))

theorem model4_tendsto_D₄_of_w_gt_neg_one {w γ : ℝ} (hw : -1 < w) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hx0 : 0 < p₀.1) (hx1 : p₀.1 ≤ 1) (hz0 : 0 < p₀.2) (hz1 : p₀.2 < 1)
    {sol : ℝ → ℝ × ℝ} (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 (model4D₄ γ)) := by
  have hsq := m4_unitSquare_coords hsol (mem_unitSquare_iff.mpr ⟨hx0.le, hx1, hz0.le, hz1.le⟩)
  let α := (1 + min w 0) / 2; let θ := 1 - α; let z₄ := model4Z₄ γ
  have hα_pos : 0 < α := by dsimp [α]; linarith [lt_min hw (by norm_num : (-1 : ℝ) < 0)]
  have hθ_pos : 0 < θ := by dsimp [θ, α]; linarith [min_le_right w 0]
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  let z_low := 1 / (1 + Real.sqrt (γ / (3 * θ)))
  have hz_low_pos : 0 < z_low := div_pos one_pos (by linarith [Real.sqrt_nonneg (γ / (3 * θ))])
  have hz_low_lt : z_low < z₄ := by
    dsimp [z₄, z_low]; rw [model4Z₄_apply]
    have hlt := Real.sqrt_lt_sqrt (by positivity) (show γ / 3 < γ / (3 * θ) by
      rw [div_lt_div_iff_of_pos_left hγ (by positivity) (by positivity)]; nlinarith only [hθ_lt])
    exact one_div_lt_one_div_of_lt (by linarith [Real.sqrt_nonneg (γ / 3)]) (by linarith)
  have hz_low_lt1 : z_low < 1 := hz_low_lt.trans (model4Z₄_lt_one hγ)
  have hz_low_sq : γ * z_low ^ 2 = 3 * θ * (1 - z_low) ^ 2 := m4_thresh_sq_rel hγ hθ_pos
  let c_z := (3 / 2) * α * (1 - z_low) ^ 2
  have hc_z : 0 < c_z := mul_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr hz_low_lt1))
  have hmin_ge_z : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → 0 ≤ p.2 → p.2 ≤ z_low →
      c_z * p.2 * (1 - p.2) ≤ (model4Reg w γ p).2 := fun p hx0' hx1' hz0' hpz ↦
    m4_d4_z_lower hγ hα_pos (by dsimp [θ]; ring) (by dsimp [α]; linarith [min_le_left w 0])
      hz_low_lt1 hz_low_sq hx0' hx1' hz0' hpz
  obtain ⟨T₀, hT₀, hzT₀⟩ := m4_reach_ge_of_logistic hc_z (by rwa [hsol.apply_zero]) hz_low_lt1
    (fun t ht ↦ ⟨(hsq t ht).2.2.1, (hsq t ht).2.2.2⟩) (m4_snd_cont hsol)
    (fun t ht ↦ m4_snd_deriv hsol ht)
    (fun t ht hlt ↦ hmin_ge_z _ (hsq t ht).1 (hsq t ht).2.1 (hsq t ht).2.2.1 hlt.le)
  have hsh0 := hsol.shift hT₀
  have hstay_z : ∀ t ≥ T₀, z_low ≤ (sol t).2 := fun t ht ↦ by
    have hb := m4_barrier_ge (by simpa only [zero_add] using hzT₀) (m4_snd_cont hsh0)
      (fun s hs ↦ m4_snd_deriv hsh0 hs) fun s hs hlt ↦ by
        have hst := hsq (s + T₀) (add_nonneg hs hT₀)
        exact (mul_nonneg (mul_nonneg hc_z.le hst.2.2.1) (by linarith [hst.2.2.2])).trans
          (hmin_ge_z _ hst.1 hst.2.1 hst.2.2.1 hlt.le)
    simpa only [sub_add_cancel] using hb (t - T₀) (sub_nonneg.mpr ht)
  let c_x := 3 * α * (1 - z_low) ^ 2
  have hc_x : 0 < c_x := mul_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr hz_low_lt1))
  have hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 1) := by
    rw [← m4_tendsto_shift_iff T₀]
    refine tendsto_one_of_logistic_ge hc_x
      (by simpa only [zero_add] using model4_x_pos hsol hx0 hT₀)
      (fun s hs ↦ ⟨(hsq _ (add_nonneg hs hT₀)).1, (hsq _ (add_nonneg hs hT₀)).2.1⟩)
      (m4_fst_cont hsh0) (fun s hs ↦ m4_fst_deriv hsh0 hs) fun s hs ↦ ?_
    have hst := hsq (s + T₀) (add_nonneg hs hT₀)
    obtain ⟨hz_sq, h1z_sq⟩ :=
      m4_sq_mono hz_low_pos.le (hstay_z _ (by linarith only [hs])) hst.2.2.2
    have hm1 :=
      mul_le_mul_of_nonpos_left h1z_sq (by linarith [min_le_right w 0] : 3 * min w 0 ≤ 0)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith [min_le_left w 0] : 3 * min w 0 ≤ 3 * w)
      (sq_nonneg (1 - (sol (s + T₀)).2))
    have ht2 : 3 * θ * (1 - z_low) ^ 2 ≤ γ * (sol (s + T₀)).2 ^ 2 :=
      by linarith only [hz_low_sq, mul_le_mul_of_nonneg_left hz_sq hγ.le]
    have hid : 3 * (min w 0 + θ) * (1 - z_low) ^ 2 = c_x := by dsimp [c_x, θ, α]; ring
    rw [model4Reg_apply, show c_x * (sol (s + T₀)).1 * (1 - (sol (s + T₀)).1) =
      (sol (s + T₀)).1 * (1 - (sol (s + T₀)).1) * c_x by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm1, hm2, ht2, hid])
      (mul_nonneg hst.1 (by linarith [hst.2.1]))
  let hi := (1 + z₄) / 2
  have hhi_gt : z₄ < hi := by dsimp [hi]; linarith [model4Z₄_lt_one hγ]
  have hhi_lt : hi < 1 := by dsimp [hi]; linarith [model4Z₄_lt_one hγ]
  let c₀ := (1 / 3) * (Real.sqrt γ + Real.sqrt 3) * min (Real.sqrt γ) (Real.sqrt 3)
  have hc₀ : 0 < c₀ := by
    have := lt_min (Real.sqrt_pos.mpr hγ) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    dsimp [c₀]; positivity
  let A := |w| + γ / 3 + 1; have hA : 0 < A := by positivity
  have hκ_ge : ∀ z ∈ Icc (0 : ℝ) 1, c₀ ≤ (1 / 3) * (Real.sqrt γ + Real.sqrt 3) *
      (Real.sqrt γ * z + Real.sqrt 3 * (1 - z)) := fun z hz ↦ by
    have hml := min_le_left (Real.sqrt γ) (Real.sqrt 3)
    have hmr := min_le_right (Real.sqrt γ) (Real.sqrt 3)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hml, hmr, hz.1, hz.2]) (by positivity)
  have hrem_bd : ∀ z ∈ Icc (0 : ℝ) 1, |w * (1 - z) ^ 2 + γ * z ^ 2 / 3| ≤ A := fun z hz ↦ by
    have h1 : (1 - z) ^ 2 ≤ 1 := by simpa using (m4_sq_mono le_rfl hz.1 hz.2).2
    have h2 : z ^ 2 ≤ 1 := by simpa using (m4_sq_mono hz.1 hz.2 le_rfl).1
    calc |w * (1 - z) ^ 2 + γ * z ^ 2 / 3|
        ≤ |w| * (1 - z) ^ 2 + γ * z ^ 2 / 3 := (abs_add_le _ _).trans_eq <| by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (1 - z)), abs_of_nonneg
            (div_nonneg (mul_nonneg hγ.le (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 3))]
      _ ≤ |w| * 1 + γ * 1 / 3 := by gcongr
      _ ≤ A := by dsimp [A]; linarith only
  let δ₁ := c₀ * (hi - z₄) / (2 * A)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_lim δ₁ (by positivity)
  let T₁ := max (max N₁ 0) T₀; have hT₁ : 0 ≤ T₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hT₀₁ : T₀ ≤ T₁ := le_max_right _ _
  have hz_hi_le : ∀ t ≥ T₁, hi ≤ (sol t).2 →
      (model4Reg w γ (sol t)).2 ≤ -((3 / 4) * c₀ * (hi - z₄)) * (sol t).2 * (1 - (sol t).2) := by
    intro t ht hzhi; have hst := hsq t (hT₁.trans ht)
    have h1x_sm : 1 - (sol t).1 ≤ δ₁ := by
      have hd := hN₁ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
      rw [Real.dist_eq, abs_sub_comm] at hd; exact (le_abs_self _).trans hd.le
    have hκ := hκ_ge _ ⟨hst.2.2.1, hst.2.2.2⟩
    have ht1 := mul_le_mul hκ (by linarith only [hzhi] : hi - z₄ ≤ (sol t).2 - z₄)
      (by linarith only [hhi_gt] : 0 ≤ hi - z₄) (hc₀.le.trans hκ)
    have ht2 := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hrem_bd _ ⟨hst.2.2.1,
      hst.2.2.2⟩)) (by linarith [hst.2.1])).trans (mul_le_mul_of_nonneg_right h1x_sm hA.le)
    have hδA : δ₁ * A = c₀ * (hi - z₄) / 2 := by dsimp [δ₁]; field_simp [hA.ne']
    rw [m4_d4_err_eq hγ, show -((3 / 4) * c₀ * (hi - z₄)) * (sol t).2 * (1 - (sol t).2) =
      (3 / 2) * (sol t).2 * (1 - (sol t).2) * (-(c₀ * (hi - z₄) / 2)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, hδA])
      (mul_nonneg (mul_nonneg (by norm_num) hst.2.2.1) (by linarith [hst.2.2.2]))
  have hsh1 := hsol.shift hT₁
  obtain ⟨s₂, _, hzs₂⟩ := m4_reach_le_of_logistic (B := hi) (c := (3 / 4) * c₀ * (hi - z₄))
    (by positivity) (by simpa only [zero_add] using model4_z_lt_one hsol hz1 hT₁)
    ((model4Z₄_pos γ).trans hhi_gt)
    (fun s hs ↦ ⟨(hsq _ (add_nonneg hs hT₁)).2.2.1, (hsq _ (add_nonneg hs hT₁)).2.2.2⟩)
    (m4_snd_cont hsh1) (fun s hs ↦ m4_snd_deriv hsh1 hs)
    (fun s hs hgt ↦ hz_hi_le _ (by linarith only [hs]) hgt.le)
  let T₂ := s₂ + T₁; have hT₁₂ : T₁ ≤ T₂ := by linarith
  have hT₂ : 0 ≤ T₂ := hT₁.trans hT₁₂; have hsh2 := hsol.shift hT₂
  have hstay_hi : ∀ t ≥ T₂, (sol t).2 ≤ hi := fun t ht ↦ by
    have hb := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (m4_snd_cont hsh2)
      (fun s hs ↦ m4_snd_deriv hsh2 hs) (by simpa only [zero_add] using hzs₂) fun s hs hgt ↦ by
        have hst := hsq (s + T₂) (add_nonneg hs hT₂)
        have hnn : 0 ≤ ((3 / 4) * c₀ * (hi - z₄)) * (sol (s + T₂)).2 * (1 - (sol (s + T₂)).2) :=
          mul_nonneg (mul_nonneg (by positivity) hst.2.2.1) (by linarith only [hst.2.2.2])
        exact (hz_hi_le _ (hT₁₂.trans (le_add_of_nonneg_left hs)) hgt.le).trans (by linarith)
    simpa only [sub_add_cancel] using hb (t - T₂) (sub_nonneg.mpr ht)
  let m := z_low * (1 - hi); have hm : 0 < m := mul_pos hz_low_pos (by linarith)
  have hV_lim : Tendsto (fun s ↦ ((sol (s + T₂)).2 - z₄) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add_tendsto_zero
      (V' := fun s ↦ 2 * ((sol (s + T₂)).2 - z₄) * (model4Reg w γ (sol (s + T₂))).2)
      (e := fun s ↦ 3 * A * (1 - (sol (s + T₂)).1)) (μ := 3 * m * c₀)
      (by positivity) (fun _ _ ↦ sq_nonneg _) (((m4_snd_cont hsh2).sub continuousOn_const).pow 2)
      (fun s hs ↦ by
        have hd := (m4_snd_deriv hsh2 hs).sub_const z₄
        simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring))
      (fun s hs ↦ ?_) (by simpa only [Function.comp_def, id_eq, sub_self, mul_zero] using
        (tendsto_const_nhds (x := 3 * A)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (hx_lim.comp (tendsto_id.atTop_add tendsto_const_nhds))))
    have hst := hsq (s + T₂) (add_nonneg hs hT₂)
    have h1z_nn : 0 ≤ 1 - (sol (s + T₂)).2 := by linarith only [hst.2.2.2]
    have h1z_ge : 1 - hi ≤ 1 - (sol (s + T₂)).2 :=
      by linarith only [hstay_hi _ (le_add_of_nonneg_left hs)]
    have hm_le := mul_le_mul (hstay_z _ (hT₀₁.trans (hT₁₂.trans (le_add_of_nonneg_left hs))))
      h1z_ge (by linarith only [hhi_lt]) hst.2.2.1
    have hκ_prod := mul_le_mul hm_le (hκ_ge _ ⟨hst.2.2.1, hst.2.2.2⟩) hc₀.le
      (mul_nonneg hst.2.2.1 h1z_nn)
    have hm_neg : -3 * ((sol (s + T₂)).2 * (1 - (sol (s + T₂)).2) *
        ((1 / 3) * (Real.sqrt γ + Real.sqrt 3) *
          (Real.sqrt γ * (sol (s + T₂)).2 + Real.sqrt 3 * (1 - (sol (s + T₂)).2)))) ≤
        -(3 * m * c₀) := by dsimp only [m]; linarith only [hκ_prod]
    have hzz : (sol (s + T₂)).2 * (1 - (sol (s + T₂)).2) ≤ 1 := by
      nlinarith only [hst.2.2.1, hst.2.2.2]
    have hd1 : |(sol (s + T₂)).2 - z₄| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hst.2.2.1, hhi_lt, hhi_gt], by linarith only [hst.2.2.2, model4Z₄_pos γ]⟩
    have hlin : |((sol (s + T₂)).2 - z₄) * (sol (s + T₂)).2 * (1 - (sol (s + T₂)).2)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hst.2.2.1, abs_of_nonneg h1z_nn]
      nlinarith only [hd1, hzz, abs_nonneg ((sol (s + T₂)).2 - z₄)]
    have herr_prod : ((sol (s + T₂)).2 - z₄) * (sol (s + T₂)).2 * (1 - (sol (s + T₂)).2) *
        (w * (1 - (sol (s + T₂)).2) ^ 2 + γ * (sol (s + T₂)).2 ^ 2 / 3) ≤ A :=
      (le_abs_self _).trans <| by
        rw [abs_mul, ← one_mul A]
        exact mul_le_mul hlin (hrem_bd _ ⟨hst.2.2.1, hst.2.2.2⟩) (abs_nonneg _) zero_le_one
    have hid : 2 * ((sol (s + T₂)).2 - z₄) * (model4Reg w γ (sol (s + T₂))).2 =
        -3 * ((sol (s + T₂)).2 * (1 - (sol (s + T₂)).2) * ((1 / 3) * (Real.sqrt γ + Real.sqrt 3) *
          (Real.sqrt γ * (sol (s + T₂)).2 + Real.sqrt 3 * (1 - (sol (s + T₂)).2)))) *
          ((sol (s + T₂)).2 - z₄) ^ 2 +
        3 * (1 - (sol (s + T₂)).1) * (((sol (s + T₂)).2 - z₄) * (sol (s + T₂)).2 *
          (1 - (sol (s + T₂)).2) * (w * (1 - (sol (s + T₂)).2) ^ 2 +
            γ * (sol (s + T₂)).2 ^ 2 / 3)) := by rw [m4_d4_err_eq hγ]; ring
    linarith only [hid, mul_le_mul_of_nonneg_right hm_neg (sq_nonneg ((sol (s + T₂)).2 - z₄)),
      mul_le_mul_of_nonneg_left herr_prod (by linarith only [hst.2.1] :
        0 ≤ 3 * (1 - (sol (s + T₂)).1))]
  rw [model4D₄_apply]
  exact hx_lim.prodMk_nhds ((m4_tendsto_shift_iff T₂).mp (m4_tendsto_of_sq_sub_zero hV_lim))

theorem model4_D₄_isGloballyAsymptoticallyStableIn {w γ : ℝ} (hw : -1 < w) (hγ : 0 < γ) :
    ODE.IsGloballyAsymptoticallyStableIn (model4Reg w γ)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1} (model4D₄ γ) := by
  rw [ODE.isGloballyAsymptoticallyStableIn_iff]
  refine ⟨by simp [model4Z₄_pos γ, model4Z₄_lt_one hγ],
    (model4_D₄_isLocallyAsymptoticallyStable hw hγ).isLyapunovStable, fun sol hsol h0 ↦
      model4_tendsto_D₄_of_w_gt_neg_one hw hγ h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 hsol⟩

/-! ### 3. Global Attraction to `D₀` for `w < -1`, `γ > 0` -/

theorem model4_tendsto_D₀_of_w_lt_neg_one {w γ : ℝ} (hw : w < -1) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hx0 : 0 ≤ p₀.1) (hx1 : p₀.1 < 1) (hz0 : 0 ≤ p₀.2) (hz1 : p₀.2 < 1)
    {sol : ℝ → ℝ × ℝ} (hsol : ODE.IsGlobalForwardODESol (model4Reg w γ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 model4D₀) := by
  have hw_neg : 0 < -w := by linarith
  have hsq := m4_unitSquare_coords hsol (mem_unitSquare_iff.mpr ⟨hx0, hx1.le, hz0, hz1.le⟩)
  let z₄ := model4Z₄ γ; have hz4_pos := model4Z₄_pos γ
  let zturn := 1 / (1 + Real.sqrt (γ / (3 * (-w))))
  have hzturn_gt : z₄ < zturn := by
    dsimp [z₄, zturn]; rw [model4Z₄_apply]
    have hlt := Real.sqrt_lt_sqrt (by positivity) (show γ / (3 * (-w)) < γ / 3 by
      rw [div_lt_div_iff_of_pos_left hγ (by positivity) (by positivity)]; linarith)
    exact one_div_lt_one_div_of_lt (by linarith [Real.sqrt_nonneg (γ / (3 * (-w)))]) (by linarith)
  have hzturn_lt : zturn < 1 := by
    dsimp [zturn]; have := Real.sqrt_pos.mpr (by positivity : 0 < γ / (3 * (-w)))
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hzturn_sq : γ * zturn ^ 2 = 3 * (-w) * (1 - zturn) ^ 2 := m4_thresh_sq_rel hγ hw_neg
  let zmid := (z₄ + zturn) / 2
  have hzmid_gt : z₄ < zmid := by dsimp [zmid]; linarith
  have hzmid_lt : zmid < zturn := by dsimp [zmid]; linarith
  have hzmid_pos : 0 < zmid := hz4_pos.trans hzmid_gt
  have hzmid_lt1 : zmid < 1 := hzmid_lt.trans hzturn_lt
  let c_x := -(3 * w * (1 - zmid) ^ 2 + γ * zmid ^ 2)
  have hc_x : 0 < c_x := by
    obtain ⟨h1, h2⟩ := m4_sq_lt hzmid_pos.le hzmid_lt hzturn_lt.le
    dsimp [c_x]; linarith only [mul_lt_mul_of_neg_left h2 (by linarith : 3 * w < 0),
      mul_lt_mul_of_pos_left h1 hγ, hzturn_sq]
  let zmax := max p₀.2 zmid; have hzmax_lt1 : zmax < 1 := max_lt hz1 hzmid_lt1
  have hz_nonpos : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → zmid ≤ p.2 → p.2 ≤ 1 →
      (model4Reg w γ p).2 ≤ 0 := fun p hx0' _ hpz hp1 ↦ by
    obtain ⟨h1, h2⟩ := m4_sq_lt hz4_pos.le (hzmid_gt.trans_le hpz) hp1
    have hq_pos : 0 < γ * p.2 ^ 2 - 3 * (1 - p.2) ^ 2 :=
      by linarith only [model4Z₄_sq_rel hγ, mul_lt_mul_of_pos_left h1 hγ, h2]
    have ht1 : (1 + w) * (1 - p.1) * (1 - p.2) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have ht2 : 0 ≤ p.1 * (γ * p.2 ^ 2 - 3 * (1 - p.2) ^ 2) / 3 :=
      div_nonneg (mul_nonneg hx0' hq_pos.le) (by norm_num)
    rw [model4Reg_apply, show (1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - γ * p.1 * p.2 ^ 2 / 3 =
      (1 + w) * (1 - p.1) * (1 - p.2) ^ 2 - p.1 * (γ * p.2 ^ 2 - 3 * (1 - p.2) ^ 2) / 3 by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [hzmid_pos, hpz])) (by linarith only [hp1])) (by linarith only [ht1, ht2])
  have hz_le_max : ∀ t ≥ 0, (sol t).2 ≤ zmax := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (m4_snd_cont hsol) (fun s hs ↦ m4_snd_deriv hsol hs)
    (by rw [hsol.apply_zero]; exact le_max_left _ _)
    fun s hs hgt ↦ hz_nonpos _ (hsq s hs).1 (hsq s hs).2.1
      ((le_max_right _ _).trans hgt.le) (hsq s hs).2.2.2
  let c₁ := -(1 + w) * (1 - zmax) ^ 2; let c₂ := (γ * zmid ^ 2 - 3 * (1 - zmid) ^ 2) / 3
  have hc₁ : 0 < c₁ := mul_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hzmax_lt1))
  have hc₂ : 0 < c₂ := by
    obtain ⟨h1, h2⟩ := m4_sq_lt hz4_pos.le hzmid_gt hzmid_lt1.le
    dsimp [c₂]; linarith only [model4Z₄_sq_rel hγ, mul_lt_mul_of_pos_left h1 hγ, h2]
  let c_z := (3 / 2) * min c₁ c₂
  obtain ⟨T₀, hT₀, hzT₀⟩ := m4_reach_le_of_logistic (B := zmid) (c := c_z)
    (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) (lt_min hc₁ hc₂))
    (by rwa [hsol.apply_zero]) hzmid_pos (fun t ht ↦ ⟨(hsq t ht).2.2.1, (hsq t ht).2.2.2⟩)
    (m4_snd_cont hsol) (fun t ht ↦ m4_snd_deriv hsol ht) fun t ht hgt ↦ by
      have hst := hsq t ht
      obtain ⟨h1, h2⟩ := m4_sq_mono hzmid_pos.le hgt.le hst.2.2.2
      have h1z_sq := (m4_sq_mono hst.2.2.1 (hz_le_max t ht) hzmax_lt1.le).2
      have hq_ge : 3 * c₂ ≤ γ * (sol t).2 ^ 2 - 3 * (1 - (sol t).2) ^ 2 :=
        by dsimp [c₂]; linarith only [mul_le_mul_of_nonneg_left h1 hγ.le, h2]
      have ht1 : (1 + w) * (1 - (sol t).1) * (1 - (sol t).2) ^ 2 ≤ -(c₁ * (1 - (sol t).1)) := by
        dsimp [c₁]
        linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left h1z_sq
          (by linarith : 1 + w ≤ 0)) (by linarith [hst.2.1] : 0 ≤ 1 - (sol t).1)]
      have ht2 : (sol t).1 * c₂ ≤ (sol t).1 * (γ * (sol t).2 ^ 2 - 3 * (1 - (sol t).2) ^ 2) / 3 :=
        by rw [show (sol t).1 * c₂ = (sol t).1 * (3 * c₂) / 3 by ring]
           exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_ge hst.1) (by norm_num)
      have hl := min_le_left c₁ c₂; have hr := min_le_right c₁ c₂
      have hconv : min c₁ c₂ ≤ c₁ * (1 - (sol t).1) + (sol t).1 * c₂ :=
        by nlinarith only [hl, hr, hst.1, hst.2.1]
      have hid : (1 + w * (1 - (sol t).1)) * (1 - (sol t).2) ^ 2 -
          γ * (sol t).1 * (sol t).2 ^ 2 / 3 = (1 + w) * (1 - (sol t).1) * (1 - (sol t).2) ^ 2 -
          (sol t).1 * (γ * (sol t).2 ^ 2 - 3 * (1 - (sol t).2) ^ 2) / 3 := by ring
      rw [model4Reg_apply, show -c_z * (sol t).2 * (1 - (sol t).2) =
        (3 / 2) * (sol t).2 * (1 - (sol t).2) * (-(min c₁ c₂)) by dsimp [c_z]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hid, ht1, ht2, hconv])
        (mul_nonneg (mul_nonneg (by norm_num) hst.2.2.1) (by linarith only [hst.2.2.2]))
  have hsh := hsol.shift hT₀
  have hstay_z : ∀ t ≥ T₀, (sol t).2 ≤ zmid := fun t ht ↦ by
    have hb := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (m4_snd_cont hsh)
      (fun s hs ↦ m4_snd_deriv hsh hs) (by simpa only [zero_add] using hzT₀)
      fun s hs hgt ↦ hz_nonpos _ (hsq _ (add_nonneg hs hT₀)).1
        (hsq _ (add_nonneg hs hT₀)).2.1 hgt.le (hsq _ (add_nonneg hs hT₀)).2.2.2
    simpa only [sub_add_cancel] using hb (t - T₀) (sub_nonneg.mpr ht)
  have hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 0) := by
    rw [← m4_tendsto_shift_iff T₀]
    refine tendsto_zero_of_logistic_le hc_x
      (by simpa only [zero_add] using model4_x_lt_one hsol hx1 hT₀)
      (fun s hs ↦ ⟨(hsq _ (add_nonneg hs hT₀)).1, (hsq _ (add_nonneg hs hT₀)).2.1⟩)
      (m4_fst_cont hsh) (fun s hs ↦ m4_fst_deriv hsh hs) fun s hs ↦ ?_
    have hst := hsq (s + T₀) (add_nonneg hs hT₀)
    obtain ⟨h1, h2⟩ := m4_sq_mono hst.2.2.1 (hstay_z _ (by linarith only [hs])) hzmid_lt1.le
    have hbr : 3 * w * (1 - (sol (s + T₀)).2) ^ 2 + γ * (sol (s + T₀)).2 ^ 2 ≤ -c_x := by
      dsimp [c_x]
      linarith only [mul_le_mul_of_nonpos_left h2 (by linarith : 3 * w ≤ 0),
        mul_le_mul_of_nonneg_left h1 hγ.le]
    rw [model4Reg_apply, show -c_x * (sol (s + T₀)).1 * (1 - (sol (s + T₀)).1) =
      (sol (s + T₀)).1 * (1 - (sol (s + T₀)).1) * (-c_x) by ring]
    exact mul_le_mul_of_nonneg_left hbr (mul_nonneg hst.1 (by linarith [hst.2.1]))
  let c_z' := -(3 / 2) * (1 + w) * (1 - zmid) ^ 2; let B := (3 / 2) * (|w| + γ / 3)
  have herr_lim : Tendsto (fun s ↦ B * (sol (s + T₀)).1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (tendsto_const_nhds (x := B)).mul
      (hx_lim.comp (tendsto_id.atTop_add tendsto_const_nhds))
  have hz_lim : Tendsto (fun t ↦ (sol t).2) atTop (𝓝 0) := by
    rw [← m4_tendsto_shift_iff T₀]
    refine tendsto_zero_of_logistic_affine_le (c := c_z')
      (mul_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hzmid_lt1)))
      (err := fun s ↦ B * (sol (s + T₀)).1)
      (fun s hs ↦ (hsq _ (add_nonneg hs hT₀)).2.2.1)
      (fun s hs ↦ model4_z_lt_one hsol hz1 (add_nonneg hs hT₀))
      (m4_snd_cont hsh) (fun s hs ↦ m4_snd_deriv hsh hs) (fun s hs ↦ ?_) herr_lim
    have hst := hsq (s + T₀) (add_nonneg hs hT₀)
    have h1z_sq := (m4_sq_mono hst.2.2.1 (hstay_z _ (by linarith only [hs])) hzmid_lt1.le).2
    have ht1 : (3 / 2) * (1 + w) * (1 - (sol (s + T₀)).2) ^ 2 ≤ -c_z' := by
      dsimp [c_z']
      linarith only
        [mul_le_mul_of_nonpos_left h1z_sq (by linarith only [hw] : (3 / 2) * (1 + w) ≤ 0)]
    have h1 : (1 - (sol (s + T₀)).2) ^ 2 ≤ 1 :=
      by simpa using (m4_sq_mono le_rfl hst.2.2.1 hst.2.2.2).2
    have hbd : -w * (1 - (sol (s + T₀)).2) ^ 2 - γ * (sol (s + T₀)).2 ^ 2 / 3 ≤ |w| + γ / 3 :=
      by linarith only [mul_le_mul (neg_le_abs w) h1 (sq_nonneg _) (abs_nonneg w),
        show 0 ≤ γ * (sol (s + T₀)).2 ^ 2 / 3 by positivity, hγ]
    have ht2 : (3 / 2) * (sol (s + T₀)).1 * (-w * (1 - (sol (s + T₀)).2) ^ 2 -
        γ * (sol (s + T₀)).2 ^ 2 / 3) ≤ B * (sol (s + T₀)).1 := by
      have hm := mul_le_mul_of_nonneg_left hbd
        (by linarith only [hst.1] : 0 ≤ (3 / 2) * (sol (s + T₀)).1)
      dsimp [B]; linarith only [hm]
    rw [model4Reg_apply, show (3 / 2) * (sol (s + T₀)).2 * (1 - (sol (s + T₀)).2) *
      ((1 + w * (1 - (sol (s + T₀)).1)) * (1 - (sol (s + T₀)).2) ^ 2 -
        γ * (sol (s + T₀)).1 * (sol (s + T₀)).2 ^ 2 / 3) =
      (sol (s + T₀)).2 * (1 - (sol (s + T₀)).2) *
        ((3 / 2) * (1 + w) * (1 - (sol (s + T₀)).2) ^ 2 + (3 / 2) * (sol (s + T₀)).1 *
          (-w * (1 - (sol (s + T₀)).2) ^ 2 - γ * (sol (s + T₀)).2 ^ 2 / 3)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2])
      (mul_nonneg hst.2.2.1 (by linarith [hst.2.2.2]))
  rw [model4D₀_def]; exact hx_lim.prodMk_nhds hz_lim

theorem model4_D₀_isGloballyAsymptoticallyStableIn {w γ : ℝ} (hw : w < -1) (hγ : 0 < γ) :
    ODE.IsGloballyAsymptoticallyStableIn (model4Reg w γ)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1} model4D₀ := by
  rw [ODE.isGloballyAsymptoticallyStableIn_iff]
  refine ⟨by simp [model4D₀_def], (model4_D₀_isLocallyAsymptoticallyStable hw).isLyapunovStable,
    fun sol hsol h0 ↦ model4_tendsto_D₀_of_w_lt_neg_one hw hγ h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 hsol⟩

/-! ### 4. Critical Regime `w = -1`, Exact Separatrix, and Source Erratum -/

/-- Exact invariant `Φ(x, z) = z / ((1 - z) √(1 - x))` for `w = -1` on `[0, 1) × [0, 1)`. -/
noncomputable def model4Separatrix (p : ℝ × ℝ) : ℝ := p.2 / ((1 - p.2) * Real.sqrt (1 - p.1))

theorem model4Separatrix_def :
    model4Separatrix = fun p : ℝ × ℝ ↦ p.2 / ((1 - p.2) * Real.sqrt (1 - p.1)) := by rfl

@[simp] theorem model4Separatrix_apply (p : ℝ × ℝ) :
    model4Separatrix p = p.2 / ((1 - p.2) * Real.sqrt (1 - p.1)) := by rfl

theorem model4Separatrix_eq_iff {x z c : ℝ} (hx : x < 1) (hz : z < 1) :
    model4Separatrix (x, z) = c ↔ z = c * (1 - z) * Real.sqrt (1 - x) := by
  have hden : (1 - z) * Real.sqrt (1 - x) ≠ 0 :=
    (mul_pos (sub_pos.mpr hz) (Real.sqrt_pos.mpr (sub_pos.mpr hx))).ne'
  rw [model4Separatrix_apply]; dsimp only; rw [div_eq_iff hden, mul_assoc]

theorem model4Separatrix_const (γ : ℝ) {p₀ : ℝ × ℝ} (hx0 : 0 ≤ p₀.1) (hx1 : p₀.1 < 1)
    (hz0 : 0 ≤ p₀.2) (hz1 : p₀.2 < 1) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ sol) :
    ∀ t ≥ 0, model4Separatrix (sol t) = model4Separatrix p₀ := by
  have hsq := m4_unitSquare_coords hsol (mem_unitSquare_iff.mpr ⟨hx0, hx1.le, hz0, hz1.le⟩)
  have hx_lt : ∀ t ≥ 0, (sol t).1 < 1 := fun _ ht ↦ model4_x_lt_one hsol hx1 ht
  have hz_lt : ∀ t ≥ 0, (sol t).2 < 1 := fun _ ht ↦ model4_z_lt_one hsol hz1 ht
  let ψ : ℝ → ℝ := fun t ↦ ((sol t).2 / (1 - (sol t).2)) ^ 2 / (1 - (sol t).1)
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (((m4_snd_cont hsol).div (continuousOn_const.sub (m4_snd_cont hsol))
      fun t ht ↦ sub_ne_zero.mpr (hz_lt t ht).ne').pow 2).div
      (continuousOn_const.sub (m4_fst_cont hsol)) fun t ht ↦ sub_ne_zero.mpr (hx_lt t ht).ne'
  have hψ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt ψ 0 (Ici s) s := fun s hs ↦ by
    have h1x : 1 - (sol s).1 ≠ 0 := sub_ne_zero.mpr (hx_lt s hs).ne'
    have h1z : 1 - (sol s).2 ≠ 0 := sub_ne_zero.mpr (hz_lt s hs).ne'
    have hq_val : HasDerivWithinAt (fun u ↦ (sol u).2 / (1 - (sol u).2))
        ((model4Reg (-1) γ (sol s)).2 / (1 - (sol s).2) ^ 2) (Ici s) s :=
      ((m4_snd_deriv hsol hs).div ((m4_snd_deriv hsol hs).const_sub 1) h1z).congr_deriv
        (by field_simp [h1z]; ring)
    have hq_sq := (hq_val.fun_mul hq_val).congr
      (f₁ := fun u ↦ ((sol u).2 / (1 - (sol u).2)) ^ 2) (fun _ _ ↦ sq _) (sq _)
    refine (hq_sq.div ((m4_fst_deriv hsol hs).const_sub 1) h1x).congr_deriv ?_
    simp only [model4Reg_apply]; field_simp [h1x, h1z]; ring
  have hψ_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hψ_cont hψ_deriv le_rfl
    fun _ _ _ ↦ le_rfl
  have hψ_ge := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hψ_cont.neg
    (fun s hs ↦ (hψ_deriv s hs).neg) le_rfl fun _ _ _ ↦ neg_zero.le
  intro t ht; have hst := hsq t ht
  have hψ_eq : ψ t = ψ 0 := by
    have hg := hψ_ge t ht; simp only [Pi.neg_apply] at hg
    exact le_antisymm (hψ_le t ht) (by linarith only [hg])
  have hsq_fn : ∀ p : ℝ × ℝ, 0 ≤ 1 - p.1 → model4Separatrix p ^ 2 =
      (p.2 / (1 - p.2)) ^ 2 / (1 - p.1) := fun p h1x ↦ by
    rw [model4Separatrix_apply, div_pow, div_pow, mul_pow, Real.sq_sqrt h1x, div_div]
  have hsep_t_nn : 0 ≤ model4Separatrix (sol t) := by
    rw [model4Separatrix_apply]
    exact div_nonneg hst.2.2.1 (mul_nonneg (sub_pos.mpr (hz_lt t ht)).le (Real.sqrt_nonneg _))
  have hsep_0_nn : 0 ≤ model4Separatrix p₀ := by
    rw [model4Separatrix_apply]
    exact div_nonneg hz0 (mul_nonneg (sub_pos.mpr hz1).le (Real.sqrt_nonneg _))
  exact (sq_eq_sq₀ hsep_t_nn hsep_0_nn).mp <| by
    rw [hsq_fn (sol t) (by linarith only [hst.2.1]), hsq_fn p₀ (by linarith only [hx1]),
      ← hsol.apply_zero]
    exact hψ_eq

private lemma m4_sep_fst_rhs {γ Φ₀ x z : ℝ} (hx1 : x < 1) (hz1 : z < 1)
    (hsep : model4Separatrix (x, z) = Φ₀) :
    (model4Reg (-1) γ (x, z)).1 = x * (1 - x) * (1 - z) ^ 2 * (γ * Φ₀ ^ 2 * (1 - x) - 3) := by
  have hz_eq := (model4Separatrix_eq_iff hx1 hz1).mp hsep
  have hsq : z ^ 2 = Φ₀ ^ 2 * (1 - z) ^ 2 * (1 - x) := by
    conv_lhs => rw [hz_eq]
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_pos.mpr hx1).le]
  rw [model4Reg_apply]; dsimp only; rw [hsq]; ring

private lemma m4_sep_z_formula {x z Φ₀ : ℝ} (hx1 : x < 1) (hz1 : z < 1) (hz0 : 0 ≤ z)
    (hsep : model4Separatrix (x, z) = Φ₀) :
    z = (Φ₀ * Real.sqrt (1 - x)) / (1 + Φ₀ * Real.sqrt (1 - x)) := by
  have hΦ0 : 0 ≤ Φ₀ := by
    rw [← hsep, model4Separatrix_apply]
    exact div_nonneg hz0 (mul_nonneg (sub_pos.mpr hz1).le (Real.sqrt_nonneg _))
  rw [eq_div_iff (by positivity)]; linarith [(model4Separatrix_eq_iff hx1 hz1).mp hsep]

private lemma m4_sep_one_sub_z_ge {x z Φ₀ : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (hsep : model4Separatrix (x, z) = Φ₀) : 1 / (1 + Φ₀) ≤ 1 - z := by
  have hΦ0 : 0 ≤ Φ₀ := by
    rw [← hsep, model4Separatrix_apply]
    exact div_nonneg hz0 (mul_nonneg (sub_pos.mpr hz1).le (Real.sqrt_nonneg _))
  have h1φs : 0 < 1 + Φ₀ * Real.sqrt (1 - x) := by positivity
  have hsqrt_le : Real.sqrt (1 - x) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith only [hx0] : 1 - x ≤ 1)).trans_eq Real.sqrt_one
  rw [m4_sep_z_formula hx1 hz1 hz0 hsep]
  calc 1 / (1 + Φ₀) ≤ 1 / (1 + Φ₀ * Real.sqrt (1 - x)) :=
        one_div_le_one_div_of_le h1φs (by linarith only [mul_le_mul_of_nonneg_left hsqrt_le hΦ0])
    _ = 1 - Φ₀ * Real.sqrt (1 - x) / (1 + Φ₀ * Real.sqrt (1 - x)) := by
        field_simp [h1φs.ne']; ring

private lemma m4_sep_z_tendsto {sol : ℝ → ℝ × ℝ} {Φ₀ x_star Lz : ℝ} (hΦ₀ : 0 ≤ Φ₀)
    (hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 x_star))
    (hz_eq : ∀ t ≥ 0, (sol t).2 =
      (Φ₀ * Real.sqrt (1 - (sol t).1)) / (1 + Φ₀ * Real.sqrt (1 - (sol t).1)))
    (hLz : (Φ₀ * Real.sqrt (1 - x_star)) / (1 + Φ₀ * Real.sqrt (1 - x_star)) = Lz) :
    Tendsto (fun t ↦ (sol t).2) atTop (𝓝 Lz) := by
  have hnum : Tendsto (fun t ↦ Φ₀ * Real.sqrt (1 - (sol t).1)) atTop
      (𝓝 (Φ₀ * Real.sqrt (1 - x_star))) :=
    tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hx_lim))
  exact (show Tendsto (fun t ↦ (Φ₀ * Real.sqrt (1 - (sol t).1)) /
      (1 + Φ₀ * Real.sqrt (1 - (sol t).1))) atTop (𝓝 Lz) from
    hLz ▸ hnum.div (tendsto_const_nhds.add hnum) (by positivity)).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hz_eq t ht).symm)

private lemma m4_sep_z_tendsto_z4 {γ Φ₀ x_star : ℝ} {sol : ℝ → ℝ × ℝ} (hγ : 0 < γ)
    (hΦ₀ : 0 ≤ Φ₀) (hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 x_star))
    (hz_eq : ∀ t ≥ 0, (sol t).2 =
      (Φ₀ * Real.sqrt (1 - (sol t).1)) / (1 + Φ₀ * Real.sqrt (1 - (sol t).1)))
    (hrel : Φ₀ * Real.sqrt (1 - x_star) = Real.sqrt (3 / γ)) :
    Tendsto (fun t ↦ (sol t).2) atTop (𝓝 (model4Z₄ γ)) := by
  refine m4_sep_z_tendsto hΦ₀ hx_lim hz_eq ?_
  set s := Real.sqrt (γ / 3); have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hrel, model4Z₄_apply,
    show Real.sqrt (3 / γ) = s⁻¹ by dsimp [s]; rw [← Real.sqrt_inv, inv_div]]
  change s⁻¹ / (1 + s⁻¹) = 1 / (1 + s); field_simp [hs]; ring

theorem model4_const_D₆_of_z_eq_z4 {γ : ℝ} (hγ : 0 < γ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    (hz : p₀.2 = model4Z₄ γ) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ sol) :
    (∀ t ≥ 0, sol t = model4D₆ γ p₀.1) ∧ Tendsto sol atTop (𝓝 (model4D₆ γ p₀.1)) := by
  let c := model4D₆ γ p₀.1
  have hconst : ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ (fun _ ↦ c) := by
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨by ext <;> simp [c, hz], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    rw [model4Reg_model4D₆ hγ p₀.1]; exact hasDerivWithinAt_const t (Ici 0) c
  obtain ⟨_, _, _, huniq⟩ := existsUnique_globalForward_model4Reg (-1) γ hp₀
  have hagree : ∀ t ≥ 0, sol t = c := fun t ht ↦
    (huniq sol hsol ht).trans (huniq _ hconst ht).symm
  exact ⟨hagree, tendsto_const_nhds.congr' <|
    by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hagree t ht).symm⟩

theorem model4_tendsto_D₆_of_above_separatrix {γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hx0 : 0 < p₀.1) (hx1 : p₀.1 < 1) (hz0 : 0 ≤ p₀.2) (hz1 : p₀.2 < 1)
    (hsep : Real.sqrt (3 / γ) < model4Separatrix p₀) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 (model4D₆ γ (1 - 3 / (γ * model4Separatrix p₀ ^ 2)))) := by
  let Φ₀ := model4Separatrix p₀
  have hΦ₀_pos : 0 < Φ₀ := (Real.sqrt_pos.mpr (by positivity)).trans hsep
  have hγΦ_gt : 3 < γ * Φ₀ ^ 2 := by
    have hsq : 3 / γ < Φ₀ ^ 2 := by
      have hm := mul_self_lt_mul_self (Real.sqrt_nonneg (3 / γ)) hsep
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hm
    have hm := mul_lt_mul_of_pos_left hsq hγ; rwa [mul_div_cancel₀ _ hγ.ne'] at hm
  let x_star := 1 - 3 / (γ * Φ₀ ^ 2); have h3_pos : 0 < 3 / (γ * Φ₀ ^ 2) := by positivity
  have hx_star_pos : 0 < x_star := by
    dsimp [x_star]; rw [sub_pos, div_lt_one (by positivity)]; exact hγΦ_gt
  have hsq := m4_unitSquare_coords hsol (mem_unitSquare_iff.mpr ⟨hx0.le, hx1.le, hz0, hz1.le⟩)
  have hx_lt : ∀ t ≥ 0, (sol t).1 < 1 := fun _ ht ↦ model4_x_lt_one hsol hx1 ht
  have hz_lt : ∀ t ≥ 0, (sol t).2 < 1 := fun _ ht ↦ model4_z_lt_one hsol hz1 ht
  have hΦ_const := model4Separatrix_const γ hx0.le hx1 hz0 hz1 hsol
  have hx_eq : ∀ t ≥ 0, (model4Reg (-1) γ (sol t)).1 =
      (sol t).1 * (1 - (sol t).1) * (1 - (sol t).2) ^ 2 * (γ * Φ₀ ^ 2) *
        (x_star - (sol t).1) := fun t ht ↦ by
    have hx_id : γ * Φ₀ ^ 2 * (x_star - (sol t).1) = γ * Φ₀ ^ 2 * (1 - (sol t).1) - 3 :=
      by dsimp [x_star]; field_simp [(by positivity : γ * Φ₀ ^ 2 ≠ 0)]; ring
    rw [m4_sep_fst_rhs (hx_lt t ht) (hz_lt t ht) (hΦ_const t ht), ← hx_id]; ring
  let xmin := min p₀.1 (x_star / 2); let xmax := max p₀.1 ((1 + x_star) / 2)
  have hxmin_pos : 0 < xmin := lt_min hx0 (half_pos hx_star_pos)
  have hxmax_lt : xmax < 1 := max_lt hx1 (by dsimp [x_star]; linarith only [h3_pos])
  have hpre_nn : ∀ s ≥ 0, 0 ≤ (sol s).1 * (1 - (sol s).1) * (1 - (sol s).2) ^ 2 *
      (γ * Φ₀ ^ 2) := fun s hs ↦ mul_nonneg (mul_nonneg (mul_nonneg (hsq s hs).1
    (by linarith [(hsq s hs).2.1])) (sq_nonneg _)) (by positivity)
  have hx_ge_min : ∀ t ≥ 0, xmin ≤ (sol t).1 :=
    m4_barrier_ge (by rw [hsol.apply_zero]; exact min_le_left _ _) (m4_fst_cont hsol)
      (fun s hs ↦ m4_fst_deriv hsol hs) fun s hs hlt ↦ by
        have hm : xmin ≤ x_star := (min_le_right p₀.1 _).trans (by linarith only [hx_star_pos])
        rw [hx_eq s hs]; exact mul_nonneg (hpre_nn s hs) (by linarith only [hlt, hm])
  have hx_le_max : ∀ t ≥ 0, (sol t).1 ≤ xmax := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (m4_fst_cont hsol) (fun s hs ↦ m4_fst_deriv hsol hs)
    (by rw [hsol.apply_zero]; exact le_max_left _ _)
    fun s hs hgt ↦ by
      have hm : x_star ≤ xmax :=
        le_trans (by dsimp [x_star]; linarith only [h3_pos]) (le_max_right p₀.1 _)
      rw [hx_eq s hs]
      exact mul_nonpos_of_nonneg_of_nonpos (hpre_nn s hs) (by linarith only [hgt, hm])
  let lam := 2 * (xmin * (1 - xmax)) * (1 / (1 + Φ₀)) ^ 2 * (γ * Φ₀ ^ 2)
  have hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 x_star) :=
    m4_tendsto_of_sq_le_exp (by positivity : 0 < lam) fun t ht ↦ by
      simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun u ↦ ((sol u).1 - x_star) ^ 2) (a := 0) (lam := lam)
        (V' := fun u ↦ 2 * ((sol u).1 - x_star) * (model4Reg (-1) γ (sol u)).1)
        (((m4_fst_cont hsol).sub continuousOn_const).pow 2)
        (fun s hs ↦ by
          have hd := (m4_fst_deriv hsol hs).sub_const x_star
          simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring))
        (fun s hs ↦ by
          have hst := hsq s hs
          have hxx : xmin * (1 - xmax) ≤ (sol s).1 * (1 - (sol s).1) :=
            mul_le_mul (hx_ge_min s hs) (by linarith [hx_le_max s hs])
              (by linarith [hxmax_lt]) hst.1
          have hzz : (1 / (1 + Φ₀)) ^ 2 ≤ (1 - (sol s).2) ^ 2 :=
            sq_le_sq' (by linarith only [show 0 ≤ 1 / (1 + Φ₀) by positivity, hst.2.2.2])
              (m4_sep_one_sub_z_ge hst.1 (hx_lt s hs) hst.2.2.1 (hz_lt s hs) (hΦ_const s hs))
          have hmul : lam ≤ 2 * ((sol s).1 * (1 - (sol s).1)) * (1 - (sol s).2) ^ 2 *
              (γ * Φ₀ ^ 2) := mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left hxx (by norm_num)) hzz (sq_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg hst.1 (by linarith only [hst.2.1]))))
            (by positivity)
          rw [hx_eq s hs, show 2 * ((sol s).1 - x_star) * ((sol s).1 * (1 - (sol s).1) *
              (1 - (sol s).2) ^ 2 * (γ * Φ₀ ^ 2) * (x_star - (sol s).1)) =
            -(2 * ((sol s).1 * (1 - (sol s).1)) * (1 - (sol s).2) ^ 2 * (γ * Φ₀ ^ 2)) *
              ((sol s).1 - x_star) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [hmul]) (sq_nonneg _)) ht
  have hz_lim : Tendsto (fun t ↦ (sol t).2) atTop (𝓝 (model4Z₄ γ)) := by
    refine m4_sep_z_tendsto_z4 hγ hΦ₀_pos.le hx_lim
      (fun t ht ↦ m4_sep_z_formula (hx_lt t ht) (hz_lt t ht) (hsq t ht).2.2.1 (hΦ_const t ht)) ?_
    rw [show 1 - x_star = (3 / γ) * (Φ₀⁻¹) ^ 2 by dsimp [x_star]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hΦ₀_pos.le)]
    field_simp [hΦ₀_pos.ne']
  rw [model4D₆_apply]; exact hx_lim.prodMk_nhds hz_lim

theorem model4_tendsto_D₆_of_z_gt_z4 {γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hx0 : 0 < p₀.1) (hx1 : p₀.1 < 1) (hz : model4Z₄ γ < p₀.2) (hz1 : p₀.2 < 1)
    {sol : ℝ → ℝ × ℝ} (hsol : ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 (model4D₆ γ (1 - 3 / (γ * model4Separatrix p₀ ^ 2)))) := by
  have hz4_pos := model4Z₄_pos γ
  have h1z := sub_pos.mpr hz1; have h1z4 := sub_pos.mpr (model4Z₄_lt_one hγ)
  have hsep_z4 : model4Z₄ γ / (1 - model4Z₄ γ) = Real.sqrt (3 / γ) := by
    set s := Real.sqrt (γ / 3); have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1s : 1 + s ≠ 0 := by dsimp [s]; positivity
    rw [model4Z₄_apply, show Real.sqrt (3 / γ) = s⁻¹ by dsimp [s]; rw [← Real.sqrt_inv, inv_div]]
    change (1 / (1 + s)) / (1 - 1 / (1 + s)) = s⁻¹; field_simp [hs, h1s]; ring
  have hlt1 : Real.sqrt (3 / γ) < p₀.2 / (1 - p₀.2) := by
    rw [← hsep_z4, div_lt_div_iff₀ h1z4 h1z]; nlinarith only [hz]
  have hsqrt1 : Real.sqrt (1 - p₀.1) < 1 :=
    (Real.sqrt_lt_sqrt (sub_pos.mpr hx1).le (by linarith only [hx0] : 1 - p₀.1 < 1)).trans_eq
      Real.sqrt_one
  have hsep : Real.sqrt (3 / γ) < model4Separatrix p₀ := by
    have hrt := Real.sqrt_pos.mpr (sub_pos.mpr hx1)
    rw [model4Separatrix_apply]; refine hlt1.trans ?_
    rw [div_lt_div_iff₀ h1z (mul_pos h1z hrt), ← mul_assoc]
    exact mul_lt_of_lt_one_right (mul_pos (hz4_pos.trans hz) h1z) hsqrt1
  exact model4_tendsto_D₆_of_above_separatrix hγ hx0 hx1 (hz4_pos.trans hz).le hz1 hsep hsol

theorem model4_tendsto_D₅_of_below_separatrix {γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hx0 : 0 ≤ p₀.1) (hx1 : p₀.1 < 1) (hz0 : 0 ≤ p₀.2) (hz1 : p₀.2 < 1)
    (hsep : model4Separatrix p₀ < Real.sqrt (3 / γ)) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 (model4D₅ (model4Separatrix p₀ / (1 + model4Separatrix p₀)))) := by
  let Φ₀ := model4Separatrix p₀
  have hΦ₀_nn : 0 ≤ Φ₀ := by
    rw [show Φ₀ = model4Separatrix p₀ from rfl, model4Separatrix_apply]
    exact div_nonneg hz0 (mul_nonneg (sub_pos.mpr hz1).le (Real.sqrt_nonneg _))
  have hγΦ_lt : γ * Φ₀ ^ 2 < 3 := by
    have hsq : Φ₀ ^ 2 < 3 / γ := by
      have hm := mul_self_lt_mul_self hΦ₀_nn hsep
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hm
    have hm := mul_lt_mul_of_pos_left hsq hγ; rwa [mul_div_cancel₀ _ hγ.ne'] at hm
  have hsq := m4_unitSquare_coords hsol (mem_unitSquare_iff.mpr ⟨hx0, hx1.le, hz0, hz1.le⟩)
  have hx_lt : ∀ t ≥ 0, (sol t).1 < 1 := fun _ ht ↦ model4_x_lt_one hsol hx1 ht
  have hz_lt : ∀ t ≥ 0, (sol t).2 < 1 := fun _ ht ↦ model4_z_lt_one hsol hz1 ht
  have hΦ_const := model4Separatrix_const γ hx0 hx1 hz0 hz1 hsol
  let c := (3 - γ * Φ₀ ^ 2) / (1 + Φ₀) ^ 2
  have hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le (c := c) (div_pos (by linarith) (by positivity))
      (by rwa [hsol.apply_zero]) (fun t ht ↦ ⟨(hsq t ht).1, (hsq t ht).2.1⟩) (m4_fst_cont hsol)
      (fun t ht ↦ m4_fst_deriv hsol ht) fun t ht ↦ ?_
    have hst := hsq t ht
    have h1z_sq : (1 / (1 + Φ₀)) ^ 2 ≤ (1 - (sol t).2) ^ 2 :=
      sq_le_sq' (by linarith only [show 0 ≤ 1 / (1 + Φ₀) by positivity, hst.2.2.2])
        (m4_sep_one_sub_z_ge hst.1 (hx_lt t ht) hst.2.2.1 (hz_lt t ht) (hΦ_const t ht))
    have hbr_le : γ * Φ₀ ^ 2 * (1 - (sol t).1) - 3 ≤ -(3 - γ * Φ₀ ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_left (show 1 - (sol t).1 ≤ 1 by linarith only [hst.1])
        (by positivity : 0 ≤ γ * Φ₀ ^ 2)]
    have hc_eq : (1 / (1 + Φ₀)) ^ 2 * -(3 - γ * Φ₀ ^ 2) = -c :=
      by dsimp [c]; field_simp [(by positivity : 1 + Φ₀ ≠ 0)]
    have hfac_le : (1 - (sol t).2) ^ 2 * (γ * Φ₀ ^ 2 * (1 - (sol t).1) - 3) ≤ -c :=
      (mul_le_mul_of_nonneg_left hbr_le (sq_nonneg _)).trans
        ((mul_le_mul_of_nonpos_right h1z_sq (by linarith only [hγΦ_lt] :
          -(3 - γ * Φ₀ ^ 2) ≤ 0)).trans_eq hc_eq)
    rw [m4_sep_fst_rhs (hx_lt t ht) (hz_lt t ht) (hΦ_const t ht),
      mul_assoc ((sol t).1 * (1 - (sol t).1)),
      show -c * (sol t).1 * (1 - (sol t).1) = (sol t).1 * (1 - (sol t).1) * (-c) by ring]
    exact mul_le_mul_of_nonneg_left (by dsimp only [Φ₀] at hfac_le; exact hfac_le)
      (mul_nonneg hst.1 (by linarith only [hst.2.1] : 0 ≤ 1 - (sol t).1))
  have hz_lim := m4_sep_z_tendsto (Lz := Φ₀ / (1 + Φ₀)) hΦ₀_nn hx_lim
    (fun t ht ↦ m4_sep_z_formula (hx_lt t ht) (hz_lt t ht) (hsq t ht).2.2.1 (hΦ_const t ht))
    (by rw [sub_zero, Real.sqrt_one, mul_one])
  rw [model4D₅_apply]; exact hx_lim.prodMk_nhds hz_lim

theorem model4_tendsto_on_separatrix {γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hx0 : 0 ≤ p₀.1) (hx1 : p₀.1 < 1) (hz0 : 0 ≤ p₀.2) (hz1 : p₀.2 < 1)
    (hsep : model4Separatrix p₀ = Real.sqrt (3 / γ)) {sol : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ sol) :
    Tendsto sol atTop (𝓝 (model4D₅ (model4Z₄ γ))) := by
  let Φ₀ := Real.sqrt (3 / γ); have hΦ₀_pos : 0 < Φ₀ := Real.sqrt_pos.mpr (by positivity)
  have hγΦ_eq : γ * Φ₀ ^ 2 = 3 :=
    by dsimp [Φ₀]; rw [Real.sq_sqrt (by positivity)]; field_simp [hγ.ne']
  have hsq := m4_unitSquare_coords hsol (mem_unitSquare_iff.mpr ⟨hx0, hx1.le, hz0, hz1.le⟩)
  have hx_lt : ∀ t ≥ 0, (sol t).1 < 1 := fun _ ht ↦ model4_x_lt_one hsol hx1 ht
  have hz_lt : ∀ t ≥ 0, (sol t).2 < 1 := fun _ ht ↦ model4_z_lt_one hsol hz1 ht
  have hΦ_const : ∀ t ≥ 0, model4Separatrix (sol t) = Φ₀ := fun t ht ↦
    (model4Separatrix_const γ hx0 hx1 hz0 hz1 hsol t ht).trans hsep
  have hx_eq : ∀ t ≥ 0, (model4Reg (-1) γ (sol t)).1 =
      -3 * (sol t).1 ^ 2 * (1 - (sol t).1) * (1 - (sol t).2) ^ 2 := fun t ht ↦ by
    rw [m4_sep_fst_rhs (hx_lt t ht) (hz_lt t ht) (hΦ_const t ht), hγΦ_eq]; ring
  have hx_lim : Tendsto (fun t ↦ (sol t).1) atTop (𝓝 0) := by
    rcases hx0.eq_or_lt with h0 | hpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (model4_x_eq_zero hsol h0.symm ht).symm
    · have hx_pos : ∀ t ≥ 0, 0 < (sol t).1 := fun _ ht ↦ model4_x_pos hsol hpos ht
      have hx_le : ∀ t ≥ 0, (sol t).1 ≤ p₀.1 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        (m4_fst_cont hsol) (fun s hs ↦ m4_fst_deriv hsol hs) (by rw [hsol.apply_zero])
        fun s hs _ ↦ by
          have hst := hsq s hs; rw [hx_eq s hs]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
            (by linarith only [hst.2.1])) (sq_nonneg _)
      let k := 3 * (1 - p₀.1) / (1 + Φ₀) ^ 2
      have hk : 0 < k := div_pos (mul_pos (by norm_num) (sub_pos.mpr hx1)) (by positivity)
      let u : ℝ → ℝ := fun t ↦ k * t - 1 / (sol t).1
      have hu_cont : ContinuousOn u (Ici 0) := (continuousOn_const.mul continuousOn_id).sub
        (continuousOn_const.div (m4_fst_cont hsol) fun t ht ↦ (hx_pos t ht).ne')
      have hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u
          (k + (model4Reg (-1) γ (sol s)).1 / (sol s).1 ^ 2) (Ici s) s := fun s hs ↦ by
        have hxs := (hx_pos s hs).ne'
        refine ((((hasDerivAt_id' s).const_mul k).hasDerivWithinAt (s := Ici s)).sub
          ((hasDerivWithinAt_const s (Ici s) (1 : ℝ)).div
            (m4_fst_deriv hsol hs) hxs)).congr_deriv ?_
        simp only [zero_mul, one_mul, mul_one]; field_simp [hxs]; ring
      have hu_le : ∀ t ≥ 0, u t ≤ u 0 :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hu_cont hu_deriv le_rfl fun s hs _ ↦ by
          have hst := hsq s hs
          have h1z_sq : (1 / (1 + Φ₀)) ^ 2 ≤ (1 - (sol s).2) ^ 2 :=
            sq_le_sq' (by linarith only [show 0 ≤ 1 / (1 + Φ₀) by positivity, hst.2.2.2])
              (m4_sep_one_sub_z_ge hst.1 (hx_lt s hs) hst.2.2.1 (hz_lt s hs) (hΦ_const s hs))
          have hkl : k ≤ 3 * (1 - (sol s).1) * (1 - (sol s).2) ^ 2 := by
            rw [show k = 3 * (1 - p₀.1) * (1 / (1 + Φ₀)) ^ 2 by
              dsimp [k]; field_simp [(by positivity : 1 + Φ₀ ≠ 0)]]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hx_le s hs])
              (by norm_num : (0 : ℝ) ≤ 3)) h1z_sq (by positivity)
              (by linarith only [hst.2.1] : 0 ≤ 3 * (1 - (sol s).1))
          rw [hx_eq s hs, show -3 * (sol s).1 ^ 2 * (1 - (sol s).1) * (1 - (sol s).2) ^ 2 /
            (sol s).1 ^ 2 = -(3 * (1 - (sol s).1) * (1 - (sol s).2) ^ 2) by
            field_simp [(hx_pos s hs).ne']]
          linarith only [hkl]
      have hx_ub : ∀ t ≥ 0, (sol t).1 ≤ 1 / (1 / p₀.1 + k * t) := fun t ht ↦ by
        have h1 := hu_le t ht; dsimp [u] at h1; rw [mul_zero, zero_sub, hsol.apply_zero] at h1
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith only [h1] : 1 / p₀.1 + k * t ≤ 1 / (sol t).1) (hx_pos t ht).le
        rwa [mul_one_div_cancel (hx_pos t ht).ne'] at hmul
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop
          (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hk)))
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_pos t ht).le)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hx_ub t ht)
  have hz_lim := m4_sep_z_tendsto_z4 hγ hΦ₀_pos.le hx_lim
    (fun t ht ↦ m4_sep_z_formula (hx_lt t ht) (hz_lt t ht) (hsq t ht).2.2.1 (hΦ_const t ht))
    (by rw [sub_zero, Real.sqrt_one, mul_one])
  rw [model4D₅_apply]; exact hx_lim.prodMk_nhds hz_lim

/-- Erratum verification for `Main_Rev.tex` line 598: the prose `x = 0` separatrix endpoint
`z_prose = 1 / √(γ / 3)` differs from `model4Z₄ γ = 1 / (1 + √(γ / 3))`, exceeds `1` whenever
`0 < γ < 3`, and fails to satisfy the separatrix equation `z = √(3 / γ) (1 - z) √(1 - 0)`
which holds at `model4Z₄ γ`. -/
theorem model4_separatrix_endpoint_erratum {γ : ℝ} (hγ : 0 < γ) :
    1 / Real.sqrt (γ / 3) ≠ model4Z₄ γ ∧
    (γ < 3 → 1 < 1 / Real.sqrt (γ / 3)) ∧
    (let z_prose := 1 / Real.sqrt (γ / 3);
      z_prose ≠ Real.sqrt (3 / γ) * (1 - z_prose) * Real.sqrt (1 - 0)) ∧
    model4Z₄ γ = Real.sqrt (3 / γ) * (1 - model4Z₄ γ) * Real.sqrt (1 - 0) := by
  have hs_pos : 0 < Real.sqrt (γ / 3) := Real.sqrt_pos.mpr (by positivity)
  have hs_inv : 1 / Real.sqrt (γ / 3) = Real.sqrt (3 / γ) :=
    by rw [one_div, ← Real.sqrt_inv, inv_div]
  refine ⟨?_, fun hlt ↦ ?_, ?_, ?_⟩
  · rw [model4Z₄_apply, ne_eq, div_eq_div_iff hs_pos.ne' (by linarith)]; intro heq; linarith
  · rw [one_lt_div hs_pos]
    exact (Real.sqrt_lt_sqrt (by positivity) (by linarith only [hlt] : γ / 3 < 1)).trans_eq
      Real.sqrt_one
  · intro z_prose heq
    have hz_pos : 0 < z_prose := by dsimp [z_prose]; positivity
    rw [sub_zero, Real.sqrt_one, mul_one, ← hs_inv] at heq; nlinarith only [hz_pos, heq]
  · rw [sub_zero, Real.sqrt_one, mul_one, model4Z₄_apply, ← hs_inv]; field_simp [hs_pos.ne']; ring

end Papers.arxiv_2502_03256
