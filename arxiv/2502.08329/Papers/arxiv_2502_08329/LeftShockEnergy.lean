module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.DamBreak

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Left-Shock Energy Production, Monotonicity, and Jump Residual

Formalization of Lemma 5.2 and the monotonicity/continuity analysis along the
$1$-shock curve in Section 5 of Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *Maximal
dissipation and shallow water flow -- the dam-break problem* (`arXiv:2502.08329`).

## Main declarations

* Derivatives and strict antitonicity along the $1$-shock curve:
  `hasDerivAt_oneShockSpeed`, `hasDerivAt_oneShockVelocity`, `strictAntiOn_oneShockVelocity`,
  `hasDerivAt_shockDischarge`, `strictAntiOn_shockDischarge`.
* Left-shock energy production $\tilde{H}(h)$:
  `swEnergy_shock_diff_factor`, `leftShockEnergyProd_leftCriticalDepth`,
  `leftShockEnergyProd_pos`, `hasDerivAt_leftShockEnergyProd`, `strictMonoOn_leftShockEnergyProd`,
  `leftShockEnergyProd_nonneg`.
* Branch 1 depth, energy-flux algebraic form, and residual $r(h_0)$:
  `branchOneDepth_pos_of_lt_maxDepthRoot`, `branchOneDepth_maxDepthRoot`,
  `jumpRootResid_maxDepthRoot`, `damEnergyProd_branchOne_eq`, `continuousOn_oneShockVelocity`,
  `continuousOn_oneShockSpeed`, `continuousOn_branchOneDepth`, `continuousOn_jumpRootResid`,
  `strictAntiOn_branchOneDepth`, `strictAntiOn_jumpRootResid`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329`).
* Section 5, Lemma 5.2 (`shallow_variable_2.tex:1079-1113`):
  `swEnergy_shock_diff_factor`, `leftShockEnergyProd_leftCriticalDepth`,
  `leftShockEnergyProd_pos`, `hasDerivAt_leftShockEnergyProd`, `strictMonoOn_leftShockEnergyProd`,
  `leftShockEnergyProd_nonneg`.
* Section 5, $1$-shock curve and residual monotonicity in Theorem 5.1 (lines 1143–1188):
  `hasDerivAt_oneShockVelocity`, `hasDerivAt_shockDischarge`, `strictAntiOn_shockDischarge`,
  `strictAntiOn_branchOneDepth`, `strictAntiOn_jumpRootResid`, `damEnergyProd_branchOne_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open Filter Set Topology

/-! ### 1. Derivatives and monotonicity along the $1$-shock curve -/

section ShockDerivatives

private lemma hasDerivAt_shockKernel {g hₗ h : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    let K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
    HasDerivAt (fun x ↦ Real.sqrt (g / 2 * (1 / x + 1 / hₗ))) (-g / (4 * K * h ^ 2)) h := by
  intro K
  have hrad_pos : 0 < g / 2 * (1 / h + 1 / hₗ) := by positivity
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hrad_pos
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹ + hₗ⁻¹) (-(h ^ 2)⁻¹) h :=
    (hasDerivAt_inv hh.ne').add_const (hₗ⁻¹)
  have hphi : HasDerivAt (fun x ↦ g / 2 * (1 / x + 1 / hₗ)) (g / 2 * (-(h ^ 2)⁻¹)) h := by
    simpa only [one_div] using hinv.const_mul (g / 2)
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (g / 2 * (1 / x + 1 / hₗ)))
      ((g / 2 * (-(h ^ 2)⁻¹)) / (2 * K)) h :=
    hphi.sqrt hrad_pos.ne'
  refine hsqrt.congr_deriv ?_
  field_simp [hh.ne', hK_pos.ne']
  norm_num

/-- Closed-form derivative of the $1$-shock speed $c_1(h)$ for $g > 0$, $h_l > 0$, $h > 0$:
$c_1'(h) = -K(h) + \frac{g}{4 K(h) h} = -\frac{g (2 h + h_l)}{4 K(h) h h_l} < 0$. -/
theorem hasDerivAt_oneShockSpeed {g hₗ uₗ h : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    let K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
    HasDerivAt (oneShockSpeed g hₗ uₗ) (-g * (2 * h + hₗ) / (4 * K * h * hₗ)) h := by
  intro K
  have hrad_pos : 0 < g / 2 * (1 / h + 1 / hₗ) := by positivity
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hrad_pos
  have hK_sq : K ^ 2 = g / 2 * (1 / h + 1 / hₗ) := Real.sq_sqrt hrad_pos.le
  have hfun_eq : oneShockSpeed g hₗ uₗ =ᶠ[𝓝 h]
      fun x ↦ uₗ - Real.sqrt (g / 2 * (1 / x + 1 / hₗ)) * x := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    have hx_pos : 0 < x := hx
    rw [oneShockSpeed_def]
    have h1 : g * (x + hₗ) * x / (2 * hₗ) = g / 2 * (1 / x + 1 / hₗ) * x ^ 2 := by
      field_simp [hhₗ.ne', hx_pos.ne']
      ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hx_pos.le]
  have hmul := (hasDerivAt_shockKernel hg hhₗ hh).fun_mul (hasDerivAt_id h)
  have hsub := (hasDerivAt_const h uₗ).fun_sub hmul
  have hderiv_eq : (0 - (-g / (4 * K * h ^ 2) * h + K * 1)) =
      -g * (2 * h + hₗ) / (4 * K * h * hₗ) := by
    refine eq_div_of_mul_eq (by positivity : 4 * K * h * hₗ ≠ 0) ?_
    have hK4 : 4 * K * h * hₗ * K = 2 * g * (h + hₗ) := by
      calc 4 * K * h * hₗ * K = 4 * h * hₗ * K ^ 2 := by ring
        _ = 4 * h * hₗ * (g / 2 * (1 / h + 1 / hₗ)) := by rw [hK_sq]
        _ = 2 * g * (h + hₗ) := by field_simp [hh.ne', hhₗ.ne']; ring
    have h1 : -g / (4 * K * h ^ 2) * h * (4 * K * h * hₗ) = -g * hₗ := by
      field_simp [hh.ne', hK_pos.ne']
    have h2 : (0 - (-g / (4 * K * h ^ 2) * h + K * 1)) * (4 * K * h * hₗ) =
        -(-g / (4 * K * h ^ 2) * h * (4 * K * h * hₗ)) - 4 * K * h * hₗ * K := by ring
    rw [h2, h1, hK4]
    ring
  refine (hsub.congr_of_eventuallyEq hfun_eq).congr_deriv ?_
  simpa only [id_eq] using hderiv_eq

/-- Closed-form derivative of the post-shock velocity $u_0(h)$ along $S_1$ for $g > 0$,
$h_l > 0$, $h > 0$: $u_0'(h) = -\frac{g (2 h^2 + h h_l + h_l^2)}{4 K(h) h^2 h_l} < 0$. -/
theorem hasDerivAt_oneShockVelocity {g hₗ uₗ h : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    let K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
    HasDerivAt (oneShockVelocity g hₗ uₗ)
      (-g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ)) h := by
  intro K
  have hrad_pos : 0 < g / 2 * (1 / h + 1 / hₗ) := by positivity
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hrad_pos
  have hK_sq : K ^ 2 = g / 2 * (1 / h + 1 / hₗ) := Real.sq_sqrt hrad_pos.le
  have hfun : oneShockVelocity g hₗ uₗ =
      fun x ↦ uₗ - Real.sqrt (g / 2 * (1 / x + 1 / hₗ)) * (x - hₗ) :=
    funext (oneShockVelocity_def g hₗ uₗ)
  have hlin : HasDerivAt (fun x : ℝ ↦ x - hₗ) 1 h := (hasDerivAt_id h).sub_const hₗ
  have hmul := (hasDerivAt_shockKernel hg hhₗ hh).fun_mul hlin
  have hsub := (hasDerivAt_const h uₗ).fun_sub hmul
  have hderiv_eq : (0 - (-g / (4 * K * h ^ 2) * (h - hₗ) + K * 1)) =
      -g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ) := by
    refine eq_div_of_mul_eq (by positivity : 4 * K * h ^ 2 * hₗ ≠ 0) ?_
    have hK4 : 4 * K * h ^ 2 * hₗ * K = 2 * g * h * (h + hₗ) := by
      calc 4 * K * h ^ 2 * hₗ * K = 4 * h * (h * hₗ * K ^ 2) := by ring
        _ = 4 * h * (h * hₗ * (g / 2 * (1 / h + 1 / hₗ))) := by rw [hK_sq]
        _ = 2 * g * h * (h + hₗ) := by field_simp [hh.ne', hhₗ.ne']; ring
    have h1 : -g / (4 * K * h ^ 2) * (h - hₗ) * (4 * K * h ^ 2 * hₗ) = -g * (h - hₗ) * hₗ := by
      field_simp [hh.ne', hK_pos.ne']
    have h2 : (0 - (-g / (4 * K * h ^ 2) * (h - hₗ) + K * 1)) * (4 * K * h ^ 2 * hₗ) =
        -(-g / (4 * K * h ^ 2) * (h - hₗ) * (4 * K * h ^ 2 * hₗ)) - 4 * K * h ^ 2 * hₗ * K := by
      ring
    rw [h2, h1, hK4]
    ring
  rw [hfun]
  exact hsub.congr_deriv hderiv_eq

/-- Strict antitonicity of the $1$-shock curve velocity $h \mapsto u_0(h)$ on $(0, \infty)$. -/
theorem strictAntiOn_oneShockVelocity {g hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    StrictAntiOn (oneShockVelocity g hₗ uₗ) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · intro _ hx
    exact (hasDerivAt_oneShockVelocity hg hhₗ hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi, mem_Ioi] at hx
    rw [(hasDerivAt_oneShockVelocity hg hhₗ hx).deriv]
    have hK_pos : 0 < Real.sqrt (g / 2 * (1 / x + 1 / hₗ)) := Real.sqrt_pos.mpr (by positivity)
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hg) (by positivity)) (by positivity)

/-- Derivative of the discharge $h \mapsto h u_0(h)$ along the $1$-shock curve for $g > 0$,
$h_l > 0$, $h > 0$: $(h u_0)'(h) = c_1(h) - \frac{g (h - h_l)(2 h + h_l)}{4 K(h) h h_l}$. -/
theorem hasDerivAt_shockDischarge {g hₗ uₗ h : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    let K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
    HasDerivAt (fun x ↦ x * oneShockVelocity g hₗ uₗ x)
      (oneShockSpeed g hₗ uₗ h - g * (h - hₗ) * (2 * h + hₗ) / (4 * K * h * hₗ)) h := by
  intro K
  have hrad_pos : 0 < g / 2 * (1 / h + 1 / hₗ) := by positivity
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hrad_pos
  have hK_sq : K ^ 2 = g / 2 * (1 / h + 1 / hₗ) := Real.sq_sqrt hrad_pos.le
  have hprod := (hasDerivAt_id h).fun_mul (hasDerivAt_oneShockVelocity (uₗ := uₗ) hg hhₗ hh)
  have hS : Real.sqrt (g * (h + hₗ) * h / (2 * hₗ)) = K * h := by
    have h1 : g * (h + hₗ) * h / (2 * hₗ) = g / 2 * (1 / h + 1 / hₗ) * h ^ 2 := by
      field_simp [hhₗ.ne', hh.ne']
      ring
    rw [h1, Real.sqrt_mul hrad_pos.le, Real.sqrt_sq hh.le]
  have hderiv_eq : (1 * oneShockVelocity g hₗ uₗ h +
        h * (-g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ))) =
      oneShockSpeed g hₗ uₗ h - g * (h - hₗ) * (2 * h + hₗ) / (4 * K * h * hₗ) := by
    rw [oneShockVelocity_def, oneShockSpeed_def, hS]
    change (1 * (uₗ - K * (h - hₗ)) +
        h * (-g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ))) =
      (uₗ - K * h) - g * (h - hₗ) * (2 * h + hₗ) / (4 * K * h * hₗ)
    have hK_hl : K * hₗ = g * (h + hₗ) / (2 * K * h) := by
      refine eq_div_of_mul_eq (by positivity : 2 * K * h ≠ 0) ?_
      calc K * hₗ * (2 * K * h) = 2 * (h * hₗ * K ^ 2) := by ring
        _ = 2 * (h * hₗ * (g / 2 * (1 / h + 1 / hₗ))) := by rw [hK_sq]
        _ = g * (h + hₗ) := by field_simp [hh.ne', hhₗ.ne']; ring
    have h1 : h * (-g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ)) =
        -(g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h * hₗ)) := by
      field_simp [hh.ne']
    have h2 : g * (h + hₗ) / (2 * K * h) - g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h * hₗ) =
        -(g * (h - hₗ) * (2 * h + hₗ) / (4 * K * h * hₗ)) := by
      field_simp [hh.ne', hhₗ.ne', hK_pos.ne']
      ring
    calc 1 * (uₗ - K * (h - hₗ)) +
          h * (-g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ))
        = (uₗ - K * h) + K * hₗ +
            h * (-g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ)) := by ring
      _ = (uₗ - K * h) +
            (g * (h + hₗ) / (2 * K * h) -
              g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h * hₗ)) := by
          rw [hK_hl, h1]; ring
      _ = (uₗ - K * h) - g * (h - hₗ) * (2 * h + hₗ) / (4 * K * h * hₗ) := by
          rw [h2]; ring
  refine hprod.congr_deriv ?_
  simpa only [id_eq] using hderiv_eq

/-- Strict antitonicity of the $1$-shock discharge $h \mapsto h u_0(h)$ on $[\tilde{h}, \infty)$. -/
theorem strictAntiOn_shockDischarge {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ) :
    StrictAntiOn (fun x ↦ x * oneShockVelocity g hₗ uₗ x) (Ici (leftCriticalDepth g hₗ uₗ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ fun x hx ↦ ?_
  · intro x hx
    rw [mem_Ici] at hx
    have hx_pos : 0 < x := hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx)
    exact ((hasDerivAt_shockDischarge hg hhₗ hx_pos).continuousAt).continuousWithinAt
  · rw [interior_Ici, mem_Ioi] at hx
    have hx_pos : 0 < x := hhₗ.trans ((left_le_leftCriticalDepth hhₗ).trans_lt hx)
    rw [(hasDerivAt_shockDischarge hg hhₗ hx_pos).deriv]
    have hc1 : oneShockSpeed g hₗ uₗ x < 0 :=
      oneShockSpeed_lt_zero_of_leftCriticalDepth_lt hg hhₗ huₗ hx
    have hx_ge : hₗ < x := (left_le_leftCriticalDepth hhₗ).trans_lt hx
    have hK_pos : 0 < Real.sqrt (g / 2 * (1 / x + 1 / hₗ)) := Real.sqrt_pos.mpr (by positivity)
    have hterm_pos : 0 < g * (x - hₗ) * (2 * x + hₗ) /
        (4 * Real.sqrt (g / 2 * (1 / x + 1 / hₗ)) * x * hₗ) := by
      have hsub_pos : 0 < x - hₗ := sub_pos.mpr hx_ge
      positivity
    linarith

end ShockDerivatives

/-! ### 2. Left-shock energy production $\tilde{H}(h)$ -/

section LeftShockEnergyProd

/-- Exact algebraic factorization of the internal-energy jump across the $1$-shock curve:
$\eta_{b_0}(h, u_0(h)) - \eta_{b_0}(h_l, u_l) =
(h - h_l)\bigl(b_0 + \frac{1}{2} c_1(h)^2 + \frac{g}{4}(h + h_l)\bigr)$. -/
theorem swEnergy_shock_diff_factor {g b₀ hₗ uₗ h : ℝ}
    (hg : 0 ≤ g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    swEnergy g b₀ ![h, oneShockVelocity g hₗ uₗ h] - swEnergy g b₀ ![hₗ, uₗ] =
      (h - hₗ) * (b₀ + oneShockSpeed g hₗ uₗ h ^ 2 / 2 + g / 4 * (h + hₗ)) := by
  set K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
  have hnon : 0 ≤ g / 2 * (1 / h + 1 / hₗ) := by positivity
  have h1 : g * (h + hₗ) * h / (2 * hₗ) = g / 2 * (1 / h + 1 / hₗ) * h ^ 2 := by
    field_simp [hhₗ.ne', hh.ne']
    ring
  have hS : Real.sqrt (g * (h + hₗ) * h / (2 * hₗ)) = K * h := by
    rw [h1, Real.sqrt_mul hnon, Real.sqrt_sq hh.le]
  rw [oneShockVelocity_def, oneShockSpeed_def, swEnergy_pair, swEnergy_pair, hS]
  have hKsq : K ^ 2 = g / 2 * (1 / h + 1 / hₗ) := Real.sq_sqrt hnon
  have hK_mul : h * hₗ * K ^ 2 = g / 2 * (h + hₗ) := by
    rw [hKsq]
    field_simp [hhₗ.ne', hh.ne']
    ring
  linear_combination -(h - hₗ) / 2 * hK_mul

/-- At $\tilde{h}$, the left-shock energy production satisfies $\tilde{H}(\tilde{h}) \ge 0$, with
$\tilde{H}(\tilde{h}) = 0$ whenever $z = u_l^2 / (g h_l) > 1$. -/
theorem leftShockEnergyProd_leftCriticalDepth {g b₀ hₗ uₗ : ℝ}
    (hg : 0 < g) (hb₀ : 0 ≤ b₀) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ) :
    0 ≤ leftShockEnergyProd g b₀ hₗ uₗ (leftCriticalDepth g hₗ uₗ) ∧
      (1 < froudeSq g hₗ uₗ → leftShockEnergyProd g b₀ hₗ uₗ (leftCriticalDepth g hₗ uₗ) = 0) := by
  have hthr_ge : hₗ ≤ leftCriticalDepth g hₗ uₗ := left_le_leftCriticalDepth hhₗ
  have hthr_pos : 0 < leftCriticalDepth g hₗ uₗ := hhₗ.trans_le hthr_ge
  obtain ⟨hc_le, hc_eq⟩ := oneShockSpeed_leftCriticalDepth hg hhₗ huₗ
  refine ⟨?_, fun hz ↦ ?_⟩
  · rw [leftShockEnergyProd_def, swEnergy_shock_diff_factor hg.le hhₗ hthr_pos]
    have hfac_nonneg : 0 ≤ b₀ +
        oneShockSpeed g hₗ uₗ (leftCriticalDepth g hₗ uₗ) ^ 2 / 2 +
        g / 4 * (leftCriticalDepth g hₗ uₗ + hₗ) := by positivity
    exact mul_nonneg (neg_nonneg.mpr hc_le) (mul_nonneg (sub_nonneg.mpr hthr_ge) hfac_nonneg)
  · rw [leftShockEnergyProd_def, hc_eq hz, neg_zero, zero_mul]

/-- Strictly above $\tilde{h}$, the left-shock energy production is strictly positive when
$g > 0$, $b_0 \ge 0$, $h_l > 0$, and $u_l \ge 0$. -/
theorem leftShockEnergyProd_pos {g b₀ hₗ uₗ h : ℝ}
    (hg : 0 < g) (hb₀ : 0 ≤ b₀) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ)
    (hlt : leftCriticalDepth g hₗ uₗ < h) :
    0 < leftShockEnergyProd g b₀ hₗ uₗ h := by
  have hh_gt : hₗ < h := (left_le_leftCriticalDepth hhₗ).trans_lt hlt
  have hh_pos : 0 < h := hhₗ.trans hh_gt
  have hc_neg : oneShockSpeed g hₗ uₗ h < 0 :=
    oneShockSpeed_lt_zero_of_leftCriticalDepth_lt hg hhₗ huₗ hlt
  rw [leftShockEnergyProd_def, swEnergy_shock_diff_factor hg.le hhₗ hh_pos]
  have hfac_pos : 0 < b₀ + oneShockSpeed g hₗ uₗ h ^ 2 / 2 + g / 4 * (h + hₗ) := by positivity
  exact mul_pos (neg_pos.mpr hc_neg) (mul_pos (sub_pos.mpr hh_gt) hfac_pos)

private lemma hasDerivAt_leftShockDiff {g b₀ hₗ uₗ h : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    let K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
    let u₀ := oneShockVelocity g hₗ uₗ h
    let u₀' := -g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ)
    HasDerivAt
      (fun x ↦ swEnergy g b₀ ![x, oneShockVelocity g hₗ uₗ x] - swEnergy g b₀ ![hₗ, uₗ])
      (u₀ ^ 2 / 2 + h * (u₀ * u₀' + g) + b₀) h := by
  intro K u₀ u₀'
  have hu := hasDerivAt_oneShockVelocity (uₗ := uₗ) hg hhₗ hh
  have hu2 : HasDerivAt (fun x ↦ oneShockVelocity g hₗ uₗ x ^ 2 / 2) (u₀ * u₀') h := by
    have hpow := (hu.pow 2).div_const 2
    refine hpow.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hkin := (hasDerivAt_id h).fun_mul hu2
  have hpot := (hasDerivAt_pow 2 h).const_mul (g / 2)
  have hbed := (hasDerivAt_id h).const_mul b₀
  have htot := ((hkin.add hpot).add hbed).sub_const (swEnergy g b₀ ![hₗ, uₗ])
  have hfun : (fun x ↦ swEnergy g b₀ ![x, oneShockVelocity g hₗ uₗ x] - swEnergy g b₀ ![hₗ, uₗ]) =
      fun x ↦ x * (oneShockVelocity g hₗ uₗ x ^ 2 / 2) + g / 2 * x ^ 2 + b₀ * x -
        swEnergy g b₀ ![hₗ, uₗ] := by
    ext x
    rw [swEnergy_pair]
  rw [hfun]
  refine htot.congr_deriv ?_
  push_cast
  simp only [id_eq]
  ring

/-- Derivative formula for the left-shock energy production $\tilde{H}(h)$ at any $h > 0$:
$\tilde{H}'(h) = -c_1'(h) d(h) - c_1(h) d'(h)$. -/
theorem hasDerivAt_leftShockEnergyProd {g b₀ hₗ uₗ h : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    let K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
    let c₁ := oneShockSpeed g hₗ uₗ h
    let c₁' := -g * (2 * h + hₗ) / (4 * K * h * hₗ)
    let d := swEnergy g b₀ ![h, oneShockVelocity g hₗ uₗ h] - swEnergy g b₀ ![hₗ, uₗ]
    let u₀ := oneShockVelocity g hₗ uₗ h
    let u₀' := -g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ)
    let d' := u₀ ^ 2 / 2 + h * (u₀ * u₀' + g) + b₀
    HasDerivAt (leftShockEnergyProd g b₀ hₗ uₗ) (-c₁' * d - c₁ * d') h := by
  intro K c₁ c₁' d u₀ u₀' d'
  have hc := (hasDerivAt_oneShockSpeed (uₗ := uₗ) hg hhₗ hh).neg
  have hd := hasDerivAt_leftShockDiff (b₀ := b₀) (uₗ := uₗ) hg hhₗ hh
  have hprod := hc.fun_mul hd
  have hfun : leftShockEnergyProd g b₀ hₗ uₗ = fun x ↦
      -oneShockSpeed g hₗ uₗ x *
        (swEnergy g b₀ ![x, oneShockVelocity g hₗ uₗ x] - swEnergy g b₀ ![hₗ, uₗ]) :=
    funext (leftShockEnergyProd_def g b₀ hₗ uₗ)
  rw [hfun]
  refine hprod.congr_deriv ?_
  simp only [Pi.neg_apply]
  dsimp only [c₁, c₁', d, u₀, u₀', d', K]
  ring

private lemma shockDiffDeriv_pos {g b₀ hₗ uₗ h : ℝ}
    (hg : 0 < g) (hb₀ : 0 ≤ b₀) (hhₗ : 0 < hₗ) (hh_gt : hₗ < h)
    (hc_nonpos : oneShockSpeed g hₗ uₗ h ≤ 0) :
    let K := Real.sqrt (g / 2 * (1 / h + 1 / hₗ))
    let u₀ := oneShockVelocity g hₗ uₗ h
    let u₀' := -g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h ^ 2 * hₗ)
    0 < u₀ ^ 2 / 2 + h * (u₀ * u₀' + g) + b₀ := by
  intro K u₀ u₀'
  have hh_pos : 0 < h := hhₗ.trans hh_gt
  have hrad_pos : 0 < g / 2 * (1 / h + 1 / hₗ) := by positivity
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hrad_pos
  have hS : Real.sqrt (g * (h + hₗ) * h / (2 * hₗ)) = K * h := by
    have h1 : g * (h + hₗ) * h / (2 * hₗ) = g / 2 * (1 / h + 1 / hₗ) * h ^ 2 := by
      field_simp [hhₗ.ne', hh_pos.ne']
      ring
    rw [h1, Real.sqrt_mul hrad_pos.le, Real.sqrt_sq hh_pos.le]
  have hu₀_eq : u₀ = oneShockSpeed g hₗ uₗ h + K * hₗ := by
    dsimp [u₀]
    rw [oneShockVelocity_def, oneShockSpeed_def, hS]
    ring
  have hid : h * (u₀ * u₀' + g) =
      (-oneShockSpeed g hₗ uₗ h) * (g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h * hₗ)) +
        g * (h - hₗ) * (2 * h + hₗ) / (4 * h) := by
    rw [hu₀_eq]
    dsimp [u₀']
    field_simp [hh_pos.ne', hhₗ.ne', hK_pos.ne']
    ring
  have h1 : 0 ≤ (-oneShockSpeed g hₗ uₗ h) *
      (g * (2 * h ^ 2 + h * hₗ + hₗ ^ 2) / (4 * K * h * hₗ)) :=
    mul_nonneg (neg_nonneg.mpr hc_nonpos) (by positivity)
  have h2 : 0 < g * (h - hₗ) * (2 * h + hₗ) / (4 * h) := by
    have hsub_pos : 0 < h - hₗ := sub_pos.mpr hh_gt
    positivity
  have hmid : 0 < h * (u₀ * u₀' + g) := by linarith
  have hsq : 0 ≤ u₀ ^ 2 / 2 := by positivity
  linarith

/-- Strict monotonicity of the left-shock energy production $\tilde{H}$ on $[\tilde{h}, \infty)$
for $g > 0$, $b_0 \ge 0$, $h_l > 0$, and $u_l \ge 0$. -/
theorem strictMonoOn_leftShockEnergyProd {g b₀ hₗ uₗ : ℝ}
    (hg : 0 < g) (hb₀ : 0 ≤ b₀) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ) :
    StrictMonoOn (leftShockEnergyProd g b₀ hₗ uₗ) (Ici (leftCriticalDepth g hₗ uₗ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun x hx ↦ ?_
  · intro x hx
    rw [mem_Ici] at hx
    have hx_pos : 0 < x := hhₗ.trans_le ((left_le_leftCriticalDepth hhₗ).trans hx)
    exact (hasDerivAt_leftShockEnergyProd (b₀ := b₀) (uₗ := uₗ) hg hhₗ hx_pos).continuousAt
      |>.continuousWithinAt
  · rw [interior_Ici, mem_Ioi] at hx
    have hx_gt : hₗ < x := (left_le_leftCriticalDepth hhₗ).trans_lt hx
    have hx_pos : 0 < x := hhₗ.trans hx_gt
    rw [(hasDerivAt_leftShockEnergyProd (b₀ := b₀) (uₗ := uₗ) hg hhₗ hx_pos).deriv]
    set K := Real.sqrt (g / 2 * (1 / x + 1 / hₗ))
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
    have hc_neg : oneShockSpeed g hₗ uₗ x < 0 :=
      oneShockSpeed_lt_zero_of_leftCriticalDepth_lt hg hhₗ huₗ hx
    have hc'_neg : -g * (2 * x + hₗ) / (4 * K * x * hₗ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hg) (by positivity))
        (by positivity)
    have hd_pos : 0 < swEnergy g b₀ ![x, oneShockVelocity g hₗ uₗ x] - swEnergy g b₀ ![hₗ, uₗ] := by
      rw [swEnergy_shock_diff_factor hg.le hhₗ hx_pos]
      have hsub_pos : 0 < x - hₗ := sub_pos.mpr hx_gt
      exact mul_pos hsub_pos (by positivity)
    have hd'_pos : 0 < oneShockVelocity g hₗ uₗ x ^ 2 / 2 +
        x * (oneShockVelocity g hₗ uₗ x *
          (-g * (2 * x ^ 2 + x * hₗ + hₗ ^ 2) / (4 * K * x ^ 2 * hₗ)) + g) + b₀ :=
      shockDiffDeriv_pos hg hb₀ hhₗ hx_gt hc_neg.le
    have hterm1 : 0 < -(-g * (2 * x + hₗ) / (4 * K * x * hₗ)) *
        (swEnergy g b₀ ![x, oneShockVelocity g hₗ uₗ x] - swEnergy g b₀ ![hₗ, uₗ]) :=
      mul_pos (neg_pos.mpr hc'_neg) hd_pos
    have hterm2 : 0 < -oneShockSpeed g hₗ uₗ x *
        (oneShockVelocity g hₗ uₗ x ^ 2 / 2 +
          x * (oneShockVelocity g hₗ uₗ x *
            (-g * (2 * x ^ 2 + x * hₗ + hₗ ^ 2) / (4 * K * x ^ 2 * hₗ)) + g) + b₀) :=
      mul_pos (neg_pos.mpr hc_neg) hd'_pos
    linarith

/-- Non-negativity of $\tilde{H}(h)$ on $[\tilde{h}, \infty)$. -/
theorem leftShockEnergyProd_nonneg {g b₀ hₗ uₗ h : ℝ}
    (hg : 0 < g) (hb₀ : 0 ≤ b₀) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ)
    (hh : leftCriticalDepth g hₗ uₗ ≤ h) :
    0 ≤ leftShockEnergyProd g b₀ hₗ uₗ h := by
  rcases eq_or_lt_of_le hh with rfl | hlt
  · exact (leftShockEnergyProd_leftCriticalDepth hg hb₀ hhₗ huₗ).1
  · exact (leftShockEnergyProd_pos hg hb₀ hhₗ huₗ hlt).le

end LeftShockEnergyProd

/-! ### 3. Branch 1 depth, energy-flux factorization, and jump residual -/

section JumpResidualBasics

/-- Strict positivity of `branchOneDepth` for $h_l \le h_0 < \underline{h}$. -/
theorem branchOneDepth_pos_of_lt_maxDepthRoot {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hh₀ : hₗ ≤ h₀)
    (hlt : h₀ < maxDepthRoot g hₗ uₗ) :
    0 < branchOneDepth g hₗ uₗ h₀ := by
  have hh₀_pos : 0 < h₀ := hhₗ.trans_le hh₀
  have hu₀_pos : 0 < oneShockVelocity g hₗ uₗ h₀ :=
    oneShockVelocity_pos_of_lt_maxDepthRoot hg hhₗ huₗ hh₀ hlt
  rw [branchOneDepth_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- At $h_0 = \underline{h}$, `branchOneDepth` vanishes. -/
theorem branchOneDepth_maxDepthRoot {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    branchOneDepth g hₗ uₗ (maxDepthRoot g hₗ uₗ) = 0 := by
  rw [branchOneDepth_def, oneShockVelocity_maxDepthRoot hg hhₗ huₗ]
  norm_num

/-- Evaluation of `jumpRootResid` at $\underline{h}$. -/
theorem jumpRootResid_maxDepthRoot {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    jumpRootResid g b₀ b₁ hₗ uₗ (maxDepthRoot g hₗ uₗ) =
      (b₁ - b₀) - maxDepthRoot g hₗ uₗ := by
  rw [jumpRootResid_def, ← branchOneDepth_def, branchOneDepth_maxDepthRoot hg hhₗ huₗ]
  ring

/-- Polynomial identity removing the division by $h_1$ from `damEnergyProd` along Branch 1
$h_1 = \bar{h}_1(h_0)$, valid everywhere including $h_0 = \underline{h}$ ($h_1 = 0$):
$E_1(h_0) = \tilde{H}(h_0) + g h_0 u_0(h_0)\bigl(b_1 + \frac{3}{2}\bar{h}_1(h_0)\bigr)$. -/
theorem damEnergyProd_branchOne_eq {g b₀ b₁ hₗ uₗ h₀ : ℝ} (hg : 0 < g) :
    damEnergyProd g b₀ b₁ hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀) =
      leftShockEnergyProd g b₀ hₗ uₗ h₀ +
        g * (h₀ * oneShockVelocity g hₗ uₗ h₀) *
          (b₁ + (3 / 2 : ℝ) * branchOneDepth g hₗ uₗ h₀) := by
  set u₀ := oneShockVelocity g hₗ uₗ h₀
  set q := h₀ * u₀
  set h₁ := branchOneDepth g hₗ uₗ h₀
  have h₁_cube : h₁ ^ 3 = q ^ 2 / g := by
    dsimp [h₁]
    rw [branchOneDepth_def]
    have hq_sq : h₀ ^ 2 * u₀ ^ 2 / g = q ^ 2 / g := by dsimp [q]; ring
    rw [hq_sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rcases eq_or_ne q 0 with hq0 | hq_ne
  · have h₁0 : h₁ = 0 := by
      have h1 : h₁ ^ 3 = 0 := by rw [h₁_cube, hq0]; simp
      exact eq_zero_of_pow_eq_zero h1
    rw [h₁0, damEnergyProd_zero_right]
    simp only [hq0, mul_zero, zero_mul, add_zero]
  · have h₁_ne : h₁ ≠ 0 := by
      intro h0
      have : q ^ 2 / g = 0 := by rw [← h₁_cube, h0]; norm_num
      have hq2 : q ^ 2 = 0 := (div_eq_zero_iff.mp this).resolve_right hg.ne'
      exact hq_ne (eq_zero_of_pow_eq_zero hq2)
    rw [damEnergyProd_of_ne_zero _ _ _ _ _ _ h₁_ne, swEnergyFlux_pair]
    change leftShockEnergyProd g b₀ hₗ uₗ h₀ +
        (g * (q / h₁) * h₁ * (h₁ + b₁) + h₁ * ((q / h₁) ^ 3 / 2)) =
      leftShockEnergyProd g b₀ hₗ uₗ h₀ + g * q * (b₁ + (3 / 2 : ℝ) * h₁)
    have hq_sq_eq : q ^ 2 = g * h₁ ^ 3 := by
      rw [h₁_cube]
      field_simp [hg.ne']
    have hsub : h₁ ^ 3 * q * g * (-1 / 2) + q ^ 3 * (1 / 2) = 0 := by
      have hq_cube : q ^ 3 = q * (g * h₁ ^ 3) := by rw [← hq_sq_eq]; ring
      rw [hq_cube]
      ring
    dsimp only [q] at hsub
    field_simp [h₁_ne]
    linarith

/-- Continuity of `oneShockVelocity g hₗ uₗ` on $(0, \infty)$. -/
theorem continuousOn_oneShockVelocity {g hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    ContinuousOn (oneShockVelocity g hₗ uₗ) (Ioi 0) := fun _ hx ↦
  (hasDerivAt_oneShockVelocity (uₗ := uₗ) hg hhₗ hx).continuousAt.continuousWithinAt

/-- Continuity of `oneShockSpeed g hₗ uₗ` on $(0, \infty)$. -/
theorem continuousOn_oneShockSpeed {g hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    ContinuousOn (oneShockSpeed g hₗ uₗ) (Ioi 0) := fun _ hx ↦
  (hasDerivAt_oneShockSpeed (uₗ := uₗ) hg hhₗ hx).continuousAt.continuousWithinAt

/-- Continuity of `branchOneDepth g hₗ uₗ` on $(0, \infty)$. -/
theorem continuousOn_branchOneDepth {g hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    ContinuousOn (branchOneDepth g hₗ uₗ) (Ioi 0) := by
  have hbase : ContinuousOn (fun x ↦ x ^ 2 * oneShockVelocity g hₗ uₗ x ^ 2 / g) (Ioi 0) :=
    ((continuousOn_pow 2).mul ((continuousOn_oneShockVelocity hg hhₗ).pow 2)).div_const g
  have hrpow : Continuous (fun y : ℝ ↦ y ^ ((1 : ℝ) / 3)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))
  have hc := hrpow.comp_continuousOn hbase
  simpa only [Function.comp_def, ← branchOneDepth_def] using hc

/-- Continuity of `jumpRootResid g b₀ b₁ hₗ uₗ` on $(0, \infty)$. -/
theorem continuousOn_jumpRootResid {g b₀ b₁ hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    ContinuousOn (jumpRootResid g b₀ b₁ hₗ uₗ) (Ioi 0) := by
  have hfun : jumpRootResid g b₀ b₁ hₗ uₗ =
      fun x ↦ branchOneDepth g hₗ uₗ x - x + (b₁ - b₀) :=
    funext fun x ↦ by rw [jumpRootResid_def, ← branchOneDepth_def]
  rw [hfun]
  exact ((continuousOn_branchOneDepth hg hhₗ).sub continuousOn_id).add continuousOn_const

/-- Strict antitonicity of `branchOneDepth` on $[\tilde{h}, \underline{h}]$. -/
theorem strictAntiOn_branchOneDepth {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    StrictAntiOn (branchOneDepth g hₗ uₗ)
      (Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ)) := by
  intro a ha b hb hab
  have ha_ge : hₗ ≤ a := (left_le_leftCriticalDepth hhₗ).trans ha.1
  have hb_ge : hₗ ≤ b := (left_le_leftCriticalDepth hhₗ).trans hb.1
  have hb_pos : 0 < b := hhₗ.trans_le hb_ge
  have hpoly_b : maxDepthPoly g hₗ uₗ b ≤ 0 :=
    ((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 b hb_ge).2 hb.2
  have hu_b : 0 ≤ oneShockVelocity g hₗ uₗ b :=
    (zero_le_oneShockVelocity_iff hg hhₗ huₗ hb_ge).2 hpoly_b
  have hqb_nonneg : 0 ≤ b * oneShockVelocity g hₗ uₗ b := mul_nonneg hb_pos.le hu_b
  have hq_lt : b * oneShockVelocity g hₗ uₗ b < a * oneShockVelocity g hₗ uₗ a :=
    strictAntiOn_shockDischarge hg hhₗ huₗ.le ha.1 hb.1 hab
  have hsq_lt : (b * oneShockVelocity g hₗ uₗ b) ^ 2 <
      (a * oneShockVelocity g hₗ uₗ a) ^ 2 := by
    nlinarith [hqb_nonneg, hq_lt]
  have hdiv_lt : b ^ 2 * oneShockVelocity g hₗ uₗ b ^ 2 / g <
      a ^ 2 * oneShockVelocity g hₗ uₗ a ^ 2 / g := by
    refine div_lt_div_of_pos_right ?_ hg
    nlinarith [show b ^ 2 * oneShockVelocity g hₗ uₗ b ^ 2 =
        (b * oneShockVelocity g hₗ uₗ b) ^ 2 by ring,
      show a ^ 2 * oneShockVelocity g hₗ uₗ a ^ 2 =
        (a * oneShockVelocity g hₗ uₗ a) ^ 2 by ring]
  rw [branchOneDepth_def, branchOneDepth_def]
  exact Real.rpow_lt_rpow (by positivity) hdiv_lt (by norm_num)

/-- Strict antitonicity of `jumpRootResid` on $[\tilde{h}, \underline{h}]$. -/
theorem strictAntiOn_jumpRootResid {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    StrictAntiOn (jumpRootResid g b₀ b₁ hₗ uₗ)
      (Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ)) := by
  intro a ha b hb hab
  have h1 := strictAntiOn_branchOneDepth hg hhₗ huₗ ha hb hab
  rw [jumpRootResid_def, jumpRootResid_def, ← branchOneDepth_def, ← branchOneDepth_def]
  linarith

end JumpResidualBasics

end Papers.arxiv_2502_08329
